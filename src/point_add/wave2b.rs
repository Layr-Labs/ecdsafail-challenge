//! General-purpose Wave 2A post-E1 exact Toffoli & Clifford optimizer (`ΔQ = 0`).
//!
//! All passes are 100% general-purpose, exact, and preserve quantum & classical
//! semantics bit-for-bit and phase-for-phase (`ΔQ = 0`, tail-nonce safe):
//!   1. `pass_swap_elide`: fast open-addressed 2-CX SWAP folding + virtual wire
//!      permutation with minimal cycle flush before register/debug barriers.
//!   2. `pass_mabsorb_multi`: exact multi-wire X-basis measurement absorption
//!      (`X` -> `Neg if m`, `Z` -> `BitInvert(m)`, single-wire `CX` -> `Z if m`,
//!      dual-wire `CX(c,t)` -> `BitInvert(m_c) if m_t`, `CCX` -> `CZ if m`,
//!      `HMR` -> copy, `R` -> delete).
//!   3. `pass_cond_fast` / `pass_zero_fast` / `pass_o1_cancel_fast`: dense-array
//!      classical/zero propagation and open-addressed O(1) self-inverse cancel.
//!   4. `pass_sym_zf_and_shave`: exact symbolic constant-`HMR` zero-forcing
//!      (`Sym`) + strict-commutation DAG-cut peak shaving.
//!   5. `pass_cdcl_sat`: adversarial 1,024-shot filter + condition-aware
//!      backward-cone 1-UIP CDCL/SAT with XOR/AND CSE proving & rewriting:
//!        - affine `CCX` (`a & b == 0 / 1 / w / !w`)
//!        - pre-erase `CCX` loans (`a & b == w_erased (^ u)`)
//!        - affine-uncompute `CCX` (`t_after == const / w / affine` -> `HMR + CZ`)

use std::collections::HashMap;
use crate::circuit::{BitId, Op, OperationType as K, QubitId, NO_BIT, NO_QUBIT, NO_REG};

#[inline]
fn mk(kind: K, cc: BitId) -> Op {
    let mut o = Op::empty();
    o.kind = kind;
    o.c_condition = cc;
    o
}

fn find_dims(ops: &[Op]) -> (usize, usize) {
    let (mut nq, mut nb) = (0usize, 0usize);
    for o in ops {
        for q in [o.q_control2, o.q_control1, o.q_target] {
            if q != NO_QUBIT { nq = nq.max(q.0 as usize + 1); }
        }
        for b in [o.c_target, o.c_condition] {
            if b != NO_BIT { nb = nb.max(b.0 as usize + 1); }
        }
    }
    (nq, nb)
}

fn find_inputs(ops: &[Op], nq: usize, nb: usize) -> (Vec<bool>, Vec<bool>) {
    let (mut q_in, mut b_in, mut saw) = (vec![false; nq], vec![false; nb], false);
    let (mut qregs, mut seq) = (Vec::with_capacity(2), 0u64);
    for o in ops {
        match o.kind {
            K::Register => seq += 1,
            K::AppendToRegister => {
                saw = true;
                if o.q_target != NO_QUBIT {
                    let rid = if o.r_target != NO_REG { o.r_target.0 } else { seq };
                    if !qregs.contains(&rid) && qregs.len() < 2 { qregs.push(rid); }
                    if qregs.contains(&rid) { q_in[o.q_target.0 as usize] = true; }
                }
                if o.c_target != NO_BIT { b_in[o.c_target.0 as usize] = true; }
            }
            _ => {}
        }
    }
    if !saw { q_in.fill(true); b_in.fill(true); }
    (q_in, b_in)
}

#[inline]
fn op_writes_x(o: &Op, q: u64) -> bool {
    (o.q_target.0 == q && matches!(o.kind, K::X | K::CX | K::CCX | K::R | K::Hmr))
        || (o.kind == K::Swap && (o.q_target.0 == q || o.q_control1.0 == q))
}

#[inline]
fn op_reads_z(o: &Op, q: u64) -> bool {
    match o.kind {
        K::Z | K::Hmr | K::R => o.q_target.0 == q,
        K::CX => o.q_control1.0 == q,
        K::CZ | K::Swap => o.q_target.0 == q || o.q_control1.0 == q,
        K::CCX => o.q_control1.0 == q || o.q_control2.0 == q,
        K::CCZ => o.q_target.0 == q || o.q_control1.0 == q || o.q_control2.0 == q,
        _ => false,
    }
}

#[inline]
fn op_touches_q(o: &Op, q: u64) -> bool {
    o.q_target.0 == q || o.q_control1.0 == q || o.q_control2.0 == q
}

#[inline]
fn hash_u64(mut x: u64) -> u64 {
    x = x.wrapping_mul(0x9E3779B97F4A7C15);
    x ^= x >> 30;
    x = x.wrapping_mul(0xBF58476D1CE4E5B9);
    x ^ (x >> 27)
}

/* =========================================================================
 * Dense-Array Fast Condition & Zero Propagation
 * ========================================================================= */

#[derive(Clone, Copy, PartialEq, Eq)]
enum Val { Zero, One, Unk }

#[inline]
fn tri_and(a: Val, b: Val) -> Val {
    match (a, b) { (Val::Zero, _) | (_, Val::Zero) => Val::Zero, (Val::One, Val::One) => Val::One, _ => Val::Unk }
}
#[inline]
fn flip_val(v: Val, eff: Val) -> Val {
    if eff != Val::One { Val::Unk } else { match v { Val::Zero => Val::One, Val::One => Val::Zero, Val::Unk => Val::Unk } }
}
#[inline]
fn supports_cond(k: K) -> bool {
    !matches!(k, K::DebugPrint | K::Register | K::AppendToRegister | K::PushCondition | K::PopCondition)
}
#[inline]
fn writes_bit(k: K) -> bool { matches!(k, K::Hmr | K::BitStore0 | K::BitStore1 | K::BitInvert) }

#[inline]
fn upd_cbit_dense(cbit: &mut [Val], op: &Op, eff: Val) {
    if op.c_target == NO_BIT { return; }
    let bi = op.c_target.0 as usize;
    let cur = cbit[bi];
    cbit[bi] = match op.kind {
        K::Hmr => Val::Unk,
        K::BitStore0 => if eff == Val::One || cur == Val::Zero { Val::Zero } else { Val::Unk },
        K::BitStore1 => if eff == Val::One || cur == Val::One { Val::One } else { Val::Unk },
        K::BitInvert => flip_val(cur, eff),
        _ => cur,
    };
}

pub(super) fn pass_cond_fast(ops: Vec<Op>) -> Vec<Op> {
    if ops.is_empty() { return ops; }
    let (nq, nb) = find_dims(&ops);
    let (_, b_in) = find_inputs(&ops, nq, nb);
    let mut cbit: Vec<Val> = b_in.iter().map(|&inp| if inp { Val::Unk } else { Val::Zero }).collect();
    let (mut tmp, mut stack, mut base) = (Vec::with_capacity(ops.len()), Vec::with_capacity(16), Val::One);

    for mut op in ops {
        match op.kind {
            K::PushCondition => {
                let bv = cbit[op.c_condition.0 as usize];
                stack.push((base, bv == Val::One));
                if bv != Val::One { base = tri_and(base, bv); tmp.push(op); }
            }
            K::PopCondition => {
                if let Some((prev, elided)) = stack.pop() { base = prev; if elided { continue; } }
                tmp.push(op);
            }
            k if !supports_cond(k) => tmp.push(op),
            _ => {
                let op_c = if op.c_condition == NO_BIT { Val::One } else { cbit[op.c_condition.0 as usize] };
                let eff = tri_and(base, op_c);
                if eff == Val::Zero { continue; }
                if op.c_condition != NO_BIT && op_c == Val::One { op.c_condition = NO_BIT; }
                upd_cbit_dense(&mut cbit, &op, eff);
                tmp.push(op);
            }
        }
    }
    let mut out = Vec::with_capacity(tmp.len());
    let (mut i, n) = (0usize, tmp.len());
    while i < n {
        if tmp[i].kind == K::PushCondition {
            if i + 1 < n && tmp[i + 1].kind == K::PopCondition { i += 2; continue; }
            let mut end = None;
            for j in (i + 1)..n.min(i + 66) {
                if tmp[j].kind == K::PushCondition { break; }
                if tmp[j].kind == K::PopCondition { end = Some(j); break; }
            }
            if let Some(j) = end {
                let b = tmp[i].c_condition;
                let can = (i + 1..j).all(|k| supports_cond(tmp[k].kind) && tmp[k].c_condition == NO_BIT && !(writes_bit(tmp[k].kind) && tmp[k].c_target == b));
                if can {
                    for k in (i + 1)..j { let mut o = tmp[k]; o.c_condition = b; out.push(o); }
                    i = j + 1; continue;
                }
            }
        }
        if tmp[i].kind == K::PopCondition && i + 1 < n && tmp[i + 1].kind == K::PushCondition {
            if let Some(prev) = out.last().copied() {
                if prev.kind == K::PushCondition && prev.c_condition == tmp[i + 1].c_condition { i += 2; continue; }
            }
        }
        out.push(tmp[i]); i += 1;
    }
    out
}

pub(super) fn pass_zero_fast(ops: Vec<Op>) -> (Vec<Op>, usize) {
    if ops.is_empty() { return (ops, 0); }
    let (nq, nb) = find_dims(&ops);
    let (q_in, b_in) = find_inputs(&ops, nq, nb);
    let mut qs: Vec<Val> = q_in.iter().map(|&inp| if inp { Val::Unk } else { Val::Zero }).collect();
    let mut cbit: Vec<Val> = b_in.iter().map(|&inp| if inp { Val::Unk } else { Val::Zero }).collect();
    let (mut out, mut stack, mut base, mut forced) = (Vec::with_capacity(ops.len()), Vec::with_capacity(16), Val::One, 0usize);

    for op in ops {
        match op.kind {
            K::PushCondition => { stack.push(base); base = tri_and(base, cbit[op.c_condition.0 as usize]); out.push(op); continue; }
            K::PopCondition => { if let Some(prev) = stack.pop() { base = prev; } out.push(op); continue; }
            k if !supports_cond(k) => { out.push(op); continue; }
            _ => {}
        }
        let op_c = if op.c_condition == NO_BIT { Val::One } else { cbit[op.c_condition.0 as usize] };
        let eff = tri_and(base, op_c);
        if eff == Val::Zero { continue; }
        match op.kind {
            K::X => { let ti = op.q_target.0 as usize; out.push(op); qs[ti] = flip_val(qs[ti], eff); }
            K::Z => {
                let st = qs[op.q_target.0 as usize];
                if st == Val::Zero { continue; }
                if st == Val::One { out.push(mk(K::Neg, op.c_condition)); } else { out.push(op); }
            }
            K::CX => {
                let (ci, ti) = (op.q_control1.0 as usize, op.q_target.0 as usize);
                match qs[ci] {
                    Val::Zero => continue,
                    Val::One => { let mut r = mk(K::X, op.c_condition); r.q_target = op.q_target; out.push(r); qs[ti] = flip_val(qs[ti], eff); }
                    Val::Unk => { out.push(op); qs[ti] = Val::Unk; }
                }
            }
            K::CZ => {
                let (ci, ti) = (op.q_control1.0 as usize, op.q_target.0 as usize);
                match (qs[ci], qs[ti]) {
                    (Val::Zero, _) | (_, Val::Zero) => continue,
                    (Val::One, Val::One) => out.push(mk(K::Neg, op.c_condition)),
                    (Val::One, Val::Unk) => { let mut r = mk(K::Z, op.c_condition); r.q_target = op.q_target; out.push(r); }
                    (Val::Unk, Val::One) => { let mut r = mk(K::Z, op.c_condition); r.q_target = op.q_control1; out.push(r); }
                    _ => out.push(op),
                }
            }
            K::CCX => {
                let (c1, c2, ti) = (op.q_control1.0 as usize, op.q_control2.0 as usize, op.q_target.0 as usize);
                match (qs[c1], qs[c2]) {
                    (Val::Zero, _) | (_, Val::Zero) => continue,
                    (Val::One, Val::One) => { let mut r = mk(K::X, op.c_condition); r.q_target = op.q_target; out.push(r); qs[ti] = flip_val(qs[ti], eff); }
                    (Val::One, Val::Unk) => { let mut r = mk(K::CX, op.c_condition); r.q_control1 = op.q_control2; r.q_target = op.q_target; out.push(r); qs[ti] = Val::Unk; }
                    (Val::Unk, Val::One) => { let mut r = mk(K::CX, op.c_condition); r.q_control1 = op.q_control1; r.q_target = op.q_target; out.push(r); qs[ti] = Val::Unk; }
                    _ => { out.push(op); qs[ti] = Val::Unk; }
                }
            }
            K::CCZ => {
                let (c1, c2, ti) = (op.q_control1.0 as usize, op.q_control2.0 as usize, op.q_target.0 as usize);
                match (qs[c1], qs[c2], qs[ti]) {
                    (Val::Zero, _, _) | (_, Val::Zero, _) | (_, _, Val::Zero) => continue,
                    (Val::One, Val::One, Val::One) => out.push(mk(K::Neg, op.c_condition)),
                    (Val::One, Val::One, Val::Unk) => { let mut r = mk(K::Z, op.c_condition); r.q_target = op.q_target; out.push(r); }
                    (Val::One, Val::Unk, Val::One) => { let mut r = mk(K::Z, op.c_condition); r.q_target = op.q_control2; out.push(r); }
                    (Val::Unk, Val::One, Val::One) => { let mut r = mk(K::Z, op.c_condition); r.q_target = op.q_control1; out.push(r); }
                    (Val::One, Val::Unk, Val::Unk) => { let mut r = mk(K::CZ, op.c_condition); r.q_control1 = op.q_control2; r.q_target = op.q_target; out.push(r); }
                    (Val::Unk, Val::One, Val::Unk) => { let mut r = mk(K::CZ, op.c_condition); r.q_control1 = op.q_control1; r.q_target = op.q_target; out.push(r); }
                    (Val::Unk, Val::Unk, Val::One) => { let mut r = mk(K::CZ, op.c_condition); r.q_control1 = op.q_control1; r.q_target = op.q_control2; out.push(r); }
                    _ => out.push(op),
                }
            }
            K::Swap => {
                let (a, b) = (op.q_control1.0 as usize, op.q_target.0 as usize);
                if a == b || (qs[a] == qs[b] && qs[a] != Val::Unk) { continue; }
                out.push(op);
                if eff == Val::One { qs.swap(a, b); } else { qs[a] = Val::Unk; qs[b] = Val::Unk; }
            }
            K::R => {
                out.push(op); let ti = op.q_target.0 as usize;
                if eff == Val::One { qs[ti] = Val::Zero; } else if qs[ti] != Val::Zero { qs[ti] = Val::Unk; }
            }
            K::Hmr => {
                let (ti, st) = (op.q_target.0 as usize, qs[op.q_target.0 as usize]);
                if op.c_target != NO_BIT && !b_in[op.c_target.0 as usize] && matches!(st, Val::Zero | Val::One) {
                    if st == Val::One { let mut rx = mk(K::X, op.c_condition); rx.q_target = op.q_target; out.push(rx); }
                    let mut bs0 = mk(K::BitStore0, op.c_condition); bs0.c_target = op.c_target; out.push(bs0); forced += 1;
                    if eff == Val::One { qs[ti] = Val::Zero; } else if st != Val::Zero { qs[ti] = Val::Unk; }
                    upd_cbit_dense(&mut cbit, &bs0, eff);
                } else {
                    out.push(op);
                    if eff == Val::One { qs[ti] = Val::Zero; } else if qs[ti] != Val::Zero { qs[ti] = Val::Unk; }
                    upd_cbit_dense(&mut cbit, &op, eff);
                }
            }
            K::BitStore0 | K::BitStore1 | K::BitInvert => { out.push(op); upd_cbit_dense(&mut cbit, &op, eff); }
            _ => out.push(op),
        }
    }
    (out, forced)
}

pub(super) fn cond_zero_fast(ops: Vec<Op>) -> Vec<Op> {
    let ops = pass_cond_fast(ops);
    let (ops, forced) = pass_zero_fast(ops);
    if forced > 0 { pass_cond_fast(ops) } else { ops }
}

/* =========================================================================
 * Pass 1: Fast Open-Addressed 2-CX SWAP Fold + Virtual Wire SWAP Elision
 * ========================================================================= */

pub(super) fn pass_swap_elide(ops: Vec<Op>) -> Vec<Op> {
    let (nq, _) = find_dims(&ops);
    if nq < 2 || ops.len() < 2 { return ops; }

    let (mut wv, mut cv) = (vec![0u32; nq], vec![0u32; nq]);
    const TMASK: usize = (1 << 16) - 1;
    let mut tab = vec![(0u32, 0u32, 0usize, 0u32, 0u32, 0u32); TMASK + 1];
    let (mut del, mut tag2) = (vec![false; ops.len()], vec![false; ops.len()]);
    let (mut stk, mut depth) = (1u32, 0u32);

    for (i, o) in ops.iter().enumerate() {
        match o.kind {
            K::PushCondition => { depth += 1; stk = stk.wrapping_add(1).max(1); continue; }
            K::PopCondition => { depth = depth.saturating_sub(1); stk = stk.wrapping_add(1).max(1); continue; }
            K::Register | K::AppendToRegister | K::DebugPrint => { stk = stk.wrapping_add(1).max(1); continue; }
            _ => {}
        }
        if o.kind == K::CX && depth == 0 && o.c_condition == NO_BIT {
            let (a, b) = (o.q_control1.0 as usize, o.q_target.0 as usize);
            if a != b {
                let hrev = hash_u64(((b as u64) << 32) | a as u64) as usize;
                let mut matched = false;
                for pr in 0..8 {
                    let slot = (hrev + pr) & TMASK;
                    let e = tab[slot];
                    if e.3 == stk && e.0 as usize == b && e.1 as usize == a {
                        if e.4 == wv[b] && e.5 == cv[a] && !del[e.2] {
                            del[e.2] = true;
                            tag2[i] = true;
                            tab[slot].3 = 0;
                            wv[a] += 1; cv[a] += 1; wv[b] += 1; cv[b] += 1;
                            matched = true;
                        }
                        break;
                    }
                }
                if matched { continue; }
                let hfwd = hash_u64(((a as u64) << 32) | b as u64) as usize;
                let mut put = hfwd & TMASK;
                for pr in 0..8 {
                    let slot = (hfwd + pr) & TMASK;
                    let e = tab[slot];
                    if e.3 != stk || (e.0 as usize == a && e.1 as usize == b) { put = slot; break; }
                }
                tab[put] = (a as u32, b as u32, i, stk, wv[a], cv[b]);
            }
        }
        match o.kind {
            K::X => wv[o.q_target.0 as usize] += 1,
            K::Z => cv[o.q_target.0 as usize] += 1,
            K::CX => { cv[o.q_control1.0 as usize] += 1; wv[o.q_target.0 as usize] += 1; }
            K::CZ => { cv[o.q_control1.0 as usize] += 1; cv[o.q_target.0 as usize] += 1; }
            K::Swap => {
                let (a, b) = (o.q_control1.0 as usize, o.q_target.0 as usize);
                wv[a] += 1; cv[a] += 1; wv[b] += 1; cv[b] += 1;
            }
            K::CCX => { cv[o.q_control1.0 as usize] += 1; cv[o.q_control2.0 as usize] += 1; wv[o.q_target.0 as usize] += 1; }
            K::CCZ => { cv[o.q_control1.0 as usize] += 1; cv[o.q_control2.0 as usize] += 1; cv[o.q_target.0 as usize] += 1; }
            K::Hmr | K::R => { let t = o.q_target.0 as usize; wv[t] += 1; cv[t] += 1; }
            _ => {}
        }
    }

    let (mut loc, mut who): (Vec<usize>, Vec<usize>) = ((0..nq).collect(), (0..nq).collect());
    let mut dirty = false;
    let mut out = Vec::with_capacity(ops.len());
    depth = 0;
    let flush = |loc: &mut [usize], who: &mut [usize], dirty: &mut bool, out: &mut Vec<Op>| {
        if !*dirty { return; }
        for q in 0..loc.len() {
            if loc[q] != q {
                let (p, r) = (loc[q], who[q]);
                let mut sw = mk(K::Swap, NO_BIT);
                sw.q_control1 = QubitId(q as u64);
                sw.q_target = QubitId(p as u64);
                out.push(sw);
                loc[q] = q; who[q] = q; loc[r] = p; who[p] = r;
            }
        }
        *dirty = false;
    };

    for (i, mut o) in ops.into_iter().enumerate() {
        if del[i] { continue; }
        match o.kind {
            K::PushCondition => { depth += 1; out.push(o); continue; }
            K::PopCondition => { depth = depth.saturating_sub(1); out.push(o); continue; }
            K::Register | K::AppendToRegister | K::DebugPrint => {
                flush(&mut loc, &mut who, &mut dirty, &mut out);
                out.push(o);
                continue;
            }
            _ => {}
        }
        if tag2[i] {
            let (a, b) = (o.q_control1.0 as usize, o.q_target.0 as usize);
            let (pa, pb) = (loc[a], loc[b]);
            loc[a] = pb; loc[b] = pa; who[pb] = a; who[pa] = b; dirty = true;
            o.q_control1 = QubitId(b as u64);
            o.q_target = QubitId(a as u64);
        }
        if o.kind == K::Swap && depth == 0 && o.c_condition == NO_BIT {
            let (a, b) = (o.q_control1.0 as usize, o.q_target.0 as usize);
            if a != b {
                let (pa, pb) = (loc[a], loc[b]);
                loc[a] = pb; loc[b] = pa; who[pb] = a; who[pa] = b; dirty = true;
            }
            continue;
        }
        if o.q_control2 != NO_QUBIT { o.q_control2 = QubitId(loc[o.q_control2.0 as usize] as u64); }
        if o.q_control1 != NO_QUBIT { o.q_control1 = QubitId(loc[o.q_control1.0 as usize] as u64); }
        if o.q_target != NO_QUBIT { o.q_target = QubitId(loc[o.q_target.0 as usize] as u64); }
        out.push(o);
    }
    flush(&mut loc, &mut who, &mut dirty, &mut out);
    out
}

/* =========================================================================
 * Pass 2: Multi-Wire X-Basis Measurement Absorption (K3a + Dual-Wire CX)
 * ========================================================================= */

struct Epoch {
    q: u32,
    end_op: u32,
    first_op: u32,
    anchor: u32,
    ccx_cnt: u16,
    valid: bool,
    dep_head: u32,
}

pub(super) fn pass_mabsorb_multi(ops: Vec<Op>) -> (Vec<Op>, usize) {
    let n = ops.len();
    if n < 2 { return (ops, 0); }
    let (nq, nb) = find_dims(&ops);
    if nq == 0 { return (ops, 0); }

    let mut depth = vec![0u16; n];
    let mut outer_push = vec![u32::MAX; n];
    let mut last_q_touch = vec![u32::MAX; nq];
    let mut prev_touch_t = vec![u32::MAX; n];
    let mut prev_touch_c = vec![u32::MAX; n];
    let (mut d, mut opush) = (0u16, u32::MAX);

    for (i, o) in ops.iter().enumerate() {
        let iu = i as u32;
        match o.kind {
            K::PushCondition => { if d == 0 { opush = iu; } d += 1; depth[i] = d; outer_push[i] = opush; continue; }
            K::PopCondition => { depth[i] = d; outer_push[i] = opush; d = d.saturating_sub(1); if d == 0 { opush = u32::MAX; } continue; }
            K::Register | K::AppendToRegister | K::DebugPrint => { depth[i] = d; outer_push[i] = opush; continue; }
            _ => { depth[i] = d; outer_push[i] = opush; }
        }
        if o.q_target != NO_QUBIT { prev_touch_t[i] = last_q_touch[o.q_target.0 as usize]; }
        if o.q_control1 != NO_QUBIT { prev_touch_c[i] = last_q_touch[o.q_control1.0 as usize]; }
        for q in [o.q_control2, o.q_control1, o.q_target] {
            if q != NO_QUBIT { last_q_touch[q.0 as usize] = iu; }
        }
    }

    let mut cur_ep = vec![u32::MAX; nq];
    let mut epochs: Vec<Epoch> = Vec::with_capacity(65536);
    let mut dep_pool: Vec<(u32, u32)> = Vec::with_capacity(4096); // (dep_eid, next)
    let mut op_target_ep = vec![u32::MAX; n];
    let mut op_dual_c_ep = vec![u32::MAX; n];

    for i in (0..n).rev() {
        let iu = i as u32;
        let o = &ops[i];
        match o.kind {
            K::Register | K::AppendToRegister | K::DebugPrint => { cur_ep.fill(u32::MAX); }
            K::Hmr | K::R => {
                let t = o.q_target.0 as usize;
                if depth[i] == 0 && o.c_condition == NO_BIT {
                    let eid = epochs.len() as u32;
                    epochs.push(Epoch { q: t as u32, end_op: iu, first_op: iu, anchor: iu, ccx_cnt: 0, valid: true, dep_head: u32::MAX });
                    cur_ep[t] = eid;
                    op_target_ep[i] = eid;
                } else {
                    cur_ep[t] = u32::MAX;
                }
            }
            K::X | K::Z => {
                let et = cur_ep[o.q_target.0 as usize];
                if et != u32::MAX {
                    epochs[et as usize].first_op = iu;
                    op_target_ep[i] = et;
                }
            }
            K::CX => {
                let (c, t) = (o.q_control1.0 as usize, o.q_target.0 as usize);
                if c == t {
                    cur_ep[c] = u32::MAX;
                } else {
                    let (ec, et) = (cur_ep[c], cur_ep[t]);
                    if ec != u32::MAX && et != u32::MAX && ec != et && depth[i] == 0 && o.c_condition == NO_BIT {
                        epochs[et as usize].first_op = iu;
                        epochs[ec as usize].first_op = iu;
                        let di = dep_pool.len() as u32;
                        dep_pool.push((et, epochs[ec as usize].dep_head));
                        epochs[ec as usize].dep_head = di;
                        op_target_ep[i] = et;
                        op_dual_c_ep[i] = ec;
                    } else if et != u32::MAX {
                        cur_ep[c] = u32::MAX;
                        epochs[et as usize].first_op = iu;
                        op_target_ep[i] = et;
                    } else {
                        cur_ep[c] = u32::MAX;
                    }
                }
            }
            K::CCX => {
                let (c1, c2, t) = (o.q_control1.0 as usize, o.q_control2.0 as usize, o.q_target.0 as usize);
                if c1 != t && c2 != t {
                    let et = cur_ep[t];
                    if et != u32::MAX {
                        epochs[et as usize].first_op = iu;
                        epochs[et as usize].ccx_cnt = epochs[et as usize].ccx_cnt.saturating_add(1);
                        op_target_ep[i] = et;
                    }
                } else {
                    cur_ep[t] = u32::MAX;
                }
                cur_ep[c1] = u32::MAX;
                cur_ep[c2] = u32::MAX;
            }
            K::CZ | K::Swap => {
                cur_ep[o.q_control1.0 as usize] = u32::MAX;
                cur_ep[o.q_target.0 as usize] = u32::MAX;
            }
            K::CCZ => {
                cur_ep[o.q_control1.0 as usize] = u32::MAX;
                cur_ep[o.q_control2.0 as usize] = u32::MAX;
                cur_ep[o.q_target.0 as usize] = u32::MAX;
            }
            _ => {}
        }
    }

    for e in &mut epochs {
        if e.first_op == e.end_op { e.valid = false; continue; }
        let fo = e.first_op as usize;
        if depth[fo] == 0 {
            e.anchor = e.first_op;
        } else {
            let opu = outer_push[fo];
            let pt = if ops[fo].q_target.0 as usize == e.q as usize { prev_touch_t[fo] } else { prev_touch_c[fo] };
            if opu != u32::MAX && (pt == u32::MAX || pt < opu) { e.anchor = opu; } else { e.valid = false; }
        }
    }

    loop {
        let mut chg = false;
        for ei in 0..epochs.len() {
            if !epochs[ei].valid { continue; }
            let mut dp = epochs[ei].dep_head;
            while dp != u32::MAX {
                let (dep, nxt) = dep_pool[dp as usize];
                if !epochs[dep as usize].valid { epochs[ei].valid = false; chg = true; break; }
                dp = nxt;
            }
        }
        if !chg { break; }
    }

    let mut active = vec![false; epochs.len()];
    let mut wl = Vec::new();
    for (ei, e) in epochs.iter().enumerate() {
        if e.valid && e.ccx_cnt > 0 { active[ei] = true; wl.push(ei); }
    }
    while let Some(ei) = wl.pop() {
        let mut dp = epochs[ei].dep_head;
        while dp != u32::MAX {
            let (dep, nxt) = dep_pool[dp as usize];
            if !active[dep as usize] { active[dep as usize] = true; wl.push(dep as usize); }
            dp = nxt;
        }
    }

    let mut fresh_bit = vec![NO_BIT; epochs.len()];
    let mut next_bit = nb as u64;
    let mut ins_before: HashMap<usize, Vec<Op>> = HashMap::new();
    let (mut sites, mut saved) = (0usize, 0usize);
    for (ei, e) in epochs.iter().enumerate() {
        if !active[ei] { continue; }
        let mf = BitId(next_bit); next_bit += 1;
        fresh_bit[ei] = mf;
        let mut hm = mk(K::Hmr, NO_BIT);
        hm.q_target = QubitId(e.q as u64);
        hm.c_target = mf;
        ins_before.entry(e.anchor as usize).or_default().push(hm);
        sites += 1;
        saved += e.ccx_cnt as usize;
    }
    if saved == 0 { return (ops, 0); }

    let mut out = Vec::with_capacity(n + sites * 4);
    for (i, o) in ops.into_iter().enumerate() {
        if let Some(v) = ins_before.remove(&i) { out.extend(v); }
        let et = op_target_ep[i];
        if et == u32::MAX || !active[et as usize] { out.push(o); continue; }
        let mft = fresh_bit[et as usize];
        match o.kind {
            K::Hmr => {
                let mut s0 = mk(K::BitStore0, NO_BIT); s0.c_target = o.c_target;
                let mut inv = mk(K::BitInvert, mft); inv.c_target = o.c_target;
                out.push(s0); out.push(inv);
            }
            K::R => {}
            K::Z => {
                let mut inv = mk(K::BitInvert, o.c_condition); inv.c_target = mft;
                out.push(inv);
            }
            K::CX if op_dual_c_ep[i] != u32::MAX && active[op_dual_c_ep[i] as usize] => {
                let mfc = fresh_bit[op_dual_c_ep[i] as usize];
                let mut inv = mk(K::BitInvert, mft); inv.c_target = mfc;
                out.push(inv);
            }
            K::X | K::CX | K::CCX => {
                let inner_cc = if o.c_condition == NO_BIT { mft } else { o.c_condition };
                let mut ph = mk(K::Neg, inner_cc);
                match o.kind {
                    K::X => {}
                    K::CX => { ph.kind = K::Z; ph.q_target = o.q_control1; }
                    K::CCX => {
                        if o.q_control1 == o.q_control2 { ph.kind = K::Z; ph.q_target = o.q_control1; }
                        else { ph.kind = K::CZ; ph.q_control1 = o.q_control1; ph.q_target = o.q_control2; }
                    }
                    _ => unreachable!(),
                }
                if o.c_condition == NO_BIT { out.push(ph); }
                else {
                    out.push(mk(K::PushCondition, mft));
                    out.push(ph);
                    out.push(mk(K::PopCondition, NO_BIT));
                }
            }
            _ => out.push(o),
        }
    }
    eprintln!("post_e1_sat::mabsorb_multi: {sites} epochs, -{saved} CCX");
    (out, saved)
}

/* =========================================================================
 * Pass 3: Fast Open-Addressed O(1) Self-Inverse Cancellation
 * ========================================================================= */

pub(super) fn pass_o1_cancel_fast(mut ops: Vec<Op>) -> Vec<Op> {
    let (nq, nb) = find_dims(&ops);
    if nq == 0 || ops.len() < 2 { return ops; }
    #[derive(Clone, Copy, PartialEq, Eq, Default)]
    struct O1Key { ktag: u8, a: u32, b: u32, c: u32, cc: u32 }
    const TMASK: usize = (1 << 17) - 1;
    let mut tab = vec![(O1Key::default(), 0u32, 0u32, 0u32, 0u32, 0u32, 0usize); TMASK + 1];
    let (mut wv, mut cv, mut tv, mut bv) = (vec![0u32; nq], vec![0u32; nq], vec![0u32; nq], vec![0u32; nb + 1]);

    for _ in 0..2 {
        wv.fill(0); cv.fill(0); tv.fill(0); bv.fill(0);
        for e in &mut tab { e.1 = 0; }
        let mut del = vec![false; ops.len()];
        let (mut stk, mut canc) = (1u32, 0usize);

        for (i, &o) in ops.iter().enumerate() {
            match o.kind {
                K::PushCondition | K::PopCondition | K::Register | K::AppendToRegister | K::DebugPrint => {
                    stk = stk.wrapping_add(1).max(1);
                }
                K::BitStore0 | K::BitStore1 | K::BitInvert => {
                    if o.c_target != NO_BIT { bv[o.c_target.0 as usize] += 1; }
                }
                K::Hmr | K::R => {
                    let t = o.q_target.0 as usize;
                    wv[t] += 1; cv[t] += 1; tv[t] += 1;
                    if o.kind == K::Hmr && o.c_target != NO_BIT { bv[o.c_target.0 as usize] += 1; }
                }
                K::Neg | K::X | K::Z | K::CX | K::CZ | K::Swap | K::CCX | K::CCZ => {
                    let (ktag, a, b, c, v0, v1, v2) = match o.kind {
                        K::Neg => (0u64, 0u64, 0u64, 0u64, 0, 0, 0),
                        K::X => (1, o.q_target.0, 0, 0, cv[o.q_target.0 as usize], 0, 0),
                        K::Z => (2, o.q_target.0, 0, 0, wv[o.q_target.0 as usize], 0, 0),
                        K::CX => (3, o.q_control1.0, o.q_target.0, 0, wv[o.q_control1.0 as usize], cv[o.q_target.0 as usize], 0),
                        K::CZ => {
                            let (x, y) = (o.q_control1.0.min(o.q_target.0), o.q_control1.0.max(o.q_target.0));
                            (4, x, y, 0, wv[x as usize], wv[y as usize], 0)
                        }
                        K::Swap => {
                            let (x, y) = (o.q_control1.0.min(o.q_target.0), o.q_control1.0.max(o.q_target.0));
                            (5, x, y, 0, tv[x as usize], tv[y as usize], 0)
                        }
                        K::CCX => {
                            let (x, y) = (o.q_control1.0.min(o.q_control2.0), o.q_control1.0.max(o.q_control2.0));
                            (6, x, y, o.q_target.0, wv[x as usize], wv[y as usize], cv[o.q_target.0 as usize])
                        }
                        K::CCZ => {
                            let mut xs = [o.q_control1.0, o.q_control2.0, o.q_target.0];
                            xs.sort_unstable();
                            (7, xs[0], xs[1], xs[2], wv[xs[0] as usize], wv[xs[1] as usize], wv[xs[2] as usize])
                        }
                        _ => unreachable!(),
                    };
                    let cc = if o.c_condition == NO_BIT { u32::MAX } else { o.c_condition.0 as u32 };
                    let bcv = if o.c_condition == NO_BIT { 0 } else { bv[o.c_condition.0 as usize] };
                    let key = O1Key { ktag: ktag as u8, a: a as u32, b: b as u32, c: c as u32, cc };
                    let mix = (ktag)
                        ^ (a.wrapping_mul(0x9E37_79B9_7F4A_7C15))
                        ^ (b.wrapping_mul(0xBF58_476D_1CE4_E5B9))
                        ^ (c.wrapping_mul(0x94D0_49BB_1331_11EB))
                        ^ ((cc as u64) << 17)
                        ^ ((stk as u64) << 40);
                    let h = hash_u64(mix) as usize;
                    let mut hit = false;
                    let mut put = h & TMASK;
                    for pr in 0..8 {
                        let slot = (h + pr) & TMASK;
                        let e = tab[slot];
                        if e.1 != stk { put = slot; break; }
                        if e.0 == key {
                            if e.2 == v0 && e.3 == v1 && e.4 == v2 && e.5 == bcv {
                                del[e.6] = true; del[i] = true; tab[slot].1 = 0; canc += 2; hit = true;
                            } else { put = slot; }
                            break;
                        }
                    }
                    if !hit { tab[put] = (key, stk, v0, v1, v2, bcv, i); }
                    match o.kind {
                        K::X => { let t = o.q_target.0 as usize; wv[t] += 1; tv[t] += 1; }
                        K::Z => { let t = o.q_target.0 as usize; cv[t] += 1; tv[t] += 1; }
                        K::CX => { let (c, t) = (o.q_control1.0 as usize, o.q_target.0 as usize); cv[c] += 1; tv[c] += 1; wv[t] += 1; tv[t] += 1; }
                        K::CZ => { let (c, t) = (o.q_control1.0 as usize, o.q_target.0 as usize); cv[c] += 1; tv[c] += 1; cv[t] += 1; tv[t] += 1; }
                        K::Swap => { for q in [o.q_control1.0 as usize, o.q_target.0 as usize] { wv[q] += 1; cv[q] += 1; tv[q] += 1; } }
                        K::CCX => { let (c1, c2, t) = (o.q_control1.0 as usize, o.q_control2.0 as usize, o.q_target.0 as usize); cv[c1] += 1; tv[c1] += 1; cv[c2] += 1; tv[c2] += 1; wv[t] += 1; tv[t] += 1; }
                        K::CCZ => { for q in [o.q_control1.0 as usize, o.q_control2.0 as usize, o.q_target.0 as usize] { cv[q] += 1; tv[q] += 1; } }
                        _ => {}
                    }
                }
            }
        }
        if canc == 0 { break; }
        ops = ops.into_iter().enumerate().filter_map(|(i, o)| (!del[i]).then_some(o)).collect();
    }
    ops
}

/* =========================================================================
 * Pass 4: Fast Exact Symbolic Constant-HMR Zero-Forcing + DAG Peak Shaving
 * ========================================================================= */

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct SVal { l: u128, c: bool }
const ZV: SVal = SVal { l: 0, c: false };
const ONE: SVal = SVal { l: 0, c: true };
impl SVal { #[inline] fn x(self, o: SVal) -> SVal { SVal { l: self.l ^ o.l, c: self.c ^ o.c } } }

#[inline]
fn mix128_pair(a: SVal, b: SVal) -> u128 {
    let (h1, h2) = (
        hash_u64((a.l as u64) ^ (b.l as u64).rotate_left(13) ^ (a.c as u64) ^ ((b.c as u64) << 1) ^ 0xB0D1_2345),
        hash_u64(((a.l >> 64) as u64) ^ ((b.l >> 64) as u64).rotate_left(29) ^ 0xB0D6_789A),
    );
    ((h1 as u128) << 64) | h2 as u128 | 1
}

fn mix128_slice(seed: u64, vals: &[SVal]) -> u128 {
    let (mut a, mut b) = (hash_u64(seed ^ 0x1234_5678), hash_u64(seed ^ 0x8765_4321));
    for v in vals {
        a = hash_u64(a ^ (v.l as u64) ^ (v.c as u64));
        b = hash_u64(b.rotate_left(17) ^ ((v.l >> 64) as u64) ^ a);
    }
    ((a as u128) << 64) | b as u128 | 1
}

struct FastSym {
    q: Vec<SVal>,
    b: Vec<SVal>,
    stack: Vec<SVal>,
    live: i32,
    atoms: u64,
    gbuf: Vec<SVal>,
}

impl FastSym {
    fn new(q_in: &[bool], b_in: &[bool]) -> Self {
        let mut s = Self {
            q: vec![ZV; q_in.len()], b: vec![ZV; b_in.len()],
            stack: Vec::with_capacity(16), live: 0, atoms: 0, gbuf: Vec::with_capacity(16),
        };
        for (q, &inp) in q_in.iter().enumerate() { if inp { let a = s.fresh(); s.set_q(q, a); } }
        for (b, &inp) in b_in.iter().enumerate() { if inp { s.b[b] = s.fresh(); } }
        s
    }
    #[inline] fn fresh(&mut self) -> SVal {
        self.atoms += 1;
        let h1 = hash_u64(self.atoms ^ 0xA701_1111);
        let h2 = hash_u64(self.atoms.wrapping_mul(0x517CC1B727220A95) ^ 0xA702_2222);
        SVal { l: ((h1 as u128) << 64) | h2 as u128 | 1, c: false }
    }
    #[inline] fn set_q(&mut self, w: usize, v: SVal) {
        let old = self.q[w];
        if (old != ZV) != (v != ZV) { self.live += if v != ZV { 1 } else { -1 }; }
        self.q[w] = v;
    }
    #[inline] fn prod2(a: SVal, b: SVal) -> SVal {
        if a == ZV || b == ZV { return ZV; }
        if a == ONE { return b; }
        if b == ONE { return a; }
        if a.l == b.l { return if a.c == b.c { a } else { ZV }; }
        let (x, y) = if a < b { (a, b) } else { (b, a) };
        SVal { l: mix128_pair(x, y), c: false }
    }
    fn prod_gbuf(&mut self) -> SVal {
        match self.gbuf.len() {
            0 => ONE,
            1 => self.gbuf[0],
            2 => Self::prod2(self.gbuf[0], self.gbuf[1]),
            _ => {
                self.gbuf.retain(|&v| v != ONE);
                if self.gbuf.iter().any(|&v| v == ZV) { return ZV; }
                self.gbuf.sort_unstable();
                self.gbuf.dedup();
                for i in 1..self.gbuf.len() { if self.gbuf[i].l == self.gbuf[i - 1].l { return ZV; } }
                match self.gbuf.len() {
                    0 => ONE,
                    1 => self.gbuf[0],
                    2 => Self::prod2(self.gbuf[0], self.gbuf[1]),
                    _ => SVal { l: mix128_slice(0xB0D, &self.gbuf), c: false },
                }
            }
        }
    }
    #[inline] fn load_gate(&mut self, o: &Op) {
        self.gbuf.clear();
        self.gbuf.extend_from_slice(&self.stack);
        if o.c_condition != NO_BIT && o.kind != K::PushCondition { self.gbuf.push(self.b[o.c_condition.0 as usize]); }
    }
    #[inline] fn step(&mut self, o: &Op) {
        if self.stack.is_empty() && o.c_condition == NO_BIT {
            match o.kind {
                K::X => { let t = o.q_target.0 as usize; let v = self.q[t].x(ONE); self.set_q(t, v); return; }
                K::CX => { let (c1, t) = (o.q_control1.0 as usize, o.q_target.0 as usize); let v = self.q[t].x(self.q[c1]); self.set_q(t, v); return; }
                K::CCX => { let (c1, c2, t) = (o.q_control1.0 as usize, o.q_control2.0 as usize, o.q_target.0 as usize); let d = Self::prod2(self.q[c1], self.q[c2]); let v = self.q[t].x(d); self.set_q(t, v); return; }
                K::Swap => { let (a, b) = (o.q_control1.0 as usize, o.q_target.0 as usize); let (va, vb) = (self.q[a], self.q[b]); self.set_q(a, vb); self.set_q(b, va); return; }
                K::R => { self.set_q(o.q_target.0 as usize, ZV); return; }
                K::Hmr => {
                    self.set_q(o.q_target.0 as usize, ZV);
                    if o.c_target != NO_BIT { self.b[o.c_target.0 as usize] = self.fresh(); }
                    return;
                }
                K::BitStore0 => { self.b[o.c_target.0 as usize] = ZV; return; }
                K::BitStore1 => { self.b[o.c_target.0 as usize] = ONE; return; }
                K::BitInvert => { let b = o.c_target.0 as usize; self.b[b] = self.b[b].x(ONE); return; }
                K::Z | K::CZ | K::CCZ | K::Neg | K::Register | K::AppendToRegister | K::DebugPrint => return,
                _ => {}
            }
        }
        self.load_gate(o);
        match o.kind {
            K::X => { let t = o.q_target.0 as usize; let d = self.prod_gbuf(); let v = self.q[t].x(d); self.set_q(t, v); }
            K::CX => { let (c1, t) = (o.q_control1.0 as usize, o.q_target.0 as usize); self.gbuf.push(self.q[c1]); let d = self.prod_gbuf(); let v = self.q[t].x(d); self.set_q(t, v); }
            K::CCX => { let (c1, c2, t) = (o.q_control1.0 as usize, o.q_control2.0 as usize, o.q_target.0 as usize); self.gbuf.push(self.q[c1]); self.gbuf.push(self.q[c2]); let d = self.prod_gbuf(); let v = self.q[t].x(d); self.set_q(t, v); }
            K::Swap => {
                let (a, b) = (o.q_control1.0 as usize, o.q_target.0 as usize);
                if self.gbuf.is_empty() { let (va, vb) = (self.q[a], self.q[b]); self.set_q(a, vb); self.set_q(b, va); }
                else { self.gbuf.push(self.q[a].x(self.q[b])); let d = self.prod_gbuf(); let (va, vb) = (self.q[a].x(d), self.q[b].x(d)); self.set_q(a, va); self.set_q(b, vb); }
            }
            K::R | K::Hmr => {
                let t = o.q_target.0 as usize;
                let uncond = self.gbuf.is_empty();
                if uncond { self.set_q(t, ZV); }
                else { self.gbuf.push(self.q[t]); let d = self.prod_gbuf(); let v = self.q[t].x(d); self.set_q(t, v); }
                if o.kind == K::Hmr && o.c_target != NO_BIT {
                    let b = o.c_target.0 as usize; let a = self.fresh();
                    if uncond { self.b[b] = a; }
                    else { self.load_gate(o); self.gbuf.push(self.b[b].x(a)); let d = self.prod_gbuf(); self.b[b] = self.b[b].x(d); }
                }
            }
            K::BitStore0 => { let b = o.c_target.0 as usize; if self.gbuf.is_empty() { self.b[b] = ZV; } else { self.gbuf.push(self.b[b]); let d = self.prod_gbuf(); self.b[b] = self.b[b].x(d); } }
            K::BitStore1 => { let b = o.c_target.0 as usize; if self.gbuf.is_empty() { self.b[b] = ONE; } else { self.gbuf.push(self.b[b].x(ONE)); let d = self.prod_gbuf(); self.b[b] = self.b[b].x(d); } }
            K::BitInvert => { let b = o.c_target.0 as usize; let d = self.prod_gbuf(); self.b[b] = self.b[b].x(d); }
            K::PushCondition => { self.stack.push(self.b[o.c_condition.0 as usize]); }
            K::PopCondition => { self.stack.pop(); }
            _ => {}
        }
    }
}

fn ops_commute_strict(a: &Op, b: &Op) -> bool {
    if matches!(a.kind, K::PushCondition | K::PopCondition | K::Register | K::AppendToRegister | K::DebugPrint)
        || matches!(b.kind, K::PushCondition | K::PopCondition | K::Register | K::AppendToRegister | K::DebugPrint)
    { return false; }
    if a.c_target != NO_BIT && (b.c_target == a.c_target || b.c_condition == a.c_target) { return false; }
    if b.c_target != NO_BIT && (a.c_target == b.c_target || a.c_condition == b.c_target) { return false; }
    if matches!(a.kind, K::Hmr | K::R) && op_touches_q(b, a.q_target.0) { return false; }
    if matches!(b.kind, K::Hmr | K::R) && op_touches_q(a, b.q_target.0) { return false; }
    if a.kind == K::Swap && (op_touches_q(b, a.q_target.0) || op_touches_q(b, a.q_control1.0)) { return false; }
    if b.kind == K::Swap && (op_touches_q(a, b.q_target.0) || op_touches_q(a, b.q_control1.0)) { return false; }
    for q in [a.q_target, a.q_control1, a.q_control2] {
        if q == NO_QUBIT { continue; }
        let wa = op_writes_x(a, q.0);
        let wb = op_writes_x(b, q.0);
        if (wa && wb) || (wa && op_reads_z(b, q.0)) || (wb && op_reads_z(a, q.0)) { return false; }
    }
    true
}

fn shave_peaks_at(out: &mut [Op], live: &[i32], delta: &[i8], thresh: i32) -> (usize, usize) {
    let m = out.len();
    let mut peaks = Vec::new();
    let mut i = 0;
    while i < m {
        if live[i] >= thresh {
            let s = i;
            while i < m && live[i] >= thresh { i += 1; }
            peaks.push((s, i - 1));
        } else { i += 1; }
    }
    let mut locked_until = 0usize;
    let mut shaved = 0usize;
    let mut scratch = Vec::with_capacity(256);
    for &(a, b) in &peaks {
        if a == 0 || b + 1 >= m || (b - a) > 128 || a - 1 < locked_until { continue; }
        let mut done = false;
        let b_hi = (b + 64).min(m);
        for bf in b..b_hi {
            if delta[bf] != -1 { continue; }
            let lo = a - 1;
            let span = bf - lo + 1;
            if span > 192 { break; }
            let mut in_s = [false; 192];
            in_s[span - 1] = true;
            let mut ok = true;
            for k in (lo..bf).rev() {
                let mut dep = false;
                for j in (k + 1)..=bf {
                    if in_s[j - lo] && !ops_commute_strict(&out[k], &out[j]) { dep = true; break; }
                }
                if dep {
                    if k == lo { ok = false; break; }
                    in_s[k - lo] = true;
                }
            }
            if !ok { continue; }
            let (mut cur, mut mx) = (live[lo], live[lo]);
            for k in lo..=bf { if in_s[k - lo] { cur += delta[k] as i32; if cur > mx { mx = cur; } } }
            for k in lo..=bf { if !in_s[k - lo] { cur += delta[k] as i32; if cur > mx { mx = cur; } } }
            if mx < thresh {
                scratch.clear();
                for k in lo..=bf { if in_s[k - lo] { scratch.push(out[k]); } }
                for k in lo..=bf { if !in_s[k - lo] { scratch.push(out[k]); } }
                out[lo..=bf].copy_from_slice(&scratch);
                locked_until = bf + 1; shaved += 1; done = true; break;
            }
        }
        if done { continue; }
        let a_lo = (a - 1).saturating_sub(64).max(locked_until);
        for af in (a_lo..=(a - 1)).rev() {
            if delta[af] != 1 { continue; }
            let span = b - af + 1;
            if span > 192 { break; }
            let mut in_s = [false; 192];
            in_s[0] = true;
            let mut ok = true;
            for k in (af + 1)..=b {
                let mut dep = false;
                for j in af..k {
                    if in_s[j - af] && !ops_commute_strict(&out[j], &out[k]) { dep = true; break; }
                }
                if dep {
                    if k == b { ok = false; break; }
                    in_s[k - af] = true;
                }
            }
            if !ok { continue; }
            let (mut cur, mut mx) = (live[af], live[af]);
            for k in af..=b { if !in_s[k - af] { cur += delta[k] as i32; if cur > mx { mx = cur; } } }
            for k in af..=b { if in_s[k - af] { cur += delta[k] as i32; if cur > mx { mx = cur; } } }
            if mx < thresh {
                scratch.clear();
                for k in af..=b { if !in_s[k - af] { scratch.push(out[k]); } }
                for k in af..=b { if in_s[k - af] { scratch.push(out[k]); } }
                out[af..=b].copy_from_slice(&scratch);
                locked_until = b + 1; shaved += 1; break;
            }
        }
    }
    (shaved, peaks.len())
}

pub(super) fn pass_sym_zf_and_shave(ops: Vec<Op>) -> (Vec<Op>, usize) {
    let n = ops.len();
    if n < 4 { return (ops, 0); }
    let (nq, nb) = find_dims(&ops);
    if nq == 0 { return (ops, 0); }
    let (q_in, b_in) = find_inputs(&ops, nq, nb);
    let cap = nq as i32;

    let mut sym = FastSym::new(&q_in, &b_in);
    let mut out = Vec::with_capacity(n + 64);
    let mut live = Vec::with_capacity(n + 64);
    let mut delta = Vec::with_capacity(n + 64);
    let mut zf_forced = 0usize;

    for o in ops {
        if o.kind == K::Hmr && o.c_target != NO_BIT && !b_in[o.c_target.0 as usize]
            && matches!(sym.q[o.q_target.0 as usize], ZV | ONE)
        {
            if sym.q[o.q_target.0 as usize] == ONE {
                let mut rx = mk(K::X, o.c_condition); rx.q_target = o.q_target;
                let l0 = sym.live; live.push(l0); sym.step(&rx); delta.push((sym.live - l0) as i8); out.push(rx);
            }
            let mut s0 = mk(K::BitStore0, o.c_condition); s0.c_target = o.c_target;
            let l0 = sym.live; live.push(l0); sym.step(&s0); delta.push((sym.live - l0) as i8); out.push(s0);
            zf_forced += 1;
            continue;
        }
        let l0 = sym.live;
        live.push(l0);
        sym.step(&o);
        delta.push((sym.live - l0) as i8);
        out.push(o);
    }

    let (shaved0, total0) = shave_peaks_at(&mut out, &live, &delta, cap);
    eprintln!("post_e1_sat::sym_zf_shave: zf_hmr={zf_forced}, cap_shaved={shaved0}/{total0}");
    (out, zf_forced)
}

/// Exact early-death reset/Hmr hoisting (`ΔQ = 0`, `ΔT = 0`): moves every unconditional
/// `R(q)` and `Hmr(q -> b)` backward to the earliest depth-0 point after `q`'s last touch.
/// Direct-moves `Hmr` when `b` is untouched in the span; allocates a fresh bit + copy only
/// when the hoist crosses a near-peak (`live >= nq - 2`) region. Frees ancillas earlier
/// across peaks, unlocking additional exact product-hold placements in `hold_pass`.
pub(super) fn pass_hoist_resets(ops: Vec<Op>) -> Vec<Op> {
    let n = ops.len();
    if n < 4 { return ops; }
    let (nq, nb) = find_dims(&ops);
    if nq == 0 { return ops; }
    let (q_in, b_in) = find_inputs(&ops, nq, nb);

    let mut sym = FastSym::new(&q_in, &b_in);
    let mut peak_ps = vec![0u32; n + 1];
    let thresh = (nq as i32) - 2;
    for (i, o) in ops.iter().enumerate() {
        peak_ps[i + 1] = peak_ps[i] + u32::from(sym.live >= thresh);
        sym.step(o);
    }

    let mut depth = vec![0u16; n];
    let mut next_d0 = vec![n; n];
    let mut d = 0u16;
    for (i, o) in ops.iter().enumerate() {
        match o.kind {
            K::PushCondition => { d += 1; depth[i] = d; }
            K::PopCondition => { depth[i] = d; d = d.saturating_sub(1); }
            _ => { depth[i] = d; }
        }
    }
    let mut cur_d0 = n;
    for i in (0..n).rev() {
        let d_after = if ops[i].kind == K::PopCondition { depth[i].saturating_sub(1) } else { depth[i] };
        if d_after == 0 { cur_d0 = i + 1; }
        next_d0[i] = cur_d0;
    }

    let mut last_q = vec![usize::MAX; nq];
    let mut last_b = vec![usize::MAX; nb];
    let mut last_barrier = 0usize;
    let mut move_to: HashMap<usize, Vec<Op>> = HashMap::new();
    let mut replace: HashMap<usize, Vec<Op>> = HashMap::new();
    let (mut mr, mut mhd, mut mhf) = (0usize, 0usize, 0usize);
    let mut next_bit = nb as u64;

    for (i, o) in ops.iter().enumerate() {
        match o.kind {
            K::Register | K::AppendToRegister | K::DebugPrint => {
                last_barrier = i;
                for q in [o.q_control2, o.q_control1, o.q_target] { if q != NO_QUBIT { last_q[q.0 as usize] = i; } }
                for b in [o.c_target, o.c_condition] { if b != NO_BIT { last_b[b.0 as usize] = i; } }
                continue;
            }
            K::R | K::Hmr if depth[i] == 0 && o.c_condition == NO_BIT => {
                let q = o.q_target.0 as usize;
                let lt = last_q[q];
                if lt != usize::MAX && lt >= last_barrier && lt + 1 < i {
                    let dst = next_d0[lt];
                    if dst < i {
                        let crosses_peak = peak_ps[i] > peak_ps[dst];
                        if o.kind == K::R {
                            move_to.entry(dst).or_default().push(*o);
                            replace.insert(i, Vec::new());
                            mr += 1;
                        } else if o.c_target != NO_BIT {
                            let bt = o.c_target.0 as usize;
                            let bit_clean = last_b[bt] == usize::MAX || last_b[bt] < dst;
                            if bit_clean {
                                move_to.entry(dst).or_default().push(*o);
                                replace.insert(i, Vec::new());
                                mhd += 1;
                            } else if crosses_peak {
                                let fb = BitId(next_bit); next_bit += 1;
                                let mut hm = mk(K::Hmr, NO_BIT); hm.q_target = QubitId(q as u64); hm.c_target = fb;
                                move_to.entry(dst).or_default().push(hm);
                                let mut s0 = mk(K::BitStore0, NO_BIT); s0.c_target = o.c_target;
                                let mut inv = mk(K::BitInvert, fb); inv.c_target = o.c_target;
                                replace.insert(i, vec![s0, inv]);
                                mhf += 1;
                            }
                        }
                    }
                }
                last_q[q] = i;
                if o.c_target != NO_BIT { last_b[o.c_target.0 as usize] = i; }
                continue;
            }
            _ => {}
        }
        for q in [o.q_control2, o.q_control1, o.q_target] { if q != NO_QUBIT { last_q[q.0 as usize] = i; } }
        for b in [o.c_target, o.c_condition] { if b != NO_BIT { last_b[b.0 as usize] = i; } }
    }
    if mr == 0 && mhd == 0 && mhf == 0 { return ops; }
    let mut out = Vec::with_capacity(n + mhf * 2);
    for (i, o) in ops.into_iter().enumerate() {
        if let Some(ins) = move_to.remove(&i) { out.extend(ins); }
        if let Some(rep) = replace.remove(&i) { out.extend(rep); } else { out.push(o); }
    }
    eprintln!("post_e1_sat::hoist_resets: R={mr} Hmr_direct={mhd} Hmr_fresh={mhf} B={next_bit}");
    out
}

/* =========================================================================
 * Pass 5: Fast Focused Backward-Cone 1-UIP CDCL (loan0/1 + uncomp_aff + aff)
 * ========================================================================= */

const LIT_C0: u32 = 0;
const LIT_C1: u32 = 1;
const NONE_LIT: u32 = u32::MAX;
#[inline] fn lit_neg(l: u32) -> u32 { l ^ 1 }
#[inline] fn lit_var(l: u32) -> usize { (l >> 1) as usize }
#[inline] fn lit_pol(l: u32) -> i8 { if (l & 1) != 0 { -1 } else { 1 } }

struct CdclSat {
    n_vars: usize, max_vars: usize, max_conflicts: u32, conflicts: u32, unsat: bool,
    clauses: Vec<Vec<u32>>, watches: Vec<Vec<usize>>, vals: Vec<i8>, level: Vec<u32>,
    reason: Vec<usize>, trail: Vec<usize>, trail_lim: Vec<usize>, qhead: usize,
    seen: Vec<u32>, seen_tok: u32, activity: Vec<f64>, var_inc: f64, phase: Vec<i8>,
    heap: Vec<usize>, heap_pos: Vec<usize>,
    cse: HashMap<(u8, u32, u32), u32>,
}

impl CdclSat {
    fn new(max_vars: usize, max_conflicts: u32) -> Self {
        let mut s = Self {
            n_vars: 1, max_vars, max_conflicts, conflicts: 0, unsat: false,
            clauses: Vec::with_capacity(1024), watches: Vec::with_capacity(512),
            vals: Vec::with_capacity(512), level: Vec::with_capacity(512),
            reason: Vec::with_capacity(512), trail: Vec::with_capacity(512),
            trail_lim: Vec::with_capacity(64), qhead: 0, seen: Vec::with_capacity(512),
            seen_tok: 1, activity: Vec::with_capacity(512), var_inc: 1.0,
            phase: Vec::with_capacity(512), heap: Vec::with_capacity(512),
            heap_pos: Vec::with_capacity(512), cse: HashMap::with_capacity(512),
        };
        s.init_c0();
        s
    }
    fn init_c0(&mut self) {
        self.vals.push(-1); self.level.push(0); self.reason.push(usize::MAX);
        self.watches.push(Vec::new()); self.watches.push(Vec::new());
        self.seen.push(0); self.activity.push(0.0); self.phase.push(-1);
        self.heap_pos.push(usize::MAX);
        self.trail.push(0); self.qhead = 1;
    }
    fn reset(&mut self, max_vars: usize, max_conflicts: u32) {
        self.n_vars = 1; self.max_vars = max_vars; self.max_conflicts = max_conflicts;
        self.conflicts = 0; self.unsat = false;
        self.clauses.clear(); self.watches.clear(); self.vals.clear(); self.level.clear();
        self.reason.clear(); self.trail.clear(); self.trail_lim.clear();
        self.seen.clear(); self.seen_tok = 1; self.activity.clear(); self.var_inc = 1.0;
        self.phase.clear(); self.heap.clear(); self.heap_pos.clear(); self.cse.clear();
        self.init_c0();
    }
    #[inline]
    fn heap_up(&mut self, mut i: usize) {
        let v = self.heap[i];
        let av = self.activity[v];
        while i > 0 {
            let p = (i - 1) >> 1;
            let pv = self.heap[p];
            if av <= self.activity[pv] { break; }
            self.heap[i] = pv; self.heap_pos[pv] = i;
            i = p;
        }
        self.heap[i] = v; self.heap_pos[v] = i;
    }
    #[inline]
    fn heap_down(&mut self, mut i: usize) {
        let n = self.heap.len();
        let v = self.heap[i];
        let av = self.activity[v];
        loop {
            let l = (i << 1) + 1;
            if l >= n { break; }
            let r = l + 1;
            let c = if r < n && self.activity[self.heap[r]] > self.activity[self.heap[l]] { r } else { l };
            let cv = self.heap[c];
            if av >= self.activity[cv] { break; }
            self.heap[i] = cv; self.heap_pos[cv] = i;
            i = c;
        }
        self.heap[i] = v; self.heap_pos[v] = i;
    }
    #[inline]
    fn heap_insert(&mut self, v: usize) {
        if self.heap_pos[v] != usize::MAX { return; }
        let i = self.heap.len();
        self.heap.push(v); self.heap_pos[v] = i;
        self.heap_up(i);
    }
    #[inline]
    fn heap_pop(&mut self) -> Option<usize> {
        let top = *self.heap.first()?;
        self.heap_pos[top] = usize::MAX;
        let last = self.heap.pop().unwrap();
        if !self.heap.is_empty() {
            self.heap[0] = last; self.heap_pos[last] = 0;
            self.heap_down(0);
        }
        Some(top)
    }
    fn new_var(&mut self) -> Option<u32> {
        if self.n_vars >= self.max_vars { return None; }
        let v = self.n_vars; self.n_vars += 1;
        self.vals.push(0); self.level.push(0); self.reason.push(usize::MAX);
        self.watches.push(Vec::new()); self.watches.push(Vec::new());
        self.seen.push(0); self.activity.push(0.0); self.phase.push(-1);
        self.heap_pos.push(usize::MAX);
        self.heap_insert(v);
        Some((v as u32) << 1)
    }
    #[inline] fn lit_val(&self, l: u32) -> i8 { self.vals[lit_var(l)] * lit_pol(l) }
    #[inline] fn enqueue(&mut self, l: u32, r: usize) -> bool {
        let lv = self.lit_val(l);
        if lv != 0 { return lv > 0; }
        let v = lit_var(l);
        self.vals[v] = lit_pol(l); self.level[v] = self.trail_lim.len() as u32; self.reason[v] = r;
        self.trail.push(v); true
    }
    fn add_clause(&mut self, mut cl: Vec<u32>) -> bool {
        if self.unsat { return false; }
        let mut j = 0;
        for i in 0..cl.len() {
            let l = cl[i]; let lv = self.lit_val(l);
            if lv > 0 { return true; }
            if lv < 0 { continue; }
            let mut dup = false;
            for k in 0..j { if cl[k] == l { dup = true; break; } if cl[k] == lit_neg(l) { return true; } }
            if !dup { cl[j] = l; j += 1; }
        }
        cl.truncate(j);
        if cl.is_empty() { self.unsat = true; return false; }
        if cl.len() == 1 {
            if !self.enqueue(cl[0], usize::MAX) { self.unsat = true; return false; }
            return self.propagate().is_none();
        }
        let cid = self.clauses.len();
        self.watches[lit_neg(cl[0]) as usize].push(cid);
        self.watches[lit_neg(cl[1]) as usize].push(cid);
        self.clauses.push(cl); true
    }
    fn add_eq(&mut self, a: u32, b: u32) -> bool {
        if a == b { return true; }
        if a == lit_neg(b) { self.unsat = true; return false; }
        if a == LIT_C0 { return self.add_clause(vec![lit_neg(b)]); }
        if a == LIT_C1 { return self.add_clause(vec![b]); }
        if b == LIT_C0 { return self.add_clause(vec![lit_neg(a)]); }
        if b == LIT_C1 { return self.add_clause(vec![a]); }
        self.add_clause(vec![lit_neg(a), b]) && self.add_clause(vec![a, lit_neg(b)])
    }
    fn add_xor(&mut self, a: u32, b: u32, y: u32) -> bool {
        if a == LIT_C0 { return self.add_eq(y, b); }
        if a == LIT_C1 { return self.add_eq(y, lit_neg(b)); }
        if b == LIT_C0 { return self.add_eq(y, a); }
        if b == LIT_C1 { return self.add_eq(y, lit_neg(a)); }
        if a == b { return self.add_eq(y, LIT_C0); }
        if a == lit_neg(b) { return self.add_eq(y, LIT_C1); }
        self.add_clause(vec![lit_neg(a), lit_neg(b), lit_neg(y)])
            && self.add_clause(vec![lit_neg(a), b, y])
            && self.add_clause(vec![a, lit_neg(b), y])
            && self.add_clause(vec![a, b, lit_neg(y)])
    }
    fn add_and(&mut self, a: u32, b: u32, y: u32) -> bool {
        if a == LIT_C0 || b == LIT_C0 || a == lit_neg(b) { return self.add_eq(y, LIT_C0); }
        if a == LIT_C1 { return self.add_eq(y, b); }
        if b == LIT_C1 || a == b { return self.add_eq(y, a); }
        self.add_clause(vec![lit_neg(y), a]) && self.add_clause(vec![lit_neg(y), b]) && self.add_clause(vec![y, lit_neg(a), lit_neg(b)])
    }
    fn mk_and(&mut self, mut a: u32, mut b: u32) -> Option<u32> {
        if a == LIT_C0 || b == LIT_C0 || a == lit_neg(b) { return Some(LIT_C0); }
        if a == LIT_C1 { return Some(b); }
        if b == LIT_C1 || a == b { return Some(a); }
        if a > b { std::mem::swap(&mut a, &mut b); }
        if let Some(&y) = self.cse.get(&(0, a, b)) { return Some(y); }
        let y = self.new_var()?;
        if !self.add_and(a, b, y) { return Some(y); }
        self.cse.insert((0, a, b), y); Some(y)
    }
    fn mk_xor(&mut self, mut a: u32, mut b: u32) -> Option<u32> {
        if a == LIT_C0 { return Some(b); }
        if a == LIT_C1 { return Some(lit_neg(b)); }
        if b == LIT_C0 { return Some(a); }
        if b == LIT_C1 { return Some(lit_neg(a)); }
        if a == b { return Some(LIT_C0); }
        if a == lit_neg(b) { return Some(LIT_C1); }
        let flip = (a ^ b) & 1; a &= !1; b &= !1;
        if a > b { std::mem::swap(&mut a, &mut b); }
        if let Some(&y) = self.cse.get(&(1, a, b)) { return Some(y ^ flip); }
        let y = self.new_var()?;
        if !self.add_xor(a, b, y) { return Some(y ^ flip); }
        self.cse.insert((1, a, b), y); Some(y ^ flip)
    }
    fn propagate(&mut self) -> Option<usize> {
        while self.qhead < self.trail.len() {
            let v = self.trail[self.qhead]; self.qhead += 1;
            let true_lit = ((v as u32) << 1) | u32::from(self.vals[v] < 0);
            let mut ws = std::mem::take(&mut self.watches[true_lit as usize]);
            let (mut i, mut confl) = (0, None);
            while i < ws.len() {
                let cid = ws[i];
                let cl = &mut self.clauses[cid];
                let fl = lit_neg(true_lit);
                if cl[0] == fl { cl.swap(0, 1); }
                let first = cl[0];
                if self.vals[lit_var(first)] * lit_pol(first) > 0 { i += 1; continue; }
                let mut found = false;
                for k in 2..cl.len() {
                    let lk = cl[k];
                    if self.vals[lit_var(lk)] * lit_pol(lk) >= 0 {
                        cl.swap(1, k);
                        self.watches[lit_neg(cl[1]) as usize].push(cid);
                        ws.swap_remove(i); found = true; break;
                    }
                }
                if found { continue; }
                if self.vals[lit_var(first)] * lit_pol(first) < 0 { confl = Some(cid); break; }
                self.enqueue(first, cid); i += 1;
            }
            if !self.watches[true_lit as usize].is_empty() {
                let extra = std::mem::take(&mut self.watches[true_lit as usize]); ws.extend(extra);
            }
            self.watches[true_lit as usize] = ws;
            if confl.is_some() { self.qhead = self.trail.len(); return confl; }
        }
        None
    }
    fn bump(&mut self, v: usize) {
        self.activity[v] += self.var_inc;
        if self.activity[v] > 1e100 { for a in &mut self.activity { *a *= 1e-100; } self.var_inc *= 1e-100; }
        let hp = self.heap_pos[v];
        if hp != usize::MAX { self.heap_up(hp); }
    }
    fn backtrack(&mut self, lvl: u32) {
        let lim = self.trail_lim[lvl as usize];
        while self.trail.len() > lim {
            let v = self.trail.pop().unwrap();
            self.phase[v] = self.vals[v]; self.vals[v] = 0; self.reason[v] = usize::MAX;
            self.heap_insert(v);
        }
        self.trail_lim.truncate(lvl as usize); self.qhead = self.trail.len();
    }
    fn analyze(&mut self, mut confl: usize) -> (Vec<u32>, u32) {
        self.seen_tok = self.seen_tok.wrapping_add(1);
        if self.seen_tok == 0 { self.seen.fill(0); self.seen_tok = 1; }
        let (tok, dl) = (self.seen_tok, self.trail_lim.len() as u32);
        let mut learnt = vec![0u32];
        let (mut path_c, mut idx, mut p) = (0u32, self.trail.len(), NONE_LIT);
        loop {
            let start = if p == NONE_LIT { 0 } else { 1 };
            let cl_len = self.clauses[confl].len();
            for k in start..cl_len {
                let q = self.clauses[confl][k];
                let v = lit_var(q);
                if self.seen[v] != tok && self.level[v] > 0 {
                    self.seen[v] = tok; self.bump(v);
                    if self.level[v] >= dl { path_c += 1; } else { learnt.push(q); }
                }
            }
            loop { idx -= 1; let v = self.trail[idx]; if self.seen[v] == tok { p = ((v as u32) << 1) | u32::from(self.vals[v] < 0); break; } }
            confl = self.reason[lit_var(p)]; self.seen[lit_var(p)] = 0; path_c -= 1;
            if path_c == 0 { break; }
        }
        learnt[0] = lit_neg(p);
        let mut bt = 0u32;
        if learnt.len() > 1 {
            let mut best = 1;
            for i in 2..learnt.len() { if self.level[lit_var(learnt[i])] > self.level[lit_var(learnt[best])] { best = i; } }
            learnt.swap(1, best); bt = self.level[lit_var(learnt[1])];
        }
        self.var_inc *= 1.05; (learnt, bt)
    }
    fn solve(&mut self) -> i32 {
        if self.unsat { return 1; }
        loop {
            if let Some(confl) = self.propagate() {
                self.conflicts += 1;
                if self.trail_lim.is_empty() { return 1; }
                if self.conflicts > self.max_conflicts { return -1; }
                let (learnt, bt) = self.analyze(confl);
                self.backtrack(bt);
                if learnt.len() == 1 { if !self.enqueue(learnt[0], usize::MAX) { return 1; } }
                else {
                    let cid = self.clauses.len(); let l0 = learnt[0];
                    self.watches[lit_neg(l0) as usize].push(cid);
                    self.watches[lit_neg(learnt[1]) as usize].push(cid);
                    self.clauses.push(learnt); self.enqueue(l0, cid);
                }
            } else {
                let mut best_v = 0usize;
                while let Some(v) = self.heap_pop() {
                    if self.vals[v] == 0 { best_v = v; break; }
                }
                if best_v == 0 { return 0; }
                self.trail_lim.push(self.trail.len());
                self.enqueue(((best_v as u32) << 1) | u32::from(self.phase[best_v] < 0), usize::MAX);
            }
        }
    }
}

#[derive(Clone, Copy)]
enum QKind { Affine, LoanAff, UncompAff }

struct ConeCtx { sat: CdclSat, q_lit: Vec<u32>, b_lit: Vec<u32>, dirty_q: Vec<usize>, dirty_b: Vec<usize> }
impl ConeCtx {
    fn new(nq: usize, nb: usize) -> Self {
        Self { sat: CdclSat::new(4096, 300), q_lit: vec![NONE_LIT; nq], b_lit: vec![NONE_LIT; nb], dirty_q: Vec::with_capacity(256), dirty_b: Vec::with_capacity(128) }
    }
    fn reset(&mut self, max_vars: usize, max_conflicts: u32) {
        self.sat.reset(max_vars, max_conflicts);
        for &q in &self.dirty_q { self.q_lit[q] = NONE_LIT; }
        for &b in &self.dirty_b { self.b_lit[b] = NONE_LIT; }
        self.dirty_q.clear(); self.dirty_b.clear();
    }
    #[inline] fn set_q(&mut self, q: usize, l: u32) { if self.q_lit[q] == NONE_LIT && l != NONE_LIT { self.dirty_q.push(q); } self.q_lit[q] = l; }
    #[inline] fn set_b(&mut self, b: usize, l: u32) { if self.b_lit[b] == NONE_LIT && l != NONE_LIT { self.dirty_b.push(b); } self.b_lit[b] = l; }
    fn get_q(&mut self, q: usize) -> Option<u32> { if self.q_lit[q] == NONE_LIT { let l = self.sat.new_var()?; self.set_q(q, l); } Some(self.q_lit[q]) }
    fn get_b(&mut self, b: usize) -> Option<u32> { if self.b_lit[b] == NONE_LIT { let l = self.sat.new_var()?; self.set_b(b, l); } Some(self.b_lit[b]) }
}

fn prove_cone(
    ctx: &mut ConeCtx, ops: &[Op], q_in: &[bool], b_in: &[bool], match_push: &[usize],
    kind: QKind, site: usize, c1: usize, c2: usize, t: usize, c0: u8,
    aw: &[usize], loan_pos: usize, loan_q: usize,
    max_gates: usize, max_conflicts: u32, max_back: usize,
) -> i32 {
    ctx.reset((max_gates * 4 + 256).min(10000), max_conflicts);
    let (mut act_q, mut act_b, mut need_cond_end, mut loan_lit) = (0usize, 0usize, site, NONE_LIT);
    macro_rules! mkq { ($q:expr) => {{ let h = ctx.q_lit[$q] != NONE_LIT; match ctx.get_q($q) { Some(l) => { if !h { act_q += 1; } l } None => return -3 } }} }
    macro_rules! mkb { ($b:expr) => {{ let h = ctx.b_lit[$b] != NONE_LIT; match ctx.get_b($b) { Some(l) => { if !h { act_b += 1; } l } None => return -3 } }} }

    if ops[site].c_condition != NO_BIT {
        let lb = mkb!(ops[site].c_condition.0 as usize);
        if !ctx.sat.add_eq(lb, LIT_C1) { return 1; }
    }
    match kind {
        QKind::Affine => {
            let (l1, l2) = (mkq!(c1), mkq!(c2));
            let Some(lp) = ctx.sat.mk_and(l1, l2) else { return -3; };
            let mut acc = if c0 != 0 { LIT_C1 } else { LIT_C0 };
            for &w in aw { let lw = mkq!(w); let Some(nx) = ctx.sat.mk_xor(acc, lw) else { return -3; }; acc = nx; }
            if !ctx.sat.add_eq(lp, lit_neg(acc)) { return 1; }
        }
        QKind::LoanAff => {
            let (l1, l2) = (mkq!(c1), mkq!(c2));
            let Some(lp) = ctx.sat.mk_and(l1, l2) else { return -3; };
            let Some(ll) = ctx.sat.new_var() else { return -3; };
            loan_lit = ll;
            let mut acc = if c0 != 0 { lit_neg(ll) } else { ll };
            for &w in aw { let lw = mkq!(w); let Some(nx) = ctx.sat.mk_xor(acc, lw) else { return -3; }; acc = nx; }
            if !ctx.sat.add_eq(lp, lit_neg(acc)) { return 1; }
            need_cond_end = loan_pos;
        }
        QKind::UncompAff => {
            let (l1, l2, lt) = (mkq!(c1), mkq!(c2), mkq!(t));
            let Some(lp) = ctx.sat.mk_and(l1, l2) else { return -3; };
            let Some(lt_aft) = ctx.sat.mk_xor(lt, lp) else { return -3; };
            let mut acc = if c0 != 0 { LIT_C1 } else { LIT_C0 };
            for &w in aw { let lw = mkq!(w); let Some(nx) = ctx.sat.mk_xor(acc, lw) else { return -3; }; acc = nx; }
            if !ctx.sat.add_eq(lt_aft, lit_neg(acc)) { return 1; }
        }
    }

    let lo = site.saturating_sub(max_back);
    let (mut gates_added, mut cap_hit, mut loan_attached, mut need_cond_depth, mut j) = (0usize, false, !matches!(kind, QKind::LoanAff), 0usize, site);
    while j > lo && gates_added < max_gates && !cap_hit {
        if act_q == 0 && act_b == 0 && loan_attached && j <= need_cond_end { break; }
        j -= 1;
        let o = &ops[j];
        if o.kind == K::PopCondition {
            let p = match_push[j];
            if p != usize::MAX && p >= lo {
                let mut touched = !loan_attached && loan_pos >= p && loan_pos <= j;
                if !touched {
                    for k in (p + 1)..j {
                        let ok = &ops[k];
                        match ok.kind {
                            K::X | K::CX | K::CCX | K::R | K::Hmr => {
                                if ok.q_target != NO_QUBIT && ctx.q_lit[ok.q_target.0 as usize] != NONE_LIT { touched = true; break; }
                                if ok.kind == K::Hmr && ok.c_target != NO_BIT && ctx.b_lit[ok.c_target.0 as usize] != NONE_LIT { touched = true; break; }
                            }
                            K::Swap => { if ctx.q_lit[ok.q_control1.0 as usize] != NONE_LIT || ctx.q_lit[ok.q_target.0 as usize] != NONE_LIT { touched = true; break; } }
                            K::BitStore0 | K::BitStore1 | K::BitInvert => { if ok.c_target != NO_BIT && ctx.b_lit[ok.c_target.0 as usize] != NONE_LIT { touched = true; break; } }
                            _ => {}
                        }
                    }
                }
                if !touched { j = p; continue; }
            }
            need_cond_depth += 1;
            continue;
        }
        if o.kind == K::PushCondition {
            if need_cond_depth > 0 { need_cond_depth -= 1; }
            else if j < site && o.c_condition != NO_BIT { let lb = mkb!(o.c_condition.0 as usize); if !ctx.sat.add_eq(lb, LIT_C1) { return 1; } }
            continue;
        }
        if need_cond_depth > 0 {
            match o.kind {
                K::X | K::CX | K::CCX | K::R | K::Hmr => {
                    if o.q_target != NO_QUBIT && ctx.q_lit[o.q_target.0 as usize] != NONE_LIT { ctx.q_lit[o.q_target.0 as usize] = NONE_LIT; act_q -= 1; }
                    if o.kind == K::Hmr && o.c_target != NO_BIT && ctx.b_lit[o.c_target.0 as usize] != NONE_LIT { ctx.b_lit[o.c_target.0 as usize] = NONE_LIT; act_b -= 1; }
                }
                K::Swap => {
                    let (a, b) = (o.q_control1.0 as usize, o.q_target.0 as usize);
                    if ctx.q_lit[a] != NONE_LIT { ctx.q_lit[a] = NONE_LIT; act_q -= 1; }
                    if ctx.q_lit[b] != NONE_LIT { ctx.q_lit[b] = NONE_LIT; act_q -= 1; }
                }
                K::BitStore0 | K::BitStore1 | K::BitInvert => { if o.c_target != NO_BIT && ctx.b_lit[o.c_target.0 as usize] != NONE_LIT { ctx.b_lit[o.c_target.0 as usize] = NONE_LIT; act_b -= 1; } }
                _ => {}
            }
        } else {
            let cond_b = o.c_condition;
            match o.kind {
                K::X => {
                    let wt = o.q_target.0 as usize; let lt = ctx.q_lit[wt];
                    if lt != NONE_LIT {
                        if cond_b == NO_BIT { ctx.q_lit[wt] = lit_neg(lt); }
                        else { let Some(pre) = ctx.sat.new_var() else { cap_hit = true; break; }; let lc = mkb!(cond_b.0 as usize); if !ctx.sat.add_xor(pre, lc, lt) { return 1; } ctx.q_lit[wt] = pre; }
                        gates_added += 1;
                    }
                }
                K::CX => {
                    let (wc, wt) = (o.q_control1.0 as usize, o.q_target.0 as usize); let lt = ctx.q_lit[wt];
                    if lt != NONE_LIT && wc != wt {
                        let Some(pre) = ctx.sat.new_var() else { cap_hit = true; break; }; let lc = mkq!(wc);
                        let delta = if cond_b == NO_BIT { lc } else { let lb = mkb!(cond_b.0 as usize); match ctx.sat.mk_and(lb, lc) { Some(v) => v, None => { cap_hit = true; break; } } };
                        if !ctx.sat.add_xor(pre, delta, lt) { return 1; }
                        ctx.q_lit[wt] = pre; gates_added += 1;
                    }
                }
                K::CCX => {
                    let (w1, w2, wt) = (o.q_control1.0 as usize, o.q_control2.0 as usize, o.q_target.0 as usize); let lt = ctx.q_lit[wt];
                    if lt != NONE_LIT && w1 != wt && w2 != wt {
                        let Some(pre) = ctx.sat.new_var() else { cap_hit = true; break; }; let (l1, l2) = (mkq!(w1), mkq!(w2));
                        let Some(p12) = ctx.sat.mk_and(l1, l2) else { cap_hit = true; break; };
                        let delta = if cond_b == NO_BIT { p12 } else { let lb = mkb!(cond_b.0 as usize); match ctx.sat.mk_and(lb, p12) { Some(v) => v, None => { cap_hit = true; break; } } };
                        if !ctx.sat.add_xor(pre, delta, lt) { return 1; }
                        ctx.q_lit[wt] = pre; gates_added += 1;
                    }
                }
                K::Swap => {
                    let (wa, wb) = (o.q_control1.0 as usize, o.q_target.0 as usize);
                    if wa != wb && (ctx.q_lit[wa] != NONE_LIT || ctx.q_lit[wb] != NONE_LIT) {
                        if cond_b == NO_BIT { let (ta, tb) = (ctx.q_lit[wa], ctx.q_lit[wb]); ctx.set_q(wa, tb); ctx.set_q(wb, ta); }
                        else {
                            if ctx.q_lit[wa] != NONE_LIT { ctx.q_lit[wa] = NONE_LIT; act_q -= 1; }
                            if ctx.q_lit[wb] != NONE_LIT { ctx.q_lit[wb] = NONE_LIT; act_q -= 1; }
                        }
                        gates_added += 1;
                    }
                }
                K::R | K::Hmr => {
                    let wt = o.q_target.0 as usize; let lt = ctx.q_lit[wt];
                    if lt != NONE_LIT {
                        if cond_b == NO_BIT && !ctx.sat.add_eq(lt, LIT_C0) { return 1; }
                        ctx.q_lit[wt] = NONE_LIT; act_q -= 1; gates_added += 1;
                    }
                    if o.kind == K::Hmr && o.c_target != NO_BIT {
                        let wb = o.c_target.0 as usize;
                        if ctx.b_lit[wb] != NONE_LIT { ctx.b_lit[wb] = NONE_LIT; act_b -= 1; }
                    }
                }
                K::BitStore0 | K::BitStore1 | K::BitInvert => {
                    if o.c_target != NO_BIT {
                        let wb = o.c_target.0 as usize; let lb = ctx.b_lit[wb];
                        if lb != NONE_LIT {
                            if cond_b == NO_BIT {
                                match o.kind {
                                    K::BitStore0 => { if !ctx.sat.add_eq(lb, LIT_C0) { return 1; } ctx.b_lit[wb] = NONE_LIT; act_b -= 1; }
                                    K::BitStore1 => { if !ctx.sat.add_eq(lb, LIT_C1) { return 1; } ctx.b_lit[wb] = NONE_LIT; act_b -= 1; }
                                    K::BitInvert => { ctx.b_lit[wb] = lit_neg(lb); }
                                    _ => {}
                                }
                            } else {
                                let lc = mkb!(cond_b.0 as usize);
                                let Some(pre) = ctx.sat.new_var() else { cap_hit = true; break; };
                                match o.kind {
                                    K::BitInvert => { if !ctx.sat.add_xor(pre, lc, lb) { return 1; } }
                                    K::BitStore0 => { let Some(p) = ctx.sat.mk_and(pre, lit_neg(lc)) else { cap_hit = true; break; }; if !ctx.sat.add_eq(lb, p) { return 1; } }
                                    K::BitStore1 => { let Some(p) = ctx.sat.mk_and(lit_neg(pre), lit_neg(lc)) else { cap_hit = true; break; }; if !ctx.sat.add_eq(lb, lit_neg(p)) { return 1; } }
                                    _ => {}
                                }
                                ctx.b_lit[wb] = pre;
                            }
                            gates_added += 1;
                        }
                    }
                }
                _ => {}
            }
        }
        if !loan_attached && j == loan_pos {
            let cur_w = ctx.q_lit[loan_q];
            if cur_w == NONE_LIT { ctx.set_q(loan_q, loan_lit); act_q += 1; }
            else if !ctx.sat.add_eq(cur_w, loan_lit) { return 1; }
            loan_attached = true;
        }
    }
    if !loan_attached { return -4; }
    if lo == 0 && gates_added < max_gates && !cap_hit {
        for &q in &ctx.dirty_q { if !q_in[q] && ctx.q_lit[q] != NONE_LIT && !ctx.sat.add_eq(ctx.q_lit[q], LIT_C0) { return 1; } }
        for &b in &ctx.dirty_b { if !b_in[b] && ctx.b_lit[b] != NONE_LIT && !ctx.sat.add_eq(ctx.b_lit[b], LIT_C0) { return 1; } }
    }
    let sr = ctx.sat.solve();
    if sr == 1 { return 1; }
    if sr < 0 { return -1; }
    if cap_hit { return -3; }
    if gates_added >= max_gates { return -2; }
    0
}

#[derive(Clone, Copy)]
struct U1024([u64; 16]);
impl U1024 {
    fn zero() -> Self { Self([0; 16]) }
    fn ones() -> Self { Self([u64::MAX; 16]) }
    #[inline] fn and(&self, b: &Self) -> Self { let mut r = [0; 16]; for k in 0..16 { r[k] = self.0[k] & b.0[k]; } Self(r) }
    #[inline] fn xor(&self, b: &Self) -> Self { let mut r = [0; 16]; for k in 0..16 { r[k] = self.0[k] ^ b.0[k]; } Self(r) }
    #[inline] fn not(&self) -> Self { let mut r = [0; 16]; for k in 0..16 { r[k] = !self.0[k]; } Self(r) }
    #[inline] fn is_zero(&self) -> bool { self.0 == [0; 16] }
    #[inline] fn is_ones(&self) -> bool { self.0 == [u64::MAX; 16] }
    #[inline] fn eq(&self, b: &Self) -> bool { self.0 == b.0 }
    #[inline] fn popcnt(&self) -> u32 { let mut s = 0; for k in 0..16 { s += self.0[k].count_ones(); } s }
    #[inline] fn hash4(&self) -> u64 {
        let h = hash_u64(self.0[0] ^ hash_u64(self.0[1] ^ hash_u64(self.0[2] ^ self.0[3])));
        if h == 0 { 1 } else { h }
    }
}

fn sm64(s: &mut u64) -> u64 {
    *s = s.wrapping_add(0x9E3779B97F4A7C15);
    let mut z = *s;
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58476D1CE4E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D049BB133111EB);
    z ^ (z >> 31)
}

fn make_adv(idx: usize, rng: &mut u64) -> U1024 {
    let mut w = [0u64; 16];
    let mut adv = 1u64 << 1;
    if (idx & 1) != 0 { adv |= 1u64 << 2; } else { adv |= 1u64 << 3; }
    if ((idx >> 1) & 1) != 0 { adv |= 1u64 << 4; }
    if (idx % 256) == 0 { adv |= 1u64 << 5; }
    if (idx % 256) == 255 { adv |= 1u64 << 6; }
    for b in 7..24 { if (sm64(rng) & 31) != 0 { adv |= 1u64 << b; } }
    for b in 24..40 { if (sm64(rng) & 15) != 0 { adv |= 1u64 << b; } }
    for b in 40..52 { if (sm64(rng) & 7) != 0 { adv |= 1u64 << b; } }
    for b in 52..64 { if (sm64(rng) & 15) == 0 { adv |= 1u64 << b; } }
    w[0] = adv;
    let mut d64 = 0u64; for b in 0..64 { if (sm64(rng) & 63) != 0 { d64 |= 1u64 << b; } } w[1] = d64;
    let mut d128 = 0u64; for b in 0..64 { if (sm64(rng) & 127) != 0 { d128 |= 1u64 << b; } } w[2] = d128;
    w[3] = sm64(rng) | sm64(rng); w[4] = sm64(rng) & sm64(rng);
    for k in 5..16 { w[k] = sm64(rng); }
    U1024(w)
}

struct AffineBasis {
    k0: usize,
    k1: usize,
    e0: u64,
    e1: u64,
    n_cand: usize,
    nb: usize,
    b0: [u64; 65],
    b1: [u64; 65],
    comb: [u128; 65],
    piv: [usize; 65],
}

impl AffineBasis {
    fn build(eff: &U1024, qs: &[U1024], cand_q: &[usize]) -> Option<Self> {
        let eff_bits = eff.popcnt();
        if eff_bits < 96 { return None; }
        let n_cand = cand_q.len().min(64).min((eff_bits - 64) as usize);
        if n_cand == 0 { return None; }
        let mut k0 = 5; while k0 < 16 && eff.0[k0] == 0 { k0 += 1; }
        if k0 >= 16 { return None; }
        let mut k1 = k0 + 1; while k1 < 16 && eff.0[k1] == 0 { k1 += 1; }
        let (e0, e1) = (eff.0[k0], if k1 < 16 { eff.0[k1] } else { 0 });
        let (mut b0, mut b1, mut comb, mut piv) = ([0u64; 65], [0u64; 65], [0u128; 65], [0usize; 65]);
        let mut nb = 1usize; b0[0] = e0; b1[0] = e1; comb[0] = 1;
        piv[0] = if e0 != 0 { e0.trailing_zeros() as usize } else { 64 + e1.trailing_zeros() as usize };
        for i in 0..n_cand {
            let (mut v0, mut v1, mut cm) = (
                qs[cand_q[i]].0[k0] & e0,
                if k1 < 16 { qs[cand_q[i]].0[k1] & e1 } else { 0 },
                1u128 << (i + 1),
            );
            for j in 0..nb {
                let pb = piv[j];
                let bit = if pb < 64 { (v0 >> pb) & 1 } else { (v1 >> (pb - 64)) & 1 };
                if bit != 0 { v0 ^= b0[j]; v1 ^= b1[j]; cm ^= comb[j]; }
            }
            let pb = if v0 != 0 { Some(v0.trailing_zeros() as usize) } else if v1 != 0 { Some(64 + v1.trailing_zeros() as usize) } else { None };
            if let Some(pb) = pb { b0[nb] = v0; b1[nb] = v1; comb[nb] = cm; piv[nb] = pb; nb += 1; }
        }
        Some(Self { k0, k1, e0, e1, n_cand, nb, b0, b1, comb, piv })
    }
    fn query(&self, target: &U1024, eff: &U1024, qs: &[U1024], cand_q: &[usize]) -> Option<(u8, Vec<usize>)> {
        let (mut r0, mut r1, mut used) = (
            target.0[self.k0] & self.e0,
            if self.k1 < 16 { target.0[self.k1] & self.e1 } else { 0 },
            0u128,
        );
        for j in 0..self.nb {
            let pb = self.piv[j];
            let bit = if pb < 64 { (r0 >> pb) & 1 } else { (r1 >> (pb - 64)) & 1 };
            if bit != 0 { r0 ^= self.b0[j]; r1 ^= self.b1[j]; used ^= self.comb[j]; }
        }
        if r0 != 0 || r1 != 0 { return None; }
        let c0 = (used & 1) as u8; let wmask = used >> 1; let nw = wmask.count_ones() as usize;
        if nw == 0 || nw > 6 { return None; }
        let mut acc = if c0 != 0 { eff.0 } else { [0u64; 16] };
        let mut out_w = Vec::with_capacity(nw);
        for i in 0..self.n_cand {
            if ((wmask >> i) & 1) != 0 {
                out_w.push(cand_q[i]);
                for k in 0..16 { acc[k] ^= qs[cand_q[i]].0[k] & eff.0[k]; }
            }
        }
        for k in 0..16 { if (acc[k] ^ (target.0[k] & eff.0[k])) != 0 { return None; } }
        Some((c0, out_w))
    }
}

struct LoanRec {
    lp: usize,
    si: usize,
    src: usize,
    t: usize,
    c1: usize,
    c2: usize,
    u: usize, // usize::MAX if none
}

#[inline]
fn loan_conflicts(loan_ranges: &[LoanRec], lp: usize, si: usize, src: usize, t: usize, c1: usize, c2: usize, u: usize) -> bool {
    for r in loan_ranges {
        if r.si < lp || si < r.lp { continue; }
        if r.si == lp || r.lp == si { return true; }
        if t == r.t || t == r.src || t == r.c1 || t == r.c2 || t == r.u { return true; }
        if r.t == src || r.t == c1 || r.t == c2 || r.t == u { return true; }
    }
    false
}

/// Applied Affine/UncompAff edit that adds reads of `aw` (and, for UncompAff, an Hmr on `t`).
struct EditRec {
    site: usize,
    t: usize, // usize::MAX for Affine (its target stays an XOR target)
    aw: Vec<usize>,
}

/// True if an edit at `site` measuring `t` or reading `aw` falls inside an applied loan window
/// on the same wire.
#[inline]
fn edit_hits_loan(loan_ranges: &[LoanRec], site: usize, t: usize, aw: &[usize]) -> bool {
    loan_ranges
        .iter()
        .any(|r| r.lp <= site && site <= r.si && (r.t == t || aw.contains(&r.t)))
}

enum SatEdit { Delete, Replace(Vec<Op>) }

pub(super) fn pass_cdcl_sat(ops: Vec<Op>) -> Vec<Op> {
    let n = ops.len();
    if n < 4 { return ops; }
    let (nq, nb) = find_dims(&ops);
    if nq == 0 { return ops; }
    let (q_in, b_in) = find_inputs(&ops, nq, nb);

    let mut match_push = vec![usize::MAX; n];
    let mut pstk = Vec::new();
    for (i, o) in ops.iter().enumerate() {
        if o.kind == K::PushCondition { pstk.push(i); }
        else if o.kind == K::PopCondition { if let Some(p) = pstk.pop() { match_push[i] = p; } }
    }

    let (mut qs, mut bs) = (vec![U1024::zero(); nq], vec![U1024::zero(); nb]);
    let mut rng = 0xFEED_FACE_CAFE_BEEFu64;
    let mut qi = 0; for q in 0..nq { if q_in[q] { qs[q] = make_adv(qi, &mut rng); qi += 1; } }
    let mut bi = 0; for b in 0..nb { if b_in[b] { bs[b] = make_adv(bi, &mut rng); bi += 1; } }

    let wmask = (1usize << 14) - 1;
    let mut wht = vec![(0u64, 0usize, 0u32); wmask + 1];
    let lmask = (1usize << 17) - 1;
    let mut lht = vec![(0u64, 0usize, 0usize, U1024::zero()); lmask + 1];
    let mut qver = vec![0u32; nq];
    let mut last_zread = vec![0usize; nq];
    let wide_basis=super::probe("basis");
    let capacity=if wide_basis {64} else {32};
    let basis_width=if wide_basis {64} else {28};
    let deep=super::probe("deep");
    let deep_uncomp=super::probe("uncomp");
    let allow_uncomp = !super::probe("pure_affine");
    let retry=super::probe("retry");
    let budget=super::probe("budget");
    let (mut recent_q, mut recent_pos, mut recent_len, mut recent_wr) = ([0usize; 64], vec![-1i8; nq], 0usize, 0usize);

    let (mut stk, mut cur) = (Vec::new(), U1024::ones());
    struct SatCand {
        site: usize,
        prio: u8, // 0=Affine, 1=LoanAff, 2=UncompAff
        kind: QKind,
        d: usize,
        c1: usize,
        c2: usize,
        t: usize,
        c0: u8,
        aw: Vec<usize>,
        loan_pos: usize,
        loan_q: usize,
        second_chance: bool,
    }
    let mut cands: Vec<SatCand> = Vec::with_capacity(16384);

    let put_wht = |q: usize, qs: &[U1024], qver: &mut [u32], wht: &mut [(u64, usize, u32)]| {
        qver[q] += 1;
        if !qs[q].is_zero() && !qs[q].is_ones() {
            let h = qs[q].hash4(); let sl = h as usize & wmask;
            for pr in 0..8 {
                let e = &mut wht[(sl + pr) & wmask];
                if e.0 == 0 || e.1 == q || qver[e.1] != e.2 { *e = (h, q, qver[q]); break; }
            }
        }
    };

    for (i, o) in ops.iter().enumerate() {
        let eff = if o.c_condition != NO_BIT { cur.and(&bs[o.c_condition.0 as usize]) } else { cur };
        if stk.is_empty() && o.c_condition == NO_BIT && o.q_target != NO_QUBIT
            && matches!(o.kind, K::Hmr | K::R | K::CX | K::CCX)
        {
            let qt = o.q_target.0 as usize;
            if !qs[qt].is_zero() && !qs[qt].is_ones() {
                let h = qs[qt].hash4(); let base = (h as usize & lmask) & !3;
                let (mut pick, mut oldest) = (0, usize::MAX);
                for pr in 0..4 {
                    let e = &lht[base + pr];
                    if e.0 == 0 || (e.0 == h && e.2 == qt) { pick = pr; break; }
                    if e.1 < oldest { oldest = e.1; pick = pr; }
                }
                lht[base + pick] = (h, i, qt, qs[qt]);
            }
        }
        if o.q_target != NO_QUBIT && (op_reads_z(o, o.q_target.0) || matches!(o.kind, K::Hmr | K::R | K::Swap)) { last_zread[o.q_target.0 as usize] = i; }
        if o.q_control1 != NO_QUBIT && (op_reads_z(o, o.q_control1.0) || o.kind == K::Swap) { last_zread[o.q_control1.0 as usize] = i; }
        if o.q_control2 != NO_QUBIT && op_reads_z(o, o.q_control2.0) { last_zread[o.q_control2.0 as usize] = i; }

        match o.kind {
            K::PushCondition => { stk.push(cur); cur = cur.and(&bs[o.c_condition.0 as usize]); }
            K::PopCondition => { if let Some(p) = stk.pop() { cur = p; } }
            K::BitStore0 => { let b = o.c_target.0 as usize; bs[b] = bs[b].and(&eff.not()); }
            K::BitStore1 => { let b = o.c_target.0 as usize; bs[b] = bs[b].xor(&eff.and(&bs[b].not())); }
            K::BitInvert => { let b = o.c_target.0 as usize; bs[b] = bs[b].xor(&eff); }
            K::X => { let t = o.q_target.0 as usize; qs[t] = qs[t].xor(&eff); put_wht(t, &qs, &mut qver, &mut wht); }
            K::CX => { let (c1, t) = (o.q_control1.0 as usize, o.q_target.0 as usize); qs[t] = qs[t].xor(&eff.and(&qs[c1])); put_wht(t, &qs, &mut qver, &mut wht); }
            K::Swap => {
                let (a, b) = (o.q_control1.0 as usize, o.q_target.0 as usize);
                let m = eff.and(&qs[a].xor(&qs[b]));
                qs[a] = qs[a].xor(&m); qs[b] = qs[b].xor(&m);
                put_wht(a, &qs, &mut qver, &mut wht); put_wht(b, &qs, &mut qver, &mut wht);
            }
            K::R => { let t = o.q_target.0 as usize; qs[t] = qs[t].and(&eff.not()); put_wht(t, &qs, &mut qver, &mut wht); }
            K::Hmr => {
                let t = o.q_target.0 as usize; let ne = eff.not();
                qs[t] = qs[t].and(&ne); put_wht(t, &qs, &mut qver, &mut wht);
                if o.c_target != NO_BIT {
                    let b = o.c_target.0 as usize; let mut coin = U1024::zero();
                    for k in 0..16 { coin.0[k] = sm64(&mut rng); }
                    bs[b] = bs[b].and(&ne).xor(&eff.and(&coin));
                }
            }
            K::CCX => {
                let (c1, c2, t) = (o.q_control1.0 as usize, o.q_control2.0 as usize, o.q_target.0 as usize);
                let p = qs[c1].and(&qs[c2]);
                let ep = eff.and(&p);
                let t_aft = qs[t].xor(&ep);
                let et_aft = eff.and(&t_aft);
                let d = stk.len() + usize::from(o.c_condition != NO_BIT);

                if (d <= 1 || deep) && c1 != t && c2 != t && c1 != c2 {
                    let mut rlist_built = false;
                    let mut rlist: Vec<usize> = Vec::new();
                    let mut abasis: Option<AffineBasis> = None;
                    let ensure_basis = |rlist_built: &mut bool, rlist: &mut Vec<usize>, abasis: &mut Option<AffineBasis>| {
                        if !*rlist_built {
                            *rlist_built = true;
                            rlist.reserve(basis_width);
                            if !qs[c1].is_zero() && !qs[c1].is_ones() { rlist.push(c1); }
                            if c2 != c1 && !qs[c2].is_zero() && !qs[c2].is_ones() { rlist.push(c2); }
                            for ri in 0..recent_len {
                                if rlist.len() >= basis_width { break; }
                                let rq = recent_q[ri];
                                if rq != t && rq != c1 && rq != c2 && !qs[rq].is_zero() && !qs[rq].is_ones() { rlist.push(rq); }
                            }
                            if !rlist.is_empty() { *abasis = AffineBasis::build(&eff, &qs, rlist); }
                        }
                    };

                    // (1) Affine 0 / 1 / 1-wire / multi-wire span (d <= 1)
                    let mut cand_aff: Option<(u8, Vec<usize>, bool)> = None;
                    if ep.is_zero() || ep.eq(&eff) {
                        let c0 = u8::from(ep.eq(&eff) && !ep.is_zero());
                        cand_aff = Some((c0, Vec::new(), retry)); // skip expensive 2nd-chance on rare ep==0
                    } else {
                        let np = p.not();
                        'awit: for (ci, cand) in [&p, &np].iter().enumerate() {
                            let h = cand.hash4(); let sl = h as usize & wmask;
                            for pr in 0..8 {
                                let e = wht[(sl + pr) & wmask];
                                if e.0 == h && qver[e.1] == e.2 && e.1 != t && qs[e.1].eq(cand) {
                                    cand_aff = Some((ci as u8, vec![e.1], true)); break 'awit;
                                }
                            }
                        }
                        if cand_aff.is_none() {
                            ensure_basis(&mut rlist_built, &mut rlist, &mut abasis);
                            if let Some(ref b) = abasis {
                                if let Some((c0, aw)) = b.query(&ep, &eff, &qs, &rlist) {
                                    cand_aff = Some((c0, aw, true));
                                }
                            }
                        }
                    }
                    if let Some((c0, aw, sc)) = cand_aff {
                        cands.push(SatCand { site: i, prio: 0, kind: QKind::Affine, d, c1, c2, t, c0, aw, loan_pos: 0, loan_q: 0, second_chance: sc });
                    }

                    // (2) Fast pre-erase loan0 + loan1 (d == 0, wider lookback)
                    if d == 0 && !ep.is_zero() && !ep.eq(&eff) {
                        let np = p.not();
                        for (ci, cand) in [&p, &np].iter().enumerate() {
                            let h = cand.hash4(); let base = (h as usize & lmask) & !3;
                            for pr in 0..4 {
                                let le = &lht[base + pr];
                                if le.0 == h && le.2 != t && le.1 < i && (i - le.1) <= 32768
                                    && last_zread[t] < le.1 && le.3.eq(cand)
                                {
                                    cands.push(SatCand {
                                        site: i, prio: 1, kind: QKind::LoanAff, d: 0, c1, c2, t,
                                        c0: ci as u8, aw: Vec::new(), loan_pos: le.1, loan_q: le.2, second_chance: true,
                                    });
                                }
                            }
                        }
                        let mut ulist = [0usize; 10]; let mut ulen = 0usize;
                        ulist[ulen] = c1; ulen += 1;
                        if c2 != c1 { ulist[ulen] = c2; ulen += 1; }
                        for ri in 0..recent_len {
                            if ulen >= 10 { break; }
                            let rq = recent_q[ri];
                            if rq != t && rq != c1 && rq != c2 && !qs[rq].is_zero() && !qs[rq].is_ones() { ulist[ulen] = rq; ulen += 1; }
                        }
                        for &u in &ulist[..ulen] {
                            let x = p.xor(&qs[u]); let nx = x.not();
                            for (ci, cand) in [&x, &nx].iter().enumerate() {
                                let h = cand.hash4(); let base = (h as usize & lmask) & !3;
                                for pr in 0..4 {
                                    let le = &lht[base + pr];
                                    if le.0 == h && le.2 != t && le.1 < i && (i - le.1) <= 16384
                                        && last_zread[t] < le.1 && le.3.eq(cand)
                                    {
                                        cands.push(SatCand {
                                            site: i, prio: 1, kind: QKind::LoanAff, d: 0, c1, c2, t,
                                            c0: ci as u8, aw: vec![u], loan_pos: le.1, loan_q: le.2, second_chance: true,
                                        });
                                    }
                                }
                            }
                        }
                    }

                    // (3) Fast uncompute-to-affine -> HMR + CZ (d <= 1)
                    if allow_uncomp && (d <= 1 || deep_uncomp) && !ep.is_zero() && !ep.eq(&eff) && !eff.and(&qs[t]).is_zero() {
                        let mut cand_uncomp: Option<(u8, Vec<usize>)> = None;
                        if et_aft.is_zero() || et_aft.eq(&eff) {
                            cand_uncomp = Some((u8::from(et_aft.eq(&eff)), Vec::new()));
                        } else {
                            let nt = t_aft.not();
                            'wit: for (ci, cand) in [&t_aft, &nt].iter().enumerate() {
                                let h = cand.hash4(); let sl = h as usize & wmask;
                                for pr in 0..8 {
                                    let e = wht[(sl + pr) & wmask];
                                    if e.0 == h && qver[e.1] == e.2 && e.1 != t && qs[e.1].eq(cand) {
                                        cand_uncomp = Some((ci as u8, vec![e.1])); break 'wit;
                                    }
                                }
                            }
                            if cand_uncomp.is_none() {
                                ensure_basis(&mut rlist_built, &mut rlist, &mut abasis);
                                if let Some(ref b) = abasis { cand_uncomp = b.query(&et_aft, &eff, &qs, &rlist); }
                            }
                        }
                        if let Some((c0, aw)) = cand_uncomp {
                            cands.push(SatCand { site: i, prio: 2, kind: QKind::UncompAff, d, c1, c2, t, c0, aw, loan_pos: 0, loan_q: 0, second_chance: true });
                        }
                    }
                }
                qs[t] = t_aft;
                put_wht(t, &qs, &mut qver, &mut wht);
            }
            _ => {}
        }
        if o.q_target != NO_QUBIT && matches!(o.kind, K::X | K::CX | K::CCX | K::Swap) {
            let qt = o.q_target.0 as usize;
            if recent_pos[qt] < 0 {
                if recent_len < capacity { recent_pos[qt] = recent_len as i8; recent_q[recent_len] = qt; recent_len += 1; }
                else {
                    let ev = recent_q[recent_wr]; recent_pos[ev] = -1;
                    recent_q[recent_wr] = qt; recent_pos[qt] = recent_wr as i8;
                    recent_wr = (recent_wr + 1) % capacity;
                }
            }
        }
    }

    // Parallel deterministic SAT proving across available CPU threads
    let n_cands = cands.len();
    let mut proved = vec![false; n_cands];
    let n_threads = std::thread::available_parallelism().map(|x| x.get()).unwrap_or(1).min(8).min(n_cands.max(1));
    let next_idx = std::sync::atomic::AtomicUsize::new(0);
    let ops_ref = &ops;
    let q_in_ref = &q_in;
    let b_in_ref = &b_in;
    let mp_ref = &match_push;
    let cands_ref = &cands;
    let mut per_thread_hits: Vec<Vec<usize>> = vec![Vec::new(); n_threads];
    std::thread::scope(|s| {
        for hits_out in &mut per_thread_hits {
            let next_ref = &next_idx;
            s.spawn(move || {
                let mut ctx = ConeCtx::new(nq, nb);
                loop {
                    let idx = next_ref.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                    if idx >= n_cands { break; }
                    let c = &cands_ref[idx];
                    let (g1, k1, b1, g2, k2, b2) = match c.kind {
                        QKind::Affine => (320, 250, 8192, 1200, 1000, 24576),
                        QKind::LoanAff => (350, 250, 12288, 1200, 1000, 32768),
                        QKind::UncompAff => (400, 400, 12288, 1800, 1500, 32768),
                    };
                    let (g1,k1,b1,g2,k2,b2)=if budget {(4*g1,4*k1,4*b1,4*g2,4*k2,4*b2)} else {(g1,k1,b1,g2,k2,b2)};
                    let mut rc = prove_cone(&mut ctx, ops_ref, q_in_ref, b_in_ref, mp_ref, c.kind, c.site, c.c1, c.c2, c.t, c.c0, &c.aw, c.loan_pos, c.loan_q, g1, k1, b1);
                    if c.second_chance && (rc == -2 || rc == -1) {
                        rc = prove_cone(&mut ctx, ops_ref, q_in_ref, b_in_ref, mp_ref, c.kind, c.site, c.c1, c.c2, c.t, c.c0, &c.aw, c.loan_pos, c.loan_q, g2, k2, b2);
                    }
                    if rc == 1 { hits_out.push(idx); }
                }
            });
        }
    });
    for v in per_thread_hits { for idx in v { proved[idx] = true; } }

    // Apply proven edits deterministically in (site, prio) order with conflict checks
    let mut edits: HashMap<usize, SatEdit> = HashMap::new();
    let mut ins_before: HashMap<usize, Vec<Op>> = HashMap::new();
    let mut loan_ranges: Vec<LoanRec> = Vec::new();
    let mut edit_recs: Vec<EditRec> = Vec::new();
    let mut n_s5_rejected = 0usize;
    let mut next_bit = nb as u64;
    let (mut n_aff, mut n_aff_d1, mut n_loan, mut n_uncomp, mut n_uncomp_d1) = (0usize, 0usize, 0usize, 0usize, 0usize);
    let (mut c_aff, mut c_loan, mut c_uncomp) = (0usize, 0usize, 0usize);

    for (idx, c) in cands.iter().enumerate() {
        match c.prio { 0 => c_aff += 1, 1 => c_loan += 1, _ => c_uncomp += 1 }
        if !proved[idx] || edits.contains_key(&c.site) { continue; }
        let o = &ops[c.site];
        match c.kind {
            QKind::Affine => {
                // S5: an Affine rewrite adds reads of `aw` at the site; never read a wire that a
                // LoanAff currently holds offset by its loan.
                if !c.aw.is_empty() && edit_hits_loan(&loan_ranges, c.site, usize::MAX, &c.aw) {
                    n_s5_rejected += 1;
                    continue;
                }
                if c.c0 == 0 && c.aw.is_empty() {
                    edits.insert(c.site, SatEdit::Delete);
                } else {
                    let mut rep = Vec::with_capacity(c.aw.len() + 1);
                    for &w in &c.aw { let mut rcx = mk(K::CX, o.c_condition); rcx.q_control1 = QubitId(w as u64); rcx.q_target = o.q_target; rep.push(rcx); }
                    if c.c0 == 1 { let mut rx = mk(K::X, o.c_condition); rx.q_target = o.q_target; rep.push(rx); }
                    edits.insert(c.site, SatEdit::Replace(rep));
                    if !c.aw.is_empty() {
                        edit_recs.push(EditRec { site: c.site, t: usize::MAX, aw: c.aw.clone() });
                    }
                }
                n_aff += 1; if c.d == 1 { n_aff_d1 += 1; }
            }
            QKind::LoanAff => {
                let u_opt = c.aw.first().copied().unwrap_or(usize::MAX);
                if ins_before.contains_key(&c.site) || edits.contains_key(&c.loan_pos)
                    || loan_conflicts(&loan_ranges, c.loan_pos, c.site, c.loan_q, c.t, c.c1, c.c2, u_opt)
                { continue; }
                // S5: an earlier Affine/UncompAff edit inside [loan_pos, site] must not share target
                // t (its Hmr would measure the loan offset) or read t through `aw`.
                if edit_recs.iter().any(|r| c.loan_pos <= r.site && r.site <= c.site && (r.t == c.t || r.aw.contains(&c.t))) {
                    n_s5_rejected += 1;
                    continue;
                }
                let mut pre = Vec::with_capacity(2);
                let mut rcx = mk(K::CX, NO_BIT); rcx.q_control1 = QubitId(c.loan_q as u64); rcx.q_target = o.q_target; pre.push(rcx);
                if c.c0 == 1 { let mut rx = mk(K::X, NO_BIT); rx.q_target = o.q_target; pre.push(rx); }
                ins_before.entry(c.loan_pos).or_default().extend(pre);
                if u_opt == usize::MAX {
                    edits.insert(c.site, SatEdit::Delete);
                } else {
                    let mut rcx2 = mk(K::CX, NO_BIT); rcx2.q_control1 = QubitId(u_opt as u64); rcx2.q_target = o.q_target;
                    edits.insert(c.site, SatEdit::Replace(vec![rcx2]));
                }
                loan_ranges.push(LoanRec { lp: c.loan_pos, si: c.site, src: c.loan_q, t: c.t, c1: c.c1, c2: c.c2, u: u_opt });
                n_loan += 1;
            }
            QKind::UncompAff => {
                if edit_hits_loan(&loan_ranges, c.site, c.t, &c.aw) {
                    n_s5_rejected += 1;
                    continue;
                }
                let mf = BitId(next_bit); next_bit += 1;
                let mut rep = Vec::with_capacity(2 * c.aw.len() + 6);
                if o.c_condition != NO_BIT { rep.push(mk(K::PushCondition, o.c_condition)); }
                for &w in &c.aw { let mut cx = mk(K::CX, NO_BIT); cx.q_control1 = QubitId(w as u64); cx.q_target = o.q_target; rep.push(cx); }
                if c.c0 == 1 { let mut x = mk(K::X, NO_BIT); x.q_target = o.q_target; rep.push(x); }
                let mut hm = mk(K::Hmr, NO_BIT); hm.q_target = o.q_target; hm.c_target = mf; rep.push(hm);
                let mut cz = mk(K::CZ, mf); cz.q_control1 = o.q_control1; cz.q_target = o.q_control2; rep.push(cz);
                if c.c0 == 1 { let mut x = mk(K::X, NO_BIT); x.q_target = o.q_target; rep.push(x); }
                for &w in c.aw.iter().rev() { let mut cx = mk(K::CX, NO_BIT); cx.q_control1 = QubitId(w as u64); cx.q_target = o.q_target; rep.push(cx); }
                if o.c_condition != NO_BIT { rep.push(mk(K::PopCondition, NO_BIT)); }
                edits.insert(c.site, SatEdit::Replace(rep));
                edit_recs.push(EditRec { site: c.site, t: c.t, aw: c.aw.clone() });
                n_uncomp += 1; if c.d == 1 { n_uncomp_d1 += 1; }
            }
        }
    }

    eprintln!("post_e1_sat::cdcl_sat: aff={n_aff} (d1={n_aff_d1}, calls={c_aff}) loan={n_loan} (calls={c_loan}) uncomp={n_uncomp} (d1={n_uncomp_d1}, calls={c_uncomp}) s5_rejected={n_s5_rejected}");
    if edits.is_empty() && ins_before.is_empty() { return ops; }
    let mut out = Vec::with_capacity(n + 64);
    for (i, o) in ops.into_iter().enumerate() {
        if let Some(pre) = ins_before.remove(&i) { out.extend(pre); }
        match edits.remove(&i) {
            None => out.push(o),
            Some(SatEdit::Delete) => {}
            Some(SatEdit::Replace(v)) => out.extend(v),
        }
    }
    out
}

/* =========================================================================
 * Public Wave 2A+2B Pipeline Driver (ΔQ = 0, exact semantics, fast)
 * ========================================================================= */

pub(super) fn apply_wave2a(mut ops: Vec<Op>) -> Vec<Op> {
    // Round 1: virtual wire SWAP elision + multi-wire X-basis measurement absorption (-50 T)
    ops = pass_swap_elide(ops);
    let (ops2, _) = pass_mabsorb_multi(ops);
    ops = cond_zero_fast(ops2);
    ops = pass_o1_cancel_fast(ops);

    // Round 2: symbolic constant-HMR zero-forcing + DAG-cut peak shave -> unlocks more mabsorb (-24 T)
    let (ops2, zf) = pass_sym_zf_and_shave(ops);
    ops = if zf > 0 { cond_zero_fast(ops2) } else { ops2 };
    for _ in 0..3 {
        ops = pass_swap_elide(ops);
        let (ops2, saved) = pass_mabsorb_multi(ops);
        ops = cond_zero_fast(ops2);
        ops = pass_o1_cancel_fast(ops);
        if saved == 0 { break; }
    }

    // Round 3 (Wave 2B): early-death reset/Hmr hoisting -> unlocks exact late-copy holds (-15 T)
    ops = pass_hoist_resets(ops);
    ops = cond_zero_fast(ops);
    ops = super::hold_pass::exact_final_pass(ops);
    if super::probe("hold") {
        let clock=std::time::Instant::now(); ops=super::hold_pass::hold_pass_loans_flat(ops);
        eprintln!("hold loan wall {:.3}",clock.elapsed().as_secs_f64());
    }
    ops = pass_swap_elide(ops);
    let (ops2, saved) = pass_mabsorb_multi(ops);
    ops = if saved > 0 { cond_zero_fast(ops2) } else { ops2 };

    // Round 4 (Wave 2B): parallel 1-UIP CDCL SAT (d<=1, AffineBasis, 32k loan, wire-conflict, uncomp_aff)
    ops = pass_cdcl_sat(ops);
    ops = cond_zero_fast(ops);
    ops = pass_swap_elide(ops);
    let (ops2, saved) = pass_mabsorb_multi(ops);
    ops = if saved > 0 { cond_zero_fast(ops2) } else { ops2 };
    ops = pass_o1_cancel_fast(ops);
    ops = cond_zero_fast(ops);
    ops
}
