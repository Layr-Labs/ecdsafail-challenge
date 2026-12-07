//! General-purpose post-E1_RARE exact Toffoli optimizer (`ΔQ = 0`).
//!
//! Preserves any trailing 96-op `X` tail-nonce suffix verbatim and composes:
//!   1. `pass_cond`: constant classical-bit propagation, dead-op deletion,
//!      unconditioning, empty `PUSH+POP` removal, `POP;PUSH` coalescing, and
//!      small-block `PUSH(b)...POP` condition folding.
//!   2. `pass_zero`: computational-basis `|0⟩`/`|1⟩` propagation on ancillas and
//!      reset wires, `CCX`/`CCZ`/`CX`/`CZ`/`Z`/`SWAP` simplification, and
//!      zero-forcing of constant-wire `HMR` measurements (`|0⟩`/`|1⟩` -> `BitStore0`).
//!   3. `pass_o1_cancel`: O(1) commuting self-inverse gate cancellation.
//!   4. Existing exact passes unlocked by (1)-(3): 7-atom truth/witness
//!      simplification (`truth_simplify::simplify_post_e1`), carry-top
//!      reconditioning (`sqtop_pass`), parity-span phase repair (`pscan`),
//!      and dup-loan flat late-copy product holds (`hold_pass::hold_pass_loans_flat`).
//!   5. `census::cut`: an APPROXIMATE step. It deletes or downgrades the CCX and CCZ gates
//!      that never fire on a 4.2M-shot census of the final stream, priced against a failure budget.
//!      Then (1) and (3) run again.

mod census;

use std::collections::HashMap;
use crate::circuit::{BitId, Op, OperationType as K, NO_BIT, NO_QUBIT, NO_REG};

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

fn find_input_slots(ops: &[Op]) -> (Vec<bool>, HashMap<u64, bool>) {
    let mut nq = 0usize;
    for o in ops { for q in [o.q_control2, o.q_control1, o.q_target] { if q != NO_QUBIT { nq = nq.max(q.0 as usize + 1); } } }
    let (mut q_in, mut b_in, mut saw, mut qregs, mut seq) = (vec![false; nq], HashMap::new(), false, Vec::with_capacity(2), 0u64);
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
                if o.c_target != NO_BIT { b_in.insert(o.c_target.0, true); }
            }
            _ => {}
        }
    }
    if !saw {
        q_in.fill(true);
        for o in ops { for b in [o.c_target, o.c_condition] { if b != NO_BIT { b_in.insert(b.0, true); } } }
    }
    (q_in, b_in)
}

#[inline]
fn get_cbit(cbit: &HashMap<u64, Val>, b_in: &HashMap<u64, bool>, b: BitId) -> Val {
    cbit.get(&b.0).copied().unwrap_or_else(|| if b_in.contains_key(&b.0) { Val::Unk } else { Val::Zero })
}

fn update_cbit(cbit: &mut HashMap<u64, Val>, b_in: &HashMap<u64, bool>, op: &Op, eff: Val) {
    if op.c_target == NO_BIT { return; }
    let cur = get_cbit(cbit, b_in, op.c_target);
    let next = match op.kind {
        K::Hmr => Val::Unk,
        K::BitStore0 => if eff == Val::One || cur == Val::Zero { Val::Zero } else { Val::Unk },
        K::BitStore1 => if eff == Val::One || cur == Val::One { Val::One } else { Val::Unk },
        K::BitInvert => flip_val(cur, eff),
        _ => return,
    };
    cbit.insert(op.c_target.0, next);
}

fn pass_cond(ops: Vec<Op>) -> Vec<Op> {
    if ops.is_empty() { return ops; }
    let (_, b_in) = find_input_slots(&ops);
    let (mut cbit, mut tmp, mut stack, mut base) = (HashMap::new(), Vec::with_capacity(ops.len()), Vec::new(), Val::One);
    for mut op in ops {
        match op.kind {
            K::PushCondition => {
                let bv = get_cbit(&cbit, &b_in, op.c_condition);
                stack.push((base, bv == Val::One));
                if bv != Val::One { base = tri_and(base, bv); tmp.push(op); }
            }
            K::PopCondition => {
                if let Some((prev, elided)) = stack.pop() { base = prev; if elided { continue; } }
                tmp.push(op);
            }
            k if !supports_cond(k) => tmp.push(op),
            _ => {
                let op_c = if op.c_condition == NO_BIT { Val::One } else { get_cbit(&cbit, &b_in, op.c_condition) };
                let eff = tri_and(base, op_c);
                if eff == Val::Zero { continue; }
                if op.c_condition != NO_BIT && op_c == Val::One { op.c_condition = NO_BIT; }
                update_cbit(&mut cbit, &b_in, &op, eff);
                tmp.push(op);
            }
        }
    }
    let (mut out, mut frames, mut last_pop): (Vec<Op>, Vec<(BitId, usize, bool)>, Option<(BitId, usize, bool)>) =
        (Vec::with_capacity(tmp.len()), Vec::new(), None);
    for op in tmp {
        match op.kind {
            K::PushCondition => {
                if let Some((lb, lp, lbw)) = last_pop.take() {
                    if !lbw && lb == op.c_condition && out.last().is_some_and(|x| x.kind == K::PopCondition) {
                        out.pop(); frames.push((lb, lp, false)); continue;
                    }
                }
                frames.push((op.c_condition, out.len(), false)); out.push(op);
            }
            K::PopCondition => {
                last_pop = None;
                let frame = frames.pop();
                if out.last().is_some_and(|x| x.kind == K::PushCondition) { out.pop(); continue; }
                if out.len() >= 2 && out[out.len() - 2].kind == K::PushCondition
                    && supports_cond(out[out.len() - 1].kind) && out[out.len() - 1].c_condition == NO_BIT
                {
                    let mut inner = out.pop().unwrap(); inner.c_condition = out.pop().unwrap().c_condition; out.push(inner); continue;
                }
                if let Some((cb, pos, bw)) = frame {
                    let len = out.len().saturating_sub(pos + 1);
                    if !bw && pos < out.len() && out[pos].kind == K::PushCondition && (2..=16).contains(&len)
                        && out[pos + 1..].iter().all(|x| supports_cond(x.kind) && x.c_condition == NO_BIT && !matches!(x.kind, K::CCX | K::CCZ | K::Hmr))
                    {
                        for j in pos..out.len() - 1 { let mut x = out[j + 1]; x.c_condition = cb; out[j] = x; }
                        out.pop(); continue;
                    }
                }
                out.push(op); last_pop = frame;
            }
            _ => {
                last_pop = None;
                if writes_bit(op.kind) && op.c_target != NO_BIT { for f in &mut frames { if f.0 == op.c_target { f.2 = true; } } }
                out.push(op);
            }
        }
    }
    out
}

fn pass_zero(ops: Vec<Op>) -> (Vec<Op>, usize) {
    if ops.is_empty() { return (ops, 0); }
    let (q_in, b_in) = find_input_slots(&ops);
    let mut qs: Vec<Val> = q_in.iter().map(|&i| if i { Val::Unk } else { Val::Zero }).collect();
    let (mut cbit, mut out, mut stack, mut base, mut forced) = (HashMap::new(), Vec::with_capacity(ops.len()), Vec::new(), Val::One, 0usize);
    let mk = |kind: K, cc: BitId| { let mut o = Op::empty(); o.kind = kind; o.c_condition = cc; o };
    for op in ops {
        match op.kind {
            K::PushCondition => { let bv = get_cbit(&cbit, &b_in, op.c_condition); stack.push(base); base = tri_and(base, bv); out.push(op); continue; }
            K::PopCondition => { if let Some(p) = stack.pop() { base = p; } out.push(op); continue; }
            k if !supports_cond(k) => { out.push(op); continue; }
            _ => {}
        }
        let eff = tri_and(base, if op.c_condition == NO_BIT { Val::One } else { get_cbit(&cbit, &b_in, op.c_condition) });
        if eff == Val::Zero { continue; }
        match op.kind {
            K::CCX => {
                let (c1, c2, t) = (op.q_control1, op.q_control2, op.q_target);
                let (s1, s2) = (qs[c1.0 as usize], qs[c2.0 as usize]);
                if s1 == Val::Zero || s2 == Val::Zero { continue; }
                if s1 == Val::One && s2 == Val::One {
                    let mut r = mk(K::X, op.c_condition); r.q_target = t; out.push(r); qs[t.0 as usize] = flip_val(qs[t.0 as usize], eff);
                } else if s1 == Val::One || s2 == Val::One || c1 == c2 {
                    let mut r = mk(K::CX, op.c_condition); r.q_control1 = if s1 == Val::One { c2 } else { c1 }; r.q_target = t; out.push(r); qs[t.0 as usize] = Val::Unk;
                } else { out.push(op); qs[t.0 as usize] = Val::Unk; }
            }
            K::CX => match qs[op.q_control1.0 as usize] {
                Val::Zero => continue,
                Val::One => { let mut r = mk(K::X, op.c_condition); r.q_target = op.q_target; out.push(r); let ti = op.q_target.0 as usize; qs[ti] = flip_val(qs[ti], eff); }
                Val::Unk => { out.push(op); qs[op.q_target.0 as usize] = Val::Unk; }
            },
            K::X => { out.push(op); let ti = op.q_target.0 as usize; qs[ti] = flip_val(qs[ti], eff); }
            K::Z => if qs[op.q_target.0 as usize] != Val::Zero { out.push(op); },
            K::CZ => {
                let (c1, t) = (op.q_control1, op.q_target);
                let (s1, st) = (qs[c1.0 as usize], qs[t.0 as usize]);
                if s1 == Val::Zero || st == Val::Zero { continue; }
                if s1 == Val::One && st == Val::One { out.push(mk(K::Neg, op.c_condition)); }
                else if s1 == Val::One || st == Val::One || c1 == t { let mut r = mk(K::Z, op.c_condition); r.q_target = if s1 == Val::One { t } else { c1 }; out.push(r); }
                else { out.push(op); }
            }
            K::CCZ => {
                let (mut rem, mut n_rem, mut z) = ([NO_QUBIT; 3], 0usize, false);
                for q in [op.q_control1, op.q_control2, op.q_target] {
                    match qs[q.0 as usize] { Val::Zero => { z = true; break; } Val::One => {} Val::Unk => if !rem[..n_rem].contains(&q) { rem[n_rem] = q; n_rem += 1; } }
                }
                if z { continue; }
                match n_rem {
                    0 => out.push(mk(K::Neg, op.c_condition)),
                    1 => { let mut r = mk(K::Z, op.c_condition); r.q_target = rem[0]; out.push(r); }
                    2 => { let mut r = mk(K::CZ, op.c_condition); r.q_control1 = rem[0]; r.q_target = rem[1]; out.push(r); }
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
                if !b_in.contains_key(&op.c_target.0) && matches!(st, Val::Zero | Val::One) {
                    if st == Val::One { let mut rx = mk(K::X, op.c_condition); rx.q_target = op.q_target; out.push(rx); }
                    let mut bs0 = mk(K::BitStore0, op.c_condition); bs0.c_target = op.c_target; out.push(bs0); forced += 1;
                    if eff == Val::One { qs[ti] = Val::Zero; } else if st != Val::Zero { qs[ti] = Val::Unk; }
                    update_cbit(&mut cbit, &b_in, &bs0, eff);
                } else {
                    out.push(op);
                    if eff == Val::One { qs[ti] = Val::Zero; } else if qs[ti] != Val::Zero { qs[ti] = Val::Unk; }
                    update_cbit(&mut cbit, &b_in, &op, eff);
                }
            }
            K::BitStore0 | K::BitStore1 | K::BitInvert => { out.push(op); update_cbit(&mut cbit, &b_in, &op, eff); }
            _ => out.push(op),
        }
    }
    (out, forced)
}

fn pass_o1_cancel(mut ops: Vec<Op>) -> Vec<Op> {
    let mut nq = 0usize;
    for o in &ops { for q in [o.q_control2, o.q_control1, o.q_target] { if q != NO_QUBIT { nq = nq.max(q.0 as usize + 1); } } }
    if nq == 0 || ops.len() < 2 { return ops; }
    for _ in 0..8 {
        let (mut wv, mut cv, mut tv, mut bv) = (vec![0u32; nq], vec![0u32; nq], vec![0u32; nq], HashMap::<u64, u32>::new());
        let (mut tab, mut del, mut stk, mut canc) = (HashMap::<(u8, u64, u64, u64, u64), (usize, u32, u32, u32, u32, u32)>::new(), vec![false; ops.len()], 1u32, 0usize);
        for (i, &o) in ops.iter().enumerate() {
            match o.kind {
                K::PushCondition | K::PopCondition | K::Register | K::AppendToRegister | K::DebugPrint => { stk = stk.wrapping_add(1); if tab.len() > 65536 { tab.clear(); } }
                K::BitStore0 | K::BitStore1 | K::BitInvert => { *bv.entry(o.c_target.0).or_insert(0) += 1; }
                K::Hmr | K::R => { let t = o.q_target.0 as usize; wv[t] += 1; cv[t] += 1; tv[t] += 1; if o.kind == K::Hmr { *bv.entry(o.c_target.0).or_insert(0) += 1; } }
                K::Neg | K::X | K::Z | K::CX | K::CZ | K::Swap | K::CCX | K::CCZ => {
                    let (key, v0, v1, v2) = match o.kind {
                        K::Neg => ((0, 0, 0, 0, o.c_condition.0), 0, 0, 0),
                        K::X => ((1, o.q_target.0, 0, 0, o.c_condition.0), cv[o.q_target.0 as usize], 0, 0),
                        K::Z => ((2, o.q_target.0, 0, 0, o.c_condition.0), wv[o.q_target.0 as usize], 0, 0),
                        K::CX => ((3, o.q_control1.0, o.q_target.0, 0, o.c_condition.0), wv[o.q_control1.0 as usize], cv[o.q_target.0 as usize], 0),
                        K::CZ => { let (a, b) = (o.q_control1.0.min(o.q_target.0), o.q_control1.0.max(o.q_target.0)); ((4, a, b, 0, o.c_condition.0), wv[a as usize], wv[b as usize], 0) }
                        K::Swap => { let (a, b) = (o.q_control1.0.min(o.q_target.0), o.q_control1.0.max(o.q_target.0)); ((5, a, b, 0, o.c_condition.0), tv[a as usize], tv[b as usize], 0) }
                        K::CCX => { let (a, b) = (o.q_control1.0.min(o.q_control2.0), o.q_control1.0.max(o.q_control2.0)); ((6, a, b, o.q_target.0, o.c_condition.0), wv[a as usize], wv[b as usize], cv[o.q_target.0 as usize]) }
                        K::CCZ => { let mut xs = [o.q_control1.0, o.q_control2.0, o.q_target.0]; xs.sort_unstable(); ((7, xs[0], xs[1], xs[2], o.c_condition.0), wv[xs[0] as usize], wv[xs[1] as usize], wv[xs[2] as usize]) }
                        _ => unreachable!(),
                    };
                    let bcv = if o.c_condition == NO_BIT { 0 } else { *bv.get(&o.c_condition.0).unwrap_or(&0) };
                    if tab.get(&key).is_some_and(|&(_pi, ps, p0, p1, p2, pb)| ps == stk && p0 == v0 && p1 == v1 && p2 == v2 && pb == bcv) {
                        let pi = tab.remove(&key).unwrap().0; del[pi] = true; del[i] = true; canc += 2;
                    } else { tab.insert(key, (i, stk, v0, v1, v2, bcv)); }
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

fn cond_and_zero(ops: Vec<Op>) -> Vec<Op> {
    let ops = pass_cond(ops);
    let (ops, forced) = pass_zero(ops);
    if forced > 0 { pass_cond(ops) } else { ops }
}

fn with_env<T>(key: &str, val: &str, f: impl FnOnce() -> T) -> T {
    let prev = std::env::var(key).ok();
    std::env::set_var(key, val);
    let r = f();
    match prev { Some(v) => std::env::set_var(key, v), None => std::env::remove_var(key) }
    r
}

pub(super) fn apply(mut ops: Vec<Op>) -> Vec<Op> {
    let tail = if ops.len() >= 96 && ops[ops.len() - 96..].iter().all(|o| o.kind == K::X && o.c_condition == NO_BIT) {
        Some(ops.split_off(ops.len() - 96))
    } else { None };
    let mut ops = super::post_e1_sat::cond_zero_fast(ops);
    ops = super::post_e1_sat::pass_o1_cancel_fast(ops);
    ops = super::post_e1_sat::cond_zero_fast(ops);
    ops = super::truth_simplify::simplify_post_e1(ops);
    ops = super::post_e1_sat::cond_zero_fast(ops);
    ops = with_env("SL_SQTOP", "1", || super::sqtop_pass::run(ops));
    ops = super::post_e1_sat::cond_zero_fast(ops);
    ops = super::post_e1_sat::pass_o1_cancel_fast(ops);
    ops = super::post_e1_sat::apply_wave2a(ops);
    ops = census::cut(ops);
    ops = super::post_e1_sat::cond_zero_fast(ops);
    ops = super::post_e1_sat::pass_o1_cancel_fast(ops);
    if let Some(t) = tail { ops.extend(t); }
    ops
}
