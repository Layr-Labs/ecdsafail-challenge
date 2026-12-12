//! Pure-Rust, zero-dependency post-emit quantum circuit optimizer (`ΔQ = 0`).
//!
//! Operates on a compact 24-byte `COp` representation with two ping-pong
//! buffers (eliminating per-pass `mmap`/page-fault overhead) and preserves any
//! trailing 96-op unconditional `X` Fiat-Shamir tail-nonce suffix verbatim.
//!
//! Composed exact, phase-clean, reversible passes:
//!   1. `pass_cond`        — constant cbit propagation, dead-op deletion, unconditioning,
//!                           empty PUSH+POP removal, POP;PUSH coalescing, small-block folding
//!   2. `pass_zero`        — computational-basis `|0⟩`/`|1⟩` propagation & constant HMR zero-forcing
//!   3. `pass_mabsorb_k3a` — write-only XOR-window measurement absorption (`CCX -> CZ`)
//!   4. `pass_cond_s`      — Lever-s reconditioning of `|0⟩`-target CCXs under common condition bit
//!   5. `pass_o1_cancel`   — O(1) commuting self-inverse gate cancellation
//!   6. `pass_hold_dups`   — O(1) flat-product `SymVal` degenerate CCX, 1-wire live dup, HMR zero-force
//!   7. `pass_hp3_holds`   — zero-extra-qubit HP3 product holds (late-copy, gone-fallback, chaining)
//!   8. `pass_carry_defer` — exact Bit-0 Gidney carry-chain uncompute deferral (full + partial)
//!   9. `pass_compact`     — ABI-preserving live-range qubit & classical-bit compaction
//!  10. Post-compact polish — `pass_swap_elide` + `pass_zero` + `pass_o1_cancel`
//!                           + `pass_pauli_frame` + `pass_lin64` + `pass_cond`

use std::cmp::Reverse;
use std::collections::{BinaryHeap, HashMap};
use std::time::Instant;

use crate::circuit::{BitId, Op, OperationType as K, QubitId, RegisterId, NO_BIT, NO_QUBIT, NO_REG};

const NONE: u32 = u32::MAX;
const NO_R16: u16 = u16::MAX;
const TAIL_NONCE_OPS: usize = 96;
const DIRECT_BIT_LIMIT: u32 = 262_144;
const OCC_BLK: usize = 256;

const K_NEG: u8 = 0;
const K_REG: u8 = 1;
const K_APP: u8 = 2;
const K_BINV: u8 = 3;
const K_BS0: u8 = 4;
const K_BS1: u8 = 5;
const K_X: u8 = 6;
const K_Z: u8 = 7;
const K_CX: u8 = 8;
const K_CZ: u8 = 9;
const K_SWAP: u8 = 10;
const K_R: u8 = 11;
const K_HMR: u8 = 12;
const K_CCX: u8 = 13;
const K_CCZ: u8 = 14;
const K_PUSH: u8 = 15;
const K_POP: u8 = 16;
const K_DBG: u8 = 17;

/// Compact 24-byte internal op (2.33x smaller than `circuit::Op` for L3/DRAM speed).
#[repr(C)]
#[derive(Clone, Copy, PartialEq, Eq)]
struct COp {
    kind: u8,
    _pad: u8,
    r_target: u16,
    c2: u32,
    c1: u32,
    t: u32,
    ct: u32,
    cc: u32,
}

#[inline(always)]
fn mk_cop(kind: u8, cc: u32) -> COp {
    COp { kind, _pad: 0, r_target: NO_R16, c2: NONE, c1: NONE, t: NONE, ct: NONE, cc }
}

fn kind_from_u8(k: u8) -> K {
    match k {
        K_NEG => K::Neg, K_REG => K::Register, K_APP => K::AppendToRegister,
        K_BINV => K::BitInvert, K_BS0 => K::BitStore0, K_BS1 => K::BitStore1,
        K_X => K::X, K_Z => K::Z, K_CX => K::CX, K_CZ => K::CZ, K_SWAP => K::Swap,
        K_R => K::R, K_HMR => K::Hmr, K_CCX => K::CCX, K_CCZ => K::CCZ,
        K_PUSH => K::PushCondition, K_POP => K::PopCondition, _ => K::DebugPrint,
    }
}

fn pack_ops(ops: &[Op]) -> Option<Vec<COp>> {
    let mut out = Vec::with_capacity(ops.len() + 1024);
    for o in ops {
        let cvt_q = |q: QubitId| -> Option<u32> {
            if q == NO_QUBIT { Some(NONE) } else if q.0 < NONE as u64 { Some(q.0 as u32) } else { None }
        };
        let cvt_b = |b: BitId| -> Option<u32> {
            if b == NO_BIT { Some(NONE) } else if b.0 < NONE as u64 { Some(b.0 as u32) } else { None }
        };
        let rt = if o.r_target == NO_REG { NO_R16 } else if o.r_target.0 < NO_R16 as u64 { o.r_target.0 as u16 } else { return None; };
        out.push(COp {
            kind: o.kind as u8, _pad: 0, r_target: rt,
            c2: cvt_q(o.q_control2)?, c1: cvt_q(o.q_control1)?, t: cvt_q(o.q_target)?,
            ct: cvt_b(o.c_target)?, cc: cvt_b(o.c_condition)?,
        });
    }
    Some(out)
}

fn unpack_ops(cops: &[COp], out: &mut Vec<Op>) {
    out.clear();
    out.reserve(cops.len() + TAIL_NONCE_OPS);
    for &c in cops {
        out.push(Op {
            kind: kind_from_u8(c.kind),
            q_control2: if c.c2 == NONE { NO_QUBIT } else { QubitId(c.c2 as u64) },
            q_control1: if c.c1 == NONE { NO_QUBIT } else { QubitId(c.c1 as u64) },
            q_target: if c.t == NONE { NO_QUBIT } else { QubitId(c.t as u64) },
            c_target: if c.ct == NONE { NO_BIT } else { BitId(c.ct as u64) },
            c_condition: if c.cc == NONE { NO_BIT } else { BitId(c.cc as u64) },
            r_target: if c.r_target == NO_R16 { NO_REG } else { RegisterId(c.r_target as u64) },
        });
    }
}

#[inline(always)]
fn supports_cond(k: u8) -> bool {
    !matches!(k, K_DBG | K_REG | K_APP | K_PUSH | K_POP)
}

#[inline(always)]
fn writes_bit(k: u8) -> bool {
    matches!(k, K_HMR | K_BS0 | K_BS1 | K_BINV)
}

#[inline(always)]
fn op_touches_q(o: &COp, q: u32) -> bool {
    o.c2 == q || o.c1 == q || o.t == q
}

#[inline(always)]
fn op_writes_q(o: &COp, q: u32) -> bool {
    match o.kind {
        K_X | K_CX | K_CCX | K_R | K_HMR => o.t == q,
        K_SWAP => o.t == q || o.c1 == q,
        _ => false,
    }
}

#[inline(always)]
fn mix64(mut x: u64) -> u64 {
    x = x.wrapping_add(0x9E37_79B9_7F4A_7C15);
    x = (x ^ (x >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    x = (x ^ (x >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    x ^ (x >> 31)
}

fn bounds_qb(ops: &[COp]) -> (usize, u32) {
    let (mut nq, mut nb) = (0u32, 0u32);
    for o in ops {
        if o.c2 != NONE && o.c2 + 1 > nq { nq = o.c2 + 1; }
        if o.c1 != NONE && o.c1 + 1 > nq { nq = o.c1 + 1; }
        if o.t != NONE && o.t + 1 > nq { nq = o.t + 1; }
        if o.ct != NONE && o.ct + 1 > nb { nb = o.ct + 1; }
        if o.cc != NONE && o.cc + 1 > nb { nb = o.cc + 1; }
    }
    (nq as usize, nb)
}

fn has_tail_nonce(ops: &[Op]) -> bool {
    if ops.len() < TAIL_NONCE_OPS {
        return false;
    }
    let tail = &ops[ops.len() - TAIL_NONCE_OPS..];
    tail.chunks_exact(2).all(|pair| {
        let (a, b) = (&pair[0], &pair[1]);
        a.kind == K::X
            && b.kind == K::X
            && a.c_condition == NO_BIT
            && b.c_condition == NO_BIT
            && a.q_target == b.q_target
            && a.q_target.0 <= 1
    })
}

// =========================================================================
// O(1) Direct-Mapped BitId Mapper (zero HashMap when bit IDs < 262,144)
// =========================================================================

enum BitMap {
    Direct { count: usize },
    Hashed { keys: Vec<u32>, vals: Vec<u32>, dense_to_id: Vec<u32>, mask: usize, count: usize },
}

impl BitMap {
    fn build(ops: &[COp], nb_raw: u32) -> Self {
        if nb_raw <= DIRECT_BIT_LIMIT {
            return BitMap::Direct { count: nb_raw as usize };
        }
        let mut set = HashMap::<u32, u32>::with_capacity(4096);
        let mut dense_to_id = Vec::with_capacity(4096);
        for o in ops {
            for b in [o.ct, o.cc] {
                if b != NONE {
                    set.entry(b).or_insert_with(|| {
                        let id = dense_to_id.len() as u32;
                        dense_to_id.push(b);
                        id
                    });
                }
            }
        }
        let count = dense_to_id.len();
        let cap = (count * 2 + 16).next_power_of_two();
        let mask = cap - 1;
        let mut keys = vec![NONE; cap];
        let mut vals = vec![NONE; cap];
        for (id, &raw) in dense_to_id.iter().enumerate() {
            let mut s = (mix64(raw as u64) as usize) & mask;
            while keys[s] != NONE { s = (s + 1) & mask; }
            keys[s] = raw; vals[s] = id as u32;
        }
        BitMap::Hashed { keys, vals, dense_to_id, mask, count }
    }
    #[inline(always)]
    fn count(&self) -> usize {
        match self { BitMap::Direct { count } => *count, BitMap::Hashed { count, .. } => *count }
    }
    #[inline(always)]
    fn get(&self, b: u32) -> u32 {
        if b == NONE { return NONE; }
        match self {
            BitMap::Direct { count } => if (b as usize) < *count { b } else { NONE },
            BitMap::Hashed { keys, vals, mask, count, .. } => {
                if *count == 0 { return NONE; }
                let mut s = (mix64(b as u64) as usize) & *mask;
                loop {
                    let k = keys[s];
                    if k == b { return vals[s]; }
                    if k == NONE { return NONE; }
                    s = (s + 1) & *mask;
                }
            }
        }
    }
    #[inline(always)]
    fn raw_id(&self, db: usize) -> u32 {
        match self { BitMap::Direct { .. } => db as u32, BitMap::Hashed { dense_to_id, .. } => dense_to_id[db] }
    }
}

fn find_abi_slots(ops: &[COp], nq: usize, bmap: &BitMap) -> (Vec<bool>, Vec<bool>, bool) {
    let mut q_abi = vec![false; nq];
    let mut b_abi = vec![false; bmap.count()];
    let mut saw = false;
    for o in ops {
        if o.kind == K_APP {
            saw = true;
            if o.t != NONE && (o.t as usize) < nq { q_abi[o.t as usize] = true; }
            if o.ct != NONE {
                let db = bmap.get(o.ct);
                if db != NONE { b_abi[db as usize] = true; }
            }
        }
    }
    if !saw { q_abi.fill(true); b_abi.fill(true); }
    (q_abi, b_abi, saw)
}

// =========================================================================
// Pass 1: Constant CBit Propagation & Condition Folding (`pass_cond`)
// =========================================================================

#[derive(Clone, Copy, PartialEq, Eq)]
enum Tri { Zero, One, Unk }

#[inline(always)]
fn tri_and(a: Tri, b: Tri) -> Tri {
    match (a, b) { (Tri::Zero, _) | (_, Tri::Zero) => Tri::Zero, (Tri::One, Tri::One) => Tri::One, _ => Tri::Unk }
}
#[inline(always)]
fn tri_flip(v: Tri, eff: Tri) -> Tri {
    if eff != Tri::One { Tri::Unk } else { match v { Tri::Zero => Tri::One, Tri::One => Tri::Zero, Tri::Unk => Tri::Unk } }
}
#[inline(always)]
fn update_tri_cbit(cbit: &mut [Tri], bmap: &BitMap, op: &COp, eff: Tri) {
    if op.ct == NONE { return; }
    let db = bmap.get(op.ct);
    if db == NONE { return; }
    let idx = db as usize;
    let cur = cbit[idx];
    cbit[idx] = match op.kind {
        K_HMR => Tri::Unk,
        K_BS0 => if eff == Tri::One || cur == Tri::Zero { Tri::Zero } else { Tri::Unk },
        K_BS1 => if eff == Tri::One || cur == Tri::One { Tri::One } else { Tri::Unk },
        K_BINV => tri_flip(cur, eff),
        _ => cur,
    };
}

fn pass_cond(ops: &mut Vec<COp>, out: &mut Vec<COp>) {
    if ops.is_empty() { return; }
    let (nq, nb_raw) = bounds_qb(ops);
    let bmap = BitMap::build(ops, nb_raw);
    let (_, b_abi, _) = find_abi_slots(ops, nq, &bmap);
    let mut cbit: Vec<Tri> = b_abi.iter().map(|&a| if a { Tri::Unk } else { Tri::Zero }).collect();

    // In-place pass A: constant cbit propagation + dead-op delete + uncondition
    let mut w = 0usize;
    let mut stack: Vec<(Tri, bool)> = Vec::with_capacity(32);
    let mut base = Tri::One;
    for i in 0..ops.len() {
        let mut op = ops[i];
        match op.kind {
            K_PUSH => {
                let db = bmap.get(op.cc);
                let bv = if db != NONE { cbit[db as usize] } else { Tri::Unk };
                stack.push((base, bv == Tri::One));
                if bv != Tri::One { base = tri_and(base, bv); ops[w] = op; w += 1; }
            }
            K_POP => {
                if let Some((prev, elided)) = stack.pop() { base = prev; if elided { continue; } }
                ops[w] = op; w += 1;
            }
            k if !supports_cond(k) => { ops[w] = op; w += 1; }
            _ => {
                let op_c = if op.cc == NONE { Tri::One } else {
                    let db = bmap.get(op.cc);
                    if db != NONE { cbit[db as usize] } else { Tri::Unk }
                };
                let eff = tri_and(base, op_c);
                if eff == Tri::Zero { continue; }
                if op.cc != NONE && op_c == Tri::One { op.cc = NONE; }
                update_tri_cbit(&mut cbit, &bmap, &op, eff);
                ops[w] = op; w += 1;
            }
        }
    }
    ops.truncate(w);

    // Pass B (into ping-pong `out`): empty PUSH+POP, POP;PUSH coalescing, small-block fold
    out.clear();
    let mut frames: Vec<(u32, usize, bool)> = Vec::with_capacity(32);
    let mut last_pop: Option<(u32, usize, bool)> = None;
    for &op in ops.iter() {
        match op.kind {
            K_PUSH => {
                if let Some((lb, lp, lbw)) = last_pop.take() {
                    if !lbw && lb == op.cc && out.last().is_some_and(|x| x.kind == K_POP) {
                        out.pop(); frames.push((lb, lp, false)); continue;
                    }
                }
                frames.push((op.cc, out.len(), false)); out.push(op);
            }
            K_POP => {
                last_pop = None;
                let frame = frames.pop();
                if out.last().is_some_and(|x| x.kind == K_PUSH) { out.pop(); continue; }
                if out.len() >= 2 && out[out.len() - 2].kind == K_PUSH
                    && supports_cond(out[out.len() - 1].kind) && out[out.len() - 1].cc == NONE
                {
                    let mut inner = out.pop().unwrap();
                    inner.cc = out.pop().unwrap().cc;
                    out.push(inner); continue;
                }
                if let Some((cb, pos, bw)) = frame {
                    let len = out.len().saturating_sub(pos + 1);
                    if !bw && pos < out.len() && out[pos].kind == K_PUSH && (2..=16).contains(&len)
                        && out[pos + 1..].iter().all(|x| supports_cond(x.kind) && x.cc == NONE && !matches!(x.kind, K_CCX | K_CCZ | K_HMR))
                    {
                        for j in pos..out.len() - 1 { let mut x = out[j + 1]; x.cc = cb; out[j] = x; }
                        out.pop(); continue;
                    }
                }
                out.push(op); last_pop = frame;
            }
            _ => {
                last_pop = None;
                if writes_bit(op.kind) && op.ct != NONE {
                    for f in &mut frames { if f.0 == op.ct { f.2 = true; } }
                }
                out.push(op);
            }
        }
    }
    std::mem::swap(ops, out);
}

// =========================================================================
// Pass 2: Computational-Basis Constant Propagation (`pass_zero`)
// =========================================================================

fn pass_zero(ops: &mut Vec<COp>, out: &mut Vec<COp>) -> usize {
    if ops.is_empty() { return 0; }
    let (nq, nb_raw) = bounds_qb(ops);
    let bmap = BitMap::build(ops, nb_raw);
    let (q_abi, b_abi, _) = find_abi_slots(ops, nq, &bmap);

    let mut qs: Vec<Tri> = q_abi.iter().map(|&a| if a { Tri::Unk } else { Tri::Zero }).collect();
    let mut cbit: Vec<Tri> = b_abi.iter().map(|&a| if a { Tri::Unk } else { Tri::Zero }).collect();
    out.clear();
    let mut stack: Vec<Tri> = Vec::with_capacity(32);
    let mut base = Tri::One;
    let mut forced = 0usize;

    for &op in ops.iter() {
        match op.kind {
            K_PUSH => {
                let db = bmap.get(op.cc);
                let bv = if db != NONE { cbit[db as usize] } else { Tri::Unk };
                stack.push(base); base = tri_and(base, bv); out.push(op); continue;
            }
            K_POP => { if let Some(p) = stack.pop() { base = p; } out.push(op); continue; }
            k if !supports_cond(k) => { out.push(op); continue; }
            _ => {}
        }
        let op_c = if op.cc == NONE { Tri::One } else {
            let db = bmap.get(op.cc);
            if db != NONE { cbit[db as usize] } else { Tri::Unk }
        };
        let eff = tri_and(base, op_c);
        if eff == Tri::Zero { continue; }
        match op.kind {
            K_CCX => {
                let (c1, c2, t) = (op.c1, op.c2, op.t);
                let (s1, s2) = (qs[c1 as usize], qs[c2 as usize]);
                if s1 == Tri::Zero || s2 == Tri::Zero { continue; }
                if s1 == Tri::One && s2 == Tri::One {
                    let mut r = mk_cop(K_X, op.cc); r.t = t; out.push(r);
                    qs[t as usize] = tri_flip(qs[t as usize], eff);
                } else if s1 == Tri::One || s2 == Tri::One || c1 == c2 {
                    let mut r = mk_cop(K_CX, op.cc); r.c1 = if s1 == Tri::One { c2 } else { c1 }; r.t = t; out.push(r);
                    qs[t as usize] = Tri::Unk;
                } else { out.push(op); qs[t as usize] = Tri::Unk; }
            }
            K_CX => match qs[op.c1 as usize] {
                Tri::Zero => continue,
                Tri::One => {
                    let mut r = mk_cop(K_X, op.cc); r.t = op.t; out.push(r);
                    qs[op.t as usize] = tri_flip(qs[op.t as usize], eff);
                }
                Tri::Unk => { out.push(op); qs[op.t as usize] = Tri::Unk; }
            },
            K_X => { out.push(op); qs[op.t as usize] = tri_flip(qs[op.t as usize], eff); }
            K_Z => { if qs[op.t as usize] != Tri::Zero { out.push(op); } }
            K_CZ => {
                let (c1, t) = (op.c1, op.t);
                let (s1, st) = (qs[c1 as usize], qs[t as usize]);
                if s1 == Tri::Zero || st == Tri::Zero { continue; }
                if s1 == Tri::One && st == Tri::One { out.push(mk_cop(K_NEG, op.cc)); }
                else if s1 == Tri::One || st == Tri::One || c1 == t {
                    let mut r = mk_cop(K_Z, op.cc); r.t = if s1 == Tri::One { t } else { c1 }; out.push(r);
                } else { out.push(op); }
            }
            K_CCZ => {
                let mut rem = [NONE; 3]; let mut n_rem = 0usize; let mut z = false;
                for q in [op.c1, op.c2, op.t] {
                    match qs[q as usize] {
                        Tri::Zero => { z = true; break; }
                        Tri::One => {}
                        Tri::Unk => if !rem[..n_rem].contains(&q) { rem[n_rem] = q; n_rem += 1; }
                    }
                }
                if z { continue; }
                match n_rem {
                    0 => out.push(mk_cop(K_NEG, op.cc)),
                    1 => { let mut r = mk_cop(K_Z, op.cc); r.t = rem[0]; out.push(r); }
                    2 => { let mut r = mk_cop(K_CZ, op.cc); r.c1 = rem[0]; r.t = rem[1]; out.push(r); }
                    _ => out.push(op),
                }
            }
            K_SWAP => {
                let (a, b) = (op.c1 as usize, op.t as usize);
                if a == b || (qs[a] == qs[b] && qs[a] != Tri::Unk) { continue; }
                out.push(op);
                if eff == Tri::One { qs.swap(a, b); } else { qs[a] = Tri::Unk; qs[b] = Tri::Unk; }
            }
            K_R => {
                out.push(op);
                let ti = op.t as usize;
                if eff == Tri::One { qs[ti] = Tri::Zero; } else if qs[ti] != Tri::Zero { qs[ti] = Tri::Unk; }
            }
            K_HMR => {
                let ti = op.t as usize;
                let st = qs[ti];
                let db = bmap.get(op.ct);
                let is_abi_b = db == NONE || b_abi[db as usize];
                if !is_abi_b && matches!(st, Tri::Zero | Tri::One) {
                    if st == Tri::One { let mut rx = mk_cop(K_X, op.cc); rx.t = op.t; out.push(rx); }
                    let mut bs0 = mk_cop(K_BS0, op.cc); bs0.ct = op.ct; out.push(bs0);
                    forced += 1;
                    if eff == Tri::One { qs[ti] = Tri::Zero; } else if st != Tri::Zero { qs[ti] = Tri::Unk; }
                    update_tri_cbit(&mut cbit, &bmap, &bs0, eff);
                } else {
                    out.push(op);
                    if eff == Tri::One { qs[ti] = Tri::Zero; } else if qs[ti] != Tri::Zero { qs[ti] = Tri::Unk; }
                    update_tri_cbit(&mut cbit, &bmap, &op, eff);
                }
            }
            K_BS0 | K_BS1 | K_BINV => { out.push(op); update_tri_cbit(&mut cbit, &bmap, &op, eff); }
            _ => out.push(op),
        }
    }
    std::mem::swap(ops, out);
    forced
}

fn cond_and_zero(ops: &mut Vec<COp>, out: &mut Vec<COp>) {
    pass_cond(ops, out);
    let forced = pass_zero(ops, out);
    if forced > 0 { pass_cond(ops, out); }
}

// =========================================================================
// Pass 3: K3a Measurement Absorption (`pass_mabsorb_k3a`)
// =========================================================================

fn pass_mabsorb_k3a(ops: &mut Vec<COp>, out: &mut Vec<COp>) {
    let n = ops.len();
    if n < 2 { return; }
    let (nq, nb_raw) = bounds_qb(ops);
    if nq == 0 { return; }

    let mut win_head = vec![NONE; nq];
    let mut win_ccx = vec![0u32; nq];
    let mut win_ok = vec![true; nq];
    let mut safe_anchor = vec![NONE; nq];
    let mut last_touch = vec![NONE; nq];
    let mut op_action = vec![0u8; n];
    let mut op_fresh = vec![0u32; n];
    let mut ins_before: Vec<Vec<COp>> = Vec::new();
    let mut ins_slot = vec![NONE; n];
    let mut wn: Vec<(usize, u32)> = Vec::with_capacity(4096);

    let (mut depth, mut outer_push_idx, mut next_bit, mut sites) = (0u32, NONE, nb_raw, 0usize);

    macro_rules! clear_win {
        ($q:expr, $iu:expr) => {
            if $q != NONE && ($q as usize) < nq {
                let qi = $q as usize;
                win_head[qi] = NONE; win_ccx[qi] = 0; safe_anchor[qi] = NONE;
                win_ok[qi] = depth == 0; last_touch[qi] = $iu;
            }
        };
    }

    for (i, &o) in ops.iter().enumerate() {
        let iu = i as u32;
        match o.kind {
            K_PUSH => { if depth == 0 { outer_push_idx = iu; } depth += 1; }
            K_POP => { depth = depth.saturating_sub(1); if depth == 0 { outer_push_idx = NONE; } }
            K_REG | K_APP | K_DBG => {}
            K_X | K_CX | K_CCX => {
                if o.kind != K_X { clear_win!(o.c1, iu); }
                if o.kind == K_CCX { clear_win!(o.c2, iu); }
                let t = o.t as usize;
                if t < nq {
                    if (o.kind != K_X && o.c1 == o.t) || (o.kind == K_CCX && o.c2 == o.t) {
                        clear_win!(o.t, iu); continue;
                    }
                    if depth == 0 && win_head[t] == NONE { win_ok[t] = true; }
                    if win_ok[t] {
                        if win_head[t] == NONE {
                            if depth == 0 { safe_anchor[t] = iu; }
                            else if outer_push_idx != NONE && (last_touch[t] == NONE || last_touch[t] < outer_push_idx) {
                                safe_anchor[t] = outer_push_idx;
                            } else { win_ok[t] = false; }
                        }
                        if win_ok[t] {
                            let idx = wn.len() as u32;
                            wn.push((i, win_head[t]));
                            win_head[t] = idx;
                            if o.kind == K_CCX { win_ccx[t] += 1; }
                        }
                    }
                    last_touch[t] = iu;
                }
            }
            K_Z => clear_win!(o.t, iu),
            K_CZ | K_SWAP => { clear_win!(o.c1, iu); clear_win!(o.t, iu); }
            K_CCZ => { clear_win!(o.c1, iu); clear_win!(o.c2, iu); clear_win!(o.t, iu); }
            K_HMR | K_R => {
                let t = o.t as usize;
                if t < nq && depth == 0 && o.cc == NONE && win_ok[t] && win_ccx[t] > 0 && safe_anchor[t] != NONE {
                    let m_fresh = next_bit; next_bit += 1;
                    let mut hm = mk_cop(K_HMR, NONE); hm.t = o.t; hm.ct = m_fresh;
                    let anc = safe_anchor[t] as usize;
                    if ins_slot[anc] == NONE { ins_slot[anc] = ins_before.len() as u32; ins_before.push(vec![hm]); }
                    else { ins_before[ins_slot[anc] as usize].push(hm); }
                    let mut p = win_head[t];
                    while p != NONE {
                        let (widx, prev) = wn[p as usize];
                        op_action[widx] = 1; op_fresh[widx] = m_fresh; p = prev;
                    }
                    op_action[i] = if o.kind == K_HMR { 2 } else { 3 };
                    op_fresh[i] = m_fresh;
                    sites += 1;
                }
                clear_win!(o.t, iu);
            }
            _ => {}
        }
    }

    if sites == 0 { return; }
    out.clear();
    for (i, &o) in ops.iter().enumerate() {
        if ins_slot[i] != NONE { out.extend_from_slice(&ins_before[ins_slot[i] as usize]); }
        match op_action[i] {
            0 => out.push(o),
            1 => {
                let mf = op_fresh[i];
                let inner_cc = if o.cc == NONE { mf } else { o.cc };
                let ph = match o.kind {
                    K_X => mk_cop(K_NEG, inner_cc),
                    K_CX => { let mut z = mk_cop(K_Z, inner_cc); z.t = o.c1; z }
                    K_CCX => if o.c1 == o.c2 { let mut z = mk_cop(K_Z, inner_cc); z.t = o.c1; z }
                             else { let mut cz = mk_cop(K_CZ, inner_cc); cz.c1 = o.c1; cz.t = o.c2; cz },
                    _ => unreachable!(),
                };
                if o.cc == NONE { out.push(ph); } else {
                    out.push(mk_cop(K_PUSH, mf)); out.push(ph); out.push(mk_cop(K_POP, NONE));
                }
            }
            2 => {
                let mf = op_fresh[i];
                let mut s0 = mk_cop(K_BS0, NONE); s0.ct = o.ct;
                let mut inv = mk_cop(K_BINV, mf); inv.ct = o.ct;
                out.push(s0); out.push(inv);
            }
            _ => {}
        }
    }
    std::mem::swap(ops, out);
}

// =========================================================================
// Shared 128-bit Flat-Product Symbolic Tracker (`SymVal`, `SymPfacMap`, `SymMemIdx`)
// =========================================================================

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Default)]
struct SymVal { lo: u64, hi: u64, c: u8 }

const SYM_ZERO: SymVal = SymVal { lo: 0, hi: 0, c: 0 };
const SYM_ONE: SymVal = SymVal { lo: 0, hi: 0, c: 1 };

impl SymVal {
    #[inline(always)] fn is_zero(self) -> bool { self.lo == 0 && self.hi == 0 && self.c == 0 }
    #[inline(always)] fn is_one(self) -> bool { self.lo == 0 && self.hi == 0 && self.c == 1 }
    #[inline(always)] fn is_nonconst(self) -> bool { self.lo != 0 || self.hi != 0 }
    #[inline(always)] fn xor(self, o: Self) -> Self { Self { lo: self.lo ^ o.lo, hi: self.hi ^ o.hi, c: self.c ^ o.c } }
    #[inline(always)] fn not(self) -> Self { Self { lo: self.lo, hi: self.hi, c: self.c ^ 1 } }
}

#[inline(always)]
fn sym_h128(lo: u64, hi: u64) -> usize { mix64(lo ^ mix64(hi)) as usize }

#[inline]
fn sym_fresh(atoms: &mut u64) -> SymVal {
    *atoms += 1;
    let s = *atoms;
    let a = mix64(mix64(s ^ 0x1234_5678) ^ 0xA70);
    let b = mix64(mix64(s ^ 0x8765_4321).rotate_left(17) ^ 0xA70 ^ a);
    SymVal { lo: b | 1, hi: a, c: 0 }
}

#[derive(Clone, Copy, Default)]
struct PfacEnt { lo: u64, hi: u64, off: u32, len: u32 }

struct SymPfacMap { ht: Vec<PfacEnt>, mask: usize, cnt: usize, pool: Vec<SymVal> }

impl SymPfacMap {
    fn new() -> Self {
        let cap = 1usize << 16;
        Self { ht: vec![PfacEnt::default(); cap], mask: cap - 1, cnt: 0, pool: Vec::with_capacity(1 << 17) }
    }
    #[inline]
    fn get(&self, lo: u64, hi: u64) -> Option<(usize, usize)> {
        let mut s = sym_h128(lo, hi) & self.mask;
        while self.ht[s].lo != 0 || self.ht[s].hi != 0 {
            if self.ht[s].lo == lo && self.ht[s].hi == hi { return Some((self.ht[s].off as usize, self.ht[s].len as usize)); }
            s = (s + 1) & self.mask;
        }
        None
    }
    fn put(&mut self, lo: u64, hi: u64, fs: &[SymVal]) -> bool {
        if self.cnt >= 4_000_000 { return true; }
        if (self.cnt + 1) * 2 > self.ht.len() {
            let nc = self.ht.len() * 2; let nm = nc - 1;
            let mut nh = vec![PfacEnt::default(); nc];
            for &e in &self.ht {
                if e.lo != 0 || e.hi != 0 {
                    let mut ns = sym_h128(e.lo, e.hi) & nm;
                    while nh[ns].lo != 0 || nh[ns].hi != 0 { ns = (ns + 1) & nm; }
                    nh[ns] = e;
                }
            }
            self.ht = nh; self.mask = nm;
        }
        let mut s = sym_h128(lo, hi) & self.mask;
        while self.ht[s].lo != 0 || self.ht[s].hi != 0 {
            if self.ht[s].lo == lo && self.ht[s].hi == hi { return true; }
            s = (s + 1) & self.mask;
        }
        let off = self.pool.len() as u32;
        self.pool.extend_from_slice(fs);
        self.ht[s] = PfacEnt { lo, hi, off, len: fs.len() as u32 };
        self.cnt += 1;
        false
    }
    fn prod(&mut self, f: &[SymVal]) -> (SymVal, bool) {
        let mut tmp = [SYM_ZERO; 64];
        let mut m = 0usize;
        for &v in f {
            if m >= 60 { break; }
            if v.is_zero() { return (SYM_ZERO, true); }
            if v.is_one() { continue; }
            if v.c == 0 {
                if let Some((off, len)) = self.get(v.lo, v.hi) {
                    if m + len < 60 { tmp[m..m + len].copy_from_slice(&self.pool[off..off + len]); m += len; continue; }
                }
            }
            tmp[m] = v; m += 1;
        }
        if m == 0 { return (SYM_ONE, true); }
        for i in 1..m {
            let x = tmp[i]; let mut j = i;
            while j > 0 && x < tmp[j - 1] { tmp[j] = tmp[j - 1]; j -= 1; }
            tmp[j] = x;
        }
        let mut u = 0usize;
        for i in 0..m {
            if u > 0 && tmp[i] == tmp[u - 1] { continue; }
            if u > 0 && tmp[i].lo == tmp[u - 1].lo && tmp[i].hi == tmp[u - 1].hi && tmp[i].c != tmp[u - 1].c { return (SYM_ZERO, true); }
            tmp[u] = tmp[i]; u += 1;
        }
        if u == 1 { return (tmp[0], true); }
        let mut a = mix64(0xB0D ^ 0x1234_5678);
        let mut b = mix64(0xB0D ^ 0x8765_4321);
        for item in &tmp[..u] {
            for w in [item.lo, item.hi, item.c as u64] { a = mix64(a ^ w); b = mix64(b.rotate_left(17) ^ w ^ a); }
        }
        let p = SymVal { lo: b | 1, hi: a, c: 0 };
        let seen = if u <= 16 { self.put(p.lo, p.hi, &tmp[..u]) } else { true };
        (p, seen)
    }
}

fn sym_prod_opt(pm: Option<&mut SymPfacMap>, f: &[SymVal]) -> (SymVal, bool) {
    let mut tmp = [SYM_ZERO; 64];
    let mut m = 0usize;
    for &v in f {
        if m >= 60 { break; }
        if v.is_zero() { return (SYM_ZERO, true); }
        if v.is_one() { continue; }
        if v.c == 0 {
            if let Some(ref map) = pm {
                if let Some((off, len)) = map.get(v.lo, v.hi) {
                    if m + len < 60 { tmp[m..m + len].copy_from_slice(&map.pool[off..off + len]); m += len; continue; }
                }
            }
        }
        tmp[m] = v; m += 1;
    }
    if m == 0 { return (SYM_ONE, true); }
    for i in 1..m {
        let x = tmp[i]; let mut j = i;
        while j > 0 && x < tmp[j - 1] { tmp[j] = tmp[j - 1]; j -= 1; }
        tmp[j] = x;
    }
    let mut u = 0usize;
    for i in 0..m {
        if u > 0 && tmp[i] == tmp[u - 1] { continue; }
        if u > 0 && tmp[i].lo == tmp[u - 1].lo && tmp[i].hi == tmp[u - 1].hi && tmp[i].c != tmp[u - 1].c { return (SYM_ZERO, true); }
        tmp[u] = tmp[i]; u += 1;
    }
    if u == 1 { return (tmp[0], true); }
    let mut a = mix64(0xB0D ^ 0x1234_5678);
    let mut b = mix64(0xB0D ^ 0x8765_4321);
    for item in &tmp[..u] {
        for w in [item.lo, item.hi, item.c as u64] { a = mix64(a ^ w); b = mix64(b.rotate_left(17) ^ w ^ a); }
    }
    let p = SymVal { lo: b | 1, hi: a, c: 0 };
    let seen = match pm {
        Some(map) if u <= 16 => map.put(p.lo, p.hi, &tmp[..u]),
        _ => true,
    };
    (p, seen)
}

#[inline]
fn sym_step_plain(qv: &mut [SymVal], bv: &mut [SymVal], bmap: &BitMap, mut pm: Option<&mut SymPfacMap>, atoms: &mut u64, cstack: &[SymVal], o: &COp) {
    let nq = qv.len();
    if cstack.is_empty() && o.cc == NONE {
        match o.kind {
            K_X => { let t = o.t as usize; if t < nq { qv[t] = qv[t].not(); } }
            K_CX => { let (c1, t) = (o.c1 as usize, o.t as usize); if c1 < nq && t < nq { qv[t] = qv[t].xor(qv[c1]); } }
            K_CCX => {
                let (c1, c2, t) = (o.c1 as usize, o.c2 as usize, o.t as usize);
                if c1 < nq && c2 < nq && t < nq { let (d, _) = sym_prod_opt(pm, &[qv[c1], qv[c2]]); qv[t] = qv[t].xor(d); }
            }
            K_SWAP => { let (c1, t) = (o.c1 as usize, o.t as usize); if c1 < nq && t < nq { qv.swap(c1, t); } }
            K_R => { let t = o.t as usize; if t < nq { qv[t] = SYM_ZERO; } }
            K_HMR => {
                let db = bmap.get(o.ct); if db != NONE { bv[db as usize] = sym_fresh(atoms); }
                let t = o.t as usize; if t < nq { qv[t] = SYM_ZERO; }
            }
            K_BINV => { let db = bmap.get(o.ct); if db != NONE { bv[db as usize] = bv[db as usize].not(); } }
            K_BS0 => { let db = bmap.get(o.ct); if db != NONE { bv[db as usize] = SYM_ZERO; } }
            K_BS1 => { let db = bmap.get(o.ct); if db != NONE { bv[db as usize] = SYM_ONE; } }
            _ => {}
        }
        return;
    }
    let mut g = [SYM_ZERO; 20];
    let mut gn = 0usize;
    for &cv in cstack.iter().take(16) { g[gn] = cv; gn += 1; }
    if o.cc != NONE && gn < 17 {
        let db = bmap.get(o.cc);
        g[gn] = if db != NONE { bv[db as usize] } else { sym_fresh(atoms) };
        gn += 1;
    }
    match o.kind {
        K_X => { let t = o.t as usize; if t < nq { let (d, _) = sym_prod_opt(pm, &g[..gn]); qv[t] = qv[t].xor(d); } }
        K_CX => { let (c1, t) = (o.c1 as usize, o.t as usize); if c1 < nq && t < nq { g[gn] = qv[c1]; let (d, _) = sym_prod_opt(pm, &g[..gn + 1]); qv[t] = qv[t].xor(d); } }
        K_CCX => {
            let (c1, c2, t) = (o.c1 as usize, o.c2 as usize, o.t as usize);
            if c1 < nq && c2 < nq && t < nq { g[gn] = qv[c1]; g[gn + 1] = qv[c2]; let (d, _) = sym_prod_opt(pm, &g[..gn + 2]); qv[t] = qv[t].xor(d); }
        }
        K_SWAP => {
            let (c1, t) = (o.c1 as usize, o.t as usize);
            if c1 < nq && t < nq { g[gn] = qv[t].xor(qv[c1]); let (d, _) = sym_prod_opt(pm, &g[..gn + 1]); qv[t] = qv[t].xor(d); qv[c1] = qv[c1].xor(d); }
        }
        K_R | K_HMR => {
            if o.kind == K_HMR {
                let db = bmap.get(o.ct);
                if db != NONE {
                    let f = sym_fresh(atoms); let mut gb = g; gb[gn] = bv[db as usize].xor(f);
                    let (d, _) = sym_prod_opt(pm.as_deref_mut(), &gb[..gn + 1]); bv[db as usize] = bv[db as usize].xor(d);
                }
            }
            let t = o.t as usize;
            if t < nq { g[gn] = qv[t]; let (d, _) = sym_prod_opt(pm, &g[..gn + 1]); qv[t] = qv[t].xor(d); }
        }
        K_BINV => { let db = bmap.get(o.ct); if db != NONE { let (d, _) = sym_prod_opt(pm, &g[..gn]); bv[db as usize] = bv[db as usize].xor(d); } }
        K_BS0 => { let db = bmap.get(o.ct); if db != NONE { g[gn] = bv[db as usize]; let (d, _) = sym_prod_opt(pm, &g[..gn + 1]); bv[db as usize] = bv[db as usize].xor(d); } }
        K_BS1 => { let db = bmap.get(o.ct); if db != NONE { g[gn] = bv[db as usize].not(); let (d, _) = sym_prod_opt(pm, &g[..gn + 1]); bv[db as usize] = bv[db as usize].xor(d); } }
        _ => {}
    }
}

struct SymMemIdx {
    qv: Vec<SymVal>, head: Vec<u32>, mask: usize,
    bucket: Vec<u32>, prev: Vec<u32>, next: Vec<u32>,
}

impl SymMemIdx {
    fn new(nq: usize) -> Self {
        let cap = (nq * 4).max(64).next_power_of_two();
        Self { qv: vec![SYM_ZERO; nq], head: vec![NONE; cap], mask: cap - 1, bucket: vec![NONE; nq], prev: vec![NONE; nq], next: vec![NONE; nq] }
    }
    #[inline]
    fn set(&mut self, q: usize, v: SymVal) {
        if self.qv[q] == v { return; }
        if self.bucket[q] != NONE {
            let (b, p, nx) = (self.bucket[q] as usize, self.prev[q], self.next[q]);
            if p != NONE { self.next[p as usize] = nx; } else { self.head[b] = nx; }
            if nx != NONE { self.prev[nx as usize] = p; }
            self.bucket[q] = NONE; self.prev[q] = NONE; self.next[q] = NONE;
        }
        self.qv[q] = v;
        if v.is_nonconst() {
            let b = sym_h128(v.lo, v.hi) & self.mask;
            let h = self.head[b];
            self.bucket[q] = b as u32; self.prev[q] = NONE; self.next[q] = h;
            if h != NONE { self.prev[h as usize] = q as u32; }
            self.head[b] = q as u32;
        }
    }
    #[inline]
    fn find(&self, lo: u64, hi: u64, excl: usize) -> Option<usize> {
        let mut q = self.head[sym_h128(lo, hi) & self.mask];
        while q != NONE {
            let qi = q as usize;
            if qi != excl && self.qv[qi].lo == lo && self.qv[qi].hi == hi { return Some(qi); }
            q = self.next[qi];
        }
        None
    }
    #[inline]
    fn has_any(&self, lo: u64, hi: u64) -> bool {
        let mut q = self.head[sym_h128(lo, hi) & self.mask];
        while q != NONE {
            let qi = q as usize;
            if self.qv[qi].lo == lo && self.qv[qi].hi == hi { return true; }
            q = self.next[qi];
        }
        false
    }
    #[inline]
    fn step(&mut self, bv: &mut [SymVal], bmap: &BitMap, pm: &mut SymPfacMap, atoms: &mut u64, cstack: &[SymVal], o: &COp) {
        let nq = self.qv.len();
        if cstack.is_empty() && o.cc == NONE {
            match o.kind {
                K_X => { let t = o.t as usize; if t < nq { self.set(t, self.qv[t].not()); } }
                K_CX => { let (c1, t) = (o.c1 as usize, o.t as usize); if c1 < nq && t < nq { self.set(t, self.qv[t].xor(self.qv[c1])); } }
                K_CCX => {
                    let (c1, c2, t) = (o.c1 as usize, o.c2 as usize, o.t as usize);
                    if c1 < nq && c2 < nq && t < nq { let (d, _) = pm.prod(&[self.qv[c1], self.qv[c2]]); self.set(t, self.qv[t].xor(d)); }
                }
                K_SWAP => {
                    let (c1, t) = (o.c1 as usize, o.t as usize);
                    if c1 < nq && t < nq { let (vt, vc) = (self.qv[t], self.qv[c1]); self.set(t, vc); self.set(c1, vt); }
                }
                K_R => { let t = o.t as usize; if t < nq { self.set(t, SYM_ZERO); } }
                K_HMR => {
                    let db = bmap.get(o.ct); if db != NONE { bv[db as usize] = sym_fresh(atoms); }
                    let t = o.t as usize; if t < nq { self.set(t, SYM_ZERO); }
                }
                K_BINV => { let db = bmap.get(o.ct); if db != NONE { bv[db as usize] = bv[db as usize].not(); } }
                K_BS0 => { let db = bmap.get(o.ct); if db != NONE { bv[db as usize] = SYM_ZERO; } }
                K_BS1 => { let db = bmap.get(o.ct); if db != NONE { bv[db as usize] = SYM_ONE; } }
                _ => {}
            }
            return;
        }
        let mut g = [SYM_ZERO; 20];
        let mut gn = 0usize;
        for &cv in cstack.iter().take(16) { g[gn] = cv; gn += 1; }
        if o.cc != NONE && gn < 17 {
            let db = bmap.get(o.cc);
            g[gn] = if db != NONE { bv[db as usize] } else { sym_fresh(atoms) };
            gn += 1;
        }
        match o.kind {
            K_X => { let t = o.t as usize; if t < nq { let (d, _) = pm.prod(&g[..gn]); self.set(t, self.qv[t].xor(d)); } }
            K_CX => { let (c1, t) = (o.c1 as usize, o.t as usize); if c1 < nq && t < nq { g[gn] = self.qv[c1]; let (d, _) = pm.prod(&g[..gn + 1]); self.set(t, self.qv[t].xor(d)); } }
            K_CCX => {
                let (c1, c2, t) = (o.c1 as usize, o.c2 as usize, o.t as usize);
                if c1 < nq && c2 < nq && t < nq { g[gn] = self.qv[c1]; g[gn + 1] = self.qv[c2]; let (d, _) = pm.prod(&g[..gn + 2]); self.set(t, self.qv[t].xor(d)); }
            }
            K_SWAP => {
                let (c1, t) = (o.c1 as usize, o.t as usize);
                if c1 < nq && t < nq {
                    g[gn] = self.qv[t].xor(self.qv[c1]);
                    let (d, _) = pm.prod(&g[..gn + 1]);
                    let (vt, vc) = (self.qv[t].xor(d), self.qv[c1].xor(d));
                    self.set(t, vt); self.set(c1, vc);
                }
            }
            K_R | K_HMR => {
                if o.kind == K_HMR {
                    let db = bmap.get(o.ct);
                    if db != NONE {
                        let f = sym_fresh(atoms); let mut gb = g; gb[gn] = bv[db as usize].xor(f);
                        let (d, _) = pm.prod(&gb[..gn + 1]); bv[db as usize] = bv[db as usize].xor(d);
                    }
                }
                let t = o.t as usize;
                if t < nq { g[gn] = self.qv[t]; let (d, _) = pm.prod(&g[..gn + 1]); self.set(t, self.qv[t].xor(d)); }
            }
            K_BINV => { let db = bmap.get(o.ct); if db != NONE { let (d, _) = pm.prod(&g[..gn]); bv[db as usize] = bv[db as usize].xor(d); } }
            K_BS0 => { let db = bmap.get(o.ct); if db != NONE { g[gn] = bv[db as usize]; let (d, _) = pm.prod(&g[..gn + 1]); bv[db as usize] = bv[db as usize].xor(d); } }
            K_BS1 => { let db = bmap.get(o.ct); if db != NONE { g[gn] = bv[db as usize].not(); let (d, _) = pm.prod(&g[..gn + 1]); bv[db as usize] = bv[db as usize].xor(d); } }
            _ => {}
        }
    }
}

#[derive(Clone, Copy, Default)]
struct TrackEnt { lo: u64, hi: u64, op: u32, tgt: u32, c: u8, stack_empty: bool }

struct SymTrackTable { ht: Vec<TrackEnt>, mask: usize, cnt: usize }

impl SymTrackTable {
    fn new(pow2: usize) -> Self { Self { ht: vec![TrackEnt::default(); pow2], mask: pow2 - 1, cnt: 0 } }
    #[inline]
    fn get(&self, lo: u64, hi: u64) -> Option<TrackEnt> {
        let mut s = sym_h128(lo, hi) & self.mask;
        while self.ht[s].lo != 0 || self.ht[s].hi != 0 {
            if self.ht[s].lo == lo && self.ht[s].hi == hi { return Some(self.ht[s]); }
            s = (s + 1) & self.mask;
        }
        None
    }
    #[inline]
    fn put(&mut self, ent: TrackEnt) {
        if (self.cnt + 1) * 2 > self.ht.len() {
            let nc = self.ht.len() * 2; let nm = nc - 1;
            let mut nh = vec![TrackEnt::default(); nc];
            for &e in &self.ht {
                if e.lo != 0 || e.hi != 0 {
                    let mut ns = sym_h128(e.lo, e.hi) & nm;
                    while nh[ns].lo != 0 || nh[ns].hi != 0 { ns = (ns + 1) & nm; }
                    nh[ns] = e;
                }
            }
            self.ht = nh; self.mask = nm;
        }
        let mut s = sym_h128(ent.lo, ent.hi) & self.mask;
        while self.ht[s].lo != 0 || self.ht[s].hi != 0 {
            if self.ht[s].lo == ent.lo && self.ht[s].hi == ent.hi { self.ht[s] = ent; return; }
            s = (s + 1) & self.mask;
        }
        self.ht[s] = ent; self.cnt += 1;
    }
}

// =========================================================================
// Pass 4: Lever-s Reconditioning (`pass_cond_s`)
// =========================================================================

fn pass_cond_s(ops: &mut Vec<COp>, out: &mut Vec<COp>) {
    let n = ops.len();
    if n < 4 { return; }
    let (nq, nb_raw) = bounds_qb(ops);
    let bmap = BitMap::build(ops, nb_raw);
    if nq == 0 || bmap.count() == 0 { return; }
    let (q_abi, b_abi, _) = find_abi_slots(ops, nq, &bmap);

    let mut depth = vec![0u8; n];
    let mut ccx_list: Vec<(u32, SymVal)> = Vec::with_capacity(65536);
    let mut hmr_vals: Vec<(u32, SymVal)> = Vec::with_capacity(65536);
    let mut b_ver = vec![0u32; bmap.count()];
    let mut ver_creator = vec![0u32];
    let mut ver_slot = vec![0u32];
    let mut ver_ok = vec![false];
    let mut op_cc_ver = vec![0u32; n];
    let mut last_bit_touch = vec![0u32; bmap.count()];

    let mut qv = vec![SYM_ZERO; nq];
    let mut bv = vec![SYM_ZERO; bmap.count()];
    let mut atoms = 0u64;
    for q in 0..nq { if q_abi[q] { qv[q] = sym_fresh(&mut atoms); } }
    for b in 0..bmap.count() { if b_abi[b] { bv[b] = sym_fresh(&mut atoms); } }

    let mut cstack: Vec<SymVal> = Vec::with_capacity(32);
    for (i, &op) in ops.iter().enumerate() {
        depth[i] = cstack.len().min(255) as u8;
        match op.kind {
            K_PUSH => {
                let db = bmap.get(op.cc);
                if db != NONE { last_bit_touch[db as usize] = i as u32; }
                cstack.push(if db != NONE { bv[db as usize] } else { sym_fresh(&mut atoms) });
                op_cc_ver[i] = if db != NONE { b_ver[db as usize] } else { 0 };
                continue;
            }
            K_POP => { cstack.pop(); continue; }
            K_REG | K_APP | K_DBG => continue,
            _ => {}
        }
        if op.cc != NONE {
            let db = bmap.get(op.cc);
            if db != NONE { last_bit_touch[db as usize] = i as u32; }
            op_cc_ver[i] = if db != NONE { b_ver[db as usize] } else { 0 };
        }
        if op.kind == K_CCX && cstack.is_empty() && op.cc == NONE
            && (op.c1 as usize) < nq && (op.c2 as usize) < nq && (op.t as usize) < nq
        {
            if qv[op.t as usize].is_zero() {
                let (p, _) = sym_prod_opt(None, &[qv[op.c1 as usize], qv[op.c2 as usize]]);
                if p.is_nonconst() { ccx_list.push((i as u32, p)); }
            }
        } else if op.kind == K_HMR && cstack.is_empty() && op.cc == NONE && (op.t as usize) < nq {
            hmr_vals.push((i as u32, qv[op.t as usize]));
        }
        if writes_bit(op.kind) && op.ct != NONE {
            let db = bmap.get(op.ct);
            if db != NONE {
                last_bit_touch[db as usize] = i as u32;
                let vid = ver_creator.len() as u32;
                ver_creator.push(i as u32);
                ver_slot.push(op.ct);
                ver_ok.push(cstack.is_empty() && op.cc == NONE && !b_abi[db as usize]);
                b_ver[db as usize] = vid;
            }
        }
        sym_step_plain(&mut qv, &mut bv, &bmap, None, &mut atoms, &cstack, &op);
    }

    let mut del = vec![false; n];
    let mut used = vec![false; n];
    let mut ccx_new_cc = vec![NONE; n];
    let mut wrap_bit = vec![NONE; n];
    let mut after_ops: HashMap<usize, Vec<COp>> = HashMap::new();
    let mut next_bit = nb_raw;
    let mut saved = 0usize;
    let mut vstack: Vec<u32> = Vec::with_capacity(32);

    for (pu, p_val) in ccx_list {
        let p = pu as usize;
        if used[p] { continue; }
        let o = ops[p];
        let (c1, c2, t) = (o.c1, o.c2, o.t);
        if c1 == c2 || c1 == t || c2 == t { continue; }

        let mut cand_vers = [0u32; 16];
        let mut n_cv: i32 = -1;
        let (mut first_read, mut end_op, mut ok) = (NONE, NONE, true);
        let lim = (p + 1024).min(n);
        vstack.clear();

        for j in (p + 1)..lim {
            let x = ops[j];
            if x.kind == K_PUSH { vstack.push(op_cc_ver[j]); continue; }
            if x.kind == K_POP { vstack.pop(); continue; }
            if !supports_cond(x.kind) || !op_touches_q(&x, t) { continue; }
            if used[j] { ok = false; break; }
            if x.kind == K_HMR && x.t == t {
                let hval = hmr_vals.binary_search_by_key(&(j as u32), |&(k, _)| k).ok().map(|idx| hmr_vals[idx].1);
                if vstack.is_empty() && x.cc == NONE && hval == Some(p_val) {
                    end_op = j as u32;
                } else { ok = false; }
                break;
            }
            if matches!(x.kind, K_X | K_CX | K_CCX) && x.t == t && (x.kind == K_X || x.c1 != t) && (x.kind != K_CCX || x.c2 != t) {
                continue;
            }
            if matches!(x.kind, K_SWAP | K_R) { ok = false; break; }
            if first_read == NONE { first_read = j as u32; }
            let mut rv = [0u32; 20]; let mut nrv = 0usize;
            for &v in vstack.iter().take(16) { if v > 0 { rv[nrv] = v; nrv += 1; } }
            if x.cc != NONE && op_cc_ver[j] > 0 && nrv < 17 { rv[nrv] = op_cc_ver[j]; nrv += 1; }
            if nrv == 0 { ok = false; break; }
            if n_cv < 0 {
                n_cv = nrv.min(16) as i32;
                cand_vers[..n_cv as usize].copy_from_slice(&rv[..n_cv as usize]);
            } else {
                let mut w = 0usize;
                for k in 0..n_cv as usize { if rv[..nrv].contains(&cand_vers[k]) { cand_vers[w] = cand_vers[k]; w += 1; } }
                n_cv = w as i32;
                if n_cv == 0 { ok = false; break; }
            }
        }
        if !ok || end_op == NONE || n_cv <= 0 || first_read == NONE { continue; }

        let (mut pick_v, mut cp) = (0u32, NONE);
        for &vid in &cand_vers[..n_cv as usize] {
            let vi = vid as usize;
            if vi > 0 && vi < ver_ok.len() && ver_ok[vi] && ver_creator[vi] < first_read { pick_v = vid; cp = ver_creator[vi]; break; }
        }
        if pick_v == 0 || cp == NONE || used[cp as usize] { continue; }
        let cp_idx = cp as usize;
        let sink = cp_idx >= p;
        if sink {
            for x in &ops[(p + 1)..=cp_idx] {
                if op_writes_q(x, c1) || op_writes_q(x, c2) { ok = false; break; }
                if op_touches_q(x, t) && !(matches!(x.kind, K_X | K_CX | K_CCX) && x.t == t && (x.kind == K_X || x.c1 != t) && (x.kind != K_CCX || x.c2 != t)) {
                    ok = false; break;
                }
            }
            if !ok { continue; }
        }

        let end_idx = end_op as usize;
        let m_slot = ops[end_idx].ct;
        let m_db = bmap.get(m_slot);
        let m_end = if m_db != NONE { (last_bit_touch[m_db as usize] as usize + 1).min(n) } else { n };
        let mut fix_ops = [0usize; 16]; let mut n_fix = 0usize; let mut m_clean = true;
        for j in (end_idx + 1)..m_end {
            let x = ops[j];
            if x.cc == m_slot {
                if x.kind == K_PUSH || depth[j] != 0 || used[j] || !matches!(x.kind, K_CZ | K_Z | K_NEG) || n_fix >= 16 {
                    m_clean = false; break;
                }
                fix_ops[n_fix] = j; n_fix += 1;
            }
            if writes_bit(x.kind) && x.ct == m_slot {
                if x.kind == K_BINV || depth[j] != 0 || x.cc != NONE { m_clean = false; }
                break;
            }
        }
        if !m_clean { continue; }

        let f_bit = next_bit; next_bit += 1;
        let cb_slot = ver_slot[pick_v as usize];
        used[p] = true; used[end_idx] = true; used[cp_idx] = true;
        for &fj in &fix_ops[..n_fix] { used[fj] = true; wrap_bit[fj] = f_bit; }
        let ent = after_ops.entry(cp_idx).or_default();
        let mut bs0 = mk_cop(K_BS0, NONE); bs0.ct = f_bit;
        let mut binv = mk_cop(K_BINV, cb_slot); binv.ct = f_bit;
        ent.push(bs0); ent.push(binv);
        if sink { del[p] = true; let mut ccx = o; ccx.cc = f_bit; ent.push(ccx); } else { ccx_new_cc[p] = f_bit; }
        saved += 1;
    }

    if saved == 0 { return; }
    out.clear();
    for (i, &orig) in ops.iter().enumerate() {
        let mut o = orig;
        if wrap_bit[i] != NONE {
            out.push(mk_cop(K_PUSH, wrap_bit[i])); out.push(o); out.push(mk_cop(K_POP, NONE));
        } else if !del[i] {
            if ccx_new_cc[i] != NONE { o.cc = ccx_new_cc[i]; }
            out.push(o);
        }
        if let Some(ins) = after_ops.get(&i) { out.extend_from_slice(ins); }
    }
    std::mem::swap(ops, out);
}

// =========================================================================
// Pass 5: O(1) Commuting Self-Inverse Gate Cancellation (in-place!)
// =========================================================================

#[derive(Clone, Copy, Default)]
struct O1Ent { key: u64, idx: u32, stk: u32, bcv: u32, v0: u32, v1: u32, v2: u32 }

#[inline(always)]
fn o1_gate_key(o: &COp) -> u64 {
    let mut h = (o.kind as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15)
        ^ (o.cc as u64).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    match o.kind {
        K_NEG => {}
        K_X | K_Z => h ^= (o.t as u64).wrapping_mul(0x94D0_49BB_1331_11EB),
        K_CX => h ^= (o.c1 as u64).wrapping_mul(0x94D0_49BB_1331_11EB) ^ (o.t as u64).wrapping_mul(0xD6E8_FEB8_6659_FD93),
        K_CZ | K_SWAP => {
            let (a, b) = (o.c1.min(o.t) as u64, o.c1.max(o.t) as u64);
            h ^= a.wrapping_mul(0x94D0_49BB_1331_11EB) ^ b.wrapping_mul(0xD6E8_FEB8_6659_FD93);
        }
        K_CCX => {
            let (a, b) = (o.c1.min(o.c2) as u64, o.c1.max(o.c2) as u64);
            h ^= a.wrapping_mul(0x94D0_49BB_1331_11EB) ^ b.wrapping_mul(0xD6E8_FEB8_6659_FD93) ^ (o.t as u64).wrapping_mul(0xA5A3_564E_27F8_862D);
        }
        K_CCZ => {
            let mut xs = [o.c1 as u64, o.c2 as u64, o.t as u64]; xs.sort_unstable();
            h ^= xs[0].wrapping_mul(0x94D0_49BB_1331_11EB) ^ xs[1].wrapping_mul(0xD6E8_FEB8_6659_FD93) ^ xs[2].wrapping_mul(0xA5A3_564E_27F8_862D);
        }
        _ => {}
    }
    let m = mix64(h);
    if m == 0 { 1 } else { m }
}

#[inline(always)]
fn ops_cancel_exact(a: &COp, b: &COp) -> bool {
    if a.kind != b.kind || a.cc != b.cc { return false; }
    match a.kind {
        K_NEG => true,
        K_X | K_Z => a.t == b.t,
        K_CX => a.c1 == b.c1 && a.t == b.t,
        K_CZ | K_SWAP => (a.c1 == b.c1 && a.t == b.t) || (a.c1 == b.t && a.t == b.c1),
        K_CCX => a.t == b.t && ((a.c1 == b.c1 && a.c2 == b.c2) || (a.c1 == b.c2 && a.c2 == b.c1)),
        K_CCZ => {
            let mut xa = [a.c1, a.c2, a.t]; let mut xb = [b.c1, b.c2, b.t];
            xa.sort_unstable(); xb.sort_unstable(); xa == xb
        }
        _ => false,
    }
}

fn pass_o1_cancel(ops: &mut Vec<COp>, max_rounds: usize) {
    let (nq, nb_raw) = bounds_qb(ops);
    if nq == 0 || ops.len() < 2 { return; }
    let bmap = BitMap::build(ops, nb_raw);
    let ht_cap = if ops.len() < 16384 { 1usize << 14 } else { 1usize << 18 };
    let ht_mask = ht_cap - 1;
    let mut ht = vec![O1Ent::default(); ht_cap];
    let mut wv = vec![0u32; nq];
    let mut cv = vec![0u32; nq];
    let mut tv = vec![0u32; nq];
    let mut bv = vec![0u32; bmap.count()];
    let mut del = vec![false; ops.len()];

    for _ in 0..max_rounds {
        ht.fill(O1Ent::default());
        wv.fill(0); cv.fill(0); tv.fill(0); bv.fill(0);
        del[..ops.len()].fill(false);
        let (mut stk, mut used_slots, mut canc) = (1u32, 0usize, 0usize);

        for (i, &o) in ops.iter().enumerate() {
            match o.kind {
                K_PUSH | K_POP | K_REG | K_APP | K_DBG => {
                    stk = stk.wrapping_add(1);
                    if used_slots > (ht_cap >> 1) { ht.fill(O1Ent::default()); used_slots = 0; }
                }
                K_BS0 | K_BS1 | K_BINV => { let db = bmap.get(o.ct); if db != NONE { bv[db as usize] += 1; } }
                K_HMR | K_R => {
                    let t = o.t as usize; wv[t] += 1; cv[t] += 1; tv[t] += 1;
                    if o.kind == K_HMR { let db = bmap.get(o.ct); if db != NONE { bv[db as usize] += 1; } }
                }
                K_NEG | K_X | K_Z | K_CX | K_CZ | K_SWAP | K_CCX | K_CCZ => {
                    let (v0, v1, v2) = match o.kind {
                        K_NEG => (0, 0, 0),
                        K_X => (cv[o.t as usize], 0, 0),
                        K_Z => (wv[o.t as usize], 0, 0),
                        K_CX => (wv[o.c1 as usize], cv[o.t as usize], 0),
                        K_CZ => { let (a, b) = (o.c1.min(o.t) as usize, o.c1.max(o.t) as usize); (wv[a], wv[b], 0) }
                        K_SWAP => { let (a, b) = (o.c1.min(o.t) as usize, o.c1.max(o.t) as usize); (tv[a], tv[b], 0) }
                        K_CCX => { let (a, b) = (o.c1.min(o.c2) as usize, o.c1.max(o.c2) as usize); (wv[a], wv[b], cv[o.t as usize]) }
                        K_CCZ => { let mut xs = [o.c1 as usize, o.c2 as usize, o.t as usize]; xs.sort_unstable(); (wv[xs[0]], wv[xs[1]], wv[xs[2]]) }
                        _ => unreachable!(),
                    };
                    let bcv = if o.cc == NONE { 0 } else { let db = bmap.get(o.cc); if db != NONE { bv[db as usize] } else { 0 } };
                    let key = o1_gate_key(&o);
                    let slot0 = (key as usize) & ht_mask;
                    let (mut hit, mut empty_slot) = (false, None);
                    for p in 0..16usize {
                        let s = (slot0 + p) & ht_mask;
                        let e = ht[s];
                        if e.key == 0 || e.stk != stk {
                            if empty_slot.is_none() { empty_slot = Some(s); }
                            if e.key == 0 { break; }
                            continue;
                        }
                        if e.key == key && e.v0 == v0 && e.v1 == v1 && e.v2 == v2 && e.bcv == bcv {
                            let pi = e.idx as usize;
                            if !del[pi] && ops_cancel_exact(&ops[pi], &o) {
                                del[pi] = true; del[i] = true; ht[s].key = 0; canc += 2; hit = true; break;
                            }
                        }
                        if e.key == key && empty_slot.is_none() { empty_slot = Some(s); }
                    }
                    if !hit {
                        let s = empty_slot.unwrap_or(slot0);
                        if ht[s].key == 0 { used_slots += 1; }
                        ht[s] = O1Ent { key, idx: i as u32, stk, bcv, v0, v1, v2 };
                    }
                    match o.kind {
                        K_X => { let t = o.t as usize; wv[t] += 1; tv[t] += 1; }
                        K_Z => { let t = o.t as usize; cv[t] += 1; tv[t] += 1; }
                        K_CX => { let (c, t) = (o.c1 as usize, o.t as usize); cv[c] += 1; tv[c] += 1; wv[t] += 1; tv[t] += 1; }
                        K_CZ => { let (c, t) = (o.c1 as usize, o.t as usize); cv[c] += 1; tv[c] += 1; cv[t] += 1; tv[t] += 1; }
                        K_SWAP => { for q in [o.c1 as usize, o.t as usize] { wv[q] += 1; cv[q] += 1; tv[q] += 1; } }
                        K_CCX => { let (c1, c2, t) = (o.c1 as usize, o.c2 as usize, o.t as usize); cv[c1] += 1; tv[c1] += 1; cv[c2] += 1; tv[c2] += 1; wv[t] += 1; tv[t] += 1; }
                        K_CCZ => { for q in [o.c1 as usize, o.c2 as usize, o.t as usize] { cv[q] += 1; tv[q] += 1; } }
                        _ => {}
                    }
                }
                _ => {}
            }
        }
        if canc == 0 { break; }
        let mut w = 0usize;
        for i in 0..ops.len() { if !del[i] { ops[w] = ops[i]; w += 1; } }
        ops.truncate(w);
        if canc < 64 { break; }
    }
}

// =========================================================================
// Pass 6: O(1) Flat-Product Hold-Dups & Sym Zero-Force (`pass_hold_dups`)
// =========================================================================

fn pass_hold_dups(ops: &mut Vec<COp>, out: &mut Vec<COp>) -> usize {
    let n = ops.len();
    if n == 0 { return 0; }
    let (nq, nb_raw) = bounds_qb(ops);
    if nq == 0 { return 0; }
    let bmap = BitMap::build(ops, nb_raw);
    let (q_abi, b_abi, _) = find_abi_slots(ops, nq, &bmap);

    let mut pm = SymPfacMap::new();
    let mut sm = SymMemIdx::new(nq);
    let mut bv = vec![SYM_ZERO; bmap.count()];
    let mut atoms = 0u64;
    for q in 0..nq { if q_abi[q] { sm.set(q, sym_fresh(&mut atoms)); } }
    for b in 0..bmap.count() { if b_abi[b] { bv[b] = sym_fresh(&mut atoms); } }

    out.clear();
    let mut cstack: Vec<SymVal> = Vec::with_capacity(32);
    let mut zf_saved = 0usize;

    for &op in ops.iter() {
        match op.kind {
            K_PUSH => {
                let db = bmap.get(op.cc);
                cstack.push(if db != NONE { bv[db as usize] } else { sym_fresh(&mut atoms) });
                out.push(op); continue;
            }
            K_POP => { cstack.pop(); out.push(op); continue; }
            k if !supports_cond(k) => { out.push(op); continue; }
            _ => {}
        }
        if op.kind == K_HMR && (op.t as usize) < nq && op.ct != NONE {
            let db = bmap.get(op.ct);
            let ct_abi = db == NONE || b_abi[db as usize];
            let qv = sm.qv[op.t as usize];
            if !ct_abi && (qv.is_zero() || qv.is_one()) {
                if qv.is_one() {
                    let mut rx = mk_cop(K_X, op.cc); rx.t = op.t;
                    out.push(rx); sm.step(&mut bv, &bmap, &mut pm, &mut atoms, &cstack, &rx);
                }
                let mut bs0 = mk_cop(K_BS0, op.cc); bs0.ct = op.ct;
                out.push(bs0); sm.step(&mut bv, &bmap, &mut pm, &mut atoms, &cstack, &bs0);
                zf_saved += 1; continue;
            }
        }
        let mut handled = false;
        if op.kind == K_CCX && op.c1 != op.t && op.c2 != op.t
            && (op.c1 as usize) < nq && (op.c2 as usize) < nq && (op.t as usize) < nq
        {
            let (c1, c2, t) = (op.c1 as usize, op.c2 as usize, op.t as usize);
            let f2 = [sm.qv[c1], sm.qv[c2]];
            let (p, was_seen) = pm.prod(&f2);
            if p.is_zero() {
                handled = true;
            } else if p.is_one() {
                let mut rx = mk_cop(K_X, op.cc); rx.t = op.t; out.push(rx); handled = true;
            } else if p.lo == f2[0].lo && p.hi == f2[0].hi {
                if p.c != f2[0].c { let mut rx = mk_cop(K_X, op.cc); rx.t = op.t; out.push(rx); }
                let mut rcx = mk_cop(K_CX, op.cc); rcx.c1 = op.c1; rcx.t = op.t; out.push(rcx); handled = true;
            } else if p.lo == f2[1].lo && p.hi == f2[1].hi {
                if p.c != f2[1].c { let mut rx = mk_cop(K_X, op.cc); rx.t = op.t; out.push(rx); }
                let mut rcx = mk_cop(K_CX, op.cc); rcx.c1 = op.c2; rcx.t = op.t; out.push(rcx); handled = true;
            } else if was_seen {
                if let Some(w) = sm.find(p.lo, p.hi, t) {
                    if sm.qv[w].c != p.c { let mut rx = mk_cop(K_X, op.cc); rx.t = op.t; out.push(rx); }
                    let mut rcx = mk_cop(K_CX, op.cc); rcx.c1 = w as u32; rcx.t = op.t; out.push(rcx); handled = true;
                }
            }
        }
        if !handled { out.push(op); }
        sm.step(&mut bv, &bmap, &mut pm, &mut atoms, &cstack, &op);
    }
    std::mem::swap(ops, out);
    zf_saved
}

// =========================================================================
// Exact Conservative Occupancy Profile (matching `pass_compact`)
// =========================================================================

fn compute_compact_occ(ops: &[COp]) -> Option<(Vec<i32>, i32)> {
    let n = ops.len();
    let (nq, nb_raw) = bounds_qb(ops);
    if n == 0 || nq == 0 { return None; }
    let bmap = BitMap::build(ops, nb_raw);
    let (q_abi, b_abi, saw_append) = find_abi_slots(ops, nq, &bmap);
    if !saw_append { return None; }

    let mut qv = vec![SYM_ZERO; nq];
    let mut bv = vec![SYM_ZERO; bmap.count()];
    let mut q_start = vec![NONE; nq];
    let mut q_end = vec![0u32; nq];
    let mut q_min_d = vec![0u32; nq];
    let mut q_min_f = vec![0u32; nq];
    let mut diff = vec![0i32; n + 2];

    let mut atoms = 0u64;
    for q in 0..nq { if q_abi[q] { qv[q] = sym_fresh(&mut atoms); } }
    for b in 0..bmap.count() { if b_abi[b] { bv[b] = sym_fresh(&mut atoms); } }

    let mut fstack: Vec<u32> = Vec::with_capacity(32);
    let mut cstack: Vec<SymVal> = Vec::with_capacity(32);
    let mut next_fid = 1u32;

    for (i, &op) in ops.iter().enumerate() {
        let iu = i as u32;
        match op.kind {
            K_REG | K_APP | K_DBG => continue,
            K_PUSH => {
                let db = bmap.get(op.cc);
                fstack.push(next_fid); next_fid = next_fid.wrapping_add(1);
                cstack.push(if db != NONE { bv[db as usize] } else { sym_fresh(&mut atoms) });
                continue;
            }
            K_POP => { fstack.pop(); cstack.pop(); continue; }
            _ => {}
        }
        let sp = fstack.len() as u32;
        for qid in [op.c2, op.c1, op.t] {
            if qid == NONE { continue; }
            let q = qid as usize;
            if q >= nq || q_abi[q] { continue; }
            if q_start[q] == NONE {
                q_start[q] = iu; q_end[q] = iu; q_min_d[q] = sp;
                q_min_f[q] = if sp > 0 { fstack[sp as usize - 1] } else { 0 };
            } else {
                q_end[q] = iu;
                while q_min_d[q] > 0 && (sp < q_min_d[q] || fstack[q_min_d[q] as usize - 1] != q_min_f[q]) {
                    q_min_d[q] -= 1;
                    q_min_f[q] = if q_min_d[q] > 0 { fstack[q_min_d[q] as usize - 1] } else { 0 };
                }
            }
            if op.kind == K_SWAP { q_min_d[q] = 0; q_min_f[q] = 0; }
        }
        sym_step_plain(&mut qv, &mut bv, &bmap, None, &mut atoms, &cstack, &op);
        for qid in [op.c2, op.c1, op.t] {
            if qid == NONE { continue; }
            let q = qid as usize;
            if q >= nq || q_abi[q] || q_start[q] == NONE { continue; }
            let sym_z = qv[q].is_zero();
            let c_rst = matches!(op.kind, K_HMR | K_R) && op.t as usize == q && op.cc == NONE
                && sp == q_min_d[q] && (sp == 0 || fstack[sp as usize - 1] == q_min_f[q]);
            if sym_z || c_rst {
                diff[q_start[q] as usize] += 1; diff[i + 1] -= 1; q_start[q] = NONE; qv[q] = SYM_ZERO;
            }
        }
    }

    for q in 0..nq {
        if q_abi[q] { diff[0] += 1; diff[n] -= 1; }
        else if q_start[q] != NONE { diff[q_start[q] as usize] += 1; diff[q_end[q] as usize + 1] -= 1; }
    }
    let mut occ = vec![0i32; n];
    let (mut cur, mut peak) = (0i32, 0i32);
    for i in 0..n { cur += diff[i]; occ[i] = cur; if cur > peak { peak = cur; } }
    Some((occ, peak))
}

// =========================================================================
// Pass 7: HP3 Zero-Extra-Qubit Product Holds (`pass_hp3_holds`)
// =========================================================================

#[derive(Clone, Copy)]
struct HoldCand {
    p_lo: u64, p_hi: u64, p_c: u8,
    copy_pos: u32, rebuild_op: u32, src_wire: u32,
    copy_before: bool, comp: bool, is_nz: bool, is_cond: bool,
}
#[derive(Clone, Copy)]
struct ActiveHold { wire: u32, start_op: u32, end_op: u32, h_c: u8 }

fn pass_hp3_holds(ops: &mut Vec<COp>, out: &mut Vec<COp>) -> usize {
    let n = ops.len();
    let (nq, nb_raw) = bounds_qb(ops);
    if n < 4 || nq == 0 { return 0; }
    let Some((mut occ, peak_occ)) = compute_compact_occ(ops) else { return 0; };
    let bmap = BitMap::build(ops, nb_raw);
    let (q_abi, b_abi, _) = find_abi_slots(ops, nq, &bmap);

    let mut pm = SymPfacMap::new();
    let mut sm = SymMemIdx::new(nq);
    let mut bv = vec![SYM_ZERO; bmap.count()];
    let mut atoms = 0u64;
    for q in 0..nq { if q_abi[q] { sm.set(q, sym_fresh(&mut atoms)); } }
    for b in 0..bmap.count() { if b_abi[b] { bv[b] = sym_fresh(&mut atoms); } }

    let mut lastp = SymTrackTable::new(1 << 16);
    let mut gone = SymTrackTable::new(1 << 16);
    let mut cands: Vec<HoldCand> = Vec::with_capacity(4096);
    let mut cstack: Vec<SymVal> = Vec::with_capacity(32);

    for (i, &op) in ops.iter().enumerate() {
        let iu = i as u32;
        match op.kind {
            K_PUSH => {
                let db = bmap.get(op.cc);
                cstack.push(if db != NONE { bv[db as usize] } else { sym_fresh(&mut atoms) });
                continue;
            }
            K_POP => { cstack.pop(); continue; }
            k if !supports_cond(k) => continue,
            _ => {}
        }
        if op.kind == K_CCX && cstack.is_empty()
            && op.c1 != op.c2 && op.c1 != op.t && op.c2 != op.t
            && (op.c1 as usize) < nq && (op.c2 as usize) < nq && (op.t as usize) < nq
        {
            let (p, _) = pm.prod(&[sm.qv[op.c1 as usize], sm.qv[op.c2 as usize]]);
            if p.is_nonconst() {
                let is_nz = !(sm.qv[op.t as usize].is_zero() && op.cc == NONE);
                let is_cond = op.cc != NONE;
                let prev = lastp.get(p.lo, p.hi);
                let ge = gone.get(p.lo, p.hi);
                let mut cand: Option<HoldCand> = None;
                if let Some(pr) = prev {
                    if pr.op < iu {
                        let mut hc = HoldCand { p_lo: p.lo, p_hi: p.hi, p_c: p.c, copy_pos: pr.op, rebuild_op: iu, src_wire: pr.tgt, copy_before: false, comp: pr.c != p.c, is_nz, is_cond };
                        if let Some(g) = ge {
                            if g.op > pr.op && g.op < iu && g.stack_empty {
                                hc.copy_pos = g.op; hc.src_wire = g.tgt; hc.copy_before = true; hc.comp = g.c != p.c;
                            }
                        }
                        cand = Some(hc);
                    }
                } else if let Some(g) = ge {
                    if g.op < iu && g.stack_empty {
                        cand = Some(HoldCand { p_lo: p.lo, p_hi: p.hi, p_c: p.c, copy_pos: g.op, rebuild_op: iu, src_wire: g.tgt, copy_before: true, comp: g.c != p.c, is_nz, is_cond });
                    }
                }
                if let Some(hc) = cand { cands.push(hc); }
                if !is_nz { lastp.put(TrackEnt { lo: p.lo, hi: p.hi, op: iu, tgt: op.t, c: p.c, stack_empty: true }); }
            }
        }
        let tw = [op.c2, op.c1, op.t];
        let mut old_v = [SYM_ZERO; 3];
        for k in 0..3 { if tw[k] != NONE && (tw[k] as usize) < nq { old_v[k] = sm.qv[tw[k] as usize]; } }
        let se = cstack.is_empty();
        sm.step(&mut bv, &bmap, &mut pm, &mut atoms, &cstack, &op);
        for k in 0..3 {
            if tw[k] == NONE || (tw[k] as usize) >= nq { continue; }
            let w = tw[k] as usize;
            if old_v[k].is_nonconst() && sm.qv[w] != old_v[k] && !sm.has_any(old_v[k].lo, old_v[k].hi) {
                gone.put(TrackEnt { lo: old_v[k].lo, hi: old_v[k].hi, op: iu, tgt: w as u32, c: old_v[k].c, stack_empty: se });
            }
        }
    }

    if cands.is_empty() { return 0; }
    cands.sort_unstable_by_key(|c| ((c.rebuild_op - c.copy_pos) as u64 * if c.is_cond { 2 } else { 1 }, c.is_nz, c.copy_pos));

    let n_blks = n.div_ceil(OCC_BLK);
    let mut blk_max = vec![0i32; n_blks];
    for (bi, bm) in blk_max.iter_mut().enumerate() {
        let lo = bi * OCC_BLK; let hi = (lo + OCC_BLK).min(n);
        let mut m = 0i32; for &v in &occ[lo..hi] { if v > m { m = v; } }
        *bm = m;
    }
    let fits = |s: usize, e: usize, occ: &[i32], blk_max: &[i32]| -> bool {
        let (bs, be) = (s / OCC_BLK, e / OCC_BLK);
        if bs == be { return occ[s..=e].iter().all(|&v| v < peak_occ); }
        if !occ[s..((bs + 1) * OCC_BLK)].iter().all(|&v| v < peak_occ) { return false; }
        for &bm in &blk_max[(bs + 1)..be] { if bm >= peak_occ { return false; } }
        occ[(be * OCC_BLK)..=e].iter().all(|&v| v < peak_occ)
    };
    let bump = |s: usize, e: usize, occ: &mut [i32], blk_max: &mut [i32]| {
        for x in s..=e { occ[x] += 1; let bi = x / OCC_BLK; if occ[x] > blk_max[bi] { blk_max[bi] = occ[x]; } }
    };

    let mut before_ops: HashMap<usize, Vec<COp>> = HashMap::new();
    let mut after_ops: HashMap<usize, Vec<COp>> = HashMap::new();
    let mut rebuild_h = vec![NONE; n];
    let mut rebuild_m = vec![NONE; n];
    let mut rebuild_clear = vec![false; n];
    let mut rebuild_comp = vec![false; n];
    let mut active: HashMap<(u64, u64), ActiveHold> = HashMap::new();
    let (mut next_bit, mut n_wires, mut placed) = (nb_raw, 0u32, 0usize);

    for c in cands {
        let (s, e) = (c.copy_pos as usize, c.rebuild_op as usize);
        if e <= s || e - s > 2_000_000 || rebuild_h[e] != NONE { continue; }
        let p_key = (c.p_lo, c.p_hi);
        if let Some(ah) = active.get_mut(&p_key) {
            if (ah.start_op as usize) <= s && (ah.end_op as usize) < e && e - (ah.end_op as usize) <= 2_000_000 {
                let prev_e = ah.end_op as usize;
                if fits(prev_e + 1, e, &occ, &blk_max) {
                    bump(prev_e + 1, e, &mut occ, &mut blk_max);
                    rebuild_clear[prev_e] = false; rebuild_m[prev_e] = NONE;
                    rebuild_h[e] = ah.wire; rebuild_clear[e] = true; rebuild_comp[e] = ah.h_c != c.p_c;
                    if c.is_nz { rebuild_m[e] = next_bit; next_bit += 1; }
                    ah.end_op = c.rebuild_op; placed += 1; continue;
                }
            }
        }
        if !fits(s, e, &occ, &blk_max) { continue; }
        bump(s, e, &mut occ, &mut blk_max);
        let h_wire = nq as u32 + n_wires; n_wires += 1; placed += 1;
        rebuild_h[e] = h_wire; rebuild_clear[e] = true; rebuild_comp[e] = false;
        if c.is_nz { rebuild_m[e] = next_bit; next_bit += 1; }
        active.insert(p_key, ActiveHold { wire: h_wire, start_op: c.copy_pos, end_op: c.rebuild_op, h_c: c.p_c });
        let ent = (if c.copy_before { &mut before_ops } else { &mut after_ops }).entry(s).or_default();
        let mut rcx = mk_cop(K_CX, NONE); rcx.c1 = c.src_wire; rcx.t = h_wire; ent.push(rcx);
        if c.comp { let mut rx = mk_cop(K_X, NONE); rx.t = h_wire; ent.push(rx); }
    }

    if placed == 0 { return 0; }
    out.clear();
    for (i, &o) in ops.iter().enumerate() {
        if let Some(ins) = before_ops.get(&i) { out.extend_from_slice(ins); }
        if rebuild_h[i] != NONE {
            let (hw, ti, cc, cp) = (rebuild_h[i], o.t, o.cc, rebuild_comp[i]);
            if !rebuild_clear[i] {
                if cp { let mut rx = mk_cop(K_X, cc); rx.t = ti; out.push(rx); }
                let mut c1 = mk_cop(K_CX, cc); c1.c1 = hw; c1.t = ti; out.push(c1);
            } else if rebuild_m[i] == NONE {
                if cp { let mut rx = mk_cop(K_X, NONE); rx.t = hw; out.push(rx); }
                let mut c1 = mk_cop(K_CX, NONE); c1.c1 = hw; c1.t = ti;
                let mut c2 = mk_cop(K_CX, NONE); c2.c1 = ti; c2.t = hw;
                out.push(c1); out.push(c2);
            } else {
                let mf = rebuild_m[i];
                if cp { let mut rx = mk_cop(K_X, NONE); rx.t = hw; out.push(rx); }
                let mut c1 = mk_cop(K_CX, cc); c1.c1 = hw; c1.t = ti;
                let mut hm = mk_cop(K_HMR, NONE); hm.t = hw; hm.ct = mf;
                let mut cz = mk_cop(K_CZ, mf); cz.c1 = o.c1; cz.t = o.c2;
                out.push(c1); out.push(hm); out.push(cz);
            }
        } else { out.push(o); }
        if let Some(ins) = after_ops.get(&i) { out.extend_from_slice(ins); }
    }
    std::mem::swap(ops, out);
    placed
}

// =========================================================================
// Pass 8: Exact Bit-0 Gidney Carry-Chain Deferral (`pass_carry_defer`)
// =========================================================================

struct CarryDeferCand {
    m: usize, s_cnt: usize, b0: usize, b1: usize, b_slot: u32,
    a: Vec<u32>, s: Vec<u32>, c: Vec<u32>, ccx_op: Vec<usize>,
    uncomp_lo: Vec<usize>, uncomp_hi: Vec<usize>, tc: Vec<u32>, tmp_bit: u32,
}

fn emit_maj_clifford(out: &mut Vec<COp>, a: u32, s: u32, h: u32, bit: u32) {
    let mut z1 = mk_cop(K_Z, bit); z1.t = a; out.push(z1);
    let mut cz1 = mk_cop(K_CZ, bit); cz1.c1 = a; cz1.t = s; out.push(cz1);
    if h != NONE {
        let mut z2 = mk_cop(K_Z, bit); z2.t = h; out.push(z2);
        let mut cz2 = mk_cop(K_CZ, bit); cz2.c1 = a; cz2.t = h; out.push(cz2);
        let mut cz3 = mk_cop(K_CZ, bit); cz3.c1 = h; cz3.t = s; out.push(cz3);
    }
}

fn pass_carry_defer(ops: &mut Vec<COp>, out: &mut Vec<COp>) -> usize {
    let n = ops.len();
    if n < 32 { return 0; }
    let (nq, nb_raw) = bounds_qb(ops);
    if nq == 0 { return 0; }
    let mut occ_cache: Option<(Vec<i32>, i32)> = None;
    let bmap = BitMap::build(ops, nb_raw);
    let (_, b_abi, _) = find_abi_slots(ops, nq, &bmap);

    let mut bit_hmr = vec![NONE; bmap.count()];
    let mut last_bit_touch = vec![0u32; bmap.count()];
    for (idx, op) in ops.iter().enumerate() {
        if op.cc != NONE {
            let db = bmap.get(op.cc);
            if db != NONE { last_bit_touch[db as usize] = idx as u32; }
        }
        if op.ct != NONE {
            let db = bmap.get(op.ct);
            if db != NONE { last_bit_touch[db as usize] = idx as u32; }
        }
    }
    let mut last_ccx = vec![NONE; nq];
    let mut extra = vec![0i32; n + 1];
    let mut claimed = vec![false; n];
    let mut acc: Vec<CarryDeferCand> = Vec::new();
    let mut mark_q = vec![0u32; nq];
    let (mut mark_epoch, mut sp) = (0u32, 0u32);

    for i in 0..n {
        let o = ops[i];
        if o.kind == K_PUSH {
            let db = bmap.get(o.cc);
            if sp == 0 && db != NONE && !b_abi[db as usize] && bit_hmr[db as usize] != NONE {
                let hi = bit_hmr[db as usize] as usize;
                let b_slot = o.cc;
                let (mut d, mut j, mut ccx_cnt, mut has_meta) = (1i32, i + 1, 0usize, false);
                while j < n && d > 0 {
                    match ops[j].kind {
                        K_PUSH => d += 1, K_POP => d -= 1, K_CCX => ccx_cnt += 1,
                        K_REG | K_APP => has_meta = true, _ => {}
                    }
                    j += 1;
                }
                let b1 = j - 1;
                let w = ops[hi].t as usize;
                let top_ccx = if w < nq { last_ccx[w] } else { NONE };
                let p_ok = top_ccx != NONE
                    && (top_ccx as usize) >= 2
                    && (top_ccx as usize) + 1 < hi
                    && !claimed[top_ccx as usize]
                    && ops[top_ccx as usize + 1].kind == K_CX
                    && ops[top_ccx as usize + 1].cc == NONE
                    && ops[top_ccx as usize + 1].t == w as u32;
                if d == 0 && !has_meta && ccx_cnt > 0 && hi < i && !claimed[hi] && !claimed[i] && p_ok {
                    let mut b_only = true;
                    for t in (hi + 1)..i {
                        if ops[t].cc == b_slot || (writes_bit(ops[t].kind) && ops[t].ct == b_slot) { b_only = false; break; }
                    }
                    if b_only {
                        let b_end = (last_bit_touch[db as usize] as usize + 1).min(n);
                        for t in (b1 + 1)..b_end {
                            if ops[t].cc == b_slot { b_only = false; break; }
                            if writes_bit(ops[t].kind) && ops[t].ct == b_slot {
                                if ops[t].kind == K_BINV || ops[t].cc != NONE { b_only = false; }
                                break;
                            }
                        }
                    }
                    if b_only {
                        let (mut rev_a, mut rev_s, mut rev_c, mut rev_ccx) = (Vec::new(), Vec::new(), Vec::new(), Vec::new());
                        let (mut is_bit0, mut p, mut cur_c) = (false, top_ccx as usize, w as u32);
                        while rev_a.len() < 258 {
                            if p >= 2 && p + 1 < hi
                                && ops[p + 1].kind == K_CX && ops[p + 1].cc == NONE && ops[p + 1].t == cur_c
                                && ops[p - 1].kind == K_CX && ops[p - 1].cc == NONE
                                && ops[p - 2].kind == K_CX && ops[p - 2].cc == NONE
                                && ops[p - 1].c1 == ops[p + 1].c1 && ops[p - 2].c1 == ops[p + 1].c1
                            {
                                let prev_c = ops[p + 1].c1;
                                let (qa, qb, t1, t2) = (ops[p].c1, ops[p].c2, ops[p - 1].t, ops[p - 2].t);
                                if (t1 == qa && t2 == qb) || (t1 == qb && t2 == qa) {
                                    rev_a.push(qa); rev_s.push(qb); rev_c.push(cur_c); rev_ccx.push(p);
                                    if p >= 6 && ops[p - 4].kind == K_CCX && ops[p - 4].cc == NONE && ops[p - 4].t == prev_c {
                                        p -= 4; cur_c = prev_c; continue;
                                    } else if p >= 3 && ops[p - 3].kind == K_CCX && ops[p - 3].cc == NONE && ops[p - 3].t == prev_c {
                                        rev_a.push(ops[p - 3].c1); rev_s.push(ops[p - 3].c2);
                                        rev_c.push(prev_c); rev_ccx.push(p - 3);
                                        is_bit0 = true; break;
                                    }
                                }
                            }
                            break;
                        }
                        let m = rev_a.len();
                        if is_bit0 && m >= 2 {
                            rev_a.reverse(); rev_s.reverse(); rev_c.reverse(); rev_ccx.reverse();
                            let (mut hmr_pos, mut uncomp_lo, mut uncomp_hi) = (vec![0usize; m], vec![0usize; m], vec![0usize; m]);
                            let (mut uok, mut up) = (true, (top_ccx as usize) + 2);
                            if up + 2 < hi && ops[up].kind == K_CX && ops[up + 1].kind == K_CX && ops[up + 2].kind == K_CX
                                && ops[up + 1].c1 == rev_c[m - 2] && ops[up + 2].c1 == rev_c[m - 2]
                            {
                                if ops[up].c1 == rev_s[m - 1] && ops[up].t == rev_a[m - 1] { std::mem::swap(&mut rev_a[m - 1], &mut rev_s[m - 1]); }
                                if !(ops[up].c1 == rev_a[m - 1] && ops[up].t == rev_s[m - 1]) { uok = false; }
                                up += 3;
                            } else { uok = false; }
                            for k in (1..=(m - 2)).rev() {
                                if !uok || up + 5 >= hi { uok = false; break; }
                                let (u0, u1, u2, u3, u4, u5) = (ops[up], ops[up + 1], ops[up + 2], ops[up + 3], ops[up + 4], ops[up + 5]);
                                if u0.kind == K_CX && u0.c1 == rev_c[k - 1] && u0.t == rev_c[k]
                                    && u1.kind == K_HMR && u1.t == rev_c[k] && u1.cc == NONE
                                    && u2.kind == K_CZ && u2.cc == u1.ct
                                    && ((u2.c1 == rev_a[k] && u2.t == rev_s[k]) || (u2.c1 == rev_s[k] && u2.t == rev_a[k]))
                                    && u3.kind == K_CX && u4.kind == K_CX && u5.kind == K_CX
                                    && u4.c1 == rev_c[k - 1] && u5.c1 == rev_c[k - 1]
                                {
                                    if u3.c1 == rev_s[k] && u3.t == rev_a[k] { std::mem::swap(&mut rev_a[k], &mut rev_s[k]); }
                                    if !(u3.c1 == rev_a[k] && u3.t == rev_s[k]) { uok = false; break; }
                                    uncomp_lo[k] = up; hmr_pos[k] = up + 1; uncomp_hi[k] = up + 2; up += 6;
                                } else { uok = false; break; }
                            }
                            let mut uncomp_end = 0usize;
                            if uok {
                                if up + 2 < hi && ops[up].kind == K_HMR && ops[up].t == rev_c[0] && ops[up].cc == NONE
                                    && ops[up + 1].kind == K_CZ && ops[up + 1].cc == ops[up].ct
                                    && ((ops[up + 1].c1 == rev_a[0] && ops[up + 1].t == rev_s[0]) || (ops[up + 1].c1 == rev_s[0] && ops[up + 1].t == rev_a[0]))
                                    && ops[up + 2].kind == K_CX
                                {
                                    if ops[up + 2].c1 == rev_s[0] && ops[up + 2].t == rev_a[0] { std::mem::swap(&mut rev_a[0], &mut rev_s[0]); }
                                    if !(ops[up + 2].c1 == rev_a[0] && ops[up + 2].t == rev_s[0]) { uok = false; }
                                    uncomp_lo[0] = up; hmr_pos[0] = up; uncomp_hi[0] = up + 1; uncomp_end = up + 3;
                                } else { uok = false; }
                            }
                            if uok {
                                mark_epoch += 1;
                                for k in 0..m {
                                    let (ak, sk, ck) = (rev_a[k] as usize, rev_s[k] as usize, rev_c[k] as usize);
                                    if ak >= nq || sk >= nq || ck >= nq || ak == sk || mark_q[ak] == mark_epoch || mark_q[sk] == mark_epoch { uok = false; break; }
                                    mark_q[ak] = mark_epoch; mark_q[sk] = mark_epoch;
                                }
                                if uok { for k in 0..m { let ck = rev_c[k] as usize; if mark_q[ck] == mark_epoch { uok = false; break; } mark_q[ck] = mark_epoch; } }
                                if uok {
                                    for k in 0..(m - 1) { mark_q[rev_c[k] as usize] = 0; }
                                    for t in uncomp_end..hi {
                                        let x = ops[t];
                                        if claimed[t] { uok = false; break; }
                                        if x.t != NONE && (x.t as usize) < nq && mark_q[x.t as usize] == mark_epoch && op_writes_q(&x, x.t) { uok = false; break; }
                                        if x.kind == K_SWAP && (x.c1 as usize) < nq && mark_q[x.c1 as usize] == mark_epoch { uok = false; break; }
                                    }
                                }
                            }
                            let (mut exact_push, mut tc, mut tmp_bit) = (false, vec![0u32; m], NONE);
                            if uok && ccx_cnt == m - 1 && i + m + 1 < b1 {
                                let mut ex = (0..m).all(|k| ops[i + 1 + k].kind == K_X && ops[i + 1 + k].t == rev_s[k]);
                                let mut pp = i + 1 + m;
                                if ex && pp < b1 && ops[pp].kind == K_CCX
                                    && ((ops[pp].c1 == rev_a[0] && ops[pp].c2 == rev_s[0]) || (ops[pp].c1 == rev_s[0] && ops[pp].c2 == rev_a[0]))
                                {
                                    tc[0] = ops[pp].t; pp += 1;
                                    for k in 1..(m - 1) {
                                        if pp + 3 >= b1 { ex = false; break; }
                                        if ops[pp].kind == K_CX && ops[pp].c1 == tc[k - 1]
                                            && ops[pp + 1].kind == K_CX && ops[pp + 1].c1 == tc[k - 1]
                                            && ops[pp + 2].kind == K_CCX
                                            && ((ops[pp + 2].c1 == rev_a[k] && ops[pp + 2].c2 == rev_s[k]) || (ops[pp + 2].c1 == rev_s[k] && ops[pp + 2].c2 == rev_a[k]))
                                            && ops[pp + 3].kind == K_CX && ops[pp + 3].c1 == tc[k - 1] && ops[pp + 3].t == ops[pp + 2].t
                                        { tc[k] = ops[pp + 2].t; pp += 4; } else { ex = false; break; }
                                    }
                                    if ex {
                                        for x in &ops[pp..b1] { if x.kind == K_HMR { tmp_bit = x.ct; break; } }
                                        if tmp_bit != NONE { exact_push = true; }
                                    }
                                }
                            }
                            if uok {
                                let mut bits_dead = true;
                                for t in (i + 1)..b1 {
                                    let x = ops[t];
                                    if writes_bit(x.kind) && x.ct != NONE {
                                        let sbit = x.ct;
                                        let dbs = bmap.get(sbit);
                                        if dbs != NONE && b_abi[dbs as usize] { bits_dead = false; break; }
                                        let (mut dd, mut cov) = (0i32, -1i32);
                                        for y in &ops[(b1 + 1)..n] {
                                            let rd = y.cc == sbit || (y.kind == K_BINV && y.ct == sbit);
                                            if rd && cov < 0 { bits_dead = false; break; }
                                            if matches!(y.kind, K_HMR | K_BS0 | K_BS1) && y.ct == sbit {
                                                if y.cc != NONE { if cov < 0 { bits_dead = false; break; } }
                                                else if dd == 0 { break; } else if cov < 0 || dd < cov { cov = dd; }
                                            }
                                            if y.kind == K_PUSH { dd += 1; }
                                            else if y.kind == K_POP { dd -= 1; if cov >= 0 && dd < cov { cov = -1; } }
                                        }
                                        if !bits_dead { break; }
                                    }
                                }
                                if !bits_dead { uok = false; }
                            }
                            if uok {
                                if occ_cache.is_none() {
                                    occ_cache = compute_compact_occ(ops);
                                    if occ_cache.is_none() { return 0; }
                                }
                                let (ref occ, peak_occ) = *occ_cache.as_ref().unwrap();
                                let max_s = m - 1;
                                let x_end = if i > hi { i - 1 } else { hi };
                                let mut lim_s = max_s;
                                for seg in 1..=max_s {
                                    if lim_s == 0 { break; }
                                    let seg_lo = hmr_pos[m - 1 - seg] + 1;
                                    let seg_hi = if seg < max_s { hmr_pos[m - 2 - seg] } else { x_end };
                                    let mut smax = 0i32;
                                    for x in seg_lo..=seg_hi { smax = smax.max(occ[x] + extra[x]); }
                                    let cap = peak_occ - smax;
                                    if cap < 0 { lim_s = 0; } else if (cap as usize) < seg && (cap as usize) < lim_s { lim_s = cap as usize; }
                                }
                                let best_s = if lim_s == max_s || exact_push { lim_s } else { 0 };
                                if best_s >= 1 {
                                    for seg in 1..=max_s {
                                        let seg_lo = hmr_pos[m - 1 - seg] + 1;
                                        let seg_hi = if seg < max_s { hmr_pos[m - 2 - seg] } else { x_end };
                                        let add = best_s.min(seg) as i32;
                                        for x in seg_lo..=seg_hi { extra[x] += add; }
                                    }
                                    for x in rev_ccx[0]..=b1 { claimed[x] = true; }
                                    acc.push(CarryDeferCand { m, s_cnt: best_s, b0: i, b1, b_slot, a: rev_a, s: rev_s, c: rev_c, ccx_op: rev_ccx, uncomp_lo, uncomp_hi, tc, tmp_bit });
                                }
                            }
                        }
                    }
                }
            }
            sp += 1; continue;
        }
        if o.kind == K_POP { sp = sp.saturating_sub(1); continue; }
        if o.kind == K_CCX && sp == 0 && (o.t as usize) < nq { last_ccx[o.t as usize] = i as u32; }
        if o.kind == K_HMR && sp == 0 && o.cc == NONE {
            let db = bmap.get(o.ct); if db != NONE { bit_hmr[db as usize] = i as u32; }
        } else if matches!(o.kind, K_BS0 | K_BS1 | K_BINV) && o.ct != NONE {
            let db = bmap.get(o.ct); if db != NONE { bit_hmr[db as usize] = NONE; }
        }
    }

    if acc.is_empty() { return 0; }
    let mut del_op = vec![false; n];
    let mut b0_cid = vec![NONE; n];
    let mut h_base = vec![0u32; acc.len()];
    let (mut next_q, mut next_b) = (nq as u32, nb_raw);

    for (ci, cd) in acc.iter().enumerate() {
        h_base[ci] = next_q;
        let lo_k = cd.m - 1 - cd.s_cnt;
        for k in lo_k..=(cd.m - 2) {
            let hw = next_q; next_q += 1;
            let orig_c = cd.c[k];
            for t in cd.ccx_op[k]..cd.uncomp_lo[k] {
                if ops[t].c2 == orig_c { ops[t].c2 = hw; }
                if ops[t].c1 == orig_c { ops[t].c1 = hw; }
                if ops[t].t == orig_c { ops[t].t = hw; }
            }
            for t in cd.uncomp_lo[k]..=cd.uncomp_hi[k] { del_op[t] = true; }
        }
        b0_cid[cd.b0] = ci as u32;
    }

    out.clear();
    let mut i = 0usize;
    while i < n {
        if b0_cid[i] != NONE {
            let ci = b0_cid[i] as usize;
            let cd = &acc[ci];
            let lo_k = cd.m - 1 - cd.s_cnt;
            let h_top = h_base[ci] + (cd.s_cnt as u32 - 1);
            emit_maj_clifford(out, cd.a[cd.m - 1], cd.s[cd.m - 1], h_top, cd.b_slot);
            for k in ((lo_k + 1)..=(cd.m - 2)).rev() {
                let hk = h_base[ci] + (k - lo_k) as u32;
                let hp = h_base[ci] + (k - 1 - lo_k) as u32;
                let mk = next_b; next_b += 1;
                let mut hm = mk_cop(K_HMR, NONE); hm.t = hk; hm.ct = mk; out.push(hm);
                emit_maj_clifford(out, cd.a[k], cd.s[k], hp, mk);
            }
            let (h_lo, m_lo) = (h_base[ci], next_b); next_b += 1;
            let mut hml = mk_cop(K_HMR, NONE); hml.t = h_lo; hml.ct = m_lo; out.push(hml);
            if lo_k == 0 {
                emit_maj_clifford(out, cd.a[0], cd.s[0], NONE, m_lo);
            } else {
                out.push(mk_cop(K_PUSH, m_lo));
                for k in 0..=lo_k { let mut xo = mk_cop(K_X, NONE); xo.t = cd.s[k]; out.push(xo); }
                let mut c0 = mk_cop(K_CCX, NONE); c0.c2 = cd.s[0]; c0.c1 = cd.a[0]; c0.t = cd.tc[0]; out.push(c0);
                for k in 1..lo_k {
                    let mut x1 = mk_cop(K_CX, NONE); x1.c1 = cd.tc[k - 1]; x1.t = cd.a[k];
                    let mut x2 = mk_cop(K_CX, NONE); x2.c1 = cd.tc[k - 1]; x2.t = cd.s[k];
                    let mut cc = mk_cop(K_CCX, NONE); cc.c2 = cd.s[k]; cc.c1 = cd.a[k]; cc.t = cd.tc[k];
                    let mut x3 = mk_cop(K_CX, NONE); x3.c1 = cd.tc[k - 1]; x3.t = cd.tc[k];
                    out.extend_from_slice(&[x1, x2, cc, x3]);
                }
                let (tp, al, sl) = (cd.tc[lo_k - 1], cd.a[lo_k], cd.s[lo_k]);
                let mut p1 = mk_cop(K_CX, NONE); p1.c1 = tp; p1.t = al;
                let mut p2 = mk_cop(K_CX, NONE); p2.c1 = tp; p2.t = sl;
                let mut p3 = mk_cop(K_CZ, NONE); p3.c1 = al; p3.t = sl;
                let mut p4 = mk_cop(K_CX, NONE); p4.c1 = tp; p4.t = sl;
                let mut p5 = mk_cop(K_CX, NONE); p5.c1 = tp; p5.t = al;
                let mut p6 = mk_cop(K_Z, NONE); p6.t = tp;
                out.extend_from_slice(&[p1, p2, p3, p4, p5, p6]);
                for k in (1..lo_k).rev() {
                    let mut u1 = mk_cop(K_CX, NONE); u1.c1 = cd.tc[k - 1]; u1.t = cd.tc[k];
                    let mut u2 = mk_cop(K_HMR, NONE); u2.t = cd.tc[k]; u2.ct = cd.tmp_bit;
                    let mut u3 = mk_cop(K_CZ, cd.tmp_bit); u3.c1 = cd.a[k]; u3.t = cd.s[k];
                    let mut u4 = mk_cop(K_CX, NONE); u4.c1 = cd.tc[k - 1]; u4.t = cd.s[k];
                    let mut u5 = mk_cop(K_CX, NONE); u5.c1 = cd.tc[k - 1]; u5.t = cd.a[k];
                    out.extend_from_slice(&[u1, u2, u3, u4, u5]);
                }
                let mut h0 = mk_cop(K_HMR, NONE); h0.t = cd.tc[0]; h0.ct = cd.tmp_bit;
                let mut z0 = mk_cop(K_CZ, cd.tmp_bit); z0.c1 = cd.a[0]; z0.t = cd.s[0];
                out.push(h0); out.push(z0);
                for k in 0..=lo_k { let mut xo = mk_cop(K_X, NONE); xo.t = cd.s[k]; out.push(xo); }
                out.push(mk_cop(K_POP, NONE));
            }
            i = cd.b1 + 1; continue;
        }
        if !del_op[i] { out.push(ops[i]); }
        i += 1;
    }
    std::mem::swap(ops, out);
    acc.len()
}

// =========================================================================
// Pass 9: ABI-Preserving Live-Range Qubit & Classical-Bit Compaction (in-place!)
// =========================================================================

struct LiveSeg { start: u32, end: u32, phys_id: u32, next_for_orig: u32 }

fn color_segments_greedy(segs: &mut [LiveSeg], order: Option<&[usize]>, locked_ids: &[u32], init_cap: u32) -> u32 {
    let mut max_locked = 0u32;
    for &id in locked_ids { max_locked = max_locked.max(id + 1); }
    let mut locked = vec![false; max_locked.max(init_cap) as usize];
    for &id in locked_ids { locked[id as usize] = true; }

    let mut active: BinaryHeap<Reverse<(u32, u32)>> = BinaryHeap::new();
    let mut free_ids: BinaryHeap<Reverse<u32>> = BinaryHeap::new();
    let (mut next_id, mut max_used) = (0u32, max_locked);

    let count = order.map_or(segs.len(), |o| o.len());
    for idx in 0..count {
        let si = order.map_or(idx, |o| o[idx]);
        let st = segs[si].start;
        while let Some(&Reverse((end, pid))) = active.peek() {
            if end < st { active.pop(); free_ids.push(Reverse(pid)); } else { break; }
        }
        let pid = if let Some(Reverse(f)) = free_ids.pop() { f } else {
            while (next_id as usize) < locked.len() && locked[next_id as usize] { next_id += 1; }
            let p = next_id; next_id += 1; p
        };
        segs[si].phys_id = pid;
        max_used = max_used.max(pid + 1);
        active.push(Reverse((segs[si].end, pid)));
    }
    max_used
}

fn pass_compact(ops: &mut [COp]) {
    let n = ops.len();
    if n == 0 { return; }
    let (nq, orig_nb) = bounds_qb(ops);
    let bmap = BitMap::build(ops, orig_nb);
    let (q_abi, b_abi, saw_append) = find_abi_slots(ops, nq, &bmap);
    if !saw_append { return; }

    let mut max_b_abi = 0u32;
    for (db, &is_abi) in b_abi.iter().enumerate() { if is_abi { max_b_abi = max_b_abi.max(bmap.raw_id(db)); } }
    let compact_bits = bmap.count() > 0 && max_b_abi < 1_048_576;

    let mut qv = vec![SYM_ZERO; nq];
    let mut bv = vec![SYM_ZERO; bmap.count()];
    let (mut q_head, mut q_tail, mut q_cur) = (vec![NONE; nq], vec![NONE; nq], vec![NONE; nq]);
    let (mut q_min_d, mut q_min_f) = (vec![0u32; nq], vec![0u32; nq]);
    let mut qsegs: Vec<LiveSeg> = Vec::with_capacity(65536);

    let (mut b_head, mut b_tail, mut b_cur) = if compact_bits {
        (vec![NONE; bmap.count()], vec![NONE; bmap.count()], vec![NONE; bmap.count()])
    } else { (Vec::new(), Vec::new(), Vec::new()) };
    let mut bsegs: Vec<LiveSeg> = if compact_bits { Vec::with_capacity(65536) } else { Vec::new() };

    let mut atoms = 0u64;
    for q in 0..nq { if q_abi[q] { qv[q] = sym_fresh(&mut atoms); } }
    for b in 0..bmap.count() { if b_abi[b] { bv[b] = sym_fresh(&mut atoms); } }

    let mut fstack: Vec<u32> = Vec::with_capacity(32);
    let mut cstack: Vec<SymVal> = Vec::with_capacity(32);
    let mut next_fid = 1u32;

    for (i, &op) in ops.iter().enumerate() {
        let iu = i as u32;
        if matches!(op.kind, K_REG | K_APP | K_DBG) { continue; }
        if compact_bits && op.cc != NONE {
            let db = bmap.get(op.cc);
            if db != NONE && !b_abi[db as usize] {
                let dbi = db as usize;
                if b_cur[dbi] == NONE {
                    let s = bsegs.len() as u32;
                    bsegs.push(LiveSeg { start: 0, end: iu, phys_id: NONE, next_for_orig: NONE });
                    if b_head[dbi] == NONE { b_head[dbi] = s; } else { bsegs[b_tail[dbi] as usize].next_for_orig = s; }
                    b_tail[dbi] = s; b_cur[dbi] = s;
                } else { bsegs[b_cur[dbi] as usize].end = iu; }
            }
        }
        if op.kind == K_PUSH {
            let db = bmap.get(op.cc);
            fstack.push(next_fid); next_fid = next_fid.wrapping_add(1);
            cstack.push(if db != NONE { bv[db as usize] } else { sym_fresh(&mut atoms) });
            continue;
        }
        if op.kind == K_POP { fstack.pop(); cstack.pop(); continue; }
        let sp = fstack.len() as u32;
        if compact_bits && op.ct != NONE {
            let db = bmap.get(op.ct);
            if db != NONE && !b_abi[db as usize] {
                let dbi = db as usize;
                let is_uncond_def = sp == 0 && op.cc == NONE && matches!(op.kind, K_HMR | K_BS0 | K_BS1);
                if is_uncond_def || b_cur[dbi] == NONE {
                    let s = bsegs.len() as u32;
                    bsegs.push(LiveSeg { start: if is_uncond_def { iu } else { 0 }, end: iu, phys_id: NONE, next_for_orig: NONE });
                    if b_head[dbi] == NONE { b_head[dbi] = s; } else { bsegs[b_tail[dbi] as usize].next_for_orig = s; }
                    b_tail[dbi] = s; b_cur[dbi] = s;
                } else { bsegs[b_cur[dbi] as usize].end = iu; }
            }
        }
        for qid in [op.c2, op.c1, op.t] {
            if qid == NONE { continue; }
            let q = qid as usize;
            if q >= nq || q_abi[q] { continue; }
            if q_cur[q] == NONE {
                let s = qsegs.len() as u32;
                qsegs.push(LiveSeg { start: iu, end: iu, phys_id: NONE, next_for_orig: NONE });
                if q_head[q] == NONE { q_head[q] = s; } else { qsegs[q_tail[q] as usize].next_for_orig = s; }
                q_tail[q] = s; q_cur[q] = s; q_min_d[q] = sp;
                q_min_f[q] = if sp > 0 { fstack[sp as usize - 1] } else { 0 };
            } else {
                qsegs[q_cur[q] as usize].end = iu;
                while q_min_d[q] > 0 && (sp < q_min_d[q] || fstack[q_min_d[q] as usize - 1] != q_min_f[q]) {
                    q_min_d[q] -= 1;
                    q_min_f[q] = if q_min_d[q] > 0 { fstack[q_min_d[q] as usize - 1] } else { 0 };
                }
            }
            if op.kind == K_SWAP { q_min_d[q] = 0; q_min_f[q] = 0; }
        }
        sym_step_plain(&mut qv, &mut bv, &bmap, None, &mut atoms, &cstack, &op);
        for qid in [op.c2, op.c1, op.t] {
            if qid == NONE { continue; }
            let q = qid as usize;
            if q >= nq || q_abi[q] || q_cur[q] == NONE { continue; }
            let sym_z = qv[q].is_zero();
            let c_rst = matches!(op.kind, K_HMR | K_R) && op.t as usize == q && op.cc == NONE
                && sp == q_min_d[q] && (sp == 0 || fstack[sp as usize - 1] == q_min_f[q]);
            if sym_z || c_rst { qsegs[q_cur[q] as usize].end = iu; q_cur[q] = NONE; qv[q] = SYM_ZERO; }
        }
    }

    let q_locked: Vec<u32> = (0..nq).filter(|&q| q_abi[q]).map(|q| q as u32).collect();
    let new_nq = color_segments_greedy(&mut qsegs, None, &q_locked, nq as u32) as usize;
    let mut new_nb = orig_nb;
    if compact_bits && !bsegs.is_empty() {
        let mut b_order = Vec::with_capacity(bsegs.len());
        for (s, seg) in bsegs.iter().enumerate() { if seg.start == 0 { b_order.push(s); } }
        for (s, seg) in bsegs.iter().enumerate() { if seg.start > 0 { b_order.push(s); } }
        let b_locked: Vec<u32> = b_abi.iter().enumerate().filter_map(|(db, &a)| a.then_some(bmap.raw_id(db))).collect();
        new_nb = color_segments_greedy(&mut bsegs, Some(&b_order), &b_locked, max_b_abi + 256);
    }

    let apply_q = new_nq <= nq;
    let apply_b = compact_bits && new_nb <= orig_nb;
    q_cur.copy_from_slice(&q_head);
    if compact_bits { b_cur.copy_from_slice(&b_head); }

    for (i, o) in ops.iter_mut().enumerate() {
        let iu = i as u32;
        if matches!(o.kind, K_REG | K_APP | K_DBG) { continue; }
        if apply_b {
            for slot in [&mut o.cc, &mut o.ct] {
                if *slot != NONE {
                    let db = bmap.get(*slot);
                    if db != NONE && !b_abi[db as usize] {
                        let dbi = db as usize;
                        while b_cur[dbi] != NONE && bsegs[b_cur[dbi] as usize].end < iu { b_cur[dbi] = bsegs[b_cur[dbi] as usize].next_for_orig; }
                        if b_cur[dbi] != NONE { *slot = bsegs[b_cur[dbi] as usize].phys_id; }
                    }
                }
            }
        }
        if apply_q {
            for slot in [&mut o.c2, &mut o.c1, &mut o.t] {
                if *slot != NONE {
                    let q = *slot as usize;
                    if q < nq && !q_abi[q] {
                        while q_cur[q] != NONE && qsegs[q_cur[q] as usize].end < iu { q_cur[q] = qsegs[q_cur[q] as usize].next_for_orig; }
                        if q_cur[q] != NONE { *slot = qsegs[q_cur[q] as usize].phys_id; }
                    }
                }
            }
        }
    }
}

// =========================================================================
// Pass 10A: Commuting 3-CX/2-CX SWAP Folding & Virtual Wire Elision
// =========================================================================

fn pass_swap_elide(ops: &mut Vec<COp>, out: &mut Vec<COp>) {
    let n = ops.len();
    let (nq, _) = bounds_qb(ops);
    if n < 2 || nq < 2 { return; }

    let mut q_abi = vec![false; nq];
    let mut saw_app = false;
    for o in ops.iter() { if o.kind == K_APP && o.t != NONE && (o.t as usize) < nq { q_abi[o.t as usize] = true; saw_app = true; } }
    if !saw_app { q_abi.fill(true); }

    {
        let (mut sp, mut w, mut i) = (0u32, 0usize, 0usize);
        while i < ops.len() {
            let o = ops[i];
            if o.kind == K_PUSH { sp += 1; ops[w] = o; w += 1; i += 1; continue; }
            if o.kind == K_POP { sp = sp.saturating_sub(1); ops[w] = o; w += 1; i += 1; continue; }
            if (sp > 0 || o.cc != NONE) && o.kind == K_CX && i + 2 < ops.len()
                && ops[i + 1].kind == K_CX && ops[i + 2].kind == K_CX
                && ops[i + 1].cc == o.cc && ops[i + 2].cc == o.cc && o.c1 != o.t
                && ops[i + 1].c1 == o.t && ops[i + 1].t == o.c1
                && ops[i + 2].c1 == o.c1 && ops[i + 2].t == o.t
            {
                let mut sw = mk_cop(K_SWAP, o.cc); sw.c1 = o.c1; sw.t = o.t;
                ops[w] = sw; w += 1; i += 3; continue;
            }
            ops[w] = o; w += 1; i += 1;
        }
        ops.truncate(w);
    }

    let n = ops.len();
    let ht_cap = if n < 16384 { 1usize << 14 } else { 1usize << 18 };
    let ht_mask = ht_cap - 1;
    let mut ht = vec![O1Ent::default(); ht_cap];
    let (mut wv, mut cv, mut del, mut tag2) = (vec![0u32; nq], vec![0u32; nq], vec![false; n], vec![false; n]);
    let (mut stk, mut used_slots, mut sp, mut n2, mut n_sw) = (1u32, 0usize, 0u32, 0usize, 0usize);

    for (i, &o) in ops.iter().enumerate() {
        match o.kind {
            K_PUSH => { sp += 1; stk = stk.wrapping_add(1); if used_slots > (ht_cap >> 1) { ht.fill(O1Ent::default()); used_slots = 0; } continue; }
            K_POP => { sp = sp.saturating_sub(1); stk = stk.wrapping_add(1); if used_slots > (ht_cap >> 1) { ht.fill(O1Ent::default()); used_slots = 0; } continue; }
            K_REG | K_APP | K_DBG => { stk = stk.wrapping_add(1); continue; }
            _ => {}
        }
        if o.kind == K_SWAP && sp == 0 && o.cc == NONE && o.c1 != o.t { n_sw += 1; }
        if o.kind == K_CX && sp == 0 && o.cc == NONE && o.c1 != o.t {
            let (a, b) = (o.c1 as usize, o.t as usize);
            let mut rkey = mix64(((b as u64) << 32) ^ (a as u64) ^ 0x5357_4150);
            if rkey == 0 { rkey = 1; }
            let rslot = (rkey as usize) & ht_mask;
            let mut hit = false;
            for p in 0..16usize {
                let s = (rslot + p) & ht_mask;
                if ht[s].key == 0 || ht[s].stk != stk { break; }
                if ht[s].key == rkey && ht[s].v0 == wv[b] && ht[s].v1 == cv[a] && !del[ht[s].idx as usize] {
                    let prev = ops[ht[s].idx as usize];
                    if prev.kind == K_CX && prev.c1 as usize == b && prev.t as usize == a {
                        del[ht[s].idx as usize] = true; tag2[i] = true; ht[s].key = 0; n2 += 1; hit = true; break;
                    }
                }
            }
            if hit { wv[a] += 1; cv[a] += 1; wv[b] += 1; cv[b] += 1; continue; }
            let mut fkey = mix64(((a as u64) << 32) ^ (b as u64) ^ 0x5357_4150);
            if fkey == 0 { fkey = 1; }
            let fslot = (fkey as usize) & ht_mask;
            for p in 0..16usize {
                let s = (fslot + p) & ht_mask;
                if ht[s].key == 0 || ht[s].stk != stk || ht[s].key == fkey {
                    if ht[s].key == 0 { used_slots += 1; }
                    ht[s] = O1Ent { key: fkey, idx: i as u32, stk, bcv: 0, v0: wv[a], v1: cv[b], v2: 0 };
                    break;
                }
            }
        }
        match o.kind {
            K_X => wv[o.t as usize] += 1,
            K_Z => cv[o.t as usize] += 1,
            K_CX => { cv[o.c1 as usize] += 1; wv[o.t as usize] += 1; }
            K_CZ => { cv[o.c1 as usize] += 1; cv[o.t as usize] += 1; }
            K_SWAP => { for q in [o.c1 as usize, o.t as usize] { wv[q] += 1; cv[q] += 1; } }
            K_CCX => { cv[o.c1 as usize] += 1; cv[o.c2 as usize] += 1; wv[o.t as usize] += 1; }
            K_CCZ => { for q in [o.c1 as usize, o.c2 as usize, o.t as usize] { cv[q] += 1; } }
            K_HMR | K_R => { let q = o.t as usize; wv[q] += 1; cv[q] += 1; }
            _ => {}
        }
    }

    if n2 + n_sw == 0 { return; }
    let mut perm: Vec<u32> = (0..nq as u32).collect();
    out.clear();
    sp = 0;

    for (i, &orig) in ops.iter().enumerate() {
        if del[i] { continue; }
        let mut o = orig;
        if o.kind == K_PUSH { sp += 1; out.push(o); continue; }
        if o.kind == K_POP { sp = sp.saturating_sub(1); out.push(o); continue; }
        if matches!(o.kind, K_REG | K_APP | K_DBG) { out.push(o); continue; }
        if tag2[i] {
            let (a, b) = (o.c1 as usize, o.t as usize);
            perm.swap(a, b); o.c1 = b as u32; o.t = a as u32;
        }
        if o.kind == K_SWAP && sp == 0 && o.cc == NONE && o.c1 != o.t {
            perm.swap(o.c1 as usize, o.t as usize); continue;
        }
        if o.c2 != NONE { o.c2 = perm[o.c2 as usize]; }
        if o.c1 != NONE { o.c1 = perm[o.c1 as usize]; }
        if o.t != NONE { o.t = perm[o.t as usize]; }
        out.push(o);
    }

    let mut inv = vec![0usize; nq];
    for q in 0..nq { inv[perm[q] as usize] = q; }
    for q in 0..nq {
        if q_abi[q] && perm[q] as usize != q {
            let (cur_phys, who) = (perm[q], inv[q]);
            let mut sw = mk_cop(K_SWAP, NONE); sw.c1 = cur_phys; sw.t = q as u32; out.push(sw);
            perm[q] = q as u32; perm[who] = cur_phys; inv[q] = q; inv[cur_phys as usize] = who;
        }
    }
    if out.len() < n { std::mem::swap(ops, out); }
}

// =========================================================================
// Pass 10B: Pauli-X and Pauli-Z Frame Propagation (`pass_pauli_frame`)
// =========================================================================

#[inline(always)]
fn flush_wire(out: &mut Vec<COp>, frame: &mut [bool], q: usize, kind: u8) {
    if frame[q] { frame[q] = false; let mut p = mk_cop(kind, NONE); p.t = q as u32; out.push(p); }
}
fn flush_all(out: &mut Vec<COp>, frame: &mut [bool], in_act: &mut [bool], act: &mut Vec<usize>, kind: u8) {
    for &q in act.iter() {
        in_act[q] = false;
        if frame[q] { frame[q] = false; let mut p = mk_cop(kind, NONE); p.t = q as u32; out.push(p); }
    }
    act.clear();
}
#[inline(always)]
fn mark_wire(frame: &mut [bool], in_act: &mut [bool], act: &mut Vec<usize>, q: usize) {
    frame[q] = true; if !in_act[q] { in_act[q] = true; act.push(q); }
}

fn pass_pauli_frame(ops: &mut Vec<COp>, out: &mut Vec<COp>) {
    let (nq, _) = bounds_qb(ops);
    if ops.len() < 2 || nq == 0 { return; }

    let (mut frame, mut in_act, mut act) = (vec![false; nq], vec![false; nq], Vec::with_capacity(nq));
    // Sub-pass 1: Pauli-X frame
    {
        let n = ops.len();
        out.clear();
        for (i, &o) in ops.iter().enumerate() {
            if !supports_cond(o.kind) { flush_all(out, &mut frame, &mut in_act, &mut act, K_X); out.push(o); continue; }
            if o.cc != NONE {
                for q in [o.c2, o.c1, o.t] { if q != NONE { flush_wire(out, &mut frame, q as usize, K_X); } }
                out.push(o); continue;
            }
            match o.kind {
                K_X => { let t = o.t as usize; if frame[t] { frame[t] = false; } else { mark_wire(&mut frame, &mut in_act, &mut act, t); } }
                K_CX => {
                    let (qc, qt) = (o.c1 as usize, o.t as usize);
                    if frame[qc] {
                        if frame[qt] { frame[qt] = false; } else {
                            let lim = (i + 64).min(n);
                            let (mut push_ok, mut c_alive, mut t_alive) = (false, true, true);
                            for b in &ops[(i + 1)..lim] {
                                if (!c_alive && !t_alive) || !supports_cond(b.kind) { break; }
                                if c_alive {
                                    if b.kind == K_X && b.cc == NONE && b.t as usize == qc { push_ok = true; break; }
                                    if (b.cc != NONE && op_touches_q(b, qc as u32))
                                        || b.c1 as usize == qc || b.c2 as usize == qc
                                        || (b.t as usize == qc && matches!(b.kind, K_Z | K_CZ | K_CCZ | K_HMR | K_R | K_SWAP))
                                    { c_alive = false; }
                                }
                                if t_alive {
                                    if b.kind == K_X && b.cc == NONE && b.t as usize == qt { push_ok = true; break; }
                                    if (b.cc != NONE && op_touches_q(b, qt as u32))
                                        || b.c1 as usize == qt || b.c2 as usize == qt
                                        || (b.t as usize == qt && matches!(b.kind, K_Z | K_CZ | K_CCZ | K_HMR | K_R | K_SWAP))
                                    { t_alive = false; }
                                }
                            }
                            if push_ok { mark_wire(&mut frame, &mut in_act, &mut act, qt); } else { flush_wire(out, &mut frame, qc, K_X); }
                        }
                    }
                    out.push(o);
                }
                K_SWAP => {
                    let (a, b) = (o.c1 as usize, o.t as usize);
                    let (fa, fb) = (frame[a], frame[b]);
                    if fa != fb {
                        if fb { mark_wire(&mut frame, &mut in_act, &mut act, a); } else { frame[a] = false; }
                        if fa { mark_wire(&mut frame, &mut in_act, &mut act, b); } else { frame[b] = false; }
                    }
                    out.push(o);
                }
                K_CCX => { flush_wire(out, &mut frame, o.c1 as usize, K_X); flush_wire(out, &mut frame, o.c2 as usize, K_X); out.push(o); }
                _ => { for q in [o.c2, o.c1, o.t] { if q != NONE { flush_wire(out, &mut frame, q as usize, K_X); } } out.push(o); }
            }
        }
        flush_all(out, &mut frame, &mut in_act, &mut act, K_X);
        if out.len() < n { std::mem::swap(ops, out); }
    }
    // Sub-pass 2: Pauli-Z frame (exact dual)
    frame.fill(false); in_act.fill(false); act.clear();
    {
        let n = ops.len();
        out.clear();
        for (i, &o) in ops.iter().enumerate() {
            if !supports_cond(o.kind) { flush_all(out, &mut frame, &mut in_act, &mut act, K_Z); out.push(o); continue; }
            if o.cc != NONE {
                for q in [o.c2, o.c1, o.t] { if q != NONE { flush_wire(out, &mut frame, q as usize, K_Z); } }
                out.push(o); continue;
            }
            match o.kind {
                K_Z => { let t = o.t as usize; if frame[t] { frame[t] = false; } else { mark_wire(&mut frame, &mut in_act, &mut act, t); } }
                K_CZ | K_CCZ | K_NEG | K_BS0 | K_BS1 | K_BINV => out.push(o),
                K_CX => {
                    let (qc, qt) = (o.c1 as usize, o.t as usize);
                    if frame[qt] {
                        if frame[qc] { frame[qc] = false; } else {
                            let lim = (i + 64).min(n);
                            let (mut push_ok, mut c_alive, mut t_alive) = (false, true, true);
                            for b in &ops[(i + 1)..lim] {
                                if (!c_alive && !t_alive) || !supports_cond(b.kind) { break; }
                                if t_alive {
                                    if b.kind == K_Z && b.cc == NONE && b.t as usize == qt { push_ok = true; break; }
                                    if (b.cc != NONE && op_touches_q(b, qt as u32))
                                        || (b.t as usize == qt && matches!(b.kind, K_X | K_CX | K_CCX | K_HMR | K_R | K_SWAP))
                                        || (b.kind == K_SWAP && b.c1 as usize == qt)
                                    { t_alive = false; }
                                }
                                if c_alive {
                                    if b.kind == K_Z && b.cc == NONE && b.t as usize == qc { push_ok = true; break; }
                                    if (b.cc != NONE && op_touches_q(b, qc as u32))
                                        || (b.t as usize == qc && matches!(b.kind, K_X | K_CX | K_CCX | K_HMR | K_R | K_SWAP))
                                        || (b.kind == K_SWAP && b.c1 as usize == qc)
                                    { c_alive = false; }
                                }
                            }
                            if push_ok { mark_wire(&mut frame, &mut in_act, &mut act, qc); } else { flush_wire(out, &mut frame, qt, K_Z); }
                        }
                    }
                    out.push(o);
                }
                K_SWAP => {
                    let (a, b) = (o.c1 as usize, o.t as usize);
                    let (fa, fb) = (frame[a], frame[b]);
                    if fa != fb {
                        if fb { mark_wire(&mut frame, &mut in_act, &mut act, a); } else { frame[a] = false; }
                        if fa { mark_wire(&mut frame, &mut in_act, &mut act, b); } else { frame[b] = false; }
                    }
                    out.push(o);
                }
                K_CCX => { flush_wire(out, &mut frame, o.t as usize, K_Z); out.push(o); }
                _ => { for q in [o.c2, o.c1, o.t] { if q != NONE { flush_wire(out, &mut frame, q as usize, K_Z); } } out.push(o); }
            }
        }
        flush_all(out, &mut frame, &mut in_act, &mut act, K_Z);
        if out.len() < n { std::mem::swap(ops, out); }
    }
}

// =========================================================================
// Pass 10C: <=64-Wire Contiguous CX-Only GF(2) Linear Block Synthesis
// =========================================================================

fn pass_lin64(ops: &mut Vec<COp>, out: &mut Vec<COp>) {
    let n = ops.len();
    let (nq, _) = bounds_qb(ops);
    if n < 3 || nq == 0 { return; }

    let mut wmap = vec![-1i32; nq];
    out.clear();
    let mut seq: Vec<(bool, u8, u8)> = Vec::with_capacity(2048);
    let (mut saved, mut i) = (0usize, 0usize);

    while i < n {
        if ops[i].kind == K_CX && ops[i].cc == NONE {
            let mut j = i + 1;
            while j < n && ops[j].kind == K_CX && ops[j].cc == NONE { j += 1; }
            let len = j - i;
            let mut replaced = false;
            if (3..=2048).contains(&len) {
                let (mut k, mut used, mut ok) = (0usize, [0usize; 64], true);
                for x in &ops[i..j] {
                    let (a, b) = (x.c1 as usize, x.t as usize);
                    if a >= nq || b >= nq || a == b { ok = false; break; }
                    if wmap[a] < 0 { if k >= 64 { ok = false; break; } wmap[a] = k as i32; used[k] = a; k += 1; }
                    if wmap[b] < 0 { if k >= 64 { ok = false; break; } wmap[b] = k as i32; used[k] = b; k += 1; }
                }
                if ok && k >= 2 {
                    let mut m = [0u64; 64];
                    for r in 0..k { m[r] = 1u64 << r; }
                    for x in &ops[i..j] { m[wmap[x.t as usize] as usize] ^= m[wmap[x.c1 as usize] as usize]; }
                    let mut a = m; seq.clear(); let mut syn_ok = true;
                    for col in 0..k {
                        let bit = 1u64 << col;
                        let (mut found, mut best_pc) = (None, 999u32);
                        for r in col..k {
                            if (a[r] & bit) != 0 {
                                let pc = a[r].count_ones();
                                if pc < best_pc { best_pc = pc; found = Some(r); }
                            }
                        }
                        let Some(f) = found else { syn_ok = false; break; };
                        if f != col {
                            if seq.len() >= len { syn_ok = false; break; }
                            a.swap(col, f); seq.push((true, col as u8, f as u8));
                        }
                        for r in 0..k {
                            if r != col && (a[r] & bit) != 0 {
                                if seq.len() >= len { syn_ok = false; break; }
                                a[r] ^= a[col]; seq.push((false, col as u8, r as u8));
                            }
                        }
                        if !syn_ok { break; }
                    }
                    if syn_ok && seq.len() < len {
                        let mut chk = [0u64; 64];
                        for r in 0..k { chk[r] = 1u64 << r; }
                        for &(is_sw, ua, ub) in seq.iter().rev() {
                            if is_sw { chk.swap(ua as usize, ub as usize); } else { chk[ub as usize] ^= chk[ua as usize]; }
                        }
                        if chk[..k] == m[..k] {
                            for &(is_sw, ua, ub) in seq.iter().rev() {
                                let mut go = mk_cop(if is_sw { K_SWAP } else { K_CX }, NONE);
                                go.c1 = used[ua as usize] as u32; go.t = used[ub as usize] as u32;
                                out.push(go);
                            }
                            saved += len - seq.len(); replaced = true;
                        }
                    }
                }
                for &u in &used[..k] { wmap[u] = -1; }
            }
            if !replaced { out.extend_from_slice(&ops[i..j]); }
            i = j;
        } else { out.push(ops[i]); i += 1; }
    }
    if saved > 0 { std::mem::swap(ops, out); }
}

// =========================================================================
// Public Pipeline Entry Point
// =========================================================================

fn count_toffoli(ops: &[COp]) -> usize {
    ops.iter().filter(|o| matches!(o.kind, K_CCX | K_CCZ)).count()
}

pub fn apply(mut ops: Vec<Op>) -> Vec<Op> {
    if std::env::var("LUMBDA_NO_POST_OPT").ok().as_deref() == Some("1") {
        eprintln!("[post_opt] skipped (LUMBDA_NO_POST_OPT=1)");
        return ops;
    }
    let t0 = Instant::now();
    let ops_before = ops.len();
    let tail = if has_tail_nonce(&ops) {
        Some(ops.split_off(ops.len() - TAIL_NONCE_OPS))
    } else {
        None
    };

    let mode = std::env::var("LUMBDA_POST_MODE").unwrap_or_else(|_| "wave2b".to_string());
    if mode == "wave2b_only" {
        let tof_before = ops.iter().filter(|o| matches!(o.kind, K::CCX | K::CCZ)).count();
        let ops_in = ops.len();
        ops = super::wave2b::apply_wave2a(ops);
        if let Some(mut cur) = pack_ops(&ops) {
            pass_compact(&mut cur);
            unpack_ops(&cur, &mut ops);
        }
        let tof_after = ops.iter().filter(|o| matches!(o.kind, K::CCX | K::CCZ)).count();
        if let Some(t) = tail { ops.extend(t); }
        eprintln!(
            "[post_opt:wave2b_only] ops {} -> {} (raw {}), static T {} -> {} ({:+}) in {:.3}s",
            ops_before, ops.len(), ops_in, tof_before, tof_after,
            tof_after as isize - tof_before as isize, t0.elapsed().as_secs_f64()
        );
        return ops;
    }

    let Some(mut cur) = pack_ops(&ops) else {
        if let Some(t) = tail { ops.extend(t); }
        return ops;
    };
    let tof_before = count_toffoli(&cur);
    let (nq_before, nb_before) = bounds_qb(&cur);
    let mut scratch = Vec::with_capacity(cur.len() + 4096);

    let tp = Instant::now();
    cond_and_zero(&mut cur, &mut scratch);
    let t_cz1 = tp.elapsed().as_secs_f64();
    pass_mabsorb_k3a(&mut cur, &mut scratch);
    pass_cond_s(&mut cur, &mut scratch);
    cond_and_zero(&mut cur, &mut scratch);
    pass_o1_cancel(&mut cur, 4);
    let t_pre = tp.elapsed().as_secs_f64();

    let zf1 = pass_hold_dups(&mut cur, &mut scratch);
    if zf1 > 0 { pass_cond(&mut cur, &mut scratch); }

    let placed = pass_hp3_holds(&mut cur, &mut scratch);
    let t_hp3 = tp.elapsed().as_secs_f64();
    let deferred = pass_carry_defer(&mut cur, &mut scratch);
    let t_def = tp.elapsed().as_secs_f64();
    pass_compact(&mut cur);

    // Post-compact final polish (guaranteed ΔQ = 0)
    for _ in 0..3 {
        let before_n = cur.len();
        pass_swap_elide(&mut cur, &mut scratch);
        let zf2 = pass_zero(&mut cur, &mut scratch);
        if zf2 > 0 { pass_cond(&mut cur, &mut scratch); }
        pass_o1_cancel(&mut cur, 4);
        pass_pauli_frame(&mut cur, &mut scratch);
        pass_lin64(&mut cur, &mut scratch);
        pass_cond(&mut cur, &mut scratch);
        if cur.len() >= before_n { break; }
    }
    let t_base = tp.elapsed().as_secs_f64();
    let tof_base = count_toffoli(&cur);
    let ops_base = cur.len();

    unpack_ops(&cur, &mut ops);
    drop(cur);
    drop(scratch);

    if mode != "base" {
        ops = super::wave2b::apply_wave2a(ops);
        if let Some(mut cur2) = pack_ops(&ops) {
            pass_compact(&mut cur2);
            unpack_ops(&cur2, &mut ops);
        }
    }

    let tof_after = ops.iter().filter(|o| matches!(o.kind, K::CCX | K::CCZ)).count();
    let (nq_after, nb_after) = {
        let (mut nq, mut nb) = (0u64, 0u64);
        for o in &ops {
            for q in [o.q_control2, o.q_control1, o.q_target] { if q != NO_QUBIT { nq = nq.max(q.0 + 1); } }
            for b in [o.c_target, o.c_condition] { if b != NO_BIT { nb = nb.max(b.0 + 1); } }
        }
        (nq as usize, nb as u32)
    };
    if let Some(t) = tail { ops.extend(t); }

    let ops_after = ops.len();
    let pct = if ops_before > 0 {
        100.0 * (ops_after as f64 - ops_before as f64) / (ops_before as f64)
    } else { 0.0 };
    eprintln!(
        "[post_opt:{}] ops {} -> {} -> {} ({:+.2}%), static T {} -> {} -> {} ({:+}), Q {} -> {}, bits {} -> {} in {:.3}s (cz={:.1}s pre={:.1}s hp3={:.1}s def={:.1}s base={:.1}s hp3_n={} defer_n={})",
        mode, ops_before, ops_base, ops_after, pct, tof_before, tof_base, tof_after,
        tof_after as isize - tof_before as isize,
        nq_before, nq_after, nb_before, nb_after,
        t0.elapsed().as_secs_f64(), t_cz1, t_pre, t_hp3, t_def, t_base, placed, deferred
    );
    ops
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::circuit::analyze_ops;
    use crate::sim::Simulator;
    use quantum_ecc::eval_stream::generate_test_points;
    use sha3::{digest::{ExtendableOutput, Update}, Shake256};

    #[test]
    fn test_post_opt_1024_shot_matched_input_equiv() {
        const SHOTS: usize = 1024;
        const BATCHES: usize = SHOTS / 64;

        std::env::set_var("LUMBDA_NO_POST_OPT", "1");
        let ops_pre = super::super::build();
        std::env::remove_var("LUMBDA_NO_POST_OPT");
        let ops_post = apply(ops_pre.clone());

        let (nq_pre, nb_pre, _, regs_pre) = analyze_ops(ops_pre.iter());
        let (nq_post, nb_post, _, regs_post) = analyze_ops(ops_post.iter());
        let tstat_pre = ops_pre.iter().filter(|o| matches!(o.kind, K::CCX | K::CCZ)).count();
        let tstat_post = ops_post.iter().filter(|o| matches!(o.kind, K::CCX | K::CCZ)).count();
        assert_eq!(nq_pre, nq_post, "ΔQ must be 0!");
        assert_eq!(regs_pre, regs_post, "ABI registers must be identical!");

        let threads = std::thread::available_parallelism().map(|n| n.get()).unwrap_or(1);
        let seeds: &[&[u8]] = &[
            b"post_opt_1024_matched_equiv_seed0",
            b"post_opt_1024_matched_equiv_seed1",
            b"post_opt_1024_matched_equiv_seed2",
        ];

        for (si, seed_tag) in seeds.iter().enumerate() {
            let mut hasher = Shake256::default();
            hasher.update(seed_tag);
            let mut xof = hasher.finalize_xof();
            let pts = generate_test_points(&mut xof, SHOTS, threads);

            let run_batches = |ops: &[Op], nq: usize, nb: usize, regs: &[Vec<crate::circuit::QubitOrBit>]| {
                let mut results = Vec::with_capacity(BATCHES);
                std::thread::scope(|s| {
                    let handles: Vec<_> = (0..BATCHES).map(|b| {
                        let targets = &pts.targets[b * 64..(b + 1) * 64];
                        let offsets = &pts.offsets[b * 64..(b + 1) * 64];
                        s.spawn(move || {
                            let mut h = Shake256::default();
                            h.update(seed_tag);
                            h.update(&(b as u64).to_le_bytes());
                            let mut bxof = h.finalize_xof();
                            let mut sim = Simulator::new(nq, nb, &mut bxof);
                            for k in 0..64 {
                                sim.set_register(&regs[0], targets[k].0, k);
                                sim.set_register(&regs[1], targets[k].1, k);
                                sim.set_register(&regs[2], offsets[k].0, k);
                                sim.set_register(&regs[3], offsets[k].1, k);
                            }
                            sim.apply_iter(ops.iter());
                            let mut outs = Vec::with_capacity(64);
                            for k in 0..64 {
                                outs.push((sim.get_register(&regs[0], k), sim.get_register(&regs[1], k)));
                            }
                            let mut anc_mask = 0u64;
                            let mut is_abi_q = vec![false; nq];
                            for r in &regs[..2] {
                                for item in r {
                                    if let crate::circuit::QubitOrBit::Qubit(q) = item { is_abi_q[q.0 as usize] = true; }
                                }
                            }
                            for (q, &val) in sim.qubits.iter().enumerate() { if !is_abi_q[q] { anc_mask |= val; } }
                            (outs, sim.phase, anc_mask, sim.stats.toffoli_gates, sim.stats.clifford_gates)
                        })
                    }).collect();
                    for h in handles { results.push(h.join().unwrap()); }
                });
                results
            };

            let res_pre = run_batches(&ops_pre, nq_pre as usize, nb_pre as usize, &regs_pre);
            let res_post = run_batches(&ops_post, nq_post as usize, nb_post as usize, &regs_post);

            let (mut exact_out, mut div_valid, mut exact_phase, mut exact_anc) = (0usize, 0usize, 0usize, 0usize);
            let (mut pre_cfail, mut post_cfail, mut pre_afail, mut post_afail, mut pre_pfail, mut post_pfail) = (0usize, 0usize, 0usize, 0usize, 0usize, 0usize);
            let (mut tof_pre, mut tof_post, mut cl_pre, mut cl_post) = (0u64, 0u64, 0u64, 0u64);
            let mut phase_diff_batches: Vec<(usize, u64)> = Vec::new();
            for b in 0..BATCHES {
                let (ref o1, p1, a1, t1, c1) = res_pre[b];
                let (ref o2, p2, a2, t2, c2) = res_post[b];
                tof_pre += t1; tof_post += t2; cl_pre += c1; cl_post += c2;
                let mut diff_mask = 0u64;
                for k in 0..64 {
                    let idx = b * 64 + k;
                    let exp = pts.expected[idx];
                    if o1[k] != exp { pre_cfail += 1; }
                    if o2[k] != exp { post_cfail += 1; }
                    if ((a1 >> k) & 1) != 0 { pre_afail += 1; }
                    if ((a2 >> k) & 1) != 0 { post_afail += 1; }
                    if ((p1 >> k) & 1) != 0 { pre_pfail += 1; }
                    if ((p2 >> k) & 1) != 0 { post_pfail += 1; }
                    if o1[k] == o2[k] { exact_out += 1; }
                    else if o1[k] == exp || o2[k] == exp { div_valid += 1; }
                    if ((a1 >> k) & 1) == ((a2 >> k) & 1) { exact_anc += 1; }
                    if ((p1 >> k) & 1) == ((p2 >> k) & 1) { exact_phase += 1; }
                    else { diff_mask |= 1u64 << k; }
                }
                if diff_mask != 0 { phase_diff_batches.push((b, diff_mask)); }
            }
            let mut phase_bugs = 0usize;
            for &(b, diff_mask) in &phase_diff_batches {
                let targets = &pts.targets[b * 64..(b + 1) * 64];
                let offsets = &pts.offsets[b * 64..(b + 1) * 64];
                let (mut or_pre, mut or_post) = (res_pre[b].1, res_post[b].1);
                for seed in 1u64..=16 {
                    for (is_post, ops, nq, nb, regs) in [
                        (false, &ops_pre, nq_pre as usize, nb_pre as usize, &regs_pre),
                        (true, &ops_post, nq_post as usize, nb_post as usize, &regs_post),
                    ] {
                        let mut h = Shake256::default();
                        h.update(b"phase_verify_rng");
                        h.update(seed_tag);
                        h.update(&(b as u64).to_le_bytes());
                        h.update(&seed.to_le_bytes());
                        let mut bxof = h.finalize_xof();
                        let mut sim = Simulator::new(nq, nb, &mut bxof);
                        for k in 0..64 {
                            sim.set_register(&regs[0], targets[k].0, k);
                            sim.set_register(&regs[1], targets[k].1, k);
                            sim.set_register(&regs[2], offsets[k].0, k);
                            sim.set_register(&regs[3], offsets[k].1, k);
                        }
                        sim.apply_iter(ops.iter());
                        if is_post { or_post |= sim.phase; } else { or_pre |= sim.phase; }
                    }
                }
                let unmatched = (or_pre ^ or_post) & diff_mask;
                phase_bugs += unmatched.count_ones() as usize;
            }
            let t_pre = tof_pre as f64 / SHOTS as f64;
            let t_post = tof_post as f64 / SHOTS as f64;
            let sc_pre = nq_pre as f64 * t_pre;
            let sc_post = nq_post as f64 * t_post;
            eprintln!(
                "[equiv-1024 seed={}] Q={}->{} | cfail {}->{} afail {}->{} pfail {}->{} (phase_bugs={}) | exact_out={}/1024 exact_anc={}/1024 exact_phase={}/1024 | T_stat {}->{} ({:+}) | T_dyn {:.3}->{:.3} ({:+.3}) | Score {:.0}->{:.0} ({:+.0}) | Clifford {:.1}->{:.1}",
                si, nq_pre, nq_post, pre_cfail, post_cfail, pre_afail, post_afail, pre_pfail, post_pfail, phase_bugs,
                exact_out, exact_anc, exact_phase,
                tstat_pre, tstat_post, tstat_post as isize - tstat_pre as isize,
                t_pre, t_post, t_post - t_pre, sc_pre, sc_post, sc_post - sc_pre,
                cl_pre as f64 / SHOTS as f64, cl_post as f64 / SHOTS as f64,
            );
            assert_eq!(div_valid, 0, "Classical output divergence on a valid shot!");
            assert_eq!(post_cfail, pre_cfail, "cfail mismatch!");
            assert_eq!(post_afail, 0, "afail must be 0!");
            assert_eq!(exact_anc, SHOTS, "Ancilla cleanliness divergence!");
            assert_eq!(phase_bugs, 0, "Optimizer-induced phase divergence!");
        }
    }

    #[test]
    fn test_compare_opsz_files_1024x3() {
        let path_a = match std::env::var("CMP_A") {
            Ok(p) if !p.trim().is_empty() => p,
            _ => return,
        };
        let path_b = std::env::var("CMP_B").expect("CMP_B required when CMP_A is set");
        let load = |p: &str| -> Vec<Op> {
            let mut r = crate::ops_io::OpsReader::open(std::path::Path::new(p)).expect("open opsz");
            let mut v = Vec::with_capacity(r.total_ops() as usize);
            let mut chunk = Vec::with_capacity(1 << 18);
            while r.read_chunk(&mut chunk, 1 << 18, false).expect("read chunk") > 0 {
                v.extend_from_slice(&chunk);
            }
            v
        };
        let ops_pre = load(&path_a);
        let ops_post = load(&path_b);
        const SHOTS: usize = 1024;
        const BATCHES: usize = SHOTS / 64;

        let (nq_pre, nb_pre, _, regs_pre) = analyze_ops(ops_pre.iter());
        let (nq_post, nb_post, _, regs_post) = analyze_ops(ops_post.iter());
        let tstat_pre = ops_pre.iter().filter(|o| matches!(o.kind, K::CCX | K::CCZ)).count();
        let tstat_post = ops_post.iter().filter(|o| matches!(o.kind, K::CCX | K::CCZ)).count();
        assert_eq!(nq_pre, nq_post, "ΔQ must be 0!");
        assert_eq!(regs_pre, regs_post, "ABI registers must be identical!");

        let threads = std::thread::available_parallelism().map(|n| n.get()).unwrap_or(1);
        let seeds: &[&[u8]] = &[
            b"cmp_opsz_1024_seed0",
            b"cmp_opsz_1024_seed1",
            b"cmp_opsz_1024_seed2",
        ];

        let (mut sum_t_pre, mut sum_t_post) = (0.0f64, 0.0f64);
        for (si, seed_tag) in seeds.iter().enumerate() {
            let mut hasher = Shake256::default();
            hasher.update(seed_tag);
            let mut xof = hasher.finalize_xof();
            let pts = generate_test_points(&mut xof, SHOTS, threads);

            let run_batches = |ops: &[Op], nq: usize, nb: usize, regs: &[Vec<crate::circuit::QubitOrBit>]| {
                let mut results = Vec::with_capacity(BATCHES);
                std::thread::scope(|s| {
                    let handles: Vec<_> = (0..BATCHES).map(|b| {
                        let targets = &pts.targets[b * 64..(b + 1) * 64];
                        let offsets = &pts.offsets[b * 64..(b + 1) * 64];
                        s.spawn(move || {
                            let mut h = Shake256::default();
                            h.update(seed_tag);
                            h.update(&(b as u64).to_le_bytes());
                            let mut bxof = h.finalize_xof();
                            let mut sim = Simulator::new(nq, nb, &mut bxof);
                            for k in 0..64 {
                                sim.set_register(&regs[0], targets[k].0, k);
                                sim.set_register(&regs[1], targets[k].1, k);
                                sim.set_register(&regs[2], offsets[k].0, k);
                                sim.set_register(&regs[3], offsets[k].1, k);
                            }
                            sim.apply_iter(ops.iter());
                            let mut outs = Vec::with_capacity(64);
                            for k in 0..64 {
                                outs.push((sim.get_register(&regs[0], k), sim.get_register(&regs[1], k)));
                            }
                            let mut anc_mask = 0u64;
                            let mut is_abi_q = vec![false; nq];
                            for r in &regs[..2] {
                                for item in r {
                                    if let crate::circuit::QubitOrBit::Qubit(q) = item { is_abi_q[q.0 as usize] = true; }
                                }
                            }
                            for (q, &val) in sim.qubits.iter().enumerate() { if !is_abi_q[q] { anc_mask |= val; } }
                            (outs, sim.phase, anc_mask, sim.stats.toffoli_gates, sim.stats.clifford_gates)
                        })
                    }).collect();
                    for h in handles { results.push(h.join().unwrap()); }
                });
                results
            };

            let res_pre = run_batches(&ops_pre, nq_pre as usize, nb_pre as usize, &regs_pre);
            let res_post = run_batches(&ops_post, nq_post as usize, nb_post as usize, &regs_post);

            let (mut exact_out, mut div_valid, mut exact_phase, mut exact_anc) = (0usize, 0usize, 0usize, 0usize);
            let (mut pre_cfail, mut post_cfail, mut pre_afail, mut post_afail, mut pre_pfail, mut post_pfail) = (0usize, 0usize, 0usize, 0usize, 0usize, 0usize);
            let (mut tof_pre, mut tof_post, mut cl_pre, mut cl_post) = (0u64, 0u64, 0u64, 0u64);
            let mut phase_diff_batches: Vec<(usize, u64)> = Vec::new();
            for b in 0..BATCHES {
                let (ref o1, p1, a1, t1, c1) = res_pre[b];
                let (ref o2, p2, a2, t2, c2) = res_post[b];
                tof_pre += t1; tof_post += t2; cl_pre += c1; cl_post += c2;
                let mut diff_mask = 0u64;
                for k in 0..64 {
                    let idx = b * 64 + k;
                    let exp = pts.expected[idx];
                    if o1[k] != exp { pre_cfail += 1; }
                    if o2[k] != exp { post_cfail += 1; }
                    if ((a1 >> k) & 1) != 0 { pre_afail += 1; }
                    if ((a2 >> k) & 1) != 0 { post_afail += 1; }
                    if ((p1 >> k) & 1) != 0 { pre_pfail += 1; }
                    if ((p2 >> k) & 1) != 0 { post_pfail += 1; }
                    if o1[k] == o2[k] { exact_out += 1; }
                    else if o1[k] == exp || o2[k] == exp { div_valid += 1; }
                    if ((a1 >> k) & 1) == ((a2 >> k) & 1) { exact_anc += 1; }
                    if ((p1 >> k) & 1) == ((p2 >> k) & 1) { exact_phase += 1; }
                    else { diff_mask |= 1u64 << k; }
                }
                if diff_mask != 0 { phase_diff_batches.push((b, diff_mask)); }
            }
            let mut phase_bugs = 0usize;
            for &(b, diff_mask) in &phase_diff_batches {
                let targets = &pts.targets[b * 64..(b + 1) * 64];
                let offsets = &pts.offsets[b * 64..(b + 1) * 64];
                let (mut or_pre, mut or_post) = (res_pre[b].1, res_post[b].1);
                for seed in 1u64..=16 {
                    for (is_post, ops, nq, nb, regs) in [
                        (false, &ops_pre, nq_pre as usize, nb_pre as usize, &regs_pre),
                        (true, &ops_post, nq_post as usize, nb_post as usize, &regs_post),
                    ] {
                        let mut h = Shake256::default();
                        h.update(b"phase_verify_rng");
                        h.update(seed_tag);
                        h.update(&(b as u64).to_le_bytes());
                        h.update(&seed.to_le_bytes());
                        let mut bxof = h.finalize_xof();
                        let mut sim = Simulator::new(nq, nb, &mut bxof);
                        for k in 0..64 {
                            sim.set_register(&regs[0], targets[k].0, k);
                            sim.set_register(&regs[1], targets[k].1, k);
                            sim.set_register(&regs[2], offsets[k].0, k);
                            sim.set_register(&regs[3], offsets[k].1, k);
                        }
                        sim.apply_iter(ops.iter());
                        if is_post { or_post |= sim.phase; } else { or_pre |= sim.phase; }
                    }
                }
                let unmatched = (or_pre ^ or_post) & diff_mask;
                phase_bugs += unmatched.count_ones() as usize;
            }
            let t_pre = tof_pre as f64 / SHOTS as f64;
            let t_post = tof_post as f64 / SHOTS as f64;
            sum_t_pre += t_pre; sum_t_post += t_post;
            let sc_pre = nq_pre as f64 * t_pre;
            let sc_post = nq_post as f64 * t_post;
            eprintln!(
                "[cmp-1024 seed={}] {} -> {} | Q={}->{} | cfail {}->{} afail {}->{} pfail {}->{} (phase_bugs={}) | exact_out={}/1024 exact_anc={}/1024 exact_phase={}/1024 | T_stat {}->{} ({:+}) | T_dyn {:.3}->{:.3} ({:+.3}) | Score {:.0}->{:.0} ({:+.0}) | Clifford {:.1}->{:.1}",
                si, path_a, path_b, nq_pre, nq_post, pre_cfail, post_cfail, pre_afail, post_afail, pre_pfail, post_pfail, phase_bugs,
                exact_out, exact_anc, exact_phase,
                tstat_pre, tstat_post, tstat_post as isize - tstat_pre as isize,
                t_pre, t_post, t_post - t_pre, sc_pre, sc_post, sc_post - sc_pre,
                cl_pre as f64 / SHOTS as f64, cl_post as f64 / SHOTS as f64,
            );
            assert_eq!(div_valid, 0, "Classical output divergence on a valid shot!");
            assert_eq!(post_cfail, pre_cfail, "cfail mismatch!");
            assert_eq!(post_afail, 0, "afail must be 0!");
            assert_eq!(exact_anc, SHOTS, "Ancilla cleanliness divergence!");
            assert_eq!(phase_bugs, 0, "Optimizer-induced phase divergence!");
        }
        let avg_pre = sum_t_pre / seeds.len() as f64;
        let avg_post = sum_t_post / seeds.len() as f64;
        eprintln!(
            "[cmp-3072 SUMMARY] {} -> {} | Q={} | T_stat {}->{} ({:+}) | avg_T {:.3}->{:.3} ({:+.3}) | avg_Score {:.0}->{:.0} ({:+.0})",
            path_a, path_b, nq_post, tstat_pre, tstat_post, tstat_post as isize - tstat_pre as isize,
            avg_pre, avg_post, avg_post - avg_pre, nq_pre as f64 * avg_pre, nq_post as f64 * avg_post,
            nq_post as f64 * (avg_post - avg_pre)
        );
    }
}
