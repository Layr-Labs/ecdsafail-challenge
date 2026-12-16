//! `Schüttelbecher` (post-pass equivalence fuzzer): random valid circuits shaken through every post-pass.
//!
//! Random circuits that are valid by construction: per block, a random reversible part S on inputs and scratch
//! (X, CX, CCX into clean and dirty targets, Swap, CZ, Z, CCZ, Neg; ops with `c_condition`; nested
//! PushCondition frames on measured or stored bits), a copy-out / phase-kick part on the output register, then S
//! mirrored, where some CCX into a clean target are uncomputed by Hmr + conditional CZ. Scratch ends at zero and the
//! result does not depend on measurement outcomes.
//!
//! A pass is exact when, on all 64 inputs x 4 output-register starts x 3 measurement streams, the register qubits
//! and the phase equal the original's, every other qubit is zero, and the width did not grow.
#![cfg(test)]
use super::lane_a_post::{Chunks, Pool};
use crate::circuit::{BitId, Op, OperationType, QubitId, RegisterId};
use sha3::digest::{ExtendableOutput, Update};
use OperationType::*;

const NI: usize = 6; // inputs q0..q5 (all 64 shots)
const NO: usize = 2; // outputs q6, q7
const NS: usize = 8; // scratch q8..q15
const N: usize = usize::MAX;

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }
    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
    fn chance(&mut self, pct: u64) -> bool {
        self.next() % 100 < pct
    }
}

fn op(kind: OperationType, t: usize, c1: usize, c2: usize) -> Op {
    let mut o = Op::empty();
    o.kind = kind;
    if t != N {
        o.q_target = QubitId(t as u64);
    }
    if c1 != N {
        o.q_control1 = QubitId(c1 as u64);
    }
    if c2 != N {
        o.q_control2 = QubitId(c2 as u64);
    }
    o
}

fn bitop(kind: OperationType, b: usize) -> Op {
    let mut o = Op::empty();
    o.kind = kind;
    o.c_target = BitId(b as u64);
    o
}

fn push(b: usize) -> Op {
    let mut o = Op::empty();
    o.kind = PushCondition;
    o.c_condition = BitId(b as u64);
    o
}

fn pop() -> Op {
    let mut o = Op::empty();
    o.kind = PopCondition;
    o
}

fn is_scratch(q: usize) -> bool {
    q >= NI + NO
}

fn knob(name: &str) -> bool {
    std::env::var(name).is_ok_and(|v| v == "1")
}

/// generator knobs (from TURBO_FUZZ_NOFRAME, _NOSWAP, _NOCOND, _NOMBU, _SCALE, _V1 in the fuzz test; explicit
/// elsewhere). v2 (default in the fuzz test) adds what Gemini 4 Carbon review 5 found missing: classical input bits
/// used as conditions anywhere, late register declarations, DebugPrint, R on clean scratch, bit writes and Hmr inside
/// frames, sparse qubit ids above 1,024; v1 keeps the earlier circuits (reproducers).
#[derive(Clone, Copy)]
pub struct Knobs {
    noframe: bool,
    noswap: bool,
    nocond: bool,
    nombu: bool,
    scale: usize,
    v2: bool,
}
impl Knobs {
    const DEFAULT: Knobs = Knobs { noframe: false, noswap: false, nocond: false, nombu: false, scale: 1, v2: false };
    fn from_env() -> Knobs {
        Knobs {
            v2: !knob("TURBO_FUZZ_V1"),
            noframe: knob("TURBO_FUZZ_NOFRAME"),
            noswap: knob("TURBO_FUZZ_NOSWAP"),
            nocond: knob("TURBO_FUZZ_NOCOND"),
            nombu: knob("TURBO_FUZZ_NOMBU"),
            scale: std::env::var("TURBO_FUZZ_SCALE").ok().and_then(|v| v.parse().ok()).unwrap_or(1),
        }
    }
}

/// one random valid circuit
pub fn gen(r: &mut Rng, kn: Knobs) -> Vec<Op> {
    let Knobs { noframe, noswap, nocond, nombu, scale, v2 } = kn;
    let mut ops = vec![];
    let sparse = v2 && r.chance(40);
    let late = v2 && r.chance(40);
    // scratch index -> qubit id (sparse: up to 1,065, beyond the 1,024-qubit dense tables)
    let sid = move |j: usize| if sparse { NI + NO + j * 151 } else { NI + NO + j };
    let sj = move |q: usize| if sparse { (q - NI - NO) / 151 } else { q - NI - NO };
    if v2 && r.chance(30) {
        ops.push(dbg());
    }
    declare(&mut ops, 0, 0..NI, &[]);
    if !late {
        declare(&mut ops, 1, NI..NI + NO, &[]);
        if v2 {
            declare(&mut ops, 2, 0..0, &IBITS);
        }
    }
    let wires: Vec<usize> = (0..NI).chain((0..NS).map(sid)).collect();
    let mut nb = if v2 { IBITS.len() } else { 0 };
    for _ in 0..1 + r.below(3 * scale) {
        if v2 && r.chance(20) {
            ops.push(dbg());
        }
        // condition bits: stored constants (usable anywhere) and bits measured from a clean scratch wire (uniform and
        // unknown, so only used in self-cancelling sandwiches: [rb] U ; unrelated ops ; [rb] U^-1)
        let mut cbits = vec![];
        let mut rbits = vec![];
        for _ in 0..if nocond { 0 } else { r.below(4) } {
            let b = nb;
            nb += 1;
            match r.below(3) {
                0 => {
                    let mut o = op(Hmr, sid(r.below(NS)), N, N);
                    o.c_target = BitId(b as u64);
                    ops.push(o);
                    rbits.push(b);
                }
                1 => {
                    ops.push(bitop(BitStore1, b));
                    cbits.push(b);
                }
                _ => {
                    ops.push(bitop(BitStore0, b));
                    if r.chance(50) {
                        ops.push(bitop(BitInvert, b));
                    }
                    cbits.push(b);
                }
            }
        }
        // classical input bits: deterministic per shot, usable anywhere
        if v2 && !nocond {
            cbits.extend(IBITS);
        }
        // a small control pool so that products repeat (hold, fusion and cancellation opportunities)
        let pool: Vec<usize> = (0..3 + r.below(4)).map(|_| wires[r.below(wires.len())]).collect();
        let pick = |r: &mut Rng, not: &[usize]| loop {
            let q = if r.chance(65) { pool[r.below(pool.len())] } else { wires[r.below(wires.len())] };
            if !not.contains(&q) {
                break q;
            }
        };
        let mut s: Vec<Op> = vec![];
        let mut mbu: Vec<bool> = vec![];
        let mut popbit: Vec<usize> = vec![];
        let mut stack: Vec<usize> = vec![];
        let mut clean = [true; NS];
        for _ in 0..4 + r.below(36 * scale) {
            let k = r.below(100);
            if k >= 96 && !rbits.is_empty() {
                // sandwich on a measured bit: U under rb, W on other wires, U^-1 under rb
                let rb = rbits[r.below(rbits.len())];
                let frame = !noframe && r.chance(50);
                let mut u: Vec<Op> = vec![];
                let mut used: Vec<usize> = vec![];
                for _ in 0..1 + r.below(4) {
                    let t = if r.chance(70) { sid(r.below(NS)) } else { r.below(NI) };
                    let c1 = pick(r, &[t]);
                    let c2 = pick(r, &[t, c1]);
                    let o = match r.below(6) {
                        0 => op(X, t, N, N),
                        1 => op(CX, t, c1, N),
                        2 | 3 => op(CCX, t, c1, c2),
                        4 if !noswap => op(Swap, t, c1, N),
                        _ => op(CZ, t, c1, N),
                    };
                    for q in [t, c1, c2] {
                        if q != N && !used.contains(&q) {
                            used.push(q);
                        }
                    }
                    u.push(o);
                }
                let mut w: Vec<Op> = vec![];
                let free: Vec<usize> = wires.iter().copied().filter(|q| !used.contains(q)).collect();
                if free.len() >= 3 {
                    for _ in 0..r.below(4) {
                        let t = free[r.below(free.len())];
                        let c1 = loop {
                            let q = free[r.below(free.len())];
                            if q != t {
                                break q;
                            }
                        };
                        let c2 = loop {
                            let q = free[r.below(free.len())];
                            if q != t && q != c1 {
                                break q;
                            }
                        };
                        w.push(match r.below(4) {
                            0 => op(CX, t, c1, N),
                            1 | 2 => op(CCX, t, c1, c2),
                            _ => op(CZ, t, c1, N),
                        });
                    }
                }
                let mut emit = |s: &mut Vec<Op>, mbu: &mut Vec<bool>, popbit: &mut Vec<usize>, o: Op| {
                    s.push(o);
                    mbu.push(false);
                    popbit.push(N);
                };
                for half in 0..2 {
                    if frame {
                        emit(&mut s, &mut mbu, &mut popbit, push(rb));
                    }
                    let seq: Vec<Op> = if half == 0 { u.clone() } else { u.iter().rev().copied().collect() };
                    for mut o in seq {
                        if !frame {
                            o.c_condition = BitId(rb as u64);
                        }
                        emit(&mut s, &mut mbu, &mut popbit, o);
                    }
                    if frame {
                        s.push(pop());
                        mbu.push(false);
                        popbit.push(rb);
                    }
                    if half == 0 {
                        for &o in &w {
                            emit(&mut s, &mut mbu, &mut popbit, o);
                        }
                    }
                }
                for o in u.iter().chain(w.iter()) {
                    for q in [o.q_target.0 as usize, o.q_control1.0 as usize] {
                        if q != N && is_scratch(q) {
                            clean[sj(q)] = false;
                        }
                    }
                }
                continue;
            }
            if v2 {
                // v2 extras: R / Hmr on a clean scratch wire (identity, one measurement draw), a derived bit (fresh,
                // inverted under a condition: deterministic, then usable as a condition), DebugPrint
                let e = r.below(100);
                let cl: Vec<usize> = (0..NS).filter(|&j| clean[j]).collect();
                let mut x: Option<Op> = None;
                if e < 4 && !cl.is_empty() {
                    x = Some(op(R, sid(cl[r.below(cl.len())]), N, N));
                } else if e < 7 && !cl.is_empty() {
                    let mut o = op(Hmr, sid(cl[r.below(cl.len())]), N, N);
                    o.c_target = BitId(nb as u64);
                    nb += 1;
                    x = Some(o);
                } else if e < 11 && !cbits.is_empty() && !nocond {
                    let db = nb;
                    nb += 1;
                    s.push(bitop(BitStore0, db));
                    mbu.push(false);
                    popbit.push(N);
                    let mut inv = bitop(BitInvert, db);
                    if stack.is_empty() || r.chance(50) {
                        inv.c_condition = BitId(cbits[r.below(cbits.len())] as u64);
                    }
                    x = Some(inv);
                    cbits.push(db);
                } else if e < 13 {
                    x = Some(dbg());
                }
                if let Some(mut o) = x {
                    if o.kind != BitInvert && !cbits.is_empty() && r.chance(25) {
                        o.c_condition = BitId(cbits[r.below(cbits.len())] as u64);
                    }
                    s.push(o);
                    mbu.push(false);
                    popbit.push(N);
                    continue;
                }
            }
            if k < 7 && stack.len() < 2 && !cbits.is_empty() && !noframe {
                let b = cbits[r.below(cbits.len())];
                s.push(push(b));
                stack.push(b);
                mbu.push(false);
                popbit.push(N);
                continue;
            }
            if k < 13 && !stack.is_empty() {
                s.push(pop());
                popbit.push(stack.pop().unwrap());
                mbu.push(false);
                continue;
            }
            let t = if r.chance(70) { sid(r.below(NS)) } else { r.below(NI) };
            let c1 = pick(r, &[t]);
            let c2 = pick(r, &[t, c1]);
            let mut o = match k {
                13..=20 => op(X, t, N, N),
                21..=36 => op(CX, t, c1, N),
                37..=69 => op(CCX, t, c1, c2),
                70..=77 if !noswap => op(Swap, t, c1, N),
                70..=77 => op(CX, t, c1, N),
                78..=85 => op(CZ, t, c1, N),
                86..=90 => op(Z, t, N, N),
                91..=95 => op(CCZ, t, c1, c2),
                _ => op(Neg, N, N, N),
            };
            let cond = !cbits.is_empty() && r.chance(15);
            if cond {
                o.c_condition = BitId(cbits[r.below(cbits.len())] as u64);
            }
            let uncond0 = !cond && stack.is_empty();
            let eligible = o.kind == CCX && uncond0 && is_scratch(t) && clean[sj(t)];
            // a conditional or in-frame write leaves the wire's value unknown as well (handled below for all writes)
            // clean-scratch tracking (only exact knowledge counts)
            match o.kind {
                X | CX | CCX => {
                    if is_scratch(t) {
                        clean[sj(t)] = false;
                    }
                }
                Swap => {
                    // a swap keeps a wire clean only when both sides are clean scratch
                    let both_clean = [t, c1].iter().all(|&q| is_scratch(q) && clean[sj(q)]);
                    for q in [t, c1] {
                        if is_scratch(q) {
                            clean[sj(q)] = both_clean;
                        }
                    }
                }
                _ => {}
            }
            s.push(o);
            mbu.push(eligible);
            popbit.push(N);
        }
        while let Some(b) = stack.pop() {
            s.push(pop());
            popbit.push(b);
            mbu.push(false);
        }
        ops.extend_from_slice(&s);
        // copy out and phase kicks: S's wires are not written here
        for _ in 0..1 + r.below(4) {
            let out = NI + r.below(NO);
            let mut o = match r.below(6) {
                0 | 1 => op(CX, out, pick(r, &[out]), N),
                2 | 3 => {
                    let c1 = pick(r, &[out]);
                    let c2 = pick(r, &[out, c1]);
                    op(CCX, out, c1, c2)
                }
                4 => op(CZ, out, pick(r, &[out]), N),
                _ => op(Z, out, N, N),
            };
            // v2: the copy-out may depend on deterministic bits (input, stored, derived)
            if v2 && !cbits.is_empty() && r.chance(30) {
                o.c_condition = BitId(cbits[r.below(cbits.len())] as u64);
            }
            ops.push(o);
        }
        // mirror of S; frames swap roles; some clean-target CCX uncomputed by measurement
        for i in (0..s.len()).rev() {
            let o = s[i];
            match o.kind {
                PushCondition => ops.push(pop()),
                PopCondition => ops.push(push(popbit[i])),
                _ => {
                    if mbu[i] && !nombu && r.chance(60) {
                        let m = nb;
                        nb += 1;
                        let mut h = op(Hmr, o.q_target.0 as usize, N, N);
                        h.c_target = BitId(m as u64);
                        ops.push(h);
                        let (a, b) = (o.q_control1.0 as usize, o.q_control2.0 as usize);
                        if r.chance(50) {
                            let mut z = op(CZ, a, b, N);
                            z.c_condition = BitId(m as u64);
                            ops.push(z);
                        } else {
                            ops.push(push(m));
                            ops.push(op(CZ, a, b, N));
                            ops.push(pop());
                        }
                    } else {
                        ops.push(o);
                    }
                }
            }
        }
    }
    if late {
        // declarations after the gates (allowed anywhere; the harness sets register values before the first op)
        declare(&mut ops, 1, NI..NI + NO, &[]);
        if v2 {
            declare(&mut ops, 2, 0..0, &IBITS);
        }
    }
    ops
}

/// classical input register (v2): its bits are set per shot by the harness
const IBITS: [usize; 2] = [0, 1];

fn dbg() -> Op {
    let mut o = Op::empty();
    o.kind = DebugPrint;
    o
}

fn declare(ops: &mut Vec<Op>, reg: u64, qs: std::ops::Range<usize>, bits: &[usize]) {
    let mut o = Op::empty();
    o.kind = Register;
    o.r_target = RegisterId(reg);
    ops.push(o);
    for q in qs {
        let mut a = Op::empty();
        a.kind = AppendToRegister;
        a.r_target = RegisterId(reg);
        a.q_target = QubitId(q as u64);
        ops.push(a);
    }
    for &b in bits {
        let mut a = Op::empty();
        a.kind = AppendToRegister;
        a.r_target = RegisterId(reg);
        a.c_target = BitId(b as u64);
        ops.push(a);
    }
}

fn sim(ops: &[Op], nq: usize, nb: usize, seed: u64, outinit: usize) -> (Vec<u64>, u64) {
    let mut h = sha3::Shake256::default();
    h.update(b"turbo-fuzz");
    h.update(&seed.to_le_bytes());
    let mut xof = h.finalize_xof();
    let mut s = crate::sim::Simulator::new(nq, nb, &mut xof);
    for shot in 0..64 {
        for q in 0..NI {
            if (shot >> q) & 1 == 1 {
                s.qubits[q] |= 1u64 << shot;
            }
        }
    }
    for j in 0..NO {
        if (outinit >> j) & 1 == 1 {
            s.qubits[NI + j] = u64::MAX;
        }
    }
    // declared classical input bits: bit k = q(k) xor q(k+3) per shot
    for o in ops.iter().filter(|o| o.kind == AppendToRegister && o.c_target.0 != u64::MAX) {
        let k = o.c_target.0 as usize;
        s.bits[k] = s.qubits[k % NI] ^ s.qubits[(k + 3) % NI];
    }
    s.apply_iter(ops.iter());
    (s.qubits.clone(), s.phase)
}

fn dims(a: &[Op], b: &[Op]) -> (usize, usize) {
    let (qa, ba, _, _) = crate::circuit::analyze_ops(a.iter());
    let (qb, bb, _, _) = crate::circuit::analyze_ops(b.iter());
    (qa.max(qb) as usize, ba.max(bb) as usize + 8)
}

/// None when `out` is exact for `orig`, else what differs
fn check(orig: &[Op], out: &[Op]) -> Option<String> {
    let (q0, _, _, regs0) = crate::circuit::analyze_ops(orig.iter());
    let (q1, _, _, regs1) = crate::circuit::analyze_ops(out.iter());
    if q1 > q0 {
        return Some(format!("width grew {q0} -> {q1}"));
    }
    // the evaluator reads registers in declaration order: the layout must not change
    if format!("{regs0:?}") != format!("{regs1:?}") {
        return Some(format!("register layout changed: {regs0:?} -> {regs1:?}"));
    }
    let (nq, nb) = dims(orig, out);
    for outinit in 0..4 {
        for seed in 0..3u64 {
            let (a, pa) = sim(orig, nq, nb, 1000 + seed, outinit);
            let (b, pb) = sim(out, nq, nb, 2000 + seed * 7, outinit);
            for q in 0..NI + NO {
                if a[q] != b[q] {
                    return Some(format!("register q{q} differs (out start {outinit}, stream {seed}): {:#x}", a[q] ^ b[q]));
                }
            }
            if let Some(q) = (NI + NO..nq).find(|&q| b[q] != 0) {
                return Some(format!("ancilla q{q} dirty (out start {outinit}, stream {seed}): {:#x}", b[q]));
            }
            if pa != pb {
                return Some(format!("phase differs (out start {outinit}, stream {seed}): {:#x}", pa ^ pb));
            }
        }
    }
    None
}

fn validate(orig: &[Op]) {
    let (nq, nb) = dims(orig, orig);
    let (a, pa) = sim(orig, nq, nb, 1, 0);
    let (b, pb) = sim(orig, nq, nb, 2, 0);
    assert_eq!(&a[..NI + NO], &b[..NI + NO], "generator: outcome-dependent registers");
    assert_eq!(pa, pb, "generator: outcome-dependent phase");
    assert!(a[NI + NO..].iter().all(|&w| w == 0), "generator: dirty scratch");
    for q in 0..NI {
        assert_eq!(a[q], (0..64u64).filter(|s| (s >> q) & 1 == 1).fold(0, |m, s| m | 1 << s), "generator: input q{q} not restored");
    }
}

fn chunked(ops: Vec<Op>, f: impl FnOnce(Chunks, &Pool) -> (Chunks, String)) -> Vec<Op> {
    let pool: Pool = Default::default();
    let (c, _) = f(Chunks::from_vec(ops), &pool);
    c.into_vec(0)
}

fn ccx(v: &[Op]) -> usize {
    v.iter().filter(|o| o.kind == CCX || o.kind == CCZ).count()
}

pub type PassFn = Box<dyn Fn(Vec<Op>) -> Vec<Op>>;

/// the fused chain as a dev spec (turbo_v2 front end, lane_a chain with Vorchöchli, hold_v2, turbo cleanup tail)
const FUSED: &str = "Us,Ur,Uo,Uf,P,P,M,Hm,R,A,R,A,R,A,Uv,Ur,Uo,Uh,Ur,Uo,Ua";

pub fn passes() -> Vec<(&'static str, PassFn)> {
    use super::{factor_pass, fast_peep, fast_sym_opt, hold_v2, lane_a_post, lazy_phase, mabsorb, run_cancel, truth_simplify, turbo_post};
    let eager = hold_v2::HoldV2Cfg { tz_thread: false, min_loan_len: 1, min_xor2_loan_len: 1, ..hold_v2::HoldV2Cfg::default() };
    let hash = fast_sym_opt::SymOptCfg { enable_truth_model: false, ..fast_sym_opt::SymOptCfg::default() };
    vec![
        ("fast_sym_opt", Box::new(|o| chunked(o, |c, p| fast_sym_opt::run_chunks(c, p, fast_sym_opt::SymOptCfg::default())))),
        ("fast_sym_opt(hash)", Box::new(move |o| chunked(o, |c, p| fast_sym_opt::run_chunks(c, p, hash)))),
        ("run_cancel", Box::new(|o| chunked(o, run_cancel::run_chunks))),
        ("onion_peel", Box::new(|o| chunked(o, fast_peep::onion_peel_chunks))),
        ("x_peep(fwd)", Box::new(|o| chunked(o, |c, p| fast_peep::x_peep_chunks(c, p, false)))),
        ("x_peep(rev)", Box::new(|o| chunked(o, |c, p| fast_peep::x_peep_chunks(c, p, true)))),
        ("hold_v2", Box::new(|o| chunked(o, |c, p| hold_v2::run_chunks(c, p, hold_v2::HoldV2Cfg::default())))),
        ("hold_v2(eager)", Box::new(move |o| chunked(o, |c, p| hold_v2::run_chunks(c, p, eager)))),

        ("hold_v2(-const1)", Box::new(move |o| chunked(o, |c, p| hold_v2::run_chunks(c, p, hold_v2::HoldV2Cfg { enable_const1_loans: false, ..eager })))),
        ("hold_v2(-xor2)", Box::new(move |o| chunked(o, |c, p| hold_v2::run_chunks(c, p, hold_v2::HoldV2Cfg { enable_xor2_loans: false, ..eager })))),
        ("hold_v2(-polarity)", Box::new(move |o| chunked(o, |c, p| hold_v2::run_chunks(c, p, hold_v2::HoldV2Cfg { enable_polarity: false, ..eager })))),
        ("hold_v2(-inplace)", Box::new(move |o| chunked(o, |c, p| hold_v2::run_chunks(c, p, hold_v2::HoldV2Cfg { inplace: false, ..eager })))),
        ("hold_v2(-tz)", Box::new(move |o| chunked(o, |c, p| hold_v2::run_chunks(c, p, hold_v2::HoldV2Cfg { tz: false, ..eager })))),
        ("hold_v2(-mat)", Box::new(move |o| chunked(o, |c, p| hold_v2::run_chunks(c, p, hold_v2::HoldV2Cfg { mat: false, ..eager })))),
        ("hold_v2(+xor2)", Box::new(move |o| chunked(o, |c, p| hold_v2::run_chunks(c, p, hold_v2::HoldV2Cfg { enable_xor2_loans: true, ..eager })))),
        ("hold_v2(-dup)", Box::new(move |o| chunked(o, |c, p| hold_v2::run_chunks(c, p, hold_v2::HoldV2Cfg { enable_dup_loans: false, ..eager })))),
        ("hold_v2(-dup,default)", Box::new(|o| chunked(o, |c, p| hold_v2::run_chunks(c, p, hold_v2::HoldV2Cfg { enable_dup_loans: false, ..hold_v2::HoldV2Cfg::default() })))),
        ("hold_v2(-loans)", Box::new(move |o| chunked(o, |c, p| hold_v2::run_chunks(c, p, hold_v2::HoldV2Cfg { enable_dup_loans: false, enable_const1_loans: false, enable_xor2_loans: false, ..eager })))),
        ("mabsorb", Box::new(|o| chunked(o, mabsorb::absorb_chunks))),
        ("lazy_phase", Box::new(|o| chunked(o, lazy_phase::run_chunks))),
        ("factor_pass", Box::new(|o| chunked(o, factor_pass::run_chunks))),
        ("turbo_post", Box::new(|o| turbo_post::apply(o, 0))),
        ("turbo_v10 round2", Box::new(|o| chunked(o, |c, p| (super::turbo_v10::round2(c, p), String::new())))),
        ("truth_simplify", Box::new(truth_simplify::simplify_products)),
        ("lane_a CHAIN (Vorchoechli)", Box::new(|o| lane_a_post::apply_chain(o, 0, lane_a_post::CHAIN))),
        ("fused chain", Box::new(|o| super::dev::run_spec(o, FUSED))),
    ]
}

/// fuzz every pass; TURBO_FUZZ_TRIALS (default 1500), TURBO_FUZZ_ONLY (substring of a pass name)
#[test]
fn turbo_passes_exact_on_random_valid_circuits() {
    let trials: u64 = std::env::var("TURBO_FUZZ_TRIALS").ok().and_then(|v| v.parse().ok()).unwrap_or(1500);
    let only = std::env::var("TURBO_FUZZ_ONLY").ok();
    let mut bad = vec![];
    for (name, f) in passes() {
        if only.as_deref().is_some_and(|o| !name.contains(o)) {
            continue;
        }
        let (mut changed, mut saved, mut fails, mut panics) = (0u64, 0i64, 0u64, 0u64);
        let mut first: Option<String> = None;
        let seed_base: u64 = std::env::var("TURBO_FUZZ_SEED").ok().and_then(|v| v.parse().ok()).unwrap_or(0xC0FF_EE00);
        let kn = Knobs::from_env();
        for trial in 0..trials {
            let mut r = Rng(seed_base ^ trial.wrapping_mul(0x1000_0001));
            let orig = gen(&mut r, kn);
            validate(&orig);
            let res = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| f(orig.clone())));
            let out = match res {
                Ok(v) => v,
                Err(_) => {
                    panics += 1;
                    first.get_or_insert(format!("trial {trial}: panic"));
                    continue;
                }
            };
            if out != orig {
                changed += 1;
            }
            saved += ccx(&orig) as i64 - ccx(&out) as i64;
            if let Some(why) = check(&orig, &out) {
                fails += 1;
                first.get_or_insert(format!("trial {trial}: {why}"));
            }
        }
        eprintln!(
            "FUZZ {name:28} trials {trials} changed {changed} toffoli_saved {saved} inexact {fails} panics {panics} {}",
            first.as_deref().unwrap_or("")
        );
        if fails + panics > 0 {
            bad.push(name);
        }
    }
    assert!(bad.is_empty(), "inexact passes: {bad:?}");
}

/// dump one trial's circuit before and after a pass (TURBO_FUZZ_SHOW=trial, TURBO_FUZZ_ONLY=pass)
#[test]
fn turbo_fuzz_show() {
    let Some(trial) = std::env::var("TURBO_FUZZ_SHOW").ok().and_then(|v| v.parse::<u64>().ok()) else { return };
    let only = std::env::var("TURBO_FUZZ_ONLY").unwrap_or_default();
    let seed_base: u64 = std::env::var("TURBO_FUZZ_SEED").ok().and_then(|v| v.parse().ok()).unwrap_or(0xC0FF_EE00);
    let mut r = Rng(seed_base ^ trial.wrapping_mul(0x1000_0001));
    let orig = gen(&mut r, Knobs::from_env());
    let show = |v: &[Op]| {
        for (i, o) in v.iter().enumerate() {
            eprintln!("  {i:3} {:?} t={} c1={} c2={} ct={} cc={}", o.kind, o.q_target.0 as i64, o.q_control1.0 as i64,
                      o.q_control2.0 as i64, o.c_target.0 as i64, o.c_condition.0 as i64);
        }
    };
    eprintln!("ORIG");
    show(&orig);
    for (name, f) in passes() {
        if name.contains(only.as_str()) {
            let out = f(orig.clone());
            eprintln!("AFTER {name}: {:?}", check(&orig, &out));
            show(&out);
        }
    }
}

/// Pfandriegel regression (hold_v2 with dup and xor2 loans on): before the fix a free witness could read a wire that
/// was out on loan (Pfandschwund; 13-105 of 4,000 circuits inexact on turbo_v3). Now the witness falls back to the
/// original Toffoli. Checks that the fallback is exercised and that every circuit stays exact.
#[test]
fn hold_v2_loans_exact_with_pfandriegel() {
    use super::hold_v2;
    let cfg = hold_v2::HoldV2Cfg {
        tz_thread: false,
        min_loan_len: 1,
        min_xor2_loan_len: 1,
        enable_dup_loans: true,
        enable_xor2_loans: true,
        ..hold_v2::HoldV2Cfg::default()
    };
    let (mut kept, mut bad) = (0u64, vec![]);
    for trial in 0..600u64 {
        let mut r = Rng(0x9FA9_D000 ^ trial.wrapping_mul(0x1000_0001));
        let orig = gen(&mut r, Knobs { scale: 3, ..Knobs::DEFAULT });
        validate(&orig);
        let pool: Pool = Default::default();
        let (c, log) = hold_v2::run_chunks(Chunks::from_vec(orig.clone()), &pool, cfg);
        let out = c.into_vec(0);
        kept += log
            .split("on_loan_kept ")
            .nth(1)
            .and_then(|t| t.split(')').next())
            .and_then(|t| t.parse::<u64>().ok())
            .expect("on_loan_kept in the HOLD_V3 log");
        if let Some(why) = check(&orig, &out) {
            bad.push(format!("trial {trial}: {why}"));
        }
    }
    eprintln!("Pfandriegel: witnesses kept as Toffoli because their wire was on loan: {kept}; inexact {}", bad.len());
    assert!(kept > 0, "the fallback was never exercised: the regression test lost its teeth");
    assert!(bad.is_empty(), "{bad:?}");
}

/// Active Schüttelbecher torture fuzzer specifically exercising `LAZY_PHASE` + `MABSORB-Z` on
/// random valid pebbled recompute circuits (sparse qubit IDs, late register declarations,
/// nested PushCondition frames, live/dead classical bits, dirty/clean wires, CX/X hoists,
/// X-bracketed CZs, and self-inverse Swap/CX/X/CCX cones).
#[test]
fn lazy_phase_exact_on_pebbled_circuits() {
    use super::{lazy_phase, mabsorb, turbo_post};
    let trials = 1500u64;
    let mut changed_lp = 0u64;
    let mut changed_ma = 0u64;
    let mut bad = vec![];
    for trial in 0..trials {
        let mut r = Rng(0x7A27_B000 ^ trial.wrapping_mul(0x1000_0001));
        let sparse = r.chance(40);
        let late = r.chance(40);
        let sid = |j: usize| if sparse { NI + NO + j * 137 } else { NI + NO + j };
        let mut ops = vec![];

        let emit_regs = |ops: &mut Vec<Op>| {
            let mut r0 = Op::empty();
            r0.kind = Register;
            r0.r_target = RegisterId(0);
            ops.push(r0);
            for q in 0..NI {
                let mut a = Op::empty();
                a.kind = AppendToRegister;
                a.r_target = RegisterId(0);
                a.q_target = QubitId(q as u64);
                ops.push(a);
            }
            let mut r1 = Op::empty();
            r1.kind = Register;
            r1.r_target = RegisterId(1);
            ops.push(r1);
            for q in NI..NI + NO {
                let mut a = Op::empty();
                a.kind = AppendToRegister;
                a.r_target = RegisterId(1);
                a.q_target = QubitId(q as u64);
                ops.push(a);
            }
        };
        if !late {
            emit_regs(&mut ops);
        }

        let mut bctr = 2usize;
        let blocks = 1 + r.below(4);
        for _ in 0..blocks {
            // Optional outer PushCondition frame driven by a deterministic bit or Hmr
            let framed = r.chance(30);
            if framed {
                let bf = bctr;
                bctr += 1;
                ops.push(bitop(if r.chance(50) { BitStore1 } else { BitStore0 }, bf));
                ops.push(push(bf));
            }
            let w = sid(0);
            let t1 = sid(1);
            let t2 = sid(2);
            let a = r.below(NI);
            let mut b = r.below(NI);
            while b == a { b = r.below(NI); }
            let mut c = r.below(NI);
            while c == a || c == b { c = r.below(NI); }
            let out_q = NI + r.below(NO);

            let do_x = r.chance(40);
            let do_swap = r.chance(25);
            let do_dirty = r.chance(35);
            let do_hoist = r.chance(40);
            let do_hoist_x = do_hoist && r.chance(50);
            let do_xbr = r.chance(35);
            let same_bit = r.chance(50);
            let live_after = r.chance(30);

            // Real pebbled computation of w = (pebble_q ^ xbr) * a:
            // First compute pebble, compute w, uncompute pebble!
            let pebble_q = if do_dirty { out_q } else { t2 };
            if do_x { ops.push(op(X, c, N, N)); }
            if do_swap { ops.push(op(Swap, t1, t2, N)); }
            ops.push(op(CCX, t1, a, c));
            ops.push(op(CCX, pebble_q, t1, b));
            if do_xbr { ops.push(op(X, pebble_q, N, N)); }
            ops.push(op(CCX, w, pebble_q, a));
            if do_xbr { ops.push(op(X, pebble_q, N, N)); }
            // Uncompute pebble (leaving only w computed!)
            ops.push(op(CCX, pebble_q, t1, b));
            ops.push(op(CCX, t1, a, c));
            if do_swap { ops.push(op(Swap, t1, t2, N)); }
            if do_x { ops.push(op(X, c, N, N)); }

            // Copy w into output so it's observable
            ops.push(op(CX, out_q, w, N));
            // Wait: if do_dirty, out_q changed! So only copy to the OTHER output qubit!
            ops.pop();
            let other_out = if out_q == NI { NI + 1 } else { NI };
            ops.push(op(CX, other_out, w, N));

            // Optional MABSORB-Z site on t2 before the pebbled uncompute cone
            if r.chance(40) {
                let bz = bctr;
                bctr += 1;
                ops.push(op(CCX, t2, a, c));
                let mut zop = op(Z, t2, N, N);
                if r.chance(50) {
                    ops.push(bitop(BitStore1, bz));
                    zop.c_condition = BitId(bz as u64);
                }
                ops.push(zop);
                let bm = bctr;
                bctr += 1;
                let mut hm = op(Hmr, t2, N, N);
                hm.c_target = BitId(bm as u64);
                ops.push(hm);
                let mut cz = op(CZ, a, c, N);
                cz.c_condition = BitId(bm as u64);
                ops.push(cz);
            }

            // Recompute pebble cone solely for Hmr(w -> m) phase fixup!
            if do_x { ops.push(op(X, c, N, N)); }
            if do_swap { ops.push(op(Swap, t1, t2, N)); }
            ops.push(op(CCX, t1, a, c));
            ops.push(op(CCX, pebble_q, t1, b));
            if do_hoist {
                ops.push(op(CX, w, a, N));
                if do_hoist_x {
                    ops.push(op(X, w, N, N));
                }
            }
            let m = bctr;
            bctr += 1;
            let mut hm_w = op(Hmr, w, N, N);
            hm_w.c_target = BitId(m as u64);
            ops.push(hm_w);

            // Exact phase fixup for w = (pebble_q ^ xbr) * a ^ (a if hoist) ^ (1 if hoist_x)
            if do_xbr { ops.push(op(X, pebble_q, N, N)); }
            let mut cz_p = op(CZ, pebble_q, a, N);
            cz_p.c_condition = BitId(m as u64);
            ops.push(cz_p);
            if do_xbr { ops.push(op(X, pebble_q, N, N)); }
            if do_hoist {
                let mut za = op(Z, a, N, N);
                za.c_condition = BitId(m as u64);
                ops.push(za);
                if do_hoist_x {
                    let mut ng = op(Neg, N, N, N);
                    ng.c_condition = BitId(m as u64);
                    ops.push(ng);
                }
            }

            // Uncompute cone!
            let mu = if same_bit { m } else { let u = bctr; bctr += 1; u };
            if do_dirty {
                ops.push(op(CCX, out_q, t1, b));
            } else {
                let mut h2 = op(Hmr, t2, N, N);
                h2.c_target = BitId(mu as u64);
                ops.push(h2);
                let mut z2 = op(CZ, t1, b, N);
                z2.c_condition = BitId(mu as u64);
                ops.push(z2);
            }
            let mut h1 = op(Hmr, t1, N, N);
            h1.c_target = BitId(mu as u64);
            ops.push(h1);
            let mut z1 = op(CZ, a, c, N);
            z1.c_condition = BitId(mu as u64);
            ops.push(z1);
            if do_swap {
                ops.push(op(Swap, t1, t2, N));
            }
            if do_x {
                ops.push(op(X, c, N, N));
            }

            if live_after {
                // Adversarial classical bit liveness: read mu after uncomp_end!
                // Flip a zero phase via two identical Z(a | mu) so circuit stays outcome-independent
                // while genuinely reading mu!
                let mut r1 = op(Z, a, N, N);
                r1.c_condition = BitId(mu as u64);
                ops.push(r1);
                ops.push(r1);
            }

            if framed {
                ops.push(pop());
            }
        }
        if late {
            emit_regs(&mut ops);
        }

        validate(&ops);
        let out_lp = chunked(ops.clone(), lazy_phase::run_chunks);
        if out_lp != ops { changed_lp += 1; }
        if let Some(why) = check(&ops, &out_lp) {
            bad.push(format!("lazy_phase trial {trial}: {why}"));
        }
        let out_ma = chunked(ops.clone(), mabsorb::absorb_chunks);
        if out_ma != ops { changed_ma += 1; }
        if let Some(why) = check(&ops, &out_ma) {
            bad.push(format!("mabsorb trial {trial}: {why}"));
        }
        if trial < 300 {
            let out_tp = turbo_post::apply(ops.clone(), 0);
            if let Some(why) = check(&ops, &out_tp) {
                bad.push(format!("turbo_post trial {trial}: {why}"));
            }
        }
    }
    eprintln!(
        "FUZZ pebbled_v5 trials {trials} changed_lp {changed_lp} changed_ma {changed_ma} inexact {}",
        bad.len()
    );
    assert!(changed_lp > 500, "lazy_phase was not exercised enough: {changed_lp}");
    assert!(changed_ma > 100, "mabsorb was not exercised enough: {changed_ma}");
    assert!(bad.is_empty(), "{bad:?}");
}

/// Active Schüttelbecher fuzzer for `turbo_v6`: exercises `esop_fold` (clean-MBU multi-term ESOP,
/// MUX3, DEG4 absorption, untouched `Swap` hoisting, trailing `X` parities, live classical bit
/// rejection, nested `PushCondition` frames, sparse qubits > 1024, late `Register`) AND
/// unconditional `Rule S-CZ` in `lazy_phase`, both standalone and inside full `turbo_post::apply`.
#[test]
fn esop_fold_exact_on_esop_circuits() {
    use super::{esop_fold, lazy_phase, turbo_post};

    let trials: usize = std::env::var("TURBO_FUZZ_TRIALS")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(1000);
    let mut r = Rng(0xE50F_7600_C0DE_2026);
    let mut bad = vec![];
    let mut changed_ef = 0usize;
    let mut changed_scz = 0usize;

    for trial in 0..trials {
        let sparse = r.chance(30);
        let late = r.chance(30);
        let sid = move |j: usize| if sparse { NI + NO + j * 151 } else { NI + NO + j };
        let mut ops = vec![];
        let emit_regs = |ops: &mut Vec<Op>| {
            let mut r0 = Op::empty();
            r0.kind = Register;
            r0.r_target = RegisterId(0);
            ops.push(r0);
            for q in 0..NI {
                let mut a = Op::empty();
                a.kind = AppendToRegister;
                a.r_target = RegisterId(0);
                a.q_target = QubitId(q as u64);
                ops.push(a);
            }
            let mut r1 = Op::empty();
            r1.kind = Register;
            r1.r_target = RegisterId(1);
            ops.push(r1);
            for q in NI..NI + NO {
                let mut a = Op::empty();
                a.kind = AppendToRegister;
                a.r_target = RegisterId(1);
                a.q_target = QubitId(q as u64);
                ops.push(a);
            }
        };
        if !late {
            emit_regs(&mut ops);
        }
        let mut bctr = 0usize;
        let framed = r.chance(35);
        let do_swap_hoist = r.chance(40);
        let live_after = r.chance(20);
        let do_uncond_scz = r.chance(45);

        if framed {
            let bf = bctr;
            bctr += 1;
            ops.push(bitop(if r.chance(70) { BitStore1 } else { BitStore0 }, bf));
            ops.push(push(bf));
        }

        let t_main = NI + r.below(NO);
        let mut tmp0 = sid(0);
        let mut tmp1 = sid(1);
        let tmp2 = sid(2);
        let tmp3 = sid(3);
        let spare_clean = sid(4);

        // Optional dirty-wire relocation Swap inside block (swaps a dirty scratch into spare_clean!)
        let mut swapped_dirty = false;
        if do_swap_hoist {
            // Dirty tmp1 first via an input XOR, then we'll Swap(tmp1, spare_clean) INSIDE the ESOP block!
            ops.push(op(CX, tmp1, 0, N));
            swapped_dirty = true;
        }

        let m_bit = bctr;
        let _ = bctr;
        let n_terms = 3 + r.below(5);
        let mut swap_inserted = false;
        let mut x_flips = [false; NI];
        for term in 0..n_terms {
            for _ in 0..r.below(3) {
                let q = r.below(NI);
                ops.push(op(X, q, N, N));
                x_flips[q] = !x_flips[q];
            }
            let deg = 2 + r.below(3); // 2, 3, or 4
            let mut qs: Vec<usize> = (0..NI).collect();
            for j in 0..deg {
                let sw = j + r.below(NI - j);
                qs.swap(j, sw);
            }
            qs.truncate(deg);
            if deg == 2 {
                ops.push(op(CCX, t_main, qs[0], qs[1]));
            } else if deg == 3 {
                ops.push(op(CCX, tmp0, qs[0], qs[1]));
                if r.chance(35) {
                    ops.push(op(CX, t_main, tmp0, N));
                }
                ops.push(op(CCX, t_main, tmp0, qs[2]));
                let mut h = op(Hmr, tmp0, N, N);
                h.c_target = BitId(m_bit as u64);
                ops.push(h);
                let mut z = op(CZ, qs[0], qs[1], N);
                z.c_condition = BitId(m_bit as u64);
                ops.push(z);
            } else {
                ops.push(op(CCX, tmp0, qs[0], qs[1]));
                if swapped_dirty && !swap_inserted && term > 0 {
                    // Untouched Swap(tmp1, spare_clean) right inside the ESOP block!
                    ops.push(op(Swap, tmp1, spare_clean, N));
                    swap_inserted = true;
                }
                let t_second = if swapped_dirty && !swap_inserted { tmp2 } else { tmp1 };
                ops.push(op(CCX, t_second, tmp0, qs[2]));
                if r.chance(35) {
                    ops.push(op(CX, t_main, t_second, N));
                }
                ops.push(op(CCX, t_main, t_second, qs[3]));
                let mut h2 = op(Hmr, t_second, N, N);
                h2.c_target = BitId(m_bit as u64);
                ops.push(h2);
                let mut z2 = op(CZ, tmp0, qs[2], N);
                z2.c_condition = BitId(m_bit as u64);
                ops.push(z2);
                let mut h1 = op(Hmr, tmp0, N, N);
                h1.c_target = BitId(m_bit as u64);
                ops.push(h1);
                let mut z1 = op(CZ, qs[0], qs[1], N);
                z1.c_condition = BitId(m_bit as u64);
                ops.push(z1);
            }
        }
        // Restore input X flips so inputs remain clean for check()
        for q in 0..NI {
            if x_flips[q] {
                ops.push(op(X, q, N, N));
            }
        }
        // Clean up the swapped dirty wire so scratch ends at |0>!
        if swapped_dirty {
            if swap_inserted {
                ops.push(op(CX, spare_clean, 0, N));
            } else {
                ops.push(op(CX, tmp1, 0, N));
            }
        }
        // Optional adversarial live classical bit read after ESOP block
        if live_after {
            let mut r1 = op(Z, 0, N, N);
            r1.c_condition = BitId(m_bit as u64);
            ops.push(r1);
            ops.push(r1);
        }
        // Optional unconditional Rule S-CZ site: CCX(a, b -> t); CZ(c, t); CCX(a, b -> t)
        if do_uncond_scz {
            let a = r.below(NI);
            let mut b = r.below(NI);
            while b == a { b = r.below(NI); }
            let c = r.below(NI);
            let target_w = if r.chance(50) { tmp3 } else { t_main };
            ops.push(op(CCX, target_w, a, b));
            ops.push(op(CZ, target_w, c, N));
            ops.push(op(CCX, target_w, a, b));
        }

        if framed {
            ops.push(pop());
        }
        if late {
            emit_regs(&mut ops);
        }
        let _ = (&mut tmp0, &mut tmp1);

        validate(&ops);
        let out_ef = chunked(ops.clone(), esop_fold::run_chunks);
        if out_ef != ops {
            changed_ef += 1;
        }
        if let Some(why) = check(&ops, &out_ef) {
            bad.push(format!("esop_fold trial {trial}: {why}"));
        }
        let out_lp = chunked(ops.clone(), lazy_phase::run_chunks);
        if out_lp != ops {
            changed_scz += 1;
        }
        if let Some(why) = check(&ops, &out_lp) {
            bad.push(format!("lazy_phase(scz) trial {trial}: {why}"));
        }
        if trial < 250 {
            let out_tp = turbo_post::apply(ops.clone(), 0);
            if let Some(why) = check(&ops, &out_tp) {
                bad.push(format!("turbo_post trial {trial}: {why}"));
            }
        }
    }
    eprintln!(
        "FUZZ esop_v6 trials {trials} changed_ef {changed_ef} changed_scz {changed_scz} inexact {}",
        bad.len()
    );
    assert!(changed_ef > 400, "esop_fold was not exercised enough: {changed_ef}");
    assert!(changed_scz > 200, "uncond Rule S-CZ was not exercised enough: {changed_scz}");
    assert!(bad.is_empty(), "{bad:?}");
}
