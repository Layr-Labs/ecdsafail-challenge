//! Generalized sampled census (v3) of CCX and CCZ gates:
//!   1. Two-stage single-pass 33.55M-shot engine (`BLOCKS = 8192`, `33,554,432` shots):
//!      - Stage 1 (`S1_BLOCKS = 32` = `131,072` shots): full 4-way CCX + 8-way CCZ scan across all gates to
//!        retain every candidate `(gate, opt)` with `err_cls_ok <= MAX_S1_ERR` (plus all CCZ gates).
//!      - Stage 2 (`BLOCKS = 8192` = `33,554,432` shots): single-pass per block with depth-0 unconditional
//!        fast path recording a sparse rare-event log `(cand_idx, word, err_mask)`, then resolving `tot`,
//!        `cls_ok`, and exact failing `cls_ok` shot IDs at block end.
//!   2. Full 4-way affine linearization for CCX (`NOP`, `CX(c1,t)`, `CX(c2,t)`, and `CX(c1,t); CX(c2,t); X(t)`
//!      for `p00`) and full 8-way Clifford linearization for CCZ (`000`..`111`).
//!   3. Correlated shot-cluster greedy set-cover + fail-ratio discounting (`scfr`):
//!      - Cuts all ancilla-safe `err_cls_ok == 0` (`k0`) gates, then greedily selects exact co-failing shot-set
//!        clusters (`1 <= err_cls_ok <= MAX_K`) whose marginal `save_t / eff_dlambda >= MIN_TPL` (capturing
//!        compute+uncompute pairs and carry-chain bursts at `2x-4x` higher `T/lambda`, with fail-ratio discount
//!        for overflow-tail gates that fire predominantly on already-failed classical shots).
//!      - Operating-point dial (`MIN_TPL`, `FR_BONUS`, `MAX_K`):
//!          * `(700.0, 0.0, 24)`: `-290 T` at `dLambda <= -0.03` (strictly lower lambda than B1)
//!          * `(850.0, 1.0, 24)`: `-444 T` at `dLambda ~ +0.15` (`~2,960 T/lambda`)
//!          * `(600.0, 1.0, 24)`: `-645 T` at `dLambda ~ +0.58` (`~1,105 T/lambda`)
//!          * `(450.0, 1.0, 24)` [default]: `-873 T` (`-1.068M pts`) at `dLambda ~ +1.05` (`~831 T/lambda`)
//!          * `(360.0, 1.0, 32)`: `-1,093 T` (`-1.337M pts`) at `dLambda ~ +1.81` (`~604 T/lambda`)
//!   4. Strict ancilla safety (`anc_safe`) + fresh mutated-stream verification on `VBLOCKS = 64` unseen blocks.

use crate::circuit::{analyze_ops, BitId, Op, OperationType as K, QubitId, QubitOrBit, NO_BIT, NO_QUBIT, NO_REG};
use alloy_primitives::U256;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::sync::atomic::{AtomicUsize, Ordering};

/// Words of 64 shots in one census block (64 * 64 = 4,096 shots).
const WB: usize = 64;
/// Stage-1 full-gate prefilter blocks (32 * 4,096 = 131,072 shots).
const S1_BLOCKS: usize = 32;
/// Maximum Stage-1 `err_cls_ok` to retain a `(gate, opt)` candidate for Stage 2.
const MAX_S1_ERR: u32 = 32;
/// Stage-2 single-pass census blocks (8,192 * 4,096 = 33,554,432 shots).
const BLOCKS: usize = 8192;
/// Fresh verification blocks on the mutated stream (64 * 4,096 = 262,144 shots).
const VBLOCKS: usize = 64;
/// Maximum `err_cls_ok` eligible for correlated shot-cluster set-cover.
const MAX_K: u32 = 64;
/// Exact failing shot IDs retained per candidate (must be > MAX_K for exact sets).
const MAX_RECORDED_SHOTS: usize = (MAX_K as usize) + 1;
/// Minimum marginal `T / lambda` threshold for greedy cluster set-cover.
const MIN_TPL: f64 = 350.0;
/// Regularization penalty per `err_cls_ok` firing to prevent small-sample overlap overfit.
const ALPHA: f64 = 0.05;
/// Fail-ratio discount strength (`0.0` disables fail-ratio discounting; strictly beats `1.0` on 300s at 33.55M).
const FR_BONUS: f64 = 0.00;
/// Shots in one official evaluation.
const EVAL_SHOTS: f64 = 9024.0;
/// Deterministic training seed (disjoint from official SHAKE256 Fiat-Shamir stream).
const SEED_BASE: u64 = 0x5EED_C0DE_0000_0000u64;
const NONE: u32 = u32::MAX;

/// Failure probability weight for verified `cls=0, anc=0` phase-only ODC gates (`0.5` = census_v4, `1.0` = census_v3).
const ODC_W: f64 = 0.50;

fn shot_input_census(blk: u64, shot: usize) -> (U256, U256, U256, U256, (U256, U256)) {
    let c = curve();
    let mut rng = SEED_BASE ^ blk.wrapping_mul(0xD6E8_FEB8_6659_FD93);
    let rnd = |s: &mut u64| U256::from_limbs([sm(s), sm(s), sm(s), sm(s)]);
    let mut t = c.mul(c.gx, c.gy, rnd(&mut rng));
    let mut o = c.mul(c.gx, c.gy, rnd(&mut rng));
    let st = c.mul(c.gx, c.gy, rnd(&mut rng));
    let so = c.mul(c.gx, c.gy, rnd(&mut rng));
    // Matches census.rs::load_inputs which increments t,o BEFORE recording each shot index k (k -> k+1).
    let k = U256::from((shot + 1) as u64);
    let ds_t = c.mul(st.0, st.1, k);
    let ds_o = c.mul(so.0, so.1, k);
    t = c.add(t.0, t.1, ds_t.0, ds_t.1);
    o = c.add(o.0, o.1, ds_o.0, ds_o.1);
    let e = c.add(t.0, t.1, o.0, o.1);
    (t.0, t.1, o.0, o.1, e)
}

fn sim64_odc(
    p: &Prep,
    inputs: &[(U256, U256, U256, U256, (U256, U256))],
    inject: &HashMap<usize, Vec<(u64, u8)>>,
    mut rng: u64,
) -> (u64, u64, u64, u64) {
    let mut qs = vec![0u64; p.nq + 1];
    let mut bs = vec![0u64; p.nb.max(1)];
    for (lane, &(tx, ty, ox, oy, _)) in inputs.iter().enumerate() {
        let bit = 1u64 << lane;
        for (r, v) in [tx, ty, ox, oy].into_iter().enumerate() {
            let limbs = v.as_limbs();
            for (i, &(isq, idx)) in p.regs[r].iter().enumerate().take(256) {
                if (limbs[i / 64] >> (i % 64)) & 1 == 1 {
                    if isq { qs[idx as usize] |= bit; } else { bs[idx as usize] |= bit; }
                }
            }
        }
    }
    let mut base = !0u64;
    let mut stack: Vec<u64> = Vec::with_capacity(16);
    let mut phase = 0u64;
    let mut fired = 0u64;
    for (ci, c) in p.cops.iter().enumerate() {
        match c.k {
            10 => { stack.push(base); base &= bs[c.cb as usize]; continue; }
            11 => { if let Some(v) = stack.pop() { base = v; } continue; }
            _ => {}
        }
        let eff = if c.cb == u32::MAX { base } else { base & bs[c.cb as usize] };
        let (t, c1, c2) = (c.t as usize, c.c1 as usize, c.c2 as usize);
        match c.k {
            1 => qs[t] ^= eff,
            2 => qs[t] ^= eff & qs[c1],
            3 => {
                let aw = qs[c1];
                let bw = qs[c2];
                let mut flip = 0u64;
                if let Some(list) = inject.get(&ci) {
                    for &(lm, opt) in list {
                        let e = eff & lm;
                        let m = match opt {
                            0 => e & aw & bw,
                            1 => e & aw & !bw,
                            2 => e & !aw & bw,
                            _ => e & !aw & !bw,
                        };
                        flip |= m;
                        fired |= m;
                    }
                }
                qs[t] ^= (eff & aw & bw) ^ flip;
            }
            4 => { let m = eff & (qs[c1] ^ qs[t]); qs[c1] ^= m; qs[t] ^= m; }
            5 | 6 => {
                let rv = sm(&mut rng);
                phase ^= qs[t] & rv & eff;
                qs[t] &= !eff;
                if c.k == 6 && c.tb != u32::MAX {
                    let b = &mut bs[c.tb as usize];
                    *b = (*b & !eff) ^ (rv & eff);
                }
            }
            7 => bs[c.tb as usize] ^= eff,
            8 => bs[c.tb as usize] &= !eff,
            9 => bs[c.tb as usize] |= eff,
            12 => phase ^= eff & qs[t] & qs[c1] & qs[c2],
            13 => phase ^= eff & qs[t],
            14 => phase ^= eff & qs[t] & qs[c1],
            15 => phase ^= eff,
            _ => {}
        }
    }
    let mut cls_bad = 0u64;
    for (r, reg) in p.regs.iter().take(2).enumerate() {
        for (i, &(isq, idx)) in reg.iter().enumerate().take(256) {
            let got = if isq { qs[idx as usize] } else { bs[idx as usize] };
            let mut want = 0u64;
            for (lane, &(_, _, _, _, e)) in inputs.iter().enumerate() {
                let v = if r == 0 { e.0 } else { e.1 };
                want |= ((v.as_limbs()[i / 64] >> (i % 64)) & 1) << lane;
            }
            cls_bad |= got ^ want;
        }
    }
    let mut anc_bad = 0u64;
    for qi in 0..p.nq {
        if !p.output_q_mask[qi] {
            anc_bad |= qs[qi];
        }
    }
    (cls_bad, phase, anc_bad, fired)
}

fn probe_odc_cls0(p: &Prep, n_ops: usize, cands: &[(usize, u8, &[u64])]) -> HashSet<(usize, u8)> {
    let mut out = HashSet::new();
    if ODC_W >= 0.999 || cands.is_empty() {
        return out;
    }
    let mut oi_to_ci = vec![NONE; n_ops];
    for (ci, c) in p.cops.iter().enumerate() {
        if c.g != NONE {
            let oi = p.gates[c.g as usize] as usize;
            if oi < n_ops {
                oi_to_ci[oi] = ci as u32;
            }
        }
    }
    let mut sid_cache: HashMap<u64, (U256, U256, U256, U256, (U256, U256))> = HashMap::new();
    let mut get_inp = |sid: u64| -> (U256, U256, U256, U256, (U256, U256)) {
        *sid_cache
            .entry(sid)
            .or_insert_with(|| shot_input_census(sid >> 12, (sid & 0xfff) as usize))
    };
    let empty_inj: HashMap<usize, Vec<(u64, u8)>> = HashMap::new();
    let mut cls0_idx = Vec::new();
    for cs in (0..cands.len()).step_by(64) {
        let ce = (cs + 64).min(cands.len());
        let mut inputs = Vec::with_capacity(ce - cs);
        let mut inj: HashMap<usize, Vec<(u64, u8)>> = HashMap::new();
        for (lane, idx) in (cs..ce).enumerate() {
            let (oi, opt, sids) = cands[idx];
            inputs.push(get_inp(sids[0]));
            let ci = oi_to_ci[oi] as usize;
            if ci != NONE as usize {
                inj.entry(ci).or_default().push((1u64 << lane, opt));
            }
        }
        let seed = 0x1111_2222_3333_4444u64 ^ (cs as u64);
        let (cb0, _, _, _) = sim64_odc(p, &inputs, &empty_inj, seed);
        let (cb1, _, ab1, fired) = sim64_odc(p, &inputs, &inj, seed);
        for (lane, idx) in (cs..ce).enumerate() {
            let bit = 1u64 << lane;
            if (fired & bit) != 0 && (cb0 & bit) == 0 && (ab1 & bit) == 0 && (cb1 & bit) == 0 {
                cls0_idx.push(idx);
            }
        }
    }
    let mut items = Vec::new();
    for &idx in &cls0_idx {
        for &sid in cands[idx].2.iter().take(4) {
            items.push((idx, sid));
        }
    }
    let mut per_g: HashMap<usize, (u32, u32, u32)> = HashMap::new();
    for cs in (0..items.len()).step_by(64) {
        let ce = (cs + 64).min(items.len());
        let mut inputs = Vec::with_capacity(ce - cs);
        let mut inj: HashMap<usize, Vec<(u64, u8)>> = HashMap::new();
        for (lane, &(idx, sid)) in items[cs..ce].iter().enumerate() {
            inputs.push(get_inp(sid));
            let ci = oi_to_ci[cands[idx].0] as usize;
            if ci != NONE as usize {
                inj.entry(ci).or_default().push((1u64 << lane, cands[idx].1));
            }
        }
        for rep in 0..8u64 {
            let seed = 0xAAAA_BBBB_0000_0000u64 ^ ((cs as u64) << 8) ^ rep;
            let (cb0, _, _, _) = sim64_odc(p, &inputs, &empty_inj, seed);
            let (cb1, _, ab1, fired) = sim64_odc(p, &inputs, &inj, seed);
            for (lane, &(idx, _)) in items[cs..ce].iter().enumerate() {
                let bit = 1u64 << lane;
                if (fired & bit) == 0 || (cb0 & bit) != 0 {
                    continue;
                }
                let e = per_g.entry(idx).or_default();
                e.0 += 1;
                if (cb1 & bit) != 0 { e.1 += 1; }
                if (ab1 & bit) != 0 { e.2 += 1; }
            }
        }
    }
    for (idx, (nf, nc, na)) in per_g {
        if nc == 0 && na == 0 && nf >= 4 {
            out.insert((cands[idx].0, cands[idx].1));
        }
    }
    out
}


#[derive(Clone, Copy)]
struct Cop {
    k: u8,
    t: u32,
    c1: u32,
    c2: u32,
    cb: u32,
    tb: u32,
    g: u32,
}

#[derive(Clone, Copy, Default)]
struct S1Stat {
    cls_ok: [u32; 8],
}

impl S1Stat {
    fn add_assign(&mut self, o: &Self) {
        for i in 0..8 {
            self.cls_ok[i] += o.cls_ok[i];
        }
    }
}

#[derive(Clone, Copy)]
struct CandDef {
    gate_idx: u32,
    op_idx: u32,
    is_ccz: bool,
    opt: u8,
}

#[derive(Clone, Default)]
struct CandStat {
    exec: u64,
    c1_one: u64,
    c2_one: u64,
    err_tot: u32,
    err_cls_ok: u32,
    cls_ok_shots: Vec<u64>,
}

impl CandStat {
    fn merge(&mut self, o: &Self) {
        self.exec += o.exec;
        self.c1_one += o.c1_one;
        self.c2_one += o.c2_one;
        self.err_tot += o.err_tot;
        self.err_cls_ok += o.err_cls_ok;
        for &s in &o.cls_ok_shots {
            if self.cls_ok_shots.len() < MAX_RECORDED_SHOTS {
                self.cls_ok_shots.push(s);
            }
        }
    }
}

struct Prep {
    cops: Vec<Cop>,
    gates: Vec<u32>,
    gate_is_ccz: Vec<bool>,
    gate_anc_safe: Vec<bool>,
    nq: usize,
    nb: usize,
    regs: Vec<Vec<(bool, u32)>>,
    output_q_mask: Vec<bool>,
}

fn prep(ops: &[Op]) -> Prep {
    let (nq, nb, _, regs0) = analyze_ops(ops.iter());
    let (nq, nb) = (nq as usize, nb as usize);
    let mut regs = Vec::with_capacity(regs0.len());
    let mut output_q_mask = vec![false; nq];
    for (ri, r) in regs0.iter().enumerate() {
        let mut v = Vec::with_capacity(r.len());
        for x in r {
            match *x {
                QubitOrBit::Qubit(q) => {
                    if ri < 2 {
                        output_q_mask[q.0 as usize] = true;
                    }
                    v.push((true, q.0 as u32));
                }
                QubitOrBit::Bit(b) => v.push((false, b.0 as u32)),
            }
        }
        regs.push(v);
    }

    let mut last_uncond_reset = vec![0usize; nq];
    let mut depth = 0usize;
    for (i, o) in ops.iter().enumerate() {
        match o.kind {
            K::PushCondition => depth += 1,
            K::PopCondition => depth = depth.saturating_sub(1),
            K::Hmr | K::R if depth == 0 && o.c_condition == NO_BIT => {
                if o.q_target != NO_QUBIT {
                    last_uncond_reset[o.q_target.0 as usize] = i;
                }
            }
            _ => {}
        }
    }

    let dq = nq as u32;
    let q = |x: QubitId| if x == NO_QUBIT { dq } else { x.0 as u32 };
    let b = |x: BitId| if x == NO_BIT { u32::MAX } else { x.0 as u32 };
    let mut cops = Vec::with_capacity(ops.len());
    let mut gates = Vec::new();
    let mut gate_is_ccz = Vec::new();
    let mut gate_anc_safe = Vec::new();

    for (i, o) in ops.iter().enumerate() {
        let k = match o.kind {
            K::X => 1,
            K::CX => 2,
            K::CCX => 3,
            K::Swap => 4,
            K::R => 5,
            K::Hmr => 6,
            K::BitInvert => 7,
            K::BitStore0 => 8,
            K::BitStore1 => 9,
            K::PushCondition => 10,
            K::PopCondition => 11,
            K::CCZ => 12,
            K::Z => 13,
            K::CZ => 14,
            K::Neg => 15,
            _ => 0,
        };
        let g = if k == 3 || k == 12 {
            let gi = gates.len() as u32;
            gates.push(i as u32);
            gate_is_ccz.push(k == 12);
            let safe = if k == 12 {
                true
            } else {
                let qt = o.q_target.0 as usize;
                qt < nq && (output_q_mask[qt] || last_uncond_reset[qt] > i)
            };
            gate_anc_safe.push(safe);
            gi
        } else {
            NONE
        };
        if k != 0 {
            cops.push(Cop {
                k,
                t: q(o.q_target),
                c1: q(o.q_control1),
                c2: q(o.q_control2),
                cb: b(o.c_condition),
                tb: b(o.c_target),
                g,
            });
        }
    }

    Prep {
        cops,
        gates,
        gate_is_ccz,
        gate_anc_safe,
        nq,
        nb,
        regs,
        output_q_mask,
    }
}

#[inline(always)]
fn sm(s: &mut u64) -> u64 {
    *s = s.wrapping_add(0x9E37_79B9_7F4A_7C15);
    let mut z = *s;
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^ (z >> 31)
}

fn curve() -> crate::weierstrass_elliptic_curve::WeierstrassEllipticCurve {
    let hx = |h: &str| U256::from_str_radix(h, 16).unwrap();
    crate::weierstrass_elliptic_curve::WeierstrassEllipticCurve {
        modulus: hx("FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F"),
        a: U256::from(0u8),
        b: U256::from(7u8),
        gx: hx("79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798"),
        gy: hx("483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8"),
        order: hx("FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141"),
    }
}

fn load_inputs(p: &Prep, rng: &mut u64, qs: &mut [[u64; WB]], bs: &mut [[u64; WB]]) -> Vec<(U256, U256)> {
    for q in qs.iter_mut() {
        *q = [0u64; WB];
    }
    for b in bs.iter_mut() {
        *b = [0u64; WB];
    }
    let c = curve();
    let rnd = |s: &mut u64| U256::from_limbs([sm(s), sm(s), sm(s), sm(s)]);
    let mut t = c.mul(c.gx, c.gy, rnd(&mut *rng));
    let mut o = c.mul(c.gx, c.gy, rnd(&mut *rng));
    let st = c.mul(c.gx, c.gy, rnd(&mut *rng));
    let so = c.mul(c.gx, c.gy, rnd(&mut *rng));
    let mut exp = Vec::with_capacity(64 * WB);
    for shot in 0..64 * WB {
        t = c.add(t.0, t.1, st.0, st.1);
        o = c.add(o.0, o.1, so.0, so.1);
        exp.push(c.add(t.0, t.1, o.0, o.1));
        let (w, lane) = (shot / 64, shot % 64);
        for (r, v) in [t.0, t.1, o.0, o.1].into_iter().enumerate() {
            let limbs = v.as_limbs();
            for (i, &(isq, idx)) in p.regs[r].iter().enumerate().take(256) {
                if (limbs[i / 64] >> (i % 64)) & 1 == 1 {
                    if isq {
                        qs[idx as usize][w] |= 1 << lane;
                    } else {
                        bs[idx as usize][w] |= 1 << lane;
                    }
                }
            }
        }
    }
    exp
}

#[derive(Clone, Copy, Default)]
struct Tally {
    cls: u64,
    ph: u64,
    anc: u64,
    any: u64,
}

fn eval_end_masks(
    p: &Prep,
    qs: &[[u64; WB]],
    bs: &[[u64; WB]],
    exp: &[(U256, U256)],
    cls_bad: &mut [u64; WB],
    anc_bad: &mut [u64; WB],
) {
    *cls_bad = [0u64; WB];
    for (r, reg) in p.regs.iter().take(2).enumerate() {
        for (i, &(isq, idx)) in reg.iter().enumerate().take(256) {
            let got = if isq { &qs[idx as usize] } else { &bs[idx as usize] };
            for w in 0..WB {
                let mut want = 0u64;
                for lane in 0..64 {
                    let v = if r == 0 { exp[64 * w + lane].0 } else { exp[64 * w + lane].1 };
                    want |= (v.as_limbs()[i / 64] >> (i % 64) & 1) << lane;
                }
                cls_bad[w] |= got[w] ^ want;
            }
        }
    }
    *anc_bad = [0u64; WB];
    for qi in 0..p.nq {
        if !p.output_q_mask[qi] {
            for w in 0..WB {
                anc_bad[w] |= qs[qi][w];
            }
        }
    }
}

fn sim_fast(
    p: &Prep,
    mut rng: u64,
    qs: &mut [[u64; WB]],
    bs: &mut [[u64; WB]],
    exp: &[(U256, U256)],
    cls_bad_out: &mut [u64; WB],
) -> Tally {
    let mut base = [!0u64; WB];
    let mut stack: Vec<[u64; WB]> = Vec::with_capacity(16);
    let mut eff = [0u64; WB];
    let mut phase = [0u64; WB];
    for c in &p.cops {
        match c.k {
            10 => {
                stack.push(base);
                let bv = &bs[c.cb as usize];
                for w in 0..WB { base[w] &= bv[w]; }
                continue;
            }
            11 => {
                if let Some(v) = stack.pop() { base = v; }
                continue;
            }
            _ => {}
        }
        let (t, c1, c2) = (c.t as usize, c.c1 as usize, c.c2 as usize);
        if stack.is_empty() && c.cb == u32::MAX {
            match c.k {
                1 => { let x = &mut qs[t]; for w in 0..WB { x[w] = !x[w]; } }
                2 => { let a = qs[c1]; let x = &mut qs[t]; for w in 0..WB { x[w] ^= a[w]; } }
                3 => { let a = qs[c1]; let b = qs[c2]; let x = &mut qs[t]; for w in 0..WB { x[w] ^= a[w] & b[w]; } }
                12 => { let tv = &qs[t]; let a = &qs[c1]; let b = &qs[c2]; for w in 0..WB { phase[w] ^= tv[w] & a[w] & b[w]; } }
                4 => { qs.swap(c1, t); }
                5 | 6 => {
                    let x = &mut qs[t];
                    if c.k == 6 && c.tb != u32::MAX {
                        let bv = &mut bs[c.tb as usize];
                        for w in 0..WB { let r = sm(&mut rng); phase[w] ^= x[w] & r; x[w] = 0; bv[w] = r; }
                    } else {
                        for w in 0..WB { let r = sm(&mut rng); phase[w] ^= x[w] & r; x[w] = 0; }
                    }
                }
                7 => { let bv = &mut bs[c.tb as usize]; for w in 0..WB { bv[w] = !bv[w]; } }
                8 => { bs[c.tb as usize] = [0u64; WB]; }
                9 => { bs[c.tb as usize] = [!0u64; WB]; }
                13 => { let a = &qs[t]; for w in 0..WB { phase[w] ^= a[w]; } }
                14 => { let (a, b) = (&qs[t], &qs[c1]); for w in 0..WB { phase[w] ^= a[w] & b[w]; } }
                15 => { for w in 0..WB { phase[w] = !phase[w]; } }
                _ => {}
            }
            continue;
        }
        if c.cb != u32::MAX {
            let bv = &bs[c.cb as usize];
            for w in 0..WB { eff[w] = base[w] & bv[w]; }
        } else {
            eff = base;
        }
        match c.k {
            1 => { let x = &mut qs[t]; for w in 0..WB { x[w] ^= eff[w]; } }
            2 => { let a = qs[c1]; let x = &mut qs[t]; for w in 0..WB { x[w] ^= eff[w] & a[w]; } }
            3 => { let a = qs[c1]; let b = qs[c2]; let x = &mut qs[t]; for w in 0..WB { x[w] ^= eff[w] & a[w] & b[w]; } }
            12 => { let tv = qs[t]; let a = qs[c1]; let b = qs[c2]; for w in 0..WB { phase[w] ^= eff[w] & tv[w] & a[w] & b[w]; } }
            4 => {
                let a = qs[c1]; let b = qs[t];
                let (mut na, mut nb) = (a, b);
                for w in 0..WB { let m = eff[w] & (a[w] ^ b[w]); na[w] ^= m; nb[w] ^= m; }
                qs[c1] = na; qs[t] = nb;
            }
            5 | 6 => {
                let x = &mut qs[t];
                for w in 0..WB {
                    let r = sm(&mut rng);
                    phase[w] ^= x[w] & r & eff[w];
                    x[w] &= !eff[w];
                    if c.k == 6 && c.tb != u32::MAX {
                        let bv = &mut bs[c.tb as usize][w];
                        *bv = (*bv & !eff[w]) ^ (r & eff[w]);
                    }
                }
            }
            7 => { let bv = &mut bs[c.tb as usize]; for w in 0..WB { bv[w] ^= eff[w]; } }
            8 => { let bv = &mut bs[c.tb as usize]; for w in 0..WB { bv[w] &= !eff[w]; } }
            9 => { let bv = &mut bs[c.tb as usize]; for w in 0..WB { bv[w] |= eff[w]; } }
            13 => { let a = &qs[t]; for w in 0..WB { phase[w] ^= eff[w] & a[w]; } }
            14 => { let (a, b) = (&qs[t], &qs[c1]); for w in 0..WB { phase[w] ^= eff[w] & a[w] & b[w]; } }
            15 => { for w in 0..WB { phase[w] ^= eff[w]; } }
            _ => {}
        }
    }
    let mut anc_bad = [0u64; WB];
    eval_end_masks(p, qs, bs, exp, cls_bad_out, &mut anc_bad);
    let mut tl = Tally::default();
    for w in 0..WB {
        tl.cls += cls_bad_out[w].count_ones() as u64;
        tl.ph += phase[w].count_ones() as u64;
        tl.anc += anc_bad[w].count_ones() as u64;
        tl.any += (cls_bad_out[w] | phase[w] | anc_bad[w]).count_ones() as u64;
    }
    tl
}

fn run_s1_block(
    p: &Prep,
    block: u64,
    st: &mut [S1Stat],
    qs0: &mut [[u64; WB]],
    bs0: &mut [[u64; WB]],
    qs: &mut [[u64; WB]],
    bs: &mut [[u64; WB]],
) {
    let mut rng0 = SEED_BASE ^ block.wrapping_mul(0xD6E8_FEB8_6659_FD93);
    let exp = load_inputs(p, &mut rng0, qs0, bs0);

    qs.copy_from_slice(qs0);
    bs.copy_from_slice(bs0);
    let mut cls_bad = [0u64; WB];
    let _ = sim_fast(p, rng0, qs, bs, &exp, &mut cls_bad);
    let mut cls_ok_mask = [0u64; WB];
    for w in 0..WB { cls_ok_mask[w] = !cls_bad[w]; }

    qs.copy_from_slice(qs0);
    bs.copy_from_slice(bs0);
    let mut rng = rng0;
    let mut base = [!0u64; WB];
    let mut stack: Vec<[u64; WB]> = Vec::with_capacity(16);
    let mut eff = [0u64; WB];
    for c in &p.cops {
        match c.k {
            10 => {
                stack.push(base);
                let bv = &bs[c.cb as usize];
                for w in 0..WB { base[w] &= bv[w]; }
                continue;
            }
            11 => {
                if let Some(v) = stack.pop() { base = v; }
                continue;
            }
            _ => {}
        }
        if c.cb != u32::MAX {
            let bv = &bs[c.cb as usize];
            for w in 0..WB { eff[w] = base[w] & bv[w]; }
        } else {
            eff = base;
        }
        let (t, c1, c2) = (c.t as usize, c.c1 as usize, c.c2 as usize);
        match c.k {
            1 => { let x = &mut qs[t]; for w in 0..WB { x[w] ^= eff[w]; } }
            2 => { let a = qs[c1]; let x = &mut qs[t]; for w in 0..WB { x[w] ^= eff[w] & a[w]; } }
            3 => {
                let a = qs[c1]; let b = qs[c2]; let x = &mut qs[t];
                let (mut c00, mut c01, mut c10, mut c11) = (0u32, 0u32, 0u32, 0u32);
                for w in 0..WB {
                    let e = eff[w]; let aw = a[w]; let bw = b[w];
                    let m11 = e & aw & bw;
                    x[w] ^= m11;
                    let ec = e & cls_ok_mask[w];
                    c11 += (ec & aw & bw).count_ones();
                    c10 += (ec & aw & !bw).count_ones();
                    c01 += (ec & !aw & bw).count_ones();
                    c00 += (ec & !aw & !bw).count_ones();
                }
                let s = &mut st[c.g as usize];
                s.cls_ok[0] += c00; s.cls_ok[1] += c01; s.cls_ok[2] += c10; s.cls_ok[3] += c11;
            }
            12 => {
                let tv = qs[t]; let a = qs[c1]; let b = qs[c2];
                let mut cc = [0u32; 8];
                for w in 0..WB {
                    let ec = eff[w] & cls_ok_mask[w];
                    let tw = tv[w]; let aw = a[w]; let bw = b[w];
                    let e0 = ec & !tw; let e1 = ec & tw;
                    cc[0] += (e0 & !aw & !bw).count_ones();
                    cc[1] += (e0 & !aw & bw).count_ones();
                    cc[2] += (e0 & aw & !bw).count_ones();
                    cc[3] += (e0 & aw & bw).count_ones();
                    cc[4] += (e1 & !aw & !bw).count_ones();
                    cc[5] += (e1 & !aw & bw).count_ones();
                    cc[6] += (e1 & aw & !bw).count_ones();
                    cc[7] += (e1 & aw & bw).count_ones();
                }
                let s = &mut st[c.g as usize];
                for idx in 0..8 { s.cls_ok[idx] += cc[idx]; }
            }
            4 => {
                let a = qs[c1]; let b = qs[t];
                let (mut na, mut nb) = (a, b);
                for w in 0..WB { let m = eff[w] & (a[w] ^ b[w]); na[w] ^= m; nb[w] ^= m; }
                qs[c1] = na; qs[t] = nb;
            }
            5 | 6 => {
                let x = &mut qs[t];
                for w in 0..WB {
                    let r = sm(&mut rng);
                    x[w] &= !eff[w];
                    if c.k == 6 && c.tb != u32::MAX {
                        let bv = &mut bs[c.tb as usize][w];
                        *bv = (*bv & !eff[w]) ^ (r & eff[w]);
                    }
                }
            }
            7 => { let bv = &mut bs[c.tb as usize]; for w in 0..WB { bv[w] ^= eff[w]; } }
            8 => { let bv = &mut bs[c.tb as usize]; for w in 0..WB { bv[w] &= !eff[w]; } }
            9 => { let bv = &mut bs[c.tb as usize]; for w in 0..WB { bv[w] |= eff[w]; } }
            _ => {}
        }
    }
}

fn run_s2_single_pass_block(
    p: &Prep,
    block: u64,
    gate_to_cand: &[u32],
    gate_cand_range: &[(u32, u8)],
    cands: &[CandDef],
    st: &mut [CandStat],
    qs: &mut [[u64; WB]],
    bs: &mut [[u64; WB]],
    events: &mut Vec<(u32, u8, u64)>,
) -> Tally {
    let mut rng = SEED_BASE ^ block.wrapping_mul(0xD6E8_FEB8_6659_FD93);
    let exp = load_inputs(p, &mut rng, qs, bs);

    events.clear();
    let mut base = [!0u64; WB];
    let mut stack: Vec<[u64; WB]> = Vec::with_capacity(16);
    let mut eff = [0u64; WB];
    let mut phase = [0u64; WB];

    for c in &p.cops {
        match c.k {
            10 => {
                stack.push(base);
                let bv = &bs[c.cb as usize];
                for w in 0..WB { base[w] &= bv[w]; }
                continue;
            }
            11 => {
                if let Some(v) = stack.pop() { base = v; }
                continue;
            }
            _ => {}
        }
        let (t, c1, c2) = (c.t as usize, c.c1 as usize, c.c2 as usize);
        if stack.is_empty() && c.cb == u32::MAX {
            match c.k {
                1 => { let x = &mut qs[t]; for w in 0..WB { x[w] = !x[w]; } }
                2 => { let a = qs[c1]; let x = &mut qs[t]; for w in 0..WB { x[w] ^= a[w]; } }
                3 => {
                    let a = qs[c1]; let b = qs[c2]; let x = &mut qs[t];
                    let gi = c.g as usize;
                    if gate_to_cand[gi] == NONE {
                        for w in 0..WB { x[w] ^= a[w] & b[w]; }
                    } else {
                        let (start, cnt) = gate_cand_range[gi];
                        let (mut o1, mut o2) = (0u64, 0u64);
                        if cnt == 1 {
                            let ci = start as usize;
                            let opt = cands[ci].opt;
                            for w in 0..WB {
                                let aw = a[w]; let bw = b[w];
                                x[w] ^= aw & bw;
                                o1 += aw.count_ones() as u64;
                                o2 += bw.count_ones() as u64;
                                let m = match opt {
                                    0 => aw & bw,
                                    1 => aw & !bw,
                                    2 => !aw & bw,
                                    _ => !aw & !bw,
                                };
                                if m != 0 { events.push((start, w as u8, m)); }
                            }
                            st[ci].exec += (64 * WB) as u64;
                            st[ci].c1_one += o1;
                            st[ci].c2_one += o2;
                        } else {
                            for w in 0..WB {
                                let aw = a[w]; let bw = b[w];
                                x[w] ^= aw & bw;
                                o1 += aw.count_ones() as u64;
                                o2 += bw.count_ones() as u64;
                                for k in 0..cnt {
                                    let ci = (start + k as u32) as usize;
                                    let m = match cands[ci].opt {
                                        0 => aw & bw,
                                        1 => aw & !bw,
                                        2 => !aw & bw,
                                        _ => !aw & !bw,
                                    };
                                    if m != 0 { events.push((start + k as u32, w as u8, m)); }
                                }
                            }
                            for k in 0..cnt {
                                let ci = (start + k as u32) as usize;
                                st[ci].exec += (64 * WB) as u64;
                                st[ci].c1_one += o1;
                                st[ci].c2_one += o2;
                            }
                        }
                    }
                }
                12 => {
                    let tv = qs[t]; let a = qs[c1]; let b = qs[c2];
                    let gi = c.g as usize;
                    for w in 0..WB { phase[w] ^= tv[w] & a[w] & b[w]; }
                    if gate_to_cand[gi] != NONE {
                        let (start, cnt) = gate_cand_range[gi];
                        for w in 0..WB {
                            let tw = tv[w]; let aw = a[w]; let bw = b[w];
                            for k in 0..cnt {
                                let ci = (start + k as u32) as usize;
                                let m = match cands[ci].opt {
                                    0 => tw & aw & bw,
                                    1 => tw & aw & !bw,
                                    2 => tw & !aw & bw,
                                    3 => !tw & aw & bw,
                                    4 => tw & !aw & !bw,
                                    5 => !tw & aw & !bw,
                                    6 => !tw & !aw & bw,
                                    _ => !tw & !aw & !bw,
                                };
                                if m != 0 { events.push((start + k as u32, w as u8, m)); }
                            }
                        }
                        for k in 0..cnt { st[(start + k as u32) as usize].exec += (64 * WB) as u64; }
                    }
                }
                4 => { qs.swap(c1, t); }
                5 | 6 => {
                    let x = &mut qs[t];
                    if c.k == 6 && c.tb != u32::MAX {
                        let bv = &mut bs[c.tb as usize];
                        for w in 0..WB { let r = sm(&mut rng); phase[w] ^= x[w] & r; x[w] = 0; bv[w] = r; }
                    } else {
                        for w in 0..WB { let r = sm(&mut rng); phase[w] ^= x[w] & r; x[w] = 0; }
                    }
                }
                7 => { let bv = &mut bs[c.tb as usize]; for w in 0..WB { bv[w] = !bv[w]; } }
                8 => { bs[c.tb as usize] = [0u64; WB]; }
                9 => { bs[c.tb as usize] = [!0u64; WB]; }
                13 => { let a = &qs[t]; for w in 0..WB { phase[w] ^= a[w]; } }
                14 => { let (a, b) = (&qs[t], &qs[c1]); for w in 0..WB { phase[w] ^= a[w] & b[w]; } }
                15 => { for w in 0..WB { phase[w] = !phase[w]; } }
                _ => {}
            }
            continue;
        }
        if c.cb != u32::MAX {
            let bv = &bs[c.cb as usize];
            for w in 0..WB { eff[w] = base[w] & bv[w]; }
        } else {
            eff = base;
        }
        match c.k {
            1 => { let x = &mut qs[t]; for w in 0..WB { x[w] ^= eff[w]; } }
            2 => { let a = qs[c1]; let x = &mut qs[t]; for w in 0..WB { x[w] ^= eff[w] & a[w]; } }
            3 => {
                let a = qs[c1]; let b = qs[c2]; let x = &mut qs[t];
                let gi = c.g as usize;
                if gate_to_cand[gi] == NONE {
                    for w in 0..WB { x[w] ^= eff[w] & a[w] & b[w]; }
                } else {
                    let (start, cnt) = gate_cand_range[gi];
                    let (mut ex, mut o1, mut o2) = (0u64, 0u64, 0u64);
                    if cnt == 1 {
                        let ci = start as usize;
                        let opt = cands[ci].opt;
                        for w in 0..WB {
                            let e = eff[w]; let aw = a[w]; let bw = b[w];
                            x[w] ^= e & aw & bw;
                            ex += e.count_ones() as u64;
                            o1 += (e & aw).count_ones() as u64;
                            o2 += (e & bw).count_ones() as u64;
                            let m = match opt {
                                0 => e & aw & bw,
                                1 => e & aw & !bw,
                                2 => e & !aw & bw,
                                _ => e & !aw & !bw,
                            };
                            if m != 0 { events.push((start, w as u8, m)); }
                        }
                        st[ci].exec += ex;
                        st[ci].c1_one += o1;
                        st[ci].c2_one += o2;
                    } else {
                        for w in 0..WB {
                            let e = eff[w]; let aw = a[w]; let bw = b[w];
                            x[w] ^= e & aw & bw;
                            ex += e.count_ones() as u64;
                            o1 += (e & aw).count_ones() as u64;
                            o2 += (e & bw).count_ones() as u64;
                            for k in 0..cnt {
                                let ci = (start + k as u32) as usize;
                                let m = match cands[ci].opt {
                                    0 => e & aw & bw,
                                    1 => e & aw & !bw,
                                    2 => e & !aw & bw,
                                    _ => e & !aw & !bw,
                                };
                                if m != 0 { events.push((start + k as u32, w as u8, m)); }
                            }
                        }
                        for k in 0..cnt {
                            let ci = (start + k as u32) as usize;
                            st[ci].exec += ex;
                            st[ci].c1_one += o1;
                            st[ci].c2_one += o2;
                        }
                    }
                }
            }
            12 => {
                let tv = qs[t]; let a = qs[c1]; let b = qs[c2];
                let gi = c.g as usize;
                for w in 0..WB { phase[w] ^= eff[w] & tv[w] & a[w] & b[w]; }
                if gate_to_cand[gi] != NONE {
                    let (start, cnt) = gate_cand_range[gi];
                    let mut ex = 0u64;
                    for w in 0..WB {
                        let e = eff[w]; let tw = tv[w]; let aw = a[w]; let bw = b[w];
                        ex += e.count_ones() as u64;
                        for k in 0..cnt {
                            let ci = (start + k as u32) as usize;
                            let m = match cands[ci].opt {
                                0 => e & tw & aw & bw,
                                1 => e & tw & aw & !bw,
                                2 => e & tw & !aw & bw,
                                3 => e & !tw & aw & bw,
                                4 => e & tw & !aw & !bw,
                                5 => e & !tw & aw & !bw,
                                6 => e & !tw & !aw & bw,
                                _ => e & !tw & !aw & !bw,
                            };
                            if m != 0 { events.push((start + k as u32, w as u8, m)); }
                        }
                    }
                    for k in 0..cnt { st[(start + k as u32) as usize].exec += ex; }
                }
            }
            4 => {
                let a = qs[c1]; let b = qs[t];
                let (mut na, mut nb) = (a, b);
                for w in 0..WB { let m = eff[w] & (a[w] ^ b[w]); na[w] ^= m; nb[w] ^= m; }
                qs[c1] = na; qs[t] = nb;
            }
            5 | 6 => {
                let x = &mut qs[t];
                for w in 0..WB {
                    let r = sm(&mut rng);
                    phase[w] ^= x[w] & r & eff[w];
                    x[w] &= !eff[w];
                    if c.k == 6 && c.tb != u32::MAX {
                        let bv = &mut bs[c.tb as usize][w];
                        *bv = (*bv & !eff[w]) ^ (r & eff[w]);
                    }
                }
            }
            7 => { let bv = &mut bs[c.tb as usize]; for w in 0..WB { bv[w] ^= eff[w]; } }
            8 => { let bv = &mut bs[c.tb as usize]; for w in 0..WB { bv[w] &= !eff[w]; } }
            9 => { let bv = &mut bs[c.tb as usize]; for w in 0..WB { bv[w] |= eff[w]; } }
            13 => { let a = &qs[t]; for w in 0..WB { phase[w] ^= eff[w] & a[w]; } }
            14 => { let (a, b) = (&qs[t], &qs[c1]); for w in 0..WB { phase[w] ^= eff[w] & a[w] & b[w]; } }
            15 => { for w in 0..WB { phase[w] ^= eff[w]; } }
            _ => {}
        }
    }

    let mut cls_bad = [0u64; WB];
    let mut anc_bad = [0u64; WB];
    eval_end_masks(p, qs, bs, &exp, &mut cls_bad, &mut anc_bad);

    let mut cls_ok_mask = [0u64; WB];
    let mut tl = Tally::default();
    for w in 0..WB {
        cls_ok_mask[w] = !cls_bad[w];
        tl.cls += cls_bad[w].count_ones() as u64;
        tl.ph += phase[w].count_ones() as u64;
        tl.anc += anc_bad[w].count_ones() as u64;
        tl.any += (cls_bad[w] | phase[w] | anc_bad[w]).count_ones() as u64;
    }

    for &(ci_u32, w_u8, m) in events.iter() {
        let w = w_u8 as usize;
        let s = &mut st[ci_u32 as usize];
        let mc = m & cls_ok_mask[w];
        let nt = m.count_ones();
        let nc = mc.count_ones();
        s.err_tot += nt;
        s.err_cls_ok += nc;
        if nc > 0 && s.cls_ok_shots.len() < MAX_RECORDED_SHOTS {
            let mut mm = mc;
            while mm != 0 && s.cls_ok_shots.len() < MAX_RECORDED_SHOTS {
                let lane = mm.trailing_zeros() as u64;
                mm &= mm - 1;
                s.cls_ok_shots.push((block << 12) | ((w as u64) << 6) | lane);
            }
        }
    }

    tl
}

#[inline(always)]
fn err_of_opt(is_ccz: bool, c: &[u32; 8], opt: u8) -> u32 {
    if !is_ccz {
        match opt {
            0 => c[3],
            1 => c[2],
            2 => c[1],
            3 => c[0],
            _ => u32::MAX,
        }
    } else {
        match opt {
            0 => c[7],
            1 => c[6],
            2 => c[5],
            3 => c[3],
            4 => c[4],
            5 => c[2],
            6 => c[1],
            7 => c[0],
            _ => u32::MAX,
        }
    }
}

fn emit_replacement(o: &Op, opt: u8, out: &mut Vec<Op>) {
    let mk_q = |kind: K, t: QubitId, c1: QubitId| -> Op {
        Op {
            kind,
            q_control2: NO_QUBIT,
            q_control1: c1,
            q_target: t,
            c_target: NO_BIT,
            c_condition: o.c_condition,
            r_target: NO_REG,
        }
    };
    if o.kind == K::CCX {
        match opt {
            0 => {}
            1 => out.push(mk_q(K::CX, o.q_target, o.q_control1)),
            2 => out.push(mk_q(K::CX, o.q_target, o.q_control2)),
            3 => {
                out.push(mk_q(K::CX, o.q_target, o.q_control1));
                out.push(mk_q(K::CX, o.q_target, o.q_control2));
                out.push(mk_q(K::X, o.q_target, NO_QUBIT));
            }
            _ => out.push(*o),
        }
    } else if o.kind == K::CCZ {
        let (a, b, c) = (o.q_target, o.q_control1, o.q_control2);
        match opt {
            0 => {}
            1 => out.push(mk_q(K::CZ, a, b)),
            2 => out.push(mk_q(K::CZ, a, c)),
            3 => out.push(mk_q(K::CZ, b, c)),
            4 => {
                out.push(mk_q(K::Z, a, NO_QUBIT));
                out.push(mk_q(K::CZ, a, b));
                out.push(mk_q(K::CZ, a, c));
            }
            5 => {
                out.push(mk_q(K::Z, b, NO_QUBIT));
                out.push(mk_q(K::CZ, a, b));
                out.push(mk_q(K::CZ, b, c));
            }
            6 => {
                out.push(mk_q(K::Z, c, NO_QUBIT));
                out.push(mk_q(K::CZ, a, c));
                out.push(mk_q(K::CZ, b, c));
            }
            7 => {
                out.push(mk_q(K::Neg, NO_QUBIT, NO_QUBIT));
                out.push(mk_q(K::Z, a, NO_QUBIT));
                out.push(mk_q(K::Z, b, NO_QUBIT));
                out.push(mk_q(K::Z, c, NO_QUBIT));
                out.push(mk_q(K::CZ, a, b));
                out.push(mk_q(K::CZ, a, c));
                out.push(mk_q(K::CZ, b, c));
            }
            _ => out.push(*o),
        }
    } else {
        out.push(*o);
    }
}

fn verify_stream(p: &Prep, first: usize, n: usize, threads: usize) -> Tally {
    let next = AtomicUsize::new(0);
    let per: Vec<Tally> = std::thread::scope(|sc| {
        let hs: Vec<_> = (0..threads.min(n).max(1))
            .map(|_| {
                let next_ref = &next;
                sc.spawn(move || {
                    let mut qs = vec![[0u64; WB]; p.nq + 1];
                    let mut bs = vec![[0u64; WB]; p.nb.max(1)];
                    let mut cls_bad = [0u64; WB];
                    let mut acc = Tally::default();
                    loop {
                        let b = next_ref.fetch_add(1, Ordering::Relaxed);
                        if b >= n { break; }
                        let mut rng = SEED_BASE
                            ^ ((first + b) as u64).wrapping_mul(0xD6E8_FEB8_6659_FD93);
                        let exp = load_inputs(p, &mut rng, &mut qs, &mut bs);
                        let tl = sim_fast(p, rng, &mut qs, &mut bs, &exp, &mut cls_bad);
                        acc.cls += tl.cls;
                        acc.ph += tl.ph;
                        acc.anc += tl.anc;
                        acc.any += tl.any;
                    }
                    acc
                })
            })
            .collect();
        hs.into_iter().map(|h| h.join().unwrap()).collect()
    });
    let mut tot = Tally::default();
    for x in per {
        tot.cls += x.cls;
        tot.ph += x.ph;
        tot.anc += x.anc;
        tot.any += x.any;
    }
    tot
}

/// Runs the two-stage 33.55M-shot `cls_ok`-masked correlated-cluster census (v3) and cuts all qualifying gates.
pub(super) fn cut(ops: Vec<Op>) -> Vec<Op> {
    let t0 = std::time::Instant::now();
    let p = prep(&ops);
    if p.regs.len() < 4 || p.gates.is_empty() {
        return ops;
    }
    let ng = p.gates.len();
    let threads = std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(1)
        .min(32)
        .min(BLOCKS);

    // Stage 1: full-gate prefilter on S1_BLOCKS
    let next1 = AtomicUsize::new(0);
    let parts1: Vec<Vec<S1Stat>> = std::thread::scope(|sc| {
        let hs: Vec<_> = (0..threads.min(S1_BLOCKS).max(1))
            .map(|_| {
                let next_ref = &next1;
                let p_ref = &p;
                sc.spawn(move || {
                    let mut st = vec![S1Stat::default(); ng];
                    let mut qs0 = vec![[0u64; WB]; p_ref.nq + 1];
                    let mut bs0 = vec![[0u64; WB]; p_ref.nb.max(1)];
                    let mut qs = vec![[0u64; WB]; p_ref.nq + 1];
                    let mut bs = vec![[0u64; WB]; p_ref.nb.max(1)];
                    loop {
                        let b = next_ref.fetch_add(1, Ordering::Relaxed);
                        if b >= S1_BLOCKS { break; }
                        run_s1_block(p_ref, b as u64, &mut st, &mut qs0, &mut bs0, &mut qs, &mut bs);
                    }
                    st
                })
            })
            .collect();
        hs.into_iter().map(|h| h.join().unwrap()).collect()
    });
    let mut s1 = vec![S1Stat::default(); ng];
    for part in parts1 {
        for (a, b) in s1.iter_mut().zip(&part) {
            a.add_assign(b);
        }
    }
    let s1_secs = t0.elapsed().as_secs_f64();

    // Retain all anc_safe candidate (gate, opt) entries with Stage-1 err_cls_ok <= MAX_S1_ERR (plus all CCZs)
    let mut cands: Vec<CandDef> = Vec::new();
    let mut gate_to_cand = vec![NONE; ng];
    let mut gate_cand_range = vec![(0u32, 0u8); ng];
    let mut n_cand_gates = 0usize;
    for g in 0..ng {
        if !p.gate_anc_safe[g] {
            continue;
        }
        let is_ccz = p.gate_is_ccz[g];
        let n_opt = if is_ccz { 8u8 } else { 4u8 };
        let start = cands.len() as u32;
        let mut cnt = 0u8;
        for opt in 0..n_opt {
            if is_ccz || err_of_opt(is_ccz, &s1[g].cls_ok, opt) <= MAX_S1_ERR {
                cands.push(CandDef {
                    gate_idx: g as u32,
                    op_idx: p.gates[g],
                    is_ccz,
                    opt,
                });
                cnt += 1;
            }
        }
        if cnt > 0 {
            gate_to_cand[g] = start;
            gate_cand_range[g] = (start, cnt);
            n_cand_gates += 1;
        }
    }
    drop(s1);

    // Stage 2: fast single-pass 33.55M-shot rare-event census
    let nc = cands.len();
    eprintln!(
        "[census/s1] nq={} ng={} n_cand_gates={} nc={} threads={} s1_secs={:.2}",
        p.nq, ng, n_cand_gates, nc, threads, s1_secs
    );
    assert!(
        nc <= 300_000,
        "census/s1: nc={} unexpectedly huge (stream likely corrupted before census!)",
        nc
    );
    let next2 = AtomicUsize::new(0);
    let parts2: Vec<(Vec<CandStat>, Tally)> = std::thread::scope(|sc| {
        let hs: Vec<_> = (0..threads)
            .map(|_| {
                let next_ref = &next2;
                let p_ref = &p;
                let g2c = &gate_to_cand;
                let gcr = &gate_cand_range;
                let cdef = &cands;
                sc.spawn(move || {
                    let mut st = vec![CandStat::default(); nc];
                    let mut qs = vec![[0u64; WB]; p_ref.nq + 1];
                    let mut bs = vec![[0u64; WB]; p_ref.nb.max(1)];
                    let mut events = Vec::with_capacity(1024);
                    let mut acc = Tally::default();
                    loop {
                        let b = next_ref.fetch_add(1, Ordering::Relaxed);
                        if b >= BLOCKS { break; }
                        let tl = run_s2_single_pass_block(
                            p_ref, b as u64, g2c, gcr, cdef, &mut st, &mut qs, &mut bs, &mut events,
                        );
                        acc.cls += tl.cls;
                        acc.ph += tl.ph;
                        acc.anc += tl.anc;
                        acc.any += tl.any;
                    }
                    (st, acc)
                })
            })
            .collect();
        hs.into_iter().map(|h| h.join().unwrap()).collect()
    });

    let mut full = vec![CandStat::default(); nc];
    let mut base = Tally::default();
    for (st, tl) in parts2 {
        for (a, b) in full.iter_mut().zip(&st) {
            a.merge(b);
        }
        base.cls += tl.cls;
        base.ph += tl.ph;
        base.anc += tl.anc;
        base.any += tl.any;
    }
    let shots = (64 * WB * BLOCKS) as f64;
    let scale = EVAL_SHOTS / shots;
    let s2_secs = t0.elapsed().as_secs_f64();

    // Select best option per candidate gate
    struct GateRec {
        op_idx: usize,
        is_ccz: bool,
        opt: u8,
        save_t: f64,
        err_cls_ok: u32,
        err_cls_fail: u32,
        cls_shots: Vec<u64>,
    }

    let mut k0_recs: Vec<GateRec> = Vec::new();
    let mut pool_recs: Vec<GateRec> = Vec::new();
    let mut hist_cls = [0usize; 5];

    for g in 0..ng {
        if gate_to_cand[g] == NONE {
            continue;
        }
        let (start, cnt) = gate_cand_range[g];
        let mut best_ci = start as usize;
        let mut best_key = (u32::MAX, f64::INFINITY, u32::MAX);
        for k in 0..cnt {
            let ci = (start + k as u32) as usize;
            let s = &full[ci];
            if s.exec == 0 {
                continue;
            }
            let opt = cands[ci].opt;
            let ex = s.exec as f64 + 2.0;
            let c1_1 = s.c1_one as f64 + 1.0;
            let c2_1 = s.c2_one as f64 + 1.0;
            let c1_0 = s.exec.saturating_sub(s.c1_one) as f64 + 1.0;
            let c2_0 = s.exec.saturating_sub(s.c2_one) as f64 + 1.0;
            let ind = if cands[ci].is_ccz {
                s.err_cls_ok as f64 / shots
            } else {
                let raw = match opt {
                    0 => c1_1 * c2_1 / ex,
                    1 => c1_1 * c2_0 / ex,
                    2 => c1_0 * c2_1 / ex,
                    _ => c1_0 * c2_0 / ex,
                };
                raw / shots
            };
            let key = (s.err_cls_ok, ind, s.err_tot);
            if key.0 < best_key.0
                || (key.0 == best_key.0 && (key.1 < best_key.1 || (key.1 == best_key.1 && key.2 < best_key.2)))
            {
                best_key = key;
                best_ci = ci;
            }
        }
        let cd = cands[best_ci];
        let s = &mut full[best_ci];
        if s.exec == 0 {
            continue;
        }
        hist_cls[(s.err_cls_ok as usize).min(4)] += 1;
        let save_t = s.exec as f64 / shots;
        let err_cls_fail = s.err_tot.saturating_sub(s.err_cls_ok);
        if s.err_cls_ok == 0 {
            k0_recs.push(GateRec {
                op_idx: cd.op_idx as usize,
                is_ccz: cd.is_ccz,
                opt: cd.opt,
                save_t,
                err_cls_ok: 0,
                err_cls_fail,
                cls_shots: Vec::new(),
            });
        } else if s.err_cls_ok <= MAX_K && s.cls_ok_shots.len() == s.err_cls_ok as usize {
            let mut cs = std::mem::take(&mut s.cls_ok_shots);
            cs.sort_unstable();
            cs.dedup();
            if cs.len() == s.err_cls_ok as usize {
                pool_recs.push(GateRec {
                    op_idx: cd.op_idx as usize,
                    is_ccz: cd.is_ccz,
                    opt: cd.opt,
                    save_t,
                    err_cls_ok: s.err_cls_ok,
                    err_cls_fail,
                    cls_shots: cs,
                });
            }
        }
    }
    drop(full);
    let odc_cands: Vec<(usize, u8, &[u64])> = pool_recs
        .iter()
        .filter(|r| !r.is_ccz && !r.cls_shots.is_empty())
        .map(|r| (r.op_idx, r.opt, r.cls_shots.as_slice()))
        .collect();
    let odc_cls0 = probe_odc_cls0(&p, ops.len(), &odc_cands);
    drop(odc_cands);
    drop(p);

    // Deterministic grouping of pool gates by exact (failing cls_ok shot set, is_cls0_odc)
    let mut by_sig: BTreeMap<(Vec<u64>, bool), Vec<usize>> = BTreeMap::new();
    for (idx, r) in pool_recs.iter().enumerate() {
        let is_c0 = ODC_W < 0.999 && odc_cls0.contains(&(r.op_idx, r.opt));
        by_sig.entry((r.cls_shots.clone(), is_c0)).or_default().push(idx);
    }

    struct ClusterItem {
        sig: Vec<u64>,
        flip_p: f64,
        indices: Vec<usize>,
        save_t: f64,
        reg_pen: f64,
        avg_fr: f64,
        first_op: usize,
        alive: bool,
    }

    let mut items: Vec<ClusterItem> = by_sig
        .into_iter()
        .map(|((sig, is_c0), indices)| {
            let flip_p = if is_c0 { ODC_W } else { 1.0 };
            let save_t: f64 = indices.iter().map(|&i| pool_recs[i].save_t).sum();
            let mut reg_pen = 0.0f64;
            let mut fr_sum = 0.0f64;
            let mut first_op = usize::MAX;
            for &i in &indices {
                let r = &pool_recs[i];
                let fr = ((r.err_cls_fail as f64) / (r.err_cls_ok.max(1) as f64)).min(20.0);
                fr_sum += fr;
                reg_pen += ALPHA * (r.err_cls_ok as f64) / (1.0 + FR_BONUS * fr);
                first_op = first_op.min(r.op_idx);
            }
            let avg_fr = fr_sum / (indices.len() as f64);
            ClusterItem {
                sig,
                flip_p,
                indices,
                save_t,
                reg_pen: reg_pen * flip_p,
                avg_fr,
                first_op,
                alive: true,
            }
        })
        .collect();

    // Greedy regularized correlated-cluster set-cover with deterministic tie-breaking
    let mut surv: HashMap<u64, f64> = HashMap::new();
    let mut edit: HashMap<usize, u8> = HashMap::new();
    let mut opt_counts = [0usize; 4];
    let mut ccz_cuts = 0usize;
    let mut cut_t = 0.0f64;
    let k0_cuts = k0_recs.len();
    for r in &k0_recs {
        edit.insert(r.op_idx, r.opt);
        cut_t += r.save_t;
        if r.is_ccz {
            ccz_cuts += 1;
        } else if (r.opt as usize) < 4 {
            opt_counts[r.opt as usize] += 1;
        }
    }

    let mut sc_cuts = 0usize;
    let mut sc_clusters = 0usize;
    loop {
        let mut best_i: Option<usize> = None;
        let mut best_tpl = -1.0f64;
        let mut best_op = usize::MAX;
        for (i, it) in items.iter().enumerate() {
            if !it.alive {
                continue;
            }
            let raw_new: f64 = it.sig.iter().map(|s| surv.get(s).copied().unwrap_or(1.0)).sum();
            let new_s = raw_new * it.flip_p;
            let eff_new = if FR_BONUS > 0.0 && new_s > 1e-12 {
                new_s / (1.0 + 0.05 * FR_BONUS * it.avg_fr)
            } else {
                new_s
            };
            let denom = (eff_new + it.reg_pen) * scale;
            let tpl = if denom <= 1e-12 {
                1e12 + it.save_t
            } else {
                it.save_t / denom
            };
            if tpl > best_tpl || (tpl == best_tpl && it.first_op < best_op) {
                best_tpl = tpl;
                best_i = Some(i);
                best_op = it.first_op;
            }
        }
        let Some(bi) = best_i else { break };
        if best_tpl < MIN_TPL {
            break;
        }
        items[bi].alive = false;
        sc_clusters += 1;
        let fp = items[bi].flip_p;
        for &s in &items[bi].sig {
            let e = surv.entry(s).or_insert(1.0);
            *e *= 1.0 - fp;
        }
        for &ri in &items[bi].indices {
            let r = &pool_recs[ri];
            edit.insert(r.op_idx, r.opt);
            cut_t += r.save_t;
            sc_cuts += 1;
            if r.is_ccz {
                ccz_cuts += 1;
            } else if (r.opt as usize) < 4 {
                opt_counts[r.opt as usize] += 1;
            }
        }
    }

    let mut out = Vec::with_capacity(ops.len() + edit.len() * 2);
    for (i, o) in ops.into_iter().enumerate() {
        if let Some(&opt) = edit.get(&i) {
            emit_replacement(&o, opt, &mut out);
        } else {
            out.push(o);
        }
    }

    // Fresh unseen mutated-stream verification on VBLOCKS
    let p_out = prep(&out);
    let v = verify_stream(&p_out, BLOCKS, VBLOCKS, threads);
    let vscale = EVAL_SHOTS / ((64 * WB * VBLOCKS) as f64);
    eprintln!(
        "HEO_PHASE r1_census_v3 shots={} threads={} s1_secs={:.1} s2_secs={:.1} gates={} cand_gates={} base_cls={:.2} base_ph={:.2} base_anc={} base_any={:.2} k0={} k1={} k2={} k3={} k4p={} cut={} (k0_cut={} sc_cut={} sc_clust={}) opts={:?} ccz_cuts={} cut_t={:.1} check_cls={:.2} check_ph={:.2} check_anc={} check_any={:.2} total_secs={:.1}",
        shots as u64,
        threads,
        s1_secs,
        s2_secs - s1_secs,
        ng,
        n_cand_gates,
        base.cls as f64 * scale,
        base.ph as f64 * scale,
        base.anc,
        base.any as f64 * scale,
        hist_cls[0],
        hist_cls[1],
        hist_cls[2],
        hist_cls[3],
        hist_cls[4],
        edit.len(),
        k0_cuts,
        sc_cuts,
        sc_clusters,
        opt_counts,
        ccz_cuts,
        cut_t,
        v.cls as f64 * vscale,
        v.ph as f64 * vscale,
        v.anc,
        v.any as f64 * vscale,
        t0.elapsed().as_secs_f64()
    );
    out
}
