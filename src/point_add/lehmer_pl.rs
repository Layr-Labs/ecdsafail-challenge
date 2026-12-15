//! Macro-Block Payload Carrier for Self-Dual Bounded-Overshoot Lehmer 3-of-4 Euclid Inversion:
//!   F_pl = H_pl^{-1} o SWITCH_pl o H_pl : (x, dy) -> (+-1/x, +-dy/x mod p)
//!
//! Payload register `p_reg[0..259]` layout at every column boundary (holding `(d_{j-1}, L_{j-1})`):
//!   - `d_{j-1}` in `p_reg[0 .. 257 - bl(t_j))` (LSB-first, `0 <= d_{j-1} < r_{j-1}`)
//!   - `|L_{j-1}|` reversed from `p_reg[257]` downwards: bit `k` at `p_reg[257 - k]` (`0 <= k < bl(t_j)`)
//!   - `l_sign = p_reg[258]` (`0` if `L >= 0`, `1` if `L < 0`; canonical `|L| == 0 => l_sign == 0`)
//! Since `r_{j-1} * t_j < p < 2^{256}`, `bl(r_{j-1}) + bl(t_j) <= 257` unconditionally, leaving at
//! least one guaranteed zero gap qubit `p_reg[257 - bl(t_j)]` between `d_{j-1}` and `|L_{j-1}|`!

#![allow(dead_code)]

use super::arith::cswap_regs;
use super::builder::B;
use super::lehmer_inv::{
    add_const_u64, add_prod_signed, add_uncontrolled_tail, barrel_rot, cadd_fast,
    check_t_next0_fits_inplace, clz_probe, compute_c_from_bd, csub_fast, div_odd_small_exact,
    div_rem_fixed, div_rem_inv, div_rem_nr, div_rem_nr_inv, div_rem_nr_inv_with_pad,
    div_rem_nr_with_pad, erase_q_via_lincomb, ge_probe, map_cp_fast_g,
    map_cp_fast_one_g, mul_odd_small_exact, neg_mod2k, nz_probe, step0_predict_q0,
    step0_predict_q0_fused, substep11_predict_only_256, top_prod_acc, top_prod_acc_signed,
    v2_probe_g, ColSpec,
};
use super::mask::{ge_const, mcx_dirty};
use crate::circuit::QubitId;

use std::sync::atomic::{AtomicUsize, Ordering};

/// Target peak qubit cap for adaptive clean `andc`/`anc` pool sizing.
pub const LEHMER_Q_CAP: usize = 720;

static ACTIVE_Q_CAP: AtomicUsize = AtomicUsize::new(0);

pub fn set_lehmer_q_cap(cap: usize) -> usize {
    ACTIVE_Q_CAP.swap(cap, Ordering::Relaxed)
}

#[inline]
pub fn lehmer_q_cap() -> usize {
    let cur = ACTIVE_Q_CAP.load(Ordering::Relaxed);
    if cur != 0 {
        return cur;
    }
    let val = std::env::var("LEHMER_Q_CAP")
        .or_else(|_| std::env::var("LEHMER_CAP"))
        .ok()
        .and_then(|s| s.trim().parse::<usize>().ok())
        .filter(|&v| v >= 675)
        .unwrap_or(LEHMER_Q_CAP);
    ACTIVE_Q_CAP.store(val, Ordering::Relaxed);
    val
}

/// Parameterized midpoint switch spec (combined `y_hi_len` replaces disjoint `y_pad + y_v2`!).
#[derive(Clone, Copy, Debug)]
pub struct SwitchSpec {
    pub q0_bits: usize,
    pub y_hi_len: usize, // combined y_pad + v2 pad; MUST be >= q0_bits
    pub emax: usize,     // <= y_hi_len.min(31)
    pub w_ck: usize,
    pub guard_ck: usize,
    pub tail: usize,
}

/// Step 0 quotient computation mode per column.
#[derive(Clone, Copy, Debug)]
pub enum Step0Mode {
    /// Standard top-word predictor (zero-overhead fused NR when cap allows, else restoring fallback) with word width `w0`.
    Predict(usize),
    /// Exact combined-`y_hi` `step0_exact_q0_combined` with `(k_ex, emax_ex, tail)`.
    Exact(usize, usize, usize),
    /// Ultra-low-Q `B=1` binary search via single `acc_w`-bit `top_prod_acc_signed` (-22 Q vs Predict/Exact!).
    BSearch(usize),
}

/// Full Lehmer point-addition configuration (clean, replayable preset).
#[derive(Clone, Debug)]
pub struct LehmerCfg {
    pub name: String,
    pub cap: usize,
    pub pl_sched: Vec<ColSpec>,
    pub inv_sched: Vec<ColSpec>,
    pub pl_s0: Vec<Step0Mode>,
    pub inv_s0: Vec<Step0Mode>,
    pub sw_pl: SwitchSpec,
    pub sw_256: SwitchSpec,
    pub b1_acc_w: usize,
    pub b1_we: usize,
    pub low_probe_max: usize,
    pub pl_lzt_hi: usize,
}

#[inline]
pub fn lehmer_no_pool() -> bool {
    static NP: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *NP.get_or_init(|| std::env::var("LEHMER_NO_POOL").map(|v| v == "1").unwrap_or(false))
}

#[inline]
pub fn lehmer_peak_audit() -> bool {
    static PA: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *PA.get_or_init(|| std::env::var("LEHMER_PEAK_AUDIT").map(|v| v == "1").unwrap_or(false))
}

#[inline]
fn extra_pool(b: &B, cap: usize, reserve: usize, max_extra: usize) -> usize {
    if lehmer_no_pool() { return 0; }
    cap.saturating_sub(b.live as usize + reserve).min(max_extra)
}

/// Exact Fibonacci upper bound on `bl(e_s)` at Lehmer step `s` inside a `B`-bit macro-block:
/// `t_{j+1+s} >= F_{s+1} * Tprev` and `t_{j+2+s} = q_s * t_{j+1+s} + t_{j+s} < 2^B * Tprev`,
/// with `0 <= dw_s <= u_s => e_s = dw_s // v_s <= u_s // v_s = q_s <= (2^B - 1 - F_s) / F_{s+1}`.
#[inline]
fn fib_e_bits(b_step: usize, s: usize) -> usize {
    const FIB: [usize; 20] = [0, 1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233, 377, 610, 987, 1597, 2584, 4181];
    let f_prev = if s == 0 { 0 } else { FIB[s.min(19)] };
    let f_cur = FIB[(s + 1).min(19)];
    let lim = ((1usize << b_step).saturating_sub(1 + f_prev)) / f_cur;
    if lim == 0 { 1 } else { (usize::BITS - lim.leading_zeros()) as usize }
}

/// Tie-breaker mode for `W0 = s_k * L - t_{k-1} + t_k - tie_bit`:
///   - `ExactFromParity`: `tie_bit = [s_k == +1]` (100% exact on forward `H_pl` and known-`s_y` `H_pl^{-1}`)
///   - `Zero`: `tie_bit = 0` (used on `col >= 2` of unknown-`s_y` `T1`'s `H_pl^{-1}`, boundary rate < 2^{-15})
///   - `ExactFromLowProbe`: probes exact `[k is odd]` from `(t_k, t_{k-1})` (used on `col 0, 1` of `T1`'s `H_pl^{-1}`)
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TieMode {
    ExactFromParity,
    Zero,
    ExactFromLowProbe,
    Step0LowProbeOnly,
    ExternalParity(QubitId),
    Step0ExternalAndUncompute(QubitId),
}

/// Exact small-width Euclid parity probe (`w <= 16` bits):
/// Given coprime `(a_reg = t_k, b_reg = t_{k-1})` (`a_reg >= 1`, `0 <= b_reg < a_reg`),
/// computes `steps_par_out ^= (k - 1) & 1` (= `[(k - 1) is odd]` = `![k is odd]`).
/// Uses `max_steps` (`12` for `w <= 8`, `23` for `w <= 16`) and restores ALL scratch to `|0>`!
pub fn low_euclid_parity_probe(
    b: &mut B,
    a_reg: &[QubitId], // len w <= 16
    b_reg: &[QubitId], // len <= w
    steps_par_out: QubitId,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    let w = a_reg.len();
    assert!(w >= 1 && w <= 20);
    if b_reg.is_empty() {
        // t_0 = 0, t_1 = 1 -> k = 1 -> (k - 1) & 1 = 0 -> NO-OP!
        return;
    }
    let max_steps = if w <= 8 { 12usize } else if w <= 15 { 21usize } else if w <= 16 { 22usize } else { 24usize };
    let u = b.alloc_n(w);
    let v = b.alloc_n(w);
    let b_p = b.alloc_n(w);
    let d_p = b.alloc_n(w);
    let ok = b.alloc_n(max_steps);
    let q_tmp = b.alloc_n(w);
    let tmp = b.alloc();
    let spar = b.alloc();
    let use_nr = (b.live as usize + w + 2) <= lehmer_q_cap();
    let nr_pad = if use_nr { b.alloc_n(w + 2) } else { vec![] };

    b.begin();
    for i in 0..w { b.cx(a_reg[i], u[i]); }
    for (i, &q) in b_reg.iter().enumerate() { if i < w { b.cx(q, v[i]); } }
    b.x(d_p[0]);

    const FIB: [usize; 28] = [
        0, 1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233, 377, 610,
        987, 1597, 2584, 4181, 6765, 10946, 17711, 28657, 46368, 75025, 121393, 196418,
    ];
    let max_val = (1usize << w) - 1;
    for s in 0..max_steps {
        let lim = max_val / FIB[(s + 1).min(27)];
        if lim < 2 { break; }
        let uw = ((usize::BITS - lim.leading_zeros()) as usize).min(w);
        let u_sl = &u[..uw];
        let v_sl = &v[..uw];
        let q_sl = &q_tmp[..uw];
        nz_probe(b, v_sl, ok[s], None, dirty);
        if use_nr {
            div_rem_nr_with_pad(b, u_sl, v_sl, q_sl, Some(ok[s]), c0, h, pool, dirty, &nr_pad);
        } else {
            div_rem_fixed(b, u_sl, v_sl, q_sl, Some(ok[s]), c0, h, pool, dirty);
        }
        cswap_regs(b, ok[s], u_sl, v_sl);
        if s == 0 {
            cswap_regs(b, ok[0], &b_p[..uw], q_sl);
        } else if s == 1 {
            let mut d_ctrls = Vec::with_capacity(w);
            d_ctrls.push(ok[1]);
            for &q in &d_p[1..] { b.x(q); d_ctrls.push(q); }
            mcx_dirty(b, &d_ctrls, tmp, dirty);
            for &q in &d_p[1..] { b.x(q); }
            b.cx(tmp, b_p[0]);
            if use_nr {
                div_rem_nr_inv_with_pad(b, &b_p, &d_p, q_sl, Some(ok[1]), c0, h, pool, dirty, &nr_pad);
            } else {
                div_rem_inv(b, &b_p, &d_p, q_sl, Some(ok[1]), c0, h, pool, dirty);
            }
            add_const_u64(b, &b_p, 1, Some(tmp), false, dirty);
            let mut d_ctrls2 = Vec::with_capacity(w);
            d_ctrls2.push(ok[1]);
            for &q in &d_p[1..] { b.x(q); d_ctrls2.push(q); }
            mcx_dirty(b, &d_ctrls2, tmp, dirty);
            for &q in &d_p[1..] { b.x(q); }
        } else {
            if use_nr {
                div_rem_nr_inv_with_pad(b, &b_p, &d_p, q_sl, Some(ok[s]), c0, h, pool, dirty, &nr_pad);
            } else {
                div_rem_inv(b, &b_p, &d_p, q_sl, Some(ok[s]), c0, h, pool, dirty);
            }
        }
        cswap_regs(b, ok[s], &b_p, &d_p);
        b.cx(ok[s], spar);
    }
    let rec = b.end();
    b.play(&rec, false);
    b.cx(spar, steps_par_out);
    b.play(&rec, true);

    b.free_n(&nr_pad);
    b.free(spar);
    b.free(tmp);
    b.free_n(&q_tmp);
    b.free_n(&ok);
    b.free_n(&d_p);
    b.free_n(&b_p);
    b.free_n(&v);
    b.free_n(&u);
}

/// Controlled swap of two single qubits `a <-> b` controlled on `ctl`.
#[inline]
fn cswap_bit(b: &mut B, ctl: QubitId, a: QubitId, q: QubitId) {
    b.cx(q, a);
    b.ccx(ctl, a, q);
    b.cx(q, a);
}

/// Phase 1 of Step 0 payload advance (`d_{j-1} -> d_j` and freshly allocated `e_j`),
/// freeing `d_hi` and `ge_chain` BEFORE returning so callers can allocate `l_pad` AFTER `d_hi` is freed!
pub fn step0_payload_div_d(
    b: &mut B,
    r_reg: &[QubitId], // len 256 - tprev, holds r_j
    tj: &[QubitId],    // len b_len = max(1, tprev), holds t_j (when step0_ok == 1)
    p_reg: &[QubitId], // len 259
    tprev: usize,
    q0_bits: usize,
    step0_ok: QubitId,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId], // len >= 1 (uses div_rem_nr when pool.len() >= pad_n + 1, else div_rem_fixed)
    dirty_d: &[QubitId],
    dirty_l: &[QubitId],
) -> Vec<QubitId> {
    let a_len = 256 - tprev;
    let b_len = tj.len();
    if tprev == 0 {
        let e_j = b.alloc_n(q0_bits);
        let pad_n = (a_len + q0_bits).saturating_sub(256) + 1;
        if pool.len() >= pad_n + 1 {
            div_rem_nr(b, &p_reg[0..256], r_reg, &e_j, Some(step0_ok), c0, h, pool, dirty_d);
        } else {
            div_rem_fixed(b, &p_reg[0..256], r_reg, &e_j, Some(step0_ok), c0, h, pool, dirty_d);
        }
        return e_j;
    }
    let lzt_max = q0_bits.min(b_len.saturating_sub(1)).min(30);
    let lzt_w = if lzt_max <= 15 { 4usize } else { 5usize };
    let lzt = b.alloc_n(lzt_w);
    let d_hi = b.alloc_n(lzt_max + 1);
    let cmp = b.alloc();
    let do_sw = b.alloc();
    let ge_chain_local = if pool.len() < lzt_w { b.alloc_n(lzt_w) } else { vec![] };
    let ge_ref: &[QubitId] = if ge_chain_local.is_empty() { pool } else { &ge_chain_local };

    b.begin();
    clz_probe(b, tj, &lzt, lzt_max, cmp, dirty_l);
    let clz_rec = b.end();
    b.play(&clz_rec, false);

    for k in 0..=lzt_max {
        if a_len + k >= 258 { break; }
        ge_const(b, &lzt, k as isize, cmp, ge_ref);
        b.and_c(step0_ok, cmp, do_sw);
        cswap_bit(b, do_sw, p_reg[a_len + k], d_hi[k]);
        b.and_u(step0_ok, cmp, do_sw);
        ge_const(b, &lzt, k as isize, cmp, ge_ref);
    }

    b.play(&clz_rec, true);
    b.free_n(&ge_chain_local);
    b.free(do_sw);
    b.free(cmp);
    b.free_n(&lzt);

    let e_j = b.alloc_n(q0_bits);
    let mut d_full: Vec<QubitId> = Vec::with_capacity(a_len + d_hi.len());
    d_full.extend_from_slice(&p_reg[0..a_len]);
    d_full.extend_from_slice(&d_hi);
    let pad_n = (a_len + q0_bits).saturating_sub(d_full.len()) + 1;
    if pool.len() >= pad_n + 1 {
        div_rem_nr(b, &d_full, r_reg, &e_j, Some(step0_ok), c0, h, pool, dirty_d);
    } else {
        div_rem_fixed(b, &d_full, r_reg, &e_j, Some(step0_ok), c0, h, pool, dirty_d);
    }

    b.free_n(&d_hi);
    e_j
}

/// Phase 2 of Step 0 payload advance (`L_{j-1} -> L_j` and erase & free `e_j`).
/// Reclaims freed `d_hi` qubits into local pool for `d_g`-masked `div_rem_nr_inv` when cap permits!
pub fn step0_payload_update_l(
    b: &mut B,
    tm1: &[QubitId],
    tj: &[QubitId],
    p_reg: &[QubitId],
    l_pad: &[QubitId],
    e_j: Vec<QubitId>,
    tprev: usize,
    ti: usize,
    step0_ok: QubitId,
    sign_lane: QubitId,
    tie_mode: TieMode,
    tie_q: Option<QubitId>,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty_l: &[QubitId],
) {
    let l_sign = p_reg[258];
    let mut l_work: Vec<QubitId> = Vec::with_capacity(ti + 2);
    for k in 0..(tprev + 2) {
        l_work.push(p_reg[257 - k]);
    }
    l_work.extend_from_slice(l_pad);
    assert_eq!(l_work.len(), ti + 2);

    let mut l_ext: Vec<QubitId> = Vec::with_capacity(ti + 3);
    l_ext.extend_from_slice(&l_work);
    l_ext.push(l_sign);

    let g_tmp = b.alloc();
    let e_nz = b.alloc();
    let p_l_extra = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, 256));
    let mut p_l_all: Vec<QubitId> = Vec::with_capacity(pool.len() + p_l_extra.len());
    p_l_all.extend_from_slice(pool);
    p_l_all.extend_from_slice(&p_l_extra);
    let pool_l: &[QubitId] = &p_l_all;

    b.begin();
    // 2a. Signed-mag -> two's comp (gated on step0_ok)
    b.and_c(step0_ok, l_sign, g_tmp);
    neg_mod2k(b, &l_work, Some(g_tmp), dirty_l);
    b.and_u(step0_ok, l_sign, g_tmp);

    // 2b. Multiply by s_j (negate l_ext iff step0_ok & sign_lane)
    b.and_c(step0_ok, sign_lane, g_tmp);
    neg_mod2k(b, &l_ext, Some(g_tmp), dirty_l);
    b.and_u(step0_ok, sign_lane, g_tmp);

    // 2c. l_ext += -tm1 + tj - tie_bit (gated on step0_ok) -> l_ext = W0(L_{j-1})!
    if tprev > 0 {
        csub_fast(b, step0_ok, &l_ext, tm1, ti + 3, c0, h, pool_l, dirty_l);
    }
    cadd_fast(b, step0_ok, &l_ext, tj, ti + 3, c0, h, pool_l, dirty_l);
    match tie_mode {
        TieMode::ExactFromParity => {
            b.x(sign_lane);
            b.and_c(step0_ok, sign_lane, g_tmp);
            add_const_u64(b, &l_ext, 1, Some(g_tmp), true, dirty_l);
            b.and_u(step0_ok, sign_lane, g_tmp);
            b.x(sign_lane);
        }
        TieMode::ExternalParity(kp) | TieMode::Step0ExternalAndUncompute(kp) => {
            b.x(kp);
            b.and_c(step0_ok, kp, g_tmp);
            add_const_u64(b, &l_ext, 1, Some(g_tmp), true, dirty_l);
            b.and_u(step0_ok, kp, g_tmp);
            b.x(kp);
        }
        TieMode::Zero => {}
        TieMode::ExactFromLowProbe | TieMode::Step0LowProbeOnly => {
            let tq = tie_q.unwrap();
            b.and_c(step0_ok, tq, g_tmp);
            add_const_u64(b, &l_ext, 1, Some(g_tmp), true, dirty_l);
            b.and_u(step0_ok, tq, g_tmp);
        }
    }
    let w0_prep = b.end();

    b.play(&w0_prep, false);

    // Compute e_nz = [e_j != 0] (already 0 whenever step0_ok == 0!)
    nz_probe(b, &e_j, e_nz, None, dirty_l);
    let pad_n = (tj.len() + e_j.len()).saturating_sub(ti + 2) + 1;
    if pool_l.len() >= pad_n + 1 {
        div_rem_nr_inv(b, &l_ext[..ti + 2], tj, &e_j, Some(e_nz), c0, h, pool_l, dirty_l);
    } else {
        div_rem_inv(b, &l_ext[..ti + 2], tj, &e_j, Some(e_nz), c0, h, pool_l, dirty_l);
    }

    // Uncompute e_nz = step0_ok & !l_ext[msb] & [l_ext[..ti+2] >= tj]!
    b.x(l_ext[ti + 2]);
    b.and_c(step0_ok, l_ext[ti + 2], g_tmp);
    ge_probe(b, &l_ext[..ti + 2], tj, e_nz, Some(g_tmp), c0, dirty_l);
    b.and_u(step0_ok, l_ext[ti + 2], g_tmp);
    b.x(l_ext[ti + 2]);

    // Reverse w0_prep: restores L_j into canonical signed-magnitude (l_work, l_sign)!
    b.play(&w0_prep, true);

    b.free_n(&p_l_extra);
    b.free(e_nz);
    b.free(g_tmp);
    b.free_n(&e_j);
}

/// Phase 2 of Step 0 payload advance AFTER `(y_base, q_reg)` have already advanced to `(t_j, t_{j+1})`
/// and `q0` has been freed! Recovers `t_{j-1} = t_{j+1} % t_j` in-place in `q_reg` ONLY after `d_hi` is freed,
/// cutting peak Q by a full `-q0_bits` (`-18..-22 Q`)! Uses `div_rem_nr` whenever spare pool fits.
pub fn step0_payload_update_l_after_adv(
    b: &mut B,
    y_base: &[QubitId], // holds t_j when step0_ok == 1 (len tprev >= 1)
    q_reg: &[QubitId],  // holds t_{j+1} when step0_ok == 1 (len ti)
    p_reg: &[QubitId],
    l_pad: &[QubitId],
    e_j: Vec<QubitId>,
    tprev: usize,
    ti: usize,
    step0_ok: QubitId,
    sign_lane: QubitId,
    tie_mode: TieMode,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId], // len >= 1
    dirty_l: &[QubitId],
) {
    assert!(tprev >= 1);
    assert!(tie_mode == TieMode::ExactFromParity || tie_mode == TieMode::Zero);
    let q0_bits = e_j.len();
    let l_sign = p_reg[258];
    let mut l_work: Vec<QubitId> = Vec::with_capacity(ti + 2);
    for k in 0..(tprev + 2) {
        l_work.push(p_reg[257 - k]);
    }
    l_work.extend_from_slice(l_pad);
    assert_eq!(l_work.len(), ti + 2);

    let mut l_ext: Vec<QubitId> = Vec::with_capacity(ti + 3);
    l_ext.extend_from_slice(&l_work);
    l_ext.push(l_sign);

    let g_tmp = b.alloc();
    let e_nz = b.alloc();
    let cap = lehmer_q_cap();

    let sub_tm1 = |b: &mut B, is_inv: bool| {
        let q_tmp = b.alloc_n(q0_bits);
        let p_sub_extra = b.alloc_n(extra_pool(b, cap, 0, 256));
        let mut sub_pool: Vec<QubitId> = Vec::with_capacity(pool.len() + p_sub_extra.len());
        sub_pool.extend_from_slice(pool);
        sub_pool.extend_from_slice(&p_sub_extra);
        let pad_n = (y_base.len() + q0_bits).saturating_sub(q_reg.len()) + 1;
        b.begin();
        if sub_pool.len() >= pad_n + 1 {
            div_rem_nr(b, q_reg, y_base, &q_tmp, Some(step0_ok), c0, h, &sub_pool, dirty_l);
        } else {
            div_rem_fixed(b, q_reg, y_base, &q_tmp, Some(step0_ok), c0, h, &sub_pool, dirty_l);
        }
        let dr_rec = b.end();
        b.play(&dr_rec, false);
        if !is_inv {
            csub_fast(b, step0_ok, &l_ext, &q_reg[..tprev], ti + 3, c0, h, &sub_pool, dirty_l);
        } else {
            cadd_fast(b, step0_ok, &l_ext, &q_reg[..tprev], ti + 3, c0, h, &sub_pool, dirty_l);
        }
        b.play(&dr_rec, true);
        b.free_n(&p_sub_extra);
        b.free_n(&q_tmp);
    };

    // Forward w0_prep: signed-mag -> 2's comp -> * s_j -> - t_{j-1} + t_j - tie_bit
    b.begin();
    b.and_c(step0_ok, l_sign, g_tmp);
    neg_mod2k(b, &l_work, Some(g_tmp), dirty_l);
    b.and_u(step0_ok, l_sign, g_tmp);
    b.and_c(step0_ok, sign_lane, g_tmp);
    neg_mod2k(b, &l_ext, Some(g_tmp), dirty_l);
    b.and_u(step0_ok, sign_lane, g_tmp);
    let sign_rec = b.end();

    b.play(&sign_rec, false);
    sub_tm1(b, false);

    // Update L and erase e_j (reclaim q_tmp space into local pool while q_tmp is NOT live!)
    let p_e_extra = b.alloc_n(extra_pool(b, cap, 0, 256));
    let mut e_pool: Vec<QubitId> = Vec::with_capacity(pool.len() + p_e_extra.len());
    e_pool.extend_from_slice(pool);
    e_pool.extend_from_slice(&p_e_extra);
    b.begin();
    cadd_fast(b, step0_ok, &l_ext, y_base, ti + 3, c0, h, &e_pool, dirty_l);
    if tie_mode == TieMode::ExactFromParity {
        b.x(sign_lane);
        b.and_c(step0_ok, sign_lane, g_tmp);
        add_const_u64(b, &l_ext, 1, Some(g_tmp), true, dirty_l);
        b.and_u(step0_ok, sign_lane, g_tmp);
        b.x(sign_lane);
    }
    let tj_tie_live = b.end();

    b.play(&tj_tie_live, false);

    nz_probe(b, &e_j, e_nz, None, dirty_l);
    let pad_n = (y_base.len() + e_j.len()).saturating_sub(ti + 2) + 1;
    if e_pool.len() >= pad_n + 1 {
        div_rem_nr_inv(b, &l_ext[..ti + 2], y_base, &e_j, Some(e_nz), c0, h, &e_pool, dirty_l);
    } else {
        div_rem_inv(b, &l_ext[..ti + 2], y_base, &e_j, Some(e_nz), c0, h, &e_pool, dirty_l);
    }

    b.x(l_ext[ti + 2]);
    b.and_c(step0_ok, l_ext[ti + 2], g_tmp);
    ge_probe(b, &l_ext[..ti + 2], y_base, e_nz, Some(g_tmp), c0, dirty_l);
    b.and_u(step0_ok, l_ext[ti + 2], g_tmp);
    b.x(l_ext[ti + 2]);

    // Reverse w0_prep in exact opposite order
    b.play(&tj_tie_live, true);
    b.free_n(&p_e_extra);
    sub_tm1(b, true);
    b.play(&sign_rec, true);

    b.free(e_nz);
    b.free(g_tmp);
    b.free_n(&e_j);
}

/// Step 0 payload advance (`k = j`):
///   Entry: `step0_ok` already computed, `y_reg[..tprev] = t_{j-1}`, `q_reg[..b_len] = t_j`,
///          `r_reg = r_j`, `sign_lane = (j - 1) & 1`, `p_reg` holds `(d_{j-1}, L_{j-1})`,
///          `l_pad` (`b_step` clean `|0>` qubits).
///   Exit (when `step0_ok == 1`):
///          `p_reg[0..256-tprev]` holds `d_j < r_j`,
///          `l_work = [p_reg[257..256-tprev], l_pad]` + `p_reg[258]` holds `L_j` (signed-mag),
///          with `e_j` simultaneously computed AND erased via ONE `div_rem_inv`!
///   Exit (when `step0_ok == 0`): exact NO-OP!
pub fn step0_payload_advance(
    b: &mut B,
    r_reg: &[QubitId], // len 256 - tprev, holds r_j
    tm1: &[QubitId],   // len tprev, holds t_{j-1}
    tj: &[QubitId],    // len b_len = max(1, tprev), holds t_j
    p_reg: &[QubitId], // len 259
    l_pad: &[QubitId], // len b_step (clean |0> on entry, holds overflow bits of |L_j| on exit!)
    tprev: usize,
    ti: usize,
    q0_bits: usize,
    step0_ok: QubitId,
    sign_lane: QubitId,
    tie_mode: TieMode,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId], // len >= 1
    dirty_d: &[QubitId],
    dirty_l: &[QubitId],
) {
    let use_low_probe = tie_mode == TieMode::ExactFromLowProbe || tie_mode == TieMode::Step0LowProbeOnly;
    let tie_q = if use_low_probe { Some(b.alloc()) } else { None };
    if let Some(tq) = tie_q {
        b.x(tq);
        low_euclid_parity_probe(b, tj, tm1, tq, c0, h, pool, dirty_l);
    }
    let e_j = step0_payload_div_d(b, r_reg, tj, p_reg, tprev, q0_bits, step0_ok, c0, h, pool, dirty_d, dirty_l);
    step0_payload_update_l(
        b, tm1, tj, p_reg, l_pad, e_j, tprev, ti, step0_ok, sign_lane, tie_mode, tie_q, c0, h, pool, dirty_l,
    );
    if let Some(tq) = tie_q {
        low_euclid_parity_probe(b, tj, tm1, tq, c0, h, pool, dirty_l);
        b.x(tq);
        b.free(tq);
    }
    if let TieMode::Step0ExternalAndUncompute(kp) = tie_mode {
        low_euclid_parity_probe(b, tj, tm1, kp, c0, h, pool, dirty_l);
    }
}

/// 100% EXACT Step 0 quotient computation / erasure using combined `y_hi` (`k_ex >= q0_bits`):
/// Uses literal `c=1, m_par=1` `map_cp_fast_one_g` (NO `one_c`!) + 1.0-T/bit `add_prod_signed`,
/// falling back to restoring `div_rem_fixed`/`div_rem_inv` when `y_extra + p_ex < need_total`!
/// Peak Q (`B=1`): `785 - tprev + q0 + k_ex` (PL), `782 - tprev + q0 + k_ex` (INV)!
fn step0_exact_q0_combined(
    b: &mut B,
    r_sl: &[QubitId],
    y_base: &[QubitId],
    tj: &[QubitId],
    q0: &[QubitId],
    gate: Option<QubitId>,
    erase: bool,
    k_ex: usize,
    emax_ex: usize,
    tail: usize,
    c0: QubitId,
    h: QubitId,
    dirty: &[QubitId],
) {
    let a_len = r_sl.len();
    let tprev = y_base.len();
    let q0_bits = q0.len();
    assert!(k_ex >= q0_bits);
    let y_div_len = a_len + q0_bits;
    let y_ext_len = a_len + k_ex;
    assert!(y_ext_len > tprev);
    let y_hi_len = y_ext_len - tprev;
    let emax_eff = emax_ex.min(k_ex).min(31);

    let y_hi = b.alloc_n(y_hi_len);
    let ez = b.alloc_n(5);
    let tmp = b.alloc();
    let need_g_and = gate.is_some() && r_sl.len() != tj.len();
    let g_and = if need_g_and { Some(b.alloc()) } else { None };
    let p_ex = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, 256));

    let y_pad_end = y_div_len - tprev;
    let y_div_pad = &y_hi[..y_pad_end];
    let y_extra = &y_hi[y_pad_end..]; // len k_ex - q0_bits, clean |0> after map_cp_fast_one_g!

    let mut y_div = Vec::with_capacity(y_div_len);
    y_div.extend_from_slice(y_base);
    y_div.extend_from_slice(y_div_pad);

    let mut y_ext = Vec::with_capacity(y_ext_len);
    y_ext.extend_from_slice(&y_div);
    y_ext.extend_from_slice(y_extra);

    b.begin();
    map_cp_fast_one_g(b, &y_ext, r_sl, tj, gate, emax_eff, tail, &ez, tmp, g_and, c0, h, &p_ex, dirty);
    let mcp_rec = b.end();

    b.play(&mcp_rec, false);
    let need_nr = if gate.is_some() { 2usize } else { 1usize };
    let use_nr = y_extra.len() + p_ex.len() >= need_nr;
    let mut op_pool = p_ex.clone();
    op_pool.extend_from_slice(y_extra);
    if !erase {
        if use_nr {
            div_rem_nr_with_pad(b, &y_div, r_sl, q0, gate, c0, h, &p_ex, dirty, y_extra);
        } else {
            let mut rpool = Vec::with_capacity(1 + y_extra.len() + p_ex.len());
            rpool.push(g_and.unwrap_or(tmp));
            rpool.extend_from_slice(y_extra);
            rpool.extend_from_slice(&p_ex);
            div_rem_fixed(b, &y_div, r_sl, q0, gate, c0, h, &rpool, dirty);
        }
        add_prod_signed(b, &y_div, r_sl, q0, false, c0, h, &op_pool, dirty);
    } else {
        add_prod_signed(b, &y_div, r_sl, q0, true, c0, h, &op_pool, dirty);
        if use_nr {
            div_rem_nr_inv_with_pad(b, &y_div, r_sl, q0, gate, c0, h, &p_ex, dirty, y_extra);
        } else {
            let mut rpool = Vec::with_capacity(1 + y_extra.len() + p_ex.len());
            rpool.push(g_and.unwrap_or(tmp));
            rpool.extend_from_slice(y_extra);
            rpool.extend_from_slice(&p_ex);
            div_rem_inv(b, &y_div, r_sl, q0, gate, c0, h, &rpool, dirty);
        }
    }
    b.play(&mcp_rec, true);

    b.free_n(&p_ex);
    if let Some(ga) = g_and { b.free(ga); }
    b.free(tmp);
    b.free_n(&ez);
    b.free_n(&y_hi);
}

/// Binary-search Step 0 core on `B == 1` (`ti == tprev + 1`, `tprev >= 1`):
/// Greedy MSB-to-LSB search over `q0[0..q0_bits]` testing `Y + (tj << k) < 2^{ti}` and `r_sl * Y_trial < 2^{256}`
/// using a SINGLE `acc_w`-bit `top_prod_acc_signed` (eliminating `d0_ext`, `u0_ext`, `lzr`, and `y_hi`!).
fn step0_bsearch_core(
    b: &mut B,
    r_sl: &[QubitId],
    y_sl: &[QubitId],  // len ti = tprev + 1 (modified in place: t_{j-1} -> Y(q^*))
    tj: &[QubitId],    // len tprev
    q0: &[QubitId],    // len q0_bits (|0> -> q^*)
    gate: Option<QubitId>,
    acc: &[QubitId],
    sum_ovf: QubitId,
    fits: QubitId,
    g_and: QubitId,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    let ti = y_sl.len();
    let tprev = tj.len();
    let acc_w = acc.len();
    let mut y_ext = Vec::with_capacity(ti + 1);
    y_ext.extend_from_slice(y_sl);
    y_ext.push(sum_ovf);

    for k in (0..q0.len()).rev() {
        if k >= ti { continue; }
        let hi_start = ti - k;
        let nm = tprev.min(hi_start);
        let hi_bits = if hi_start < tprev { &tj[hi_start..tprev] } else { &[] };
        // Idle clean |0> wires at iteration k: q0[0..k] (unwritten in fwd, already erased in rev!),
        // plus acc[..] (|0> during cadd_fast & csub_fast!) and g_and (|0> during cadd_fast & top_prod_acc_signed!).
        let q_idle = &q0[..k];
        let mut cadd_pool = Vec::with_capacity(pool.len() + 1 + acc_w + q_idle.len());
        cadd_pool.extend_from_slice(pool);
        cadd_pool.push(g_and);
        cadd_pool.extend_from_slice(acc);
        cadd_pool.extend_from_slice(q_idle);
        let mut acc_pool = Vec::with_capacity(1 + pool.len() + q_idle.len());
        acc_pool.push(g_and);
        acc_pool.extend_from_slice(pool);
        acc_pool.extend_from_slice(q_idle);
        let mut csub_pool = Vec::with_capacity(pool.len() + acc_w + q_idle.len());
        csub_pool.extend_from_slice(pool);
        csub_pool.extend_from_slice(acc);
        csub_pool.extend_from_slice(q_idle);

        let set_fits = |b: &mut B| {
            if hi_bits.is_empty() {
                match gate {
                    None => b.x(fits),
                    Some(g) => b.cx(g, fits),
                }
            } else {
                let mut ctrls = Vec::with_capacity(hi_bits.len() + 1);
                if let Some(g) = gate { ctrls.push(g); }
                for &q in hi_bits { b.x(q); ctrls.push(q); }
                if ctrls.len() == 1 {
                    b.cx(ctrls[0], fits);
                } else if ctrls.len() == 2 {
                    b.ccx(ctrls[0], ctrls[1], fits);
                } else {
                    mcx_dirty(b, &ctrls, fits, dirty);
                }
                for &q in hi_bits { b.x(q); }
            }
        };
        set_fits(b);

        // Trial add: y_ext += fits * (tj[..nm] << k) (reuses idle acc + q0[..k] + g_and as clean carry pool!)
        cadd_fast(b, fits, &y_ext[k..], &tj[..nm], ti + 1 - k, c0, h, &cadd_pool, dirty);

        // Test r_sl * y_sl < 2^{256} (acc[acc_w - 1] == 0) via single top_prod_acc_signed (reuses q0[..k]!)
        b.begin();
        top_prod_acc_signed(b, acc, r_sl, y_sl, 257 - acc_w, false, c0, h, &acc_pool, dirty);
        let acc_rec = b.end();
        b.play(&acc_rec, false);
        b.x(sum_ovf);
        b.and_c(fits, sum_ovf, g_and);
        b.x(sum_ovf);
        b.x(acc[acc_w - 1]);
        b.ccx(g_and, acc[acc_w - 1], q0[k]);
        b.x(acc[acc_w - 1]);
        b.x(sum_ovf);
        b.and_u(fits, sum_ovf, g_and);
        b.x(sum_ovf);
        b.play(&acc_rec, true);

        // Undo trial add iff fits == 1 && q0[k] == 0 (restores sum_ovf -> |0> unconditionally; reuses idle acc + q0[..k]!)
        b.x(q0[k]);
        b.and_c(fits, q0[k], g_and);
        b.x(q0[k]);
        csub_fast(b, g_and, &y_ext[k..], &tj[..nm], ti + 1 - k, c0, h, &csub_pool, dirty);
        b.x(q0[k]);
        b.and_u(fits, q0[k], g_and);
        b.x(q0[k]);

        set_fits(b);
    }
}

/// Complete `B == 1` Step 0 advance via binary search: advances `(y_base, q_reg) -> (t_j, t_{j+1})` when `step0_ok == 1`,
/// erases `q0`, frees `step0_ok` during the peak using `q_reg[tprev]`, and returns freshly derived `step0_ok`.
/// Peak Q: `525 + tprev + q0_bits + acc_w` (`PL`), `522 + tprev + q0_bits + acc_w` (`INV`)!
fn step0_bsearch_advance(
    b: &mut B,
    r_sl: &[QubitId],
    y_base: &[QubitId], // len tprev >= 1
    q_reg: &[QubitId],  // len ti = tprev + 1
    q0_bits: usize,
    acc_w: usize,
    c0: QubitId,
    h: QubitId,
    dirty: &[QubitId],
) -> QubitId {
    let tprev = y_base.len();
    let ti = q_reg.len();
    assert_eq!(ti, tprev + 1);
    let cap = lehmer_q_cap();
    let tj = &q_reg[..tprev];

    let y_ovf = b.alloc();
    let q0 = b.alloc_n(q0_bits);
    let mut y_sl = Vec::with_capacity(ti);
    y_sl.extend_from_slice(y_base);
    y_sl.push(y_ovf);

    // 1. Forward binary search (step0_ok NOT allocated yet -> -1 Q!)
    let acc = b.alloc_n(acc_w);
    let sum_ovf = b.alloc();
    let fits = b.alloc();
    let g_and = b.alloc();
    {
        let p_bs = b.alloc_n(extra_pool(b, cap, 0, 256));
        step0_bsearch_core(b, r_sl, &y_sl, tj, &q0, None, &acc, sum_ovf, fits, g_and, c0, h, &p_bs, dirty);
        b.free_n(&p_bs);
    }
    b.free(fits);

    // 2. step0_ok = [r_sl * (y_sl + tj) >= 2^{256}] (exact iff q^* == q_0 and t_{j+1} < 2^{ti}!)
    let step0_ok = b.alloc();
    {
        let p_ok = b.alloc_n(extra_pool(b, cap, 0, 256));
        let mut y_ext = Vec::with_capacity(ti + 1);
        y_ext.extend_from_slice(&y_sl);
        y_ext.push(sum_ovf);
        let mut add2_pool = Vec::with_capacity(acc_w + 1 + p_ok.len());
        add2_pool.extend_from_slice(&acc);
        add2_pool.push(g_and);
        add2_pool.extend_from_slice(&p_ok);
        let mut acc_pool = Vec::with_capacity(1 + p_ok.len());
        acc_pool.push(g_and);
        acc_pool.extend_from_slice(&p_ok);
        b.begin();
        add_uncontrolled_tail(b, false, &y_ext[..tprev], tj, &y_ext[tprev..], c0, h, &add2_pool, dirty);
        top_prod_acc_signed(b, &acc, r_sl, &y_ext, 257 - acc_w, false, c0, h, &acc_pool, dirty);
        let ok_rec = b.end();
        b.play(&ok_rec, false);
        b.cx(acc[acc_w - 1], step0_ok);
        b.play(&ok_rec, true);
        b.free_n(&p_ok);
    }
    b.free(g_and);
    b.free(sum_ovf);
    b.free_n(&acc);

    // 3. On step0_ok == 1: erase q0 via (y_sl -= step0_ok*(q0*tj); div_rem_inv) and swap (y_sl, q_reg)!
    {
        let g_and = b.alloc();
        let adv_pad_n = (tprev + q0_bits).saturating_sub(ti) + 1;
        let p_adv = b.alloc_n(extra_pool(b, cap, 0, 256).max(1));
        if q0_bits >= 3 && p_adv.len() >= q0_bits + 3 {
            let gq = &p_adv[..q0_bits];
            let p_sub = &p_adv[q0_bits..];
            for i in 0..q0_bits { b.and_c(step0_ok, q0[i], gq[i]); }
            add_prod_signed(b, &y_sl, tj, gq, true, c0, h, p_sub, dirty);
            for i in (0..q0_bits).rev() { b.and_u(step0_ok, q0[i], gq[i]); }
        } else {
            for (k, &qk) in q0.iter().enumerate() {
                if k >= ti { break; }
                let nm = tprev.min(ti - k);
                b.and_c(step0_ok, qk, g_and);
                csub_fast(b, g_and, &y_sl[k..], &tj[..nm], ti - k, c0, h, &p_adv, dirty);
                b.and_u(step0_ok, qk, g_and);
            }
        }
        if p_adv.len() >= adv_pad_n + 1 {
            div_rem_nr_inv(b, &y_sl, tj, &q0, Some(step0_ok), c0, h, &p_adv, dirty);
        } else {
            div_rem_inv(b, &y_sl, tj, &q0, Some(step0_ok), c0, h, &p_adv, dirty);
        }
        cswap_regs(b, step0_ok, &y_sl, q_reg);
        b.free_n(&p_adv);
        b.free(g_and);
    }

    // 4. Free step0_ok using q_reg[tprev] == step0_ok, then reverse bsearch gated on !q_reg[tprev]!
    b.cx(q_reg[tprev], step0_ok);
    b.free(step0_ok);
    {
        let acc = b.alloc_n(acc_w);
        let sum_ovf = b.alloc();
        let fits = b.alloc();
        let g_and = b.alloc();
        let p_bs = b.alloc_n(extra_pool(b, cap, 0, 256));
        b.x(q_reg[tprev]);
        b.begin();
        step0_bsearch_core(b, r_sl, &y_sl, tj, &q0, Some(q_reg[tprev]), &acc, sum_ovf, fits, g_and, c0, h, &p_bs, dirty);
        let rev_rec = b.end();
        b.play(&rev_rec, true);
        b.x(q_reg[tprev]);
        b.free_n(&p_bs);
        b.free(g_and);
        b.free(fits);
        b.free(sum_ovf);
        b.free_n(&acc);
    }
    b.free_n(&q0);
    b.free(y_ovf);

    let step0_ok_out = b.alloc();
    b.cx(q_reg[tprev], step0_ok_out);
    step0_ok_out
}

/// Complete Step 1.0 of `h_col_pl`: predicts `q0`, computes `step0_ok`, executes Step 0 payload
/// BEFORE mutating `(y_reg, q_reg)` (or frees `q0` first when tight), advances `(y_reg, q_reg)`, and erases `q0`.
pub fn step0_predict_and_advance_pl(
    b: &mut B,
    r_reg: &[QubitId],
    y_base: &[QubitId],
    y_ovf_ext: Option<&[QubitId]>,
    q_reg: &[QubitId],
    p_reg: &[QubitId],
    l_pad_ext: Option<&[QubitId]>,
    tprev: usize,
    ti: usize,
    w: usize,
    q0_bits: usize,
    step0_ok: QubitId,
    sign_lane: QubitId,
    tie_mode: TieMode,
    c0: QubitId,
    h: QubitId,
    dirty_l: &[QubitId],
) {
    step0_predict_and_advance_pl_ex(
        b, r_reg, y_base, y_ovf_ext, q_reg, p_reg, l_pad_ext,
        tprev, ti, w, q0_bits, step0_ok, sign_lane, tie_mode, None, c0, h, dirty_l,
    );
}

pub fn step0_predict_and_advance_pl_ex(
    b: &mut B,
    r_reg: &[QubitId],
    y_base: &[QubitId],            // len tprev
    y_ovf_ext: Option<&[QubitId]>, // Some(y_ovf) at tprev == 0 (since t_1 = 1 sits in y_ovf[0]!); None for tprev >= 1!
    q_reg: &[QubitId],             // len ti
    p_reg: &[QubitId],
    l_pad_ext: Option<&[QubitId]>, // Some(l_pad_lo) when B >= 3; None when B <= 2
    tprev: usize,
    ti: usize,
    w: usize,
    q0_bits: usize,
    step0_ok: QubitId,
    sign_lane: QubitId,
    tie_mode: TieMode,
    exact_step0: Option<(usize, usize, usize)>, // Some((k_ex, emax_ex, tail_ex))
    c0: QubitId,
    h: QubitId,
    dirty_l: &[QubitId],
) {
    let b_len = tprev.max(1);
    let b_step = ti - tprev;
    let a_len = 256 - tprev;
    let q0 = b.alloc_n(q0_bits);
    let g0 = 2usize;
    let cap = lehmer_q_cap();
    let use_exact = exact_step0.is_some();
    // Zero-overhead fused Step 0 reuses q_reg[tprev..ti] as y_ovf (0 alloc!) and [u_hi(2), active, prev_neg, tmp] as ovf_cnt(5)!
    let fused_res = 2 * (w + g0) + 11;
    let use_fused = !use_exact && !lehmer_no_pool() && (b.live as usize + fused_res) <= cap;
    let nr_res = if use_fused { 11usize } else { 9usize };
    let y_ovf_step0: &[QubitId] = y_ovf_ext.unwrap_or(&q_reg[tprev..ti]);
    let audit = lehmer_peak_audit();
    if audit { b.reset_local_peak(); }

    let (pk_pred, pk_chk);
    if use_exact {
        let (k_ex, emax_ex, tail_ex) = exact_step0.unwrap();
        step0_exact_q0_combined(b, r_reg, y_base, &q_reg[..b_len], &q0, None, false, k_ex, emax_ex, tail_ex, c0, h, p_reg);
        pk_pred = if audit { b.reset_local_peak() } else { 0 };
        {
            let p_ck = b.alloc_n(extra_pool(b, cap, 5, 256));
            check_t_next0_fits_inplace(b, y_base, y_ovf_step0, &q_reg[..b_len], &q0, ti, step0_ok, c0, h, &p_ck, p_reg);
            b.free_n(&p_ck);
        }
        pk_chk = if audit { b.reset_local_peak() } else { 0 };
    } else if use_fused {
        let p_q0 = b.alloc_n(extra_pool(b, cap, fused_res, 256));
        step0_predict_q0_fused(
            b, r_reg, y_base, y_ovf_step0, &q_reg[..b_len], ti, w, &q0, step0_ok, c0, h, &p_q0, p_reg,
        );
        b.free_n(&p_q0);
        pk_pred = if audit { b.reset_local_peak() } else { 0 };
        pk_chk = 0;
    } else {
        // 1. Predict q0 (tight restoring fallback when slack < 2*(w+2)+11)
        {
            let p_q0 = b.alloc_n(extra_pool(b, cap, nr_res + 2 * (w + g0), 256));
            step0_predict_q0(b, r_reg, y_base, &q_reg[..b_len], w, &q0, None, false, c0, h, &p_q0, p_reg);
            b.free_n(&p_q0);
        }
        pk_pred = if audit { b.reset_local_peak() } else { 0 };

        // 2. Check step0_ok = [t_{j-1} + q0 * t_j < 2^{ti}] in-place (only 5 ancillas, reuses q_reg[tprev..ti] as y_ovf!)
        {
            let p_ck = b.alloc_n(extra_pool(b, cap, 5, 256));
            check_t_next0_fits_inplace(b, y_base, y_ovf_step0, &q_reg[..b_len], &q0, ti, step0_ok, c0, h, &p_ck, p_reg);
            b.free_n(&p_ck);
        }
        pk_chk = if audit { b.reset_local_peak() } else { 0 };
    }

    // Decide whether to advance (y, q) and FREE q0 BEFORE step0_payload_advance (saves -q0_bits Q on tight cols!)
    let lzt_max_est = q0_bits.min(b_len.saturating_sub(1)).min(30);
    let free_q0_first = tprev >= 1
        && (tie_mode == TieMode::ExactFromParity || tie_mode == TieMode::Zero)
        && (b.live as usize + q0_bits + lzt_max_est + 3 > cap);

    let (pk_pl, pk_adv, pk_er);
    if free_q0_first {
        // 3'. Advance (y_reg, q_reg) -> (t_j, t_{j+1}) FIRST
        {
            let y_ovf_local = if y_ovf_ext.is_none() { b.alloc_n(b_step) } else { vec![] };
            let y_ovf_ref: &[QubitId] = y_ovf_ext.unwrap_or(&y_ovf_local);
            let mut y_full: Vec<QubitId> = Vec::with_capacity(ti);
            y_full.extend_from_slice(y_base);
            y_full.extend_from_slice(y_ovf_ref);
            let adv_pad_n = (b_len + q0_bits).saturating_sub(ti) + 1;
            let p_adv = b.alloc_n(extra_pool(b, cap, 0, 256).max(1));
            if p_adv.len() >= adv_pad_n + 1 {
                div_rem_nr_inv(b, &y_full, &q_reg[..b_len], &q0, Some(step0_ok), c0, h, &p_adv, p_reg);
            } else {
                div_rem_inv(b, &y_full, &q_reg[..b_len], &q0, Some(step0_ok), c0, h, &p_adv, p_reg);
            }
            cswap_regs(b, step0_ok, &y_full, q_reg);
            b.free_n(&p_adv);
            b.free_n(&y_ovf_local);
        }
        pk_adv = if audit { b.reset_local_peak() } else { 0 };

        // 4'. Erase q0 on inactive shots (!step0_ok) and FREE q0 BEFORE payload!
        if use_exact {
            let (k_ex, emax_ex, tail_ex) = exact_step0.unwrap();
            b.x(step0_ok);
            step0_exact_q0_combined(b, r_reg, y_base, &q_reg[..b_len], &q0, Some(step0_ok), true, k_ex, emax_ex, tail_ex, c0, h, p_reg);
            b.x(step0_ok);
        } else if !use_fused {
            let p_q0 = b.alloc_n(extra_pool(b, cap, nr_res + 2 * (w + g0), 256));
            b.x(step0_ok);
            step0_predict_q0(b, r_reg, y_base, &q_reg[..b_len], w, &q0, Some(step0_ok), true, c0, h, &p_q0, p_reg);
            b.x(step0_ok);
            b.free_n(&p_q0);
        }
        pk_er = if audit { b.reset_local_peak() } else { 0 };
        b.free_n(&q0);

        // 5'. Execute Step 0 payload with q0 FREED! (y_base == t_j, q_reg == t_{j+1} when step0_ok == 1!)
        {
            let mut dirty_d: Vec<QubitId> = Vec::with_capacity(tprev + ti + tprev + 3);
            dirty_d.extend_from_slice(y_base);
            dirty_d.extend_from_slice(q_reg);
            dirty_d.extend_from_slice(&p_reg[a_len..]);
            let d_extra = if dirty_d.len() < q0_bits + 4 { b.alloc_n(q0_bits + 4 - dirty_d.len()) } else { vec![] };
            dirty_d.extend_from_slice(&d_extra);

            let res_p1 = (q0_bits + lzt_max_est + 1).max(lzt_max_est + 12);
            let p_pl1 = b.alloc_n(extra_pool(b, cap, res_p1, 256).max(1));
            let e_j = step0_payload_div_d(
                b, r_reg, y_base, p_reg, tprev, q0_bits, step0_ok, c0, h, &p_pl1, &dirty_d, dirty_l,
            );
            b.free_n(&p_pl1);
            b.free_n(&d_extra);

            let l_pad_local = match l_pad_ext {
                None => b.alloc_n(b_step),
                Some(lo) => b.alloc_n(b_step - lo.len()),
            };
            let mut l_pad_full: Vec<QubitId> = Vec::with_capacity(b_step);
            if let Some(lo) = l_pad_ext { l_pad_full.extend_from_slice(lo); }
            l_pad_full.extend_from_slice(&l_pad_local);
            let p_pl2 = b.alloc_n(extra_pool(b, cap, q0_bits + 2, 256).max(1));
            step0_payload_update_l_after_adv(
                b, y_base, q_reg, p_reg, &l_pad_full, e_j,
                tprev, ti, step0_ok, sign_lane, tie_mode, c0, h, &p_pl2, dirty_l,
            );
            b.free_n(&p_pl2);
            b.free_n(&l_pad_local);
        }
        pk_pl = if audit { b.reset_local_peak() } else { 0 };
    } else {
        // 3. Execute Step 0 payload while y_base == t_{j-1} and q_reg[..b_len] == t_j!
        //    Defer l_pad_local until AFTER step0_payload_div_d frees d_hi (-b_step Q free!).
        {
            let use_low_probe = tie_mode == TieMode::ExactFromLowProbe || tie_mode == TieMode::Step0LowProbeOnly;
            let lp_res = match tie_mode {
                TieMode::ExactFromLowProbe | TieMode::Step0ExternalAndUncompute(_) => 5 * b_len + 26,
                TieMode::Step0LowProbeOnly => 5 * b_len + 26,
                _ => 0,
            };
            let tie_q = if use_low_probe {
                let tq = b.alloc();
                let p_lp = b.alloc_n(extra_pool(b, cap, lp_res + 4, 64).max(1));
                b.x(tq);
                low_euclid_parity_probe(b, &q_reg[..b_len], y_base, tq, c0, h, &p_lp, dirty_l);
                b.free_n(&p_lp);
                Some(tq)
            } else {
                None
            };

            let mut dirty_d: Vec<QubitId> = Vec::with_capacity(tprev + ti + tprev + 3);
            dirty_d.extend_from_slice(y_base);
            dirty_d.extend_from_slice(q_reg);
            dirty_d.extend_from_slice(&p_reg[a_len..]);
            let d_extra = if dirty_d.len() < q0_bits + 4 { b.alloc_n(q0_bits + 4 - dirty_d.len()) } else { vec![] };
            dirty_d.extend_from_slice(&d_extra);

            let res_p1 = (q0_bits + lzt_max_est + 1).max(lzt_max_est + 12);
            let p_pl1 = b.alloc_n(extra_pool(b, cap, res_p1, 256).max(1));
            let e_j = step0_payload_div_d(
                b, r_reg, &q_reg[..b_len], p_reg, tprev, q0_bits, step0_ok, c0, h, &p_pl1, &dirty_d, dirty_l,
            );
            b.free_n(&p_pl1);
            b.free_n(&d_extra);

            let l_pad_local = match l_pad_ext {
                None => b.alloc_n(b_step),
                Some(lo) => b.alloc_n(b_step - lo.len()),
            };
            let mut l_pad_full: Vec<QubitId> = Vec::with_capacity(b_step);
            if let Some(lo) = l_pad_ext { l_pad_full.extend_from_slice(lo); }
            l_pad_full.extend_from_slice(&l_pad_local);
            let p_pl2 = b.alloc_n(extra_pool(b, cap, 2, 256).max(1));
            step0_payload_update_l(
                b, y_base, &q_reg[..b_len], p_reg, &l_pad_full, e_j,
                tprev, ti, step0_ok, sign_lane, tie_mode, tie_q, c0, h, &p_pl2, dirty_l,
            );
            b.free_n(&p_pl2);
            b.free_n(&l_pad_local);

            if let Some(tq) = tie_q {
                let p_lp = b.alloc_n(extra_pool(b, cap, lp_res + 4, 64).max(1));
                low_euclid_parity_probe(b, &q_reg[..b_len], y_base, tq, c0, h, &p_lp, dirty_l);
                b.x(tq);
                b.free_n(&p_lp);
                b.free(tq);
            }
            if let TieMode::Step0ExternalAndUncompute(kp) = tie_mode {
                let p_lp = b.alloc_n(extra_pool(b, cap, lp_res + 4, 64).max(1));
                low_euclid_parity_probe(b, &q_reg[..b_len], y_base, kp, c0, h, &p_lp, dirty_l);
                b.free_n(&p_lp);
            }
        }
        pk_pl = if audit { b.reset_local_peak() } else { 0 };

        // 4. Advance (y_reg, q_reg) -> (t_j, t_{j+1}) using temporary y_ovf (returns |0> after cswap_regs for tprev >= 1!)
        {
            let y_ovf_local = if y_ovf_ext.is_none() { b.alloc_n(b_step) } else { vec![] };
            let y_ovf_ref: &[QubitId] = y_ovf_ext.unwrap_or(&y_ovf_local);
            let mut y_full: Vec<QubitId> = Vec::with_capacity(ti);
            y_full.extend_from_slice(y_base);
            y_full.extend_from_slice(y_ovf_ref);
            let adv_pad_n = (b_len + q0_bits).saturating_sub(ti) + 1;
            let p_adv = b.alloc_n(extra_pool(b, cap, 0, 256).max(1));
            if p_adv.len() >= adv_pad_n + 1 {
                div_rem_nr_inv(b, &y_full, &q_reg[..b_len], &q0, Some(step0_ok), c0, h, &p_adv, p_reg);
            } else {
                div_rem_inv(b, &y_full, &q_reg[..b_len], &q0, Some(step0_ok), c0, h, &p_adv, p_reg);
            }
            cswap_regs(b, step0_ok, &y_full, q_reg);
            b.free_n(&p_adv);
            b.free_n(&y_ovf_local);
        }
        pk_adv = if audit { b.reset_local_peak() } else { 0 };

        // 5. Erase q0 on inactive shots (!step0_ok) ONLY if non-fused path was taken!
        if use_exact {
            let (k_ex, emax_ex, tail_ex) = exact_step0.unwrap();
            b.x(step0_ok);
            step0_exact_q0_combined(b, r_reg, y_base, &q_reg[..b_len], &q0, Some(step0_ok), true, k_ex, emax_ex, tail_ex, c0, h, p_reg);
            b.x(step0_ok);
        } else if !use_fused {
            let p_q0 = b.alloc_n(extra_pool(b, cap, nr_res + 2 * (w + g0), 256));
            b.x(step0_ok);
            step0_predict_q0(b, r_reg, y_base, &q_reg[..b_len], w, &q0, Some(step0_ok), true, c0, h, &p_q0, p_reg);
            b.x(step0_ok);
            b.free_n(&p_q0);
        }
        pk_er = if audit { b.reset_local_peak() } else { 0 };
        b.free_n(&q0);
    }
    if audit {
        let mx = pk_pred.max(pk_chk).max(pk_pl).max(pk_adv).max(pk_er);
        if mx >= 680 {
            eprintln!(
                "  [AUDIT PL S1.0 t={}->{} B={} w0={} q0={} ex={} fq0={} fused={} tm={:?}] pred={} chk={} pl={} adv={} er={} (max={})",
                tprev, ti, b_step, w, q0_bits, use_exact as u8, free_q0_first as u8, use_fused as u8, tie_mode, pk_pred, pk_chk, pk_pl, pk_adv, pk_er, mx
            );
        }
    }
}

/// Read-only Sub-step 1.1 prediction for `h_col_pl`:
/// Outputs `(a_col, c_col, m_par_col, a_pl_col, b_pl_col)` using `(D0, U1, dw)` top-slice Lehmer!
/// Frees ALL internal `S1.1` scratch before returning.
pub fn substep11_predict_only_pl(
    b: &mut B,
    r_reg: &[QubitId],
    y_base: &[QubitId],
    y_ovf_ext: Option<&[QubitId]>,
    q_reg: &[QubitId],
    d_base: &[QubitId],
    p_reg: &[QubitId],
    tprev: usize,
    ti: usize,
    b_step: usize,
    w: usize,
    m_lim: usize,
    step0_ok: QubitId,
    a_col: &[QubitId],
    c_col: &[QubitId],
    m_par_col: QubitId,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
) -> (Vec<QubitId>, Vec<QubitId>) {
    substep11_predict_only_pl_lzt(
        b, r_reg, y_base, y_ovf_ext, q_reg, d_base, p_reg,
        tprev, ti, b_step, w, m_lim, step0_ok, a_col, c_col, m_par_col, 17, c0, h, pool,
    )
}

pub fn substep11_predict_only_pl_lzt(
    b: &mut B,
    r_reg: &[QubitId],              // len a_len = 256 - tprev, holds r_j
    y_base: &[QubitId],             // len tprev, holds t_j when step0_ok == 1 (for tprev >= 1)
    y_ovf_ext: Option<&[QubitId]>,  // Some(y_ovf) at tprev == 0; None for tprev >= 1 (freed before Pass 2 -> -b_step Q!)
    q_reg: &[QubitId],              // len ti, holds t_{j+1} when step0_ok == 1
    d_base: &[QubitId],             // len a_len = 256 - tprev, holds d_j when step0_ok == 1
    p_reg: &[QubitId],              // full 259-Q passenger (for building disjoint dirty slice)
    tprev: usize,
    ti: usize,
    b_step: usize,
    w: usize,
    m_lim: usize,
    step0_ok: QubitId,
    a_col: &[QubitId],    // len b_step, |0> -> a_col
    c_col: &[QubitId],    // len b_step, |0> -> c_col
    m_par_col: QubitId,   // |0> -> m_par_col
    pl_lzt_hi: usize,     // lzt_max for tprev >= 92 (17 stock, 19 max19 -> 0 extra Q on B=2!)
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
) -> (Vec<QubitId>, Vec<QubitId>) {
    let a_len = r_reg.len();
    let b_len = tprev.max(1);
    let guard = 2usize;
    let use_signed = w >= 21;
    let bias = (w + guard) / 4 + 1;
    let lzt_max = (if tprev < 64 { 22usize } else if tprev < 92 { 19usize } else { pl_lzt_hi }).min(b_len.saturating_sub(1));
    let lzr_max = 26usize.min(a_len.saturating_sub(1));
    let sr = a_len.min(w + 28);
    let st = b_len.min(w + 26);
    let r_top = &r_reg[a_len - sr..];
    let d_top = &d_base[a_len - sr..];
    let tj_top = if tprev == 0 { &y_ovf_ext.unwrap()[0..1] } else { &y_base[b_len - st..b_len] };

    // Disjoint dirty slice for do_uv_pl (all p_reg outside d_top: >= 200 wires!)
    let mut dirty_pl: Vec<QubitId> = Vec::with_capacity(p_reg.len() - sr);
    dirty_pl.extend_from_slice(&p_reg[0..a_len - sr]);
    dirty_pl.extend_from_slice(&p_reg[a_len..]);

    let do_v = |b: &mut B, v_dst: &[QubitId]| {
        let lzr = b.alloc_n(5);
        let lzt = b.alloc_n(5);
        let tmp = b.alloc();
        let p_buf = b.alloc_n(w + lzt_max + guard);
        let p_uv = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, w + lzt_max + guard + 8));

        b.begin();
        v2_probe_g(b, &r_top.iter().rev().copied().collect::<Vec<_>>(), &lzr, lzr_max, Some(step0_ok), tmp, &dirty_pl);
        if st > 1 {
            v2_probe_g(b, &tj_top.iter().rev().copied().collect::<Vec<_>>(), &lzt, lzt_max, Some(step0_ok), tmp, &dirty_pl);
        }
        barrel_rot(b, r_top, &lzr, false);
        let s_u1 = (sr + b_len).saturating_sub(w + lzt_max + guard);
        if use_signed {
            if q_reg.len() >= r_top.len() {
                top_prod_acc_signed(b, &p_buf, q_reg, r_top, s_u1, false, c0, h, &p_uv, &dirty_pl);
            } else {
                top_prod_acc_signed(b, &p_buf, r_top, q_reg, s_u1, false, c0, h, &p_uv, &dirty_pl);
            }
        } else {
            top_prod_acc(b, &p_buf, r_top, q_reg, s_u1, false, c0, h, &p_uv, &dirty_pl);
        }
        for &q in &p_buf { b.x(q); }
        if lzt_max > 0 { barrel_rot(b, &p_buf[guard..], &lzt, false); }
        let v_rec = b.end();
        b.play(&v_rec, false);
        for i in 0..w { b.cx(p_buf[guard + lzt_max + i], v_dst[i]); }
        b.play(&v_rec, true);

        b.free_n(&p_uv);
        b.free_n(&p_buf);
        b.free(tmp);
        b.free_n(&lzt);
        b.free_n(&lzr);
    };

    let u_prep = |b: &mut B, u_ext: &[QubitId], inv: bool| {
        let lzr = b.alloc_n(5);
        let lzt = b.alloc_n(5);
        let tmp = b.alloc();
        let p_uv = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, w + guard + 8));

        b.begin();
        v2_probe_g(b, &r_top.iter().rev().copied().collect::<Vec<_>>(), &lzr, lzr_max, Some(step0_ok), tmp, &dirty_pl);
        if st > 1 {
            v2_probe_g(b, &tj_top.iter().rev().copied().collect::<Vec<_>>(), &lzt, lzt_max, Some(step0_ok), tmp, &dirty_pl);
            barrel_rot(b, tj_top, &lzt, false);
        }
        barrel_rot(b, r_top, &lzr, false);
        let rot_rec = b.end();

        let s_d = (sr + st).saturating_sub(w + guard);
        b.begin();
        if s_d > 0 && !use_signed {
            for bit in 0..5 {
                if ((bias >> bit) & 1) == 1 { b.x(u_ext[bit]); }
            }
        }
        if use_signed {
            top_prod_acc_signed(b, u_ext, r_top, tj_top, s_d, false, c0, h, &p_uv, &dirty_pl);
        } else {
            top_prod_acc(b, u_ext, r_top, tj_top, s_d, false, c0, h, &p_uv, &dirty_pl);
        }
        let tp_rec = b.end();

        b.play(&rot_rec, false);
        b.play(&tp_rec, inv);
        b.play(&rot_rec, true);

        b.free_n(&p_uv);
        b.free(tmp);
        b.free_n(&lzt);
        b.free_n(&lzr);
    };

    let dw_prep = |b: &mut B, dw_ext: &[QubitId], inv: bool| {
        let lzr = b.alloc_n(5);
        let lzt = b.alloc_n(5);
        let tmp = b.alloc();
        let p_uv = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, w + guard + 8));

        b.begin();
        v2_probe_g(b, &r_top.iter().rev().copied().collect::<Vec<_>>(), &lzr, lzr_max, Some(step0_ok), tmp, &dirty_pl);
        if st > 1 {
            v2_probe_g(b, &tj_top.iter().rev().copied().collect::<Vec<_>>(), &lzt, lzt_max, Some(step0_ok), tmp, &dirty_pl);
            barrel_rot(b, tj_top, &lzt, false);
        }
        barrel_rot(b, d_top, &lzr, false);
        let rot_rec = b.end();

        let s_d = (sr + st).saturating_sub(w + guard);
        b.begin();
        if s_d > 0 && !use_signed {
            for bit in 0..5 {
                if ((bias >> bit) & 1) == 1 { b.x(dw_ext[bit]); }
            }
        }
        if use_signed {
            top_prod_acc_signed(b, dw_ext, d_top, tj_top, s_d, false, c0, h, &p_uv, &dirty_pl);
        } else {
            top_prod_acc(b, dw_ext, d_top, tj_top, s_d, false, c0, h, &p_uv, &dirty_pl);
        }
        let tp_rec = b.end();

        b.play(&rot_rec, false);
        b.play(&tp_rec, inv);
        b.play(&rot_rec, true);

        b.free_n(&p_uv);
        b.free(tmp);
        b.free_n(&lzt);
        b.free_n(&lzr);
    };

    let q_cap = lehmer_q_cap();
    let prep_all = |b: &mut B, p_buf: &[QubitId], u_ext: &[QubitId], dw_opt: Option<&[QubitId]>, inv: bool| {
        let lzr = b.alloc_n(5);
        let lzt = b.alloc_n(5);
        let tmp = b.alloc();
        let p_uv = b.alloc_n(extra_pool(b, q_cap, 0, w + lzt_max + guard + 8));

        b.begin();
        v2_probe_g(b, &r_top.iter().rev().copied().collect::<Vec<_>>(), &lzr, lzr_max, Some(step0_ok), tmp, &dirty_pl);
        if st > 1 {
            v2_probe_g(b, &tj_top.iter().rev().copied().collect::<Vec<_>>(), &lzt, lzt_max, Some(step0_ok), tmp, &dirty_pl);
        }
        let lz_rec = b.end();

        b.begin();
        barrel_rot(b, r_top, &lzr, false);
        let rot_r = b.end();

        b.begin();
        if st > 1 { barrel_rot(b, tj_top, &lzt, false); }
        let rot_tj = b.end();

        let s_u1 = (sr + b_len).saturating_sub(w + lzt_max + guard);
        b.begin();
        if use_signed {
            if q_reg.len() >= r_top.len() {
                top_prod_acc_signed(b, p_buf, q_reg, r_top, s_u1, false, c0, h, &p_uv, &dirty_pl);
            } else {
                top_prod_acc_signed(b, p_buf, r_top, q_reg, s_u1, false, c0, h, &p_uv, &dirty_pl);
            }
        } else {
            top_prod_acc(b, p_buf, r_top, q_reg, s_u1, false, c0, h, &p_uv, &dirty_pl);
        }
        for &q in p_buf { b.x(q); }
        if lzt_max > 0 { barrel_rot(b, &p_buf[guard..], &lzt, false); }
        let v_tp = b.end();

        let s_d = (sr + st).saturating_sub(w + guard);
        b.begin();
        if s_d > 0 && !use_signed {
            for bit in 0..5 {
                if ((bias >> bit) & 1) == 1 { b.x(u_ext[bit]); }
            }
        }
        if use_signed {
            top_prod_acc_signed(b, u_ext, r_top, tj_top, s_d, false, c0, h, &p_uv, &dirty_pl);
        } else {
            top_prod_acc(b, u_ext, r_top, tj_top, s_d, false, c0, h, &p_uv, &dirty_pl);
        }
        let u_tp = b.end();

        b.play(&lz_rec, false);
        if !inv {
            b.play(&rot_r, false);
            b.play(&v_tp, false);
            b.play(&rot_tj, false);
            b.play(&u_tp, false);
            b.play(&rot_r, true);
            if let Some(dw_ext) = dw_opt {
                b.begin();
                barrel_rot(b, d_top, &lzr, false);
                let rot_d = b.end();
                b.begin();
                if s_d > 0 && !use_signed {
                    for bit in 0..5 {
                        if ((bias >> bit) & 1) == 1 { b.x(dw_ext[bit]); }
                    }
                }
                if use_signed {
                    top_prod_acc_signed(b, dw_ext, d_top, tj_top, s_d, false, c0, h, &p_uv, &dirty_pl);
                } else {
                    top_prod_acc(b, dw_ext, d_top, tj_top, s_d, false, c0, h, &p_uv, &dirty_pl);
                }
                let dw_tp = b.end();
                b.play(&rot_d, false);
                b.play(&dw_tp, false);
                b.play(&rot_d, true);
            }
            b.play(&rot_tj, true);
        } else {
            b.play(&rot_tj, false);
            if let Some(dw_ext) = dw_opt {
                b.begin();
                barrel_rot(b, d_top, &lzr, false);
                let rot_d = b.end();
                b.begin();
                if s_d > 0 && !use_signed {
                    for bit in 0..5 {
                        if ((bias >> bit) & 1) == 1 { b.x(dw_ext[bit]); }
                    }
                }
                if use_signed {
                    top_prod_acc_signed(b, dw_ext, d_top, tj_top, s_d, false, c0, h, &p_uv, &dirty_pl);
                } else {
                    top_prod_acc(b, dw_ext, d_top, tj_top, s_d, false, c0, h, &p_uv, &dirty_pl);
                }
                let dw_tp = b.end();
                b.play(&rot_d, false);
                b.play(&dw_tp, true);
                b.play(&rot_d, true);
            }
            b.play(&rot_r, false);
            b.play(&u_tp, true);
            b.play(&rot_tj, true);
            b.play(&v_tp, true);
            b.play(&rot_r, true);
        }
        b.play(&lz_rec, true);

        b.free_n(&p_uv);
        b.free(tmp);
        b.free_n(&lzt);
        b.free_n(&lzr);
    };

    let prep_udw_shared = |b: &mut B, u_ext: &[QubitId], dw_ext: &[QubitId], inv: bool| {
        let lzr = b.alloc_n(5);
        let lzt = b.alloc_n(5);
        let tmp = b.alloc();
        let p_uv = b.alloc_n(extra_pool(b, q_cap, 0, w + guard + 8));

        b.begin();
        v2_probe_g(b, &r_top.iter().rev().copied().collect::<Vec<_>>(), &lzr, lzr_max, Some(step0_ok), tmp, &dirty_pl);
        if st > 1 {
            v2_probe_g(b, &tj_top.iter().rev().copied().collect::<Vec<_>>(), &lzt, lzt_max, Some(step0_ok), tmp, &dirty_pl);
            barrel_rot(b, tj_top, &lzt, false);
        }
        let lt_rec = b.end();

        b.begin();
        barrel_rot(b, r_top, &lzr, false);
        let rot_r = b.end();

        b.begin();
        barrel_rot(b, d_top, &lzr, false);
        let rot_d = b.end();

        let s_d = (sr + st).saturating_sub(w + guard);
        b.begin();
        if s_d > 0 && !use_signed {
            for bit in 0..5 {
                if ((bias >> bit) & 1) == 1 { b.x(u_ext[bit]); }
            }
        }
        if use_signed {
            top_prod_acc_signed(b, u_ext, r_top, tj_top, s_d, false, c0, h, &p_uv, &dirty_pl);
        } else {
            top_prod_acc(b, u_ext, r_top, tj_top, s_d, false, c0, h, &p_uv, &dirty_pl);
        }
        let u_tp = b.end();

        b.begin();
        if s_d > 0 && !use_signed {
            for bit in 0..5 {
                if ((bias >> bit) & 1) == 1 { b.x(dw_ext[bit]); }
            }
        }
        if use_signed {
            top_prod_acc_signed(b, dw_ext, d_top, tj_top, s_d, false, c0, h, &p_uv, &dirty_pl);
        } else {
            top_prod_acc(b, dw_ext, d_top, tj_top, s_d, false, c0, h, &p_uv, &dirty_pl);
        }
        let dw_tp = b.end();

        b.play(&lt_rec, false);
        b.play(&rot_r, false);
        b.play(&u_tp, inv);
        b.play(&rot_r, true);
        b.play(&rot_d, false);
        b.play(&dw_tp, inv);
        b.play(&rot_d, true);
        b.play(&lt_rec, true);

        b.free_n(&p_uv);
        b.free(tmp);
        b.free_n(&lzt);
        b.free_n(&lzr);
    };

    // Exact adaptive mode selection: Fused Single-Pass S1.1 (B >= 3, deletes all of Pass 2!) + Direct-p_buf v_prep (halves do_v!)
    // Idle q_tmp[qs_w..] + e_hist[s+1..] satisfy div_rem_nr pad -> exact pf_min (2 for B=3, 1 for B>=4)!
    // th_ovf has len b_step (-1 Q) and u_ge_v reuses g_undo (-1 Q)!
    let e_fib: usize = (0..m_lim).map(|s| fib_e_bits(b_step, s)).sum();
    let mut pf_min = 1usize;
    for s in 0..m_lim {
        let qs_w = fib_e_bits(b_step, s);
        let future_e: usize = (s + 1..m_lim).map(|k| fib_e_bits(b_step, k)).sum();
        let free_s = (b_step - qs_w) + future_e;
        pf_min = pf_min.max((qs_w + 2).saturating_sub(free_s));
    }
    let y_ovf_n = if y_ovf_ext.is_none() { b_step } else { 0 };
    let fused_body = ((w + guard) + 8 * b_step + y_ovf_n + m_lim + e_fib + 5 + pf_min)
        .max((w + guard) + 2 * b_step + 11);
    let p1_body = 4 * b_step + y_ovf_n + m_lim + 6;
    let p2_body = 2 * b_step + if b_step == 2 && m_lim == 3 {
        (w + guard) + 12
    } else {
        (w + guard) + 5 * b_step + m_lim + e_fib + 1 + pf_min
    };
    let twopass_peak = 11usize.max(p1_body).max(p2_body);

    let live0 = b.live as usize;
    let (use_fused, use_direct_v) = if b_step >= 3 && (live0 + (w + lzt_max + guard) + (w + guard) + fused_body) <= q_cap {
        (true, true)
    } else if b_step >= 3 && (live0 + w + (w + guard) + fused_body) <= q_cap
        && (live0 + w + (w + lzt_max + guard) + 11) <= q_cap
    {
        (true, false)
    } else if (live0 + (w + lzt_max + guard) + (w + guard) + twopass_peak) <= q_cap {
        (false, true)
    } else {
        (false, false)
    };

    if use_fused {
        let a_pl_col = b.alloc_n(b_step);
        let b_pl_col = b.alloc_n(b_step);
        let (v_storage, u_ext, dw_ext) = if use_direct_v {
            let p_buf = b.alloc_n(w + lzt_max + guard);
            let u_ext = b.alloc_n(w + guard);
            let dw_ext = b.alloc_n(w + guard);
            prep_all(b, &p_buf, &u_ext, Some(&dw_ext), false);
            (p_buf, u_ext, dw_ext)
        } else {
            let v_reg = b.alloc_n(w);
            do_v(b, &v_reg);
            let u_ext = b.alloc_n(w + guard);
            let dw_ext = b.alloc_n(w + guard);
            prep_udw_shared(b, &u_ext, &dw_ext, false);
            (v_reg, u_ext, dw_ext)
        };
        let v_reg: &[QubitId] = if use_direct_v {
            &v_storage[guard + lzt_max..guard + lzt_max + w]
        } else {
            &v_storage
        };
        let u_reg = &u_ext[guard..];
        let dw_reg = &dw_ext[guard..];

        let b_p = b.alloc_n(b_step);
        let d_p = b.alloc_n(b_step);
        let a_pl = b.alloc_n(b_step);
        let b_pl = b.alloc_n(b_step);
        let m_par_p = b.alloc();
        let ok = b.alloc_n(m_lim);
        let q_tmp = b.alloc_n(b_step);
        let e_hist: Vec<Vec<QubitId>> = (0..m_lim).map(|s| b.alloc_n(fib_e_bits(b_step, s))).collect();
        let v_nz = b.alloc();
        let g_run = b.alloc();
        let g_undo = b.alloc();
        let tmp = b.alloc();
        let u_ge_v = g_undo;

        let y_ovf_p1 = if y_ovf_ext.is_none() { b.alloc_n(b_step) } else { vec![] };
        let y_ovf_ref: &[QubitId] = y_ovf_ext.unwrap_or(&y_ovf_p1);
        let mut y_p1 = Vec::with_capacity(ti);
        y_p1.extend_from_slice(y_base);
        y_p1.extend_from_slice(y_ovf_ref);
        let ck_w = 28usize;
        let ck_sh = ti.saturating_sub(ck_w);
        let ti_hi_bits = ti - ck_sh;
        let th_prev = &y_p1[ck_sh..ti];
        let th_cur = &q_reg[ck_sh..ti];
        let th_ovf = b.alloc_n(b_step);
        let mut th_ext = Vec::with_capacity(ti_hi_bits + b_step);
        th_ext.extend_from_slice(th_prev);
        th_ext.extend_from_slice(&th_ovf);

        let pf_extra = b.alloc_n(extra_pool(b, q_cap, 0, 256).max(pf_min));
        let mut pf_pool = pool.to_vec();
        pf_pool.extend_from_slice(&pf_extra);
        let base_pool = &pf_pool;

        b.begin();
        b.cx(step0_ok, d_p[0]);

        for s in 0..m_lim {
            let qs_w = fib_e_bits(b_step, s);
            let q_sl = &q_tmp[..qs_w];
            let mut s_pool = Vec::with_capacity(base_pool.len() + (b_step - qs_w) + e_fib);
            s_pool.extend_from_slice(base_pool);
            s_pool.extend_from_slice(&q_tmp[qs_w..]);
            for future_e in &e_hist[s + 1..] {
                s_pool.extend_from_slice(future_e);
            }
            let pool = &s_pool;
            let prev_ok = if s == 0 { step0_ok } else { ok[s - 1] };
            nz_probe(b, v_reg, v_nz, None, p_reg);
            b.and_c(prev_ok, v_nz, g_run);

            div_rem_nr(b, u_reg, v_reg, q_sl, Some(g_run), c0, h, pool, p_reg);
            add_prod_signed(b, &th_ext, th_cur, q_sl, false, c0, h, pool, p_reg);

            ge_probe(b, u_reg, v_reg, u_ge_v, None, c0, p_reg);
            nz_probe(b, q_sl, tmp, None, p_reg);
            let mut ctrls = Vec::with_capacity(3 + th_ovf.len());
            ctrls.push(g_run);
            b.x(u_ge_v); ctrls.push(u_ge_v);
            ctrls.push(tmp);
            for &q in &th_ovf { b.x(q); ctrls.push(q); }
            mcx_dirty(b, &ctrls, ok[s], p_reg);
            for &q in &th_ovf { b.x(q); }
            b.x(u_ge_v);
            nz_probe(b, q_sl, tmp, None, p_reg);
            ge_probe(b, u_reg, v_reg, u_ge_v, None, c0, p_reg);

            b.x(ok[s]);
            b.and_c(g_run, ok[s], g_undo);
            b.x(ok[s]);
            if qs_w >= 3 && pool.len() >= qs_w + 3 {
                let gq = &pool[..qs_w];
                let p_sub = &pool[qs_w..];
                for i in 0..qs_w { b.and_c(g_undo, q_sl[i], gq[i]); }
                add_prod_signed(b, &th_ext, th_cur, gq, true, c0, h, p_sub, p_reg);
                for i in (0..qs_w).rev() { b.and_u(g_undo, q_sl[i], gq[i]); }
            } else {
                for (k, &qk) in q_sl.iter().enumerate() {
                    if k < th_ext.len() {
                        let nm = th_cur.len().min(th_ext.len() - k);
                        b.and_c(g_undo, qk, tmp);
                        csub_fast(b, tmp, &th_ext[k..], &th_cur[..nm], th_ext.len(), c0, h, pool, p_reg);
                        b.and_u(g_undo, qk, tmp);
                    }
                }
            }
            div_rem_nr_inv(b, u_reg, v_reg, q_sl, Some(g_undo), c0, h, pool, p_reg);
            b.x(ok[s]);
            b.and_u(g_run, ok[s], g_undo);
            b.x(ok[s]);

            b.and_u(prev_ok, v_nz, g_run);
            nz_probe(b, v_reg, v_nz, None, p_reg);

            // Payload step gated directly on ok[s] (ZERO Pass 2, ZERO rejected payload steps!)
            div_rem_nr(b, dw_reg, v_reg, &e_hist[s], Some(ok[s]), c0, h, pool, p_reg);
            if s > 0 {
                add_prod_signed(b, &b_pl, &a_pl, q_sl, false, c0, h, pool, p_reg);
            }
            let eh = &e_hist[s];
            add_uncontrolled_tail(b, false, &b_pl[..eh.len()], eh, &b_pl[eh.len()..], c0, h, pool, p_reg);

            if s == 0 {
                cswap_regs(b, ok[0], &b_p, q_sl);
            } else if s == 1 {
                let mut d_ctrls = Vec::with_capacity(b_step);
                d_ctrls.push(ok[1]);
                for &q in &d_p[1..] { b.x(q); d_ctrls.push(q); }
                mcx_dirty(b, &d_ctrls, tmp, p_reg);
                for &q in &d_p[1..] { b.x(q); }
                b.cx(tmp, b_p[0]);
                div_rem_nr_inv(b, &b_p, &d_p, q_sl, Some(ok[1]), c0, h, pool, p_reg);
                add_const_u64(b, &b_p, 1, Some(tmp), false, p_reg);
                let mut d_ctrls2 = Vec::with_capacity(b_step);
                d_ctrls2.push(ok[1]);
                for &q in &d_p[1..] { b.x(q); d_ctrls2.push(q); }
                mcx_dirty(b, &d_ctrls2, tmp, p_reg);
                for &q in &d_p[1..] { b.x(q); }
            } else {
                div_rem_nr_inv(b, &b_p, &d_p, q_sl, Some(ok[s]), c0, h, pool, p_reg);
            }

            cswap_regs(b, ok[s], u_reg, v_reg);
            cswap_regs(b, ok[s], th_prev, th_cur);
            cswap_regs(b, ok[s], &b_p, &d_p);
            cswap_regs(b, ok[s], &a_pl, &b_pl);
            b.cx(ok[s], m_par_p);
        }

        let part_fused = b.end();
        b.play(&part_fused, false);
        for i in 0..b_step {
            b.cx(b_p[i], a_col[i]);
            b.cx(d_p[i], c_col[i]);
            b.cx(a_pl[i], a_pl_col[i]);
            b.cx(b_pl[i], b_pl_col[i]);
        }
        b.cx(m_par_p, m_par_col);
        b.cx(step0_ok, m_par_col);
        b.play(&part_fused, true);

        b.free_n(&pf_extra);
        b.free_n(&th_ovf);
        b.free_n(&y_ovf_p1);
        b.free(tmp);
        b.free(g_undo);
        b.free(g_run);
        b.free(v_nz);
        for eh in e_hist.iter().rev() { b.free_n(eh); }
        b.free_n(&q_tmp);
        b.free_n(&ok);
        b.free(m_par_p);
        b.free_n(&b_pl);
        b.free_n(&a_pl);
        b.free_n(&d_p);
        b.free_n(&b_p);

        if use_direct_v {
            prep_all(b, &v_storage, &u_ext, Some(&dw_ext), true);
            b.free_n(&dw_ext);
            b.free_n(&u_ext);
            b.free_n(&v_storage);
        } else {
            prep_udw_shared(b, &u_ext, &dw_ext, true);
            b.free_n(&dw_ext);
            b.free_n(&u_ext);
            do_v(b, &v_storage);
            b.free_n(&v_storage);
        }
        return (a_pl_col, b_pl_col);
    }

    // Two-pass path (B == 2 decoded Pass 2 OR tight Q): still uses direct_v + shared prep when slack permits!
    let (v_storage, u_ext) = if use_direct_v {
        let p_buf = b.alloc_n(w + lzt_max + guard);
        let u_ext = b.alloc_n(w + guard);
        prep_all(b, &p_buf, &u_ext, None, false);
        (p_buf, u_ext)
    } else {
        let v_reg = b.alloc_n(w);
        do_v(b, &v_reg);
        let u_ext = b.alloc_n(w + guard);
        u_prep(b, &u_ext, false);
        (v_reg, u_ext)
    };
    let v_reg: &[QubitId] = if use_direct_v {
        &v_storage[guard + lzt_max..guard + lzt_max + w]
    } else {
        &v_storage
    };
    let u_reg = &u_ext[guard..];

    // === PASS 1: Compute (a_col, c_col, m_par_col) with running (th_prev, th_cur) — ZERO dw/e_hist/a_pl/b_pl! ===
    {
        let b_p = b.alloc_n(b_step);
        let d_p = b.alloc_n(b_step);
        let m_par_p = b.alloc();
        let ok = b.alloc_n(m_lim);
        let q_tmp = b.alloc_n(b_step);
        let v_nz = b.alloc();
        let g_run = b.alloc();
        let g_undo = b.alloc();
        let tmp = b.alloc();
        let u_ge_v = g_undo;

        // Zero-allocation in-place top-slice (th_prev, th_cur) directly on (y_base + y_ovf_p1, q_reg) (-50 Q!)
        // y_ovf_p1 is freed BEFORE Pass 2 -> saves -b_step Q at Pass 2 peak!
        let y_ovf_p1 = if y_ovf_ext.is_none() { b.alloc_n(b_step) } else { vec![] };
        let y_ovf_ref: &[QubitId] = y_ovf_ext.unwrap_or(&y_ovf_p1);
        let mut y_p1 = Vec::with_capacity(ti);
        y_p1.extend_from_slice(y_base);
        y_p1.extend_from_slice(y_ovf_ref);
        let ck_w = 28usize;
        let ck_sh = ti.saturating_sub(ck_w);
        let ti_hi_bits = ti - ck_sh;
        let th_prev = &y_p1[ck_sh..ti];
        let th_cur = &q_reg[ck_sh..ti];
        let th_ovf = b.alloc_n(b_step);
        let mut th_ext = Vec::with_capacity(ti_hi_bits + b_step);
        th_ext.extend_from_slice(th_prev);
        th_ext.extend_from_slice(&th_ovf);

        let p1_extra = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, 256).max(1));
        let mut p1_pool = pool.to_vec();
        p1_pool.extend_from_slice(&p1_extra);
        let base_p1_pool = &p1_pool;

        b.begin();
        b.cx(step0_ok, d_p[0]);

        for s in 0..m_lim {
            let qs_w = fib_e_bits(b_step, s);
            let q_sl = &q_tmp[..qs_w];
            let mut s_pool = Vec::with_capacity(base_p1_pool.len() + b_step - qs_w);
            s_pool.extend_from_slice(base_p1_pool);
            s_pool.extend_from_slice(&q_tmp[qs_w..]);
            let pool = &s_pool;
            let use_nr_s = pool.len() >= qs_w + 2;
            let prev_ok = if s == 0 { step0_ok } else { ok[s - 1] };
            nz_probe(b, &v_reg, v_nz, None, p_reg);
            b.and_c(prev_ok, v_nz, g_run);

            if use_nr_s {
                div_rem_nr(b, &u_reg, &v_reg, q_sl, Some(g_run), c0, h, pool, p_reg);
            } else {
                div_rem_fixed(b, &u_reg, &v_reg, q_sl, Some(g_run), c0, h, pool, p_reg);
            }
            add_prod_signed(b, &th_ext, th_cur, q_sl, false, c0, h, pool, p_reg);

            ge_probe(b, &u_reg, &v_reg, u_ge_v, None, c0, p_reg);
            nz_probe(b, q_sl, tmp, None, p_reg);
            let mut ctrls = Vec::with_capacity(3 + th_ovf.len());
            ctrls.push(g_run);
            b.x(u_ge_v); ctrls.push(u_ge_v);
            ctrls.push(tmp);
            for &q in &th_ovf { b.x(q); ctrls.push(q); }
            mcx_dirty(b, &ctrls, ok[s], p_reg);
            for &q in &th_ovf { b.x(q); }
            b.x(u_ge_v);
            nz_probe(b, q_sl, tmp, None, p_reg);
            ge_probe(b, &u_reg, &v_reg, u_ge_v, None, c0, p_reg);

            b.x(ok[s]);
            b.and_c(g_run, ok[s], g_undo);
            b.x(ok[s]);
            if qs_w >= 3 && pool.len() >= qs_w + 3 {
                let gq = &pool[..qs_w];
                let p_sub = &pool[qs_w..];
                for i in 0..qs_w { b.and_c(g_undo, q_sl[i], gq[i]); }
                add_prod_signed(b, &th_ext, th_cur, gq, true, c0, h, p_sub, p_reg);
                for i in (0..qs_w).rev() { b.and_u(g_undo, q_sl[i], gq[i]); }
            } else {
                for (k, &qk) in q_sl.iter().enumerate() {
                    if k < th_ext.len() {
                        let nm = th_cur.len().min(th_ext.len() - k);
                        b.and_c(g_undo, qk, tmp);
                        csub_fast(b, tmp, &th_ext[k..], &th_cur[..nm], th_ext.len(), c0, h, pool, p_reg);
                        b.and_u(g_undo, qk, tmp);
                    }
                }
            }
            if use_nr_s {
                div_rem_nr_inv(b, &u_reg, &v_reg, q_sl, Some(g_undo), c0, h, pool, p_reg);
            } else {
                div_rem_inv(b, &u_reg, &v_reg, q_sl, Some(g_undo), c0, h, pool, p_reg);
            }
            b.x(ok[s]);
            b.and_u(g_run, ok[s], g_undo);
            b.x(ok[s]);

            b.and_u(prev_ok, v_nz, g_run);
            nz_probe(b, &v_reg, v_nz, None, p_reg);

            if s == 0 {
                cswap_regs(b, ok[0], &b_p, q_sl);
            } else if s == 1 {
                let mut d_ctrls = Vec::with_capacity(b_step);
                d_ctrls.push(ok[1]);
                for &q in &d_p[1..] { b.x(q); d_ctrls.push(q); }
                mcx_dirty(b, &d_ctrls, tmp, p_reg);
                for &q in &d_p[1..] { b.x(q); }
                b.cx(tmp, b_p[0]);
                if use_nr_s {
                    div_rem_nr_inv(b, &b_p, &d_p, q_sl, Some(ok[1]), c0, h, pool, p_reg);
                } else {
                    div_rem_inv(b, &b_p, &d_p, q_sl, Some(ok[1]), c0, h, pool, p_reg);
                }
                add_const_u64(b, &b_p, 1, Some(tmp), false, p_reg);
                let mut d_ctrls2 = Vec::with_capacity(b_step);
                d_ctrls2.push(ok[1]);
                for &q in &d_p[1..] { b.x(q); d_ctrls2.push(q); }
                mcx_dirty(b, &d_ctrls2, tmp, p_reg);
                for &q in &d_p[1..] { b.x(q); }
            } else {
                if use_nr_s {
                    div_rem_nr_inv(b, &b_p, &d_p, q_sl, Some(ok[s]), c0, h, pool, p_reg);
                } else {
                    div_rem_inv(b, &b_p, &d_p, q_sl, Some(ok[s]), c0, h, pool, p_reg);
                }
            }

            cswap_regs(b, ok[s], &u_reg, &v_reg);
            cswap_regs(b, ok[s], th_prev, th_cur);
            cswap_regs(b, ok[s], &b_p, &d_p);
            b.cx(ok[s], m_par_p);
        }

        let part1 = b.end();
        b.play(&part1, false);
        for i in 0..b_step {
            b.cx(b_p[i], a_col[i]);
            b.cx(d_p[i], c_col[i]);
        }
        b.cx(m_par_p, m_par_col);
        b.cx(step0_ok, m_par_col);
        b.play(&part1, true);

        b.free_n(&p1_extra);
        b.free_n(&th_ovf);
        b.free_n(&y_ovf_p1);
        b.free(tmp);
        b.free(g_undo);
        b.free(g_run);
        b.free(v_nz);
        b.free_n(&q_tmp);
        b.free_n(&ok);
        b.free(m_par_p);
        b.free_n(&d_p);
        b.free_n(&b_p);
    }

    // === PASS 2: Compute (a_pl_col, b_pl_col) guided by (a_col, c_col) — ZERO th/g_undo/u_ge_v, direct dw_ext! ===
    let a_pl_col = b.alloc_n(b_step);
    let b_pl_col = b.alloc_n(b_step);
    if b_step == 2 && m_lim == 3 {
        // Exact 7-case decoded B=2 Pass 2: ZERO u//v division, ZERO b_p/d_p/q_tmp/a_pl/b_pl -> -10 Q & ~15k T/col!
        let dw_ext = b.alloc_n(w + guard);
        dw_prep(b, &dw_ext, false);
        let dw_reg = &dw_ext[guard..];

        let ok0 = b.alloc();
        let ok1 = b.alloc();
        let ok2 = b.alloc();
        let q0_2 = b.alloc();
        let e0 = b.alloc_n(2);
        let e1 = b.alloc_n(2);
        let e2 = b.alloc();
        let p2_extra = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, 256).max(3));
        let mut p2_pool = pool.to_vec();
        p2_pool.extend_from_slice(&p2_extra);
        let pool = &p2_pool;

        b.begin();
        // ok0 = [a_col != 0] = !( !a0 & !a1 )
        b.x(a_col[0]); b.x(a_col[1]);
        b.and_c(a_col[0], a_col[1], ok0);
        b.x(ok0);
        b.x(a_col[0]); b.x(a_col[1]);
        // ok1 = a1 ^ (a0 & m_par_col), ok2 = a1 & !m_par_col, q0_2 = a1 & m_par_col
        b.and_c(a_col[0], m_par_col, ok1);
        b.cx(a_col[1], ok1);
        b.x(m_par_col);
        b.and_c(a_col[1], m_par_col, ok2);
        b.x(m_par_col);
        b.and_c(a_col[1], m_par_col, q0_2);

        // Step 0: e0 = dw // v (gated on ok0; e1 + e2 are |0> so pool gets +3 clean wires!)
        let mut p2_e0 = pool.to_vec();
        p2_e0.extend_from_slice(&e1);
        p2_e0.push(e2);
        div_rem_nr(b, dw_reg, &v_reg, &e0, Some(ok0), c0, h, &p2_e0, p_reg);

        // Compute v1 = u - q0 * v in u_reg (q0 = 1 if ok1 ^ q0_2, q0 = 2 if q0_2)
        b.cx(q0_2, ok1);
        csub_fast(b, ok1, &u_reg, &v_reg, w, c0, h, &p2_e0, p_reg);
        b.cx(q0_2, ok1);
        csub_fast(b, q0_2, &u_reg[1..], &v_reg[..w - 1], w - 1, c0, h, &p2_e0, p_reg);

        // Step 1: e1 = dw // v1 (gated on ok1; e2 is |0> so pool gets +1 clean wire -> >= 4!)
        let mut p2_e1 = pool.to_vec();
        p2_e1.push(e2);
        div_rem_nr(b, dw_reg, &u_reg, &e1, Some(ok1), c0, h, &p2_e1, p_reg);

        // Step 2 (case 7 only, ok2 == 1): v2 = v - v1 in v_reg, e2 = [dw >= v2] (1-bit!)
        csub_fast(b, ok2, &v_reg, &u_reg, w, c0, h, pool, p_reg);
        ge_probe(b, dw_reg, &v_reg, e2, Some(ok2), c0, p_reg);

        let part2 = b.end();
        b.play(&part2, false);

        // Copy b_pl_col = ok1 ? (e0 + ok2 * e1[0]) : 0
        b.ccx(ok1, e0[0], b_pl_col[0]);
        b.ccx(ok1, e0[1], b_pl_col[1]);
        b.and_c(ok2, e1[0], pool[0]);
        b.ccx(pool[0], b_pl_col[0], b_pl_col[1]);
        b.cx(pool[0], b_pl_col[0]);
        b.and_u(ok2, e1[0], pool[0]);

        // Copy a_pl_col = (dbl ? 2*e0 : e0) + e1 + e2 (mod 4), where dbl = ok2 ^ (a0 & c0 & c1 & m_par_col)
        b.and_c(a_col[0], m_par_col, pool[1]);
        b.and_c(c_col[0], c_col[1], pool[2]);
        b.and_c(pool[1], pool[2], pool[0]);
        b.cx(ok2, pool[0]);
        b.cx(e0[0], a_pl_col[0]);
        b.cx(e0[1], a_pl_col[1]);
        b.ccx(pool[0], e0[0], a_pl_col[0]);
        b.ccx(pool[0], e0[0], a_pl_col[1]);
        b.cx(ok2, pool[0]);
        b.and_u(pool[1], pool[2], pool[0]);
        b.and_u(c_col[0], c_col[1], pool[2]);
        b.and_u(a_col[0], m_par_col, pool[1]);
        b.ccx(e1[0], a_pl_col[0], a_pl_col[1]);
        b.cx(e1[0], a_pl_col[0]);
        b.cx(e1[1], a_pl_col[1]);
        b.ccx(e2, a_pl_col[0], a_pl_col[1]);
        b.cx(e2, a_pl_col[0]);

        b.play(&part2, true);

        b.free_n(&p2_extra);
        b.free(e2);
        b.free_n(&e1);
        b.free_n(&e0);
        b.free(q0_2);
        b.free(ok2);
        b.free(ok1);
        b.free(ok0);

        dw_prep(b, &dw_ext, true);
        b.free_n(&dw_ext);
    } else {
        let dw_ext = b.alloc_n(w + guard);
        dw_prep(b, &dw_ext, false);
        let dw_reg = &dw_ext[guard..];

        let b_p = b.alloc_n(b_step);
        let d_p = b.alloc_n(b_step);
        let a_pl = b.alloc_n(b_step);
        let b_pl = b.alloc_n(b_step);
        let ok = b.alloc_n(m_lim);
        let q_tmp = b.alloc_n(b_step);
        let e_hist: Vec<Vec<QubitId>> = (0..m_lim).map(|s| b.alloc_n(fib_e_bits(b_step, s))).collect();
        let tmp = b.alloc();

        let p2_extra = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, 256).max(pf_min));
        let mut p2_pool = pool.to_vec();
        p2_pool.extend_from_slice(&p2_extra);
        let base_p2_pool = &p2_pool;

        b.begin();
        b.cx(step0_ok, d_p[0]);

        for s in 0..m_lim {
            let qs_w = fib_e_bits(b_step, s);
            let q_sl = &q_tmp[..qs_w];
            let mut s_pool = Vec::with_capacity(base_p2_pool.len() + (b_step - qs_w) + e_fib);
            s_pool.extend_from_slice(base_p2_pool);
            s_pool.extend_from_slice(&q_tmp[qs_w..]);
            for future_e in &e_hist[s + 1..] {
                s_pool.extend_from_slice(future_e);
            }
            let pool = &s_pool;
            let prev_ok = if s == 0 { step0_ok } else { ok[s - 1] };
            // ok[s] = prev_ok & !([b_p == a_col] & [d_p == c_col])
            for i in 0..b_step {
                b.cx(a_col[i], b_p[i]);
                b.cx(c_col[i], d_p[i]);
            }
            b.cx(prev_ok, ok[s]);
            let mut eq_ctrls = Vec::with_capacity(1 + 2 * b_step);
            eq_ctrls.push(prev_ok);
            for &q in &b_p { b.x(q); eq_ctrls.push(q); }
            for &q in &d_p { b.x(q); eq_ctrls.push(q); }
            mcx_dirty(b, &eq_ctrls, ok[s], p_reg);
            for &q in &d_p { b.x(q); }
            for &q in &b_p { b.x(q); }
            for i in 0..b_step {
                b.cx(a_col[i], b_p[i]);
                b.cx(c_col[i], d_p[i]);
            }

            // Divide u // v and dw // v gated directly on ok[s] (no rejected steps to undo!)
            div_rem_nr(b, &u_reg, &v_reg, q_sl, Some(ok[s]), c0, h, pool, p_reg);
            div_rem_nr(b, &dw_reg, &v_reg, &e_hist[s], Some(ok[s]), c0, h, pool, p_reg);

            if s > 0 {
                for (k, &qk) in q_sl.iter().enumerate() {
                    if k < b_step {
                        let nm = b_step - k;
                        cadd_fast(b, qk, &b_pl[k..], &a_pl[..nm], b_step, c0, h, pool, p_reg);
                    }
                }
            }
            cadd_fast(b, ok[s], &b_pl, &e_hist[s], b_step, c0, h, pool, p_reg);

            // Update (b_p, d_p) and erase q_sl -> |0>
            if s == 0 {
                cswap_regs(b, ok[0], &b_p, q_sl);
            } else if s == 1 {
                let mut d_ctrls = Vec::with_capacity(b_step);
                d_ctrls.push(ok[1]);
                for &q in &d_p[1..] { b.x(q); d_ctrls.push(q); }
                mcx_dirty(b, &d_ctrls, tmp, p_reg);
                for &q in &d_p[1..] { b.x(q); }
                b.cx(tmp, b_p[0]);
                div_rem_nr_inv(b, &b_p, &d_p, q_sl, Some(ok[1]), c0, h, pool, p_reg);
                add_const_u64(b, &b_p, 1, Some(tmp), false, p_reg);
                let mut d_ctrls2 = Vec::with_capacity(b_step);
                d_ctrls2.push(ok[1]);
                for &q in &d_p[1..] { b.x(q); d_ctrls2.push(q); }
                mcx_dirty(b, &d_ctrls2, tmp, p_reg);
                for &q in &d_p[1..] { b.x(q); }
            } else {
                div_rem_nr_inv(b, &b_p, &d_p, q_sl, Some(ok[s]), c0, h, pool, p_reg);
            }

            cswap_regs(b, ok[s], &u_reg, &v_reg);
            cswap_regs(b, ok[s], &b_p, &d_p);
            cswap_regs(b, ok[s], &a_pl, &b_pl);
        }

        let part2 = b.end();
        b.play(&part2, false);
        for i in 0..b_step {
            b.cx(a_pl[i], a_pl_col[i]);
            b.cx(b_pl[i], b_pl_col[i]);
        }
        b.play(&part2, true);

        b.free_n(&p2_extra);
        b.free(tmp);
        for eh in e_hist.iter().rev() { b.free_n(eh); }
        b.free_n(&q_tmp);
        b.free_n(&ok);
        b.free_n(&b_pl);
        b.free_n(&a_pl);
        b.free_n(&d_p);
        b.free_n(&b_p);

        dw_prep(b, &dw_ext, true);
        b.free_n(&dw_ext);
    }

    if use_direct_v {
        prep_all(b, &v_storage, &u_ext, None, true);
        b.free_n(&u_ext);
        b.free_n(&v_storage);
    } else {
        u_prep(b, &u_ext, true);
        b.free_n(&u_ext);
        do_v(b, &v_storage);
        b.free_n(&v_storage);
    }
    (a_pl_col, b_pl_col)
}

/// Stage 5 of `h_col_pl`: exact in-place reverse Euclid on `(q_sl = t_{jp}, y_sl = t_{jp-1})`
/// AND simultaneous `L`-only unwind on `(l_work, l_sign)` stopping at `y_sl < Tprev`
/// -> erases `(a_col, c_col, m_par_col, a_pl_col, b_pl_col)` to `|0>`, then restores `(q_sl, y_sl, l_work, l_sign)`!
pub fn stage5_reverse_euclid_uncompute_pl(
    b: &mut B,
    q_reg: &[QubitId],    // len ti, holds t_{jp}
    y_reg: &[QubitId],    // len ti, holds t_{jp-1}
    l_work: &[QubitId],   // len ti + 2, holds |L_{jp-1}|
    l_sign: QubitId,      // sign bit of L_{jp-1}
    sign_lane: QubitId,   // holds (jp - 1) & 1
    tprev: usize,
    ti: usize,
    b_step: usize,
    m_lim: usize,
    a_col: &[QubitId],
    c_col: &[QubitId],
    m_par_col: QubitId,
    a_pl_col: &[QubitId],
    b_pl_col: &[QubitId],
    tie_mode: TieMode,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty_l: &[QubitId], // len >= ti + 5, disjoint from q_reg, y_reg, l_work, l_sign, pool, c0, h
) {
    let tprev_cut = if tprev > 0 { tprev } else { 1 };
    let mut l_ext: Vec<QubitId> = Vec::with_capacity(ti + 3);
    l_ext.extend_from_slice(l_work);
    l_ext.push(l_sign);

    // Hoist k_odd_q probe BEFORE allocating ra..rd/e_hist to save 24+ Q!
    let k_odd_q = if tie_mode == TieMode::ExactFromLowProbe { Some(b.alloc()) } else { None };
    if let Some(kq) = k_odd_q {
        let p_lp = b.alloc_n(extra_pool(b, lehmer_q_cap(), 6 * q_reg.len() + 38, 32).max(1));
        low_euclid_parity_probe(b, q_reg, y_reg, kq, c0, h, &p_lp, dirty_l);
        b.free_n(&p_lp);
    }
    let ra = b.alloc_n(b_step);
    let rb = b.alloc_n(b_step);
    let rc = b.alloc_n(b_step);
    let rd = b.alloc_n(b_step);
    let a_rec = b.alloc_n(b_step);
    let b_rec = b.alloc_n(b_step);
    let m_par_s5 = b.alloc();
    let s_cur_neg = b.alloc();
    let ok = b.alloc_n(m_lim);
    let q_tmp = b.alloc_n(b_step);
    let e_hist: Vec<Vec<QubitId>> = (0..m_lim).map(|s| b.alloc_n(fib_e_bits(b_step, s))).collect();
    let q_ge = b.alloc();
    let g_tmp = b.alloc();
    let x_new = b.alloc_n(b_step + 2);
    let x_cur = b.alloc_n(b_step + 2);
    let mut s5_min = 1usize;
    for s in 0..m_lim {
        let qs_w = fib_e_bits(b_step, s);
        let future_e: usize = (s + 1..m_lim).map(|k| fib_e_bits(b_step, k)).sum();
        let free_s = (b_step - qs_w) + future_e;
        s5_min = s5_min.max((qs_w + 2).saturating_sub(free_s));
    }
    let s5_extra = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, 256).max(s5_min));
    let mut s5_pool = pool.to_vec();
    s5_pool.extend_from_slice(&s5_extra);
    let base_s5_pool = &s5_pool;

    b.begin();
    // Convert (l_work, l_sign) to two's complement l_ext ONCE, then maintain M_k = s_k * L_k (halves neg_mod2k calls!)
    neg_mod2k(b, l_work, Some(l_sign), dirty_l);
    // s_cur_neg = 1 ^ sign_lane -> 0 iff k = jp - 1 has s_cur == +1, 1 iff -1!
    b.cx(sign_lane, s_cur_neg);
    b.x(s_cur_neg);
    neg_mod2k(b, &l_ext, Some(s_cur_neg), dirty_l);
    // Init R = [[1, 0], [0, 1]]: ra = 1, rb = 0, rc = 0, rd = 1
    b.x(ra[0]);
    b.x(rd[0]);

    for s in 0..m_lim {
        let qs_w = fib_e_bits(b_step, s);
        let q_sl = &q_tmp[..qs_w];
        let mut s_pool = Vec::with_capacity(base_s5_pool.len() + (b_step - qs_w) + 32);
        s_pool.extend_from_slice(base_s5_pool);
        s_pool.extend_from_slice(&q_tmp[qs_w..]);
        for future_e in &e_hist[s + 1..] {
            s_pool.extend_from_slice(future_e);
        }
        let pool = &s_pool;
        // ok[s] = [y_reg >= Tprev]
        nz_probe(b, &y_reg[tprev_cut..], ok[s], None, dirty_l);
        // q_reg = t_{k+1}, y_reg = t_k -> div_rem_nr sets q_reg = t_{k-1}, q_sl = q_k
        div_rem_nr(b, q_reg, y_reg, q_sl, Some(ok[s]), c0, h, pool, dirty_l);

        // Extract e_k AND unwind l_ext: M_k = s_k * L_k -> s_k * L_{k-1} -> M_{k-1} = -s_k * L_{k-1}!
        b.begin();
        csub_fast(b, ok[s], &l_ext, q_reg, ti + 3, c0, h, pool, dirty_l); // - t_{k-1}
        cadd_fast(b, ok[s], &l_ext, y_reg, ti + 3, c0, h, pool, dirty_l); // + t_k
        match tie_mode {
            TieMode::ExactFromParity => {
                b.x(s_cur_neg);
                b.and_c(ok[s], s_cur_neg, g_tmp);
                add_const_u64(b, &l_ext, 1, Some(g_tmp), true, dirty_l); // - tie_bit (= [s_cur_neg == 0])
                b.and_u(ok[s], s_cur_neg, g_tmp);
                b.x(s_cur_neg);
            }
            TieMode::Zero | TieMode::Step0LowProbeOnly | TieMode::Step0ExternalAndUncompute(_) => {}
            TieMode::ExternalParity(kp) => {
                b.and_c(ok[s], kp, g_tmp);
                add_const_u64(b, &l_ext, 1, Some(g_tmp), true, dirty_l);
                b.and_u(ok[s], kp, g_tmp);
            }
            TieMode::ExactFromLowProbe => {
                let kq = k_odd_q.unwrap();
                b.and_c(ok[s], kq, g_tmp);
                add_const_u64(b, &l_ext, 1, Some(g_tmp), true, dirty_l); // - [k is odd]
                b.and_u(ok[s], kq, g_tmp);
            }
        }
        let w_prep = b.end();

        b.play(&w_prep, false);
        // w_nonneg = ok[s] & !l_ext[msb]
        b.x(l_ext[ti + 2]);
        b.and_c(ok[s], l_ext[ti + 2], g_tmp);
        div_rem_nr(b, &l_ext[..ti + 2], y_reg, &e_hist[s], Some(g_tmp), c0, h, pool, dirty_l);
        b.and_u(ok[s], l_ext[ti + 2], g_tmp);
        b.x(l_ext[ti + 2]);
        b.play(&w_prep, true);
        if s + 1 < m_lim {
            neg_mod2k(b, &l_ext, Some(ok[s]), dirty_l);
        }

        // Accumulate A_rec += e_hist[s] * ra, B_rec += e_hist[s] * rc
        add_prod_signed(b, &a_rec, &ra, &e_hist[s], false, c0, h, pool, dirty_l);
        add_prod_signed(b, &b_rec, &rc, &e_hist[s], false, c0, h, pool, dirty_l);

        // Swap (q_reg, y_reg) -> (t_k, t_{k-1})
        cswap_regs(b, ok[s], q_reg, y_reg);
        // Update R: rb += q_sl * ra, rd += q_sl * rc; erase q_sl via X = rd + 2*rb < rc + 2*ra!
        add_prod_signed(b, &rb, &ra, q_sl, false, c0, h, pool, dirty_l);
        add_prod_signed(b, &rd, &rc, q_sl, false, c0, h, pool, dirty_l);
        erase_q_via_lincomb(b, &rd, &rb, &rc, &ra, q_sl, ok[s], &x_new, &x_cur, c0, h, pool, dirty_l);
        cswap_regs(b, ok[s], &ra, &rb);
        cswap_regs(b, ok[s], &rc, &rd);
        b.cx(ok[s], m_par_s5);
        b.cx(ok[s], s_cur_neg);
        if let Some(kq) = k_odd_q { b.cx(ok[s], kq); }
        if let TieMode::ExternalParity(kp) = tie_mode { b.cx(ok[s], kp); }
    }
    let s5_rec = b.end();
    b.play(&s5_rec, false);

    // Erase (a_col = rc, c_col = ra, m_par_col = 1 ^ m_par_s5) gated on q_ge = [q_reg >= Tprev],
    // AND erase (a_pl_col = a_rec, b_pl_col = b_rec)!
    nz_probe(b, &q_reg[tprev_cut..], q_ge, None, dirty_l);
    for i in 0..b_step {
        b.ccx(q_ge, rc[i], a_col[i]);
        b.ccx(q_ge, ra[i], c_col[i]);
        b.cx(a_rec[i], a_pl_col[i]);
        b.cx(b_rec[i], b_pl_col[i]);
    }
    b.cx(q_ge, m_par_col);
    b.ccx(q_ge, m_par_s5, m_par_col);
    nz_probe(b, &q_reg[tprev_cut..], q_ge, None, dirty_l);

    // Play s5_rec backwards -> restores (q_reg, y_reg, l_work, l_sign) and zeroes ALL Stage 5 scratch!
    b.play(&s5_rec, true);

    b.free_n(&s5_extra);
    b.free_n(&x_cur);
    b.free_n(&x_new);
    b.free(g_tmp);
    b.free(q_ge);
    for eh in e_hist.iter().rev() { b.free_n(eh); }
    b.free_n(&q_tmp);
    b.free_n(&ok);
    b.free(s_cur_neg);
    b.free(m_par_s5);
    b.free_n(&b_rec);
    b.free_n(&a_rec);
    b.free_n(&rd);
    b.free_n(&rc);
    b.free_n(&rb);
    b.free_n(&ra);
    if let Some(kq) = k_odd_q {
        let p_lp = b.alloc_n(extra_pool(b, lehmer_q_cap(), 6 * q_reg.len() + 38, 32).max(1));
        low_euclid_parity_probe(b, q_reg, y_reg, kq, c0, h, &p_lp, dirty_l);
        b.free_n(&p_lp);
        b.free(kq);
    }
}

/// Complete Macro-Block Payload Column `h_col_pl` (default `ExactFromParity`, no extra parity lane).
pub fn h_col_pl(
    b: &mut B,
    ring: &[QubitId],  // exact len 256!
    q_reg: &[QubitId], // len >= ti
    p_reg: &[QubitId], // exact len 259!
    cs: &ColSpec,
    sign_lane: QubitId,
) {
    h_col_pl_mode(b, ring, q_reg, p_reg, cs, sign_lane, None, TieMode::ExactFromParity);
}

/// Parameterized Macro-Block Payload Column `h_col_pl_mode`:
///   - `s_parity`: parity lane controlling `s_k` sign of `L` (flipped by `m_par_col`)
///   - `extra_par`: optional second parity lane also flipped by `m_par_col` (tracks `s_y` during `T1`'s `H_pl^{-1}`)
///   - `tie_mode`: `ExactFromParity`, `Zero`, or `ExactFromLowProbe`
pub fn h_col_pl_mode(
    b: &mut B,
    ring: &[QubitId],
    q_reg: &[QubitId],
    p_reg: &[QubitId],
    cs: &ColSpec,
    sign_lane: QubitId,
    extra_par: Option<QubitId>,
    tie_mode: TieMode,
) {
    let w0 = pl_w0_stock(cs.tprev);
    h_col_pl_mode_cfg(b, ring, q_reg, p_reg, cs, sign_lane, extra_par, tie_mode, Step0Mode::Predict(w0), 28, 32, 17);
}

pub fn h_col_pl_mode_cfg(
    b: &mut B,
    ring: &[QubitId],  // exact len 256!
    q_reg: &[QubitId], // len >= ti
    p_reg: &[QubitId], // exact len 259!
    cs: &ColSpec,
    sign_lane: QubitId,
    extra_par: Option<QubitId>,
    tie_mode: TieMode,
    s0_mode: Step0Mode,
    b1_acc_w: usize,
    b1_we: usize,
    pl_lzt_hi: usize,
) {
    assert_eq!(ring.len(), 256);
    assert_eq!(p_reg.len(), 259);
    let (tprev, ti, b_step, w, q0_bits, m_lim, emax, tail) =
        (cs.tprev, cs.ti, cs.b_step, cs.w, cs.q0_bits, cs.m_lim, cs.emax, cs.tail);
    let a_len = 256 - tprev;
    let r_sl: Vec<QubitId> = ring[0..a_len].to_vec();
    let y_base: Vec<QubitId> = (0..tprev).map(|k| ring[255 - k]).collect();
    let q_sl: Vec<QubitId> = q_reg[0..ti].to_vec();
    let d_base: &[QubitId] = &p_reg[0..a_len];
    let l_sign = p_reg[258];

    let c0 = b.alloc();
    let h = b.alloc();

    // dirty_l: disjoint from l_work, l_sign, y_sl, q_sl, pool, c0, h (uses r_sl + d_base -> >= 256 wires!)
    let mut dirty_l: Vec<QubitId> = Vec::with_capacity(2 * a_len);
    dirty_l.extend_from_slice(&r_sl);
    dirty_l.extend_from_slice(d_base);

    let t0 = b.tof;
    // Allocate y_ovf BEFORE Step 1.0 at tprev == 0 (since t_1 = 1 lands in y_ovf[0]!);
    // for B >= 3, ONLY the low (b_step - 2) bits of l_pad survive Step 0 -> defer top 2 bits until AFTER S1.1 (-2 Q at S1.1 peak!).
    let mut y_ovf = if tprev == 0 { b.alloc_n(b_step) } else { vec![] };
    let mut l_pad = if b_step >= 3 { b.alloc_n(b_step - 2) } else { vec![] };

    // --- Stage 1.0: Step 0 on (r, t) + Step 0 (k = j) on (d, L) ---
    let step0_ok = match s0_mode {
        Step0Mode::BSearch(acc_w) => {
            assert_eq!(b_step, 1, "BSearch Step 0 requires b_step == 1");
            assert!(tprev >= 1 && (tie_mode == TieMode::ExactFromParity || tie_mode == TieMode::Zero));
            let audit = lehmer_peak_audit();
            if audit { b.reset_local_peak(); }
            let s0_ok = step0_bsearch_advance(b, &r_sl, &y_base, &q_sl, q0_bits, acc_w, c0, h, p_reg);
            let pk_bs = if audit { b.reset_local_peak() } else { 0 };
            let cap = lehmer_q_cap();
            let lzt_max_est = q0_bits.min(tprev.saturating_sub(1)).min(30);
            let mut dirty_d: Vec<QubitId> = Vec::with_capacity(tprev + ti + tprev + 3);
            dirty_d.extend_from_slice(&y_base);
            dirty_d.extend_from_slice(&q_sl);
            dirty_d.extend_from_slice(&p_reg[a_len..]);
            let d_extra = if dirty_d.len() < q0_bits + 4 { b.alloc_n(q0_bits + 4 - dirty_d.len()) } else { vec![] };
            dirty_d.extend_from_slice(&d_extra);
            let res_p1 = (q0_bits + lzt_max_est + 1).max(lzt_max_est + 12);
            let p_pl1 = b.alloc_n(extra_pool(b, cap, res_p1, 256).max(1));
            let e_j = step0_payload_div_d(
                b, &r_sl, &y_base, p_reg, tprev, q0_bits, s0_ok, c0, h, &p_pl1, &dirty_d, &dirty_l,
            );
            b.free_n(&p_pl1);
            b.free_n(&d_extra);
            let l_pad_local = b.alloc_n(1);
            let p_pl2 = b.alloc_n(extra_pool(b, cap, q0_bits + 2, 256).max(1));
            step0_payload_update_l_after_adv(
                b, &y_base, &q_sl, p_reg, &l_pad_local, e_j,
                tprev, ti, s0_ok, sign_lane, tie_mode, c0, h, &p_pl2, &dirty_l,
            );
            b.free_n(&p_pl2);
            b.free_n(&l_pad_local);
            if audit {
                let pk_pl = b.reset_local_peak();
                if pk_bs.max(pk_pl) >= 680 {
                    eprintln!("  [AUDIT PL S1.0 BSearch t={}->{} q0={} acc={}] bs={} pl={}", tprev, ti, q0_bits, acc_w, pk_bs, pk_pl);
                }
            }
            s0_ok
        }
        Step0Mode::Predict(w0) => {
            let s0_ok = b.alloc();
            step0_predict_and_advance_pl_ex(
                b, &r_sl, &y_base,
                if tprev == 0 { Some(&y_ovf) } else { None },
                &q_sl, p_reg,
                if b_step >= 3 { Some(&l_pad) } else { None },
                tprev, ti, w0, q0_bits, s0_ok, sign_lane, tie_mode, None, c0, h, &dirty_l,
            );
            s0_ok
        }
        Step0Mode::Exact(k_ex, emax_ex, tail_ex) => {
            let s0_ok = b.alloc();
            step0_predict_and_advance_pl_ex(
                b, &r_sl, &y_base,
                if tprev == 0 { Some(&y_ovf) } else { None },
                &q_sl, p_reg,
                if b_step >= 3 { Some(&l_pad) } else { None },
                tprev, ti, 20, q0_bits, s0_ok, sign_lane, tie_mode, Some((k_ex, emax_ex, tail_ex)), c0, h, &dirty_l,
            );
            s0_ok
        }
    };
    let t1 = b.tof; let p1 = b.peak;

    // For B == 1, allocate l_pad now; for B >= 2, defer remaining l_pad (top 2 bits!) AND y_ovf until AFTER S1.1 (-2 Q at S1.1 peak!)
    if b_step == 1 {
        l_pad = b.alloc_n(1);
    }

    // l_work for B == 1 only (rebuilt for B >= 2 after S1.1 allocates remaining l_pad!)
    let mut l_work: Vec<QubitId> = Vec::with_capacity(ti + 2);
    for k in 0..(tprev + 2) { l_work.push(p_reg[257 - k]); }
    l_work.extend_from_slice(&l_pad);

    // === ULTRA-LEAN B == 1 FAST PATH (ZERO Lehmer loop, ZERO Stage 5 reverse Euclid!) ===
    if b_step == 1 {
        if tprev >= 1 { y_ovf = b.alloc_n(1); }
        let mut y_sl: Vec<QubitId> = Vec::with_capacity(ti);
        y_sl.extend_from_slice(&y_base);
        y_sl.extend_from_slice(&y_ovf);
        let mut dirty_d: Vec<QubitId> = Vec::with_capacity(2 * ti + tprev + b_step + 3);
        dirty_d.extend_from_slice(&y_sl);
        dirty_d.extend_from_slice(&q_sl);
        dirty_d.extend_from_slice(&p_reg[a_len..]);
        dirty_d.extend_from_slice(&l_pad);
        let m_p = b.alloc();
        let audit = lehmer_peak_audit();
        if audit { b.reset_local_peak(); }
        // 1. Compute m_p = step0_ok & [y_sl + q_sl < 2^{ti}] & [bit 257 of r_sl * (2*q_sl + y_sl) == 0]
        {
            let sum_ovf = b.alloc();
            let sum_fits = b.alloc();
            let acc_w = b1_acc_w;
            let acc = b.alloc_n(acc_w);
            let p_b1 = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, 256));
            let mut y_ext = Vec::with_capacity(ti + 1);
            y_ext.extend_from_slice(&y_sl);
            y_ext.push(sum_ovf);

            b.begin();
            cadd_fast(b, step0_ok, &y_ext, &q_sl, ti + 1, c0, h, &p_b1, p_reg);
            b.x(sum_ovf);
            b.and_c(step0_ok, sum_ovf, sum_fits);
            b.x(sum_ovf);
            // When sum_fits == 1: y_ext = y_sl + q_sl < 2^{ti} (sum_ovf == 0), so y_ext + q_sl = 2*q_sl + y_sl < 2^{ti+1}!
            cadd_fast(b, sum_fits, &y_ext, &q_sl, ti + 1, c0, h, &p_b1, p_reg);
            top_prod_acc_signed(b, &acc, &r_sl, &y_ext, 258 - acc_w, false, c0, h, &p_b1, p_reg);
            let b1_rec = b.end();

            b.play(&b1_rec, false);
            b.x(acc[acc_w - 1]);
            b.ccx(sum_fits, acc[acc_w - 1], m_p);
            b.x(acc[acc_w - 1]);
            b.play(&b1_rec, true);

            b.free_n(&p_b1);
            b.free_n(&acc);
            b.free(sum_fits);
            b.free(sum_ovf);
        }

        let pk_mp = if audit { b.reset_local_peak() } else { 0 };
        // 2. Compute e_bit = m_p & [d_j * t_j + r_j * t_{j+1} >= p] (Corollary 1c: exact 1-bit payload criterion without r_{j+1}!)
        let e_bit = b.alloc();
        {
            let w_e = b1_we;
            let u_ext = b.alloc_n(w_e + 1); // u_ext[w_e] is overflow bit >= 2^{256}
            let p_e = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, 256));
            let mut dirty_e1: Vec<QubitId> = Vec::with_capacity(ti + tprev + 10);
            dirty_e1.extend_from_slice(&q_sl);
            dirty_e1.extend_from_slice(&p_reg[a_len..]);
            dirty_e1.extend_from_slice(&l_pad);
            let mut dirty_e2: Vec<QubitId> = Vec::with_capacity(a_len + tprev + 10);
            dirty_e2.extend_from_slice(d_base);
            dirty_e2.extend_from_slice(&p_reg[a_len..]);
            dirty_e2.extend_from_slice(&l_pad);

            b.begin();
            top_prod_acc_signed(b, &u_ext, &y_sl, d_base, 256 - w_e, false, c0, h, &p_e, &dirty_e1);
            top_prod_acc_signed(b, &u_ext, &r_sl, &q_sl, 256 - w_e, false, c0, h, &p_e, &dirty_e2);
            let e_rec = b.end();

            b.play(&e_rec, false);
            b.ccx(m_p, u_ext[w_e], e_bit);
            b.play(&e_rec, true);

            b.free_n(&p_e);
            b.free_n(&u_ext);
        }
        let pk_eb = if audit { b.reset_local_peak() } else { 0 };

        let ez = b.alloc_n(5);
        let tmp = b.alloc();
        let g_and = b.alloc();
        let d_sgn = b.alloc();
        let z_pad = b.alloc_n(emax);
        let full_pool = b.alloc_n(extra_pool(b, lehmer_q_cap(), 1, 256));
        let mut z_ext = Vec::with_capacity(a_len + emax);
        z_ext.extend_from_slice(&r_sl);
        z_ext.extend_from_slice(&z_pad);
        let mut d_ext = Vec::with_capacity(a_len + 1);
        d_ext.extend_from_slice(d_base);
        d_ext.push(d_sgn);
        let mut map_dirty: Vec<QubitId> = p_reg.to_vec();
        if map_dirty.len() < z_ext.len() + 2 && q_reg.len() > ti {
            map_dirty.extend_from_slice(&q_reg[ti..]);
        }

        // 3a. Pre-subtract e_bit * r_j from d_ext (Corollary 1b: d_j - e*r_{j+1} = d_j - e*r_j + e*r_{j+2}!)
        csub_fast(b, e_bit, &d_ext, &r_sl, a_len + 1, c0, h, &full_pool, &dirty_d);

        // 3b. Advance (y_sl, q_sl) -> (t_{j+1}, t_{j+2}) controlled on m_p, then ONE SINGLE map_cp_fast_g (r_j -> r_{j+1+m_p})!
        cadd_fast(b, m_p, &y_sl, &q_sl, ti, c0, h, &full_pool, p_reg);
        cswap_regs(b, m_p, &y_sl, &q_sl);

        b.begin();
        neg_mod2k(b, &y_sl, Some(m_p), p_reg);
        cadd_fast(b, m_p, &y_sl, &q_sl, ti, c0, h, &full_pool, p_reg);
        let ytj_rec = b.end();

        b.play(&ytj_rec, false);
        b.x(m_p); // m_par = !m_p (1 if m==1 -> r_{j+1}, 0 if m==2 -> r_{j+2}); c=&[] is literal 1!
        map_cp_fast_g(b, &z_ext, &q_sl, &y_sl, &[], m_p, step0_ok, emax, tail, &ez, tmp, g_and, c0, h, &full_pool, &map_dirty);
        b.x(m_p);
        b.play(&ytj_rec, true);

        // 3c. Post-add e_bit * r_{j+2} to d_ext -> exact d_{j+1}, restoring d_sgn cleanly to |0>!
        cadd_fast(b, e_bit, &d_ext, &r_sl, a_len + 1, c0, h, &full_pool, &dirty_d);

        // Update sign_lane ^= step0_ok (so sign_lane holds parity for step k = j + 1!)
        b.cx(step0_ok, sign_lane);
        if let TieMode::ExternalParity(kp) = tie_mode { b.cx(step0_ok, kp); }

        // 4. Exact 1-bit L update & e_bit erasure (when m_p == 1: y_sl = t_{j+1}, q_sl = t_{j+2} = t_{j+1} + t_j,
        //    so -t_j + t_{j+1} = 2*y_sl - q_sl, and L += s_{j+1} * e_bit * y_sl!)
        {
            let mut l_ext: Vec<QubitId> = Vec::with_capacity(ti + 3);
            l_ext.extend_from_slice(&l_work);
            l_ext.push(l_sign);

            b.begin();
            b.and_c(m_p, l_sign, g_and);
            neg_mod2k(b, &l_work, Some(g_and), &dirty_l);
            b.and_u(m_p, l_sign, g_and);

            b.and_c(m_p, sign_lane, g_and);
            neg_mod2k(b, &l_ext, Some(g_and), &dirty_l);
            b.and_u(m_p, sign_lane, g_and);

            // l_ext += 2 * y_sl - q_sl (= -t_j + t_{j+1} when m_p == 1)
            csub_fast(b, m_p, &l_ext, &q_sl, ti + 3, c0, h, &full_pool, &dirty_l);
            cadd_fast(b, m_p, &l_ext[1..], &y_sl, ti + 2, c0, h, &full_pool, &dirty_l);
            match tie_mode {
                TieMode::ExactFromParity => {
                    b.x(sign_lane);
                    b.and_c(m_p, sign_lane, g_and);
                    add_const_u64(b, &l_ext, 1, Some(g_and), true, &dirty_l);
                    b.and_u(m_p, sign_lane, g_and);
                    b.x(sign_lane);
                }
                TieMode::ExternalParity(kp) => {
                    b.x(kp);
                    b.and_c(m_p, kp, g_and);
                    add_const_u64(b, &l_ext, 1, Some(g_and), true, &dirty_l);
                    b.and_u(m_p, kp, g_and);
                    b.x(kp);
                }
                _ => {}
            }
            let w1_prep = b.end();

            b.play(&w1_prep, false);
            cadd_fast(b, e_bit, &l_ext[..ti + 2], &y_sl, ti + 2, c0, h, &full_pool, &dirty_l);
            // Uncompute e_bit = m_p & !l_ext[msb] & [l_ext[..ti+2] >= y_sl]!
            b.x(l_ext[ti + 2]);
            b.and_c(m_p, l_ext[ti + 2], g_and);
            ge_probe(b, &l_ext[..ti + 2], &y_sl, e_bit, Some(g_and), c0, &dirty_l);
            b.and_u(m_p, l_ext[ti + 2], g_and);
            b.x(l_ext[ti + 2]);
            b.play(&w1_prep, true);
        }

        // Final parity update
        b.cx(m_p, sign_lane);
        if let TieMode::ExternalParity(kp) = tie_mode { b.cx(m_p, kp); }
        if let Some(ep) = extra_par {
            b.cx(step0_ok, ep);
            b.cx(m_p, ep);
        }

        b.free_n(&full_pool);
        b.free_n(&z_pad);
        b.free(d_sgn);
        b.free(g_and);
        b.free(tmp);
        b.free_n(&ez);
        b.free(e_bit);

        // 5. ZERO-HISTORY UNCOMPUTE IN 2 CNOTs!
        b.cx(y_sl[tprev], m_p);
        b.cx(q_sl[tprev], step0_ok);
        b.free(m_p);
        b.free(step0_ok);

        if audit {
            let pk_map = b.reset_local_peak();
            if pk_mp.max(pk_eb).max(pk_map) >= 680 {
                eprintln!("  [AUDIT PL B=1 t={}->{}] mp={} ebit={} map={}", tprev, ti, pk_mp, pk_eb, pk_map);
            }
        }
        if std::env::var("LEHMER_PROF").is_ok() {
            eprintln!("    [PL B=1 PROF tprev={}->{}] S1.0={}T(pk={}) | TOTAL={}T(pk={})", tprev, ti, t1 - t0, p1, b.tof - t0, b.peak);
        }

        b.swap(y_ovf[0], ring[255 - tprev]);
        b.free_n(&l_pad);
        b.free_n(&y_ovf);
        b.free(h);
        b.free(c0);
        return;
    }

    let a_col = b.alloc_n(b_step);
    let c_col = b.alloc_n(b_step);
    let m_par_col = b.alloc();

    let audit = lehmer_peak_audit();
    if audit { b.reset_local_peak(); }
    // --- Stage 1.1: Read-only prediction of (a_col, c_col, m_par_col, A_col, B_col) ---
    let (a_pl_col, b_pl_col) = substep11_predict_only_pl_lzt(
        b, &r_sl, &y_base, if tprev == 0 { Some(&y_ovf) } else { None },
        &q_sl, d_base, p_reg,
        tprev, ti, b_step, w, m_lim, step0_ok,
        &a_col, &c_col, m_par_col, pl_lzt_hi, c0, h, &[],
    );
    let pk_s11 = if audit { b.reset_local_peak() } else { 0 };
    let t2 = b.tof; let p2 = b.peak;

    // Allocate remaining top 2 bits of l_pad AND y_ovf (for tprev >= 1) AFTER S1.1 Pass 2 peak!
    {
        let l_pad_hi = b.alloc_n(b_step - l_pad.len());
        l_pad.extend_from_slice(&l_pad_hi);
        l_work.extend_from_slice(&l_pad_hi);
    }
    if tprev >= 1 {
        y_ovf = b.alloc_n(b_step);
    }
    let mut y_sl: Vec<QubitId> = Vec::with_capacity(ti);
    y_sl.extend_from_slice(&y_base);
    y_sl.extend_from_slice(&y_ovf);
    let mut dirty_d: Vec<QubitId> = Vec::with_capacity(2 * ti + tprev + b_step + 3);
    dirty_d.extend_from_slice(&y_sl);
    dirty_d.extend_from_slice(&q_sl);
    dirty_d.extend_from_slice(&p_reg[a_len..]);
    dirty_d.extend_from_slice(&l_pad);

    // --- Stage 2-4: Direct t_j-Preserving Transport (ZERO qy_to_tj_fast_g forward/inverse, ZERO has_m2, 1.0-T/bit add_prod_signed!) ---
    // Step A: q_sl: t_{j+1} -> t_{jp} = c_col * t_{j+1} + c_p_out * t_j (in-place, y_sl stays t_j!) -> immediately free (a_p_out, c_p_out)!
    // Step B: d_ext <- c_col*d_j - A_col*r_j -> map_cp_fast_g(q_sl=t_{jp}, y_sl=t_j): r_j -> r_{jp} -> d_ext <- (d_ext + k*r_{jp})/c_col!
    // Step C: y_ext: t_j -> t_{jp-1} = ((-1)^{m_par_p}*t_j + a_col*t_{jp}) / c_col -> L update!
    {
        let d_extra = if dirty_d.len() < q0_bits + 4 { b.alloc_n(q0_bits + 4 - dirty_d.len()) } else { vec![] };
        let mut dirty_d_s2 = dirty_d.clone();
        dirty_d_s2.extend_from_slice(&d_extra);
        let dirty_d = &dirty_d_s2;

        let ec_lim = b_step - 1;
        let mut d_mul_dirty: Vec<QubitId> = dirty_d.clone();
        d_mul_dirty.extend_from_slice(&r_sl);

        // Step A: q_sl <- c_col * t_{j+1} + c_p_out * t_j (= t_{jp} < 2^{ti}, exact NO-OP when step0_ok==0 or m==0!)
        // Uses lean c_p-only `compute_c_from_bd` (-55 Q & -55% T vs uncompute_ac_from_bd, zero a_p_out!)
        {
            let c_p_out = b.alloc_n(b_step);
            b.cx(step0_ok, m_par_col); // m_par_col temporarily holds m_par_p = m_par_col ^ step0_ok!
            if b_step == 2 && m_lim == 3 {
                compute_c_from_bd(b, &c_p_out, &a_col, &c_col, m_par_col, step0_ok, m_lim, c0, h, &[], p_reg);
            } else {
                let p_ac = b.alloc_n(extra_pool(b, lehmer_q_cap(), 7 * b_step + m_lim + 7, 64).max(1));
                compute_c_from_bd(b, &c_p_out, &a_col, &c_col, m_par_col, step0_ok, m_lim, c0, h, &p_ac, p_reg);
                b.free_n(&p_ac);
            }
            {
                let ez_a = b.alloc_n(4);
                let tmp_a = b.alloc();
                let g_and_a = b.alloc();
                let p_a = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, 256));
                b.begin();
                v2_probe_g(b, &c_col, &ez_a, ec_lim, Some(step0_ok), tmp_a, &d_mul_dirty);
                let pc_a = b.end();
                b.play(&pc_a, false);
                barrel_rot(b, &c_col, &ez_a, true);
                barrel_rot(b, &q_sl, &ez_a, false);
                mul_odd_small_exact(b, &q_sl, &c_col, None, g_and_a, c0, h, &p_a, p_reg);
                barrel_rot(b, &c_col, &ez_a, false);
                b.play(&pc_a, true);
                add_prod_signed(b, &q_sl, &y_sl, &c_p_out, false, c0, h, &p_a, p_reg);
                b.free_n(&p_a);
                b.free(g_and_a);
                b.free(tmp_a);
                b.free_n(&ez_a);
            }
            if b_step == 2 && m_lim == 3 {
                compute_c_from_bd(b, &c_p_out, &a_col, &c_col, m_par_col, step0_ok, m_lim, c0, h, &[], p_reg);
            } else {
                let p_ac = b.alloc_n(extra_pool(b, lehmer_q_cap(), 7 * b_step + m_lim + 7, 64).max(1));
                compute_c_from_bd(b, &c_p_out, &a_col, &c_col, m_par_col, step0_ok, m_lim, c0, h, &p_ac, p_reg);
                b.free_n(&p_ac);
            }
            b.cx(step0_ok, m_par_col); // restore m_par_col = (jp - j) & 1!
            b.free_n(&c_p_out);
        }

        let ez = b.alloc_n(5);
        let tmp = b.alloc();
        let g_and = b.alloc();
        b.begin();
        v2_probe_g(b, &c_col, &ez[..4], ec_lim, Some(step0_ok), tmp, &d_mul_dirty);
        let pc = b.end();

        // Update global parity
        b.cx(m_par_col, sign_lane);
        if let Some(ep) = extra_par { b.cx(m_par_col, ep); }
        if let TieMode::ExternalParity(kp) = tie_mode { b.cx(m_par_col, kp); }

        // Step B: Theorem 1 payload d transport + ONE direct map_cp_fast_g (q_sl = t_{jp}, y_sl = t_j!)
        {
            let d_pad = b.alloc_n(2 * b_step);
            let mut d_ext = Vec::with_capacity(a_len + 2 * b_step);
            d_ext.extend_from_slice(d_base);
            d_ext.extend_from_slice(&d_pad);

            // 1. Pre-transform d_ext <- c_col * d_j - A_col * r_j (while r_sl == r_j, BEFORE allocating z_pad!)
            {
                let p_d1 = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, 256));
                b.play(&pc, false);
                barrel_rot(b, &c_col, &ez[..4], true);
                barrel_rot(b, &d_ext, &ez[..4], false);
                mul_odd_small_exact(b, &d_ext, &c_col, None, g_and, c0, h, &p_d1, &d_mul_dirty);
                barrel_rot(b, &c_col, &ez[..4], false);
                b.play(&pc, true);
                add_prod_signed(b, &d_ext, &r_sl, &a_pl_col, true, c0, h, &p_d1, &dirty_d);
                b.free_n(&p_d1);
            }

            // 2. ONE SINGLE map_cp_fast_g directly with (q_sl = t_{jp}, y_sl = t_j) — ZERO qy_to_tj_fast_g!
            {
                let z_pad = b.alloc_n(emax);
                let mut z_ext = Vec::with_capacity(a_len + emax);
                z_ext.extend_from_slice(&r_sl);
                z_ext.extend_from_slice(&z_pad);
                let mut map_dirty: Vec<QubitId> = p_reg.to_vec();
                if map_dirty.len() < z_ext.len() + 2 && q_reg.len() > ti {
                    map_dirty.extend_from_slice(&q_reg[ti..]);
                }
                let min_map_pool = (z_ext.len() + 3).saturating_sub(map_dirty.len());
                let p_map = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, 256).max(min_map_pool));
                map_cp_fast_g(b, &z_ext, &q_sl, &y_sl, &c_col, m_par_col, step0_ok, emax, tail, &ez, tmp, g_and, c0, h, &p_map, &map_dirty);
                b.free_n(&p_map);
                b.free_n(&z_pad);
            }

            // 3. Post-transform d_ext <- (d_ext + (A_col * a_col - B_col * c_col) * r_{jp}) / c_col = d_{jp}!
            {
                let kw = 2 * b_step;
                let k_reg = b.alloc_n(kw + 1); // [k_abs(2*b_step), k_sgn(1)]
                let k_sgn = k_reg[kw];
                let p_d2 = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, 256));
                b.begin();
                add_prod_signed(b, &k_reg, &a_pl_col, &a_col, false, c0, h, &p_d2, &dirty_d);
                add_prod_signed(b, &k_reg, &b_pl_col, &c_col, true, c0, h, &p_d2, &dirty_d);
                neg_mod2k(b, &k_reg[..kw], Some(k_sgn), &dirty_d);
                let k_rec = b.end();

                b.play(&k_rec, false);
                for &q in &d_ext { b.cx(k_sgn, q); }
                add_prod_signed(b, &d_ext, &r_sl, &k_reg[..kw], false, c0, h, &p_d2, &dirty_d);
                for &q in &d_ext { b.cx(k_sgn, q); }
                b.play(&k_rec, true);
                b.free_n(&p_d2);
                b.free_n(&k_reg);
            }
            {
                let p_d3 = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, 256));
                b.play(&pc, false);
                barrel_rot(b, &c_col, &ez[..4], true);
                div_odd_small_exact(b, &d_ext, &c_col, None, g_and, c0, h, &p_d3, &d_mul_dirty);
                barrel_rot(b, &d_ext, &ez[..4], true);
                barrel_rot(b, &c_col, &ez[..4], false);
                b.play(&pc, true);
                b.free_n(&p_d3);
            }
            b.free_n(&d_pad);
        }

        // Step C: Transform y_sl: t_j -> t_{jp-1} = ((-1)^{m_par_p} * t_j + a_col * t_{jp}) / c_col!
        {
            let y_pad = b.alloc_n(b_step);
            let mut y_ext = Vec::with_capacity(ti + b_step);
            y_ext.extend_from_slice(&y_sl);
            y_ext.extend_from_slice(&y_pad);
            let p_c = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, 256));

            b.cx(step0_ok, m_par_col); // m_par_col holds m_par_p (0 when step0_ok==0 or m==0!)
            neg_mod2k(b, &y_ext, Some(m_par_col), p_reg);
            b.cx(step0_ok, m_par_col);

            add_prod_signed(b, &y_ext, &q_sl, &a_col, false, c0, h, &p_c, p_reg);

            b.play(&pc, false);
            barrel_rot(b, &c_col, &ez[..4], true);
            div_odd_small_exact(b, &y_ext, &c_col, None, g_and, c0, h, &p_c, p_reg);
            barrel_rot(b, &y_ext, &ez[..4], true);
            barrel_rot(b, &c_col, &ez[..4], false);
            b.play(&pc, true);

            b.free_n(&p_c);
            b.free_n(&y_pad);
        }

        // Step D: Update L_j -> L_{jp-1}: L += s_{jp-1} * (A_col * t_{jp-1} - B_col * t_{jp})
        // (l_prep is self-cancelling when A_col == B_col == 0 -> ZERO has_m2 gating needed!)
        {
            let mut l_ext: Vec<QubitId> = Vec::with_capacity(ti + 3);
            l_ext.extend_from_slice(&l_work);
            l_ext.push(l_sign);
            let p_l = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, 256));

            b.begin();
            neg_mod2k(b, &l_work, Some(l_sign), &dirty_l);
            b.x(sign_lane);
            neg_mod2k(b, &l_ext, Some(sign_lane), &dirty_l);
            b.x(sign_lane);
            let l_prep = b.end();

            b.play(&l_prep, false);
            add_prod_signed(b, &l_ext, &y_sl, &a_pl_col, false, c0, h, &p_l, &dirty_l);
            add_prod_signed(b, &l_ext, &q_sl, &b_pl_col, true, c0, h, &p_l, &dirty_l);
            b.play(&l_prep, true);
            b.free_n(&p_l);
        }

        b.free(g_and);
        b.free(tmp);
        b.free_n(&ez);
        b.free_n(&d_extra);
    }
    let pk_s24 = if audit { b.reset_local_peak() } else { 0 };
    let t3 = b.tof; let p3 = b.peak;

    // Uncompute step0_ok = [c_col != 0] before Stage 5 erases c_col!
    nz_probe(b, &c_col, step0_ok, None, p_reg);
    b.free(step0_ok);

    // --- Stage 5: Exact reverse Euclid + L-only unwind erases (a_col, c_col, m_par_col, A_col, B_col) ---
    stage5_reverse_euclid_uncompute_pl(
        b, &q_sl, &y_sl, &l_work, l_sign, sign_lane,
        tprev, ti, b_step, m_lim, &a_col, &c_col, m_par_col, &a_pl_col, &b_pl_col,
        tie_mode, c0, h, &[], &dirty_l,
    );
    let pk_s5 = if audit { b.reset_local_peak() } else { 0 };
    let t4 = b.tof; let p4 = b.peak;

    if audit && pk_s11.max(pk_s24).max(pk_s5) >= 680 {
        eprintln!(
            "  [AUDIT PL B={} t={}->{} w={} q0={} tm={:?}] S1.1={} S2-4={} S5={}",
            b_step, tprev, ti, w, q0_bits, tie_mode, pk_s11, pk_s24, pk_s5
        );
    }

    if std::env::var("LEHMER_PROF").is_ok() {
        eprintln!(
            "    [PL PROF tprev={}->{} B={}] S1.0={}T(pk={}) | S1.1={}T(pk={}) | S2-4={}T(pk={}) | S5={}T(pk={})",
            tprev, ti, b_step, t1 - t0, p1, t2 - t1, p2, t3 - t2, p3, t4 - t3, p4
        );
    }

    b.free(m_par_col);
    b.free_n(&b_pl_col);
    b.free_n(&a_pl_col);
    b.free_n(&c_col);
    b.free_n(&a_col);

    // Move y_ovf[0..b_step] into ring[255 - tprev .. 256 - ti] (now |0> because r_{jp} < 2^{256 - ti}!)
    for k in 0..b_step {
        b.swap(y_ovf[k], ring[255 - tprev - k]);
    }

    // Move l_pad[m] (`0 <= m < b_step - 2`) into p_reg[255 - tprev - m] controlled on `tprev + 2 + m < bl(t_{jp})`!
    // (For B == 2: b_step - 2 == 0 -> ZERO work!)
    let n_move = b_step.saturating_sub(2);
    if n_move > 0 {
        let lzt_max = 15usize.min(ti.saturating_sub(1));
        let lzt_new = b.alloc_n(4);
        let cmp = b.alloc();
        let ge_chain = b.alloc_n(4);

        b.begin();
        clz_probe(b, &q_sl, &lzt_new, lzt_max, cmp, &dirty_l);
        let clz_rec = b.end();
        b.play(&clz_rec, false);

        // tprev + 2 + m < ti - lzt_new  <=>  lzt_new < b_step - 2 - m  <=>  !(lzt_new >= b_step - 2 - m)
        for m in 0..n_move {
            let thresh = (b_step - 2 - m) as isize;
            ge_const(b, &lzt_new, thresh, cmp, &ge_chain);
            b.x(cmp); // cmp = [lzt_new < thresh]
            cswap_bit(b, cmp, l_pad[m], p_reg[255 - tprev - m]);
            b.x(cmp);
            ge_const(b, &lzt_new, thresh, cmp, &ge_chain);
        }

        b.play(&clz_rec, true);
        b.free_n(&ge_chain);
        b.free(cmp);
        b.free_n(&lzt_new);
    }

    b.free_n(&l_pad);
    b.free_n(&y_ovf);
    b.free(h);
    b.free(c0);
}

/// Exact midpoint involution `SWITCH_pl` at `t_j < 2^{128} <= t_{j+1}` with known `s_y_in = (N - 2) & 1`:
///   - Entry: `ring[0..128] = r_j`, `ring[255..128] = t_{j-1}`, `q_reg[0..128] = t_j`,
///            `p_reg[0..259]` holds `(d_{j-1}, L_{j-1})`, `sign_lane = (j - 1) & 1`.
///   - Exit:  `ring[0..128] = ry[ky]`, `ring[255..128] = ty[ky-1]`, `q_reg[0..128] = ty[ky]`,
///            `p_reg[0..259]` holds exact canonical `(d_{ky-1}^y, L_{ky-1}^y)` for `(s_mid * lam) % p`,
///            `sign_lane = (ky - 1) & 1`, `m_bit_out ^= (j - 1 + delta) & 1` (`[s_mid == -1]`)!
pub fn switch_midpoint_pl(
    b: &mut B,
    ring: &[QubitId],  // len 256
    q_reg: &[QubitId], // len 128
    p_reg: &[QubitId], // len 259
    sign_lane: QubitId,
    s_y_in: Option<QubitId>,
    m_bit_out: Option<QubitId>,
    q0_bits: usize,
    emax: usize,
    tail: usize,
) {
    let sw = SwitchSpec {
        q0_bits,
        y_hi_len: (q0_bits + 2).max(emax),
        emax,
        w_ck: 20,
        guard_ck: 3,
        tail,
    };
    switch_midpoint_pl_spec(b, ring, q_reg, p_reg, sign_lane, s_y_in, m_bit_out, sw);
}

pub fn switch_midpoint_pl_spec(
    b: &mut B,
    ring: &[QubitId],  // len 256
    q_reg: &[QubitId], // len 128
    p_reg: &[QubitId], // len 259
    sign_lane: QubitId,
    s_y_in: Option<QubitId>,
    m_bit_out: Option<QubitId>,
    sw: SwitchSpec,
) {
    let (q0_bits, y_hi_len, emax, w_ck, guard_ck, tail) =
        (sw.q0_bits, sw.y_hi_len, sw.emax, sw.w_ck, sw.guard_ck, sw.tail);
    assert!(y_hi_len >= q0_bits, "y_hi_len must be >= q0_bits");
    assert_eq!(ring.len(), 256);
    assert_eq!(q_reg.len(), 128);
    assert_eq!(p_reg.len(), 259);
    let r_sl: Vec<QubitId> = ring[0..128].to_vec();
    let y_sl: Vec<QubitId> = (0..128).map(|k| ring[255 - k]).collect();
    let q_sl: Vec<QubitId> = q_reg[0..128].to_vec();
    let l_sign = p_reg[258];

    let c0 = b.alloc();
    let h = b.alloc();
    let b_sw = b.alloc();

    let mut dirty_d: Vec<QubitId> = Vec::with_capacity(256);
    dirty_d.extend_from_slice(&y_sl);
    dirty_d.extend_from_slice(&q_sl);

    let mut dirty_l: Vec<QubitId> = Vec::with_capacity(256);
    dirty_l.extend_from_slice(&r_sl);
    dirty_l.extend_from_slice(&p_reg[0..128]);

    let cap = lehmer_q_cap();
    let audit = lehmer_peak_audit();
    if audit { b.reset_local_peak(); }

    // 1. Compute b_sw = delta = [p - y_sl * r_sl < q_sl << 128] WITHOUT modifying y_sl!
    {
        let u_ck = b.alloc_n(w_ck + guard_ck);
        let p_sw = b.alloc_n(extra_pool(b, cap, 0, 256));
        b.begin();
        for &q in &u_ck { b.x(q); }
        top_prod_acc_signed(b, &u_ck, &y_sl, &r_sl, 256 - w_ck - guard_ck, true, c0, h, &p_sw, p_reg);
        let u_rec = b.end();
        b.play(&u_rec, false);
        b.x(b_sw);
        ge_probe(b, &u_ck[guard_ck..], &q_sl[128 - w_ck..128], b_sw, None, c0, p_reg);
        b.play(&u_rec, true);
        b.free_n(&p_sw);
        b.free_n(&u_ck);
    }
    let pk1 = if audit { b.reset_local_peak() } else { 0 };

    // Output m_bit_out ^= (j - 1 + delta) & 1 = sign_lane ^ b_sw (when caller does not derive it via s_rel_lane)!
    if let Some(mb) = m_bit_out {
        b.cx(sign_lane, mb);
        b.cx(b_sw, mb);
    }

    // 2. If b_sw == 0 (delta == 0): execute single Step 0 payload k = j -> (d_j, L_j),
    //    DEFERRING l_sw_pad allocation until AFTER d_hi is freed (-22 Q, ZERO extra T, ZERO error!),
    //    then TUCK l_sw_pad into p_reg[127 - m] (`lzr >= m + 2`) and FREE l_sw_pad BEFORE Step 3!
    {
        b.x(b_sw); // b_sw == 1 now means delta == 0!
        let lzt_max = q0_bits.min(30);
        let e_j = {
            let res_p1 = (q0_bits + lzt_max + 1).max(lzt_max + 12);
            let p_sw1 = b.alloc_n(extra_pool(b, cap, res_p1, 256).max(1));
            let ej = step0_payload_div_d(b, &r_sl, &q_sl, p_reg, 128, q0_bits, b_sw, c0, h, &p_sw1, &dirty_d, &dirty_l);
            b.free_n(&p_sw1);
            ej
        };
        let l_sw_pad = b.alloc_n(q0_bits + 2);
        {
            let p_sw2 = b.alloc_n(extra_pool(b, cap, 2, 256).max(1));
            step0_payload_update_l(
                b, &y_sl, &q_sl, p_reg, &l_sw_pad, e_j,
                128, 128 + q0_bits + 2, b_sw, sign_lane, TieMode::ExactFromParity, None, c0, h, &p_sw2, &dirty_l,
            );
            b.free_n(&p_sw2);
        }

        // Tuck l_sw_pad[m] (0 <= m < q0_bits) into p_reg[127 - m] controlled on b_sw (delta==0) & [lzr >= m + 2]!
        let lzr_max = (q0_bits + 2).min(30);
        let lzr_w = if lzr_max <= 15 { 4usize } else { 5usize };
        let lzr = b.alloc_n(lzr_w);
        let cmp = b.alloc();
        let do_sw = b.alloc();
        let ge_chain = b.alloc_n(4);
        b.begin();
        clz_probe(b, &r_sl, &lzr, lzr_max, cmp, &dirty_d);
        let clz_rec = b.end();
        b.play(&clz_rec, false);
        for m in 0..q0_bits {
            ge_const(b, &lzr, (m + 2) as isize, cmp, &ge_chain);
            b.and_c(b_sw, cmp, do_sw);
            cswap_bit(b, do_sw, l_sw_pad[m], p_reg[127 - m]);
            b.and_u(b_sw, cmp, do_sw);
            ge_const(b, &lzr, (m + 2) as isize, cmp, &ge_chain);
        }
        b.play(&clz_rec, true);
        b.free_n(&ge_chain);
        b.free(do_sw);
        b.free(cmp);
        b.free_n(&lzr);

        b.x(b_sw); // restore b_sw == delta!
        b.free_n(&l_sw_pad);
    }
    let pk2 = if audit { b.reset_local_peak() } else { 0 };

    // 3. Run standard midpoint SWITCH on (r_sl, y_sl, q_sl) using COMBINED y_hi(y_hi_len) (-20 Q, ZERO extra T!)
    //    AND literal c = &[], m_par == act (NO one_c, NO g_and -> peak 655 + q0 + y_hi_len!)
    let (pk31, pk32a, pk32b, pk33);
    {
        let y_hi = b.alloc_n(y_hi_len);
        let emax_eff = emax.min(y_hi_len).min(31);
        // 3.1 y_ext = [y_sl(128), y_hi(y_hi_len)] <- r_{j-1} = (p - t_{j-1} * r_j) / t_j
        {
            let ez = b.alloc_n(5);
            let tmp = b.alloc();
            let p_sw = b.alloc_n(extra_pool(b, cap, 0, 256));
            let mut y_ext = Vec::with_capacity(128 + y_hi_len);
            y_ext.extend_from_slice(&y_sl);
            y_ext.extend_from_slice(&y_hi);
            map_cp_fast_one_g(b, &y_ext, &r_sl, &q_sl, None, emax_eff, tail, &ez, tmp, None, c0, h, &p_sw, p_reg);
            b.free_n(&p_sw);
            b.free(tmp);
            b.free_n(&ez);
        }

        b.cx(b_sw, sign_lane);
        pk31 = if audit { b.reset_local_peak() } else { 0 };

        // 3.2 If b_sw == 0 (delta == 0): y_div -> r_{j+1}, swap(r_sl, q_sl), exact q_sw erasure reusing y_hi!
        {
            let q_sw = b.alloc_n(q0_bits);
            let y_div_pad = &y_hi[..q0_bits];
            let y_extra = &y_hi[q0_bits..]; // len y_hi_len - q0_bits, clean |0>!
            let mut y_div = Vec::with_capacity(128 + q0_bits);
            y_div.extend_from_slice(&y_sl);
            y_div.extend_from_slice(y_div_pad);
            b.x(b_sw);
            {
                let p_sw = b.alloc_n(extra_pool(b, cap, 0, 256).max(if y_extra.is_empty() { 1 } else { 0 }));
                if y_extra.len() + p_sw.len() >= 2 {
                    div_rem_nr_with_pad(b, &y_div, &r_sl, &q_sw, Some(b_sw), c0, h, &p_sw, p_reg, y_extra);
                } else {
                    let mut rpool = Vec::with_capacity(y_extra.len() + p_sw.len());
                    rpool.extend_from_slice(y_extra);
                    rpool.extend_from_slice(&p_sw);
                    div_rem_fixed(b, &y_div, &r_sl, &q_sw, Some(b_sw), c0, h, &rpool, p_reg);
                }
                b.free_n(&p_sw);
            }
            pk32a = if audit { b.reset_local_peak() } else { 0 };
            cswap_regs(b, b_sw, &r_sl, &q_sl);
            // Exact q_sw erasure: equal-length map_cp_fast_g with c=&[], m_par==act (NO one_c, NO g_and -> 655 + q0 + y_hi!)
            {
                let ez = b.alloc_n(5);
                let tmp = b.alloc();
                let p_sw = b.alloc_n(extra_pool(b, cap, 0, 256));
                let mut y_ext = Vec::with_capacity(128 + y_hi_len);
                y_ext.extend_from_slice(&y_div);
                y_ext.extend_from_slice(y_extra);

                b.begin();
                map_cp_fast_g(b, &y_ext, &r_sl, &q_sl, &[], b_sw, b_sw, emax_eff, tail, &ez, tmp, tmp, c0, h, &p_sw, p_reg);
                let mcp_rec = b.end();

                b.play(&mcp_rec, false);
                let mut sub_pool = p_sw.clone();
                sub_pool.extend_from_slice(y_extra);
                add_prod_signed(b, &y_div, &r_sl, &q_sw, true, c0, h, &sub_pool, p_reg);
                if y_extra.len() + p_sw.len() >= 2 {
                    div_rem_nr_inv_with_pad(b, &y_div, &r_sl, &q_sw, Some(b_sw), c0, h, &p_sw, p_reg, y_extra);
                } else {
                    let mut rpool = Vec::with_capacity(1 + y_extra.len() + p_sw.len());
                    rpool.push(tmp);
                    rpool.extend_from_slice(y_extra);
                    rpool.extend_from_slice(&p_sw);
                    div_rem_inv(b, &y_div, &r_sl, &q_sw, Some(b_sw), c0, h, &rpool, p_reg);
                }
                b.play(&mcp_rec, true);

                b.free_n(&p_sw);
                b.free(tmp);
                b.free_n(&ez);
            }
            b.free_n(&y_hi);
            b.x(b_sw);
            b.free_n(&q_sw);
            pk32b = if audit { b.reset_local_peak() } else { 0 };
        }

        // 3.3 If b_sw == 1 (delta == 1): q_sl -> t_{j-1}, permute (r_j, r_{j-1}, t_{j-1}) -> (t_{j-1}, r_j, r_{j-1})!
        {
            let ez = b.alloc_n(5);
            let tmp = b.alloc();
            let q_v2 = b.alloc_n(emax);
            let p_sw = b.alloc_n(extra_pool(b, cap, 0, 256));
            let mut q_ext = Vec::with_capacity(128 + emax);
            q_ext.extend_from_slice(&q_sl);
            q_ext.extend_from_slice(&q_v2);
            map_cp_fast_g(b, &q_ext, &y_sl, &r_sl, &[], b_sw, b_sw, emax, tail, &ez, tmp, tmp, c0, h, &p_sw, p_reg);
            b.free_n(&p_sw);
            b.free_n(&q_v2);
            b.free(tmp);
            b.free_n(&ez);
            cswap_regs(b, b_sw, &r_sl, &q_sl);
            cswap_regs(b, b_sw, &y_sl, &q_sl);
        }
        pk33 = if audit { b.reset_local_peak() } else { 0 };
    }

    // 3.5 Re-allocate l_sw_pad and UNTUCK from p_reg[127 - m] using clz(q_sl) (q_sl == r_j when delta == 0!)
    let l_sw_pad = b.alloc_n(q0_bits + 2);
    {
        b.x(b_sw); // b_sw == 1 means delta == 0!
        let lzr_max = (q0_bits + 2).min(30);
        let lzr_w = if lzr_max <= 15 { 4usize } else { 5usize };
        let lzr = b.alloc_n(lzr_w);
        let cmp = b.alloc();
        let do_sw = b.alloc();
        let ge_chain = b.alloc_n(4);
        b.begin();
        clz_probe(b, &q_sl, &lzr, lzr_max, cmp, &dirty_l);
        let clz_rec = b.end();
        b.play(&clz_rec, false);
        for m in 0..q0_bits {
            ge_const(b, &lzr, (m + 2) as isize, cmp, &ge_chain);
            b.and_c(b_sw, cmp, do_sw);
            cswap_bit(b, do_sw, l_sw_pad[m], p_reg[127 - m]);
            b.and_u(b_sw, cmp, do_sw);
            ge_const(b, &lzr, (m + 2) as isize, cmp, &ge_chain);
        }
        b.play(&clz_rec, true);
        b.free_n(&ge_chain);
        b.free(do_sw);
        b.free(cmp);
        b.free_n(&lzr);
        b.x(b_sw);
    }
    let pk35 = if audit { b.reset_local_peak() } else { 0 };

    // 4. Uncompute b_sw = [p - r_sl * y_sl < q_sl << 128] NOW (frees b_sw before payload swap!)
    {
        let u_ck = b.alloc_n(w_ck + guard_ck);
        let p_sw = b.alloc_n(extra_pool(b, cap, 0, 256));
        b.begin();
        for &q in &u_ck { b.x(q); }
        top_prod_acc_signed(b, &u_ck, &y_sl, &r_sl, 256 - w_ck - guard_ck, true, c0, h, &p_sw, p_reg);
        let u_rec = b.end();
        b.play(&u_rec, false);
        b.x(b_sw);
        ge_probe(b, &u_ck[guard_ck..], &q_sl[128 - w_ck..128], b_sw, None, c0, p_reg);
        b.play(&u_rec, true);
        b.free_n(&p_sw);
        b.free_n(&u_ck);
    }
    b.free(b_sw);
    let pk4 = if audit { b.reset_local_peak() } else { 0 };

    // 5. UNIFIED 1-LINE SWITCH_pl PAYLOAD SWAP!
    let l_sw_len = 130 + q0_bits + 2;
    let mut l_sw: Vec<QubitId> = Vec::with_capacity(l_sw_len);
    for k in 0..130 { l_sw.push(p_reg[257 - k]); }
    l_sw.extend_from_slice(&l_sw_pad);
    let mut l_sw_ext: Vec<QubitId> = Vec::with_capacity(l_sw_len + 1);
    l_sw_ext.extend_from_slice(&l_sw);
    l_sw_ext.push(l_sign);

    // 5a. Compute d0_pos = s_mid * L_old + ry[ky] >= 0 in l_sw_ext (l_sign returns |0>!)
    neg_mod2k(b, &l_sw, Some(l_sign), &dirty_l);
    neg_mod2k(b, &l_sw_ext, Some(sign_lane), &dirty_l);
    {
        let p_sw = b.alloc_n(extra_pool(b, cap, 0, 256));
        add_uncontrolled_tail(b, false, &l_sw_ext[..128], &r_sl, &l_sw_ext[128..], c0, h, &p_sw, &dirty_l);
        b.free_n(&p_sw);
    }

    // 5b-5d. Divide d0_pos by ry[ky] into e_plus1, swap d_old <-> d_sw, L_pos = d_old + e_plus1 * ty[ky]!
    {
        let e_plus1 = b.alloc_n(q0_bits + 1);
        let p_sw = b.alloc_n(extra_pool(b, cap, 0, 256).max(1));
        div_rem_nr(b, &l_sw, &r_sl, &e_plus1, None, c0, h, &p_sw, &dirty_l);
        for k in 0..128 {
            b.swap(p_reg[k], l_sw[k]);
        }
        div_rem_nr_inv(b, &l_sw, &q_sl, &e_plus1, None, c0, h, &p_sw, &dirty_l);
        b.free_n(&p_sw);
        b.free_n(&e_plus1);
    }

    // 5e. L_rel = L_pos - ty[ky] in l_sw_ext (two's comp), flip sign_lane ^= s_y_in -> (ky - 1) & 1,
    //     and multiply by s_ky -> l_sw_ext holds L_sw = s_ky * L_rel in two's complement!
    {
        let p_sw = b.alloc_n(extra_pool(b, cap, 0, 256));
        add_uncontrolled_tail(b, true, &l_sw_ext[..128], &q_sl, &l_sw_ext[128..], c0, h, &p_sw, &dirty_l);
        b.free_n(&p_sw);
    }
    if let Some(sy) = s_y_in {
        b.cx(sy, sign_lane); // sign_lane now holds (ky - 1) & 1!
        neg_mod2k(b, &l_sw_ext, Some(sign_lane), &dirty_l);
    }
    neg_mod2k(b, &l_sw, Some(l_sign), &dirty_l);
    let pk5 = if audit { b.reset_local_peak() } else { 0 };

    // 6. UNWIND step k = ky (EXACT inverse of step0_payload_advance at tprev = 128)!
    //    FREE l_sw_pad & g_tmp IMMEDIATELY after Step 6a (BEFORE d_hi alloc -> -23 Q, ZERO extra T, ZERO error!)
    let (pk6a, pk6b);
    {
        let e_ky = b.alloc_n(q0_bits);
        {
            let p_sw = b.alloc_n(extra_pool(b, cap, 0, 256).max(1));
            b.begin();
            neg_mod2k(b, &l_sw, Some(l_sign), &dirty_l);
            if s_y_in.is_some() {
                neg_mod2k(b, &l_sw_ext, Some(sign_lane), &dirty_l);
            }
            add_uncontrolled_tail(b, true, &l_sw_ext[..128], &y_sl, &l_sw_ext[128..], c0, h, &p_sw, &dirty_l);
            add_uncontrolled_tail(b, false, &l_sw_ext[..128], &q_sl, &l_sw_ext[128..], c0, h, &p_sw, &dirty_l);
            if s_y_in.is_some() {
                b.x(sign_lane);
                add_const_u64(b, &l_sw_ext, 1, Some(sign_lane), true, &dirty_l);
                b.x(sign_lane);
            }
            let w_prep = b.end();

            b.play(&w_prep, false);
            b.x(l_sw_ext[l_sw_len]);
            if p_sw.len() >= 2 {
                div_rem_nr(b, &l_sw, &q_sl, &e_ky, Some(l_sw_ext[l_sw_len]), c0, h, &p_sw, &dirty_l);
            } else {
                div_rem_fixed(b, &l_sw, &q_sl, &e_ky, Some(l_sw_ext[l_sw_len]), c0, h, &p_sw, &dirty_l);
            }
            b.x(l_sw_ext[l_sw_len]);
            b.play(&w_prep, true);
            b.free_n(&p_sw);
        }
        b.free_n(&l_sw_pad);
        pk6a = if audit { b.reset_local_peak() } else { 0 };

        // 6b. Add e_ky * ry[ky] into [p[0..128], d_hi] AND erase e_ky -> |0> in ONE div_rem_nr_inv!
        let lzt_max = q0_bits.min(30);
        let lzt_w = if lzt_max <= 15 { 4usize } else { 5usize };
        let d_hi = b.alloc_n(lzt_max + 1);

        let mut d_full: Vec<QubitId> = Vec::with_capacity(128 + d_hi.len());
        d_full.extend_from_slice(&p_reg[0..128]);
        d_full.extend_from_slice(&d_hi);
        {
            let p_sw = b.alloc_n(extra_pool(b, cap, 0, 256).max(1));
            div_rem_nr_inv(b, &d_full, &r_sl, &e_ky, None, c0, h, &p_sw, &dirty_d);
            b.free_n(&p_sw);
        }
        b.free_n(&e_ky);

        let lzt = b.alloc_n(lzt_w);
        let cmp = b.alloc();
        let ge_chain = b.alloc_n(4);
        b.begin();
        clz_probe(b, &q_sl, &lzt, lzt_max, cmp, &dirty_l);
        let clz_rec = b.end();
        b.play(&clz_rec, false);
        for k in 0..=lzt_max {
            if 128 + k >= 258 { break; }
            ge_const(b, &lzt, k as isize, cmp, &ge_chain);
            cswap_bit(b, cmp, p_reg[128 + k], d_hi[k]);
            ge_const(b, &lzt, k as isize, cmp, &ge_chain);
        }
        b.play(&clz_rec, true);
        b.free_n(&ge_chain);
        b.free(cmp);
        b.free_n(&lzt);
        b.free_n(&d_hi);
        pk6b = if audit { b.reset_local_peak() } else { 0 };
    }
    if audit {
        eprintln!(
            "  [AUDIT SW_PL q0={} yhi={} emax={} wck={}] s1={} s2={} s3.1={} s3.2a={} s3.2b={} s3.3={} s3.5={} s4={} s5={} s6a={} s6b={}",
            q0_bits, y_hi_len, emax, w_ck, pk1, pk2, pk31, pk32a, pk32b, pk33, pk35, pk4, pk5, pk6a, pk6b
        );
    }

    b.free(h);
    b.free(c0);
}

/// Complete Self-Dual Macro-Block Payload Inverter (with known `s_y_in = (N - 2) & 1`, e.g. `T4`):
///   `F_pl = H_pl^{-1} o SWITCH_pl o H_pl`
///   - Entry: `ring[0..256] = x` (`0 < x <= p/2`), `p_reg[0..256] = dy`, `p_reg[256..259] = 0`,
///            `sign_lane = 0`, `s_y_in = (N - 2) & 1`, `m_bit_out = 0`.
///   - Exit:  `ring[0..256] = y` (`x * y === (-1)^{s_y_in} mod p`),
///            `p_reg[0..256] = ((-1)^{m_bit_out} * dy / x) mod p`, `p_reg[256..259] = 0`,
///            `sign_lane = 0`, `m_bit_out = (j_mid - 1 + delta) & 1`!
pub fn f_self_dual_pl_known_sy(
    b: &mut B,
    ring: &[QubitId],  // len 256
    p_reg: &[QubitId], // len 259
    s_y_in: QubitId,
    m_bit_out: QubitId,
    sched: &[ColSpec],
) {
    let sign_lane = b.alloc();
    let mut q_reg: Vec<QubitId> = Vec::with_capacity(128);
    let mut col_recs: Vec<(usize, Vec<super::builder::G>)> = Vec::with_capacity(sched.len());

    let prev_allow = b.allow_rec_free;
    b.allow_rec_free = true;
    for (idx, cs) in sched.iter().enumerate() {
        let grow = cs.ti - q_reg.len();
        q_reg.extend(b.alloc_n(grow));
        if idx == 0 { b.x(q_reg[0]); }
        b.begin();
        h_col_pl(b, ring, &q_reg, p_reg, cs, sign_lane);
        let rec = b.end();
        b.play(&rec, false);
        col_recs.push((grow, rec));
    }
    b.allow_rec_free = prev_allow;

    let last = sched.last().unwrap();
    switch_midpoint_pl(b, ring, &q_reg, p_reg, sign_lane, Some(s_y_in), Some(m_bit_out), 18, 20, last.tail);

    for (idx, (grow, rec)) in col_recs.into_iter().enumerate().rev() {
        b.play(&rec, true);
        if idx == 0 { b.x(q_reg[0]); }
        let new_len = q_reg.len() - grow;
        let freed = q_reg.split_off(new_len);
        b.free_n(&freed);
    }
    assert!(q_reg.is_empty());
    b.free(sign_lane);
}

/// Complete Self-Dual Macro-Block Payload Division `T1` (NO prior `s_y` required!):
///   `(|x>, |dy>, |0>, |0>) -> (|y>, |(-1)^{m_bit} * dy / x mod p>, |s_y>, |m_bit>)`
/// where `x * y === (-1)^{s_y} (mod p)` and `0 < x, y <= p/2`!
pub fn f_self_dual_pl(
    b: &mut B,
    ring: &[QubitId],  // len 256
    p_reg: &[QubitId], // len 259
    sign_lane: QubitId,
    m_bit_out: QubitId,
    sched: &[ColSpec],
) {
    let mut q_reg: Vec<QubitId> = Vec::with_capacity(128);
    let prev_allow = b.allow_rec_free;
    b.allow_rec_free = true;

    // 1. Forward half H_pl (exact parity tie-breaker)
    for (idx, cs) in sched.iter().enumerate() {
        let grow = cs.ti - q_reg.len();
        q_reg.extend(b.alloc_n(grow));
        if idx == 0 { b.x(q_reg[0]); }
        h_col_pl_mode(b, ring, &q_reg, p_reg, cs, sign_lane, None, TieMode::ExactFromParity);
    }

    // 2. Midpoint SWITCH_pl (unknown s_y; m_bit_out stays |0> and is reused directly as s_rel_lane -> -1 Q!)
    let last = sched.last().unwrap();
    switch_midpoint_pl(b, ring, &q_reg, p_reg, sign_lane, None, None, 18, 20, last.tail);

    // 3. Inverse half H_pl^{-1} using m_bit_out directly as relative sign `s_rel_lane` (0 -> (ky - 1) & 1)!
    //    Propagate a single `k_par` qubit across t = 0..20 (computed ONCE at the t <= 20 boundary, auto-zero at t = 0!)
    let mut k_par: Option<QubitId> = None;
    for (idx, cs) in sched.iter().enumerate().rev() {
        let tm = if cs.ti <= 20 {
            let kp = *k_par.get_or_insert_with(|| b.alloc());
            TieMode::ExternalParity(kp)
        } else if cs.tprev <= 20 {
            let kp = *k_par.get_or_insert_with(|| b.alloc());
            TieMode::Step0ExternalAndUncompute(kp)
        } else {
            TieMode::Zero
        };
        b.begin();
        h_col_pl_mode(b, ring, &q_reg, p_reg, cs, m_bit_out, Some(sign_lane), tm);
        let rec = b.end();
        b.play(&rec, true);
        if idx == 0 { b.x(q_reg[0]); }
        let grow = cs.ti - cs.tprev;
        let new_len = q_reg.len() - grow;
        let freed = q_reg.split_off(new_len);
        b.free_n(&freed);
    }
    if let Some(kp) = k_par { b.free(kp); }
    assert!(q_reg.is_empty());

    // 4. Convert m_bit_out from (ky - 1) & 1 to m_bit = ((ky - 1) ^ s_y) & 1 = (j_mid - 1 + delta) & 1!
    b.cx(sign_lane, m_bit_out);
    b.allow_rec_free = prev_allow;
}

pub fn f_self_dual_pl_cfg(
    b: &mut B,
    ring: &[QubitId],
    p_reg: &[QubitId],
    sign_lane: QubitId,
    m_bit_out: QubitId,
    cfg: &LehmerCfg,
) {
    let mut q_reg: Vec<QubitId> = Vec::with_capacity(128);
    let prev_allow = b.allow_rec_free;
    b.allow_rec_free = true;

    for (idx, cs) in cfg.pl_sched.iter().enumerate() {
        let grow = cs.ti - q_reg.len();
        q_reg.extend(b.alloc_n(grow));
        if idx == 0 { b.x(q_reg[0]); }
        h_col_pl_mode_cfg(
            b, ring, &q_reg, p_reg, cs, sign_lane, None, TieMode::ExactFromParity,
            cfg.pl_s0[idx], cfg.b1_acc_w, cfg.b1_we, cfg.pl_lzt_hi,
        );
    }

    switch_midpoint_pl_spec(b, ring, &q_reg, p_reg, sign_lane, None, None, cfg.sw_pl);

    let lp = cfg.low_probe_max;
    let mut k_par: Option<QubitId> = None;
    for (idx, cs) in cfg.pl_sched.iter().enumerate().rev() {
        let tm = if cs.ti <= lp {
            let kp = *k_par.get_or_insert_with(|| b.alloc());
            TieMode::ExternalParity(kp)
        } else if cs.tprev <= lp {
            let kp = *k_par.get_or_insert_with(|| b.alloc());
            TieMode::Step0ExternalAndUncompute(kp)
        } else {
            TieMode::Zero
        };
        b.begin();
        h_col_pl_mode_cfg(
            b, ring, &q_reg, p_reg, cs, m_bit_out, Some(sign_lane), tm,
            cfg.pl_s0[idx], cfg.b1_acc_w, cfg.b1_we, cfg.pl_lzt_hi,
        );
        let rec = b.end();
        b.play(&rec, true);
        if idx == 0 { b.x(q_reg[0]); }
        let grow = cs.ti - cs.tprev;
        let new_len = q_reg.len() - grow;
        let freed = q_reg.split_off(new_len);
        b.free_n(&freed);
    }
    if let Some(kp) = k_par { b.free(kp); }
    assert!(q_reg.is_empty());

    b.cx(sign_lane, m_bit_out);
    b.allow_rec_free = prev_allow;
}

pub fn f_self_dual_pl_inv_cfg(
    b: &mut B,
    ring: &[QubitId],
    p_reg: &[QubitId],
    sign_lane: QubitId,
    m_bit_out: QubitId,
    cfg: &LehmerCfg,
) {
    let prev_allow = b.allow_rec_free;
    b.allow_rec_free = true;

    b.cx(sign_lane, m_bit_out);

    let lp = cfg.low_probe_max;
    let mut q_reg: Vec<QubitId> = Vec::with_capacity(128);
    let mut k_par: Option<QubitId> = None;
    for (idx, cs) in cfg.pl_sched.iter().enumerate() {
        let grow = cs.ti - q_reg.len();
        q_reg.extend(b.alloc_n(grow));
        if idx == 0 { b.x(q_reg[0]); }
        let tm = if cs.ti <= lp {
            let kp = *k_par.get_or_insert_with(|| b.alloc());
            TieMode::ExternalParity(kp)
        } else if cs.tprev <= lp {
            let kp = *k_par.get_or_insert_with(|| b.alloc());
            TieMode::Step0ExternalAndUncompute(kp)
        } else {
            TieMode::Zero
        };
        h_col_pl_mode_cfg(
            b, ring, &q_reg, p_reg, cs, m_bit_out, Some(sign_lane), tm,
            cfg.pl_s0[idx], cfg.b1_acc_w, cfg.b1_we, cfg.pl_lzt_hi,
        );
        if cs.tprev <= lp && cs.ti > lp {
            if let Some(kp) = k_par.take() { b.free(kp); }
        }
    }
    if let Some(kp) = k_par { b.free(kp); }

    b.begin();
    switch_midpoint_pl_spec(b, ring, &q_reg, p_reg, sign_lane, None, None, cfg.sw_pl);
    let sw_rec = b.end();
    b.play(&sw_rec, true);

    for (idx, cs) in cfg.pl_sched.iter().enumerate().rev() {
        b.begin();
        h_col_pl_mode_cfg(
            b, ring, &q_reg, p_reg, cs, sign_lane, None, TieMode::ExactFromParity,
            cfg.pl_s0[idx], cfg.b1_acc_w, cfg.b1_we, cfg.pl_lzt_hi,
        );
        let rec = b.end();
        b.play(&rec, true);
        if idx == 0 { b.x(q_reg[0]); }
        let grow = cs.ti - cs.tprev;
        let new_len = q_reg.len() - grow;
        let freed = q_reg.split_off(new_len);
        b.free_n(&freed);
    }
    assert!(q_reg.is_empty());
    b.allow_rec_free = prev_allow;
}

/// Exact gate-for-gate inverse of `f_self_dual_pl` (`T4 = T1^{-1}`):
///   `(|y>, |(-1)^{m_bit} * lam>, |s_y>, |m_bit>) -> (|x>, |lam * x mod p>, |0>, |0>)`!
pub fn f_self_dual_pl_inv(
    b: &mut B,
    ring: &[QubitId],  // len 256
    p_reg: &[QubitId], // len 259
    sign_lane: QubitId,
    m_bit_out: QubitId,
    sched: &[ColSpec],
) {
    let prev_allow = b.allow_rec_free;
    b.allow_rec_free = true;

    // Reverse of step 4: convert m_bit_out from m_bit to (ky - 1) & 1 = m_bit ^ sign_lane!
    b.cx(sign_lane, m_bit_out);

    // Reverse of step 3: forward play of inverse-half columns (uncomputes m_bit_out -> |0>!)
    let mut q_reg: Vec<QubitId> = Vec::with_capacity(128);
    let mut k_par: Option<QubitId> = None;
    for (idx, cs) in sched.iter().enumerate() {
        let grow = cs.ti - q_reg.len();
        q_reg.extend(b.alloc_n(grow));
        if idx == 0 { b.x(q_reg[0]); }
        let tm = if cs.ti <= 20 {
            let kp = *k_par.get_or_insert_with(|| b.alloc());
            TieMode::ExternalParity(kp)
        } else if cs.tprev <= 20 {
            let kp = *k_par.get_or_insert_with(|| b.alloc());
            TieMode::Step0ExternalAndUncompute(kp)
        } else {
            TieMode::Zero
        };
        h_col_pl_mode(b, ring, &q_reg, p_reg, cs, m_bit_out, Some(sign_lane), tm);
        if cs.tprev <= 20 && cs.ti > 20 {
            if let Some(kp) = k_par.take() { b.free(kp); }
        }
    }
    if let Some(kp) = k_par { b.free(kp); }

    // Reverse of step 2: exact inverse of switch_midpoint_pl
    let last = sched.last().unwrap();
    b.begin();
    switch_midpoint_pl(b, ring, &q_reg, p_reg, sign_lane, None, None, 18, 20, last.tail);
    let sw_rec = b.end();
    b.play(&sw_rec, true);

    // Reverse of step 1: exact inverse of forward-half H_pl columns
    for (idx, cs) in sched.iter().enumerate().rev() {
        b.begin();
        h_col_pl_mode(b, ring, &q_reg, p_reg, cs, sign_lane, None, TieMode::ExactFromParity);
        let rec = b.end();
        b.play(&rec, true);
        if idx == 0 { b.x(q_reg[0]); }
        let grow = cs.ti - cs.tprev;
        let new_len = q_reg.len() - grow;
        let freed = q_reg.split_off(new_len);
        b.free_n(&freed);
    }
    assert!(q_reg.is_empty());
    b.allow_rec_free = prev_allow;
}

/// Zero-ring-overhead no-payload column `h_col_256` (`ring.len() == 256`, temp `y_ovf` of `b_step` Q).
pub fn h_col_256(
    b: &mut B,
    ring: &[QubitId],  // exact len 256
    q_reg: &[QubitId], // len >= ti
    cs: &ColSpec,
    sign_lane: QubitId,
    dirty: &[QubitId], // len >= 256
) {
    let w0 = inv_w0_stock(cs.tprev);
    h_col_256_cfg(b, ring, q_reg, cs, sign_lane, dirty, Step0Mode::Predict(w0), 28);
}

pub fn h_col_256_cfg(
    b: &mut B,
    ring: &[QubitId],  // exact len 256
    q_reg: &[QubitId], // len >= ti
    cs: &ColSpec,
    sign_lane: QubitId,
    dirty: &[QubitId], // len >= 256
    s0_mode: Step0Mode,
    b1_acc_w: usize,
) {
    use super::lehmer_inv::stage5_reverse_euclid_uncompute;
    let (tprev, ti, b_step, w, q0_bits, m_lim, emax, tail) =
        (cs.tprev, cs.ti, cs.b_step, cs.w, cs.q0_bits, cs.m_lim, cs.emax, cs.tail);
    let a_len = 256 - tprev;
    let r_sl: Vec<QubitId> = ring[0..a_len].to_vec();
    let y_base: Vec<QubitId> = (0..tprev).map(|k| ring[255 - k]).collect();
    let q_sl: Vec<QubitId> = q_reg[0..ti].to_vec();

    let c0 = b.alloc();
    let h = b.alloc();

    let w0 = match s0_mode {
        Step0Mode::Predict(v) => v,
        _ => inv_w0_stock(tprev),
    };
    let g0 = 2usize;
    let mut y_ovf = if tprev == 0 { b.alloc_n(b_step) } else { vec![] };
    let cap = lehmer_q_cap();
    let audit = lehmer_peak_audit();
    if audit { b.reset_local_peak(); }
    let t0 = b.tof;
    let step0_ok = match s0_mode {
        Step0Mode::BSearch(acc_w) => {
            assert_eq!(b_step, 1, "BSearch Step 0 requires b_step == 1");
            step0_bsearch_advance(b, &r_sl, &y_base, &q_sl, q0_bits, acc_w, c0, h, dirty)
        }
        Step0Mode::Exact(k_ex, emax_ex, tail_ex) => {
            let step0_ok = b.alloc();
            let b_len = tprev.max(1);
            let q0 = b.alloc_n(q0_bits);
            let y_step0_ref: &[QubitId] = if tprev == 0 { &y_ovf } else { &q_sl[tprev..ti] };
            step0_exact_q0_combined(b, &r_sl, &y_base, &q_sl[..b_len], &q0, None, false, k_ex, emax_ex, tail_ex, c0, h, dirty);
            {
                let p_ck = b.alloc_n(extra_pool(b, cap, 5, 256));
                check_t_next0_fits_inplace(b, &y_base, y_step0_ref, &q_sl[..b_len], &q0, ti, step0_ok, c0, h, &p_ck, dirty);
                b.free_n(&p_ck);
                let y_loc = if tprev >= 1 { b.alloc_n(b_step) } else { vec![] };
                let y_ref: &[QubitId] = if tprev == 0 { &y_ovf } else { &y_loc };
                let mut y_full: Vec<QubitId> = Vec::with_capacity(ti);
                y_full.extend_from_slice(&y_base);
                y_full.extend_from_slice(y_ref);
                let adv_pad_n = (b_len + q0_bits).saturating_sub(ti) + 1;
                let p_adv = b.alloc_n(extra_pool(b, cap, 0, 256).max(1));
                if p_adv.len() >= adv_pad_n + 1 {
                    div_rem_nr_inv(b, &y_full, &q_sl[..b_len], &q0, Some(step0_ok), c0, h, &p_adv, dirty);
                } else {
                    div_rem_inv(b, &y_full, &q_sl[..b_len], &q0, Some(step0_ok), c0, h, &p_adv, dirty);
                }
                cswap_regs(b, step0_ok, &y_full, &q_sl);
                b.free_n(&p_adv);
                b.free_n(&y_loc);
            }
            b.x(step0_ok);
            step0_exact_q0_combined(b, &r_sl, &y_base, &q_sl[..b_len], &q0, Some(step0_ok), true, k_ex, emax_ex, tail_ex, c0, h, dirty);
            b.x(step0_ok);
            b.free_n(&q0);
            step0_ok
        }
        Step0Mode::Predict(_) => {
            let step0_ok = b.alloc();
            let b_len = tprev.max(1);
            let q0 = b.alloc_n(q0_bits);
            let fused_res = 2 * (w0 + g0) + 11;
            let use_fused = !lehmer_no_pool() && (b.live as usize + fused_res) <= cap;
            let nr_res = if use_fused { 11usize } else { 9usize };
            let y_step0_ref: &[QubitId] = if tprev == 0 { &y_ovf } else { &q_sl[tprev..ti] };
            if use_fused {
                let p_q0 = b.alloc_n(extra_pool(b, cap, fused_res, 256));
                step0_predict_q0_fused(
                    b, &r_sl, &y_base, y_step0_ref, &q_sl[..b_len], ti, w0, &q0, step0_ok, c0, h, &p_q0, dirty,
                );
                b.free_n(&p_q0);
                let y_loc = if tprev >= 1 { b.alloc_n(b_step) } else { vec![] };
                let y_ref: &[QubitId] = if tprev == 0 { &y_ovf } else { &y_loc };
                let mut y_full: Vec<QubitId> = Vec::with_capacity(ti);
                y_full.extend_from_slice(&y_base);
                y_full.extend_from_slice(y_ref);
                let adv_pad_n = (b_len + q0_bits).saturating_sub(ti) + 1;
                let p_adv = b.alloc_n(extra_pool(b, cap, 0, 256).max(1));
                if p_adv.len() >= adv_pad_n + 1 {
                    div_rem_nr_inv(b, &y_full, &q_sl[..b_len], &q0, Some(step0_ok), c0, h, &p_adv, dirty);
                } else {
                    div_rem_inv(b, &y_full, &q_sl[..b_len], &q0, Some(step0_ok), c0, h, &p_adv, dirty);
                }
                cswap_regs(b, step0_ok, &y_full, &q_sl);
                b.free_n(&p_adv);
                b.free_n(&y_loc);
            } else {
                {
                    let p_q0 = b.alloc_n(extra_pool(b, cap, nr_res + 2 * (w0 + g0), 256));
                    step0_predict_q0(b, &r_sl, &y_base, &q_sl[..b_len], w0, &q0, None, false, c0, h, &p_q0, dirty);
                    b.free_n(&p_q0);
                }
                {
                    let p_ck = b.alloc_n(extra_pool(b, cap, 5, 256));
                    check_t_next0_fits_inplace(b, &y_base, y_step0_ref, &q_sl[..b_len], &q0, ti, step0_ok, c0, h, &p_ck, dirty);
                    b.free_n(&p_ck);
                    let y_loc = if tprev >= 1 { b.alloc_n(b_step) } else { vec![] };
                    let y_ref: &[QubitId] = if tprev == 0 { &y_ovf } else { &y_loc };
                    let mut y_full: Vec<QubitId> = Vec::with_capacity(ti);
                    y_full.extend_from_slice(&y_base);
                    y_full.extend_from_slice(y_ref);
                    let adv_pad_n = (b_len + q0_bits).saturating_sub(ti) + 1;
                    let p_adv = b.alloc_n(extra_pool(b, cap, 0, 256).max(1));
                    if p_adv.len() >= adv_pad_n + 1 {
                        div_rem_nr_inv(b, &y_full, &q_sl[..b_len], &q0, Some(step0_ok), c0, h, &p_adv, dirty);
                    } else {
                        div_rem_inv(b, &y_full, &q_sl[..b_len], &q0, Some(step0_ok), c0, h, &p_adv, dirty);
                    }
                    cswap_regs(b, step0_ok, &y_full, &q_sl);
                    b.free_n(&p_adv);
                    b.free_n(&y_loc);
                }
                {
                    let p_q0 = b.alloc_n(extra_pool(b, cap, nr_res + 2 * (w0 + g0), 256));
                    b.x(step0_ok);
                    step0_predict_q0(b, &r_sl, &y_base, &q_sl[..b_len], w0, &q0, Some(step0_ok), true, c0, h, &p_q0, dirty);
                    b.x(step0_ok);
                    b.free_n(&p_q0);
                }
            }
            b.free_n(&q0);
            step0_ok
        }
    };
    let t1 = b.tof;
    let pk256_s10 = if audit { b.reset_local_peak() } else { 0 };
    if tprev >= 1 {
        y_ovf = b.alloc_n(b_step);
    }
    let mut y_sl: Vec<QubitId> = Vec::with_capacity(ti);
    y_sl.extend_from_slice(&y_base);
    y_sl.extend_from_slice(&y_ovf);

    // === ULTRA-LEAN B == 1 FAST PATH FOR NO-PAYLOAD h_col_256 (1 single map_cp, ZERO Lehmer, ZERO Stage 5!) ===
    if b_step == 1 {
        let m_p = b.alloc();
        {
            let sum_ovf = b.alloc();
            let sum_fits = b.alloc();
            let acc_w = b1_acc_w;
            let acc = b.alloc_n(acc_w);
            let p_b1 = b.alloc_n(extra_pool(b, cap, 0, 256));
            let mut y_ext = Vec::with_capacity(ti + 1);
            y_ext.extend_from_slice(&y_sl);
            y_ext.push(sum_ovf);

            b.begin();
            cadd_fast(b, step0_ok, &y_ext, &q_sl, ti + 1, c0, h, &p_b1, dirty);
            b.x(sum_ovf);
            b.and_c(step0_ok, sum_ovf, sum_fits);
            b.x(sum_ovf);
            cadd_fast(b, sum_fits, &y_ext, &q_sl, ti + 1, c0, h, &p_b1, dirty);
            top_prod_acc_signed(b, &acc, &r_sl, &y_ext, 258 - acc_w, false, c0, h, &p_b1, dirty);
            let b1_rec = b.end();

            b.play(&b1_rec, false);
            b.x(acc[acc_w - 1]);
            b.ccx(sum_fits, acc[acc_w - 1], m_p);
            b.x(acc[acc_w - 1]);
            b.play(&b1_rec, true);

            b.free_n(&p_b1);
            b.free_n(&acc);
            b.free(sum_fits);
            b.free(sum_ovf);
        }

        // Advance (y_sl, q_sl) -> (t_{jp-1}, t_{jp}) controlled on m_p, then ONE single map_cp(c=1, m_par=!m_p)!
        {
            let ez = b.alloc_n(5);
            let tmp = b.alloc();
            let g_and = b.alloc();
            let z_pad = b.alloc_n(emax);
            let mut z_ext = Vec::with_capacity(a_len + emax);
            z_ext.extend_from_slice(&r_sl);
            z_ext.extend_from_slice(&z_pad);
            let mut map_dirty: Vec<QubitId> = dirty.to_vec();
            if map_dirty.len() < z_ext.len() + 2 && q_reg.len() > ti {
                map_dirty.extend_from_slice(&q_reg[ti..]);
            }
            let min_map_pool = (z_ext.len() + 3).saturating_sub(map_dirty.len());
            let full_pool = b.alloc_n(extra_pool(b, cap, 0, 256).max(min_map_pool));

            // Direct t_j-preserving B=1 advance: q_sl <- t_{j+2} (y_sl stays t_j!), map_cp, then y_sl <- t_{j+1} = q_sl - y_sl!
            cadd_fast(b, m_p, &q_sl, &y_sl, ti, c0, h, &full_pool, dirty);
            b.x(m_p); // m_par = !m_p (1 if m==1, 0 if m==2); c=&[] is literal 1!
            map_cp_fast_g(b, &z_ext, &q_sl, &y_sl, &[], m_p, step0_ok, emax, tail, &ez, tmp, g_and, c0, h, &full_pool, &map_dirty);
            b.x(m_p);
            neg_mod2k(b, &y_sl, Some(m_p), dirty);
            cadd_fast(b, m_p, &y_sl, &q_sl, ti, c0, h, &full_pool, dirty);

            b.free_n(&full_pool);
            b.free_n(&z_pad);
            b.free(g_and);
            b.free(tmp);
            b.free_n(&ez);
        }

        b.cx(step0_ok, sign_lane);
        b.cx(m_p, sign_lane);
        b.cx(y_sl[tprev], m_p);
        b.cx(q_sl[tprev], step0_ok);
        b.free(m_p);
        b.free(step0_ok);
        if audit {
            let pk_rest = b.reset_local_peak();
            if pk256_s10.max(pk_rest) >= 680 {
                eprintln!("  [AUDIT 256 B=1 t={}->{} s0={:?} q0={}] S1.0={} rest={}", tprev, ti, s0_mode, q0_bits, pk256_s10, pk_rest);
            }
        }
        let _ = (t0, t1);
        b.swap(y_ovf[0], ring[255 - tprev]);
        b.free_n(&y_ovf);
        b.free(h);
        b.free(c0);
        return;
    }

    let a_col = b.alloc_n(b_step);
    let c_col = b.alloc_n(b_step);
    let m_par_col = b.alloc();
    {
        substep11_predict_only_256(
            b, &r_sl, &y_sl, &q_sl, tprev, ti, b_step, w, m_lim,
            step0_ok, &a_col, &c_col, m_par_col, c0, h, &[], dirty,
        );
    }
    let pk256_s11 = if audit { b.reset_local_peak() } else { 0 };
    b.cx(m_par_col, sign_lane);

    // Direct t_j-preserving Stage 2-4 (ZERO qy_to_tj_fast_g forward/inverse, ZERO has_m1!)
    {
        let ec_lim = b_step - 1;

        // Step A: q_sl: t_{j+1} -> t_{jp} = c_col * t_{j+1} + c_p_out * t_j (y_sl stays t_j!)
        // Uses lean c_p-only `compute_c_from_bd` (-55 Q & -55% T vs uncompute_ac_from_bd, zero a_p_out!)
        {
            let c_p_out = b.alloc_n(b_step);
            b.cx(step0_ok, m_par_col);
            if b_step == 2 && m_lim == 3 {
                compute_c_from_bd(b, &c_p_out, &a_col, &c_col, m_par_col, step0_ok, m_lim, c0, h, &[], dirty);
            } else {
                let p_ac = b.alloc_n(extra_pool(b, cap, 7 * b_step + m_lim + 7, 64).max(1));
                compute_c_from_bd(b, &c_p_out, &a_col, &c_col, m_par_col, step0_ok, m_lim, c0, h, &p_ac, dirty);
                b.free_n(&p_ac);
            }
            {
                let ez_a = b.alloc_n(4);
                let tmp_a = b.alloc();
                let g_and_a = b.alloc();
                let p_a = b.alloc_n(extra_pool(b, cap, 0, 256));
                b.begin();
                v2_probe_g(b, &c_col, &ez_a, ec_lim, Some(step0_ok), tmp_a, dirty);
                let pc_a = b.end();
                b.play(&pc_a, false);
                barrel_rot(b, &c_col, &ez_a, true);
                barrel_rot(b, &q_sl, &ez_a, false);
                mul_odd_small_exact(b, &q_sl, &c_col, None, g_and_a, c0, h, &p_a, dirty);
                barrel_rot(b, &c_col, &ez_a, false);
                b.play(&pc_a, true);
                add_prod_signed(b, &q_sl, &y_sl, &c_p_out, false, c0, h, &p_a, dirty);
                b.free_n(&p_a);
                b.free(g_and_a);
                b.free(tmp_a);
                b.free_n(&ez_a);
            }
            if b_step == 2 && m_lim == 3 {
                compute_c_from_bd(b, &c_p_out, &a_col, &c_col, m_par_col, step0_ok, m_lim, c0, h, &[], dirty);
            } else {
                let p_ac = b.alloc_n(extra_pool(b, cap, 7 * b_step + m_lim + 7, 64).max(1));
                compute_c_from_bd(b, &c_p_out, &a_col, &c_col, m_par_col, step0_ok, m_lim, c0, h, &p_ac, dirty);
                b.free_n(&p_ac);
            }
            b.cx(step0_ok, m_par_col);
            b.free_n(&c_p_out);
        }

        let ez = b.alloc_n(5);
        let tmp = b.alloc();
        let g_and = b.alloc();
        b.begin();
        v2_probe_g(b, &c_col, &ez[..4], ec_lim, Some(step0_ok), tmp, dirty);
        let pc = b.end();

        // Step B: ONE direct map_cp_fast_g with (q_sl = t_{jp}, y_sl = t_j)
        {
            let z_pad = b.alloc_n(emax);
            let mut z_ext = Vec::with_capacity(a_len + emax);
            z_ext.extend_from_slice(&r_sl);
            z_ext.extend_from_slice(&z_pad);
            let mut map_dirty: Vec<QubitId> = dirty.to_vec();
            if map_dirty.len() < z_ext.len() + 2 && q_reg.len() > ti {
                map_dirty.extend_from_slice(&q_reg[ti..]);
            }
            let min_map_pool = (z_ext.len() + 3).saturating_sub(map_dirty.len());
            let p_map = b.alloc_n(extra_pool(b, cap, 0, 256).max(min_map_pool));
            map_cp_fast_g(b, &z_ext, &q_sl, &y_sl, &c_col, m_par_col, step0_ok, emax, tail, &ez, tmp, g_and, c0, h, &p_map, &map_dirty);
            b.free_n(&p_map);
            b.free_n(&z_pad);
        }

        // Step C: y_ext: t_j -> t_{jp-1} = ((-1)^{m_par_p} * t_j + a_col * t_{jp}) / c_col
        {
            let y_pad = b.alloc_n(b_step);
            let mut y_ext = Vec::with_capacity(ti + b_step);
            y_ext.extend_from_slice(&y_sl);
            y_ext.extend_from_slice(&y_pad);
            let p_c = b.alloc_n(extra_pool(b, cap, 0, 256));

            b.cx(step0_ok, m_par_col);
            neg_mod2k(b, &y_ext, Some(m_par_col), dirty);
            b.cx(step0_ok, m_par_col);

            add_prod_signed(b, &y_ext, &q_sl, &a_col, false, c0, h, &p_c, dirty);

            b.play(&pc, false);
            barrel_rot(b, &c_col, &ez[..4], true);
            div_odd_small_exact(b, &y_ext, &c_col, None, g_and, c0, h, &p_c, dirty);
            barrel_rot(b, &y_ext, &ez[..4], true);
            barrel_rot(b, &c_col, &ez[..4], false);
            b.play(&pc, true);

            b.free_n(&p_c);
            b.free_n(&y_pad);
        }

        b.free(g_and);
        b.free(tmp);
        b.free_n(&ez);
    }

    let pk256_s24 = if audit { b.reset_local_peak() } else { 0 };
    nz_probe(b, &c_col, step0_ok, None, dirty);
    b.free(step0_ok);
    {
        let res_s5 = 8 * b_step + m_lim + 12;
        let p_s5 = b.alloc_n(extra_pool(b, cap, res_s5, 256).max(1));
        stage5_reverse_euclid_uncompute(b, &q_sl, &y_sl, tprev, b_step, m_lim, &a_col, &c_col, m_par_col, c0, h, &p_s5, dirty);
        b.free_n(&p_s5);
    }
    if audit {
        let pk256_s5 = b.reset_local_peak();
        if pk256_s10.max(pk256_s11).max(pk256_s24).max(pk256_s5) >= 680 {
            eprintln!(
                "  [AUDIT 256 B={} t={}->{} w0={} w={} q0={}] S1.0={} S1.1={} S2-4={} S5={}",
                b_step, tprev, ti, w0, w, q0_bits, pk256_s10, pk256_s11, pk256_s24, pk256_s5
            );
        }
    }

    b.free(m_par_col);
    b.free_n(&c_col);
    b.free_n(&a_col);
    for k in 0..b_step { b.swap(y_ovf[k], ring[255 - tprev - k]); }
    b.free_n(&y_ovf);
    b.free(h);
    b.free(c0);
}

/// Zero-ring-overhead midpoint SWITCH (no payload) that ALSO outputs `m_bit_out ^= (j_mid - 1 + delta) & 1`!
pub fn switch_midpoint_256(
    b: &mut B,
    ring: &[QubitId],  // exact len 256
    q_reg: &[QubitId], // exact len 128
    q0_bits: usize,
    emax: usize,
    tail: usize,
    sign_lane: QubitId,
    m_bit_out: QubitId,
    dirty: &[QubitId],
) {
    let sw = SwitchSpec {
        q0_bits,
        y_hi_len: (q0_bits + 2).max(emax),
        emax,
        w_ck: 20,
        guard_ck: 3,
        tail,
    };
    switch_midpoint_256_spec(b, ring, q_reg, sw, sign_lane, m_bit_out, dirty);
}

pub fn switch_midpoint_256_spec(
    b: &mut B,
    ring: &[QubitId],  // exact len 256
    q_reg: &[QubitId], // exact len 128
    sw: SwitchSpec,
    sign_lane: QubitId,
    m_bit_out: QubitId,
    dirty: &[QubitId],
) {
    let (q0_bits, y_hi_len, emax, w_ck, guard_ck, tail) =
        (sw.q0_bits, sw.y_hi_len, sw.emax, sw.w_ck, sw.guard_ck, sw.tail);
    assert!(y_hi_len >= q0_bits, "y_hi_len must be >= q0_bits");
    let r_sl: Vec<QubitId> = ring[0..128].to_vec();
    let y_sl: Vec<QubitId> = (0..128).map(|k| ring[255 - k]).collect();
    let q_sl: Vec<QubitId> = q_reg[0..128].to_vec();

    let c0 = b.alloc();
    let h = b.alloc();
    let b_sw = b.alloc();

    let cap = lehmer_q_cap();
    let audit = lehmer_peak_audit();
    if audit { b.reset_local_peak(); }
    let y_hi = b.alloc_n(y_hi_len);
    let emax_eff = emax.min(y_hi_len).min(31);
    {
        let ez = b.alloc_n(5);
        let tmp = b.alloc();
        let p_sw = b.alloc_n(extra_pool(b, cap, 0, 256));
        let mut y_ext = Vec::with_capacity(128 + y_hi_len);
        y_ext.extend_from_slice(&y_sl);
        y_ext.extend_from_slice(&y_hi);
        map_cp_fast_one_g(b, &y_ext, &r_sl, &q_sl, None, emax_eff, tail, &ez, tmp, None, c0, h, &p_sw, dirty);
        b.free_n(&p_sw);
        b.free(tmp);
        b.free_n(&ez);
    }
    let pk1 = if audit { b.reset_local_peak() } else { 0 };

    {
        let mut ctrls = Vec::with_capacity(q0_bits);
        for &q in &y_hi[..q0_bits] { b.x(q); ctrls.push(q); }
        mcx_dirty(b, &ctrls, b_sw, dirty);
        for &q in &y_hi[..q0_bits] { b.x(q); }
    }
    b.cx(b_sw, sign_lane);
    b.cx(sign_lane, m_bit_out);

    let (pk2a, pk2b);
    {
        let q_sw = b.alloc_n(q0_bits);
        let y_div_pad = &y_hi[..q0_bits];
        let y_extra = &y_hi[q0_bits..]; // len y_hi_len - q0_bits, clean |0>!
        let mut y_div = Vec::with_capacity(128 + q0_bits);
        y_div.extend_from_slice(&y_sl);
        y_div.extend_from_slice(y_div_pad);
        b.x(b_sw);
        {
            let p_sw = b.alloc_n(extra_pool(b, cap, 0, 256).max(if y_extra.is_empty() { 1 } else { 0 }));
            if y_extra.len() + p_sw.len() >= 2 {
                div_rem_nr_with_pad(b, &y_div, &r_sl, &q_sw, Some(b_sw), c0, h, &p_sw, dirty, y_extra);
            } else {
                let mut rpool = Vec::with_capacity(y_extra.len() + p_sw.len());
                rpool.extend_from_slice(y_extra);
                rpool.extend_from_slice(&p_sw);
                div_rem_fixed(b, &y_div, &r_sl, &q_sw, Some(b_sw), c0, h, &rpool, dirty);
            }
            b.free_n(&p_sw);
        }
        pk2a = if audit { b.reset_local_peak() } else { 0 };
        cswap_regs(b, b_sw, &r_sl, &q_sl);
        {
            let ez = b.alloc_n(5);
            let tmp = b.alloc();
            let p_sw = b.alloc_n(extra_pool(b, cap, 0, 256));
            let mut y_ext = Vec::with_capacity(128 + y_hi_len);
            y_ext.extend_from_slice(&y_div);
            y_ext.extend_from_slice(y_extra);

            b.begin();
            map_cp_fast_g(b, &y_ext, &r_sl, &q_sl, &[], b_sw, b_sw, emax_eff, tail, &ez, tmp, tmp, c0, h, &p_sw, dirty);
            let mcp_rec = b.end();

            b.play(&mcp_rec, false);
            let mut sub_pool = p_sw.clone();
            sub_pool.extend_from_slice(y_extra);
            add_prod_signed(b, &y_div, &r_sl, &q_sw, true, c0, h, &sub_pool, dirty);
            if y_extra.len() + p_sw.len() >= 2 {
                div_rem_nr_inv_with_pad(b, &y_div, &r_sl, &q_sw, Some(b_sw), c0, h, &p_sw, dirty, y_extra);
            } else {
                let mut rpool = Vec::with_capacity(1 + y_extra.len() + p_sw.len());
                rpool.push(tmp);
                rpool.extend_from_slice(y_extra);
                rpool.extend_from_slice(&p_sw);
                div_rem_inv(b, &y_div, &r_sl, &q_sw, Some(b_sw), c0, h, &rpool, dirty);
            }
            b.play(&mcp_rec, true);

            b.free_n(&p_sw);
            b.free(tmp);
            b.free_n(&ez);
        }
        b.free_n(&y_hi);
        b.x(b_sw);
        b.free_n(&q_sw);
        pk2b = if audit { b.reset_local_peak() } else { 0 };
    }

    {
        let ez = b.alloc_n(5);
        let tmp = b.alloc();
        let q_v2 = b.alloc_n(emax);
        let p_sw = b.alloc_n(extra_pool(b, cap, 0, 256));
        let mut q_ext = Vec::with_capacity(128 + emax);
        q_ext.extend_from_slice(&q_sl);
        q_ext.extend_from_slice(&q_v2);
        map_cp_fast_g(b, &q_ext, &y_sl, &r_sl, &[], b_sw, b_sw, emax, tail, &ez, tmp, tmp, c0, h, &p_sw, dirty);
        b.free_n(&p_sw);
        b.free_n(&q_v2);
        b.free(tmp);
        b.free_n(&ez);
        cswap_regs(b, b_sw, &r_sl, &q_sl);
        cswap_regs(b, b_sw, &y_sl, &q_sl);
    }
    let pk3 = if audit { b.reset_local_peak() } else { 0 };

    {
        let u_ck = b.alloc_n(w_ck + guard_ck);
        let p_sw = b.alloc_n(extra_pool(b, cap, 0, 256));
        b.begin();
        for &q in &u_ck { b.x(q); }
        top_prod_acc_signed(b, &u_ck, &y_sl, &r_sl, 256 - w_ck - guard_ck, true, c0, h, &p_sw, dirty);
        let u_rec = b.end();
        b.play(&u_rec, false);
        b.x(b_sw);
        ge_probe(b, &u_ck[guard_ck..], &q_sl[128 - w_ck..128], b_sw, None, c0, dirty);
        b.play(&u_rec, true);
        b.free_n(&p_sw);
        b.free_n(&u_ck);
    }
    if audit {
        let pk4 = b.reset_local_peak();
        eprintln!(
            "  [AUDIT SW_256 q0={} yhi={} emax={} wck={}] s1={} s2a={} s2b={} s3={} s4={}",
            q0_bits, y_hi_len, emax, w_ck, pk1, pk2a, pk2b, pk3, pk4
        );
    }

    b.free(b_sw);
    b.free(h);
    b.free(c0);
}

/// Ultra-low-qubit tapered payload schedule (`Q <= 715`, 54 cols!) with `B = 6 -> 5 -> 4 -> 3 -> 2 -> 1`,
/// hitting `ti = 16` cleanly for `ExactFromLowProbe`!
pub fn tapered_schedule_q725() -> Vec<ColSpec> {
    pl_sched_q715()
}

pub fn pl_sched_q715() -> Vec<ColSpec> {
    let mut v = Vec::new();
    let mut cur = 0usize;
    // t = 0..25: 5 x B=5 (tapered w = 28 -> 28 -> 28 -> 27 -> 26, q0 = 23, guard=2, STRICT Q <= 720!)
    for i in 0..5 {
        let w = if i < 3 { 28 } else if i == 3 { 27 } else { 26 };
        v.push(ColSpec { tprev: cur, ti: cur + 5, b_step: 5, w, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 });
        cur += 5;
    }
    // t = 25..45: 5 x B=4 (tapered w = 27 -> 27 -> 27 -> 27 -> 25, q0 = 23, guard=2, STRICT Q <= 720!)
    for i in 0..5 {
        let w = if i < 4 { 27 } else { 25 };
        v.push(ColSpec { tprev: cur, ti: cur + 4, b_step: 4, w, q0_bits: 23, m_lim: 6, emax: 22, tail: 31 });
        cur += 4;
    }
    // t = 45..69: 8 x B=3 (tapered w = 25 -> 24, q0 = 23, guard=2, STRICT Q <= 720!)
    for i in 0..8 {
        let w = if i < 7 { 25 } else { 24 };
        v.push(ColSpec { tprev: cur, ti: cur + 3, b_step: 3, w, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 });
        cur += 3;
    }
    // t = 69..97: 14 x B=2 (tapered w = 24 -> 23 -> 22 -> 21, q0 = 23, STRICT Q <= 720!)
    for i in 0..14 {
        let w = if i < 9 { 24 } else if i < 11 { 23 } else if i < 12 { 22 } else { 21 };
        v.push(ColSpec { tprev: cur, ti: cur + 2, b_step: 2, w, q0_bits: 23, m_lim: 3, emax: 22, tail: 31 });
        cur += 2;
    }
    // t = 97..110: 13 x B=1 (q0 = 23, ol0 = 29/27 NR -> STRICT Q <= 720!)
    for _ in 0..13 {
        v.push(ColSpec { tprev: cur, ti: cur + 1, b_step: 1, w: 16, q0_bits: 23, m_lim: 1, emax: 22, tail: 31 });
        cur += 1;
    }
    // t = 110..114: 4 x B=1 (q0 = 22, ol0 = 27 NR / 26 -> STRICT Q <= 720!)
    for _ in 0..4 {
        v.push(ColSpec { tprev: cur, ti: cur + 1, b_step: 1, w: 16, q0_bits: 22, m_lim: 1, emax: 22, tail: 31 });
        cur += 1;
    }
    // t = 114..118: 4 x B=1 (q0 = 20, ol0 = 26 -> Q=720)
    for _ in 0..4 {
        v.push(ColSpec { tprev: cur, ti: cur + 1, b_step: 1, w: 16, q0_bits: 20, m_lim: 1, emax: 22, tail: 31 });
        cur += 1;
    }
    // t = 118..123: 5 x B=1 (q0 = 19, ol0 = 25/24 -> Q=720)
    for _ in 0..5 {
        v.push(ColSpec { tprev: cur, ti: cur + 1, b_step: 1, w: 16, q0_bits: 19, m_lim: 1, emax: 22, tail: 31 });
        cur += 1;
    }
    // t = 123..128: 5 x B=1 (q0 = 18, ol0 = 23/22 -> Q=720)
    for _ in 0..5 {
        v.push(ColSpec { tprev: cur, ti: cur + 1, b_step: 1, w: 16, q0_bits: 18, m_lim: 1, emax: 22, tail: 31 });
        cur += 1;
    }
    assert_eq!(cur, 128);
    v
}

/// Dedicated aggressive NO-PAYLOAD schedule for `T2` and `T3` (STRICT `Q <= 720`, 39 cols!)
pub fn inv_sched_q715() -> Vec<ColSpec> {
    let mut v = Vec::new();
    let mut cur = 0usize;
    // t = 0..24: 4 x B=6 (w=29, guard=2 -> w-B=23, q0=23)
    for _ in 0..4 {
        v.push(ColSpec { tprev: cur, ti: cur + 6, b_step: 6, w: 29, q0_bits: 23, m_lim: 9, emax: 22, tail: 31 });
        cur += 6;
    }
    // t = 24..79: 11 x B=5 (w=28, guard=2 -> w-B=23, q0=23..24, STRICT Q <= 720!)
    for _ in 0..11 {
        let q0 = if cur < 69 { 23 } else { 24 };
        v.push(ColSpec { tprev: cur, ti: cur + 5, b_step: 5, w: 28, q0_bits: q0, m_lim: 7, emax: 22, tail: 31 });
        cur += 5;
    }
    // t = 79..99: 5 x B=4 (w=27, guard=2 -> w-B=23, q0=24!)
    for _ in 0..5 {
        v.push(ColSpec { tprev: cur, ti: cur + 4, b_step: 4, w: 27, q0_bits: 24, m_lim: 6, emax: 22, tail: 31 });
        cur += 4;
    }
    // t = 99..105: 2 x B=3 (tapered w = 25 -> 24, q0=24, STRICT Q <= 720!)
    for i in 0..2 {
        let w = if i == 0 { 25 } else { 24 };
        v.push(ColSpec { tprev: cur, ti: cur + 3, b_step: 3, w, q0_bits: 24, m_lim: 4, emax: 22, tail: 31 });
        cur += 3;
    }
    // t = 105..108: 1 x B=3 (w=24, q0=24, STRICT Q <= 720!)
    v.push(ColSpec { tprev: cur, ti: cur + 3, b_step: 3, w: 24, q0_bits: 24, m_lim: 4, emax: 22, tail: 31 });
    cur += 3;
    // t = 108..114: 3 x B=2 (tapered w = 24 -> 23 -> 22, q0=22, ol0=27 NR, STRICT Q <= 720!)
    for i in 0..3 {
        let w = 24 - i;
        v.push(ColSpec { tprev: cur, ti: cur + 2, b_step: 2, w, q0_bits: 22, m_lim: 3, emax: 22, tail: 31 });
        cur += 2;
    }
    // t = 114..128: 14 x B=1 (q0 = 20 at 114..116 NR, 21 at 116..118, 19 at 118..128 -> Q <= 720!)
    for _ in 0..14 {
        let q0 = if cur < 116 { 20 } else if cur < 118 { 21 } else { 19 };
        v.push(ColSpec { tprev: cur, ti: cur + 1, b_step: 1, w: 16, q0_bits: q0, m_lim: 1, emax: 22, tail: 31 });
        cur += 1;
    }
    assert_eq!(cur, 128);
    v
}

/// No-payload Self-Dual Inverter `T3` (`ring.len() == 256`) outputting `(y, sign_lane = s_y, m_bit_out = m_bit)`.
/// Note: Because `H^{-1} o SWITCH o H` is self-dual, `T2 = T3^{-1}` is exact inverse (uncomputes `s_y` and `m_bit`)!
pub fn f_self_dual_inv_256(
    b: &mut B,
    ring: &[QubitId],
    sign_lane: QubitId,
    m_bit_out: QubitId,
    sched: &[ColSpec],
    dirty: &[QubitId],
    invert: bool,
) {
    let mut q_reg: Vec<QubitId> = Vec::with_capacity(128);
    let mut col_recs: Vec<(usize, Vec<super::builder::G>)> = Vec::with_capacity(sched.len());
    let prev_allow = b.allow_rec_free;
    b.allow_rec_free = true;

    for (idx, cs) in sched.iter().enumerate() {
        let grow = cs.ti - q_reg.len();
        q_reg.extend(b.alloc_n(grow));
        if idx == 0 { b.x(q_reg[0]); }
        b.begin();
        h_col_256(b, ring, &q_reg, cs, sign_lane, dirty);
        let rec = b.end();
        b.play(&rec, false);
        col_recs.push((grow, rec));
    }

    let last = sched.last().unwrap();
    if !invert {
        switch_midpoint_256(b, ring, &q_reg, 19, 21, last.tail, sign_lane, m_bit_out, dirty);
    } else {
        b.begin();
        switch_midpoint_256(b, ring, &q_reg, 19, 21, last.tail, sign_lane, m_bit_out, dirty);
        let sw_rec = b.end();
        b.play(&sw_rec, true);
    }

    for (idx, (grow, rec)) in col_recs.into_iter().enumerate().rev() {
        b.play(&rec, true);
        if idx == 0 { b.x(q_reg[0]); }
        let new_len = q_reg.len() - grow;
        let freed = q_reg.split_off(new_len);
        b.free_n(&freed);
    }
    assert!(q_reg.is_empty());
    b.allow_rec_free = prev_allow;
}

pub fn f_self_dual_inv_256_cfg(
    b: &mut B,
    ring: &[QubitId],
    sign_lane: QubitId,
    m_bit_out: QubitId,
    cfg: &LehmerCfg,
    dirty: &[QubitId],
    invert: bool,
) {
    let mut q_reg: Vec<QubitId> = Vec::with_capacity(128);
    let mut col_recs: Vec<(usize, Vec<super::builder::G>)> = Vec::with_capacity(cfg.inv_sched.len());
    let prev_allow = b.allow_rec_free;
    b.allow_rec_free = true;

    for (idx, cs) in cfg.inv_sched.iter().enumerate() {
        let grow = cs.ti - q_reg.len();
        q_reg.extend(b.alloc_n(grow));
        if idx == 0 { b.x(q_reg[0]); }
        b.begin();
        h_col_256_cfg(
            b, ring, &q_reg, cs, sign_lane, dirty,
            cfg.inv_s0[idx], cfg.b1_acc_w,
        );
        let rec = b.end();
        b.play(&rec, false);
        col_recs.push((grow, rec));
    }

    if !invert {
        switch_midpoint_256_spec(b, ring, &q_reg, cfg.sw_256, sign_lane, m_bit_out, dirty);
    } else {
        b.begin();
        switch_midpoint_256_spec(b, ring, &q_reg, cfg.sw_256, sign_lane, m_bit_out, dirty);
        let sw_rec = b.end();
        b.play(&sw_rec, true);
    }

    for (idx, (grow, rec)) in col_recs.into_iter().enumerate().rev() {
        b.play(&rec, true);
        if idx == 0 { b.x(q_reg[0]); }
        let new_len = q_reg.len() - grow;
        let freed = q_reg.split_off(new_len);
        b.free_n(&freed);
    }
    assert!(q_reg.is_empty());
    b.allow_rec_free = prev_allow;
}

fn pl_w0_stock(tprev: usize) -> usize {
    if tprev >= 126 { 20 } else if tprev >= 123 { 21 } else if tprev >= 121 { 22 }
    else if tprev >= 118 { 23 } else if tprev >= 111 { 24 } else if tprev >= 104 { 25 }
    else if tprev >= 97 { 26 } else if tprev >= 45 { 27 } else { 28 }
}

fn inv_w0_stock(tprev: usize) -> usize {
    if tprev >= 126 { 21 } else if tprev >= 124 { 22 } else if tprev >= 122 { 23 }
    else if tprev >= 116 { 24 } else if tprev >= 108 { 25 } else if tprev >= 99 { 26 }
    else if tprev >= 45 { 27 } else { 28 }
}

fn pl_q0_stock(tprev: usize) -> usize {
    if tprev < 110 { 23 } else if tprev < 114 { 22 } else if tprev < 118 { 20 }
    else if tprev < 123 { 19 } else { 18 }
}

fn inv_q0_stock(tprev: usize) -> usize {
    if tprev < 69 { 23 } else if tprev < 108 { 24 } else if tprev < 114 { 22 }
    else if tprev < 116 { 20 } else if tprev < 118 { 21 } else { 19 }
}

pub fn stock_cfg() -> LehmerCfg {
    let pl_sched = pl_sched_q715();
    let inv_sched = inv_sched_q715();
    let pl_s0 = pl_sched.iter().map(|c| Step0Mode::Predict(pl_w0_stock(c.tprev))).collect();
    let inv_s0 = inv_sched.iter().map(|c| Step0Mode::Predict(inv_w0_stock(c.tprev))).collect();
    LehmerCfg {
        name: "stock".to_string(),
        cap: 720,
        pl_sched,
        inv_sched,
        pl_s0,
        inv_s0,
        sw_pl: SwitchSpec { q0_bits: 18, y_hi_len: 20, emax: 20, w_ck: 20, guard_ck: 3, tail: 31 },
        sw_256: SwitchSpec { q0_bits: 19, y_hi_len: 21, emax: 21, w_ck: 20, guard_ck: 3, tail: 31 },
        b1_acc_w: 28,
        b1_we: 32,
        low_probe_max: 20,
        pl_lzt_hi: 17,
    }
}

fn env_usize(key: &str) -> Option<usize> {
    std::env::var(key).ok().and_then(|v| v.trim().parse().ok())
}

/// Optimal `(q0_bits, y_hi_len)` switch split for budget `s = q0_bits + y_hi_len` on `super-v3`:
/// prefers `y_hi >= q0 + 1..2` (bounds `bl(t) + v2(r)`) while maximizing `q0` (e.g. `s=35 -> (17, 18)` at Q=690!).
fn opt_switch_qy_v3(s: usize, max_q: usize) -> (usize, usize) {
    if s >= 2 * max_q + 2 {
        return (max_q, max_q + 2);
    }
    let q0 = (s.saturating_sub(1) / 2).clamp(12, max_q);
    let y_hi = (s.saturating_sub(q0)).min(max_q + 2).max(q0);
    (q0, y_hi)
}

/// Closed-form sub-720 configuration generator calibrated to EXACT `super-v3` peaks (`<= cap`, 680..=720):
/// - Exploits `-13 Q` in `B=2` decoded Pass 2, `-55 Q` in Step A (`compute_c_from_bd`), `-2 Q` in switches (no `one_c`/`g_and`),
///   zero-overhead single-pass fused NR Step 0, `pl_lzt_hi = 19` (0 extra Q!), and `BSearch`/`Exact` Step 0 on tight `B=1` tails!
pub fn auto_cfg(cap: usize) -> LehmerCfg {
    let emax = env_usize("LEHMER_EMAX").unwrap_or_else(|| {
        if cap >= 688 { 22 } else if cap >= 684 { 20 } else { 18 }
    });
    let tail = env_usize("LEHMER_TAIL").unwrap_or(31);
    let b1_acc_w = env_usize("LEHMER_ACC").unwrap_or_else(|| {
        if cap >= 686 { 28 } else { 26 }
    });
    let b1_we = env_usize("LEHMER_WE").unwrap_or_else(|| {
        if cap >= 688 { 32 } else if cap >= 684 { 28 } else { 26 }
    });
    let low_probe_max = env_usize("LEHMER_LOW_PROBE").unwrap_or_else(|| {
        if cap >= 700 { 20 } else { 15 }
    });
    let pl_lzt_hi = env_usize("LEHMER_PL_LZT_HI").unwrap_or(19);
    let w_slack = env_usize("LEHMER_W_SLACK").unwrap_or(0);
    let bs_w0_thresh = env_usize("LEHMER_BS_W0");
    let bs_q0_thresh = env_usize("LEHMER_BS_Q0");
    let use_bsearch_env = env_usize("LEHMER_BSEARCH").unwrap_or(1) != 0;
    let use_exact_env = env_usize("LEHMER_EXACT").unwrap_or(1) != 0;

    // 1. Midpoint switches on `super-v3` (SW_PL s3.2b = 655 + y_hi + q0, s4 = 651 + q0 + w_ck + guard_ck; SW_256 s2b = 652 + y_hi + q0)
    let sw_pl = {
        let s_pl = cap.saturating_sub(655);
        let (mut q0, mut yhi) = opt_switch_qy_v3(s_pl, 21);
        if let Some(ov) = env_usize("LEHMER_SW_Q") { q0 = ov; }
        if let Some(ov) = env_usize("LEHMER_SW_YHI") { yhi = ov; }
        let sw_emax = env_usize("LEHMER_SW_EMAX").unwrap_or_else(|| yhi.min(if cap >= 700 { 20 } else { 18 }));
        let guard_ck = if cap >= 695 { 3 } else { 2 };
        let w_ck = env_usize("LEHMER_W_CK").unwrap_or_else(|| {
            cap.saturating_sub(651 + q0 + guard_ck).clamp(16, 20)
        });
        SwitchSpec { q0_bits: q0, y_hi_len: yhi, emax: sw_emax, w_ck, guard_ck, tail }
    };
    let sw_256 = {
        let s_256 = cap.saturating_sub(652);
        let (mut q0, mut yhi) = opt_switch_qy_v3(s_256, 22);
        if let Some(ov) = env_usize("LEHMER_SW256_Q") { q0 = ov; }
        if let Some(ov) = env_usize("LEHMER_SW256_YHI") { yhi = ov; }
        let sw_emax = yhi.min(if cap >= 700 { 21 } else { 19 });
        SwitchSpec { q0_bits: q0, y_hi_len: yhi, emax: sw_emax, w_ck: 20, guard_ck: 3, tail }
    };

    // Helper: pick optimal Step 0 (q0, Step0Mode) minimizing BOTH error rate and Toffoli subject to peak <= cap.
    let pick_step0 = |tprev: usize, ti: usize, b_step: usize, is_pl: bool| -> (usize, Step0Mode) {
        let lpad_s10 = if is_pl && b_step >= 3 { b_step - 2 } else { 0 };
        let base_s10 = (if is_pl { 534 } else { 531 }) + ti + lpad_s10;
        let q0_st = if is_pl { pl_q0_stock(tprev) } else { inv_q0_stock(tprev) };
        let w0_st = if is_pl { pl_w0_stock(tprev) } else { inv_w0_stock(tprev) };

        // Option P: step0_predict_q0 (prefer zero-overhead fused NR when w0 >= 22 still fits cap!)
        let mut q0_p = q0_st.max(if tprev < 114 { 22 } else { 20 });
        let mut w0_p = w0_st.max(26);
        // First try fitting within fused NR budget (base_s10 + 2) if possible while staying >= stock w0/q0:
        let fused_ok = base_s10 + 2 + q0_st + 2 * w0_st <= cap;
        let eff_base = if fused_ok { base_s10 + 2 } else { base_s10 };
        while eff_base + q0_p + 2 * w0_p > cap {
            if w0_p > q0_p + 1 {
                w0_p -= 1;
            } else if q0_p > 8 && (eff_base + q0_p + 2 * w0_p == cap + 1 || q0_p >= w0_p) {
                q0_p -= 1;
            } else if w0_p > 8 {
                w0_p -= 1;
            } else {
                q0_p = q0_p.saturating_sub(1);
                break;
            }
        }
        // Keep payload peak <= cap for Predict when free_q0_first is NOT eligible (tprev == 0 or low_probe):
        // (At tprev <= 20, cap >= 680 always has huge headroom.)

        let w0_min_ok = bs_w0_thresh.unwrap_or(if is_pl { 20 } else { 21 });
        let q0_min_ok = bs_q0_thresh.unwrap_or(18);
        if b_step != 1 || tprev == 0 || (!use_bsearch_env && !use_exact_env) || (w0_p >= w0_min_ok && q0_p >= q0_st.min(q0_min_ok)) {
            return (q0_p, Step0Mode::Predict(w0_p));
        }

        // Option E (preferred when Exact fits with high q0 >= 19 and k_ex >= q0 + 2, OR at tprev >= 124 when acc_w < 24!)
        let max_q0 = if is_pl { (cap.saturating_sub(526 + tprev) / 2).min(22) } else { 22 };
        let base_ex = (if is_pl { 785 } else { 782 }) - tprev;
        let exact_pref = env_usize("LEHMER_EXACT_FIRST").unwrap_or(0) != 0;
        if use_exact_env && exact_pref && cap > base_ex + 36 {
            let rem_e = cap - base_ex;
            let q0_e = ((rem_e.saturating_sub(2)) / 2).clamp(13, 21).min(max_q0);
            let k_ex = (rem_e - q0_e).min(q0_e + 2).max(q0_e);
            if q0_e >= 19 && k_ex >= q0_e + 2 {
                return (q0_e, Step0Mode::Exact(k_ex, k_ex.min(emax), tail));
            }
        }

        // Option B: step0_bsearch_advance (B==1 only! Peak: max(525 + tprev + q0 + acc_w, 526 + tprev + 2*q0) on PL; 522 + tprev + q0 + acc_w on INV)
        // Cap acc_w at 28 (0 new flags/100k in paired oracle; frees +4 Q for p_bs carry pool and cuts product terms 24%!)
        let bs_acc_cap = env_usize("LEHMER_BS_ACC").unwrap_or(28);
        let base_b = (if is_pl { 525 } else { 522 }) + tprev;
        let rem_b = cap.saturating_sub(base_b);
        let mut q0_b = ((rem_b.saturating_sub(8)) / 2).clamp(12, 21).min(max_q0);
        let acc_w = rem_b.saturating_sub(q0_b).min(bs_acc_cap);
        if rem_b > q0_b + acc_w {
            q0_b = (rem_b - acc_w).min(21).min(max_q0);
        }

        if use_exact_env && tprev >= 124 && acc_w < 24 && cap > base_ex + 28 {
            let rem_e = cap - base_ex;
            let q0_e = ((rem_e.saturating_sub(2)) / 2).clamp(13, 21).min(max_q0);
            let k_ex = (rem_e - q0_e).min(q0_e + 3).max(q0_e);
            if q0_e >= q0_b && k_ex >= 16 {
                return (q0_e, Step0Mode::Exact(k_ex, k_ex.min(emax), tail));
            }
        }

        if use_bsearch_env && acc_w >= 18 && q0_b >= 12 {
            (q0_b, Step0Mode::BSearch(acc_w))
        } else {
            (q0_p, Step0Mode::Predict(w0_p))
        }
    };

    // 2. Build PL schedule calibrated to EXACT `super-v3` S1.1 + S2-4 + Step 0 peaks!
    //    `B=2` decoded Pass 2 is 546 + ti + 3*w (-13 Q narrower than old kernels -> +13 fewer B=1 cols!)
    //    Exact `e_fib` sums for B=5,4,3 are 24,17,9 -> c_s11 = 607, 589, 570!
    let mut pl_sched = Vec::new();
    let mut pl_s0 = Vec::new();
    let mut cur = 0usize;
    while cur < 128 {
        let mut chosen = None;
        // (b_step, m_lim, c_s11, w_pref, w_min)
        let tiers: [(usize, usize, usize, usize, usize); 4] = [
            (5, 7, 607, 28, 26),
            (4, 6, 589, 27, 25),
            (3, 4, 570, 25, 24),
            (2, 3, 546, 24, 22),
        ];
        for &(bs, ml, c_b, w_pref, w_min) in &tiers {
            if cur + bs > 128 { continue; }
            let ti = cur + bs;
            let t0_pen = if cur == 0 { bs } else { 0 };
            let kp_pen = if cur <= low_probe_max { 1 } else { 0 };
            let need_min = ti + 3 * (w_min + w_slack) + c_b + t0_pen + kp_pen;
            if need_min <= cap {
                let w_max = (cap - ti - c_b - t0_pen - kp_pen) / 3;
                let w = w_max.min(w_pref);
                let s24_est = 529 + ti + 8 * bs + emax + kp_pen;
                let step_a_est = if bs == 2 { 542 + ti + kp_pen } else { 530 + ti + 14 * bs + ml + kp_pen };
                // Keep B >= 2 Step 0 at high accuracy (q0 >= 22, w0 >= 25)!
                let s0_ok = 534 + ti + bs.saturating_sub(2) + 22 + 2 * 25 + kp_pen <= cap;
                if s24_est <= cap && step_a_est <= cap && s0_ok {
                    chosen = Some((bs, ml, w));
                    break;
                }
            }
        }
        let (bs, ml, w) = chosen.unwrap_or((1, 1, 16));
        let ti = cur + bs;
        let (q0, s0) = pick_step0(cur, ti, bs, true);
        pl_sched.push(ColSpec { tprev: cur, ti, b_step: bs, w, q0_bits: q0, m_lim: ml, emax, tail });
        pl_s0.push(s0);
        cur = ti;
    }

    // 3. Build INV schedule calibrated to EXACT `super-v3` S1.1 + `compute_c_from_bd` (-55 Q!) + Step 0 peaks!
    let mut inv_sched = Vec::new();
    let mut inv_s0 = Vec::new();
    let mut cur = 0usize;
    while cur < 128 {
        let mut chosen = None;
        // (b_step, m_lim, c_p1, w_pref, w_min) where Pass 1 = 527 + ti + 7*B + m + 2*w
        let tiers: [(usize, usize, usize, usize, usize); 5] = [
            (6, 9, 578, 29, 27),
            (5, 7, 569, 28, 26),
            (4, 6, 561, 27, 25),
            (3, 4, 552, 25, 24),
            (2, 3, 544, 24, 22),
        ];
        for &(bs, ml, c_b, w_pref, w_min) in &tiers {
            if cur + bs > 128 { continue; }
            let ti = cur + bs;
            let lzt_m = (if cur < 64 { 22usize } else { 19usize }).min(cur.max(1).saturating_sub(1));
            let step_a_pk = if bs == 2 { 533 + ti } else { 527 + ti + 11 * bs + ml };
            let s5_pk = 530 + ti + 11 * bs + ml;
            if step_a_pk > cap || s5_pk > cap { continue; }
            let need_p1 = ti + 2 * (w_min + w_slack) + c_b;
            let need_uv = 532 + ti + 3 * bs + 2 * (w_min + w_slack) + lzt_m;
            // Keep B >= 2 Step 0 at high accuracy (q0 >= 22, w0 >= 25)!
            let s0_ok = 531 + ti + 22 + 2 * 25 <= cap;
            if need_p1 <= cap && need_uv <= cap && s0_ok {
                let w_max_p1 = (cap - ti - c_b) / 2;
                let w_max_uv = cap.saturating_sub(532 + ti + 3 * bs + lzt_m) / 2;
                let w = w_max_p1.min(w_max_uv).min(w_pref).max(w_min);
                chosen = Some((bs, ml, w));
                break;
            }
        }
        let (bs, ml, w) = chosen.unwrap_or((1, 1, 16));
        let ti = cur + bs;
        let (q0, s0) = pick_step0(cur, ti, bs, false);
        inv_sched.push(ColSpec { tprev: cur, ti, b_step: bs, w, q0_bits: q0, m_lim: ml, emax, tail });
        inv_s0.push(s0);
        cur = ti;
    }

    LehmerCfg {
        name: format!("auto:{cap}"),
        cap,
        pl_sched,
        inv_sched,
        pl_s0,
        inv_s0,
        sw_pl,
        sw_256,
        b1_acc_w,
        b1_we,
        low_probe_max,
        pl_lzt_hi,
    }
}

pub fn preset_cfg(name: &str) -> LehmerCfg {
    if name == "stock" {
        return stock_cfg();
    }
    if let Some(rest) = name.strip_prefix("auto:") {
        if let Ok(cap) = rest.parse::<usize>() {
            return auto_cfg(cap);
        }
    }
    if let Some(rest) = name.strip_prefix('q') {
        if let Ok(cap) = rest.parse::<usize>() {
            let mut c = auto_cfg(cap);
            c.name = name.to_string();
            return c;
        }
    }
    panic!("Unknown LEHMER_PRESET '{name}' (use stock, q719..q680, or auto:<CAP>)");
}

pub fn point_add_lehmer_cfg(b: &mut B, cfg: &LehmerCfg) -> (Vec<QubitId>, Vec<QubitId>) {
    use super::modp_frogdrop::ctrl_neg_nm;
    use super::pointadd_frogdrop::{modadd_cl, sq_horner};
    use crate::circuit::BitId;

    let prev_cap = set_lehmer_q_cap(cfg.cap);

    let x = b.alloc_n(256);
    let y = b.alloc_n(256);
    b.declare_qubits(0, &x);
    b.declare_qubits(1, &y);
    let ox: Vec<BitId> = b.declare_bits(2, 256);
    let oy: Vec<BitId> = b.declare_bits(3, 256);

    let cl_op = |b: &mut B, z: &[QubitId], c: &[BitId], sub: bool, dirty: &[QubitId]| {
        let t = b.alloc_n(128);
        let f = b.alloc_n(3);
        modadd_cl(b, z, c, sub, &t, f[0], f[1], f[2], dirty);
        b.free_n(&f);
        b.free_n(&t);
    };

    cl_op(b, &x, &ox, true, &y);
    cl_op(b, &y, &oy, true, &x);

    let refl_x = b.alloc();
    let sign_lane = b.alloc();
    let m_bit = b.alloc();

    b.cx(x[255], refl_x);
    ctrl_neg_nm(b, &x, Some(refl_x), &y);

    let t0 = b.tof;
    {
        let p_pad = b.alloc_n(3);
        let mut p_reg = y.clone();
        p_reg.extend_from_slice(&p_pad);
        f_self_dual_pl_cfg(b, &x, &p_reg, sign_lane, m_bit, cfg);
        b.free_n(&p_pad);
    }
    let t1 = b.tof;

    ctrl_neg_nm(b, &y, Some(m_bit), &x);
    ctrl_neg_nm(b, &y, Some(refl_x), &x);

    f_self_dual_inv_256_cfg(b, &x, sign_lane, m_bit, cfg, &y, true);
    let t2 = b.tof;

    ctrl_neg_nm(b, &x, Some(refl_x), &y);
    b.cx(x[255], refl_x);

    {
        let d_sq = b.alloc();
        sq_horner(b, &x, &y, d_sq);
        b.free(d_sq);
    }
    for _ in 0..3 {
        cl_op(b, &x, &ox, true, &y);
    }

    b.cx(x[255], refl_x);
    ctrl_neg_nm(b, &x, Some(refl_x), &y);

    let t2b = b.tof;
    f_self_dual_inv_256_cfg(b, &x, sign_lane, m_bit, cfg, &y, false);
    let t3 = b.tof;

    ctrl_neg_nm(b, &y, Some(m_bit), &x);
    ctrl_neg_nm(b, &y, Some(refl_x), &x);

    {
        let p_pad = b.alloc_n(3);
        let mut p_reg = y.clone();
        p_reg.extend_from_slice(&p_pad);
        f_self_dual_pl_inv_cfg(b, &x, &p_reg, sign_lane, m_bit, cfg);
        b.free_n(&p_pad);
    }
    let t4 = b.tof;

    if std::env::var("LEHMER_PROF").is_ok() {
        let n_bs_pl = cfg.pl_s0.iter().filter(|e| matches!(e, Step0Mode::BSearch(_))).count();
        let n_ex_pl = cfg.pl_s0.iter().filter(|e| matches!(e, Step0Mode::Exact(..))).count();
        let n_b1_pl = cfg.pl_sched.iter().filter(|c| c.b_step == 1).count();
        let n_bs_inv = cfg.inv_s0.iter().filter(|e| matches!(e, Step0Mode::BSearch(_))).count();
        let n_ex_inv = cfg.inv_s0.iter().filter(|e| matches!(e, Step0Mode::Exact(..))).count();
        let n_b1_inv = cfg.inv_sched.iter().filter(|c| c.b_step == 1).count();
        eprintln!(
            "=== PRESET={} cap={} pl_cols={}(b1={},bs={},ex={}) inv_cols={}(b1={},bs={},ex={}) sw_pl={:?} sw_256={:?} acc={} we={} lp={} lzt={} ===",
            cfg.name, cfg.cap, cfg.pl_sched.len(), n_b1_pl, n_bs_pl, n_ex_pl,
            cfg.inv_sched.len(), n_b1_inv, n_bs_inv, n_ex_inv,
            cfg.sw_pl, cfg.sw_256, cfg.b1_acc_w, cfg.b1_we, cfg.low_probe_max, cfg.pl_lzt_hi
        );
        eprintln!(
            "=== BREAKDOWN: T1={} | T2={} | T3={} | T4={} | peak={} ===",
            t1 - t0, t2 - t1, t3 - t2b, t4 - t3, b.peak
        );
    }

    ctrl_neg_nm(b, &x, Some(refl_x), &y);
    b.cx(x[255], refl_x);

    b.free(m_bit);
    b.free(sign_lane);
    b.free(refl_x);

    ctrl_neg_nm(b, &y, None, &x);
    cl_op(b, &x, &ox, false, &y);
    cl_op(b, &y, &oy, true, &x);

    b.x_barrier(QubitId(super::NONCE as u64));
    b.x_barrier(QubitId(super::NONCE as u64));

    set_lehmer_q_cap(prev_cap);
    (x, y)
}

pub fn point_add_lehmer_from_env(b: &mut B) -> (Vec<QubitId>, Vec<QubitId>) {
    let preset = std::env::var("LEHMER_PRESET").unwrap_or_else(|_| super::DEFAULT_PRESET.to_string());
    let cfg = preset_cfg(&preset);
    point_add_lehmer_cfg(b, &cfg)
}
/// Self-Dual Bounded-Overshoot Lehmer 3-of-4 Euclid + Macro-Block Payload!
/// Four traversals: `T1 = F_pl`, `T2 = F^{-1}`, `sq_horner`, `T3 = F`, `T4 = T1^{-1}`!
pub fn point_add_lehmer(b: &mut B, sched: &[ColSpec]) -> (Vec<QubitId>, Vec<QubitId>) {
    point_add_lehmer_pair(b, sched, &inv_sched_q715())
}

pub fn point_add_lehmer_pair(
    b: &mut B,
    pl_sched: &[ColSpec],
    inv_sched: &[ColSpec],
) -> (Vec<QubitId>, Vec<QubitId>) {
    use super::modp_frogdrop::ctrl_neg_nm;
    use super::pointadd_frogdrop::{modadd_cl, sq_horner};
    use crate::circuit::BitId;

    let x = b.alloc_n(256);
    let y = b.alloc_n(256);
    b.declare_qubits(0, &x);
    b.declare_qubits(1, &y);
    let ox: Vec<BitId> = b.declare_bits(2, 256);
    let oy: Vec<BitId> = b.declare_bits(3, 256);

    let cl_op = |b: &mut B, z: &[QubitId], c: &[BitId], sub: bool, dirty: &[QubitId]| {
        let t = b.alloc_n(128);
        let f = b.alloc_n(3);
        modadd_cl(b, z, c, sub, &t, f[0], f[1], f[2], dirty);
        b.free_n(&f);
        b.free_n(&t);
    };

    // 1. dx = x - ox, dy = y - oy
    cl_op(b, &x, &ox, true, &y);
    cl_op(b, &y, &oy, true, &x);

    let refl_x = b.alloc();
    let sign_lane = b.alloc();
    let m_bit = b.alloc();

    // 2. Reflect dx -> xr in (0, p/2]
    b.cx(x[255], refl_x);
    ctrl_neg_nm(b, &x, Some(refl_x), &y);

    // 3. T1 = F_pl(xr, dy) -> (inv_xr, (-1)^{m_bit + refl_x} * lambda, s_y, m_bit)
    let t0 = b.tof;
    {
        let p_pad = b.alloc_n(3);
        let mut p_reg = y.clone();
        p_reg.extend_from_slice(&p_pad);
        f_self_dual_pl(b, &x, &p_reg, sign_lane, m_bit, pl_sched);
        b.free_n(&p_pad);
    }
    let t1 = b.tof;

    // 4. Fix lambda sign -> y[0..256] = +lambda
    ctrl_neg_nm(b, &y, Some(m_bit), &x);
    ctrl_neg_nm(b, &y, Some(refl_x), &x);

    // 5. T2 = F^{-1}(inv_xr) -> restores xr, uncomputes sign_lane and m_bit! (p_pad freed -> +3 Q!)
    f_self_dual_inv_256(b, &x, sign_lane, m_bit, inv_sched, &y, true);
    let t2 = b.tof;

    // Unreflect xr -> dx
    ctrl_neg_nm(b, &x, Some(refl_x), &y);
    b.cx(x[255], refl_x);

    // 6. x <- dx' = lambda^2 - dx - 3*ox
    {
        let d_sq = b.alloc();
        sq_horner(b, &x, &y, d_sq);
        b.free(d_sq);
    }
    for _ in 0..3 {
        cl_op(b, &x, &ox, true, &y);
    }

    // 7. Reflect dx' -> xr' in (0, p/2]
    b.cx(x[255], refl_x);
    ctrl_neg_nm(b, &x, Some(refl_x), &y);

    // 8. T3 = F(xr') -> (inv_xr', s_y', m_bit') (p_pad freed -> +3 Q!)
    let t2b = b.tof;
    f_self_dual_inv_256(b, &x, sign_lane, m_bit, inv_sched, &y, false);
    let t3 = b.tof;

    // 9. Pre-sign lambda -> (-1)^{m_bit' + refl_x'} * lambda
    ctrl_neg_nm(b, &y, Some(m_bit), &x);
    ctrl_neg_nm(b, &y, Some(refl_x), &x);

    // 10. T4 = T1^{-1}(inv_xr', ...) -> (xr', lambda * dx', |0>, |0>)!
    {
        let p_pad = b.alloc_n(3);
        let mut p_reg = y.clone();
        p_reg.extend_from_slice(&p_pad);
        f_self_dual_pl_inv(b, &x, &p_reg, sign_lane, m_bit, pl_sched);
        b.free_n(&p_pad);
    }
    let t4 = b.tof;

    if std::env::var("LEHMER_PROF").is_ok() {
        eprintln!(
            "=== BREAKDOWN: T1={} | T2={} | T3={} | T4={} | peak={} ===",
            t1 - t0, t2 - t1, t3 - t2b, t4 - t3, b.peak
        );
    }

    // Unreflect xr' -> dx'
    ctrl_neg_nm(b, &x, Some(refl_x), &y);
    b.cx(x[255], refl_x);

    b.free(m_bit);
    b.free(sign_lane);
    b.free(refl_x);

    // 11. y3 = -(lambda * dx') - oy, x3 = dx' + ox
    ctrl_neg_nm(b, &y, None, &x);
    cl_op(b, &x, &ox, false, &y);
    cl_op(b, &y, &oy, true, &x);

    b.x_barrier(QubitId(super::NONCE as u64));
    b.x_barrier(QubitId(super::NONCE as u64));
    (x, y)
}

#[cfg(test)]
mod tests {
    use super::*;
    use super::super::frogdrop_sched::{p, N};
    use super::super::lehmer_inv::tapered_schedule_24;
    use super::super::tests_frogdrop::{run, Rng};

    fn put_n(w: &mut [u64], qs: &[QubitId], shot: usize, v: &N) {
        for (i, &q) in qs.iter().enumerate() {
            if v.bit(i) { w[q.0 as usize] |= 1 << shot } else { w[q.0 as usize] &= !(1 << shot) }
        }
    }
    fn get_n(w: &mut [u64], qs: &[QubitId], shot: usize) -> N {
        let mut v = N::ZERO;
        for (i, &q) in qs.iter().enumerate() {
            if (w[q.0 as usize] >> shot) & 1 == 1 { v |= N::from(1u64) << i; }
        }
        v
    }

    fn euclid_walk(xr: N, pp: N) -> (Vec<N>, Vec<N>) {
        let (mut r, mut t) = (vec![pp, xr], vec![N::ZERO, N::from(1u64)]);
        while !r[r.len() - 1].is_zero() {
            let n = r.len();
            let q = r[n - 2] / r[n - 1];
            let rn = r[n - 2] - q * r[n - 1];
            let tn = t[n - 2] + q * t[n - 1];
            r.push(rn);
            t.push(tn);
        }
        (r, t)
    }

    /// Encode signed-mag (d, L_abs, L_neg) into 259-Q `p_reg`!
    fn put_pl(w: &mut [u64], p_reg: &[QubitId], shot: usize, d: &N, l_abs: &N, l_neg: bool) {
        for i in 0..259 { w[p_reg[i].0 as usize] &= !(1 << shot); }
        for i in 0..256 {
            if d.bit(i) { w[p_reg[i].0 as usize] |= 1 << shot; }
        }
        for k in 0..256 {
            if l_abs.bit(k) {
                assert!(257 - k >= d.bit_len(), "overlap d/L in put_pl!");
                w[p_reg[257 - k].0 as usize] |= 1 << shot;
            }
        }
        if l_neg { w[p_reg[258].0 as usize] |= 1 << shot; }
    }

    /// Signed (d_{k-1}, |L_{k-1}|, L_neg) after steps 1..k-1
    fn payload_to(dy: N, r: &[N], t: &[N], j_stop: usize) -> (N, N, bool) {
        let mut d = dy;
        let mut l_abs = N::ZERO;
        let mut l_neg = false;
        for k in 1..j_stop {
            let e = d / r[k];
            d -= e * r[k];
            let term = e * t[k];
            let term_neg = k % 2 == 0;
            if term.is_zero() { continue; }
            if l_abs.is_zero() {
                l_abs = term;
                l_neg = term_neg;
            } else if l_neg == term_neg {
                l_abs += term;
            } else if l_abs >= term {
                l_abs -= term;
                if l_abs.is_zero() { l_neg = false; }
            } else {
                l_abs = term - l_abs;
                l_neg = term_neg;
            }
        }
        (d, l_abs, l_neg)
    }

    /// 64-shot exact quantum gate test of `h_col_pl` across 4 representative columns (col 0, col 8, col 14, col 16)!
    #[test]
    fn lehmer_h_col_pl_gate_test() {
        let pp = p();
        let mut rng = Rng::new(202699);

        let configs = [
            ("COL-0  (t=0->8, B=8)",    ColSpec { tprev: 0,   ti: 8,   b_step: 8, w: 26, q0_bits: 18, m_lim: 11, emax: 16, tail: 26 }),
            ("COL-8  (t=56->64, B=8)",  ColSpec { tprev: 56,  ti: 64,  b_step: 8, w: 26, q0_bits: 18, m_lim: 11, emax: 16, tail: 26 }),
            ("COL-14 (t=112->116, B=4)",ColSpec { tprev: 112, ti: 116, b_step: 4, w: 20, q0_bits: 16, m_lim: 6,  emax: 16, tail: 26 }),
            ("COL-16 (t=126->128, B=2)",ColSpec { tprev: 126, ti: 128, b_step: 2, w: 16, q0_bits: 15, m_lim: 3,  emax: 16, tail: 26 }),
        ];

        for (label, cs) in configs {
            let tprev_lim = if cs.tprev == 0 { N::from(1u64) } else { N::from(1u64) << cs.tprev };
            let ti_lim = N::from(1u64) << cs.ti;

            struct Case {
                rj: N, tm1: N, tj: N, dj: N, lj_abs: N, lj_neg: bool, sl_in: u64,
                rjp: N, tjp1: N, tjp: N, djp: N, ljp_abs: N, ljp_neg: bool, sl_out: u64,
            }
            let mut cases = Vec::new();
            while cases.len() < 64 {
                let mut xr = rng.below(256);
                if xr.is_zero() || xr >= pp { continue; }
                if xr > (pp >> 1) { xr = pp - xr; }
                let mut dy = rng.below(256);
                if dy >= pp { dy -= pp; }
                let (r, t) = euclid_walk(xr, pp);
                let nn = r.len() - 1;
                let mut j = 1usize;
                while j + 1 < nn && t[j + 1] < tprev_lim { j += 1; }
                let mut jp = j;
                while jp + 1 < nn && t[jp + 1] < ti_lim { jp += 1; }
                // Skip rare huge q0 > 2^{q0_bits}
                if (r[j - 1] / r[j]).bit_len() > cs.q0_bits { continue; }
                if t[jp].trailing_zeros() > cs.emax || t[j].trailing_zeros() > cs.emax { continue; }
                let (dj, lj_abs, lj_neg) = payload_to(dy, &r, &t, j);
                let (djp, ljp_abs, ljp_neg) = payload_to(dy, &r, &t, jp);
                cases.push(Case {
                    rj: r[j], tm1: t[j - 1], tj: t[j], dj, lj_abs, lj_neg, sl_in: ((j - 1) & 1) as u64,
                    rjp: r[jp], tjp1: t[jp - 1], tjp: t[jp], djp, ljp_abs, ljp_neg, sl_out: ((jp - 1) & 1) as u64,
                });
            }

            let mut b = B::new();
            let ring = b.alloc_n(256);
            let q_reg = b.alloc_n(cs.ti);
            let p_reg = b.alloc_n(259);
            let sign_lane = b.alloc();

            let tof0 = b.tof;
            h_col_pl(&mut b, &ring, &q_reg, &p_reg, &cs, sign_lane);
            b.flush_dependency();
            eprintln!(
                "=== {} === peak_Q={} | live_end={} | TOTAL={} T | ops={}",
                label, b.peak, b.live, b.tof - tof0, b.ops.len()
            );

            let mut sim = run(&b.ops, b.peak as usize, &|w_sim| {
                for (s, c) in cases.iter().enumerate() {
                    put_n(w_sim, &ring[0..256 - cs.tprev], s, &c.rj);
                    for k in 0..cs.tprev {
                        if c.tm1.bit(k) { w_sim[ring[255 - k].0 as usize] |= 1 << s; }
                    }
                    put_n(w_sim, &q_reg[0..cs.tprev.max(1)], s, &c.tj);
                    put_pl(w_sim, &p_reg, s, &c.dj, &c.lj_abs, c.lj_neg);
                    if c.sl_in == 1 { w_sim[sign_lane.0 as usize] |= 1 << s; }
                }
            });

            assert_eq!(sim.phase, 0, "{label}: PHASE ERROR {:016x}", sim.phase);
            for (s, c) in cases.iter().enumerate() {
                let gr = get_n(&mut sim.q, &ring[0..256 - cs.ti], s);
                let mut gtm1 = N::ZERO;
                for k in 0..cs.ti {
                    if (sim.q[ring[255 - k].0 as usize] >> s) & 1 == 1 { gtm1 |= N::from(1u64) << k; }
                }
                let gtjp = get_n(&mut sim.q, &q_reg, s);
                let gsl = (sim.q[sign_lane.0 as usize] >> s) & 1;

                // Expected p_reg bit-for-bit!
                let mut exp_p = vec![0u64; 259];
                for i in 0..256 { if c.djp.bit(i) { exp_p[i] = 1; } }
                for k in 0..256 { if c.ljp_abs.bit(k) { exp_p[257 - k] = 1; } }
                if c.ljp_neg { exp_p[258] = 1; }
                let mut got_p = vec![0u64; 259];
                for i in 0..259 { got_p[i] = (sim.q[p_reg[i].0 as usize] >> s) & 1; }

                assert_eq!(gr, c.rjp, "{label} shot {s}: r_jp mismatch");
                assert_eq!(gtm1, c.tjp1, "{label} shot {s}: t_{{jp-1}} mismatch");
                assert_eq!(gtjp, c.tjp, "{label} shot {s}: t_jp mismatch");
                assert_eq!(gsl, c.sl_out, "{label} shot {s}: sign_lane mismatch");
                assert_eq!(got_p, exp_p, "{label} shot {s}: p_reg (d, L) mismatch!");
            }
            eprintln!("  >>> ALL 64 SHOTS OF {} PASSED 100.000% (ZERO PHASE, ZERO GARBAGE)!", label);
        }
    }

    /// 64-shot exact quantum gate test of the ENTIRE 256-bit `f_self_dual_pl_known_sy`!
    /// Verifies BOTH `x * y === (-1)^{s_y} mod p` AND `p_out === (-1)^{m_bit} * dy / x mod p`!
    #[test]
    fn lehmer_full_f_pl_gate_test() {
        let pp = p();
        let mut rng = Rng::new(20261214);
        let sched = tapered_schedule_24();

        struct FullCase { x: N, dy: N, y: N, sy_neg: u64, lam: N }
        let mut cases = Vec::new();
        while cases.len() < 64 {
            let mut xr = rng.below(256);
            if xr.is_zero() || xr >= pp { continue; }
            if xr > (pp >> 1) { xr = pp - xr; }
            let mut dy = rng.below(256);
            if dy >= pp { dy -= pp; }
            let (r, t) = euclid_walk(xr, pp);
            let nn = r.len() - 1;
            let y = t[nn - 1];
            let sy_neg = ((nn - 2) & 1) as u64;
            // lam = dy / xr mod p = (-1)^{sy_neg} * dy * y mod p
            let mut lam = dy.mul_mod(y, pp);
            if sy_neg == 1 && !lam.is_zero() { lam = pp - lam; }
            assert_eq!(lam.mul_mod(xr, pp), dy);
            cases.push(FullCase { x: xr, dy, y, sy_neg, lam });
        }

        let mut b = B::new();
        let ring = b.alloc_n(256);
        let p_reg = b.alloc_n(259);
        let s_y_in = b.alloc();
        let m_bit = b.alloc();

        let tof0 = b.tof;
        f_self_dual_pl_known_sy(&mut b, &ring, &p_reg, s_y_in, m_bit, &sched);
        b.flush_dependency();
        eprintln!(
            "=== FULL 256-BIT SECP256K1 SELF-DUAL PAYLOAD INVERTER F_pl ===\n  cols={} | peak_Q={} | live_end={} | TOTAL_F_PL_TOF={} T | ops={}",
            sched.len(), b.peak, b.live, b.tof - tof0, b.ops.len()
        );

        let mut sim = run(&b.ops, b.peak as usize, &|w_sim| {
            for (s, c) in cases.iter().enumerate() {
                put_n(w_sim, &ring, s, &c.x);
                put_n(w_sim, &p_reg[0..256], s, &c.dy);
                if c.sy_neg == 1 { w_sim[s_y_in.0 as usize] |= 1 << s; }
            }
        });

        let mut mm_y = 0usize;
        let mut mm_lam = 0usize;
        let mut gap_err = 0usize;
        for (s, c) in cases.iter().enumerate() {
            let gy = get_n(&mut sim.q, &ring, s);
            let glam = get_n(&mut sim.q, &p_reg[0..256], s);
            let p_hi = get_n(&mut sim.q, &p_reg[256..259], s);
            let mb = (sim.q[m_bit.0 as usize] >> s) & 1;
            if gy != c.y { mm_y += 1; }
            let exp_lam = if mb == 1 && !c.lam.is_zero() { pp - c.lam } else { c.lam };
            if glam != exp_lam {
                mm_lam += 1;
                if mm_lam <= 5 {
                    eprintln!("  SHOT {s} LAM MISMATCH: mb={mb} got={glam} exp={exp_lam}");
                }
            }
            if !p_hi.is_zero() { gap_err += 1; }
        }
        eprintln!(
            "=== 64-SHOT EXACT QUANTUM RESULT: mm_y={}/64 | mm_lam={}/64 | phase={:016x} | gap_err={} ===",
            mm_y, mm_lam, sim.phase, gap_err
        );
        assert_eq!(sim.phase, 0, "PHASE ERROR: {:016x}", sim.phase);
        assert_eq!(mm_y, 0, "INVERSE MISMATCHES: {mm_y}/64");
        assert_eq!(mm_lam, 0, "PAYLOAD LAMBDA MISMATCHES: {mm_lam}/64");
        assert_eq!(gap_err, 0, "P_REG HI GARBAGE: {gap_err}");
    }

    /// 64-shot exact quantum gate test of `T1 = f_self_dual_pl` (UNKNOWN `s_y` on entry!)
    /// AND its exact inverse `T4 = f_self_dual_pl_inv`!
    #[test]
    fn lehmer_t1_unknown_sy_gate_test() {
        let pp = p();
        let mut rng = Rng::new(20261215);
        let sched = tapered_schedule_q725();

        struct T1Case { x: N, dy: N, y: N, sy_neg: u64, lam: N }
        let mut cases = Vec::new();
        while cases.len() < 64 {
            let mut xr = rng.below(256);
            if xr.is_zero() || xr >= pp { continue; }
            if xr > (pp >> 1) { xr = pp - xr; }
            let mut dy = rng.below(256);
            if dy >= pp { dy -= pp; }
            let (r, t) = euclid_walk(xr, pp);
            let nn = r.len() - 1;
            let y = t[nn - 1];
            let sy_neg = ((nn - 2) & 1) as u64;
            let mut lam = dy.mul_mod(y, pp);
            if sy_neg == 1 && !lam.is_zero() { lam = pp - lam; }
            cases.push(T1Case { x: xr, dy, y, sy_neg, lam });
        }

        let mut b = B::new();
        let ring = b.alloc_n(256);
        let p_reg = b.alloc_n(259);
        let sign_lane = b.alloc();
        let m_bit = b.alloc();

        let tof0 = b.tof;
        f_self_dual_pl(&mut b, &ring, &p_reg, sign_lane, m_bit, &sched);
        b.flush_dependency();
        eprintln!(
            "=== FULL T1 (UNKNOWN s_y!) F_pl ===\n  cols={} | peak_Q={} | live_end={} | TOTAL_T1_TOF={} T | ops={}",
            sched.len(), b.peak, b.live, b.tof - tof0, b.ops.len()
        );

        let mut sim = run(&b.ops, b.peak as usize, &|w_sim| {
            for (s, c) in cases.iter().enumerate() {
                put_n(w_sim, &ring, s, &c.x);
                put_n(w_sim, &p_reg[0..256], s, &c.dy);
            }
        });

        let mut mm_y = 0usize;
        let mut mm_sy = 0usize;
        let mut mm_lam = 0usize;
        let mut gap_err = 0usize;
        for (s, c) in cases.iter().enumerate() {
            let gy = get_n(&mut sim.q, &ring, s);
            let glam = get_n(&mut sim.q, &p_reg[0..256], s);
            let p_hi = get_n(&mut sim.q, &p_reg[256..259], s);
            let gsy = (sim.q[sign_lane.0 as usize] >> s) & 1;
            let mb = (sim.q[m_bit.0 as usize] >> s) & 1;
            if gy != c.y { mm_y += 1; }
            if gsy != c.sy_neg { mm_sy += 1; }
            let exp_lam = if mb == 1 && !c.lam.is_zero() { pp - c.lam } else { c.lam };
            if glam != exp_lam {
                mm_lam += 1;
                if mm_lam <= 5 { eprintln!("  SHOT {s} T1 LAM MISMATCH: mb={mb} gsy={gsy}/{} got={glam} exp={exp_lam}", c.sy_neg); }
            }
            if !p_hi.is_zero() { gap_err += 1; }
        }
        eprintln!(
            "=== T1 64-SHOT RESULT: mm_y={}/64 | mm_sy={}/64 | mm_lam={}/64 | phase={:016x} | gap_err={} ===",
            mm_y, mm_sy, mm_lam, sim.phase, gap_err
        );
        assert_eq!(sim.phase, 0, "PHASE ERROR: {:016x}", sim.phase);
        assert_eq!(mm_y, 0);
        assert_eq!(mm_sy, 0);
        assert_eq!(mm_lam, 0);
        assert_eq!(gap_err, 0);
    }

    /// 64-shot exact quantum end-to-end test of COMPLETE 256-bit secp256k1 EC Point Addition
    /// `(x1, y1) + (x2, y2) = (x3, y3)` using `point_add_lehmer` on the official `Simulator`!
    #[test]
    fn lehmer_full_ec_point_add_gate_test() {
        use crate::weierstrass_elliptic_curve::WeierstrassEllipticCurve;
        use sha3::digest::{ExtendableOutput, Update};
        type U = ruint::aliases::U256;
        let to_u = |v: &N| -> U { U::from_limbs(v.as_limbs()[0..4].try_into().unwrap()) };
        let hx = |h: &str| U::from_str_radix(h, 16).unwrap();
        let curve = WeierstrassEllipticCurve {
            modulus: hx("FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F"),
            a: U::ZERO, b: U::from(7u64),
            gx: hx("79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798"),
            gy: hx("483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8"),
            order: hx("FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141"),
        };

        let mut b = B::new();
        let (xq, yq) = point_add_lehmer_from_env(&mut b);
        b.flush_dependency();
        let nq = b.width() as usize;
        eprintln!(
            "=== FULL SECP256K1 EC POINT ADDITION (point_add_lehmer) ===\n  width={} | peak={} | emitted_tof={} | ops={}",
            nq, b.peak, b.tof, b.ops.len()
        );

        let mut rng = Rng::new(2026);
        let mut cases = Vec::with_capacity(64);
        for _ in 0..64 {
            let k1 = to_u(&(rng.below(250) + N::from(1u64)));
            let k2 = to_u(&(rng.below(250) + N::from(1u64)));
            let t = curve.mul(curve.gx, curve.gy, k1);
            let o = curve.mul(curve.gx, curve.gy, k2);
            let e = curve.add(t.0, t.1, o.0, o.1);
            cases.push((t, o, e));
        }

        let a = crate::circuit::analyze_ops(b.ops.iter());
        let regs = a.3;
        let mut h = sha3::Shake256::default();
        h.update(b"lehmer-ec-e2e");
        let mut xof = h.finalize_xof();
        let mut sim = crate::sim::Simulator::new(nq, (b.bits_end().max(a.1) as usize).max(4004), &mut xof);
        for (k, (t, o, _)) in cases.iter().enumerate() {
            sim.set_register(&regs[0], t.0, k);
            sim.set_register(&regs[1], t.1, k);
            sim.set_register(&regs[2], o.0, k);
            sim.set_register(&regs[3], o.1, k);
        }
        sim.apply_iter(b.ops.iter());

        let mut bad = 0usize;
        for (k, (_, _, e)) in cases.iter().enumerate() {
            let gx = sim.get_register(&regs[0], k);
            let gy = sim.get_register(&regs[1], k);
            if gx != e.0 || gy != e.1 {
                bad += 1;
                if bad <= 5 {
                    eprintln!("  shot {k} WRONG (x_ok={}, y_ok={})", gx == e.0, gy == e.1);
                }
            }
        }
        let regq: std::collections::HashSet<u64> = xq.iter().chain(yq.iter()).map(|q| q.0).collect();
        let anc: Vec<usize> = (0..nq).filter(|&q| !regq.contains(&(q as u64)) && sim.qubits[q] != 0).collect();
        eprintln!(
            "=== LEHMER EC POINT ADD 64-SHOT E2E: bad={}/64 | phase={:#x} | anc_garbage={} | avg_T={} | avg_Clifford={} ===",
            bad, sim.phase, anc.len(), sim.stats.toffoli_gates / 64, sim.stats.clifford_gates / 64
        );
        assert_eq!(sim.phase, 0, "phase garbage");
        assert!(anc.is_empty(), "ancilla garbage: {:?}", &anc[..anc.len().min(10)]);
        assert_eq!(bad, 0, "EC point add mismatches: {bad}/64");
    }

    #[test]
    #[ignore]
    fn lehmer_1486_prof() {
        const M_LIM: [usize; 11] = [0, 1, 3, 4, 6, 7, 9, 10, 12, 13, 15];
        let mk = |spec: &[(usize, usize, usize)], emax: usize, tail: usize| -> Vec<ColSpec> {
            let mut v = Vec::new();
            let mut cur = 0;
            for &(b_step, w, q0_bits) in spec {
                v.push(ColSpec { tprev: cur, ti: cur + b_step, b_step, w, q0_bits, m_lim: M_LIM[b_step], emax, tail });
                cur += b_step;
            }
            assert_eq!(cur, 128);
            v
        };
        // t12x out/756 and out/764 exact schedules (plus B=6/7 probe)
        let pl756 = mk(&[
            (5,28,23),(5,28,23),(5,28,23),(5,27,23),(5,27,23),(5,27,23),(6,26,23),
            (5,25,23),(5,25,23),(5,25,23),(5,25,23),(5,25,23),(5,25,23),
            (4,24,23),(4,24,23),(4,24,23),(4,24,23),(4,24,23),(4,24,21),
            (3,23,21),(3,23,21),(3,23,21),(3,23,21),(3,23,21),(3,23,21),(3,23,21),(3,23,21),
            (2,22,21),(2,22,21),(2,22,21),(2,22,21),(2,22,21),(2,22,21),(2,22,21),
        ], 22, 31);
        let inv756 = mk(&[
            (5,28,23),(7,30,23),(7,30,23),(7,30,23),(7,30,23),(7,27,23),(7,27,23),
            (6,26,23),(6,26,23),(6,26,23),(6,26,23),
            (5,25,24),(5,25,24),(5,25,24),(5,25,22),(5,25,22),(5,25,22),
            (4,24,22),(4,24,22),(4,24,21),(4,24,21),(4,24,21),(4,24,21),(3,23,21),
        ], 22, 31);
        let pl764 = mk(&[
            (5,28,23),(5,28,23),(5,28,23),(5,27,23),(6,28,23),(6,28,23),(6,26,23),(6,26,23),
            (5,25,23),(5,25,23),(5,25,23),(5,25,23),(5,25,23),(5,25,23),
            (4,24,23),(4,24,23),(4,24,23),(4,24,21),(4,24,21),(4,24,21),
            (3,23,21),(3,23,21),(3,23,21),(3,23,21),(3,23,21),(3,23,21),(3,23,21),(3,23,21),
            (2,22,21),(2,22,21),(2,22,21),
        ], 22, 31);
        let inv764 = mk(&[
            (5,28,23),(7,30,23),(7,30,23),(7,30,23),(7,30,23),(7,27,23),(7,27,23),(7,27,23),
            (6,26,23),(6,26,23),(6,26,23),
            (5,25,24),(5,25,24),(5,25,24),(5,25,22),(5,25,22),(5,25,22),(5,25,22),(5,25,22),
            (4,24,21),(4,24,21),(4,24,21),(4,24,21),
        ], 22, 31);

        for (cap, pl_s, inv_s) in [(756usize, &pl756, &inv756), (764usize, &pl764, &inv764)] {
            set_lehmer_q_cap(cap);
            let (mut pl_tot, mut pl_pk) = (0u64, 0usize);
            eprintln!("=== PROFILE Q={cap} PL ({} cols) ===", pl_s.len());
            for cs in pl_s {
                let mut b = B::new();
                b.allow_rec_free = true;
                let ring = b.alloc_n(256); let p_reg = b.alloc_n(259);
                let _r = b.alloc(); let sl = b.alloc(); let _m = b.alloc();
                let q_reg = b.alloc_n(cs.ti);
                let t0 = b.tof;
                h_col_pl_mode(&mut b, &ring, &q_reg, &p_reg, cs, sl, None, TieMode::ExactFromParity);
                let c_fwd = b.tof - t0;
                pl_pk = pl_pk.max(b.peak as usize);
                // inverse half (2x total across T1+T4: 2*fwd + 2*inv)
                let mut b2 = B::new();
                b2.allow_rec_free = true;
                let ring2 = b2.alloc_n(256); let p_reg2 = b2.alloc_n(259);
                let _r2 = b2.alloc(); let sl2 = b2.alloc(); let m2 = b2.alloc();
                let q_reg2 = b2.alloc_n(cs.ti);
                let tm = if cs.ti <= 20 { TieMode::Zero } else { TieMode::Zero };
                let _ = tm;
                let t1 = b2.tof;
                h_col_pl_mode(&mut b2, &ring2, &q_reg2, &p_reg2, cs, m2, Some(sl2), TieMode::Zero);
                let c_inv = b2.tof - t1;
                pl_pk = pl_pk.max(b2.peak as usize);
                pl_tot += 2 * (c_fwd + c_inv);
            }
            let (mut inv_tot, mut inv_pk) = (0u64, 0usize);
            eprintln!("=== PROFILE Q={cap} INV ({} cols) ===", inv_s.len());
            for cs in inv_s {
                let mut b = B::new();
                b.allow_rec_free = true;
                let ring = b.alloc_n(256); let dirty = b.alloc_n(256);
                let _r = b.alloc(); let sl = b.alloc(); let _m = b.alloc();
                let q_reg = b.alloc_n(cs.ti);
                let t0 = b.tof;
                h_col_256(&mut b, &ring, &q_reg, cs, sl, &dirty);
                let c = b.tof - t0;
                inv_pk = inv_pk.max(b.peak as usize);
                inv_tot += 4 * c;
            }
            eprintln!(">>> Q={cap}: PL_4x={pl_tot} (pk={pl_pk}) | INV_4x={inv_tot} (pk={inv_pk}) | SUM={} (+SW+Shell~2.0M)", pl_tot + inv_tot);
        }
    }
}
