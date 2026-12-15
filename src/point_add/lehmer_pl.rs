//! Macro-Block Payload Carrier for Self-Dual Bounded-Overshoot Lehmer 3-of-4 Euclid Inversion:
//!   F_pl = H_pl^{-1} o SWITCH_pl o H_pl : (x, dy) -> (+-1/x, +-dy/x mod p)
//!
//! Payload register `p_reg[0..258]` layout at every column boundary (holding `(d_{j-1}, L_{j-1})`):
//!   - `d_{j-1}` in `p_reg[0 .. 257 - bl(t_j))` (LSB-first, `0 <= d_{j-1} < r_{j-1}`)
//!   - `|L_{j-1}|` reversed from `p_reg[256]` downwards: bit `k` at `p_reg[256 - k]` (`0 <= k < bl(t_j)`)
//!   - `l_sign = p_reg[257]` (`0` if `L >= 0`, `1` if `L < 0`; canonical `|L| == 0 => l_sign == 0`)
//! Since `r_{j-1} * t_j < p < 2^{256}`, `bl(r_{j-1}) + bl(t_j) <= 257` unconditionally, so `d_{j-1}`
//! (`< 257 - bl(t_j)`) and `|L_{j-1}|` (`>= 257 - bl(t_j)`) partition `p_reg[0..257]` cleanly with zero overlap!

#![allow(dead_code)]

use super::arith::cswap_regs;
use super::builder::B;
use super::lehmer_inv::{
    add_const_1_pool, add_const_u64, add_prod_signed, add_signed_tail, add_uncontrolled_tail,
    barrel_rot, cadd_fast, check_t_next0_fits_inplace, clz_probe_pool, compute_c_from_bd,
    csub_fast, div_exact_inplace, div_odd_small_exact, div_rem_fixed, div_rem_inplace_range,
    div_rem_inplace_range_inv, div_rem_inv, div_rem_nr, div_rem_nr_inplace, div_rem_nr_inplace_inv,
    div_rem_nr_inv, div_rem_nr_inv_with_pad, div_rem_nr_inv_zero_q,
    div_rem_nr_inv_zero_q_with_pad, div_rem_nr_min_pad, div_rem_nr_with_pad, ge_probe_pool,
    map_cp_exact_g, map_cp_fast, map_cp_fast_g, map_cp_fast_one_g, mcx_pool, mul_exact_inplace,
    mul_odd_small_exact, neg_mod2k_pool, nz_probe_pool, should_use_map_cp_exact, step0_predict_q0,
    step0_predict_q0_fused, step0_predict_q0_tucked_alloc, step0_predict_q0_tucked_alloc_b,
    step0_predict_q0_tucked_erase, step0_predict_q0_tucked_erase_b,
    substep11_predict_only_256, substep11_predict_only_256_cp, swap_rotate_left, top_prod_acc,
    top_prod_acc_gated, top_prod_acc_signed, top_prod_acc_signed_zero_out, v2_probe_pool, ColSpec,
};
use super::mask::ge_const;
use crate::circuit::QubitId;

use std::sync::atomic::{AtomicUsize, Ordering};

#[derive(Clone, Copy, Debug, Default)]
pub struct PlStageProf {
    pub s10_t: u64,
    pub s11_t: u64,
    pub s24_t: u64,
    pub s5_t: u64,
    pub post_t: u64,
    pub p1: u64,
    pub p2: u64,
    pub p3: u64,
    pub p4: u64,
    pub p_end: u64,
}

thread_local! {
    static LAST_PL_STAGE_PROF: std::cell::Cell<PlStageProf> =
        std::cell::Cell::new(PlStageProf::default());
}

pub fn last_pl_stage_prof() -> PlStageProf {
    LAST_PL_STAGE_PROF.with(|c| c.get())
}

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
        .ok()
        .and_then(|s| s.trim().parse::<usize>().ok())
        .filter(|&v| v >= 680)
        .unwrap_or(LEHMER_Q_CAP);
    ACTIVE_Q_CAP.store(val, Ordering::Relaxed);
    val
}

#[derive(Clone, Copy, Debug)]
pub struct SwitchSpec {
    pub w_ck: usize,
    pub guard_ck: usize,
    pub q0_bits: usize,
    pub emax: usize,
    pub tail: usize,
    /// `k_ex = y_ext.len() - 128` for `map_cp_fast_one_g`; `None` => legacy `q0_bits + emax`.
    pub k_ex: Option<usize>,
    /// When `split_l > 0`: 2-stage switch erasure (Stage 1 LSB-to-MSB erase `q_hi`, Stage 2 `map_cp` + `div_rem_inplace`).
    pub split_l: usize,
    pub s1_aw: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Step0Mode {
    /// Standard top-slice predictor (`step0_predict_q0_fused` / `step0_predict_q0`) with window `w0`.
    TopSlice { w0: usize },
    /// Tucked-`q0` top-slice predictor on `B == 1` (`-13 Q` below untucked `TopSlice`, replaces `BSearch` across ~15 cols!).
    TopSliceTucked { w0: usize },
    /// Exact Step 0 via combined-pad `map_cp_fast_one_g` (`k_ex` total extra bits >= `q0_bits`, `emax_ex`).
    ExactMap { k_ex: usize, emax_ex: usize, tail: usize },
    /// Binary-search Step 0 on `B == 1` (`ti == tprev + 1`): 100% immune to Step 0 width wall!
    BSearch { acc_w: usize },
}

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
    static FLAG: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *FLAG.get_or_init(|| std::env::var("LEHMER_NO_POOL").map(|v| v == "1").unwrap_or(false))
}

#[inline]
pub fn lehmer_peak_audit() -> bool {
    static FLAG: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *FLAG.get_or_init(|| std::env::var("LEHMER_PEAK_AUDIT").map(|v| v == "1").unwrap_or(false))
}

#[inline]
fn extra_pool(b: &B, cap: usize, reserve: usize, max_extra: usize) -> usize {
    if lehmer_no_pool() {
        return 0;
    }
    cap.saturating_sub(b.live as usize + reserve).min(max_extra)
}

/// Exact Fibonacci upper bound on `bl(e_s)` at Lehmer step `s` inside a `B`-bit macro-block:
/// `t_{j+1+s} >= F_{s+1} * Tprev` and `t_{j+2+s} = q_s * t_{j+1+s} + t_{j+s} < 2^B * Tprev`,
/// with `0 <= dw_s <= u_s => e_s = dw_s // v_s <= u_s // v_s = q_s <= (2^B - 1 - F_s) / F_{s+1}`.
#[inline]
pub fn fib_e_bits(b_step: usize, s: usize) -> usize {
    const FIB: [usize; 28] = [
        0, 1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233, 377, 610, 987, 1597, 2584, 4181,
        6765, 10946, 17711, 28657, 46368, 75025, 121393, 196418,
    ];
    let f_prev = if s == 0 { 0 } else { FIB[s.min(27)] };
    let f_cur = FIB[(s + 1).min(27)];
    let lim = ((1usize << b_step).saturating_sub(1 + f_prev)) / f_cur;
    if lim == 0 { 1 } else { (usize::BITS - lim.leading_zeros()) as usize }
}

/// Exact Fibonacci upper bound on `m_lim` for a `B`-bit macro-block (`F_{m_lim + 1} < 2^B <= F_{m_lim + 2}`).
#[inline]
pub fn m_lim_for_b(b_step: usize) -> usize {
    const FIB: [usize; 28] = [
        0, 1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233, 377, 610, 987, 1597, 2584, 4181,
        6765, 10946, 17711, 28657, 46368, 75025, 121393, 196418,
    ];
    let limit = 1usize << b_step;
    let mut k = 1usize;
    while k + 1 < FIB.len() && FIB[k + 1] < limit {
        k += 1;
    }
    k.saturating_sub(1).max(1)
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
    // ok[s+1..] + q_tmp[uw..] already provide >= uw + 1 clean wires for every s -> ZERO nr_pad needed (-22 Q, always NR!)
    let p_extra = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, 2 * w));
    let mut base_lp: Vec<QubitId> = Vec::with_capacity(pool.len() + p_extra.len());
    base_lp.extend_from_slice(pool);
    base_lp.extend_from_slice(&p_extra);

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
        let mut free_pad: Vec<QubitId> = Vec::with_capacity(max_steps + w);
        free_pad.extend_from_slice(&ok[s + 1..]);
        free_pad.extend_from_slice(&q_tmp[uw..]);
        let mut lp_pool = Vec::with_capacity(base_lp.len() + free_pad.len());
        lp_pool.extend_from_slice(&base_lp);
        lp_pool.extend_from_slice(&free_pad);
        let use_nr = lp_pool.len() >= uw + 1;
        nz_probe_pool(b, v_sl, ok[s], None, &lp_pool, dirty);
        if use_nr {
            div_rem_nr_with_pad(b, u_sl, v_sl, q_sl, Some(ok[s]), c0, h, &base_lp, dirty, &free_pad);
        } else {
            div_rem_fixed(b, u_sl, v_sl, q_sl, Some(ok[s]), c0, h, &lp_pool, dirty);
        }
        cswap_regs(b, ok[s], u_sl, v_sl);
        if s == 0 {
            cswap_regs(b, ok[0], &b_p[..uw], q_sl);
        } else if s == 1 {
            let mut d_ctrls = Vec::with_capacity(w);
            d_ctrls.push(ok[1]);
            for &q in &d_p[1..] { b.x(q); d_ctrls.push(q); }
            mcx_pool(b, &d_ctrls, tmp, &lp_pool, dirty);
            for &q in &d_p[1..] { b.x(q); }
            b.cx(tmp, b_p[0]);
            if use_nr {
                div_rem_nr_inv_zero_q_with_pad(b, &b_p, &d_p, q_sl, Some(ok[1]), c0, h, &base_lp, dirty, &free_pad);
            } else {
                div_rem_inv(b, &b_p, &d_p, q_sl, Some(ok[1]), c0, h, &lp_pool, dirty);
            }
            add_const_1_pool(b, &b_p, Some(tmp), false, &lp_pool, dirty);
            let mut d_ctrls2 = Vec::with_capacity(w);
            d_ctrls2.push(ok[1]);
            for &q in &d_p[1..] { b.x(q); d_ctrls2.push(q); }
            mcx_pool(b, &d_ctrls2, tmp, &lp_pool, dirty);
            for &q in &d_p[1..] { b.x(q); }
        } else {
            if use_nr {
                div_rem_nr_inv_zero_q_with_pad(b, &b_p, &d_p, q_sl, Some(ok[s]), c0, h, &base_lp, dirty, &free_pad);
            } else {
                div_rem_inv(b, &b_p, &d_p, q_sl, Some(ok[s]), c0, h, &lp_pool, dirty);
            }
        }
        cswap_regs(b, ok[s], &b_p, &d_p);
        b.cx(ok[s], spar);
    }
    let rec = b.end();
    b.play(&rec, false);
    b.cx(spar, steps_par_out);
    b.play(&rec, true);

    b.free_n(&p_extra);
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

/// Step 0 payload advance (`k = j`):
///   Entry: `step0_ok` already computed, `y_reg[..tprev] = t_{j-1}`, `q_reg[..b_len] = t_j`,
///          `r_reg = r_j`, `sign_lane = (j - 1) & 1`, `p_reg` holds `(d_{j-1}, L_{j-1})`,
///          `l_pad` (`b_step` clean `|0>` qubits).
///   Exit (when `step0_ok == 1`):
///          `p_reg[0..256-tprev]` holds `d_j < r_j`,
///          `l_work = [p_reg[257..256-tprev], l_pad]` + `p_reg[258]` holds `L_j` (signed-mag),
///          with `e_j` simultaneously computed AND erased via ONE `div_rem_inv`!
///   Exit (when `step0_ok == 0`): exact NO-OP!
/// Step 0 payload Part 1: Divide `d_{j-1}` by `r_j` -> `d_j (< r_j)` and return `e_j` (len `q0_bits`).
/// Uses `v6` `clz_probe_pool` + `div_rem_nr` when slack fits, and automatically falls back to
/// zero-`lzt` `mcx_pool` + `div_rem_inplace` (-12 Q exact!) when tight (`p_reg = 258`).
pub fn step0_payload_div_d(
    b: &mut B,
    r_reg: &[QubitId],
    tj: &[QubitId],
    p_reg: &[QubitId],
    tprev: usize,
    q0_bits: usize,
    step0_ok: QubitId,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty_d: &[QubitId],
    dirty_l: &[QubitId],
) -> Vec<QubitId> {
    let a_len = 256 - tprev;
    let b_len = tj.len();
    let cap = lehmer_q_cap();
    if tprev == 0 {
        let e_j = b.alloc_n(q0_bits);
        let p_div_ex = b.alloc_n(extra_pool(b, cap, 0, 256));
        let mut p_div = Vec::with_capacity(pool.len() + p_div_ex.len());
        p_div.extend_from_slice(pool);
        p_div.extend_from_slice(&p_div_ex);
        let pad_n = div_rem_nr_min_pad(256, r_reg.len(), q0_bits, true);
        if p_div.len() >= pad_n {
            div_rem_nr(b, &p_reg[0..256], r_reg, &e_j, Some(step0_ok), c0, h, &p_div, dirty_d);
        } else {
            div_rem_fixed(b, &p_reg[0..256], r_reg, &e_j, Some(step0_ok), c0, h, &p_div, dirty_d);
        }
        b.free_n(&p_div_ex);
        e_j
    } else {
        let lzt_max = q0_bits.min(b_len.saturating_sub(1)).min(30);
        // p_reg = 258: d_hi[k] maps to p_reg[a_len + k] strictly for a_len + k < 257 (k <= 256 - a_len)
        let k_lim = lzt_max.min(256usize.saturating_sub(a_len));
        let d_hi = b.alloc_n(lzt_max + 1);
        let p_therm_ex = b.alloc_n(extra_pool(b, cap, 0, k_lim));
        let mut p_therm: Vec<QubitId> = Vec::with_capacity(pool.len() + p_therm_ex.len());
        p_therm.extend_from_slice(pool);
        p_therm.extend_from_slice(&p_therm_ex);

        if p_therm.len() >= k_lim && !lehmer_no_pool() {
            // Direct thermometer prefix-AND: p_k = step0_ok & [lzt >= k] -> 2*k_lim T (10x faster, -7 Q vs clz+ge_const!)
            for k in 1..=k_lim {
                let prev = if k == 1 { step0_ok } else { p_therm[k - 2] };
                let tbit = tj[b_len - k];
                b.x(tbit);
                b.and_c(prev, tbit, p_therm[k - 1]);
                b.x(tbit);
            }
            for k in 0..=k_lim {
                let sw_g = if k == 0 { step0_ok } else { p_therm[k - 1] };
                cswap_bit(b, sw_g, p_reg[a_len + k], d_hi[k]);
            }
            for k in (1..=k_lim).rev() {
                let prev = if k == 1 { step0_ok } else { p_therm[k - 2] };
                let tbit = tj[b_len - k];
                b.x(tbit);
                b.and_u(prev, tbit, p_therm[k - 1]);
                b.x(tbit);
            }
            b.free_n(&p_therm_ex);
        } else {
            b.free_n(&p_therm_ex);
            let lzt_w = if lzt_max <= 15 { 4usize } else { 5usize };
            let use_clz = (b.live as usize + lzt_w + 2 + lzt_w.saturating_sub(pool.len())) <= cap && !lehmer_no_pool();
            let do_sw = b.alloc();
            if use_clz {
                let lzt = b.alloc_n(lzt_w);
                let cmp = b.alloc();
                let p_clz_ex = b.alloc_n(extra_pool(b, cap, 0, lzt_max));
                let mut p_clz = Vec::with_capacity(pool.len() + p_clz_ex.len());
                p_clz.extend_from_slice(pool);
                p_clz.extend_from_slice(&p_clz_ex);

                b.begin();
                clz_probe_pool(b, tj, &lzt, lzt_max, None, cmp, &p_clz, dirty_l);
                let clz_rec = b.end();
                b.play(&clz_rec, false);

                for k in 0..=lzt_max {
                    if a_len + k >= 257 { break; }
                    ge_const(b, &lzt, k as isize, cmp, &p_clz);
                    b.and_c(step0_ok, cmp, do_sw);
                    cswap_bit(b, do_sw, p_reg[a_len + k], d_hi[k]);
                    b.and_u(step0_ok, cmp, do_sw);
                    ge_const(b, &lzt, k as isize, cmp, &p_clz);
                }

                b.play(&clz_rec, true);
                b.free_n(&p_clz_ex);
                b.free(cmp);
                b.free_n(&lzt);
            } else {
                // Direct zero-lzt mcx_pool on tj leading zeros (-11 Q exact!)
                let p_mcx_ex = b.alloc_n(extra_pool(b, cap, 0, lzt_max));
                let mut p_mcx = Vec::with_capacity(pool.len() + p_mcx_ex.len());
                p_mcx.extend_from_slice(pool);
                p_mcx.extend_from_slice(&p_mcx_ex);
                if a_len < 257 {
                    cswap_bit(b, step0_ok, p_reg[a_len], d_hi[0]);
                }
                for k in 1..=lzt_max {
                    if a_len + k >= 257 { break; }
                    let hi = &tj[b_len - k..b_len];
                    let mut ctrls = Vec::with_capacity(1 + k);
                    ctrls.push(step0_ok);
                    for &q in hi { b.x(q); ctrls.push(q); }
                    mcx_pool(b, &ctrls, do_sw, &p_mcx, dirty_l);
                    cswap_bit(b, do_sw, p_reg[a_len + k], d_hi[k]);
                    mcx_pool(b, &ctrls, do_sw, &p_mcx, dirty_l);
                    for &q in hi { b.x(q); }
                }
                b.free_n(&p_mcx_ex);
            }
            b.free(do_sw);
        }

        // Zero-ancilla-quotient in-place NON-RESTORING division when separate e_j would exceed cap (-q0_bits Q, 2.2x fewer T!)
        if d_hi.len() >= q0_bits && ((b.live as usize) + q0_bits + 1 > cap || lehmer_no_pool()) {
            let mut d_full: Vec<QubitId> = Vec::with_capacity(a_len + d_hi.len());
            d_full.extend_from_slice(&p_reg[0..a_len]);
            d_full.extend_from_slice(&d_hi);
            let p_inp_ex = b.alloc_n(extra_pool(b, cap, 0, 256));
            let mut inp_pool = Vec::with_capacity(pool.len() + p_inp_ex.len());
            inp_pool.extend_from_slice(pool);
            inp_pool.extend_from_slice(&p_inp_ex);
            div_rem_nr_inplace(b, &d_full, r_reg, q0_bits, Some(step0_ok), c0, h, &inp_pool, dirty_d);
            b.free_n(&p_inp_ex);
            let mut e_j = d_hi;
            let rem_hi = e_j.split_off(q0_bits);
            b.free_n(&rem_hi);
            return e_j;
        }

        let e_j = b.alloc_n(q0_bits);
        let mut d_full: Vec<QubitId> = Vec::with_capacity(a_len + d_hi.len());
        d_full.extend_from_slice(&p_reg[0..a_len]);
        d_full.extend_from_slice(&d_hi);
        let p_div_ex = b.alloc_n(extra_pool(b, cap, 0, 256));
        let mut p_div = Vec::with_capacity(pool.len() + p_div_ex.len());
        p_div.extend_from_slice(pool);
        p_div.extend_from_slice(&p_div_ex);
        let pad_n = div_rem_nr_min_pad(d_full.len(), r_reg.len(), q0_bits, true);
        if p_div.len() >= pad_n {
            div_rem_nr(b, &d_full, r_reg, &e_j, Some(step0_ok), c0, h, &p_div, dirty_d);
        } else {
            div_rem_fixed(b, &d_full, r_reg, &e_j, Some(step0_ok), c0, h, &p_div, dirty_d);
        }
        b.free_n(&p_div_ex);

        b.free_n(&d_hi);
        e_j
    }
}

/// Step 0 payload Part 2 (pre-advance): Update `L_{j-1} -> L_j` and consume/free `e_j` (`p_reg = 258`).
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
    let b_len = tj.len();
    let l_sign = p_reg[257];

    let mut l_work: Vec<QubitId> = Vec::with_capacity(ti + 2);
    for k in 0..(tprev + 1) {
        l_work.push(p_reg[256 - k]);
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
    neg_mod2k_pool(b, &l_work, Some(l_sign), pool_l, dirty_l);
    neg_mod2k_pool(b, &l_ext, Some(sign_lane), pool_l, dirty_l);
    // 2c. l_ext += -tm1 + tj - tie_bit (1.0 T/bit uncontrolled adders; -tie_bit folded into c0 for ZERO extra T!)
    if tprev > 0 {
        match tie_mode {
            TieMode::ExactFromParity => {
                b.x(c0);
                b.cx(sign_lane, c0);
                add_uncontrolled_tail(b, true, &l_ext[..tprev], tm1, &l_ext[tprev..], c0, h, pool_l, dirty_l);
                b.cx(sign_lane, c0);
                b.x(c0);
            }
            TieMode::ExternalParity(kp) | TieMode::Step0ExternalAndUncompute(kp) => {
                b.x(c0);
                b.cx(kp, c0);
                add_uncontrolled_tail(b, true, &l_ext[..tprev], tm1, &l_ext[tprev..], c0, h, pool_l, dirty_l);
                b.cx(kp, c0);
                b.x(c0);
            }
            TieMode::ExactFromLowProbe | TieMode::Step0LowProbeOnly => {
                let tq = tie_q.unwrap();
                b.cx(tq, c0);
                add_uncontrolled_tail(b, true, &l_ext[..tprev], tm1, &l_ext[tprev..], c0, h, pool_l, dirty_l);
                b.cx(tq, c0);
            }
            TieMode::Zero => {
                add_uncontrolled_tail(b, true, &l_ext[..tprev], tm1, &l_ext[tprev..], c0, h, pool_l, dirty_l);
            }
        }
        add_uncontrolled_tail(b, false, &l_ext[..b_len], tj, &l_ext[b_len..], c0, h, pool_l, dirty_l);
    } else {
        add_uncontrolled_tail(b, false, &l_ext[..b_len], tj, &l_ext[b_len..], c0, h, pool_l, dirty_l);
        match tie_mode {
            TieMode::ExactFromParity => {
                b.x(sign_lane);
                add_const_1_pool(b, &l_ext, Some(sign_lane), true, pool_l, dirty_l);
                b.x(sign_lane);
            }
            TieMode::ExternalParity(kp) | TieMode::Step0ExternalAndUncompute(kp) => {
                b.x(kp);
                add_const_1_pool(b, &l_ext, Some(kp), true, pool_l, dirty_l);
                b.x(kp);
            }
            TieMode::Zero => {}
            TieMode::ExactFromLowProbe | TieMode::Step0LowProbeOnly => {
                let tq = tie_q.unwrap();
                add_const_1_pool(b, &l_ext, Some(tq), true, pool_l, dirty_l);
            }
        }
    }
    let w0_prep = b.end();

    b.play(&w0_prep, false);

    nz_probe_pool(b, &e_j, e_nz, None, pool_l, dirty_l);
    let pad_n = div_rem_nr_min_pad(ti + 2, b_len, e_j.len(), true);
    if pool_l.len() >= pad_n {
        div_rem_nr_inv_zero_q(b, &l_ext[..ti + 2], tj, &e_j, Some(e_nz), c0, h, pool_l, dirty_l);
    } else {
        div_rem_inv(b, &l_ext[..ti + 2], tj, &e_j, Some(e_nz), c0, h, pool_l, dirty_l);
    }

    b.x(l_ext[ti + 2]);
    b.and_c(step0_ok, l_ext[ti + 2], g_tmp);
    ge_probe_pool(b, &l_ext[..ti + 2], tj, e_nz, Some(g_tmp), c0, pool_l, dirty_l);
    b.and_u(step0_ok, l_ext[ti + 2], g_tmp);
    b.x(l_ext[ti + 2]);

    b.play(&w0_prep, true);

    b.free_n(&p_l_extra);
    b.free(e_nz);
    b.free(g_tmp);
    b.free_n(&e_j);
}

/// Phase 2 of Step 0 payload advance AFTER `(y_base, q_reg)` have already advanced to `(t_j, t_{j+1})`
/// and `q0` has been freed (`p_reg = 258`)! Upgraded to `v6` ungated 1.0-T/bit arithmetic + `mcx_pool`/
/// `nz_probe_pool`/`ge_probe_pool` + ultra-low-Q `use_tuck_ej` path (-q0_bits Q exact!)!
pub fn step0_payload_update_l_after_adv(
    b: &mut B,
    y_base: &[QubitId],
    q_reg: &[QubitId],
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
    pool: &[QubitId],
    dirty_l: &[QubitId],
) {
    assert!(tprev >= 1);
    assert!(tie_mode == TieMode::ExactFromParity || tie_mode == TieMode::Zero);
    let a_len = 256 - tprev;
    let q0_bits = e_j.len();
    let l_sign = p_reg[257];

    let mut l_work: Vec<QubitId> = Vec::with_capacity(ti + 2);
    for k in 0..(tprev + 1) {
        l_work.push(p_reg[256 - k]);
    }
    l_work.extend_from_slice(l_pad);
    assert_eq!(l_work.len(), ti + 2);

    let mut l_ext: Vec<QubitId> = Vec::with_capacity(ti + 3);
    l_ext.extend_from_slice(&l_work);
    l_ext.push(l_sign);

    let cap = lehmer_q_cap();

    let apply_sign = |b: &mut B, inv: bool| {
        let p_s_extra = b.alloc_n(extra_pool(b, cap, 0, 256));
        let mut s_pool: Vec<QubitId> = Vec::with_capacity(pool.len() + p_s_extra.len());
        s_pool.extend_from_slice(pool);
        s_pool.extend_from_slice(&p_s_extra);
        b.begin();
        neg_mod2k_pool(b, &l_work, Some(l_sign), &s_pool, dirty_l);
        neg_mod2k_pool(b, &l_ext, Some(sign_lane), &s_pool, dirty_l);
        let rec = b.end();
        b.play(&rec, inv);
        b.free_n(&p_s_extra);
    };

    let b_step = ti - tprev;
    let n_untuck = b_step + 2; // 3 for B=1, 4 for B=2
    let use_tuck_ej = (b_step == 1 || b_step == 2) && q0_bits > n_untuck && tprev >= q0_bits && (b.live as usize + q0_bits + 2 > cap || lehmer_no_pool());
    let use_tuck_q0 = (b_step == 1 || b_step == 2) && q0_bits > b_step && tprev >= q0_bits;
    let g_tmp = b.alloc();
    let e_nz = b.alloc();

    // Prefix-AND thermometer swap helper: swaps (qa, qb) iff step0_ok == 1 && y_base[tprev - k_z .. tprev] == 0 (k_z >= 1).
    let run_tuck_pairs = |b: &mut B, pairs: &[(usize, QubitId, QubitId)], g_scratch: QubitId, base_pool: &[QubitId]| {
        if pairs.is_empty() { return; }
        let k_max = pairs.iter().map(|&(k, _, _)| k).max().unwrap_or(0);
        let p_m_ex = b.alloc_n(extra_pool(b, cap, 0, k_max));
        let mut m_pool = Vec::with_capacity(base_pool.len() + p_m_ex.len());
        m_pool.extend_from_slice(base_pool);
        m_pool.extend_from_slice(&p_m_ex);
        let n_pref = k_max.min(m_pool.len());
        for j in 1..=n_pref {
            let prev = if j == 1 { step0_ok } else { m_pool[j - 2] };
            let ybit = y_base[tprev - j];
            b.x(ybit);
            b.and_c(prev, ybit, m_pool[j - 1]);
            b.x(ybit);
        }
        for &(k_z, qa, qb) in pairs {
            if k_z <= n_pref {
                cswap_bit(b, m_pool[k_z - 1], qa, qb);
            } else {
                let hi = &y_base[tprev - k_z..tprev - n_pref];
                let mut ctrls = Vec::with_capacity(1 + hi.len());
                ctrls.push(if n_pref > 0 { m_pool[n_pref - 1] } else { step0_ok });
                for &q in hi { b.x(q); ctrls.push(q); }
                mcx_pool(b, &ctrls, g_scratch, &[], dirty_l);
                cswap_bit(b, g_scratch, qa, qb);
                mcx_pool(b, &ctrls, g_scratch, &[], dirty_l);
                for &q in hi { b.x(q); }
            }
        }
        for j in (1..=n_pref).rev() {
            let prev = if j == 1 { step0_ok } else { m_pool[j - 2] };
            let ybit = y_base[tprev - j];
            b.x(ybit);
            b.and_u(prev, ybit, m_pool[j - 1]);
            b.x(ybit);
        }
        b.free_n(&p_m_ex);
    };

    let tuck_q0_into_qreg = |b: &mut B, q_vec: &[QubitId], g_scratch: QubitId, base_pool: &[QubitId]| {
        if q_vec.len() >= 2 {
            cswap_bit(b, step0_ok, q_reg[tprev], q_vec[1]);
        }
        if b_step == 2 && q_vec.len() >= 3 {
            cswap_bit(b, step0_ok, q_reg[tprev + 1], q_vec[2]);
        }
        let mut pairs = Vec::with_capacity(q_vec.len().saturating_sub(b_step + 1));
        for m in (b_step + 1)..q_vec.len() {
            if m > tprev + b_step - 1 { break; }
            pairs.push((m - b_step, q_reg[tprev + b_step - m], q_vec[m]));
        }
        run_tuck_pairs(b, &pairs, g_scratch, base_pool);
    };

    if use_tuck_ej {
        apply_sign(b, false);
        {
            let p_u_ex = b.alloc_n(extra_pool(b, cap, 0, 256));
            let mut u_pool = Vec::with_capacity(pool.len() + p_u_ex.len());
            u_pool.extend_from_slice(pool);
            u_pool.extend_from_slice(&p_u_ex);
            // U = s_j*L_{j-1} + 2*t_j - tie in [t_j, 3*t_j) subset (0, 2^{bl(t_j)+2})!
            add_uncontrolled_tail(b, false, &l_ext[..tprev], y_base, &l_ext[tprev..], c0, h, &u_pool, dirty_l);
            if tie_mode == TieMode::ExactFromParity {
                b.x(sign_lane);
                add_const_1_pool(b, &l_ext, Some(sign_lane), true, &u_pool, dirty_l);
                b.x(sign_lane);
            }
            add_uncontrolled_tail(b, false, &l_ext[..tprev], y_base, &l_ext[tprev..], c0, h, &u_pool, dirty_l);
            b.free_n(&p_u_ex);
        }

        // Tuck e_j[n_untuck..] into guaranteed-zero gap p_reg[a_len..a_len+lzt-2] using prefix-AND!
        let mut ej_pairs = Vec::with_capacity(q0_bits.saturating_sub(n_untuck));
        for m in n_untuck..q0_bits {
            let slot = a_len + (m - n_untuck);
            if slot >= 256 || m > tprev + b_step - 1 { break; }
            ej_pairs.push((m - b_step, e_j[m], p_reg[slot]));
        }
        let mut tuck_base = Vec::with_capacity(1 + pool.len());
        tuck_base.push(e_nz);
        tuck_base.extend_from_slice(pool);
        run_tuck_pairs(b, &ej_pairs, g_tmp, &tuck_base);

        // Keep q_reg == t_{j-1} across Block 2 by tucking q_tmp[1..] into q_reg[tprev-lzt..ti] (+1 Q q_bit0, cuts 4x div -> 2x div!)
        let q_bit0 = b.alloc();
        {
            let q_lo = b.alloc_n(n_untuck - 1);
            let p_sub_ex = b.alloc_n(extra_pool(b, cap, 0, 256));
            let mut sub_pool = Vec::with_capacity(2 + pool.len() + p_sub_ex.len());
            sub_pool.push(g_tmp);
            sub_pool.push(e_nz);
            sub_pool.extend_from_slice(pool);
            sub_pool.extend_from_slice(&p_sub_ex);
            let mut q_tmp = Vec::with_capacity(q0_bits);
            q_tmp.push(q_bit0);
            q_tmp.extend_from_slice(&q_lo);
            q_tmp.extend_from_slice(&e_j[n_untuck..]);
            let pad_n = div_rem_nr_min_pad(q_reg.len(), y_base.len(), q0_bits, true);
            if sub_pool.len() >= pad_n {
                div_rem_nr(b, q_reg, y_base, &q_tmp, Some(step0_ok), c0, h, &sub_pool, dirty_l);
            } else {
                div_rem_fixed(b, q_reg, y_base, &q_tmp, Some(step0_ok), c0, h, &sub_pool, dirty_l);
            }
            add_uncontrolled_tail(b, true, &l_ext[..tprev], &q_reg[..tprev], &l_ext[tprev..], c0, h, &sub_pool, dirty_l);
            b.free_n(&p_sub_ex);
            // Tuck q_tmp[1..] into guaranteed-zero top (lzt+b_step) bits of q_reg (now holding t_{j-1} < t_j)!
            tuck_q0_into_qreg(b, &q_tmp, g_tmp, &tuck_base);
            b.free_n(&q_lo);
        }
        run_tuck_pairs(b, &ej_pairs, g_tmp, &tuck_base);
        {
            // Convert U - t_{j-1} -> W_0 = U - t_{j-1} - t_j = s_j*L_{j-1} - t_{j-1} + t_j - tie!
            let p_u_ex = b.alloc_n(extra_pool(b, cap, 0, 256));
            let mut u_pool = Vec::with_capacity(pool.len() + p_u_ex.len());
            u_pool.extend_from_slice(pool);
            u_pool.extend_from_slice(&p_u_ex);
            add_uncontrolled_tail(b, true, &l_ext[..tprev], y_base, &l_ext[tprev..], c0, h, &u_pool, dirty_l);
            b.free_n(&p_u_ex);
        }

        // Update L and erase e_j -> |0> (q_reg stays untouched holding t_{j-1} + tucked q0[1..]!)
        let p_e_extra = b.alloc_n(extra_pool(b, cap, 0, 256));
        let mut e_pool: Vec<QubitId> = Vec::with_capacity(1 + pool.len() + p_e_extra.len());
        e_pool.push(g_tmp);
        e_pool.extend_from_slice(pool);
        e_pool.extend_from_slice(&p_e_extra);

        nz_probe_pool(b, &e_j, e_nz, None, &e_pool, dirty_l);
        let pad_n = div_rem_nr_min_pad(ti + 2, y_base.len(), e_j.len(), true);
        if e_pool.len() >= pad_n {
            div_rem_nr_inv_zero_q(b, &l_ext[..ti + 2], y_base, &e_j, Some(e_nz), c0, h, &e_pool, dirty_l);
        } else {
            div_rem_inv(b, &l_ext[..ti + 2], y_base, &e_j, Some(e_nz), c0, h, &e_pool, dirty_l);
        }

        let e_pool_no_g = &e_pool[1..];
        b.x(l_ext[ti + 2]);
        b.and_c(step0_ok, l_ext[ti + 2], g_tmp);
        ge_probe_pool(b, &l_ext[..ti + 2], y_base, e_nz, Some(g_tmp), c0, e_pool_no_g, dirty_l);
        b.and_u(step0_ok, l_ext[ti + 2], g_tmp);
        b.x(l_ext[ti + 2]);

        // Reverse tj_tie (+t_j - tie) -> subtract t_j, add tie
        if tie_mode == TieMode::ExactFromParity {
            b.x(sign_lane);
            add_const_1_pool(b, &l_ext, Some(sign_lane), false, &e_pool, dirty_l);
            b.x(sign_lane);
        }
        add_uncontrolled_tail(b, true, &l_ext[..tprev], y_base, &l_ext[tprev..], c0, h, &e_pool, dirty_l);
        b.free_n(&p_e_extra);

        b.free(e_nz);
        b.free(g_tmp);

        // Block 3 (SINGLE inverse div_rem_nr!): untuck q0[1..] into e_j[1..], add t_{j-1} back, restore q_reg = t_{j+1}!
        {
            let mut q_tmp_rev = Vec::with_capacity(q0_bits);
            q_tmp_rev.push(q_bit0);
            q_tmp_rev.extend_from_slice(&e_j[1..]);
            tuck_q0_into_qreg(b, &q_tmp_rev, e_j[0], pool);
            let p_sub_extra = b.alloc_n(extra_pool(b, cap, 0, 256));
            let mut sub_pool: Vec<QubitId> = Vec::with_capacity(1 + pool.len() + p_sub_extra.len());
            sub_pool.push(e_j[0]);
            sub_pool.extend_from_slice(pool);
            sub_pool.extend_from_slice(&p_sub_extra);
            add_uncontrolled_tail(b, false, &l_ext[..tprev], &q_reg[..tprev], &l_ext[tprev..], c0, h, &sub_pool, dirty_l);
            let pad_n = div_rem_nr_min_pad(q_reg.len(), y_base.len(), q0_bits, true);
            if sub_pool.len() >= pad_n {
                div_rem_nr_inv_zero_q(b, q_reg, y_base, &q_tmp_rev, Some(step0_ok), c0, h, &sub_pool, dirty_l);
            } else {
                div_rem_inv(b, q_reg, y_base, &q_tmp_rev, Some(step0_ok), c0, h, &sub_pool, dirty_l);
            }
            b.free_n(&p_sub_extra);
        }
        b.free(q_bit0);
        b.free_n(&e_j);
        apply_sign(b, true);
    } else {
        apply_sign(b, false);
        let q_tmp = b.alloc_n(q0_bits);
        {
            let p_sub_extra = b.alloc_n(extra_pool(b, cap, 0, 256));
            let mut sub_pool: Vec<QubitId> = Vec::with_capacity(2 + pool.len() + p_sub_extra.len());
            sub_pool.push(g_tmp);
            sub_pool.push(e_nz);
            sub_pool.extend_from_slice(pool);
            sub_pool.extend_from_slice(&p_sub_extra);
            let pad_n = div_rem_nr_min_pad(q_reg.len(), y_base.len(), q0_bits, true);
            if sub_pool.len() >= pad_n {
                div_rem_nr(b, q_reg, y_base, &q_tmp, Some(step0_ok), c0, h, &sub_pool, dirty_l);
            } else {
                div_rem_fixed(b, q_reg, y_base, &q_tmp, Some(step0_ok), c0, h, &sub_pool, dirty_l);
            }
            add_uncontrolled_tail(b, true, &l_ext[..tprev], &q_reg[..tprev], &l_ext[tprev..], c0, h, &sub_pool, dirty_l);
            b.free_n(&p_sub_extra);
        }
        // When ti == tprev + 1, tuck q_tmp[1..] into q_reg so Block 2 gets +(q0_bits-1) free clean pool wires!
        let mut tuck_base = Vec::with_capacity(1 + pool.len());
        tuck_base.push(e_nz);
        tuck_base.extend_from_slice(pool);
        if use_tuck_q0 {
            tuck_q0_into_qreg(b, &q_tmp, g_tmp, &tuck_base);
        }

        let p_e_extra = b.alloc_n(extra_pool(b, cap, 0, 256));
        let mut e_pool: Vec<QubitId> = Vec::with_capacity(1 + pool.len() + p_e_extra.len() + if use_tuck_q0 { q0_bits - 1 } else { 0 });
        e_pool.push(g_tmp);
        e_pool.extend_from_slice(pool);
        if use_tuck_q0 { e_pool.extend_from_slice(&q_tmp[1..]); }
        e_pool.extend_from_slice(&p_e_extra);
        b.begin();
        add_uncontrolled_tail(b, false, &l_ext[..tprev], y_base, &l_ext[tprev..], c0, h, &e_pool, dirty_l);
        if tie_mode == TieMode::ExactFromParity {
            b.x(sign_lane);
            add_const_1_pool(b, &l_ext, Some(sign_lane), true, &e_pool, dirty_l);
            b.x(sign_lane);
        }
        let tj_tie_live = b.end();

        b.play(&tj_tie_live, false);

        nz_probe_pool(b, &e_j, e_nz, None, &e_pool, dirty_l);
        let pad_n = div_rem_nr_min_pad(ti + 2, y_base.len(), e_j.len(), true);
        if e_pool.len() >= pad_n {
            div_rem_nr_inv_zero_q(b, &l_ext[..ti + 2], y_base, &e_j, Some(e_nz), c0, h, &e_pool, dirty_l);
        } else {
            div_rem_inv(b, &l_ext[..ti + 2], y_base, &e_j, Some(e_nz), c0, h, &e_pool, dirty_l);
        }

        let e_pool_no_g = &e_pool[1..];
        b.x(l_ext[ti + 2]);
        b.and_c(step0_ok, l_ext[ti + 2], g_tmp);
        ge_probe_pool(b, &l_ext[..ti + 2], y_base, e_nz, Some(g_tmp), c0, e_pool_no_g, dirty_l);
        b.and_u(step0_ok, l_ext[ti + 2], g_tmp);
        b.x(l_ext[ti + 2]);

        b.play(&tj_tie_live, true);
        b.free_n(&p_e_extra);

        if use_tuck_q0 {
            tuck_q0_into_qreg(b, &q_tmp, g_tmp, &tuck_base);
        }
        b.free(e_nz);
        b.free(g_tmp);

        // Block 3 (SINGLE inverse div_rem_nr!): e_j is ALREADY |0> -> free e_j FIRST so Block 3 gets +q0_bits pool!
        b.free_n(&e_j);
        {
            let p_sub_extra = b.alloc_n(extra_pool(b, cap, 0, 256).max(if pool.is_empty() { 1 } else { 0 }));
            let mut sub_pool: Vec<QubitId> = Vec::with_capacity(pool.len() + p_sub_extra.len());
            sub_pool.extend_from_slice(pool);
            sub_pool.extend_from_slice(&p_sub_extra);
            add_uncontrolled_tail(b, false, &l_ext[..tprev], &q_reg[..tprev], &l_ext[tprev..], c0, h, &sub_pool, dirty_l);
            let pad_n = div_rem_nr_min_pad(q_reg.len(), y_base.len(), q0_bits, true);
            if sub_pool.len() >= pad_n {
                div_rem_nr_inv_zero_q(b, q_reg, y_base, &q_tmp, Some(step0_ok), c0, h, &sub_pool, dirty_l);
            } else {
                div_rem_inv(b, q_reg, y_base, &q_tmp, Some(step0_ok), c0, h, &sub_pool, dirty_l);
            }
            b.free_n(&p_sub_extra);
        }
        b.free_n(&q_tmp);
        apply_sign(b, true);
    }
}

pub fn step0_payload_advance(
    b: &mut B,
    r_reg: &[QubitId],
    tm1: &[QubitId],
    tj: &[QubitId],
    p_reg: &[QubitId],
    l_pad: &[QubitId],
    tprev: usize,
    ti: usize,
    q0_bits: usize,
    step0_ok: QubitId,
    sign_lane: QubitId,
    tie_mode: TieMode,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty_d: &[QubitId],
    dirty_l: &[QubitId],
) {
    let use_low_probe = tie_mode == TieMode::ExactFromLowProbe || tie_mode == TieMode::Step0LowProbeOnly;
    let tie_q = if use_low_probe { Some(b.alloc()) } else { None };
    if let Some(tq) = tie_q {
        b.x(tq);
        low_euclid_parity_probe(b, tj, tm1, tq, c0, h, pool, dirty_l);
    }

    let e_bits = q0_bits.min(ti);
    let mut pool_div: Vec<QubitId> = Vec::with_capacity(pool.len() + l_pad.len());
    pool_div.extend_from_slice(pool);
    pool_div.extend_from_slice(l_pad);
    let e_j = step0_payload_div_d(
        b, r_reg, tj, p_reg, tprev, e_bits, step0_ok, c0, h, &pool_div, dirty_d, dirty_l,
    );
    step0_payload_update_l(
        b, tm1, tj, p_reg, l_pad, e_j,
        tprev, ti, step0_ok, sign_lane, tie_mode, tie_q, c0, h, pool, dirty_l,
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

/// 100% EXACT Step 0 quotient computation / erasure using combined-pad `map_cp_fast_one_g` (`k_ex` total extra bits >= `q0_bits`).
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
    let y_extra = &y_hi[y_pad_end..];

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
    let need_nr = if gate.is_some() { 1usize } else { 0usize };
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
            div_rem_nr_inv_zero_q_with_pad(b, &y_div, r_sl, q0, gate, c0, h, &p_ex, dirty, y_extra);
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

/// 100% EXACT Step 0 quotient computation / erasure at `tprev >= 125`:
fn step0_exact_q0(
    b: &mut B,
    r_sl: &[QubitId],
    y_base: &[QubitId],
    tj: &[QubitId],
    q0: &[QubitId],
    gate: Option<QubitId>,
    erase: bool,
    c0: QubitId,
    h: QubitId,
    dirty: &[QubitId],
) {
    step0_exact_q0_combined(b, r_sl, y_base, tj, q0, gate, erase, q0.len() + 19, 19, 28, c0, h, dirty);
}

/// Binary-search Step 0 core on `b_step in 1..=2` (`ti == tprev + b_step`, `tprev >= 1`):
/// Supercharged with `v6` `mcx_pool` (4x fewer T), idle-qubit pool reuse (`q0[..k]`, `acc`, `g_and`),
/// AND exact 0-T biased `top_prod_acc_signed_zero_out` (-50% to -68% T, 0 extra Q!).
fn step0_bsearch_core(
    b: &mut B,
    r_sl: &[QubitId],
    y_sl: &[QubitId],
    tj: &[QubitId],
    q0: &[QubitId],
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
    let b_step = ti - tprev;
    assert!(b_step == 1 || b_step == 2, "step0_bsearch_core: requires b_step in 1..=2");
    let acc_w = acc.len();
    let mut y_ext = Vec::with_capacity(ti + 1);
    y_ext.extend_from_slice(y_sl);
    y_ext.push(sum_ovf);

    let taper_tgt = env_usize("LEHMER_BS_TAPER_TGT").unwrap_or(32);
    let taper_fl = env_usize("LEHMER_BS_TAPER_FL").unwrap_or(12);
    let prod_top = 256 + b_step; // 257 for B=1 (r*y < 2^257), 258 for B=2 (r*y < 2^258)!

    for k in (0..q0.len()).rev() {
        if k >= ti { continue; }
        let hi_start = ti - k;
        let nm = tprev.min(hi_start);
        let hi_bits = if hi_start < tprev { &tj[hi_start..tprev] } else { &[] };
        let q_idle = &q0[..k];
        let wk = acc_w.min(taper_tgt.saturating_sub(k).max(taper_fl)).max(4);
        let mut cadd_pool = Vec::with_capacity(pool.len() + 1 + acc_w + q_idle.len());
        cadd_pool.extend_from_slice(pool);
        cadd_pool.push(g_and);
        cadd_pool.extend_from_slice(acc);
        cadd_pool.extend_from_slice(q_idle);
        let mut acc_pool = Vec::with_capacity(1 + pool.len() + q_idle.len() + (acc_w - wk));
        acc_pool.push(g_and);
        acc_pool.extend_from_slice(pool);
        acc_pool.extend_from_slice(q_idle);
        acc_pool.extend_from_slice(&acc[wk..acc_w]);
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
                    mcx_pool(b, &ctrls, fits, &cadd_pool, dirty);
                }
                for &q in hi_bits { b.x(q); }
            }
        };
        set_fits(b);

        // Non-Restoring Binary Search: ONE signed add/sub per bit k (100% bit-identical to restoring, -50% adds/subs!)
        let has_prev = k + 1 < q0.len() && k + 1 < ti;
        if !has_prev {
            if hi_bits.is_empty() && gate.is_none() {
                add_uncontrolled_tail(b, false, &y_ext[k..k + nm], &tj[..nm], &y_ext[k + nm..], c0, h, &cadd_pool, dirty);
            } else {
                cadd_fast(b, fits, &y_ext[k..], &tj[..nm], ti + 1 - k, c0, h, &cadd_pool, dirty);
            }
        } else {
            let hi_start_prev = hi_start - 1;
            if hi_start_prev < tprev {
                let prev_ok = g_and;
                let sub_dir = acc[0];
                let mut add_p = Vec::with_capacity(pool.len() + acc_w.saturating_sub(1) + q_idle.len());
                add_p.extend_from_slice(pool);
                add_p.extend_from_slice(&acc[1..]);
                add_p.extend_from_slice(q_idle);
                b.x(tj[hi_start_prev]);
                b.and_c(fits, tj[hi_start_prev], prev_ok);
                b.x(tj[hi_start_prev]);
                b.x(q0[k + 1]);
                b.and_c(prev_ok, q0[k + 1], sub_dir);
                b.x(q0[k + 1]);
                for &q in &y_ext[k..] { b.cx(sub_dir, q); }
                if hi_bits.is_empty() && gate.is_none() {
                    add_uncontrolled_tail(b, false, &y_ext[k..k + nm], &tj[..nm], &y_ext[k + nm..], c0, h, &add_p, dirty);
                } else {
                    cadd_fast(b, fits, &y_ext[k..], &tj[..nm], ti + 1 - k, c0, h, &add_p, dirty);
                }
                for &q in &y_ext[k..] { b.cx(sub_dir, q); }
                b.x(q0[k + 1]);
                b.and_u(prev_ok, q0[k + 1], sub_dir);
                b.x(q0[k + 1]);
                b.x(tj[hi_start_prev]);
                b.and_u(fits, tj[hi_start_prev], prev_ok);
                b.x(tj[hi_start_prev]);
            } else {
                // hi_start_prev >= tprev (k == 0 for B=1; k in {0, 1} for B=2): prev_active == fits!
                b.x(q0[k + 1]);
                b.and_c(fits, q0[k + 1], g_and);
                b.x(q0[k + 1]);
                for &q in &y_ext[k..] { b.cx(g_and, q); }
                if hi_bits.is_empty() && gate.is_none() {
                    add_uncontrolled_tail(b, false, &y_ext[k..k + nm], &tj[..nm], &y_ext[k + nm..], c0, h, &csub_pool, dirty);
                } else {
                    cadd_fast(b, fits, &y_ext[k..], &tj[..nm], ti + 1 - k, c0, h, &csub_pool, dirty);
                }
                for &q in &y_ext[k..] { b.cx(g_and, q); }
                b.x(q0[k + 1]);
                b.and_u(fits, q0[k + 1], g_and);
                b.x(q0[k + 1]);
            }
        }

        b.begin();
        top_prod_acc_signed_zero_out(b, &acc[..wk], r_sl, y_sl, prod_top - wk, false, c0, h, &acc_pool, dirty);
        let acc_rec = b.end();
        b.play(&acc_rec, false);
        b.x(sum_ovf);
        b.and_c(fits, sum_ovf, g_and);
        b.x(sum_ovf);
        if b_step == 1 {
            b.x(acc[wk - 1]);
            b.ccx(g_and, acc[wk - 1], q0[k]);
            b.x(acc[wk - 1]);
        } else {
            b.x(acc[wk - 1]);
            b.x(acc[wk - 2]);
            mcx_pool(b, &[g_and, acc[wk - 1], acc[wk - 2]], q0[k], &acc_pool[1..], dirty);
            b.x(acc[wk - 2]);
            b.x(acc[wk - 1]);
        }
        b.x(sum_ovf);
        b.and_u(fits, sum_ovf, g_and);
        b.x(sum_ovf);
        b.play(&acc_rec, true);

        if k == 0 {
            // Final single restore: if fits && !q0[0]: y_ext -= tj -> y_sl == t_{j-1} + q0 * t_j identically!
            b.x(q0[0]);
            b.and_c(fits, q0[0], g_and);
            b.x(q0[0]);
            csub_fast(b, g_and, &y_ext[0..], &tj[..nm], ti + 1, c0, h, &csub_pool, dirty);
            b.x(q0[0]);
            b.and_u(fits, q0[0], g_and);
            b.x(q0[0]);
        }

        set_fits(b);
    }
}

/// 2-Toffoli 1-hot thermometer swap of tucked `q0[m]` (`m in m_lo..=m_hi`) between `q_reg[tprev + b_step - m]` and `buf[m - (b_step+1)]`,
/// leaving `g_flag = [lzt >= m_lo - b_step]` (uncomputed automatically when played in reverse!) and all 8 `dec_wires` back to `|0>`!
/// Valid for `lzt <= m_hi - b_step` and `(lzt_w == 4 && m_hi <= 15 + b_step) || (lzt_w == 5 && m_hi <= 19 + b_step)`.
fn rec_tucked_thermometer_swap(
    b: &mut B,
    lzt: &[QubitId],
    q_reg: &[QubitId],
    buf: &[QubitId],
    tprev: usize,
    b_step: usize,
    m_lo: usize,
    m_hi: usize,
    g_flag: QubitId,
    dec_wires: &[QubitId], // len >= 8, clean |0> on entry/exit!
) -> Vec<super::builder::G> {
    if m_lo > m_hi {
        return vec![];
    }
    let lzt_w = lzt.len();
    let n_low = b_step + 1;
    let lo = &dec_wires[0..4];
    let hi = &dec_wires[4..8];

    b.begin();
    // 1. 2-Toffoli 1-hot decode of (lzt[0..2], lzt[2..4]) (+ hi4 = lzt[4] when lzt_w == 5 & lzt <= 19)!
    b.and_c(lzt[0], lzt[1], lo[3]);
    b.cx(lzt[0], lo[1]); b.cx(lo[3], lo[1]);
    b.cx(lzt[1], lo[2]); b.cx(lo[3], lo[2]);
    b.x(lo[0]); b.cx(lzt[0], lo[0]); b.cx(lzt[1], lo[0]); b.cx(lo[3], lo[0]);

    b.and_c(lzt[2], lzt[3], hi[3]);
    b.cx(lzt[2], hi[1]); b.cx(hi[3], hi[1]);
    b.cx(lzt[3], hi[2]); b.cx(hi[3], hi[2]);
    b.x(hi[0]); b.cx(lzt[2], hi[0]); b.cx(lzt[3], hi[0]); b.cx(hi[3], hi[0]);
    if lzt_w == 5 {
        b.cx(lzt[4], hi[0]);
    }
    let dec_rec = b.end();

    b.begin();
    b.play(&dec_rec, false);
    for m in (m_lo..=m_hi).rev() {
        let v = m - b_step;
        let hi_q = if (v >> 2) < 4 { hi[v >> 2] } else { lzt[4] };
        b.ccx(lo[v & 3], hi_q, g_flag);
        cswap_bit(b, g_flag, q_reg[tprev + b_step - m], buf[m - n_low]);
    }
    b.play(&dec_rec, true);
    b.end()
}

/// Tucked-`q0` binary-search Step 0 core on `b_step in 1..=2` (`ti == tprev + b_step`, `tprev >= 1`, `q0_bits >= 6`),
/// upgraded with `v6` `top_prod_acc_signed_zero_out` + 2-Toffoli 1-hot thermometer `swap_tucked` (10x fewer T!)
/// + oracle-verified Tapered-`BSearch` `w_k = min(acc_w, max(12, 32 - k))` (0/50k new flags, free `andc` lending!).
fn step0_bsearch_tucked_core(
    b: &mut B,
    r_sl: &[QubitId],
    y_sl: &[QubitId],
    q_reg: &[QubitId],
    q0_low: &[QubitId],
    q0_bits: usize,
    lzt: &[QubitId],
    gate: Option<QubitId>,
    acc: &[QubitId],
    sum_ovf: QubitId,
    g_and: QubitId,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    let ti = y_sl.len();
    let n_low = q0_low.len();
    let b_step = n_low - 1;
    assert!(b_step == 1 || b_step == 2, "step0_bsearch_tucked_core: requires b_step in 1..=2");
    let tprev = ti - b_step;
    let acc_w = acc.len();
    let lzt_w = lzt.len();
    let n_tuck = q0_bits - n_low;
    let mut scratch: Vec<QubitId> = Vec::with_capacity(acc_w + pool.len());
    scratch.extend_from_slice(acc);
    scratch.extend_from_slice(pool);
    assert!(scratch.len() >= n_tuck + lzt_w, "step0_bsearch_tucked_core: scratch too short");
    let buf = &scratch[..n_tuck];
    let ge_chain = &scratch[n_tuck..n_tuck + lzt_w];
    let cadd_pool = &scratch[n_tuck..];

    let mut y_ext = Vec::with_capacity(ti + 1);
    y_ext.extend_from_slice(y_sl);
    y_ext.push(sum_ovf);

    let m_hi = (q0_bits - 1).min(tprev + b_step - 1);
    let use_1hot = ((lzt_w == 5 && m_hi <= 19 + b_step) || (lzt_w == 4 && m_hi <= 15 + b_step)) && cadd_pool.len() >= 8;
    let taper_tgt = env_usize("LEHMER_BS_TAPER_TGT").unwrap_or(32);
    let taper_fl = env_usize("LEHMER_BS_TAPER_FL").unwrap_or(12);
    let prod_top = 256 + b_step;

    let swap_tucked_fallback = |b: &mut B, k_start: usize| {
        for m in k_start.max(n_low)..q0_bits {
            if m > tprev + b_step - 1 { break; }
            let slot_idx = tprev + b_step - m;
            let buf_idx = m - n_low;
            ge_const(b, lzt, (m - b_step) as isize, g_and, ge_chain);
            cswap_bit(b, g_and, q_reg[slot_idx], buf[buf_idx]);
            ge_const(b, lzt, (m - b_step) as isize, g_and, ge_chain);
        }
    };

    let eq_lzt = |b: &mut B, val: usize, tgt: QubitId, lp: &[QubitId]| {
        for i in 0..lzt_w {
            if ((val >> i) & 1) == 0 { b.x(lzt[i]); }
        }
        mcx_pool(b, lzt, tgt, lp, dirty);
        for i in 0..lzt_w {
            if ((val >> i) & 1) == 0 { b.x(lzt[i]); }
        }
    };

    let write_slot_k = |b: &mut B, wk: usize, acc_pool: &[QubitId], ctrl_g: Option<QubitId>, slot_k: QubitId| {
        if b_step == 1 {
            match ctrl_g {
                None => {
                    b.x(sum_ovf);
                    b.x(acc[wk - 1]);
                    b.ccx(sum_ovf, acc[wk - 1], slot_k);
                    b.x(acc[wk - 1]);
                    b.x(sum_ovf);
                }
                Some(g) => {
                    b.x(sum_ovf);
                    b.and_c(g, sum_ovf, g_and);
                    b.x(sum_ovf);
                    b.x(acc[wk - 1]);
                    b.ccx(g_and, acc[wk - 1], slot_k);
                    b.x(acc[wk - 1]);
                    b.x(sum_ovf);
                    b.and_u(g, sum_ovf, g_and);
                    b.x(sum_ovf);
                }
            }
        } else {
            match ctrl_g {
                None => {
                    b.x(sum_ovf);
                    b.x(acc[wk - 1]);
                    b.x(acc[wk - 2]);
                    b.and_c(acc[wk - 1], acc[wk - 2], g_and);
                    b.ccx(sum_ovf, g_and, slot_k);
                    b.and_u(acc[wk - 1], acc[wk - 2], g_and);
                    b.x(acc[wk - 2]);
                    b.x(acc[wk - 1]);
                    b.x(sum_ovf);
                }
                Some(g) => {
                    b.x(sum_ovf);
                    b.and_c(g, sum_ovf, g_and);
                    b.x(sum_ovf);
                    b.x(acc[wk - 1]);
                    b.x(acc[wk - 2]);
                    mcx_pool(b, &[g_and, acc[wk - 1], acc[wk - 2]], slot_k, &acc_pool[1..], dirty);
                    b.x(acc[wk - 2]);
                    b.x(acc[wk - 1]);
                    b.x(sum_ovf);
                    b.and_u(g, sum_ovf, g_and);
                    b.x(sum_ovf);
                }
            }
        }
    };

    for k in (0..q0_bits).rev() {
        if k >= ti { continue; }
        let nm = tprev.min(ti - k);
        let slot_k = if k < n_low { q0_low[k] } else { q_reg[tprev + b_step - k] };
        let wk = acc_w.min(taper_tgt.saturating_sub(k).max(taper_fl)).max(4);
        let mut acc_pool = Vec::with_capacity(1 + pool.len() + (acc_w - wk));
        acc_pool.push(g_and);
        acc_pool.extend_from_slice(pool);
        acc_pool.extend_from_slice(&acc[wk..acc_w]);
        let m_lo = (k + 1).max(n_low);
        let sw_rec = if use_1hot {
            rec_tucked_thermometer_swap(b, lzt, q_reg, buf, tprev, b_step, m_lo, m_hi, g_and, cadd_pool)
        } else {
            vec![]
        };

        if k >= n_low {
            // Running monotone thermometer fits = q0_low[0] = [lzt >= k - b_step] + Non-Restoring Binary Search!
            let fits = q0_low[0];
            let sub_dir = q0_low[1]; // clean |0> for all k >= n_low!
            let has_prev_hi = m_lo <= m_hi;
            eq_lzt(b, k - b_step, fits, cadd_pool);

            if use_1hot {
                b.play(&sw_rec, false); // leaves g_and == [lzt >= k + 1 - b_step] when has_prev_hi!
            } else {
                swap_tucked_fallback(b, k + 1);
                if has_prev_hi { ge_const(b, lzt, (k + 1 - b_step) as isize, g_and, ge_chain); }
            }
            if has_prev_hi {
                let prev_buf = buf[k - b_step];
                b.x(prev_buf);
                b.and_c(g_and, prev_buf, sub_dir);
                b.x(prev_buf);
                for &q in &y_ext[k..] { b.cx(sub_dir, q); }
            }
            cadd_fast(b, fits, &y_ext[k..], &q_reg[..nm], ti + 1 - k, c0, h, cadd_pool, dirty);
            if has_prev_hi {
                let prev_buf = buf[k - b_step];
                for &q in &y_ext[k..] { b.cx(sub_dir, q); }
                b.x(prev_buf);
                b.and_u(g_and, prev_buf, sub_dir);
                b.x(prev_buf);
            }
            if use_1hot {
                b.play(&sw_rec, true);
            } else {
                if has_prev_hi { ge_const(b, lzt, (k + 1 - b_step) as isize, g_and, ge_chain); }
                swap_tucked_fallback(b, k + 1);
            }

            b.begin();
            top_prod_acc_signed_zero_out(b, &acc[..wk], r_sl, y_sl, prod_top - wk, false, c0, h, &acc_pool, dirty);
            let acc_rec = b.end();
            b.play(&acc_rec, false);
            write_slot_k(b, wk, &acc_pool, Some(fits), slot_k);
            b.play(&acc_rec, true);

            if k == n_low {
                // Reset fits = [lzt >= 1] -> [lzt >= 0] (= 1) -> |0> unconditionally before k < n_low!
                eq_lzt(b, 0, fits, cadd_pool);
                b.x(fits);
            }
        } else if k == n_low - 1 {
            // Non-restoring k == n_low - 1 (k=1 for B=1, k=2 for B=2): prev_active = [lzt >= 1] (in g_and after sw_rec!)
            let sub_dir = q0_low[0]; // clean |0> until k == 0!
            if use_1hot {
                b.play(&sw_rec, false);
            } else {
                swap_tucked_fallback(b, n_low);
                ge_const(b, lzt, 1, g_and, ge_chain);
            }
            b.x(buf[0]);
            b.and_c(g_and, buf[0], sub_dir);
            b.x(buf[0]);
            for &q in &y_ext[k..] { b.cx(sub_dir, q); }
            match gate {
                None => {
                    add_uncontrolled_tail(b, false, &y_ext[k..k + nm], &q_reg[..nm], &y_ext[k + nm..], c0, h, cadd_pool, dirty);
                }
                Some(g) => {
                    cadd_fast(b, g, &y_ext[k..], &q_reg[..nm], ti + 1 - k, c0, h, cadd_pool, dirty);
                }
            }
            for &q in &y_ext[k..] { b.cx(sub_dir, q); }
            b.x(buf[0]);
            b.and_u(g_and, buf[0], sub_dir);
            b.x(buf[0]);
            if use_1hot {
                b.play(&sw_rec, true);
            } else {
                ge_const(b, lzt, 1, g_and, ge_chain);
                swap_tucked_fallback(b, n_low);
            }

            b.begin();
            top_prod_acc_signed_zero_out(b, &acc[..wk], r_sl, y_sl, prod_top - wk, false, c0, h, &acc_pool, dirty);
            let acc_rec = b.end();
            b.play(&acc_rec, false);
            write_slot_k(b, wk, &acc_pool, gate, slot_k);
            b.play(&acc_rec, true);
        } else if k > 0 {
            // Non-restoring middle untucked bit (k == 1 when b_step == 2): prev_active == gate, prev_bit == q0_low[k + 1]!
            if use_1hot { b.play(&sw_rec, false); } else { swap_tucked_fallback(b, n_low); }
            let prev_q = q0_low[k + 1];
            match gate {
                None => {
                    b.x(prev_q);
                    for &q in &y_ext[k..] { b.cx(prev_q, q); }
                    add_uncontrolled_tail(b, false, &y_ext[k..k + nm], &q_reg[..nm], &y_ext[k + nm..], c0, h, cadd_pool, dirty);
                    for &q in &y_ext[k..] { b.cx(prev_q, q); }
                    b.x(prev_q);
                }
                Some(g) => {
                    let sub_dir = q0_low[0]; // clean |0> until k == 0!
                    b.x(prev_q);
                    b.and_c(g, prev_q, sub_dir);
                    b.x(prev_q);
                    for &q in &y_ext[k..] { b.cx(sub_dir, q); }
                    cadd_fast(b, g, &y_ext[k..], &q_reg[..nm], ti + 1 - k, c0, h, cadd_pool, dirty);
                    for &q in &y_ext[k..] { b.cx(sub_dir, q); }
                    b.x(prev_q);
                    b.and_u(g, prev_q, sub_dir);
                    b.x(prev_q);
                }
            }
            if use_1hot { b.play(&sw_rec, true); } else { swap_tucked_fallback(b, n_low); }

            b.begin();
            top_prod_acc_signed_zero_out(b, &acc[..wk], r_sl, y_sl, prod_top - wk, false, c0, h, &acc_pool, dirty);
            let acc_rec = b.end();
            b.play(&acc_rec, false);
            write_slot_k(b, wk, &acc_pool, gate, slot_k);
            b.play(&acc_rec, true);
        } else {
            // Non-restoring k == 0: prev_active == gate, sub_dir = gate & !q0_low[1], then single restore if !q0_low[0]!
            if use_1hot { b.play(&sw_rec, false); } else { swap_tucked_fallback(b, n_low); }
            match gate {
                None => {
                    b.x(q0_low[1]);
                    for &q in &y_ext[..] { b.cx(q0_low[1], q); }
                    add_uncontrolled_tail(b, false, &y_ext[..nm], &q_reg[..nm], &y_ext[nm..], c0, h, cadd_pool, dirty);
                    for &q in &y_ext[..] { b.cx(q0_low[1], q); }
                    b.x(q0_low[1]);
                }
                Some(g) => {
                    let sub_dir = q0_low[0]; // clean |0> until k == 0 writes slot_k!
                    b.x(q0_low[1]);
                    b.and_c(g, q0_low[1], sub_dir);
                    b.x(q0_low[1]);
                    for &q in &y_ext[..] { b.cx(sub_dir, q); }
                    cadd_fast(b, g, &y_ext[..], &q_reg[..nm], ti + 1, c0, h, cadd_pool, dirty);
                    for &q in &y_ext[..] { b.cx(sub_dir, q); }
                    b.x(q0_low[1]);
                    b.and_u(g, q0_low[1], sub_dir);
                    b.x(q0_low[1]);
                }
            }
            if use_1hot { b.play(&sw_rec, true); } else { swap_tucked_fallback(b, n_low); }

            b.begin();
            top_prod_acc_signed_zero_out(b, &acc[..wk], r_sl, y_sl, prod_top - wk, false, c0, h, &acc_pool, dirty);
            let acc_rec = b.end();
            b.play(&acc_rec, false);
            write_slot_k(b, wk, &acc_pool, gate, slot_k);
            b.play(&acc_rec, true);

            // Final single restore: if gate && !q0_low[0]: y_ext -= tj!
            if use_1hot {
                b.play(&sw_rec, false);
                match gate {
                    None => {
                        b.x(slot_k);
                        csub_fast(b, slot_k, &y_ext[..], &q_reg[..nm], ti + 1, c0, h, cadd_pool, dirty);
                        b.x(slot_k);
                    }
                    Some(g) => {
                        let sub_g = cadd_pool[0];
                        let sub_p = &cadd_pool[1..];
                        b.x(slot_k);
                        b.and_c(g, slot_k, sub_g);
                        b.x(slot_k);
                        csub_fast(b, sub_g, &y_ext[..], &q_reg[..nm], ti + 1, c0, h, sub_p, dirty);
                        b.x(slot_k);
                        b.and_u(g, slot_k, sub_g);
                        b.x(slot_k);
                    }
                }
                b.play(&sw_rec, true);
            } else {
                swap_tucked_fallback(b, n_low);
                match gate {
                    None => {
                        b.x(slot_k);
                        csub_fast(b, slot_k, &y_ext[..], &q_reg[..nm], ti + 1, c0, h, cadd_pool, dirty);
                        b.x(slot_k);
                    }
                    Some(g) => {
                        b.x(slot_k);
                        b.and_c(g, slot_k, g_and);
                        b.x(slot_k);
                        csub_fast(b, g_and, &y_ext[..], &q_reg[..nm], ti + 1, c0, h, cadd_pool, dirty);
                        b.x(slot_k);
                        b.and_u(g, slot_k, g_and);
                        b.x(slot_k);
                    }
                }
                swap_tucked_fallback(b, n_low);
            }
        }
    }
}

/// Complete `b_step in 1..=2` Step 0 advance via binary search (untucked or tucked-`q0` when tight).
/// When `pl_ctx = Some((p_reg, l_pad_pre, sign_lane, tie_mode, dirty_l))` is supplied and payload fits in `cap` while
/// `y_base == t_{j-1}` (on `step0_ok == 1`), executes `step0_payload_advance` BEFORE advancing `(y_base, q_reg)`,
/// eliminating ALL 4x `div_rem_nr` calls in `step0_payload_update_l_after_adv`! Returns `(step0_ok, pl_done)`.
fn step0_bsearch_advance(
    b: &mut B,
    r_sl: &[QubitId],
    y_base: &[QubitId],
    q_reg: &[QubitId],
    q0_bits: usize,
    acc_w: usize,
    pl_ctx: Option<(&[QubitId], &[QubitId], QubitId, TieMode, &[QubitId])>,
    c0: QubitId,
    h: QubitId,
    dirty: &[QubitId],
) -> (QubitId, bool) {
    let tprev = y_base.len();
    let ti = q_reg.len();
    let b_step = ti - tprev;
    assert!(b_step == 1 || b_step == 2, "step0_bsearch_advance: requires b_step in 1..=2");
    let n_low = b_step + 1;
    let cap = lehmer_q_cap();
    let tj = &q_reg[..tprev];
    let b1_prof = std::env::var("LEHMER_B1_PROF").is_ok() && (tprev == 100 || tprev == 127 || tprev == 126);

    let try_pre_payload = |b: &mut B, s0_ok: QubitId| -> bool {
        let Some((p_reg, l_pad_pre, sign_lane, tie_mode, dirty_l)) = pl_ctx else { return false; };
        let a_len = 256 - tprev;
        let lzt_max = q0_bits.min(tprev.saturating_sub(1)).min(30);
        // l_pad_pre has len b_step - 1; l_pad_local adds 2 bits -> total b_step + 1!
        if (b.live as usize + q0_bits.max(lzt_max) + 4) > cap {
            return false;
        }
        let l_pad_local = b.alloc_n(2);
        let mut l_pad_full = Vec::with_capacity(b_step + 1);
        l_pad_full.extend_from_slice(l_pad_pre);
        l_pad_full.extend_from_slice(&l_pad_local);
        let mut dirty_d: Vec<QubitId> = Vec::with_capacity(tprev + tprev + tprev + 4);
        dirty_d.extend_from_slice(y_base);
        dirty_d.extend_from_slice(tj);
        dirty_d.extend_from_slice(&p_reg[a_len..]);
        let d_extra = if dirty_d.len() < q0_bits + 4 { b.alloc_n(q0_bits + 4 - dirty_d.len()) } else { vec![] };
        dirty_d.extend_from_slice(&d_extra);
        // q_reg[tprev..ti] are unconditionally |0> right here -> lend into p_pl!
        let p_pl = &q_reg[tprev..ti];
        step0_payload_advance(
            b, r_sl, y_base, tj, p_reg, &l_pad_full,
            tprev, ti, q0_bits, s0_ok, sign_lane, tie_mode, c0, h, p_pl, &dirty_d, dirty_l,
        );
        b.free_n(&d_extra);
        b.free_n(&l_pad_local);
        true
    };

    let rev_ok_extra = if b_step == 2 { 1usize } else { 0usize };
    let use_tucked = q0_bits >= 6 && tprev >= q0_bits && (b.live as usize + b_step + q0_bits + acc_w + 3 + rev_ok_extra > cap || lehmer_no_pool());
    if use_tucked {
        let tb0 = b.tof;
        let lzt_max = (q0_bits - n_low).min(tprev).min(30);
        let lzt_w = if lzt_max <= 15 { 4usize } else { 5usize };
        let n_tuck = q0_bits - n_low;
        let buf_need = n_tuck + lzt_w;
        let m_hi_t = (q0_bits - 1).min(tprev + b_step - 1);

        let mut y_ovf = b.alloc_n(b_step);
        let q0_low = b.alloc_n(n_low);
        let lzt = b.alloc_n(lzt_w);
        let mut y_sl = Vec::with_capacity(ti);
        y_sl.extend_from_slice(y_base);
        y_sl.extend_from_slice(&y_ovf);

        // Compute lzt = clz(t_j) BEFORE allocating acc using 40x faster clz_probe_pool!
        {
            let cmp = b.alloc();
            let p_clz = b.alloc_n(extra_pool(b, cap, 0, lzt_max));
            clz_probe_pool(b, tj, &lzt, lzt_max, None, cmp, &p_clz, dirty);
            b.free_n(&p_clz);
            b.free(cmp);
        }

        // 1-2. Forward tucked binary search + step0_ok stored directly into idle q_reg[tprev]!
        {
            let acc = b.alloc_n(acc_w);
            let sum_ovf = b.alloc();
            let g_and = b.alloc();
            let p_bs = b.alloc_n(extra_pool(b, cap, 0, 256).max(buf_need.saturating_sub(acc_w)));

            step0_bsearch_tucked_core(
                b, r_sl, &y_sl, q_reg, &q0_low, q0_bits, &lzt, None,
                &acc, sum_ovf, g_and, c0, h, &p_bs, dirty,
            );

            let mut scratch = Vec::with_capacity(acc_w + p_bs.len());
            scratch.extend_from_slice(&acc);
            scratch.extend_from_slice(&p_bs);
            let buf = &scratch[..n_tuck];
            let ge_chain = &scratch[n_tuck..buf_need];
            let cadd_pool = &scratch[n_tuck..];
            let mut y_ext = Vec::with_capacity(ti + 1);
            y_ext.extend_from_slice(&y_sl);
            y_ext.push(sum_ovf);
            let mut acc_pool = Vec::with_capacity(1 + p_bs.len());
            acc_pool.push(g_and);
            acc_pool.extend_from_slice(&p_bs);

            let use_1hot_ok = ((lzt_w == 5 && m_hi_t <= 19 + b_step) || (lzt_w == 4 && m_hi_t <= 15 + b_step)) && cadd_pool.len() >= 8;
            let sw_ok_rec = if use_1hot_ok {
                rec_tucked_thermometer_swap(b, &lzt, q_reg, buf, tprev, b_step, n_low, m_hi_t, g_and, cadd_pool)
            } else {
                vec![]
            };
            b.begin();
            if use_1hot_ok {
                b.play(&sw_ok_rec, false);
            } else {
                for m in n_low..q0_bits {
                    let slot_idx = tprev + b_step - m;
                    ge_const(b, &lzt, (m - b_step) as isize, g_and, ge_chain);
                    cswap_bit(b, g_and, q_reg[slot_idx], buf[m - n_low]);
                    ge_const(b, &lzt, (m - b_step) as isize, g_and, ge_chain);
                }
            }
            add_uncontrolled_tail(b, false, &y_ext[..tprev], tj, &y_ext[tprev..], c0, h, cadd_pool, dirty);
            if use_1hot_ok {
                b.play(&sw_ok_rec, true);
            } else {
                for m in n_low..q0_bits {
                    let slot_idx = tprev + b_step - m;
                    ge_const(b, &lzt, (m - b_step) as isize, g_and, ge_chain);
                    cswap_bit(b, g_and, q_reg[slot_idx], buf[m - n_low]);
                    ge_const(b, &lzt, (m - b_step) as isize, g_and, ge_chain);
                }
            }
            top_prod_acc_signed_zero_out(b, &acc, r_sl, &y_ext, 257 - acc_w, false, c0, h, &acc_pool, dirty);
            let ok_rec = b.end();
            b.play(&ok_rec, false);
            b.cx(acc[acc_w - 1], q_reg[tprev]);
            b.play(&ok_rec, true);

            b.free_n(&p_bs);
            b.free(g_and);
            b.free(sum_ovf);
            b.free_n(&acc);
        }

        let tb_fwd = b.tof;
        // 3. acc is FREED! Move q_reg[tprev] -> step0_ok, untuck q0[n_low..], uncompute & FREE lzt (-5 Q!)
        let step0_ok = b.alloc();
        b.swap(q_reg[tprev], step0_ok);
        let mut q0_hi = b.alloc_n(n_tuck);
        {
            let cmp = b.alloc();
            let ge_chain = b.alloc_n(lzt_w);
            let p_clz_ex = b.alloc_n(extra_pool(b, cap, 0, lzt_max.max(8).saturating_sub(lzt_w)));
            let mut p_clz = Vec::with_capacity(lzt_w + p_clz_ex.len());
            p_clz.extend_from_slice(&ge_chain);
            p_clz.extend_from_slice(&p_clz_ex);
            let use_1hot_u = ((lzt_w == 5 && m_hi_t <= 19 + b_step) || (lzt_w == 4 && m_hi_t <= 15 + b_step)) && p_clz.len() >= 8;
            if use_1hot_u {
                let sw_u = rec_tucked_thermometer_swap(b, &lzt, q_reg, &q0_hi, tprev, b_step, n_low, m_hi_t, cmp, &p_clz);
                b.play(&sw_u, false);
                for &q in &lzt { b.x(q); }
                mcx_pool(b, &lzt, cmp, &p_clz, dirty);
                for &q in &lzt { b.x(q); }
                b.x(cmp);
            } else {
                for m in n_low..q0_bits {
                    let slot_idx = tprev + b_step - m;
                    ge_const(b, &lzt, (m - b_step) as isize, cmp, &ge_chain);
                    cswap_bit(b, cmp, q_reg[slot_idx], q0_hi[m - n_low]);
                    ge_const(b, &lzt, (m - b_step) as isize, cmp, &ge_chain);
                }
            }
            b.begin();
            clz_probe_pool(b, tj, &lzt, lzt_max, None, cmp, &p_clz, dirty);
            let lz_rec = b.end();
            b.play(&lz_rec, true);
            b.free_n(&p_clz_ex);
            b.free_n(&ge_chain);
            b.free(cmp);
        }
        b.free_n(&lzt);
        let mut q0_full = Vec::with_capacity(q0_bits);
        q0_full.extend_from_slice(&q0_low);
        q0_full.extend_from_slice(&q0_hi);
        let tb_sub0 = b.tof;
        let lzt_max_pl = q0_bits.min(tprev.saturating_sub(1)).min(30);
        let use_tucked_pre_pl = if let Some((_, _, _, tm, _)) = pl_ctx {
            let base_after_tuck = (b.live as usize).saturating_sub(b_step + n_tuck);
            let div_d_pk = base_after_tuck + lzt_max_pl + 2;
            let upd_l_pk = base_after_tuck + q0_bits + 3 + 2 * lzt_w;
            env_usize("LEHMER_BS_TUCK_PREPL").unwrap_or(1) != 0
                && (tm == TieMode::ExactFromParity || tm == TieMode::Zero)
                && n_tuck >= 4
                && tprev >= q0_bits
                && (b.live as usize + q0_bits.max(lzt_max_pl) + 4) > cap
                && div_d_pk <= cap
                && upd_l_pk <= cap
        } else {
            false
        };

        let (tb_pl0, pl_done, tb_pl1);
        if use_tucked_pre_pl {
            let (p_reg, l_pad_pre, sign_lane, tie_mode, dirty_l) = pl_ctx.unwrap();
            let a_len = 256 - tprev;
            // 1. Unconditional y_sl -= q0_full * tj -> y_base == t_{j-1} & y_ovf == |0> on 100% of shots!
            {
                let p_u = b.alloc_n(extra_pool(b, cap, 0, 256).max(1));
                add_prod_signed(b, &y_sl, tj, &q0_full, true, c0, h, &p_u, dirty);
                b.free_n(&p_u);
            }
            b.free_n(&y_ovf);
            tb_pl0 = b.tof;

            // Helper: swaps target_reg[tprev + b_step - m] <-> buf[m - n_low] for m in n_low..q0_bits iff clz(tj) >= m - b_step.
            // Safe when target_reg is disjoint from tj (e.g. y_base <-> q0_hi) using prefix-AND on tj!
            let swap_ybase_by_tj = |b: &mut B, buf: &[QubitId]| {
                let k_max = m_hi_t - b_step;
                let avail_sw = extra_pool(b, cap, 0, k_max);
                let p_sw = b.alloc_n(avail_sw.max(1));
                let (n_pref, g_hi) = if p_sw.len() >= k_max {
                    (k_max, None)
                } else {
                    (p_sw.len() - 1, Some(p_sw[p_sw.len() - 1]))
                };
                for j in 1..=n_pref {
                    let tbit = tj[tprev - j];
                    b.x(tbit);
                    if j == 1 {
                        b.cx(tbit, p_sw[0]);
                    } else {
                        b.and_c(p_sw[j - 2], tbit, p_sw[j - 1]);
                    }
                    b.x(tbit);
                }
                for m in n_low..=m_hi_t {
                    let k_z = m - b_step;
                    let slot = tprev - k_z;
                    if k_z <= n_pref {
                        cswap_bit(b, p_sw[k_z - 1], y_base[slot], buf[m - n_low]);
                    } else {
                        let g = g_hi.unwrap();
                        let hi = &tj[tprev - k_z..tprev - n_pref];
                        let mut ctrls = Vec::with_capacity(1 + hi.len());
                        if n_pref > 0 { ctrls.push(p_sw[n_pref - 1]); }
                        for &q in hi { b.x(q); ctrls.push(q); }
                        mcx_pool(b, &ctrls, g, &[], dirty);
                        cswap_bit(b, g, y_base[slot], buf[m - n_low]);
                        mcx_pool(b, &ctrls, g, &[], dirty);
                        for &q in hi { b.x(q); }
                    }
                }
                for j in (1..=n_pref).rev() {
                    let tbit = tj[tprev - j];
                    b.x(tbit);
                    if j == 1 {
                        b.cx(tbit, p_sw[0]);
                    } else {
                        b.and_u(p_sw[j - 2], tbit, p_sw[j - 1]);
                    }
                    b.x(tbit);
                }
                b.free_n(&p_sw);
            };

            // 2. Tuck q0_hi into guaranteed-zero top lzt bits of y_base (= t_{j-1} <= t_j) and FREE q0_hi (-18..-19 Q!)
            swap_ybase_by_tj(b, &q0_hi);
            b.free_n(&q0_hi);

            // 3. Run step0_payload_div_d (y_base untouched!) -> returns e_j (len q0_bits)
            let mut dirty_d: Vec<QubitId> = Vec::with_capacity(tprev + tprev + tprev + 4);
            dirty_d.extend_from_slice(y_base);
            dirty_d.extend_from_slice(tj);
            dirty_d.extend_from_slice(&p_reg[a_len..]);
            let d_extra = if dirty_d.len() < q0_bits + 4 { b.alloc_n(q0_bits + 4 - dirty_d.len()) } else { vec![] };
            dirty_d.extend_from_slice(&d_extra);
            let mut e_j = step0_payload_div_d(
                b, r_sl, tj, p_reg, tprev, q0_bits, step0_ok, c0, h, &q_reg[tprev..ti], &dirty_d, dirty_l,
            );
            b.free_n(&d_extra);

            // 4. Tucked-q0 step0_payload_update_l (ZERO extra Q via 3-way swap e_j[n_low..] <-> tj <-> y_base!)
            let l_pad_local = b.alloc_n(2);
            let mut l_pad_full = Vec::with_capacity(b_step + 1);
            l_pad_full.extend_from_slice(l_pad_pre);
            l_pad_full.extend_from_slice(&l_pad_local);
            let l_sign = p_reg[257];
            let mut l_work: Vec<QubitId> = Vec::with_capacity(ti + 2);
            for k in 0..(tprev + 1) { l_work.push(p_reg[256 - k]); }
            l_work.extend_from_slice(&l_pad_full);
            let mut l_ext: Vec<QubitId> = Vec::with_capacity(ti + 3);
            l_ext.extend_from_slice(&l_work);
            l_ext.push(l_sign);
            let g_tmp = b.alloc();

            {
                let p_s_ex = b.alloc_n(extra_pool(b, cap, 0, 256));
                let mut p_s = Vec::with_capacity(b_step + p_s_ex.len());
                p_s.extend_from_slice(&q_reg[tprev..ti]);
                p_s.extend_from_slice(&p_s_ex);
                neg_mod2k_pool(b, &l_work, Some(l_sign), &p_s, dirty_l);
                neg_mod2k_pool(b, &l_ext, Some(sign_lane), &p_s, dirty_l);
                b.free_n(&p_s_ex);
            }

            // 4a. 3-way swap: e_j[n_low..] <-> tj, y_base <-> e_j[n_low..], run l_ext -= y_base - tie, reverse swaps!
            {
                let lzt_3 = b.alloc_n(lzt_w);
                let ge_ch = b.alloc_n(lzt_w);
                let p_3_ex = b.alloc_n(extra_pool(b, cap, 0, lzt_max.max(8).saturating_sub(lzt_w)));
                let mut p_3 = Vec::with_capacity(b_step + lzt_w + p_3_ex.len());
                p_3.extend_from_slice(&q_reg[tprev..ti]);
                p_3.extend_from_slice(&ge_ch);
                p_3.extend_from_slice(&p_3_ex);
                b.begin();
                clz_probe_pool(b, tj, &lzt_3, lzt_max, None, g_tmp, &p_3, dirty_l);
                let lz3_rec = b.end();
                b.play(&lz3_rec, false);

                let use_1hot_3 = ((lzt_w == 5 && m_hi_t <= 19 + b_step) || (lzt_w == 4 && m_hi_t <= 15 + b_step)) && p_3.len() >= 8;
                let swap_by_lzt3 = |b: &mut B, reg_t: &[QubitId], buf: &[QubitId]| {
                    if use_1hot_3 {
                        let sw = rec_tucked_thermometer_swap(b, &lzt_3, reg_t, buf, tprev, b_step, n_low, m_hi_t, g_tmp, &p_3);
                        b.play(&sw, false);
                        for &q in &lzt_3 { b.x(q); }
                        mcx_pool(b, &lzt_3, g_tmp, &p_3, dirty_l);
                        for &q in &lzt_3 { b.x(q); }
                        b.x(g_tmp);
                    } else {
                        for m in n_low..=m_hi_t {
                            let slot = tprev + b_step - m;
                            ge_const(b, &lzt_3, (m - b_step) as isize, g_tmp, &ge_ch);
                            cswap_bit(b, g_tmp, reg_t[slot], buf[m - n_low]);
                            ge_const(b, &lzt_3, (m - b_step) as isize, g_tmp, &ge_ch);
                        }
                    }
                };

                swap_by_lzt3(b, tj, &e_j[n_low..]);
                swap_by_lzt3(b, y_base, &e_j[n_low..]);
                if tie_mode == TieMode::ExactFromParity {
                    b.x(c0);
                    b.cx(sign_lane, c0);
                    add_uncontrolled_tail(b, true, &l_ext[..tprev], y_base, &l_ext[tprev..], c0, h, &p_3, dirty_l);
                    b.cx(sign_lane, c0);
                    b.x(c0);
                } else {
                    add_uncontrolled_tail(b, true, &l_ext[..tprev], y_base, &l_ext[tprev..], c0, h, &p_3, dirty_l);
                }
                swap_by_lzt3(b, y_base, &e_j[n_low..]);
                swap_by_lzt3(b, tj, &e_j[n_low..]);

                b.play(&lz3_rec, true);
                b.free_n(&p_3_ex);
                b.free_n(&ge_ch);
                b.free_n(&lzt_3);
            }

            // 4b. Core L update + e_j erasure (tj == t_j clean, e_j intact, q0_hi safely in y_base!)
            {
                let e_nz = b.alloc();
                let p_l_ex = b.alloc_n(extra_pool(b, cap, 0, 256));
                let mut pool_l = Vec::with_capacity(b_step + p_l_ex.len());
                pool_l.extend_from_slice(&q_reg[tprev..ti]);
                pool_l.extend_from_slice(&p_l_ex);

                add_uncontrolled_tail(b, false, &l_ext[..tprev], tj, &l_ext[tprev..], c0, h, &pool_l, dirty_l);
                nz_probe_pool(b, &e_j, e_nz, None, &pool_l, dirty_l);
                let pad_n = div_rem_nr_min_pad(ti + 2, tprev, e_j.len(), true);
                if pool_l.len() >= pad_n {
                    div_rem_nr_inv_zero_q(b, &l_ext[..ti + 2], tj, &e_j, Some(e_nz), c0, h, &pool_l, dirty_l);
                } else {
                    div_rem_inv(b, &l_ext[..ti + 2], tj, &e_j, Some(e_nz), c0, h, &pool_l, dirty_l);
                }
                b.x(l_ext[ti + 2]);
                b.and_c(step0_ok, l_ext[ti + 2], g_tmp);
                ge_probe_pool(b, &l_ext[..ti + 2], tj, e_nz, Some(g_tmp), c0, &pool_l, dirty_l);
                b.and_u(step0_ok, l_ext[ti + 2], g_tmp);
                b.x(l_ext[ti + 2]);
                add_uncontrolled_tail(b, true, &l_ext[..tprev], tj, &l_ext[tprev..], c0, h, &pool_l, dirty_l);

                b.free_n(&p_l_ex);
                b.free(e_nz);
            }

            // 4c. e_j is now 100% |0>! Untuck q0_hi directly into e_j[n_low..], restore l_ext += y_base + tie & sign!
            swap_ybase_by_tj(b, &e_j[n_low..]);
            {
                let p_s_ex = b.alloc_n(extra_pool(b, cap, 0, 256));
                let mut p_s = Vec::with_capacity(b_step + n_low + p_s_ex.len());
                p_s.extend_from_slice(&q_reg[tprev..ti]);
                p_s.extend_from_slice(&e_j[..n_low]);
                p_s.extend_from_slice(&p_s_ex);
                if tie_mode == TieMode::ExactFromParity {
                    b.x(c0);
                    b.cx(sign_lane, c0);
                    add_uncontrolled_tail(b, false, &l_ext[..tprev], y_base, &l_ext[tprev..], c0, h, &p_s, dirty_l);
                    b.cx(sign_lane, c0);
                    b.x(c0);
                } else {
                    add_uncontrolled_tail(b, false, &l_ext[..tprev], y_base, &l_ext[tprev..], c0, h, &p_s, dirty_l);
                }
                b.begin();
                neg_mod2k_pool(b, &l_work, Some(l_sign), &p_s, dirty_l);
                neg_mod2k_pool(b, &l_ext, Some(sign_lane), &p_s, dirty_l);
                let s_rec = b.end();
                b.play(&s_rec, true);
                b.free_n(&p_s_ex);
            }
            b.free(g_tmp);
            b.free_n(&l_pad_local);
            q0_hi = e_j.split_off(n_low);
            b.free_n(&e_j);

            // 5. Re-allocate y_ovf and add (!step0_ok & q0_full) * tj back to y_sl so step0_ok==0 matches reverse bsearch!
            y_ovf = b.alloc_n(b_step);
            y_sl.clear();
            y_sl.extend_from_slice(y_base);
            y_sl.extend_from_slice(&y_ovf);
            q0_full.clear();
            q0_full.extend_from_slice(&q0_low);
            q0_full.extend_from_slice(&q0_hi);
            b.x(step0_ok);
            {
                let p_adv = b.alloc_n(extra_pool(b, cap, 0, 256).max(1));
                if q0_bits >= 3 && p_adv.len() >= 7 {
                    let mut k0 = 0usize;
                    while k0 < q0_bits {
                        let rem = q0_bits - k0;
                        let c_len = rem.min(p_adv.len().saturating_sub(3));
                        if c_len >= 4 {
                            let gq = &p_adv[..c_len];
                            let p_sub = &p_adv[c_len..];
                            for i in 0..c_len { b.and_c(step0_ok, q0_full[k0 + i], gq[i]); }
                            if k0 < ti {
                                add_prod_signed(b, &y_sl[k0..], tj, gq, false, c0, h, p_sub, dirty);
                            }
                            for i in (0..c_len).rev() { b.and_u(step0_ok, q0_full[k0 + i], gq[i]); }
                            k0 += c_len;
                        } else {
                            let g_and = p_adv[0];
                            let sub_p = &p_adv[1..];
                            for k in k0..q0_bits {
                                if k >= ti { break; }
                                let nm = tprev.min(ti - k);
                                b.and_c(step0_ok, q0_full[k], g_and);
                                cadd_fast(b, g_and, &y_sl[k..], &tj[..nm], ti - k, c0, h, sub_p, dirty);
                                b.and_u(step0_ok, q0_full[k], g_and);
                            }
                            break;
                        }
                    }
                } else {
                    let g_and = p_adv[0];
                    let sub_p = &p_adv[1..];
                    for (k, &qk) in q0_full.iter().enumerate() {
                        if k >= ti { break; }
                        let nm = tprev.min(ti - k);
                        b.and_c(step0_ok, qk, g_and);
                        cadd_fast(b, g_and, &y_sl[k..], &tj[..nm], ti - k, c0, h, sub_p, dirty);
                        b.and_u(step0_ok, qk, g_and);
                    }
                }
                b.free_n(&p_adv);
            }
            b.x(step0_ok);
            pl_done = true;
            tb_pl1 = b.tof;
        } else {
            {
                let p_adv = b.alloc_n(extra_pool(b, cap, 0, 256).max(1));
                if q0_bits >= 3 && p_adv.len() >= 7 {
                    let mut k0 = 0usize;
                    while k0 < q0_bits {
                        let rem = q0_bits - k0;
                        let c_len = rem.min(p_adv.len().saturating_sub(3));
                        if c_len >= 4 {
                            let gq = &p_adv[..c_len];
                            let p_sub = &p_adv[c_len..];
                            for i in 0..c_len { b.and_c(step0_ok, q0_full[k0 + i], gq[i]); }
                            if k0 < ti {
                                add_prod_signed(b, &y_sl[k0..], tj, gq, true, c0, h, p_sub, dirty);
                            }
                            for i in (0..c_len).rev() { b.and_u(step0_ok, q0_full[k0 + i], gq[i]); }
                            k0 += c_len;
                        } else {
                            let g_and = p_adv[0];
                            let sub_p = &p_adv[1..];
                            for k in k0..q0_bits {
                                if k >= ti { break; }
                                let nm = tprev.min(ti - k);
                                b.and_c(step0_ok, q0_full[k], g_and);
                                csub_fast(b, g_and, &y_sl[k..], &tj[..nm], ti - k, c0, h, sub_p, dirty);
                                b.and_u(step0_ok, q0_full[k], g_and);
                            }
                            break;
                        }
                    }
                } else {
                    let g_and = p_adv[0];
                    let sub_p = &p_adv[1..];
                    for (k, &qk) in q0_full.iter().enumerate() {
                        if k >= ti { break; }
                        let nm = tprev.min(ti - k);
                        b.and_c(step0_ok, qk, g_and);
                        csub_fast(b, g_and, &y_sl[k..], &tj[..nm], ti - k, c0, h, sub_p, dirty);
                        b.and_u(step0_ok, qk, g_and);
                    }
                }
                b.free_n(&p_adv);
            }
            tb_pl0 = b.tof;
            // y_base == t_{j-1} on step0_ok==1 shots right now! Run step0_payload_advance BEFORE div_rem_nr_inv!
            pl_done = try_pre_payload(b, step0_ok);
            tb_pl1 = b.tof;
        }
        {
            let adv_need = div_rem_nr_min_pad(ti, tprev, q0_bits, true);
            let p_adv = b.alloc_n(extra_pool(b, cap, 0, 256).max(1));
            if p_adv.len() >= adv_need {
                div_rem_nr_inv(b, &y_sl, tj, &q0_full, Some(step0_ok), c0, h, &p_adv, dirty);
            } else {
                div_rem_inv(b, &y_sl, tj, &q0_full, Some(step0_ok), c0, h, &p_adv, dirty);
            }
            cswap_regs(b, step0_ok, &y_sl, q_reg);
            b.free_n(&p_adv);
        }
        let tb_adv1 = b.tof;

        // For B == 1: q_reg[tprev] == step0_ok, so free step0_ok and gate reverse pass on !q_reg[tprev].
        // For B == 2: keep step0_ok live and gate reverse pass on !step0_ok directly!
        let rev_gate = if b_step == 1 {
            b.cx(q_reg[tprev], step0_ok);
            b.free(step0_ok);
            q_reg[tprev]
        } else {
            step0_ok
        };

        // 4. Re-alloc & recompute gated lzt, retuck q0_hi, FREE q0_hi, reverse tucked bsearch!
        let lzt = b.alloc_n(lzt_w);
        b.x(rev_gate);
        {
            let cmp = b.alloc();
            let ge_chain = b.alloc_n(lzt_w);
            let p_clz_ex = b.alloc_n(extra_pool(b, cap, 0, lzt_max.max(8).saturating_sub(lzt_w)));
            let mut p_clz = Vec::with_capacity(lzt_w + p_clz_ex.len());
            p_clz.extend_from_slice(&ge_chain);
            p_clz.extend_from_slice(&p_clz_ex);
            clz_probe_pool(b, tj, &lzt, lzt_max, Some(rev_gate), cmp, &p_clz, dirty);
            let use_1hot_u = ((lzt_w == 5 && m_hi_t <= 19 + b_step) || (lzt_w == 4 && m_hi_t <= 15 + b_step)) && p_clz.len() >= 8;
            if use_1hot_u {
                let sw_u = rec_tucked_thermometer_swap(b, &lzt, q_reg, &q0_hi, tprev, b_step, n_low, m_hi_t, cmp, &p_clz);
                b.play(&sw_u, false);
                for &q in &lzt { b.x(q); }
                mcx_pool(b, &lzt, cmp, &p_clz, dirty);
                for &q in &lzt { b.x(q); }
                b.x(cmp);
            } else {
                for m in n_low..q0_bits {
                    let slot_idx = tprev + b_step - m;
                    ge_const(b, &lzt, (m - b_step) as isize, cmp, &ge_chain);
                    cswap_bit(b, cmp, q_reg[slot_idx], q0_hi[m - n_low]);
                    ge_const(b, &lzt, (m - b_step) as isize, cmp, &ge_chain);
                }
            }
            b.free_n(&p_clz_ex);
            b.free_n(&ge_chain);
            b.free(cmp);
        }
        b.free_n(&q0_hi);

        {
            let acc = b.alloc_n(acc_w);
            let sum_ovf = b.alloc();
            let g_and = b.alloc();
            let p_bs = b.alloc_n(extra_pool(b, cap, 0, 256).max(buf_need.saturating_sub(acc_w)));
            b.begin();
            step0_bsearch_tucked_core(
                b, r_sl, &y_sl, q_reg, &q0_low, q0_bits, &lzt, Some(rev_gate),
                &acc, sum_ovf, g_and, c0, h, &p_bs, dirty,
            );
            let rev_rec = b.end();
            b.play(&rev_rec, true);
            b.free_n(&p_bs);
            b.free(g_and);
            b.free(sum_ovf);
            b.free_n(&acc);
        }

        {
            let cmp = b.alloc();
            let p_clz = b.alloc_n(extra_pool(b, cap, 0, lzt_max));
            b.begin();
            clz_probe_pool(b, tj, &lzt, lzt_max, Some(rev_gate), cmp, &p_clz, dirty);
            let lz_rec = b.end();
            b.play(&lz_rec, true);
            b.free_n(&p_clz);
            b.free(cmp);
        }
        b.x(rev_gate);
        b.free_n(&lzt);
        b.free_n(&q0_low);
        b.free_n(&y_ovf);

        let step0_ok_out = if b_step == 1 {
            let s = b.alloc();
            b.cx(q_reg[tprev], s);
            s
        } else {
            rev_gate
        };
        if b1_prof && pl_ctx.is_some() {
            let tb_end = b.tof;
            eprintln!(
                "  [B1_PROF PL BSearch t={tprev} B={b_step} pl_pre={}] fwd+ok={} | untk={} | sub={} | pre_pl={} | nr_inv={} | rev={}",
                pl_done as u8, tb_fwd - tb0, tb_sub0 - tb_fwd, tb_pl0 - tb_sub0, tb_pl1 - tb_pl0, tb_adv1 - tb_pl1, tb_end - tb_adv1
            );
        }
        return (step0_ok_out, pl_done);
    }

    let y_ovf = b.alloc_n(b_step);
    let q0 = b.alloc_n(q0_bits);
    let mut y_sl = Vec::with_capacity(ti);
    y_sl.extend_from_slice(y_base);
    y_sl.extend_from_slice(&y_ovf);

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
        top_prod_acc_signed_zero_out(b, &acc, r_sl, &y_ext, 257 - acc_w, false, c0, h, &acc_pool, dirty);
        let ok_rec = b.end();
        b.play(&ok_rec, false);
        b.cx(acc[acc_w - 1], step0_ok);
        b.play(&ok_rec, true);
        b.free_n(&p_ok);
    }
    b.free(g_and);
    b.free(sum_ovf);
    b.free_n(&acc);

    {
        let p_adv = b.alloc_n(extra_pool(b, cap, 0, 256).max(1));
        if q0_bits >= 3 && p_adv.len() >= 7 {
            let mut k0 = 0usize;
            while k0 < q0_bits {
                let rem = q0_bits - k0;
                let c_len = rem.min(p_adv.len().saturating_sub(3));
                if c_len >= 4 {
                    let gq = &p_adv[..c_len];
                    let p_sub = &p_adv[c_len..];
                    for i in 0..c_len { b.and_c(step0_ok, q0[k0 + i], gq[i]); }
                    if k0 < ti {
                        add_prod_signed(b, &y_sl[k0..], tj, gq, true, c0, h, p_sub, dirty);
                    }
                    for i in (0..c_len).rev() { b.and_u(step0_ok, q0[k0 + i], gq[i]); }
                    k0 += c_len;
                } else {
                    let g_and = p_adv[0];
                    let sub_p = &p_adv[1..];
                    for k in k0..q0_bits {
                        if k >= ti { break; }
                        let nm = tprev.min(ti - k);
                        b.and_c(step0_ok, q0[k], g_and);
                        csub_fast(b, g_and, &y_sl[k..], &tj[..nm], ti - k, c0, h, sub_p, dirty);
                        b.and_u(step0_ok, q0[k], g_and);
                    }
                    break;
                }
            }
        } else {
            let g_and = p_adv[0];
            let sub_p = &p_adv[1..];
            for (k, &qk) in q0.iter().enumerate() {
                if k >= ti { break; }
                let nm = tprev.min(ti - k);
                b.and_c(step0_ok, qk, g_and);
                csub_fast(b, g_and, &y_sl[k..], &tj[..nm], ti - k, c0, h, sub_p, dirty);
                b.and_u(step0_ok, qk, g_and);
            }
        }
        b.free_n(&p_adv);
    }
    let pl_done = try_pre_payload(b, step0_ok);
    {
        let adv_need = div_rem_nr_min_pad(ti, tprev, q0_bits, true);
        let p_adv = b.alloc_n(extra_pool(b, cap, 0, 256).max(1));
        if p_adv.len() >= adv_need {
            div_rem_nr_inv(b, &y_sl, tj, &q0, Some(step0_ok), c0, h, &p_adv, dirty);
        } else {
            div_rem_inv(b, &y_sl, tj, &q0, Some(step0_ok), c0, h, &p_adv, dirty);
        }
        cswap_regs(b, step0_ok, &y_sl, q_reg);
        b.free_n(&p_adv);
    }

    let rev_gate = if b_step == 1 {
        b.cx(q_reg[tprev], step0_ok);
        b.free(step0_ok);
        q_reg[tprev]
    } else {
        step0_ok
    };
    {
        let acc = b.alloc_n(acc_w);
        let sum_ovf = b.alloc();
        let fits = b.alloc();
        let g_and = b.alloc();
        let p_bs = b.alloc_n(extra_pool(b, cap, 0, 256));
        b.x(rev_gate);
        b.begin();
        step0_bsearch_core(b, r_sl, &y_sl, tj, &q0, Some(rev_gate), &acc, sum_ovf, fits, g_and, c0, h, &p_bs, dirty);
        let rev_rec = b.end();
        b.play(&rev_rec, true);
        b.x(rev_gate);
        b.free_n(&p_bs);
        b.free(g_and);
        b.free(fits);
        b.free(sum_ovf);
        b.free_n(&acc);
    }
    b.free_n(&q0);
    b.free_n(&y_ovf);

    let step0_ok_out = if b_step == 1 {
        let s = b.alloc();
        b.cx(q_reg[tprev], s);
        s
    } else {
        rev_gate
    };
    (step0_ok_out, pl_done)
}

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
    exact_step0: Option<(usize, usize, usize)>,
    c0: QubitId,
    h: QubitId,
    dirty_l: &[QubitId],
) {
    let b_len = tprev.max(1);
    let b_step = ti - tprev;
    let a_len = 256 - tprev;
    let cap = lehmer_q_cap();
    let audit = lehmer_peak_audit();
    if audit { b.reset_local_peak(); }

    let q0 = b.alloc_n(q0_bits);
    let g0 = 2usize;
    let use_exact = exact_step0.is_some();
    let barrel_res = 2 * (w + g0) + 7;
    let barrel_ok = !use_exact && q0_bits >= 4 && (w + g0 + q0_bits) >= 32 && (b.live as usize + barrel_res + q0_bits + 16) <= cap;
    let fused_res = if barrel_ok { barrel_res } else { 2 * (w + g0) + 11 };
    let use_fused = !use_exact && (b.live as usize + fused_res) <= cap;
    let nr_res = if use_fused { 11usize } else { 9usize };
    let y_ovf_step0: &[QubitId] = y_ovf_ext.unwrap_or(&q_reg[tprev..ti]);

    let (pk_pred, pk_chk);
    if let Some((k_ex, emax_ex, tail_ex)) = exact_step0 {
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
        {
            let p_q0 = b.alloc_n(extra_pool(b, cap, nr_res + 2 * (w + g0), 256));
            step0_predict_q0(b, r_reg, y_base, &q_reg[..b_len], w, &q0, None, false, c0, h, &p_q0, p_reg);
            b.free_n(&p_q0);
        }
        pk_pred = if audit { b.reset_local_peak() } else { 0 };
        {
            let p_ck = b.alloc_n(extra_pool(b, cap, 5, 256));
            check_t_next0_fits_inplace(b, y_base, y_ovf_step0, &q_reg[..b_len], &q0, ti, step0_ok, c0, h, &p_ck, p_reg);
            b.free_n(&p_ck);
        }
        pk_chk = if audit { b.reset_local_peak() } else { 0 };
    }

    let e_bits = q0_bits.min(ti);
    let lzt_max_est = e_bits.min(b_len.saturating_sub(1)).min(30);
    let lp_add = (b_step + 1).saturating_sub(l_pad_ext.map_or(0, |s| s.len()));
    let div_d_pk = if lzt_max_est + 1 >= e_bits { lzt_max_est + 2 } else { lzt_max_est + 1 + e_bits };
    let pre_pl_need = lp_add + div_d_pk.max(e_bits + 2) + (e_bits + 4).saturating_sub(2 * tprev + b_len);
    let free_q0_first = tprev >= 1
        && (tie_mode == TieMode::ExactFromParity || tie_mode == TieMode::Zero)
        && (b.live as usize + pre_pl_need > cap);

    let (pk_pl, pk_adv, pk_er);
    if free_q0_first {
        {
            let y_ovf_local = if y_ovf_ext.is_none() { b.alloc_n(b_step) } else { vec![] };
            let y_ovf_ref: &[QubitId] = y_ovf_ext.unwrap_or(&y_ovf_local);
            let mut y_full: Vec<QubitId> = Vec::with_capacity(ti);
            y_full.extend_from_slice(y_base);
            y_full.extend_from_slice(y_ovf_ref);
            let adv_need = div_rem_nr_min_pad(ti, b_len, q0_bits, !use_fused);
            let p_adv = b.alloc_n(extra_pool(b, cap, 0, 256).max(1));
            if p_adv.len() >= adv_need {
                if use_fused {
                    // Exact theorem: 0 <= t_{j-1} < t_j ALWAYS holds for xr in (0, p/2], and q0 == 0 when step0_ok == 0 -> gate = None!
                    div_rem_nr_inv_zero_q(b, &y_full, &q_reg[..b_len], &q0, None, c0, h, &p_adv, p_reg);
                } else {
                    div_rem_nr_inv(b, &y_full, &q_reg[..b_len], &q0, Some(step0_ok), c0, h, &p_adv, p_reg);
                }
            } else {
                div_rem_inv(b, &y_full, &q_reg[..b_len], &q0, Some(step0_ok), c0, h, &p_adv, p_reg);
            }
            cswap_regs(b, step0_ok, &y_full, q_reg);
            b.free_n(&p_adv);
            b.free_n(&y_ovf_local);
        }
        pk_adv = if audit { b.reset_local_peak() } else { 0 };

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

        {
            let mut dirty_d: Vec<QubitId> = Vec::with_capacity(tprev + ti + tprev + 3);
            dirty_d.extend_from_slice(y_base);
            dirty_d.extend_from_slice(q_reg);
            dirty_d.extend_from_slice(&p_reg[a_len..]);
            let d_extra = if dirty_d.len() < q0_bits + 4 { b.alloc_n(q0_bits + 4 - dirty_d.len()) } else { vec![] };
            dirty_d.extend_from_slice(&d_extra);

            let res_p1 = lzt_max_est + 2;
            let p_pl1 = b.alloc_n(extra_pool(b, cap, res_p1, 256));
            let e_j = step0_payload_div_d(
                b, r_reg, y_base, p_reg, tprev, q0_bits, step0_ok, c0, h, &p_pl1, &dirty_d, dirty_l,
            );
            b.free_n(&p_pl1);
            b.free_n(&d_extra);

            let l_pad_local = match l_pad_ext {
                None => b.alloc_n(b_step + 1),
                Some(lo) => b.alloc_n((b_step + 1) - lo.len()),
            };
            let mut l_pad_full: Vec<QubitId> = Vec::with_capacity(b_step + 1);
            if let Some(lo) = l_pad_ext { l_pad_full.extend_from_slice(lo); }
            l_pad_full.extend_from_slice(&l_pad_local);
            let p_pl2 = b.alloc_n(extra_pool(b, cap, q0_bits + 2, 256));
            step0_payload_update_l_after_adv(
                b, y_base, q_reg, p_reg, &l_pad_full, e_j,
                tprev, ti, step0_ok, sign_lane, tie_mode, c0, h, &p_pl2, dirty_l,
            );
            b.free_n(&p_pl2);
            b.free_n(&l_pad_local);
        }
        pk_pl = if audit { b.reset_local_peak() } else { 0 };
    } else {
        {
            let l_pad_local = match l_pad_ext {
                None => b.alloc_n(b_step + 1),
                Some(lo) => b.alloc_n((b_step + 1) - lo.len()),
            };
            let mut l_pad_full: Vec<QubitId> = Vec::with_capacity(b_step + 1);
            if let Some(lo) = l_pad_ext { l_pad_full.extend_from_slice(lo); }
            l_pad_full.extend_from_slice(&l_pad_local);
            let l_pad_ref: &[QubitId] = &l_pad_full;
            // Disjoint from q_reg[b_len..ti] (lent as q_zeros) and l_pad_ref (lent into pool_div)!
            let mut dirty_d: Vec<QubitId> = Vec::with_capacity(tprev + b_len + tprev + 6);
            dirty_d.extend_from_slice(y_base);
            dirty_d.extend_from_slice(&q_reg[..b_len]);
            dirty_d.extend_from_slice(&p_reg[a_len..]);
            let d_extra = if dirty_d.len() < e_bits + 4 { b.alloc_n(e_bits + 4 - dirty_d.len()) } else { vec![] };
            dirty_d.extend_from_slice(&d_extra);

            let q_zeros = &q_reg[b_len..ti];
            let lzt_max = e_bits.min(b_len.saturating_sub(1)).min(30);
            let lp_res = match tie_mode {
                TieMode::ExactFromLowProbe | TieMode::Step0ExternalAndUncompute(_) => 5 * b_len + 32,
                TieMode::Step0LowProbeOnly => 5 * b_len + 30,
                _ => 0,
            };
            let res_pl = (e_bits + lzt_max + 2).max(lzt_max + 9).max(lp_res + 4);
            let need_min = 4usize.saturating_sub(q_zeros.len());
            let p_pl_alloc = b.alloc_n(extra_pool(b, cap, res_pl, if lp_res > 0 { 24 } else { 4 }).max(need_min));
            let mut p_pl: Vec<QubitId> = Vec::with_capacity(q_zeros.len() + p_pl_alloc.len());
            p_pl.extend_from_slice(q_zeros);
            p_pl.extend_from_slice(&p_pl_alloc);
            step0_payload_advance(
                b, r_reg, y_base, &q_reg[..b_len], p_reg, l_pad_ref,
                tprev, ti, q0_bits, step0_ok, sign_lane, tie_mode, c0, h, &p_pl, &dirty_d, dirty_l,
            );
            b.free_n(&p_pl_alloc);
            b.free_n(&d_extra);
            b.free_n(&l_pad_local);
        }
        pk_pl = if audit { b.reset_local_peak() } else { 0 };

        {
            let y_ovf_local = if y_ovf_ext.is_none() { b.alloc_n(b_step) } else { vec![] };
            let y_ovf_ref: &[QubitId] = y_ovf_ext.unwrap_or(&y_ovf_local);
            let mut y_full: Vec<QubitId> = Vec::with_capacity(ti);
            y_full.extend_from_slice(y_base);
            y_full.extend_from_slice(y_ovf_ref);
            let y_gate = if use_fused || tprev == 0 { None } else { Some(step0_ok) };
            let adv_need = div_rem_nr_min_pad(ti, b_len, q0_bits, y_gate.is_some());
            let p_adv = b.alloc_n(extra_pool(b, cap, 0, 256).max(1));
            if p_adv.len() >= adv_need {
                if use_fused {
                    div_rem_nr_inv_zero_q(b, &y_full, &q_reg[..b_len], &q0, None, c0, h, &p_adv, p_reg);
                } else {
                    div_rem_nr_inv(b, &y_full, &q_reg[..b_len], &q0, Some(step0_ok), c0, h, &p_adv, p_reg);
                }
            } else {
                div_rem_inv(b, &y_full, &q_reg[..b_len], &q0, Some(step0_ok), c0, h, &p_adv, p_reg);
            }
            cswap_regs(b, step0_ok, &y_full, q_reg);
            b.free_n(&p_adv);
            b.free_n(&y_ovf_local);
        }
        pk_adv = if audit { b.reset_local_peak() } else { 0 };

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
        if mx as usize >= cap.saturating_sub(2) {
            eprintln!(
                "  [AUDIT PL S1.0 t={tprev}->{ti} B={b_step} w0={w} q0={q0_bits} ex={} fq0={} fused={} tm={tie_mode:?}] pred={pk_pred} chk={pk_chk} pl={pk_pl} adv={pk_adv} er={pk_er} (max={mx})",
                use_exact as u8, free_q0_first as u8, use_fused as u8
            );
        }
    }
}

/// Exact 4-bit size-fit toggle for `B == 2` (`ti == tprev + 2`, `tprev >= 1`):
/// Toggles `fits[0..4]` = `[U+V < 2^ti, 2U+V < 2^ti, 3U+V < 2^ti, 3U+2V < 2^ti]` where `U = q_sl(ti)`, `V = y_base(tprev)`.
/// Self-inverse (call twice to compute & uncompute), zero `y_ovf`, only 4 temporary scratch qubits (`q_pad(2) + d3(2)`).
fn toggle_b2_fits(
    b: &mut B,
    q_sl: &[QubitId],
    y_base: &[QubitId],
    fits: &[QubitId], // len 4: [fit_11, fit_21, fit_31, fit_32]
    c0: QubitId,
    h: QubitId,
    dirty: &[QubitId],
) {
    let tprev = y_base.len();
    let ti = q_sl.len();
    assert_eq!(ti, tprev + 2);
    assert_eq!(fits.len(), 4);
    let cap = lehmer_q_cap();
    let q_pad = b.alloc_n(2);
    let d3 = b.alloc_n(2);
    let p_fit = b.alloc_n(extra_pool(b, cap, 0, 256).max(1));

    // fit_11 = [U + V < 2^ti]
    add_uncontrolled_tail(b, false, &q_sl[..tprev], y_base, &[q_sl[tprev], q_sl[tprev + 1], q_pad[0]], c0, h, &p_fit, dirty);
    b.x(q_pad[0]);
    b.cx(q_pad[0], fits[0]);
    b.x(q_pad[0]);
    add_uncontrolled_tail(b, true, &q_sl[..tprev], y_base, &[q_sl[tprev], q_sl[tprev + 1], q_pad[0]], c0, h, &p_fit, dirty);

    // fit_21 = [2U + V < 2^ti] <=> [U < 2^{ti-1} && U + (V >> 1) < 2^{ti-1}]
    if tprev >= 2 {
        add_uncontrolled_tail(b, false, &q_sl[..tprev - 1], &y_base[1..], &[q_sl[tprev - 1], q_sl[tprev], q_pad[0]], c0, h, &p_fit, dirty);
        b.x(q_sl[ti - 1]); b.x(q_pad[0]);
        b.ccx(q_sl[ti - 1], q_pad[0], fits[1]);
        b.x(q_pad[0]); b.x(q_sl[ti - 1]);
        add_uncontrolled_tail(b, true, &q_sl[..tprev - 1], &y_base[1..], &[q_sl[tprev - 1], q_sl[tprev], q_pad[0]], c0, h, &p_fit, dirty);
    } else {
        b.x(q_sl[ti - 1]);
        b.cx(q_sl[ti - 1], fits[1]);
        b.x(q_sl[ti - 1]);
    }

    // fit_31 = [3U + V < 2^ti] and fit_32 = [3U + 2V < 2^ti] via exact in-place *3 /3!
    b.x(d3[0]); b.x(d3[1]);
    let mut q_ext = Vec::with_capacity(ti + 2);
    q_ext.extend_from_slice(&q_pad);
    q_ext.extend_from_slice(q_sl);
    mul_exact_inplace(b, &q_ext, &d3, ti, c0, h, &p_fit, dirty);
    add_uncontrolled_tail(b, false, &q_ext[..tprev], y_base, &q_ext[tprev..], c0, h, &p_fit, dirty);
    b.x(q_ext[ti]); b.x(q_ext[ti + 1]);
    b.ccx(q_ext[ti], q_ext[ti + 1], fits[2]);
    b.x(q_ext[ti + 1]); b.x(q_ext[ti]);
    add_uncontrolled_tail(b, false, &q_ext[..tprev], y_base, &q_ext[tprev..], c0, h, &p_fit, dirty);
    b.x(q_ext[ti]); b.x(q_ext[ti + 1]);
    b.ccx(q_ext[ti], q_ext[ti + 1], fits[3]);
    b.x(q_ext[ti + 1]); b.x(q_ext[ti]);
    add_uncontrolled_tail(b, true, &q_ext[1..1 + tprev], y_base, &q_ext[1 + tprev..], c0, h, &p_fit, dirty);
    div_exact_inplace(b, &q_ext, &d3, ti, c0, h, &p_fit, dirty);
    b.x(d3[1]); b.x(d3[0]);

    b.free_n(&p_fit);
    b.free_n(&d3);
    b.free_n(&q_pad);
}

/// Zero-`u_hi`/zero-`v_hi` exact 7-predicate decision-tree Sub-step 1.1 for `B == 2, m_lim == 3` (`tprev >= 1`):
///   - Mode A (dual-register `(A, B)` 12-add walk when `w_eff >= 27`, i.e., `2*(27+3)+8 = 68 <= slack0`):
///     uncapped `w_eff in 27..=30` -> `0.00 / 9,024` Euclid error rate at ~6.5k T!
///   - Mode B (3-state-qubit `(st0, st1, fit_leaf)` Factored `R * L_i` `zero_out` walk when `slack0 < 68`):
///     forms `L_i = c_u*U + c_v*V` in-place on `q_ext = [q_pad(3), q_sl(ti)]` (zero leading zeros -> 6x lower error!),
///     evaluates each predicate via `top_prod_acc_signed_zero_out` (3x fewer T, leaves `p3,p5,p6,p7` never uncomputed!),
///     eliminates `toggle_b2_fits`, and achieves `w_eff` up to `28` (and `>= 20` even at `tprev = 126, Q = 685`)!
pub fn substep11_b2_exact_256(
    b: &mut B,
    r_sl: &[QubitId],
    y_base: &[QubitId],
    q_sl: &[QubitId],
    _w: usize,
    step0_ok: QubitId,
    a_col: &[QubitId],
    c_col: &[QubitId],
    m_par_col: QubitId,
    c0: QubitId,
    h: QubitId,
    dirty: &[QubitId],
) {
    let tprev = y_base.len();
    let ti = q_sl.len();
    assert_eq!(ti, tprev + 2);
    assert_eq!(r_sl.len() + tprev, 256);
    assert_eq!(a_col.len(), 2);
    assert_eq!(c_col.len(), 2);
    let cap = lehmer_q_cap();

    // Unconditional act terms: c0 ^= act, m_par ^= act
    b.cx(step0_ok, c_col[0]);
    b.cx(step0_ok, m_par_col);

    // Bitmask for (a1, a0, c1, c0, m_par) = (1, 2, 4, 8, 16)
    const M_B1: u8 = 2 | 16;             // a0, m_par
    const M_B2: u8 = 2 | 4 | 8 | 16;     // a0, c1, c0, m_par
    const M_B3: u8 = 2 | 4 | 16;         // a0, c1, m_par
    const M_B21: u8 = 1 | 2 | 8 | 16;    // a1, a0, c0, m_par
    const M_B11: u8 = 4 | 8 | 16;        // c1, c0, m_par
    const M_B12: u8 = 4 | 16;            // c1, m_par
    const M_B111: u8 = 1 | 2 | 8 | 16;   // a1, a0, c0, m_par

    let apply_mask = |b: &mut B, g: QubitId, mask: u8| {
        if (mask & 1) != 0 { b.cx(g, a_col[1]); }
        if (mask & 2) != 0 { b.cx(g, a_col[0]); }
        if (mask & 4) != 0 { b.cx(g, c_col[1]); }
        if (mask & 8) != 0 { b.cx(g, c_col[0]); }
        if (mask & 16) != 0 { b.cx(g, m_par_col); }
    };

    let slack0 = cap.saturating_sub(b.live as usize);
    let mode_a_min_w = env_usize("LEHMER_B2_MODEA_MINW").unwrap_or(28);
    let use_mode_a = slack0 >= 2 * (mode_a_min_w + 3) + 8;

    if use_mode_a {
        let fits = b.alloc_n(4); // [fit_11, fit_21, fit_31, fit_32]
        toggle_b2_fits(b, q_sl, y_base, &fits, c0, h, dirty);

        let p1 = b.alloc();
        let p2 = b.alloc();
        let p4 = b.alloc();
        let g_tmp = b.alloc();
        let (fit_11, fit_21, fit_31, fit_32) = (fits[0], fits[1], fits[2], fits[3]);

        let emit_b = |b: &mut B, ctrls: &[QubitId], mask: u8, lp: &[QubitId]| {
            mcx_pool(b, ctrls, g_tmp, lp, dirty);
            apply_mask(b, g_tmp, mask);
            mcx_pool(b, ctrls, g_tmp, lp, dirty);
        };
        let toggle_p1 = |b: &mut B, reg: &[QubitId], ww: usize| {
            b.x(reg[ww + 1]);
            b.cx(reg[ww + 1], p1);
            b.x(reg[ww + 1]);
        };
        let toggle_p2 = |b: &mut B, reg: &[QubitId], ww: usize| {
            b.x(p2);
            b.ccx(reg[ww], reg[ww + 1], p2);
        };
        let toggle_p4 = |b: &mut B, reg: &[QubitId], ww: usize| {
            b.cx(reg[ww + 2], p4);
            b.x(reg[ww + 2]);
            b.and_c(reg[ww], reg[ww + 1], g_tmp);
            b.ccx(reg[ww + 2], g_tmp, p4);
            b.and_u(reg[ww], reg[ww + 1], g_tmp);
            b.x(reg[ww + 2]);
        };

        let w_eff = mode_a_min_w;
        let aw = w_eff + 3;
        let s = 256 - w_eff;
        let a_reg = b.alloc_n(aw);
        let b_reg = b.alloc_n(aw);
        let p_ab = b.alloc_n(extra_pool(b, cap, 0, 256));
        // Strictly internal ancillas p1, p2, p4, g_tmp are provably |0> on ALL 2^N inputs during init_rec!
        let mut p_init_b = Vec::with_capacity(4 + p_ab.len());
        p_init_b.extend_from_slice(&[p1, p2, p4, g_tmp]);
        p_init_b.extend_from_slice(&p_ab);
        let mut p_init_a = Vec::with_capacity(aw + p_init_b.len());
        p_init_a.extend_from_slice(&b_reg);
        p_init_a.extend_from_slice(&p_init_b);

        b.begin();
        top_prod_acc_signed_zero_out(b, &a_reg, r_sl, q_sl, s, false, c0, h, &p_init_a, dirty);
        top_prod_acc_signed_zero_out(b, &b_reg, y_base, r_sl, s, false, c0, h, &p_init_b, dirty);
        let init_rec = b.end();
        b.play(&init_rec, false);

        b.begin();
        add_uncontrolled_tail(b, false, &b_reg, &a_reg, &[], c0, h, &p_ab, dirty);
        add_uncontrolled_tail(b, false, &b_reg, &a_reg, &[], c0, h, &p_ab, dirty);
        let seg1 = b.end();
        b.begin(); add_uncontrolled_tail(b, false, &b_reg, &a_reg, &[], c0, h, &p_ab, dirty); let seg2 = b.end();
        b.begin(); add_uncontrolled_tail(b, false, &b_reg, &a_reg, &[], c0, h, &p_ab, dirty); let seg3a = b.end();
        b.begin();
        add_uncontrolled_tail(b, true, &b_reg[1..], &a_reg[..aw - 1], &[], c0, h, &p_ab, dirty);
        add_uncontrolled_tail(b, false, &a_reg, &b_reg, &[], c0, h, &p_ab, dirty);
        add_uncontrolled_tail(b, false, &b_reg, &a_reg, &[], c0, h, &p_ab, dirty);
        let seg3b = b.end();
        b.begin();
        add_uncontrolled_tail(b, true, &b_reg, &a_reg, &[], c0, h, &p_ab, dirty);
        add_uncontrolled_tail(b, true, &a_reg, &b_reg, &[], c0, h, &p_ab, dirty);
        add_uncontrolled_tail(b, true, &b_reg, &a_reg, &[], c0, h, &p_ab, dirty);
        add_uncontrolled_tail(b, false, &a_reg, &b_reg, &[], c0, h, &p_ab, dirty);
        add_uncontrolled_tail(b, false, &b_reg, &a_reg, &[], c0, h, &p_ab, dirty);
        let seg3c = b.end();
        b.begin(); add_uncontrolled_tail(b, false, &a_reg, &b_reg, &[], c0, h, &p_ab, dirty); let seg4a = b.end();
        b.begin();
        add_uncontrolled_tail(b, true, &a_reg, &b_reg, &[], c0, h, &p_ab, dirty);
        add_uncontrolled_tail(b, true, &b_reg, &a_reg, &[], c0, h, &p_ab, dirty);
        add_uncontrolled_tail(b, false, &a_reg[1..], &b_reg[..aw - 1], &[], c0, h, &p_ab, dirty);
        let seg4b = b.end();

        b.play(&seg1, false);
        toggle_p1(b, &b_reg, w_eff);
        emit_b(b, &[step0_ok, p1, fit_11], M_B1, &p_ab);

        b.play(&seg2, false);
        toggle_p2(b, &b_reg, w_eff);
        b.x(p1);
        emit_b(b, &[step0_ok, p1, p2, fit_21], M_B2, &p_ab);
        b.x(p1);

        b.play(&seg3a, false);
        b.x(p2); b.x(b_reg[w_eff + 2]);
        emit_b(b, &[step0_ok, p2, b_reg[w_eff + 2], fit_31], M_B3, &p_ab);
        b.x(b_reg[w_eff + 2]); b.x(p2);

        b.play(&seg3b, false);
        b.x(p1);
        emit_b(b, &[step0_ok, p1, p2, fit_21, fit_31, b_reg[w_eff + 2]], M_B21, &p_ab);
        b.x(b_reg[w_eff]); b.x(b_reg[w_eff + 1]);
        emit_b(b, &[step0_ok, p1, p2, fit_21, fit_31, b_reg[w_eff + 2], b_reg[w_eff], b_reg[w_eff + 1]], M_B21, &p_ab);
        b.x(b_reg[w_eff + 1]); b.x(b_reg[w_eff]);
        b.x(p1);

        b.play(&seg3c, false);
        toggle_p4(b, &b_reg, w_eff);
        emit_b(b, &[step0_ok, p1, fit_11, p4, fit_21], M_B11, &p_ab);

        b.play(&seg4a, false);
        emit_b(b, &[step0_ok, p1, fit_11, p4, fit_21, fit_32], M_B111, &p_ab);
        emit_b(b, &[step0_ok, p1, fit_11, p4, fit_21, fit_32, a_reg[w_eff + 2]], M_B111, &p_ab);
        b.x(a_reg[w_eff]); b.x(a_reg[w_eff + 1]);
        emit_b(b, &[step0_ok, p1, fit_11, p4, fit_21, fit_32, a_reg[w_eff + 2], a_reg[w_eff], a_reg[w_eff + 1]], M_B111, &p_ab);
        b.x(a_reg[w_eff + 1]); b.x(a_reg[w_eff]);

        b.play(&seg4b, false);
        b.x(p4);
        emit_b(b, &[step0_ok, p1, fit_11, p4, a_reg[w_eff + 2], fit_32], M_B12, &p_ab);
        b.x(p4);

        b.play(&seg4b, true);
        b.play(&seg4a, true);
        toggle_p4(b, &b_reg, w_eff);
        b.play(&seg3c, true);
        b.play(&seg3b, true);
        b.play(&seg3a, true);
        toggle_p2(b, &b_reg, w_eff);
        b.play(&seg2, true);
        toggle_p1(b, &b_reg, w_eff);
        b.play(&seg1, true);
        b.play(&init_rec, true);

        b.free_n(&p_ab);
        b.free_n(&b_reg);
        b.free_n(&a_reg);
        b.free(g_tmp);
        b.free(p4);
        b.free(p2);
        b.free(p1);
        toggle_b2_fits(b, q_sl, y_base, &fits, c0, h, dirty);
        b.free_n(&fits);
    } else {
        // Factored 3-State R*L_i Zero-Out Euclid Mode B:
        // State = (st0 = b1, st1 = b2 ^ b11, fit_leaf = (!st0 & fit_31) ^ (st0 & fit_32)) + fit_21 (+ fit_11 if slack0 >= 33).
        // Zero-leak floor: w_eff = 28 has 0/300k bit-exact oracle errors (cap 28 so spare qubits feed andc carry pools!).
        let free_fit11 = slack0 < 33;
        let base_ovh = if free_fit11 { 8usize } else { 9usize }; // q_pad(3) + st0,st1,fit_leaf,fit_21(4) + fit_11(0/1) + g_tmp(1)
        let w_eu_cap = env_usize("LEHMER_B2_WEU_CAP").unwrap_or(28);
        let w_eu_res = env_usize("LEHMER_B2_WEU_RES").unwrap_or(8);
        let w_max_fit = slack0.saturating_sub(base_ovh + 3);
        let w_eff = w_max_fit.saturating_sub(w_eu_res).max(28).min(w_max_fit).clamp(19, w_eu_cap);
        let s = 256 - w_eff;

        let q_pad = b.alloc_n(3);
        let st0 = b.alloc();
        let st1 = b.alloc();
        let fit_leaf = b.alloc();
        let fit_21 = b.alloc();

        // Step 1 helper: toggles fit_11 = [U + V < 2^ti]
        let toggle_fit11 = |b: &mut B, f11: QubitId| {
            let p_loc = b.alloc_n(extra_pool(b, cap, 0, 256));
            let tl = [q_sl[tprev], q_sl[tprev + 1], q_pad[0]];
            add_uncontrolled_tail(b, false, &q_sl[..tprev], y_base, &tl, c0, h, &p_loc, dirty);
            b.x(q_pad[0]);
            b.cx(q_pad[0], f11);
            b.x(q_pad[0]);
            add_uncontrolled_tail(b, true, &q_sl[..tprev], y_base, &tl, c0, h, &p_loc, dirty);
            b.free_n(&p_loc);
        };

        // Step 2 helper (self-inverse when emit==false): forms 2U+V, toggles fit_21 & st0 = act & fit_11 & !acc[w+1], restores U.
        let run_step2 = |b: &mut B, f11: QubitId, do_emit: bool| {
            let mut q_ext = Vec::with_capacity(ti + 2);
            q_ext.push(q_pad[0]);
            q_ext.extend_from_slice(q_sl);
            q_ext.push(q_pad[1]);
            {
                let p_loc = b.alloc_n(extra_pool(b, cap, 0, 256));
                b.cx(y_base[0], q_pad[0]);
                if tprev >= 2 {
                    let mut tl = Vec::with_capacity(3);
                    tl.extend_from_slice(&q_sl[tprev - 1..]);
                    tl.push(q_pad[1]);
                    add_uncontrolled_tail(b, false, &q_sl[..tprev - 1], &y_base[1..], &tl, c0, h, &p_loc, dirty);
                }
                b.free_n(&p_loc);
            }
            // fit_21 ^= !q_ext[ti] & !q_ext[ti + 1]
            b.x(q_ext[ti]); b.x(q_ext[ti + 1]);
            b.ccx(q_ext[ti], q_ext[ti + 1], fit_21);
            b.x(q_ext[ti + 1]); b.x(q_ext[ti]);

            {
                let acc = b.alloc_n(w_eff + 2);
                let p_ac_ex = b.alloc_n(extra_pool(b, cap, 0, 256));
                // Strictly internal ancillas st1, fit_leaf, q_pad[2] are provably |0> on ALL 2^N inputs during Step 2!
                let mut p_ac = Vec::with_capacity(3 + p_ac_ex.len());
                p_ac.extend_from_slice(&[st1, fit_leaf, q_pad[2]]);
                p_ac.extend_from_slice(&p_ac_ex);
                b.begin();
                top_prod_acc_signed_zero_out(b, &acc, r_sl, &q_ext, s, false, c0, h, &p_ac, dirty);
                let rec = b.end();
                b.play(&rec, false);
                b.x(acc[w_eff + 1]);
                mcx_pool(b, &[step0_ok, f11, acc[w_eff + 1]], st0, &p_ac, dirty);
                b.x(acc[w_eff + 1]);
                b.play(&rec, true);
                b.free_n(&p_ac_ex);
                b.free_n(&acc);
            }

            {
                let p_loc = b.alloc_n(extra_pool(b, cap, 0, 256));
                if tprev >= 2 {
                    let mut tl = Vec::with_capacity(3);
                    tl.extend_from_slice(&q_sl[tprev - 1..]);
                    tl.push(q_pad[1]);
                    add_uncontrolled_tail(b, true, &q_sl[..tprev - 1], &y_base[1..], &tl, c0, h, &p_loc, dirty);
                }
                b.cx(y_base[0], q_pad[0]);
                b.free_n(&p_loc);
            }
            if do_emit {
                apply_mask(b, st0, M_B1);
            }
        };

        // Step 3 helper (self-inverse when emit==false): forms 3U+V & 3U+2V, toggles st1 & fit_leaf, restores U.
        let run_step3 = |b: &mut B, do_emit: bool| {
            let mut q_ext = Vec::with_capacity(ti + 2);
            q_ext.push(q_pad[0]);
            q_ext.push(q_pad[1]);
            q_ext.extend_from_slice(q_sl);
            {
                let d3 = b.alloc_n(2);
                b.x(d3[0]); b.x(d3[1]);
                let p_mul = b.alloc_n(extra_pool(b, cap, 0, 256).max(1));
                mul_exact_inplace(b, &q_ext, &d3, ti, c0, h, &p_mul, dirty);
                add_uncontrolled_tail(b, false, &q_ext[..tprev], y_base, &q_ext[tprev..], c0, h, &p_mul, dirty);
                b.free_n(&p_mul);
                b.x(d3[1]); b.x(d3[0]);
                b.free_n(&d3);
            }
            // 3a: 3U + V -> fit_leaf ^= !st0 & fit_31, st1 ^= act & !st0 & fit_21 & p2
            {
                let acc = b.alloc_n(w_eff + 2);
                let p_ac_ex = b.alloc_n(extra_pool(b, cap, 0, 256));
                // Strictly internal ancilla q_pad[2] is provably |0> on ALL 2^N inputs during Step 3a fwd & rev!
                let mut p_ac = Vec::with_capacity(1 + p_ac_ex.len());
                p_ac.push(q_pad[2]);
                p_ac.extend_from_slice(&p_ac_ex);
                b.x(st0); b.x(q_ext[ti]); b.x(q_ext[ti + 1]);
                mcx_pool(b, &[st0, q_ext[ti], q_ext[ti + 1]], fit_leaf, &p_ac, dirty);
                b.x(q_ext[ti + 1]); b.x(q_ext[ti]); b.x(st0);

                b.begin();
                top_prod_acc_signed_zero_out(b, &acc, r_sl, &q_ext, s, false, c0, h, &p_ac, dirty);
                let rec = b.end();
                b.play(&rec, false);
                b.x(st0);
                mcx_pool(b, &[step0_ok, st0, fit_21], st1, &p_ac, dirty);
                mcx_pool(b, &[step0_ok, st0, fit_21, acc[w_eff], acc[w_eff + 1]], st1, &p_ac, dirty);
                b.x(st0);
                b.play(&rec, true);
                b.free_n(&p_ac_ex);
                b.free_n(&acc);
            }
            // Advance 3U + V -> 3U + 2V
            {
                let p_add = b.alloc_n(extra_pool(b, cap, 0, 256));
                add_uncontrolled_tail(b, false, &q_ext[..tprev], y_base, &q_ext[tprev..], c0, h, &p_add, dirty);
                b.free_n(&p_add);
            }
            // 3b: 3U + 2V -> fit_leaf ^= st0 & fit_32, st1 ^= st0 & fit_21 & p4
            {
                let acc = b.alloc_n(w_eff + 3);
                let p_ac_ex = b.alloc_n(extra_pool(b, cap, 0, 256));
                let mut p_ac = Vec::with_capacity(1 + p_ac_ex.len());
                p_ac.push(q_pad[2]);
                p_ac.extend_from_slice(&p_ac_ex);
                b.x(q_ext[ti]); b.x(q_ext[ti + 1]);
                mcx_pool(b, &[st0, q_ext[ti], q_ext[ti + 1]], fit_leaf, &p_ac, dirty);
                b.x(q_ext[ti + 1]); b.x(q_ext[ti]);

                b.begin();
                top_prod_acc_signed_zero_out(b, &acc, r_sl, &q_ext, s, false, c0, h, &p_ac, dirty);
                let rec = b.end();
                b.play(&rec, false);
                mcx_pool(b, &[st0, fit_21, acc[w_eff + 2]], st1, &p_ac, dirty);
                b.x(acc[w_eff + 2]);
                mcx_pool(b, &[st0, fit_21, acc[w_eff + 2], acc[w_eff], acc[w_eff + 1]], st1, &p_ac, dirty);
                b.x(acc[w_eff + 2]);
                b.play(&rec, true);
                b.free_n(&p_ac_ex);
                b.free_n(&acc);
            }
            // Restore 3U + 2V -> 3U -> U
            {
                let d3 = b.alloc_n(2);
                b.x(d3[0]); b.x(d3[1]);
                let p_mul = b.alloc_n(extra_pool(b, cap, 0, 256).max(1));
                add_uncontrolled_tail(b, true, &q_ext[1..1 + tprev], y_base, &q_ext[1 + tprev..], c0, h, &p_mul, dirty);
                div_exact_inplace(b, &q_ext, &d3, ti, c0, h, &p_mul, dirty);
                b.free_n(&p_mul);
                b.x(d3[1]); b.x(d3[0]);
                b.free_n(&d3);
            }
            if do_emit {
                let g_tmp = b.alloc();
                b.x(st0);
                b.and_c(st0, st1, g_tmp);
                apply_mask(b, g_tmp, M_B2);
                b.and_u(st0, st1, g_tmp);
                b.x(st0);
                b.and_c(st0, st1, g_tmp);
                apply_mask(b, g_tmp, M_B11);
                b.and_u(st0, st1, g_tmp);
                b.free(g_tmp);
            }
        };

        // --- Forward: Steps 1, 2, 3 ---
        let mut fit_11_kept = if !free_fit11 {
            let f = b.alloc();
            toggle_fit11(b, f);
            run_step2(b, f, true);
            Some(f)
        } else {
            let f = b.alloc();
            toggle_fit11(b, f);
            run_step2(b, f, true);
            toggle_fit11(b, f);
            b.free(f);
            None
        };
        run_step3(b, true);

        // --- Step 4 (LEAF ONLY: 4U + V -> M_B3, 4U + 3V -> M_B12) ---
        {
            let mut q_ext = Vec::with_capacity(ti + 3);
            q_ext.push(q_pad[0]);
            q_ext.push(q_pad[1]);
            q_ext.extend_from_slice(q_sl);
            q_ext.push(q_pad[2]);
            {
                let p_loc = b.alloc_n(extra_pool(b, cap, 0, 256));
                b.cx(y_base[0], q_pad[0]);
                if tprev >= 2 { b.cx(y_base[1], q_pad[1]); }
                if tprev >= 3 {
                    let mut tl = Vec::with_capacity(5);
                    tl.extend_from_slice(&q_sl[tprev - 2..]);
                    tl.push(q_pad[2]);
                    add_uncontrolled_tail(b, false, &q_sl[..tprev - 2], &y_base[2..], &tl, c0, h, &p_loc, dirty);
                }
                b.free_n(&p_loc);
            }
            // 4a: 4U + V -> M_B3 on [act, !st0, !st1, fit_leaf, !acc[w+2]]
            {
                let g_tmp = b.alloc();
                let acc = b.alloc_n(w_eff + 3);
                let p_ac = b.alloc_n(extra_pool(b, cap, 0, 256));
                let mut p_tp = Vec::with_capacity(1 + p_ac.len());
                p_tp.push(g_tmp);
                p_tp.extend_from_slice(&p_ac);
                b.begin();
                top_prod_acc_signed_zero_out(b, &acc, r_sl, &q_ext, s, false, c0, h, &p_tp, dirty);
                let rec = b.end();
                b.play(&rec, false);
                b.x(st0); b.x(st1); b.x(acc[w_eff + 2]);
                mcx_pool(b, &[step0_ok, st0, st1, fit_leaf, acc[w_eff + 2]], g_tmp, &p_ac, dirty);
                apply_mask(b, g_tmp, M_B3);
                mcx_pool(b, &[step0_ok, st0, st1, fit_leaf, acc[w_eff + 2]], g_tmp, &p_ac, dirty);
                b.x(acc[w_eff + 2]); b.x(st1); b.x(st0);
                b.play(&rec, true);
                b.free_n(&p_ac);
                b.free_n(&acc);
                b.free(g_tmp);
            }
            // Advance 4U + V -> 4U + 3V (+2V)
            {
                let p_loc = b.alloc_n(extra_pool(b, cap, 0, 256));
                add_uncontrolled_tail(b, false, &q_ext[1..1 + tprev], y_base, &q_ext[1 + tprev..], c0, h, &p_loc, dirty);
                b.free_n(&p_loc);
            }
            // 4b: 4U + 3V -> M_B12 on [st0, !st1, fit_leaf, acc[w+2]]
            {
                let g_tmp = b.alloc();
                let acc = b.alloc_n(w_eff + 3);
                let p_ac = b.alloc_n(extra_pool(b, cap, 0, 256));
                let mut p_tp = Vec::with_capacity(1 + p_ac.len());
                p_tp.push(g_tmp);
                p_tp.extend_from_slice(&p_ac);
                b.begin();
                top_prod_acc_signed_zero_out(b, &acc, r_sl, &q_ext, s, false, c0, h, &p_tp, dirty);
                let rec = b.end();
                b.play(&rec, false);
                b.x(st1);
                mcx_pool(b, &[st0, st1, fit_leaf, acc[w_eff + 2]], g_tmp, &p_ac, dirty);
                apply_mask(b, g_tmp, M_B12);
                mcx_pool(b, &[st0, st1, fit_leaf, acc[w_eff + 2]], g_tmp, &p_ac, dirty);
                b.x(st1);
                b.play(&rec, true);
                b.free_n(&p_ac);
                b.free_n(&acc);
                b.free(g_tmp);
            }
            // Restore 4U + 3V -> 4U + V -> U
            {
                let p_loc = b.alloc_n(extra_pool(b, cap, 0, 256));
                add_uncontrolled_tail(b, true, &q_ext[1..1 + tprev], y_base, &q_ext[1 + tprev..], c0, h, &p_loc, dirty);
                if tprev >= 3 {
                    let mut tl = Vec::with_capacity(5);
                    tl.extend_from_slice(&q_sl[tprev - 2..]);
                    tl.push(q_pad[2]);
                    add_uncontrolled_tail(b, true, &q_sl[..tprev - 2], &y_base[2..], &tl, c0, h, &p_loc, dirty);
                }
                if tprev >= 2 { b.cx(y_base[1], q_pad[1]); }
                b.cx(y_base[0], q_pad[0]);
                b.free_n(&p_loc);
            }
        }

        // --- Step 5 (LEAF ONLY: 5U + 2V -> M_B21, 5U + 3V -> M_B111) ---
        {
            let mut q_ext = Vec::with_capacity(ti + 3);
            q_ext.push(q_pad[0]);
            q_ext.push(q_pad[1]);
            q_ext.push(q_pad[2]);
            q_ext.extend_from_slice(q_sl);
            {
                let d5 = b.alloc_n(3);
                b.x(d5[0]); b.x(d5[2]);
                let p_mul = b.alloc_n(extra_pool(b, cap, 0, 256).max(1));
                mul_exact_inplace(b, &q_ext, &d5, ti, c0, h, &p_mul, dirty);
                add_uncontrolled_tail(b, false, &q_ext[1..1 + tprev], y_base, &q_ext[1 + tprev..], c0, h, &p_mul, dirty);
                b.free_n(&p_mul);
                b.x(d5[2]); b.x(d5[0]);
                b.free_n(&d5);
            }
            // 5a: 5U + 2V -> M_B21 on [!st0, st1, fit_leaf, a2] ^ [!st0, st1, fit_leaf, a2, !a0, !a1]
            {
                let g_tmp = b.alloc();
                let acc = b.alloc_n(w_eff + 3);
                let p_ac = b.alloc_n(extra_pool(b, cap, 0, 256));
                let mut p_tp = Vec::with_capacity(1 + p_ac.len());
                p_tp.push(g_tmp);
                p_tp.extend_from_slice(&p_ac);
                b.begin();
                top_prod_acc_signed_zero_out(b, &acc, r_sl, &q_ext, s, false, c0, h, &p_tp, dirty);
                let rec = b.end();
                b.play(&rec, false);
                b.x(st0);
                mcx_pool(b, &[st0, st1, fit_leaf, acc[w_eff + 2]], g_tmp, &p_ac, dirty);
                apply_mask(b, g_tmp, M_B21);
                mcx_pool(b, &[st0, st1, fit_leaf, acc[w_eff + 2]], g_tmp, &p_ac, dirty);
                b.x(acc[w_eff]); b.x(acc[w_eff + 1]);
                mcx_pool(b, &[st0, st1, fit_leaf, acc[w_eff + 2], acc[w_eff], acc[w_eff + 1]], g_tmp, &p_ac, dirty);
                apply_mask(b, g_tmp, M_B21);
                mcx_pool(b, &[st0, st1, fit_leaf, acc[w_eff + 2], acc[w_eff], acc[w_eff + 1]], g_tmp, &p_ac, dirty);
                b.x(acc[w_eff + 1]); b.x(acc[w_eff]);
                b.x(st0);
                b.play(&rec, true);
                b.free_n(&p_ac);
                b.free_n(&acc);
                b.free(g_tmp);
            }
            // Advance 5U + 2V -> 5U + 3V (+V)
            {
                let p_loc = b.alloc_n(extra_pool(b, cap, 0, 256));
                add_uncontrolled_tail(b, false, &q_ext[..tprev], y_base, &q_ext[tprev..], c0, h, &p_loc, dirty);
                b.free_n(&p_loc);
            }
            // 5b: 5U + 3V -> M_B111 on C ^ (C & a2) ^ (C & a2 & !a0 & !a1), C = [st0, st1, fit_leaf]
            {
                let g_tmp = b.alloc();
                let acc = b.alloc_n(w_eff + 3);
                let p_ac = b.alloc_n(extra_pool(b, cap, 0, 256));
                let mut p_tp = Vec::with_capacity(1 + p_ac.len());
                p_tp.push(g_tmp);
                p_tp.extend_from_slice(&p_ac);
                b.begin();
                top_prod_acc_signed_zero_out(b, &acc, r_sl, &q_ext, s, false, c0, h, &p_tp, dirty);
                let rec = b.end();
                b.play(&rec, false);
                mcx_pool(b, &[st0, st1, fit_leaf], g_tmp, &p_ac, dirty);
                apply_mask(b, g_tmp, M_B111);
                mcx_pool(b, &[st0, st1, fit_leaf], g_tmp, &p_ac, dirty);
                mcx_pool(b, &[st0, st1, fit_leaf, acc[w_eff + 2]], g_tmp, &p_ac, dirty);
                apply_mask(b, g_tmp, M_B111);
                mcx_pool(b, &[st0, st1, fit_leaf, acc[w_eff + 2]], g_tmp, &p_ac, dirty);
                b.x(acc[w_eff]); b.x(acc[w_eff + 1]);
                mcx_pool(b, &[st0, st1, fit_leaf, acc[w_eff + 2], acc[w_eff], acc[w_eff + 1]], g_tmp, &p_ac, dirty);
                apply_mask(b, g_tmp, M_B111);
                mcx_pool(b, &[st0, st1, fit_leaf, acc[w_eff + 2], acc[w_eff], acc[w_eff + 1]], g_tmp, &p_ac, dirty);
                b.x(acc[w_eff + 1]); b.x(acc[w_eff]);
                b.play(&rec, true);
                b.free_n(&p_ac);
                b.free_n(&acc);
                b.free(g_tmp);
            }
            // Restore 5U + 3V -> 5U + 2V -> 5U -> U
            {
                let d5 = b.alloc_n(3);
                b.x(d5[0]); b.x(d5[2]);
                let p_mul = b.alloc_n(extra_pool(b, cap, 0, 256).max(1));
                add_uncontrolled_tail(b, true, &q_ext[..tprev], y_base, &q_ext[tprev..], c0, h, &p_mul, dirty);
                add_uncontrolled_tail(b, true, &q_ext[1..1 + tprev], y_base, &q_ext[1 + tprev..], c0, h, &p_mul, dirty);
                div_exact_inplace(b, &q_ext, &d5, ti, c0, h, &p_mul, dirty);
                b.free_n(&p_mul);
                b.x(d5[2]); b.x(d5[0]);
                b.free_n(&d5);
            }
        }

        // --- Exact Reverse: Uncompute Steps 3, 2, 1 ONLY! ---
        run_step3(b, false);
        if let Some(f) = fit_11_kept.take() {
            run_step2(b, f, false);
            toggle_fit11(b, f);
            b.free(f);
        } else {
            let f = b.alloc();
            toggle_fit11(b, f);
            run_step2(b, f, false);
            toggle_fit11(b, f);
            b.free(f);
        }

        b.free(fit_21);
        b.free(fit_leaf);
        b.free(st1);
        b.free(st0);
        b.free_n(&q_pad);
    }
}

enum B2PayloadCache<'a> {
    /// Mode A3: both `a_reg = X` (`a_reg[w+2]` guaranteed |0>) and `b_reg = Y` (`b_reg[w..w+3]` guaranteed |0>) cached!
    /// Reuses `b_reg[w..w+2]` as `e0` and `[b_reg[w+2], a_reg[w+2]]` as `e1` -> peak = `3*aw + 5` (-7 Q)!
    Both(&'a [QubitId], &'a [QubitId]),
    /// Mode A2: only `a_reg = X` (`a_reg[w+2]` guaranteed |0>) cached!
    /// Reuses `a_reg[w+2]` as `e1[1]`, uses register adds for `±X`/`±4X` and ONLY 3 `Y`-calls + `ep7_bit` -> peak = `2*aw + 9`!
    OnlyX(&'a [QubitId]),
    /// Mode B: single `reg(aw)` with 9-call diagonal walk (`-2*(2U+V)` + `+(U+V)`) + `ep7_bit` (or 14-call fallback if `slack == 27`).
    None,
}

/// Shared 8-predicate (`ep1..ep8`) payload extractor for `B == 2, m_lim == 3`:
/// Toggles exact `(a_pl_col(2), b_pl_col(2))` and leaves all temporaries `|0>`.
fn substep11_b2_payload_core(
    b: &mut B,
    r_sl: &[QubitId],
    y_base: &[QubitId],
    q_sl: &[QubitId],
    d_base: &[QubitId],
    p_reg: &[QubitId],
    w_eff: usize,
    a_col: &[QubitId],
    c_col: &[QubitId],
    m_par_col: QubitId,
    a_pl_col: &[QubitId],
    b_pl_col: &[QubitId],
    cache: B2PayloadCache<'_>,
    c0: QubitId,
    h: QubitId,
) {
    let cap = lehmer_q_cap();
    let tprev = y_base.len();
    let ti = q_sl.len();
    let aw = w_eff + 3;
    let s = 256 - w_eff;
    let a0 = a_col[0];
    let a1 = a_col[1];
    let c0b = c_col[0];
    let c1b = c_col[1];
    let mp = m_par_col;

    // Disjoint dirty slice for top_prod_acc(d_base, y_base): r_sl + q_sl (len 258, disjoint from p_reg & y_base!)
    let mut dirty_dv: Vec<QubitId> = Vec::with_capacity(r_sl.len() + q_sl.len());
    dirty_dv.extend_from_slice(r_sl);
    dirty_dv.extend_from_slice(q_sl);

    // Check whether Mode B can allocate 1-bit ep7_bit for the 9-call diagonal walk
    let slack_pl = cap.saturating_sub(b.live as usize);
    let use_ep7_walk = match cache {
        B2PayloadCache::Both(_, _) => false,
        B2PayloadCache::OnlyX(_) => true,
        B2PayloadCache::None => slack_pl >= aw + 6,
    };

    // Allocate e0, e1 (reusing mathematically guaranteed-|0> top bits of cached a_reg/b_reg!), g_tmp, ep7_bit, reg, p_pl
    let (e0_alloc, e0): (Vec<QubitId>, [QubitId; 2]) = match cache {
        B2PayloadCache::Both(_, b_reg) => (vec![], [b_reg[w_eff], b_reg[w_eff + 1]]),
        _ => { let v = b.alloc_n(2); (v.clone(), [v[0], v[1]]) }
    };
    let (e1_alloc, e1): (Vec<QubitId>, [QubitId; 2]) = match cache {
        B2PayloadCache::Both(a_reg, b_reg) => (vec![], [b_reg[w_eff + 2], a_reg[w_eff + 2]]),
        B2PayloadCache::OnlyX(a_reg) => { let lo = b.alloc(); (vec![lo], [lo, a_reg[w_eff + 2]]) }
        B2PayloadCache::None => { let v = b.alloc_n(2); (v.clone(), [v[0], v[1]]) }
    };
    let ep7_bit = if use_ep7_walk { Some(b.alloc()) } else { None };
    let g_tmp = b.alloc();
    let reg = b.alloc_n(aw);
    let p_pl = b.alloc_n(extra_pool(b, cap, 0, 256));

    // Tiny 2-bit increment/decrement helpers
    let inc2 = |b: &mut B, ctrl: QubitId, r2: &[QubitId]| {
        b.ccx(ctrl, r2[0], r2[1]);
        b.cx(ctrl, r2[0]);
    };
    let dec2 = |b: &mut B, ctrl: QubitId, r2: &[QubitId]| {
        b.cx(ctrl, r2[0]);
        b.ccx(ctrl, r2[0], r2[1]);
    };
    let step_reg2 = |b: &mut B, ctrls: &[QubitId], r2: &[QubitId], rev: bool| {
        if ctrls.len() == 2 {
            b.and_c(ctrls[0], ctrls[1], g_tmp);
            if rev { dec2(b, g_tmp, r2); } else { inc2(b, g_tmp, r2); }
            b.and_u(ctrls[0], ctrls[1], g_tmp);
        } else {
            mcx_pool(b, ctrls, g_tmp, &p_pl, p_reg);
            if rev { dec2(b, g_tmp, r2); } else { inc2(b, g_tmp, r2); }
            mcx_pool(b, ctrls, g_tmp, &p_pl, p_reg);
        }
    };

    let apply_ep1 = |b: &mut B, rev: bool| {
        step_reg2(b, &[a0, reg[w_eff]], &e0, rev);
        step_reg2(b, &[a1, reg[w_eff]], &e0, rev);
    };
    let apply_ep2 = |b: &mut B, rev: bool| {
        step_reg2(b, &[a0, reg[w_eff + 1]], &e0, rev);
        step_reg2(b, &[a1, reg[w_eff + 1]], &e0, rev);
    };
    let apply_ep3 = |b: &mut B, rev: bool| {
        step_reg2(b, &[a0, reg[w_eff], reg[w_eff + 1]], &e0, rev);
        step_reg2(b, &[a1, reg[w_eff], reg[w_eff + 1]], &e0, rev);
    };
    let apply_ep6 = |b: &mut B, rev: bool| {
        b.cx(reg[w_eff + 1], reg[w_eff + 2]);
        b.x(reg[w_eff + 2]);
        b.x(e0[0]); b.x(e0[1]);
        step_reg2(b, &[a1, mp, e0[0], e0[1], reg[w_eff + 2]], &e1, rev);
        b.x(e0[1]); b.x(e0[0]);
        b.x(reg[w_eff + 2]);
        b.cx(reg[w_eff + 1], reg[w_eff + 2]);
    };
    let apply_ep4 = |b: &mut B, rev: bool| {
        b.x(reg[w_eff + 2]);
        b.ccx(reg[w_eff], reg[w_eff + 1], reg[w_eff + 2]);
        b.x(e0[0]); b.x(e0[1]);
        step_reg2(b, &[a0, mp, e0[0], e0[1], reg[w_eff + 2]], &e1, rev);
        b.x(mp);
        step_reg2(b, &[a1, mp, e0[0], e0[1], reg[w_eff + 2]], &e1, rev);
        b.x(mp);
        b.x(e0[0]);
        step_reg2(b, &[a1, mp, e0[0], e0[1], reg[w_eff + 2]], &e1, rev);
        b.x(e0[1]);
        b.ccx(reg[w_eff], reg[w_eff + 1], reg[w_eff + 2]);
        b.x(reg[w_eff + 2]);
    };
    let apply_ep5 = |b: &mut B, rev: bool| {
        b.cx(reg[w_eff + 1], reg[w_eff + 2]);
        b.x(reg[w_eff + 2]);
        b.x(e0[0]); b.x(e0[1]);
        step_reg2(b, &[a0, mp, e0[0], e0[1], reg[w_eff + 2]], &e1, rev);
        b.x(mp);
        step_reg2(b, &[a1, mp, e0[0], e0[1], reg[w_eff + 2]], &e1, rev);
        b.x(mp);
        b.x(e0[1]); b.x(e0[0]);
        b.x(reg[w_eff + 2]);
        b.cx(reg[w_eff + 1], reg[w_eff + 2]);
    };
    let copy_e0_to_out = |b: &mut B| {
        // b_pl_col += ok1 ? e0 : 0 (disjoint ok1 = (a0 & mp) ^ a1)
        mcx_pool(b, &[a0, mp, e0[0]], b_pl_col[0], &p_pl, p_reg);
        mcx_pool(b, &[a0, mp, e0[1]], b_pl_col[1], &p_pl, p_reg);
        b.ccx(a1, e0[0], b_pl_col[0]);
        b.ccx(a1, e0[1], b_pl_col[1]);
        // a_pl_col += dbl ? 2*e0 : e0 (disjoint dbl = (a1 & !mp) ^ (a0 & c0 & c1 & mp))
        b.cx(e0[0], a_pl_col[0]);
        b.cx(e0[1], a_pl_col[1]);
        b.x(mp);
        mcx_pool(b, &[a1, mp, e0[0]], g_tmp, &p_pl, p_reg);
        b.cx(g_tmp, a_pl_col[0]);
        b.cx(g_tmp, a_pl_col[1]);
        mcx_pool(b, &[a1, mp, e0[0]], g_tmp, &p_pl, p_reg);
        b.x(mp);
        mcx_pool(b, &[a0, c0b, c1b, mp, e0[0]], g_tmp, &p_pl, p_reg);
        b.cx(g_tmp, a_pl_col[0]);
        b.cx(g_tmp, a_pl_col[1]);
        mcx_pool(b, &[a0, c0b, c1b, mp, e0[0]], g_tmp, &p_pl, p_reg);
    };
    let add_e1_to_out = |b: &mut B| {
        // b_pl_col += (a1 & !mp & e1[0])
        b.x(mp);
        mcx_pool(b, &[a1, mp, e1[0]], g_tmp, &p_pl, p_reg);
        inc2(b, g_tmp, b_pl_col);
        mcx_pool(b, &[a1, mp, e1[0]], g_tmp, &p_pl, p_reg);
        b.x(mp);
        // a_pl_col = (a_pl_col + e1) mod 4
        b.ccx(e1[0], a_pl_col[0], a_pl_col[1]);
        b.cx(e1[0], a_pl_col[0]);
        b.cx(e1[1], a_pl_col[1]);
    };

    match cache {
        B2PayloadCache::Both(a_reg, b_reg) => {
            // Mode A3: only reads a_reg[..w_eff+2] and b_reg[..w_eff] (never touches aliased e0/e1 bits!)
            let add_x = |b: &mut B, sub: bool| {
                add_uncontrolled_tail(b, sub, &reg[..w_eff + 2], &a_reg[..w_eff + 2], &reg[w_eff + 2..], c0, h, &p_pl, p_reg);
            };
            let add_y = |b: &mut B, sub: bool| {
                add_uncontrolled_tail(b, sub, &reg[..w_eff], &b_reg[..w_eff], &reg[w_eff..], c0, h, &p_pl, p_reg);
            };
            let add_2y = |b: &mut B, sub: bool| {
                add_uncontrolled_tail(b, sub, &reg[1..w_eff + 1], &b_reg[..w_eff], &reg[w_eff + 1..], c0, h, &p_pl, p_reg);
            };
            let add_4x = |b: &mut B, sub: bool| {
                add_uncontrolled_tail(b, sub, &reg[2..], &a_reg[..aw - 2], &[], c0, h, &p_pl, p_reg);
            };
            b.begin(); top_prod_acc_signed_zero_out(b, &reg, y_base, d_base, s, false, c0, h, &p_pl, &dirty_dv); let pseg0 = b.end();
            b.begin(); add_x(b, false); let pseg1 = b.end();
            b.begin(); add_x(b, false); let pseg2 = b.end();
            b.begin(); add_x(b, false); let pseg3 = b.end();
            b.begin(); add_4x(b, true); add_x(b, true); add_y(b, true); let pseg6 = b.end();
            b.begin(); add_x(b, false); let pseg4 = b.end();
            b.begin(); add_x(b, true); add_y(b, true); let pseg5 = b.end();
            b.begin(); add_4x(b, false); add_2y(b, false); add_y(b, false); let pseg7 = b.end();
            b.begin(); add_x(b, false); let pseg8 = b.end();

            b.play(&pseg0, false);
            b.play(&pseg1, false); apply_ep1(b, false);
            b.play(&pseg2, false); apply_ep2(b, false);
            b.play(&pseg3, false); apply_ep3(b, false);
            b.play(&pseg6, false); apply_ep6(b, false);
            b.play(&pseg4, false); apply_ep4(b, false);
            b.play(&pseg5, false); apply_ep5(b, false);
            copy_e0_to_out(b);
            add_e1_to_out(b);

            b.play(&pseg7, false);
            b.x(mp); b.x(e0[0]); b.x(e0[1]); b.x(e1[0]); b.x(e1[1]);
            step_reg2(b, &[a1, mp, e0[0], e0[1], e1[0], e1[1], reg[w_eff + 1]], a_pl_col, false);
            b.x(e1[1]); b.x(e1[0]); b.x(e0[1]); b.x(e0[0]); b.x(mp);

            b.play(&pseg8, false);
            // Whenever a1 & !mp & e0==1, e1 == 0 identically!
            b.x(mp); b.x(e0[1]);
            step_reg2(b, &[a1, mp, e0[0], e0[1], reg[w_eff + 2]], a_pl_col, false);
            b.x(reg[w_eff + 2]);
            step_reg2(b, &[a1, mp, e0[0], e0[1], reg[w_eff + 2], reg[w_eff], reg[w_eff + 1]], a_pl_col, false);
            b.x(reg[w_eff + 2]);
            b.x(e0[1]); b.x(mp);

            b.play(&pseg8, true);
            b.play(&pseg7, true);
            apply_ep5(b, true); b.play(&pseg5, true);
            apply_ep4(b, true); b.play(&pseg4, true);
            apply_ep6(b, true); b.play(&pseg6, true);
            apply_ep3(b, true); b.play(&pseg3, true);
            apply_ep2(b, true); b.play(&pseg2, true);
            apply_ep1(b, true); b.play(&pseg1, true);
            b.play(&pseg0, true);
        }
        B2PayloadCache::OnlyX(a_reg) => {
            // Mode A2: cached a_reg = X + ONLY 3 Y-calls (+Y, -2Y, -Y) + 1-bit ep7_bit + strictly internal symmetric ancilla lending!
            let ep7_b = ep7_bit.unwrap();
            let mut p_s0 = Vec::with_capacity(4 + p_pl.len());
            p_s0.extend_from_slice(&[e0[0], e0[1], e1[0], ep7_b]);
            p_s0.extend_from_slice(&p_pl);
            let mut p_s8 = Vec::with_capacity(2 + p_pl.len());
            p_s8.extend_from_slice(&[e1[0], ep7_b]);
            p_s8.extend_from_slice(&p_pl);
            let mut p_s6 = Vec::with_capacity(1 + p_pl.len());
            p_s6.push(e1[0]);
            p_s6.extend_from_slice(&p_pl);
            let add_x = |b: &mut B, sub: bool| {
                add_uncontrolled_tail(b, sub, &reg[..w_eff + 2], &a_reg[..w_eff + 2], &reg[w_eff + 2..], c0, h, &p_pl, p_reg);
            };
            let add_4x = |b: &mut B, sub: bool| {
                add_uncontrolled_tail(b, sub, &reg[2..], &a_reg[..aw - 2], &[], c0, h, &p_pl, p_reg);
            };
            b.begin(); top_prod_acc_signed_zero_out(b, &reg, y_base, d_base, s, false, c0, h, &p_s0, &dirty_dv); let s0 = b.end();
            b.begin(); add_x(b, false); let s1 = b.end(); // Z+X
            b.begin(); add_x(b, false); let s2 = b.end(); // Z+2X
            b.begin(); add_x(b, false); let s3 = b.end(); // Z+3X
            b.begin(); top_prod_acc_signed(b, &reg, y_base, r_sl, s, false, c0, h, &p_s8, p_reg); let s8 = b.end(); // Z+3X+Y (Y#1)
            b.begin(); add_x(b, true); let s7 = b.end(); // Z+2X+Y
            b.begin();
            top_prod_acc_signed(b, &reg, y_base, r_sl, s - 1, true, c0, h, &p_s6, p_reg); // Z+2X-Y (Y#2)
            add_4x(b, true); // Z-2X-Y
            let s6 = b.end();
            b.begin(); add_x(b, false); let s4 = b.end(); // Z-X-Y
            b.begin();
            add_x(b, true);
            top_prod_acc_signed(b, &reg, y_base, r_sl, s, true, c0, h, &p_pl, p_reg); // Z-2X-2Y (Y#3)
            let s5 = b.end();

            b.play(&s0, false);
            b.play(&s1, false); apply_ep1(b, false);
            b.play(&s2, false); apply_ep2(b, false);
            b.play(&s3, false); apply_ep3(b, false);
            copy_e0_to_out(b);

            // ep8 directly into a_pl_col (when a1 & !mp & e0==1, e1==0 identically!)
            b.play(&s8, false);
            b.x(mp); b.x(e0[1]);
            step_reg2(b, &[a1, mp, e0[0], e0[1], reg[w_eff + 2]], a_pl_col, false);
            b.x(reg[w_eff + 2]);
            step_reg2(b, &[a1, mp, e0[0], e0[1], reg[w_eff + 2], reg[w_eff], reg[w_eff + 1]], a_pl_col, false);
            b.x(reg[w_eff + 2]);
            b.x(e0[1]); b.x(mp);

            // ep7 bit recorded with 1 CNOT!
            b.play(&s7, false);
            b.cx(reg[w_eff + 1], ep7_b);

            b.play(&s6, false); apply_ep6(b, false);
            b.play(&s4, false); apply_ep4(b, false);
            b.play(&s5, false); apply_ep5(b, false);
            add_e1_to_out(b);
            b.x(mp); b.x(e0[0]); b.x(e0[1]); b.x(e1[0]); b.x(e1[1]);
            step_reg2(b, &[a1, mp, e0[0], e0[1], e1[0], e1[1], ep7_b], a_pl_col, false);
            b.x(e1[1]); b.x(e1[0]); b.x(e0[1]); b.x(e0[0]); b.x(mp);

            apply_ep5(b, true); b.play(&s5, true);
            apply_ep4(b, true); b.play(&s4, true);
            apply_ep6(b, true); b.play(&s6, true);
            b.cx(reg[w_eff + 1], ep7_b);
            b.play(&s7, true);
            b.play(&s8, true);
            apply_ep3(b, true); b.play(&s3, true);
            apply_ep2(b, true); b.play(&s2, true);
            apply_ep1(b, true); b.play(&s1, true);
            b.play(&s0, true);
        }
        B2PayloadCache::None => {
            if let Some(ep7_b) = ep7_bit {
                // Mode B 9-call diagonal walk with strictly internal symmetric ancilla lending (ZERO output-col lending!):
                //   s0, s1: e0(2) + e1(2) + ep7_b(1) + g_tmp(1) are provably |0> on ALL 2^N inputs (+6 Q!)
                //   s2, s3, s8, s7: e1(2) + ep7_b(1) + g_tmp(1) are provably |0> on ALL 2^N inputs (+4 Q!)
                //   s6: e1(2) is provably |0> on ALL 2^N inputs -> ALWAYS 1 diagonal call using (g_tmp, e1[0]) + e1[1] in pool!
                //   s5: g_tmp(1) is provably |0> on ALL 2^N inputs (+1 Q!)
                let mut p_s01 = Vec::with_capacity(6 + p_pl.len());
                p_s01.extend_from_slice(&[e0[0], e0[1], e1[0], e1[1], ep7_b, g_tmp]);
                p_s01.extend_from_slice(&p_pl);
                let mut p_s2387 = Vec::with_capacity(4 + p_pl.len());
                p_s2387.extend_from_slice(&[e1[0], e1[1], ep7_b, g_tmp]);
                p_s2387.extend_from_slice(&p_pl);
                let mut p_s6 = Vec::with_capacity(1 + p_pl.len());
                p_s6.push(e1[1]);
                p_s6.extend_from_slice(&p_pl);
                let mut p_s5 = Vec::with_capacity(1 + p_pl.len());
                p_s5.push(g_tmp);
                p_s5.extend_from_slice(&p_pl);
                b.begin(); top_prod_acc_signed_zero_out(b, &reg, y_base, d_base, s, false, c0, h, &p_s01, &dirty_dv); let s0 = b.end();
                b.begin(); top_prod_acc_signed(b, &reg, r_sl, q_sl, s, false, c0, h, &p_s01, p_reg); let s1 = b.end(); // Z+X
                b.begin(); top_prod_acc_signed(b, &reg, r_sl, q_sl, s, false, c0, h, &p_s2387, p_reg); let s2 = b.end(); // Z+2X
                b.begin(); top_prod_acc_signed(b, &reg, r_sl, q_sl, s, false, c0, h, &p_s2387, p_reg); let s3 = b.end(); // Z+3X
                b.begin(); top_prod_acc_signed(b, &reg, y_base, r_sl, s, false, c0, h, &p_s2387, p_reg); let s8 = b.end(); // Z+3X+Y
                b.begin(); top_prod_acc_signed(b, &reg, r_sl, q_sl, s, true, c0, h, &p_s2387, p_reg); let s7 = b.end(); // Z+2X+Y
                b.begin();
                {
                    // Single diagonal jump -(4X+2Y) = -2 * R * (2U + V) using ALWAYS-available idle (g_tmp, e1[0]) as q_pad(2)!
                    let qp0 = g_tmp;
                    let qp1 = e1[0];
                    let mut q_ext = Vec::with_capacity(ti + 2);
                    q_ext.push(qp0);
                    q_ext.extend_from_slice(q_sl);
                    q_ext.push(qp1);
                    b.cx(y_base[0], qp0);
                    if tprev >= 2 {
                        let mut tl = Vec::with_capacity(3);
                        tl.extend_from_slice(&q_sl[tprev - 1..]);
                        tl.push(qp1);
                        add_uncontrolled_tail(b, false, &q_sl[..tprev - 1], &y_base[1..], &tl, c0, h, &p_s6, p_reg);
                    }
                    top_prod_acc_signed(b, &reg, r_sl, &q_ext, s - 1, true, c0, h, &p_s6, p_reg);
                    if tprev >= 2 {
                        let mut tl = Vec::with_capacity(3);
                        tl.extend_from_slice(&q_sl[tprev - 1..]);
                        tl.push(qp1);
                        add_uncontrolled_tail(b, true, &q_sl[..tprev - 1], &y_base[1..], &tl, c0, h, &p_s6, p_reg);
                    }
                    b.cx(y_base[0], qp0);
                }
                let s6 = b.end(); // Z-2X-Y
                b.begin(); top_prod_acc_signed(b, &reg, y_base, r_sl, s, true, c0, h, &p_s5, p_reg); let s5 = b.end(); // Z-2X-2Y
                b.begin();
                // Single diagonal jump +(X+Y) = +R * (U + V) using idle g_tmp as q_pad(1)!
                let mut q_ext = Vec::with_capacity(ti + 1);
                q_ext.extend_from_slice(q_sl);
                q_ext.push(g_tmp);
                let tl = [q_sl[tprev], q_sl[tprev + 1], g_tmp];
                add_uncontrolled_tail(b, false, &q_sl[..tprev], y_base, &tl, c0, h, &p_pl, p_reg);
                top_prod_acc_signed(b, &reg, r_sl, &q_ext, s, false, c0, h, &p_pl, p_reg);
                add_uncontrolled_tail(b, true, &q_sl[..tprev], y_base, &tl, c0, h, &p_pl, p_reg);
                let s4 = b.end(); // Z-X-Y

                b.play(&s0, false);
                b.play(&s1, false); apply_ep1(b, false);
                b.play(&s2, false); apply_ep2(b, false);
                b.play(&s3, false); apply_ep3(b, false);
                copy_e0_to_out(b);

                b.play(&s8, false);
                b.x(mp); b.x(e0[1]);
                step_reg2(b, &[a1, mp, e0[0], e0[1], reg[w_eff + 2]], a_pl_col, false);
                b.x(reg[w_eff + 2]);
                step_reg2(b, &[a1, mp, e0[0], e0[1], reg[w_eff + 2], reg[w_eff], reg[w_eff + 1]], a_pl_col, false);
                b.x(reg[w_eff + 2]);
                b.x(e0[1]); b.x(mp);

                b.play(&s7, false);
                b.cx(reg[w_eff + 1], ep7_b);

                b.play(&s6, false); apply_ep6(b, false);
                b.play(&s5, false); apply_ep5(b, false);
                b.play(&s4, false); apply_ep4(b, false);
                add_e1_to_out(b);
                b.x(mp); b.x(e0[0]); b.x(e0[1]); b.x(e1[0]); b.x(e1[1]);
                step_reg2(b, &[a1, mp, e0[0], e0[1], e1[0], e1[1], ep7_b], a_pl_col, false);
                b.x(e1[1]); b.x(e1[0]); b.x(e0[1]); b.x(e0[0]); b.x(mp);

                apply_ep4(b, true); b.play(&s4, true);
                apply_ep5(b, true); b.play(&s5, true);
                apply_ep6(b, true); b.play(&s6, true);
                b.cx(reg[w_eff + 1], ep7_b);
                b.play(&s7, true);
                b.play(&s8, true);
                apply_ep3(b, true); b.play(&s3, true);
                apply_ep2(b, true); b.play(&s2, true);
                apply_ep1(b, true); b.play(&s1, true);
                b.play(&s0, true);
            } else {
                // Zero-ep7_bit tightest fallback (only when slack_pl == aw + 5)
                b.begin(); top_prod_acc_signed_zero_out(b, &reg, y_base, d_base, s, false, c0, h, &p_pl, &dirty_dv); let pseg0 = b.end();
                b.begin(); top_prod_acc_signed(b, &reg, r_sl, q_sl, s, false, c0, h, &p_pl, p_reg); let pseg1 = b.end();
                b.begin(); top_prod_acc_signed(b, &reg, r_sl, q_sl, s, false, c0, h, &p_pl, p_reg); let pseg2 = b.end();
                b.begin(); top_prod_acc_signed(b, &reg, r_sl, q_sl, s, false, c0, h, &p_pl, p_reg); let pseg3 = b.end();
                b.begin();
                top_prod_acc_signed(b, &reg, r_sl, q_sl, s - 2, true, c0, h, &p_pl, p_reg);
                top_prod_acc_signed(b, &reg, r_sl, q_sl, s, true, c0, h, &p_pl, p_reg);
                top_prod_acc_signed(b, &reg, y_base, r_sl, s, true, c0, h, &p_pl, p_reg);
                let pseg6 = b.end();
                b.begin(); top_prod_acc_signed(b, &reg, r_sl, q_sl, s, false, c0, h, &p_pl, p_reg); let pseg4 = b.end();
                b.begin();
                top_prod_acc_signed(b, &reg, r_sl, q_sl, s, true, c0, h, &p_pl, p_reg);
                top_prod_acc_signed(b, &reg, y_base, r_sl, s, true, c0, h, &p_pl, p_reg);
                let pseg5 = b.end();
                b.begin();
                top_prod_acc_signed(b, &reg, r_sl, q_sl, s - 2, false, c0, h, &p_pl, p_reg);
                top_prod_acc_signed(b, &reg, y_base, r_sl, s - 1, false, c0, h, &p_pl, p_reg);
                top_prod_acc_signed(b, &reg, y_base, r_sl, s, false, c0, h, &p_pl, p_reg);
                let pseg7 = b.end();
                b.begin(); top_prod_acc_signed(b, &reg, r_sl, q_sl, s, false, c0, h, &p_pl, p_reg); let pseg8 = b.end();

                b.play(&pseg0, false);
                b.play(&pseg1, false); apply_ep1(b, false);
                b.play(&pseg2, false); apply_ep2(b, false);
                b.play(&pseg3, false); apply_ep3(b, false);
                b.play(&pseg6, false); apply_ep6(b, false);
                b.play(&pseg4, false); apply_ep4(b, false);
                b.play(&pseg5, false); apply_ep5(b, false);
                copy_e0_to_out(b);
                add_e1_to_out(b);

                b.play(&pseg7, false);
                b.x(mp); b.x(e0[0]); b.x(e0[1]); b.x(e1[0]); b.x(e1[1]);
                step_reg2(b, &[a1, mp, e0[0], e0[1], e1[0], e1[1], reg[w_eff + 1]], a_pl_col, false);
                b.x(e1[1]); b.x(e1[0]); b.x(e0[1]); b.x(e0[0]); b.x(mp);

                b.play(&pseg8, false);
                b.x(mp); b.x(e0[1]);
                step_reg2(b, &[a1, mp, e0[0], e0[1], reg[w_eff + 2]], a_pl_col, false);
                b.x(reg[w_eff + 2]);
                step_reg2(b, &[a1, mp, e0[0], e0[1], reg[w_eff + 2], reg[w_eff], reg[w_eff + 1]], a_pl_col, false);
                b.x(reg[w_eff + 2]);
                b.x(e0[1]); b.x(mp);

                b.play(&pseg8, true);
                b.play(&pseg7, true);
                apply_ep5(b, true); b.play(&pseg5, true);
                apply_ep4(b, true); b.play(&pseg4, true);
                apply_ep6(b, true); b.play(&pseg6, true);
                apply_ep3(b, true); b.play(&pseg3, true);
                apply_ep2(b, true); b.play(&pseg2, true);
                apply_ep1(b, true); b.play(&pseg1, true);
                b.play(&pseg0, true);
            }
        }
    }

    b.free_n(&p_pl);
    b.free_n(&reg);
    b.free(g_tmp);
    if let Some(ep7_b) = ep7_bit { b.free(ep7_b); }
    b.free_n(&e1_alloc);
    b.free_n(&e0_alloc);
}

/// Zero-`u_hi`/zero-`v_hi` exact 7+8-predicate Sub-step 1.1 for PL `B == 2, m_lim == 3` (`tprev >= 1`):
///   - Tier 1 (Mode A3, `3*aw + 5`, `w_eff in 27..=30`): shared triple-cache `(A, B, Z)`, ~7k T, `0.00/9,024` errors!
///   - Tier 2 (Mode A2, `2*aw + 9`, `w_eff in 27..=30`): cached `a_reg = X` + 3 `Y`-calls, ~11k T, `0.00/9,024` errors!
///   - Tier 3 (Mode B, Factored 3-State `R*L_i` `zero_out` Euclid + 9-call diagonal Payload): `w_eff <= 28, w_pl <= 27`, ~25k T!
pub fn substep11_b2_exact_pl(
    b: &mut B,
    r_sl: &[QubitId],
    y_base: &[QubitId],
    q_sl: &[QubitId],
    d_base: &[QubitId],
    p_reg: &[QubitId],
    w: usize,
    step0_ok: QubitId,
    a_col: &[QubitId],
    c_col: &[QubitId],
    m_par_col: QubitId,
    c0: QubitId,
    h: QubitId,
) -> (Vec<QubitId>, Vec<QubitId>) {
    let tprev = y_base.len();
    let ti = q_sl.len();
    assert_eq!(ti, tprev + 2);
    assert_eq!(r_sl.len() + tprev, 256);
    let cap = lehmer_q_cap();
    let slack0 = cap.saturating_sub(b.live as usize);
    let mode_a_min_w = env_usize("LEHMER_B2_PL_MODEA_MINW").unwrap_or(34);

    let use_a3 = slack0 >= 3 * (mode_a_min_w + 3) + 5;
    let use_a2 = !use_a3 && slack0 >= 2 * (mode_a_min_w + 3) + 9;

    if use_a3 || use_a2 {
        let w_eff = mode_a_min_w;
        let aw = w_eff + 3;
        let s = 256 - w_eff;

        b.cx(step0_ok, c_col[0]);
        b.cx(step0_ok, m_par_col);

        let a_reg = b.alloc_n(aw);
        let b_reg = b.alloc_n(aw);
        let run_init_a = |b: &mut B, inv: bool, extra_zero: &[QubitId]| {
            let p_init = b.alloc_n(extra_pool(b, cap, 0, 256));
            let mut p_all = Vec::with_capacity(extra_zero.len() + p_init.len());
            p_all.extend_from_slice(extra_zero);
            p_all.extend_from_slice(&p_init);
            b.begin();
            top_prod_acc_signed_zero_out(b, &a_reg, r_sl, q_sl, s, false, c0, h, &p_all, p_reg);
            let r = b.end();
            b.play(&r, inv);
            b.free_n(&p_init);
        };
        let run_init_b = |b: &mut B, inv: bool| {
            let p_init = b.alloc_n(extra_pool(b, cap, 0, 256));
            b.begin();
            top_prod_acc_signed_zero_out(b, &b_reg, y_base, r_sl, s, false, c0, h, &p_init, p_reg);
            let r = b.end();
            b.play(&r, inv);
            b.free_n(&p_init);
        };
        run_init_a(b, false, &b_reg);
        run_init_b(b, false);

        // Part 1: Euclid 12-add walk on (a_reg, b_reg), leaving (a_reg, b_reg) = (X, Y) intact!
        {
            let fits = b.alloc_n(4);
            toggle_b2_fits(b, q_sl, y_base, &fits, c0, h, p_reg);
            let p1 = b.alloc();
            let p2 = b.alloc();
            let p4 = b.alloc();
            let g_tmp = b.alloc();
            let p_ab = b.alloc_n(extra_pool(b, cap, 0, 256));
            let (fit_11, fit_21, fit_31, fit_32) = (fits[0], fits[1], fits[2], fits[3]);
            let emit_b = |b: &mut B, ctrls: &[QubitId], mask: u8| {
                mcx_pool(b, ctrls, g_tmp, &p_ab, p_reg);
                if (mask & 1) != 0 { b.cx(g_tmp, a_col[1]); }
                if (mask & 2) != 0 { b.cx(g_tmp, a_col[0]); }
                if (mask & 4) != 0 { b.cx(g_tmp, c_col[1]); }
                if (mask & 8) != 0 { b.cx(g_tmp, c_col[0]); }
                if (mask & 16) != 0 { b.cx(g_tmp, m_par_col); }
                mcx_pool(b, ctrls, g_tmp, &p_ab, p_reg);
            };
            let toggle_p1 = |b: &mut B| { b.x(b_reg[w_eff + 1]); b.cx(b_reg[w_eff + 1], p1); b.x(b_reg[w_eff + 1]); };
            let toggle_p2 = |b: &mut B| { b.x(p2); b.ccx(b_reg[w_eff], b_reg[w_eff + 1], p2); };
            let toggle_p4 = |b: &mut B| {
                b.cx(b_reg[w_eff + 2], p4);
                b.x(b_reg[w_eff + 2]);
                b.and_c(b_reg[w_eff], b_reg[w_eff + 1], g_tmp);
                b.ccx(b_reg[w_eff + 2], g_tmp, p4);
                b.and_u(b_reg[w_eff], b_reg[w_eff + 1], g_tmp);
                b.x(b_reg[w_eff + 2]);
            };
            b.begin();
            add_uncontrolled_tail(b, false, &b_reg, &a_reg, &[], c0, h, &p_ab, p_reg);
            add_uncontrolled_tail(b, false, &b_reg, &a_reg, &[], c0, h, &p_ab, p_reg);
            let seg1 = b.end();
            b.begin(); add_uncontrolled_tail(b, false, &b_reg, &a_reg, &[], c0, h, &p_ab, p_reg); let seg2 = b.end();
            b.begin(); add_uncontrolled_tail(b, false, &b_reg, &a_reg, &[], c0, h, &p_ab, p_reg); let seg3a = b.end();
            b.begin();
            add_uncontrolled_tail(b, true, &b_reg[1..], &a_reg[..aw - 1], &[], c0, h, &p_ab, p_reg);
            add_uncontrolled_tail(b, false, &a_reg, &b_reg, &[], c0, h, &p_ab, p_reg);
            add_uncontrolled_tail(b, false, &b_reg, &a_reg, &[], c0, h, &p_ab, p_reg);
            let seg3b = b.end();
            b.begin();
            add_uncontrolled_tail(b, true, &b_reg, &a_reg, &[], c0, h, &p_ab, p_reg);
            add_uncontrolled_tail(b, true, &a_reg, &b_reg, &[], c0, h, &p_ab, p_reg);
            add_uncontrolled_tail(b, true, &b_reg, &a_reg, &[], c0, h, &p_ab, p_reg);
            add_uncontrolled_tail(b, false, &a_reg, &b_reg, &[], c0, h, &p_ab, p_reg);
            add_uncontrolled_tail(b, false, &b_reg, &a_reg, &[], c0, h, &p_ab, p_reg);
            let seg3c = b.end();
            b.begin(); add_uncontrolled_tail(b, false, &a_reg, &b_reg, &[], c0, h, &p_ab, p_reg); let seg4a = b.end();
            b.begin();
            add_uncontrolled_tail(b, true, &a_reg, &b_reg, &[], c0, h, &p_ab, p_reg);
            add_uncontrolled_tail(b, true, &b_reg, &a_reg, &[], c0, h, &p_ab, p_reg);
            add_uncontrolled_tail(b, false, &a_reg[1..], &b_reg[..aw - 1], &[], c0, h, &p_ab, p_reg);
            let seg4b = b.end();

            b.play(&seg1, false); toggle_p1(b); emit_b(b, &[step0_ok, p1, fit_11], 2 | 16);
            b.play(&seg2, false); toggle_p2(b); b.x(p1); emit_b(b, &[step0_ok, p1, p2, fit_21], 2 | 4 | 8 | 16); b.x(p1);
            b.play(&seg3a, false); b.x(p2); b.x(b_reg[w_eff + 2]); emit_b(b, &[step0_ok, p2, b_reg[w_eff + 2], fit_31], 2 | 4 | 16); b.x(b_reg[w_eff + 2]); b.x(p2);
            b.play(&seg3b, false);
            b.x(p1);
            emit_b(b, &[step0_ok, p1, p2, fit_21, fit_31, b_reg[w_eff + 2]], 1 | 2 | 8 | 16);
            b.x(b_reg[w_eff]); b.x(b_reg[w_eff + 1]);
            emit_b(b, &[step0_ok, p1, p2, fit_21, fit_31, b_reg[w_eff + 2], b_reg[w_eff], b_reg[w_eff + 1]], 1 | 2 | 8 | 16);
            b.x(b_reg[w_eff + 1]); b.x(b_reg[w_eff]);
            b.x(p1);
            b.play(&seg3c, false); toggle_p4(b); emit_b(b, &[step0_ok, p1, fit_11, p4, fit_21], 4 | 8 | 16);
            b.play(&seg4a, false);
            emit_b(b, &[step0_ok, p1, fit_11, p4, fit_21, fit_32], 1 | 2 | 8 | 16);
            emit_b(b, &[step0_ok, p1, fit_11, p4, fit_21, fit_32, a_reg[w_eff + 2]], 1 | 2 | 8 | 16);
            b.x(a_reg[w_eff]); b.x(a_reg[w_eff + 1]);
            emit_b(b, &[step0_ok, p1, fit_11, p4, fit_21, fit_32, a_reg[w_eff + 2], a_reg[w_eff], a_reg[w_eff + 1]], 1 | 2 | 8 | 16);
            b.x(a_reg[w_eff + 1]); b.x(a_reg[w_eff]);
            b.play(&seg4b, false); b.x(p4); emit_b(b, &[step0_ok, p1, fit_11, p4, a_reg[w_eff + 2], fit_32], 4 | 16); b.x(p4);

            b.play(&seg4b, true); b.play(&seg4a, true); toggle_p4(b);
            b.play(&seg3c, true); b.play(&seg3b, true); b.play(&seg3a, true); toggle_p2(b);
            b.play(&seg2, true); toggle_p1(b); b.play(&seg1, true);

            b.free_n(&p_ab);
            b.free(g_tmp); b.free(p4); b.free(p2); b.free(p1);
            toggle_b2_fits(b, q_sl, y_base, &fits, c0, h, p_reg);
            b.free_n(&fits);
        }

        if use_a3 {
            let a_pl_col = b.alloc_n(2);
            let b_pl_col = b.alloc_n(2);
            substep11_b2_payload_core(
                b, r_sl, y_base, q_sl, d_base, p_reg, w_eff,
                a_col, c_col, m_par_col, &a_pl_col, &b_pl_col, B2PayloadCache::Both(&a_reg, &b_reg), c0, h,
            );
            run_init_b(b, true);
            run_init_a(b, true, &b_reg);
            b.free_n(&b_reg);
            b.free_n(&a_reg);
            return (a_pl_col, b_pl_col);
        } else {
            // Mode A2: uncompute & free b_reg FIRST, keeping ONLY a_reg = X live for Part 2!
            run_init_b(b, true);
            b.free_n(&b_reg);
            let a_pl_col = b.alloc_n(2);
            let b_pl_col = b.alloc_n(2);
            substep11_b2_payload_core(
                b, r_sl, y_base, q_sl, d_base, p_reg, w_eff,
                a_col, c_col, m_par_col, &a_pl_col, &b_pl_col, B2PayloadCache::OnlyX(&a_reg), c0, h,
            );
            run_init_a(b, true, &[]);
            b.free_n(&a_reg);
            return (a_pl_col, b_pl_col);
        }
    }

    // Tier 3 (Mode B): Factored 3-State Zero-Out Euclid + 9-Call Diagonal Payload!
    substep11_b2_exact_256(b, r_sl, y_base, q_sl, w, step0_ok, a_col, c_col, m_par_col, c0, h, p_reg);
    let a_pl_col = b.alloc_n(2);
    let b_pl_col = b.alloc_n(2);
    let slack_pl = cap.saturating_sub(b.live as usize);
    let ovh_pl = if slack_pl >= 28 { 6usize } else { 5usize };
    let w_pl_cap = env_usize("LEHMER_B2_WPL_CAP").unwrap_or(34);
    let w_pl_res = env_usize("LEHMER_B2_WPL_RES").unwrap_or(6);
    let w_pl_fit = slack_pl.saturating_sub(ovh_pl + 3);
    let w_pl = w_pl_fit.saturating_sub(w_pl_res).max(34).min(w_pl_fit).clamp(19, w_pl_cap);
    substep11_b2_payload_core(
        b, r_sl, y_base, q_sl, d_base, p_reg, w_pl,
        a_col, c_col, m_par_col, &a_pl_col, &b_pl_col, B2PayloadCache::None, c0, h,
    );
    (a_pl_col, b_pl_col)
}

/// Read-only Sub-step 1.1 prediction for `h_col_pl`:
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
    let (a_pl, b_pl, _) = substep11_predict_only_pl_cp(
        b, r_reg, y_base, y_ovf_ext, q_reg, d_base, p_reg,
        tprev, ti, b_step, w, m_lim, step0_ok, a_col, c_col, None, m_par_col, c0, h, pool,
    );
    (a_pl, b_pl)
}

pub fn substep11_predict_only_pl_cp(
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
    c_p_col: Option<&[QubitId]>,
    m_par_col: QubitId,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
) -> (Vec<QubitId>, Vec<QubitId>, bool) {
    let lzt_hi = if lehmer_q_cap() >= 730 { 19usize } else { 17usize };
    substep11_predict_only_pl_cp_lzt(
        b, r_reg, y_base, y_ovf_ext, q_reg, d_base, p_reg,
        tprev, ti, b_step, w, m_lim, step0_ok, a_col, c_col, c_p_col, m_par_col, lzt_hi, c0, h, pool,
    )
}

/// Read-only Sub-step 1.1 prediction for `h_col_pl` with optional direct `c_p_col` emission & configurable `lzt_hi_cap`.
pub fn substep11_predict_only_pl_cp_lzt(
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
    c_p_col: Option<&[QubitId]>,
    m_par_col: QubitId,
    lzt_hi_cap: usize,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
) -> (Vec<QubitId>, Vec<QubitId>, bool) {
    let a_len = r_reg.len();
    let b_len = tprev.max(1);
    let guard = 2usize;
    let use_signed = w >= 21;
    let bias = (w + guard) / 4 + 1;
    let lzt_max = (if tprev < 64 {
        22usize
    } else if tprev < 92 {
        19usize
    } else {
        lzt_hi_cap
    })
    .min(b_len.saturating_sub(1));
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
        clz_probe_pool(b, r_top, &lzr, lzr_max, Some(step0_ok), tmp, &p_uv, &dirty_pl);
        if st > 1 {
            clz_probe_pool(b, tj_top, &lzt, lzt_max, Some(step0_ok), tmp, &p_uv, &dirty_pl);
        }
        barrel_rot(b, r_top, &lzr, false);
        let s_u1 = (sr + b_len).saturating_sub(w + lzt_max + guard);
        if use_signed {
            if q_reg.len() >= r_top.len() {
                top_prod_acc_signed_zero_out(b, &p_buf, q_reg, r_top, s_u1, false, c0, h, &p_uv, &dirty_pl);
            } else {
                top_prod_acc_signed_zero_out(b, &p_buf, r_top, q_reg, s_u1, false, c0, h, &p_uv, &dirty_pl);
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
        clz_probe_pool(b, r_top, &lzr, lzr_max, Some(step0_ok), tmp, &p_uv, &dirty_pl);
        if st > 1 {
            clz_probe_pool(b, tj_top, &lzt, lzt_max, Some(step0_ok), tmp, &p_uv, &dirty_pl);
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
            top_prod_acc_signed_zero_out(b, u_ext, r_top, tj_top, s_d, false, c0, h, &p_uv, &dirty_pl);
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
        clz_probe_pool(b, r_top, &lzr, lzr_max, Some(step0_ok), tmp, &p_uv, &dirty_pl);
        if st > 1 {
            clz_probe_pool(b, tj_top, &lzt, lzt_max, Some(step0_ok), tmp, &p_uv, &dirty_pl);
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
            top_prod_acc_signed_zero_out(b, dw_ext, d_top, tj_top, s_d, false, c0, h, &p_uv, &dirty_pl);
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
        clz_probe_pool(b, r_top, &lzr, lzr_max, Some(step0_ok), tmp, &p_uv, &dirty_pl);
        if st > 1 {
            clz_probe_pool(b, tj_top, &lzt, lzt_max, Some(step0_ok), tmp, &p_uv, &dirty_pl);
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
                top_prod_acc_signed_zero_out(b, p_buf, q_reg, r_top, s_u1, false, c0, h, &p_uv, &dirty_pl);
            } else {
                top_prod_acc_signed_zero_out(b, p_buf, r_top, q_reg, s_u1, false, c0, h, &p_uv, &dirty_pl);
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
            top_prod_acc_signed_zero_out(b, u_ext, r_top, tj_top, s_d, false, c0, h, &p_uv, &dirty_pl);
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
                    top_prod_acc_signed_zero_out(b, dw_ext, d_top, tj_top, s_d, false, c0, h, &p_uv, &dirty_pl);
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
                    top_prod_acc_signed_zero_out(b, dw_ext, d_top, tj_top, s_d, false, c0, h, &p_uv, &dirty_pl);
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
        clz_probe_pool(b, r_top, &lzr, lzr_max, Some(step0_ok), tmp, &p_uv, &dirty_pl);
        if st > 1 {
            clz_probe_pool(b, tj_top, &lzt, lzt_max, Some(step0_ok), tmp, &p_uv, &dirty_pl);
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
            top_prod_acc_signed_zero_out(b, u_ext, r_top, tj_top, s_d, false, c0, h, &p_uv, &dirty_pl);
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
            top_prod_acc_signed_zero_out(b, dw_ext, d_top, tj_top, s_d, false, c0, h, &p_uv, &dirty_pl);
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

    // Exact adaptive mode selection: Fused Single-Pass S1.1 (B >= 3, deletes all of Pass 2!) + Direct-p_buf v_prep
    // + Local `q_hist` tape (Tier 1) lending future `q_hist[s+1..] + e_hist[s+1..] + ok[s+1..]` as free clean pad/pool!
    let e_fib: usize = (0..m_lim).map(|s| fib_e_bits(b_step, s)).sum();
    let mut pf_min_qh = 1usize;
    let mut pf_min_qt = 1usize;
    for s in 0..m_lim {
        let qs_w = fib_e_bits(b_step, s);
        let future_e: usize = (s + 1..m_lim).map(|k| fib_e_bits(b_step, k)).sum();
        let fut_ok = m_lim - 1 - s;
        pf_min_qh = pf_min_qh.max((qs_w + 1).saturating_sub(2 * future_e + fut_ok));
        pf_min_qt = pf_min_qt.max((qs_w + 1).saturating_sub((b_step - qs_w) + future_e + fut_ok));
    }
    let borrow_q_p2 = b_step >= 5
        && m_lim >= 3
        && fib_e_bits(b_step, m_lim - 1) == 1
        && (0..m_lim - 1).all(|s| {
            let qs_w = fib_e_bits(b_step, s);
            let fut = (s + 1..m_lim).map(|k| fib_e_bits(b_step, k)).sum::<usize>() + (m_lim - 1 - s);
            fut >= qs_w + if s == 1 { 1 } else { 0 }
        });
    let y_ovf_n = if y_ovf_ext.is_none() { b_step } else { 0 };
    let fused_qh_body = ((w + guard) + 7 * b_step + y_ovf_n + m_lim + 2 * e_fib + 5 + pf_min_qh)
        .max((w + guard) + 2 * b_step + 11);
    let p1_body = 4 * b_step + y_ovf_n + m_lim + 6;
    let p2_body = 2 * b_step + if b_step == 2 && m_lim == 3 {
        (w + guard) + 12
    } else if b_step == 3 && m_lim == 4 {
        (w + guard) + 15
    } else if b_step == 4 && m_lim == 6 {
        (w + guard) + 20
    } else if borrow_q_p2 {
        (w + guard) + 4 * b_step + m_lim + e_fib + 1
    } else {
        (w + guard) + 5 * b_step + m_lim + e_fib + 1 + pf_min_qt
    };
    let twopass_peak = 11usize.max(p1_body).max(p2_body);

    let live0 = b.live as usize;
    let direct_uv = (w + lzt_max + guard) + (w + guard);
    let sep_uv = w + (w + guard);
    let sep_v_ok = (live0 + w + (w + lzt_max + guard) + 11) <= q_cap;
    // Priority: (1) fused+direct_v+q_hist; (2) twopass+direct_v for B<=5 (decoded B=2/3/4 or zero-q_tmp B=5 beats fused+sep_v!);
    // (3) fused+sep_v+q_hist for B>=5 when direct_v no longer fits; (4) twopass+sep_v!
    let (use_fused, use_direct_v, use_q_hist) = if b_step >= 3 && (live0 + direct_uv + fused_qh_body) <= q_cap {
        (true, true, true)
    } else if b_step <= 5 && (live0 + direct_uv + twopass_peak) <= q_cap {
        (false, true, false)
    } else if b_step >= 5 && sep_v_ok && (live0 + sep_uv + fused_qh_body) <= q_cap {
        (true, false, true)
    } else if (live0 + direct_uv + twopass_peak) <= q_cap {
        (false, true, false)
    } else {
        (false, false, false)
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
        let q_hist: Vec<Vec<QubitId>> = if use_q_hist {
            (0..m_lim).map(|s| b.alloc_n(fib_e_bits(b_step, s))).collect()
        } else {
            vec![]
        };
        let q_tmp = if use_q_hist { vec![] } else { b.alloc_n(b_step) };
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

        let pf_min = if use_q_hist { pf_min_qh } else { pf_min_qt };
        let emit_cp = c_p_col.is_some() && use_q_hist && (b.live as usize + 2 * b_step + pf_min) <= q_cap;
        let a_p = if emit_cp { b.alloc_n(b_step) } else { vec![] };
        let c_p = if emit_cp { b.alloc_n(b_step) } else { vec![] };
        let pf_extra = b.alloc_n(extra_pool(b, q_cap, 0, 256).max(pf_min));
        let mut pf_pool = pool.to_vec();
        pf_pool.extend_from_slice(&pf_extra);

        // Keep S1.1 pools strictly disjoint from output cols so rare T4 w-rounding errors never hit Hmr(and_u) as cl=0 phase-only!
        let run_fused = |b: &mut B, base_pool: &[QubitId]| {
            b.cx(step0_ok, d_p[0]);
            if emit_cp { b.cx(step0_ok, a_p[0]); }

            for s in 0..m_lim {
                let qs_w = fib_e_bits(b_step, s);
                let q_sl: &[QubitId] = if use_q_hist { &q_hist[s] } else { &q_tmp[..qs_w] };
                let mut free_pad: Vec<QubitId> = Vec::with_capacity(2 * e_fib + m_lim);
                if use_q_hist {
                    for qh in &q_hist[s + 1..] { free_pad.extend_from_slice(qh); }
                } else {
                    free_pad.extend_from_slice(&q_tmp[qs_w..]);
                }
                for future_e in &e_hist[s + 1..] {
                    free_pad.extend_from_slice(future_e);
                }
                free_pad.extend_from_slice(&ok[s + 1..]);

                // Before `dw // v`, `e_hist[s]` is ALSO |0>!
                let mut u_pad: Vec<QubitId> = Vec::with_capacity(free_pad.len() + e_hist[s].len());
                u_pad.extend_from_slice(&free_pad);
                u_pad.extend_from_slice(&e_hist[s]);
                let mut u_pool = Vec::with_capacity(base_pool.len() + u_pad.len());
                u_pool.extend_from_slice(base_pool);
                u_pool.extend_from_slice(&u_pad);

                let mut s_pool = Vec::with_capacity(base_pool.len() + free_pad.len());
                s_pool.extend_from_slice(base_pool);
                s_pool.extend_from_slice(&free_pad);

                let prev_ok = if s == 0 { step0_ok } else { ok[s - 1] };
                nz_probe_pool(b, v_reg, v_nz, None, &u_pool, p_reg);
                b.and_c(prev_ok, v_nz, g_run);

                // Final-step qs_w == 1 shortcut: check [v <= u < 2v] & [th_prev + th_cur < 2^ti] without div_rem_nr or cswap(u,v)/cswap(th)!
                if s + 1 == m_lim && qs_w == 1 {
                    ge_probe_pool(b, u_reg, v_reg, q_sl[0], Some(g_run), c0, &u_pool, p_reg);
                    b.x(v_reg[w - 1]);
                    b.and_c(q_sl[0], v_reg[w - 1], tmp);
                    b.x(v_reg[w - 1]);
                    ge_probe_pool(b, &u_reg[1..], &v_reg[..w - 1], u_ge_v, Some(tmp), c0, &u_pool, p_reg);
                    add_uncontrolled_tail(b, false, &th_ext[..ti_hi_bits], th_cur, &th_ext[ti_hi_bits..], c0, h, &u_pool, p_reg);
                    let mut ctrls = Vec::with_capacity(2 + th_ovf.len());
                    ctrls.push(q_sl[0]);
                    b.x(u_ge_v); ctrls.push(u_ge_v);
                    for &q in &th_ovf { b.x(q); ctrls.push(q); }
                    mcx_pool(b, &ctrls, ok[s], &u_pool, p_reg);
                    for &q in &th_ovf { b.x(q); }
                    b.x(u_ge_v);
                    ge_probe_pool(b, &u_reg[1..], &v_reg[..w - 1], u_ge_v, Some(tmp), c0, &u_pool, p_reg);
                    b.x(v_reg[w - 1]);
                    b.and_u(q_sl[0], v_reg[w - 1], tmp);
                    b.x(v_reg[w - 1]);
                    b.and_u(prev_ok, v_nz, g_run);
                    nz_probe_pool(b, v_reg, v_nz, None, &u_pool, p_reg);

                    ge_probe_pool(b, dw_reg, v_reg, e_hist[s][0], Some(ok[s]), c0, &s_pool, p_reg);
                    cadd_fast(b, ok[s], &b_pl, &a_pl, b_step, c0, h, &s_pool, p_reg);
                    add_const_1_pool(b, &b_pl, Some(e_hist[s][0]), false, &s_pool, p_reg);
                    cadd_fast(b, ok[s], &b_p, &d_p, b_step, c0, h, &s_pool, p_reg);
                    if emit_cp {
                        cadd_fast(b, ok[s], &a_p, &c_p, b_step, c0, h, &s_pool, p_reg);
                    }
                    cswap_regs(b, ok[s], &b_p, &d_p);
                    if emit_cp { cswap_regs(b, ok[s], &a_p, &c_p); }
                    cswap_regs(b, ok[s], &a_pl, &b_pl);
                    b.cx(ok[s], m_par_p);
                    continue;
                }

                div_rem_nr_with_pad(b, u_reg, v_reg, q_sl, Some(g_run), c0, h, base_pool, p_reg, &u_pad);
                add_prod_signed(b, &th_ext, th_cur, q_sl, false, c0, h, &u_pool, p_reg);

                ge_probe_pool(b, u_reg, v_reg, u_ge_v, None, c0, &u_pool, p_reg);
                nz_probe_pool(b, q_sl, tmp, None, &u_pool, p_reg);
                let mut ctrls = Vec::with_capacity(3 + th_ovf.len());
                ctrls.push(g_run);
                b.x(u_ge_v); ctrls.push(u_ge_v);
                ctrls.push(tmp);
                for &q in &th_ovf { b.x(q); ctrls.push(q); }
                mcx_pool(b, &ctrls, ok[s], &u_pool, p_reg);
                for &q in &th_ovf { b.x(q); }
                b.x(u_ge_v);
                nz_probe_pool(b, q_sl, tmp, None, &u_pool, p_reg);
                ge_probe_pool(b, u_reg, v_reg, u_ge_v, None, c0, &u_pool, p_reg);

                // Zero-Undo Theorem (V8-T3): when use_q_hist == true, leave (u_reg, th_ext, q_hist[s*]) untouched on rejected step s*!
                if !use_q_hist {
                    b.x(ok[s]);
                    b.and_c(g_run, ok[s], g_undo);
                    b.x(ok[s]);
                    if qs_w >= 3 && u_pool.len() >= qs_w + 3 {
                        let gq = &u_pool[..qs_w];
                        let p_sub = &u_pool[qs_w..];
                        for i in 0..qs_w { b.and_c(g_undo, q_sl[i], gq[i]); }
                        add_prod_signed(b, &th_ext, th_cur, gq, true, c0, h, p_sub, p_reg);
                        for i in (0..qs_w).rev() { b.and_u(g_undo, q_sl[i], gq[i]); }
                    } else {
                        for (k, &qk) in q_sl.iter().enumerate() {
                            if k < th_ext.len() {
                                let nm = th_cur.len().min(th_ext.len() - k);
                                b.and_c(g_undo, qk, tmp);
                                csub_fast(b, tmp, &th_ext[k..], &th_cur[..nm], th_ext.len(), c0, h, &u_pool, p_reg);
                                b.and_u(g_undo, qk, tmp);
                            }
                        }
                    }
                    div_rem_nr_inv_with_pad(b, u_reg, v_reg, q_sl, Some(g_undo), c0, h, base_pool, p_reg, &u_pad);
                    b.x(ok[s]);
                    b.and_u(g_run, ok[s], g_undo);
                    b.x(ok[s]);
                }

                b.and_u(prev_ok, v_nz, g_run);
                nz_probe_pool(b, v_reg, v_nz, None, &u_pool, p_reg);

                // Payload step gated directly on ok[s] (ZERO Pass 2, ZERO rejected payload steps!)
                if s + 1 == m_lim && e_hist[s].len() == 1 {
                    ge_probe_pool(b, dw_reg, v_reg, e_hist[s][0], Some(ok[s]), c0, &s_pool, p_reg);
                } else {
                    div_rem_nr_with_pad(b, dw_reg, v_reg, &e_hist[s], Some(ok[s]), c0, h, base_pool, p_reg, &free_pad);
                }
                let eh = &e_hist[s];
                if use_q_hist {
                    if s == 0 {
                        for i in 0..eh.len() { b.cx(eh[i], b_pl[i]); }
                        for i in 0..q_sl.len().min(b_step) { b.ccx(ok[0], q_sl[i], b_p[i]); }
                    } else if s_pool.len() >= qs_w + 1 {
                        let q_ok = &s_pool[..qs_w];
                        let p_r = &s_pool[qs_w..];
                        for i in 0..qs_w { b.and_c(ok[s], q_sl[i], q_ok[i]); }
                        add_prod_signed(b, &b_pl, &a_pl, q_ok, false, c0, h, p_r, p_reg);
                        add_prod_signed(b, &b_p, &d_p, q_ok, false, c0, h, p_r, p_reg);
                        if emit_cp {
                            if s == 1 {
                                for i in 0..qs_w.min(b_step) { b.cx(q_ok[i], a_p[i]); }
                            } else {
                                add_prod_signed(b, &a_p, &c_p, q_ok, false, c0, h, p_r, p_reg);
                            }
                        }
                        for i in (0..qs_w).rev() { b.and_u(ok[s], q_sl[i], q_ok[i]); }
                        add_uncontrolled_tail(b, false, &b_pl[..eh.len()], eh, &b_pl[eh.len()..], c0, h, &s_pool, p_reg);
                    } else {
                        for (k, &qk) in q_sl.iter().enumerate() {
                            b.and_c(ok[s], qk, tmp);
                            if k < b_step {
                                cadd_fast(b, tmp, &b_pl[k..], &a_pl[..(b_step - k)], b_step - k, c0, h, &s_pool, p_reg);
                                cadd_fast(b, tmp, &b_p[k..], &d_p[..(b_step - k)], b_step - k, c0, h, &s_pool, p_reg);
                                if emit_cp {
                                    if s == 1 {
                                        b.cx(tmp, a_p[k]);
                                    } else {
                                        cadd_fast(b, tmp, &a_p[k..], &c_p[..(b_step - k)], b_step - k, c0, h, &s_pool, p_reg);
                                    }
                                }
                            }
                            b.and_u(ok[s], qk, tmp);
                        }
                        add_uncontrolled_tail(b, false, &b_pl[..eh.len()], eh, &b_pl[eh.len()..], c0, h, &s_pool, p_reg);
                    }
                } else {
                    if s == 0 {
                        for i in 0..eh.len() { b.cx(eh[i], b_pl[i]); }
                    } else {
                        add_prod_signed(b, &b_pl, &a_pl, q_sl, false, c0, h, &s_pool, p_reg);
                        add_uncontrolled_tail(b, false, &b_pl[..eh.len()], eh, &b_pl[eh.len()..], c0, h, &s_pool, p_reg);
                    }
                    if s == 0 {
                        cswap_regs(b, ok[0], &b_p, q_sl);
                    } else if s == 1 {
                        let mut d_ctrls = Vec::with_capacity(b_step);
                        d_ctrls.push(ok[1]);
                        for &q in &d_p[1..] { b.x(q); d_ctrls.push(q); }
                        mcx_pool(b, &d_ctrls, tmp, &s_pool, p_reg);
                        for &q in &d_p[1..] { b.x(q); }
                        b.cx(tmp, b_p[0]);
                        div_rem_nr_inv_zero_q_with_pad(b, &b_p, &d_p, q_sl, Some(ok[1]), c0, h, base_pool, p_reg, &free_pad);
                        add_const_1_pool(b, &b_p, Some(tmp), false, &s_pool, p_reg);
                        let mut d_ctrls2 = Vec::with_capacity(b_step);
                        d_ctrls2.push(ok[1]);
                        for &q in &d_p[1..] { b.x(q); d_ctrls2.push(q); }
                        mcx_pool(b, &d_ctrls2, tmp, &s_pool, p_reg);
                        for &q in &d_p[1..] { b.x(q); }
                    } else {
                        div_rem_nr_inv_zero_q_with_pad(b, &b_p, &d_p, q_sl, Some(ok[s]), c0, h, base_pool, p_reg, &free_pad);
                    }
                }

                cswap_regs(b, ok[s], u_reg, v_reg);
                cswap_regs(b, ok[s], th_prev, th_cur);
                cswap_regs(b, ok[s], &b_p, &d_p);
                if emit_cp { cswap_regs(b, ok[s], &a_p, &c_p); }
                cswap_regs(b, ok[s], &a_pl, &b_pl);
                b.cx(ok[s], m_par_p);
            }
        };

        b.begin();
        run_fused(b, &pf_pool);
        let part_fused = b.end();
        b.play(&part_fused, false);
        for i in 0..b_step {
            b.cx(b_p[i], a_col[i]);
            b.cx(d_p[i], c_col[i]);
            b.cx(a_pl[i], a_pl_col[i]);
            b.cx(b_pl[i], b_pl_col[i]);
        }
        if emit_cp {
            let cp_dst = c_p_col.unwrap();
            for i in 0..b_step { b.cx(c_p[i], cp_dst[i]); }
        }
        b.cx(m_par_p, m_par_col);
        b.cx(step0_ok, m_par_col);
        b.play(&part_fused, true);

        b.free_n(&pf_extra);
        b.free_n(&c_p);
        b.free_n(&a_p);
        b.free_n(&th_ovf);
        b.free_n(&y_ovf_p1);
        b.free(tmp);
        b.free(g_undo);
        b.free(g_run);
        b.free(v_nz);
        for eh in e_hist.iter().rev() { b.free_n(eh); }
        b.free_n(&q_tmp);
        for qh in q_hist.iter().rev() { b.free_n(qh); }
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
        return (a_pl_col, b_pl_col, emit_cp);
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
    // Uses local q_hist + Zero-Undo Theorem (V8-T3) whenever it fits under cap (ALWAYS true for B=2,3,4 since p1_qh < p2_body)!
    {
        let p1_use_qh = (b.live as usize + 3 * b_step + y_ovf_n + m_lim + e_fib + 7) <= q_cap;
        let b_p = b.alloc_n(b_step);
        let d_p = b.alloc_n(b_step);
        let m_par_p = b.alloc();
        let ok = b.alloc_n(m_lim);
        let q_hist_p1: Vec<Vec<QubitId>> = if p1_use_qh {
            (0..m_lim).map(|s| b.alloc_n(fib_e_bits(b_step, s))).collect()
        } else {
            vec![]
        };
        let q_tmp = if p1_use_qh { vec![] } else { b.alloc_n(b_step) };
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

        let run_p1 = |b: &mut B, base_p1_pool: &[QubitId]| {
            b.cx(step0_ok, d_p[0]);

            for s in 0..m_lim {
                let qs_w = fib_e_bits(b_step, s);
                let q_sl: &[QubitId] = if p1_use_qh { &q_hist_p1[s] } else { &q_tmp[..qs_w] };
                let mut free_pad: Vec<QubitId> = Vec::with_capacity(e_fib + m_lim);
                if p1_use_qh {
                    for qh in &q_hist_p1[s + 1..] { free_pad.extend_from_slice(qh); }
                } else {
                    free_pad.extend_from_slice(&q_tmp[qs_w..]);
                }
                free_pad.extend_from_slice(&ok[s + 1..]);
                let mut s_pool = Vec::with_capacity(base_p1_pool.len() + free_pad.len());
                s_pool.extend_from_slice(base_p1_pool);
                s_pool.extend_from_slice(&free_pad);
                let pool = &s_pool;
                let use_nr_s = pool.len() >= qs_w + 1;
                let prev_ok = if s == 0 { step0_ok } else { ok[s - 1] };
                nz_probe_pool(b, &v_reg, v_nz, None, pool, p_reg);
                b.and_c(prev_ok, v_nz, g_run);

                if s + 1 == m_lim && qs_w == 1 {
                    ge_probe_pool(b, &u_reg, &v_reg, q_sl[0], Some(g_run), c0, pool, p_reg);
                    b.x(v_reg[w - 1]);
                    b.and_c(q_sl[0], v_reg[w - 1], tmp);
                    b.x(v_reg[w - 1]);
                    ge_probe_pool(b, &u_reg[1..], &v_reg[..w - 1], u_ge_v, Some(tmp), c0, pool, p_reg);
                    add_uncontrolled_tail(b, false, &th_ext[..ti_hi_bits], th_cur, &th_ext[ti_hi_bits..], c0, h, pool, p_reg);
                    let mut ctrls = Vec::with_capacity(2 + th_ovf.len());
                    ctrls.push(q_sl[0]);
                    b.x(u_ge_v); ctrls.push(u_ge_v);
                    for &q in &th_ovf { b.x(q); ctrls.push(q); }
                    mcx_pool(b, &ctrls, ok[s], pool, p_reg);
                    for &q in &th_ovf { b.x(q); }
                    b.x(u_ge_v);
                    ge_probe_pool(b, &u_reg[1..], &v_reg[..w - 1], u_ge_v, Some(tmp), c0, pool, p_reg);
                    b.x(v_reg[w - 1]);
                    b.and_u(q_sl[0], v_reg[w - 1], tmp);
                    b.x(v_reg[w - 1]);
                    b.and_u(prev_ok, v_nz, g_run);
                    nz_probe_pool(b, &v_reg, v_nz, None, pool, p_reg);

                    cadd_fast(b, ok[s], &b_p, &d_p, b_step, c0, h, pool, p_reg);
                    cswap_regs(b, ok[s], &b_p, &d_p);
                    b.cx(ok[s], m_par_p);
                    continue;
                }

                if use_nr_s {
                    div_rem_nr_with_pad(b, &u_reg, &v_reg, q_sl, Some(g_run), c0, h, base_p1_pool, p_reg, &free_pad);
                } else {
                    div_rem_fixed(b, &u_reg, &v_reg, q_sl, Some(g_run), c0, h, pool, p_reg);
                }
                add_prod_signed(b, &th_ext, th_cur, q_sl, false, c0, h, pool, p_reg);

                ge_probe_pool(b, &u_reg, &v_reg, u_ge_v, None, c0, pool, p_reg);
                nz_probe_pool(b, q_sl, tmp, None, pool, p_reg);
                let mut ctrls = Vec::with_capacity(3 + th_ovf.len());
                ctrls.push(g_run);
                b.x(u_ge_v); ctrls.push(u_ge_v);
                ctrls.push(tmp);
                for &q in &th_ovf { b.x(q); ctrls.push(q); }
                mcx_pool(b, &ctrls, ok[s], pool, p_reg);
                for &q in &th_ovf { b.x(q); }
                b.x(u_ge_v);
                nz_probe_pool(b, q_sl, tmp, None, pool, p_reg);
                ge_probe_pool(b, &u_reg, &v_reg, u_ge_v, None, c0, pool, p_reg);

                if !p1_use_qh {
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
                        div_rem_nr_inv_with_pad(b, &u_reg, &v_reg, q_sl, Some(g_undo), c0, h, base_p1_pool, p_reg, &free_pad);
                    } else {
                        div_rem_inv(b, &u_reg, &v_reg, q_sl, Some(g_undo), c0, h, pool, p_reg);
                    }
                    b.x(ok[s]);
                    b.and_u(g_run, ok[s], g_undo);
                    b.x(ok[s]);
                }

                b.and_u(prev_ok, v_nz, g_run);
                nz_probe_pool(b, &v_reg, v_nz, None, pool, p_reg);

                if p1_use_qh {
                    if s == 0 {
                        for i in 0..q_sl.len().min(b_step) { b.ccx(ok[0], q_sl[i], b_p[i]); }
                    } else if pool.len() >= qs_w + 1 {
                        let q_ok = &pool[..qs_w];
                        let p_r = &pool[qs_w..];
                        for i in 0..qs_w { b.and_c(ok[s], q_sl[i], q_ok[i]); }
                        add_prod_signed(b, &b_p, &d_p, q_ok, false, c0, h, p_r, p_reg);
                        for i in (0..qs_w).rev() { b.and_u(ok[s], q_sl[i], q_ok[i]); }
                    } else {
                        for (k, &qk) in q_sl.iter().enumerate() {
                            b.and_c(ok[s], qk, tmp);
                            if k < b_step {
                                cadd_fast(b, tmp, &b_p[k..], &d_p[..(b_step - k)], b_step - k, c0, h, pool, p_reg);
                            }
                            b.and_u(ok[s], qk, tmp);
                        }
                    }
                } else if s == 0 {
                    cswap_regs(b, ok[0], &b_p, q_sl);
                } else if s == 1 {
                    let mut d_ctrls = Vec::with_capacity(b_step);
                    d_ctrls.push(ok[1]);
                    for &q in &d_p[1..] { b.x(q); d_ctrls.push(q); }
                    mcx_pool(b, &d_ctrls, tmp, pool, p_reg);
                    for &q in &d_p[1..] { b.x(q); }
                    b.cx(tmp, b_p[0]);
                    if use_nr_s {
                        div_rem_nr_inv_zero_q_with_pad(b, &b_p, &d_p, q_sl, Some(ok[1]), c0, h, base_p1_pool, p_reg, &free_pad);
                    } else {
                        div_rem_inv(b, &b_p, &d_p, q_sl, Some(ok[1]), c0, h, pool, p_reg);
                    }
                    add_const_1_pool(b, &b_p, Some(tmp), false, pool, p_reg);
                    let mut d_ctrls2 = Vec::with_capacity(b_step);
                    d_ctrls2.push(ok[1]);
                    for &q in &d_p[1..] { b.x(q); d_ctrls2.push(q); }
                    mcx_pool(b, &d_ctrls2, tmp, pool, p_reg);
                    for &q in &d_p[1..] { b.x(q); }
                } else {
                    if use_nr_s {
                        div_rem_nr_inv_zero_q_with_pad(b, &b_p, &d_p, q_sl, Some(ok[s]), c0, h, base_p1_pool, p_reg, &free_pad);
                    } else {
                        div_rem_inv(b, &b_p, &d_p, q_sl, Some(ok[s]), c0, h, pool, p_reg);
                    }
                }

                cswap_regs(b, ok[s], &u_reg, &v_reg);
                cswap_regs(b, ok[s], th_prev, th_cur);
                cswap_regs(b, ok[s], &b_p, &d_p);
                b.cx(ok[s], m_par_p);
            }
        };

        b.begin();
        run_p1(b, &p1_pool);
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
        for qh in q_hist_p1.iter().rev() { b.free_n(qh); }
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

        let run_p2 = |b: &mut B, lp: &[QubitId]| {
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

            // Step 0: e0 = dw // v (gated ok0; e1 + e2 are |0> so pool gets +3 clean wires!)
            let mut p2_e0 = lp.to_vec();
            p2_e0.extend_from_slice(&e1);
            p2_e0.push(e2);
            div_rem_nr(b, dw_reg, &v_reg, &e0, Some(ok0), c0, h, &p2_e0, p_reg);

            // Compute v1 = u - q0 * v in u_reg (q0 = 1 if ok1 ^ q0_2, q0 = 2 if q0_2)
            b.cx(q0_2, ok1);
            csub_fast(b, ok1, &u_reg, &v_reg, w, c0, h, &p2_e0, p_reg);
            b.cx(q0_2, ok1);
            csub_fast(b, q0_2, &u_reg[1..], &v_reg[..w - 1], w - 1, c0, h, &p2_e0, p_reg);

            // Step 1: e1 = dw // v1 (gated ok1; e2 is |0> so pool gets +1 clean wire -> >= 4!)
            let mut p2_e1 = lp.to_vec();
            p2_e1.push(e2);
            div_rem_nr(b, dw_reg, &u_reg, &e1, Some(ok1), c0, h, &p2_e1, p_reg);

            // Step 2 (case 7 only, ok2 == 1): v2 = v - v1 in v_reg, e2 = [dw >= v2] (1-bit!)
            csub_fast(b, ok2, &v_reg, &u_reg, w, c0, h, lp, p_reg);
            ge_probe_pool(b, dw_reg, &v_reg, e2, Some(ok2), c0, lp, p_reg);
        };

        b.begin();
        run_p2(b, pool);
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
    } else if b_step == 3 && m_lim == 4 {
        // Exact 37-state decoded B=3 Pass 2: ZERO u//v division, ZERO b_p/d_p/q_tmp/a_pl/b_pl -> -14 Q & -7..10k T/col!
        let dw_ext = b.alloc_n(w + guard);
        dw_prep(b, &dw_ext, false);
        let dw_reg = &dw_ext[guard..];

        let ok0 = b.alloc();
        let ok1 = b.alloc();
        let ok2 = b.alloc();
        let ok3 = b.alloc();
        let e0 = b.alloc_n(3);
        let e1 = b.alloc_n(3);
        let e2 = b.alloc_n(2);
        let e3 = b.alloc();
        let p2_extra = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, 256).max(2));
        let mut p2_pool = pool.to_vec();
        p2_pool.extend_from_slice(&p2_extra);
        let pool = &p2_pool;

        let inp: [QubitId; 7] = [
            a_col[0], a_col[1], a_col[2], c_col[0], c_col[1], c_col[2], m_par_col,
        ];
        let xor_esop = |b: &mut B, target: QubitId, terms: &[&[(usize, bool)]], lp: &[QubitId]| {
            for &lits in terms {
                if lits.is_empty() {
                    b.x(target);
                    continue;
                }
                let mut ctrls = Vec::with_capacity(lits.len());
                for &(idx, pol) in lits {
                    if !pol { b.x(inp[idx]); }
                    ctrls.push(inp[idx]);
                }
                mcx_pool(b, &ctrls, target, lp, p_reg);
                for &(idx, pol) in lits {
                    if !pol { b.x(inp[idx]); }
                }
            }
        };

        // Verified exact ESOP decoders across all 37 reachable B=3 states (0=a0..2=a2, 3=c0..5=c2, 6=mp):
        const T_OK3: &[&[(usize, bool)]] = &[
            &[(1, false), (2, true), (3, true), (4, true), (6, true)],
            &[(0, true), (1, true), (3, true), (4, false), (6, true)],
        ];
        const T_Q2_2: &[&[(usize, bool)]] = &[&[(0, true), (2, true), (3, true), (6, true)]];
        const T_Q0_0: &[&[(usize, bool)]] = &[
            &[(0, true), (6, true)],
            &[(0, false), (3, true), (6, false)],
            &[(0, true), (1, true), (6, false)],
            &[(2, true), (3, false), (6, false)],
            &[(0, false), (1, false), (4, true), (6, true)],
            &[(0, true), (1, true), (3, true), (4, false), (6, false)],
        ];
        const T_Q0_1: &[&[(usize, bool)]] = &[
            &[(1, true), (6, true)],
            &[(0, true), (1, true), (3, true), (4, false)],
            &[(1, false), (2, true), (3, true), (4, true), (6, false)],
        ];
        const T_Q0_2: &[&[(usize, bool)]] = &[
            &[(2, true), (6, true)],
            &[(1, false), (2, true), (3, true), (4, true), (6, true)],
        ];
        const T_Q1_0: &[&[(usize, bool)]] = &[
            &[(0, false), (3, true), (6, false)],
            &[(0, true), (1, true), (3, true), (4, false)],
            &[(0, true), (2, true), (3, true), (6, true)],
        ];
        const T_Q1_1: &[&[(usize, bool)]] = &[
            &[(0, true), (1, true), (6, false)],
            &[(2, true), (4, false), (6, false)],
            &[(0, false), (1, false), (4, true), (6, true)],
            &[(0, true), (2, true), (3, true), (6, false)],
            &[(0, true), (1, true), (3, true), (4, false), (6, false)],
        ];
        const T_Q1_2: &[&[(usize, bool)]] = &[
            &[(2, true), (6, false)],
            &[(1, false), (2, true), (3, true), (6, false)],
        ];
        const T_CA0_0: &[&[(usize, bool)]] = &[
            &[(6, true)],
            &[(0, false), (3, true), (6, false)],
            &[(0, true), (1, true), (3, true), (4, false)],
            &[(4, false), (5, false), (6, true)],
        ];
        const T_CA0_1: &[&[(usize, bool)]] = &[
            &[(0, true), (2, true), (3, true)],
            &[(0, true), (1, true), (6, false)],
            &[(0, true), (1, true), (3, true), (4, false)],
            &[(2, true), (4, false)],
            &[(0, false), (1, false), (2, true), (6, true)],
        ];
        const T_CB0_0: &[&[(usize, bool)]] = &[
            &[(0, true)],
            &[(3, true), (4, true), (6, true)],
            &[(1, true), (3, true), (4, false), (6, false)],
            &[(1, false), (3, true), (4, false), (5, true), (6, true)],
        ];
        const T_CB0_1: &[&[(usize, bool)]] = &[
            &[(1, true)],
            &[(3, false), (4, false), (6, true)],
            &[(3, true), (4, true), (5, false), (6, true)],
            &[(3, true), (4, true), (5, true), (6, false)],
            &[(1, true), (2, true)],
            &[(1, false), (2, false), (3, true), (4, true), (5, true)],
        ];
        const T_CB0_2: &[&[(usize, bool)]] = &[
            &[(1, false), (3, true), (5, true), (6, true)],
            &[(1, true), (4, true), (5, true), (6, false)],
            &[(2, true), (4, false)],
            &[(2, true), (3, false)],
            &[(3, false), (4, true), (5, true), (6, true)],
        ];
        const T_CB1_0: &[&[(usize, bool)]] = &[
            &[(5, true)],
            &[(1, false), (2, false), (5, true), (6, false)],
            &[(4, true), (5, false), (6, true)],
            &[(1, true), (5, false), (6, false)],
            &[(0, false), (1, false), (4, true), (6, true)],
            &[(0, false), (1, true), (4, false), (6, false)],
            &[(0, true), (1, true), (4, true), (6, false)],
            &[(0, true), (1, true), (3, true), (4, false), (6, true)],
        ];
        const T_CB1_1: &[&[(usize, bool)]] = &[
            &[(0, false), (2, false), (5, true), (6, false)],
            &[(1, false), (2, true), (3, true), (4, true), (6, true)],
            &[(0, true), (1, true), (4, true), (6, false)],
            &[(0, true), (1, true), (3, true), (4, false), (6, true)],
        ];

        let run_p2 = |b: &mut B, lp: &[QubitId]| {
            let mut p2_e0 = Vec::with_capacity(lp.len() + 6);
            p2_e0.extend_from_slice(lp);
            p2_e0.extend_from_slice(&e1);
            p2_e0.extend_from_slice(&e2);
            p2_e0.push(e3);
            let mut p2_e1 = Vec::with_capacity(lp.len() + 3);
            p2_e1.extend_from_slice(lp);
            p2_e1.extend_from_slice(&e2);
            p2_e1.push(e3);
            let mut p2_e2 = Vec::with_capacity(lp.len() + 1);
            p2_e2.extend_from_slice(lp);
            p2_e2.push(e3);

            // ok0 = [a_col != 0], ok1 = ok0 ^ (a0 & !a1 & !a2 & !mp), ok3 = T_OK3, ok2 = ok3 ^ (!mp & (a1 | a2))
            nz_probe_pool(b, a_col, ok0, None, &p2_e0, p_reg);
            b.cx(ok0, ok1);
            xor_esop(b, ok1, &[&[(0, true), (1, false), (2, false), (6, false)]], &p2_e0);
            xor_esop(b, ok3, T_OK3, &p2_e0);
            b.cx(ok3, ok2);
            b.x(m_par_col);
            b.cx(m_par_col, ok2);
            b.x(a_col[1]); b.x(a_col[2]);
            mcx_pool(b, &[m_par_col, a_col[1], a_col[2]], ok2, &p2_e0, p_reg);
            b.x(a_col[1]); b.x(a_col[2]);
            b.x(m_par_col);

            // Step 0: e0 = dw // v (gated ok0), then v1 = u - q0 * v in u_reg (reusing idle e1[0..3] for q0!)
            div_rem_nr(b, dw_reg, &v_reg, &e0, Some(ok0), c0, h, &p2_e0, p_reg);
            xor_esop(b, e1[0], T_Q0_0, &p2_e1);
            xor_esop(b, e1[1], T_Q0_1, &p2_e1);
            xor_esop(b, e1[2], T_Q0_2, &p2_e1);
            add_prod_signed(b, &u_reg, &v_reg, &e1, true, c0, h, &p2_e1, p_reg);
            xor_esop(b, e1[2], T_Q0_2, &p2_e1);
            xor_esop(b, e1[1], T_Q0_1, &p2_e1);
            xor_esop(b, e1[0], T_Q0_0, &p2_e1);

            // Step 1: e1 = dw // v1 (gated ok1), then v2 = v - q1 * v1 in v_reg (reusing idle [e2[0], e2[1], e3] for q1!)
            div_rem_nr(b, dw_reg, &u_reg, &e1, Some(ok1), c0, h, &p2_e1, p_reg);
            let q1_buf = [e2[0], e2[1], e3];
            xor_esop(b, q1_buf[0], T_Q1_0, lp);
            xor_esop(b, q1_buf[1], T_Q1_1, lp);
            xor_esop(b, q1_buf[2], T_Q1_2, lp);
            add_prod_signed(b, &v_reg, &u_reg, &q1_buf, true, c0, h, lp, p_reg);
            xor_esop(b, q1_buf[2], T_Q1_2, lp);
            xor_esop(b, q1_buf[1], T_Q1_1, lp);
            xor_esop(b, q1_buf[0], T_Q1_0, lp);

            // Step 2: e2 = dw // v2 (gated ok2), then v3 = v1 - q2 * v2 in u_reg (q2 in {1, 2} when ok3==1; reuse idle e3!)
            div_rem_nr(b, dw_reg, &v_reg, &e2, Some(ok2), c0, h, &p2_e2, p_reg);
            xor_esop(b, e3, T_Q2_2, lp);
            csub_fast(b, e3, &u_reg[1..], &v_reg[..w - 1], w - 1, c0, h, lp, p_reg);
            b.cx(e3, ok3);
            csub_fast(b, ok3, &u_reg, &v_reg, w, c0, h, lp, p_reg);
            b.cx(e3, ok3);
            xor_esop(b, e3, T_Q2_2, lp);

            // Step 3 (m==4 only, ok3 == 1): e3 = [dw >= v3] (1-bit!)
            ge_probe_pool(b, dw_reg, &u_reg, e3, Some(ok3), c0, lp, p_reg);
        };

        b.begin();
        run_p2(b, pool);
        let part2 = b.end();
        b.play(&part2, false);

        // Accumulate b_pl_col = (cA0 * e0 + (ok2 + q2_is_2) * e1 + ok3 * e2) mod 8
        cadd_fast(b, ok3, &b_pl_col, &e2, 3, c0, h, pool, p_reg);
        {
            let q2_2 = pool[0];
            let ca1_0 = pool[1];
            let p_rem = &pool[2..];
            xor_esop(b, q2_2, T_Q2_2, p_rem);
            b.cx(ok2, ca1_0);
            b.cx(q2_2, ca1_0);
            cadd_fast(b, ca1_0, &b_pl_col, &e1, 3, c0, h, p_rem, p_reg);
            cadd_fast(b, q2_2, &b_pl_col[1..3], &e1[..2], 2, c0, h, p_rem, p_reg);
            b.cx(q2_2, ca1_0);
            b.cx(ok2, ca1_0);
            xor_esop(b, q2_2, T_Q2_2, p_rem);
        }
        {
            let bit_q = pool[0];
            let p_rem = &pool[1..];
            for (k, terms) in [T_CA0_0, T_CA0_1, T_Q1_2].iter().enumerate() {
                xor_esop(b, bit_q, terms, p_rem);
                cadd_fast(b, bit_q, &b_pl_col[k..], &e0[..3 - k], 3 - k, c0, h, p_rem, p_reg);
                xor_esop(b, bit_q, terms, p_rem);
            }
        }

        // Accumulate a_pl_col = (cB0 * e0 + cB1 * e1 + e2 + e3) mod 8 (latest iterate; e2==0 when !ok2, e3==0 when !ok3!)
        add_uncontrolled_tail(b, false, &a_pl_col[..2], &e2, &a_pl_col[2..3], c0, h, pool, p_reg);
        add_const_1_pool(b, &a_pl_col, Some(e3), false, pool, p_reg);
        {
            let bit_q = pool[0];
            let p_rem = &pool[1..];
            for (k, terms) in [T_CB1_0, T_CB1_1].iter().enumerate() {
                xor_esop(b, bit_q, terms, p_rem);
                cadd_fast(b, bit_q, &a_pl_col[k..], &e1[..3 - k], 3 - k, c0, h, p_rem, p_reg);
                xor_esop(b, bit_q, terms, p_rem);
            }
            for (k, terms) in [T_CB0_0, T_CB0_1, T_CB0_2].iter().enumerate() {
                xor_esop(b, bit_q, terms, p_rem);
                cadd_fast(b, bit_q, &a_pl_col[k..], &e0[..3 - k], 3 - k, c0, h, p_rem, p_reg);
                xor_esop(b, bit_q, terms, p_rem);
            }
        }

        b.play(&part2, true);

        b.free_n(&p2_extra);
        b.free(e3);
        b.free_n(&e2);
        b.free_n(&e1);
        b.free_n(&e0);
        b.free(ok3);
        b.free(ok2);
        b.free(ok1);
        b.free(ok0);

        dw_prep(b, &dw_ext, true);
        b.free_n(&dw_ext);
    } else if b_step == 4 && m_lim == 6 {
        // Exact 145-state decoded B=4 Pass 2: ZERO u//v division, ZERO b_p/d_p/q_tmp/a_pl/b_pl, single ok_cur -> -23 Q & -8k+ T/col!
        let dw_ext = b.alloc_n(w + guard);
        dw_prep(b, &dw_ext, false);
        let dw_reg = &dw_ext[guard..];

        let ok_cur = b.alloc();
        let e0 = b.alloc_n(4);
        let e1 = b.alloc_n(4);
        let e2 = b.alloc_n(3);
        let e3 = b.alloc_n(3);
        let e4 = b.alloc_n(2);
        let e5 = b.alloc();
        let p2_extra = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, 256).max(2));
        let mut p2_pool = pool.to_vec();
        p2_pool.extend_from_slice(&p2_extra);
        let pool = &p2_pool;

        let inp: [QubitId; 9] = [
            a_col[0], a_col[1], a_col[2], a_col[3], c_col[0], c_col[1], c_col[2], c_col[3], m_par_col,
        ];
        let xor_esop = |b: &mut B, target: QubitId, terms: &[&[(usize, bool)]], lp: &[QubitId]| {
            for &lits in terms {
                if lits.is_empty() {
                    b.x(target);
                    continue;
                }
                let mut ctrls = Vec::with_capacity(lits.len());
                for &(idx, pol) in lits {
                    if !pol { b.x(inp[idx]); }
                    ctrls.push(inp[idx]);
                }
                mcx_pool(b, &ctrls, target, lp, p_reg);
                for &(idx, pol) in lits {
                    if !pol { b.x(inp[idx]); }
                }
            }
        };

        // Exhaustively verified exact ESOP decoders across all 145 reachable B=4 states (0..3=a, 4..7=c, 8=mp):
        const T_OK2: &[&[(usize, bool)]] = &[
            &[(8, false)],
            &[(3, true), (8, true)],
            &[(0, true), (2, true), (7, true), (8, true)],
            &[(1, false), (2, false), (3, false), (8, false)],
            &[(1, false), (3, true), (6, false), (8, true)],
            &[(1, true), (2, true), (7, false), (8, true)],
            &[(1, true), (3, false), (4, false), (8, true)],
            &[(2, true), (3, true), (5, false), (8, true)],
            &[(2, true), (4, true), (5, true), (8, true)],
            &[(0, true), (1, true), (5, true), (6, false), (8, true)],
            &[(1, true), (4, false), (5, false), (6, true), (8, true)],
            &[(3, true), (4, true), (5, true), (6, false), (8, true)],
            &[(0, true), (1, true), (4, true), (5, false), (7, false), (8, true)],
        ];
        const T_OK3: &[&[(usize, bool)]] = &[
            &[(2, true), (8, true)],
            &[(3, true), (8, true)],
            &[(2, true), (3, true), (5, false)],
            &[(3, true), (5, false), (6, false)],
            &[(0, false), (1, false), (3, true), (8, false)],
            &[(0, false), (2, true), (7, true), (8, true)],
            &[(1, false), (2, true), (4, false), (8, false)],
            &[(1, false), (2, true), (7, false), (8, true)],
            &[(1, true), (3, true), (6, false), (8, true)],
            &[(1, true), (4, false), (5, false), (8, true)],
            &[(2, true), (4, false), (6, true), (8, false)],
            &[(2, true), (4, true), (5, true), (8, true)],
            &[(3, true), (4, false), (6, false), (8, true)],
            &[(0, true), (1, true), (4, true), (5, true), (6, false)],
            &[(1, true), (3, false), (4, false), (6, true), (8, true)],
            &[(2, false), (3, true), (5, true), (6, true), (8, false)],
            &[(0, true), (1, true), (2, false), (4, true), (6, false), (8, false)],
            &[(0, true), (1, true), (4, true), (5, false), (7, false), (8, true)],
            &[(0, true), (1, false), (2, true), (4, true), (5, false), (6, true), (8, false)],
        ];
        const T_OK4: &[&[(usize, bool)]] = &[
            &[(1, false), (2, true), (4, false), (8, false)],
            &[(2, true), (4, false), (6, true), (8, false)],
            &[(0, false), (1, false), (2, false), (5, false), (6, true)],
            &[(0, false), (1, false), (2, false), (5, true), (8, false)],
            &[(2, false), (3, true), (5, true), (6, true), (8, false)],
            &[(0, true), (1, false), (2, true), (4, true), (5, false), (6, true), (8, false)],
            &[(0, true), (1, true), (2, true), (4, true), (5, true), (6, false), (8, false)],
        ];
        const T_OK5: &[&[(usize, bool)]] = &[
            &[(0, false), (1, false), (2, false), (5, false), (6, true), (8, true)],
        ];
        const T_Q0_0: &[&[(usize, bool)]] = &[
            &[],
            &[(0, false), (8, true)],
            &[(2, true), (3, true), (4, false)],
            &[(0, true), (1, false), (6, true), (8, false)],
            &[(0, true), (2, false), (7, true), (8, false)],
            &[(0, true), (4, true), (5, false), (8, false)],
            &[(1, false), (2, true), (4, false), (8, true)],
            &[(1, false), (4, false), (7, false), (8, false)],
            &[(2, true), (4, false), (6, true), (8, true)],
            &[(0, false), (1, false), (5, true), (6, true), (8, true)],
            &[(0, false), (2, false), (3, true), (5, false), (6, true)],
            &[(0, false), (2, true), (5, true), (6, false), (8, true)],
            &[(1, true), (2, false), (3, true), (6, true), (8, false)],
            &[(2, false), (4, false), (5, true), (6, false), (8, false)],
            &[(3, true), (4, false), (5, true), (6, true), (8, true)],
            &[(0, true), (1, false), (2, true), (4, true), (5, false), (6, true), (8, true)],
        ];
        const T_Q0_1: &[&[(usize, bool)]] = &[
            &[(1, true), (8, true)],
            &[(1, false), (4, false), (8, false)],
            &[(1, false), (5, true), (8, false)],
            &[(1, true), (2, false), (3, true)],
            &[(0, false), (3, true), (5, true), (6, false)],
            &[(0, true), (1, true), (2, false), (7, true)],
            &[(0, true), (1, true), (4, true), (5, false)],
            &[(1, false), (2, true), (4, false), (6, false)],
            &[(1, true), (4, false), (5, true), (6, false)],
            &[(0, false), (1, true), (2, true), (6, false), (8, true)],
            &[(0, false), (1, false), (2, false), (5, false), (6, true), (8, false)],
            &[(0, true), (1, false), (2, true), (5, true), (6, false), (8, false)],
            &[(0, true), (1, false), (2, true), (4, true), (5, false), (6, true), (8, true)],
        ];
        const T_Q0_2: &[&[(usize, bool)]] = &[
            &[(0, false), (2, true), (8, true)],
            &[(2, true), (4, false), (7, false)],
            &[(0, false), (1, true), (2, true), (6, false)],
            &[(0, true), (2, true), (5, true), (6, true)],
            &[(1, false), (2, true), (5, true), (8, true)],
            &[(1, false), (3, true), (4, false), (6, true)],
            &[(0, true), (1, false), (4, true), (5, false), (8, false)],
            &[(0, true), (2, true), (4, true), (6, true), (8, false)],
            &[(1, false), (2, false), (5, true), (6, true), (8, false)],
            &[(1, true), (2, true), (4, false), (5, false), (6, false), (8, true)],
        ];
        const T_Q0_3: &[&[(usize, bool)]] = &[
            &[(2, true), (3, true), (8, true)],
            &[(3, true), (6, false), (8, true)],
            &[(3, true), (4, false), (5, false), (8, true)],
            &[(1, false), (3, true), (4, true), (5, true), (8, true)],
            &[(0, false), (1, false), (2, false), (5, true), (6, true), (8, true)],
        ];
        const T_Q1_0: &[&[(usize, bool)]] = &[
            &[],
            &[(0, false), (8, true)],
            &[(0, true), (5, true), (8, false)],
            &[(1, false), (3, false), (4, false)],
            &[(2, true), (4, false), (7, true)],
            &[(4, false), (6, true), (8, false)],
            &[(0, false), (1, false), (2, false), (5, false)],
            &[(0, false), (2, false), (3, false), (7, true)],
            &[(0, false), (2, false), (6, false), (8, true)],
            &[(1, false), (2, false), (5, false), (8, false)],
            &[(1, true), (2, true), (4, false), (5, true), (8, false)],
            &[(2, false), (3, false), (4, true), (7, true), (8, false)],
        ];
        const T_Q1_1: &[&[(usize, bool)]] = &[
            &[(0, false), (1, false)],
            &[(1, true), (4, false)],
            &[(2, false), (4, false), (6, true)],
            &[(3, true), (6, false), (8, true)],
            &[(4, false), (6, true), (8, false)],
            &[(0, false), (1, false), (5, true), (8, false)],
            &[(0, true), (5, true), (6, true), (8, false)],
            &[(1, false), (4, false), (5, true), (8, true)],
            &[(2, false), (3, true), (5, false), (6, true)],
            &[(0, false), (1, true), (2, true), (6, false), (8, false)],
            &[(0, true), (1, false), (4, true), (6, false), (8, true)],
            &[(0, true), (1, true), (2, false), (5, false), (7, true)],
            &[(1, true), (2, true), (4, true), (6, false), (8, false)],
        ];
        const T_Q1_2: &[&[(usize, bool)]] = &[
            &[(1, true), (2, true), (6, true)],
            &[(2, true), (3, true), (4, false)],
            &[(3, true), (5, false), (6, false)],
            &[(0, false), (1, true), (2, true), (8, true)],
            &[(0, true), (1, false), (7, false), (8, false)],
            &[(1, true), (2, true), (4, false), (5, false)],
            &[(0, false), (2, false), (5, true), (6, true), (8, true)],
            &[(0, true), (1, false), (4, true), (5, true), (8, false)],
            &[(0, true), (1, true), (3, true), (4, true), (5, false), (8, false)],
            &[(0, true), (1, true), (2, true), (4, true), (5, false), (6, true), (8, false)],
        ];
        const T_Q1_3: &[&[(usize, bool)]] = &[
            &[(0, false), (2, true), (3, true)],
            &[(1, true), (3, true), (6, false)],
            &[(3, true), (4, false), (5, true)],
            &[(2, false), (3, true), (4, false), (6, true)],
        ];
        const T_Q2_0: &[&[(usize, bool)]] = &[
            &[],
            &[(1, true), (2, true), (4, false)],
            &[(3, true), (6, false), (8, true)],
            &[(4, false), (6, true), (8, true)],
            &[(0, true), (1, false), (2, false), (5, false)],
            &[(0, true), (5, true), (6, true), (8, true)],
        ];
        const T_Q2_1: &[&[(usize, bool)]] = &[
            &[(1, false), (4, false)],
            &[(1, true), (3, true)],
            &[(4, false), (6, false)],
            &[(0, true), (1, false), (5, true)],
            &[(0, true), (3, true), (5, false)],
            &[(1, true), (5, false), (6, false)],
            &[(1, true), (6, true), (8, false)],
            &[(3, true), (6, false), (8, true)],
        ];
        const T_Q2_2: &[&[(usize, bool)]] = &[
            &[(0, true), (3, true), (5, false)],
            &[(0, true), (1, false), (3, true), (4, true)],
        ];
        const T_Q3_0: &[&[(usize, bool)]] = &[
            &[],
            &[(2, false), (4, true), (5, true)],
        ];
        const T_Q3_1: &[&[(usize, bool)]] = &[
            &[(0, true), (2, false)],
            &[(1, false), (5, true)],
        ];
        const T_CA0_0: &[&[(usize, bool)]] = &[
            &[],
            &[(0, true), (8, false)],
            &[(1, true), (4, false)],
            &[(0, true), (2, true), (5, false)],
            &[(0, true), (1, true), (3, true), (5, false)],
            &[(0, true), (1, true), (5, false), (7, false)],
            &[(0, true), (1, true), (5, true), (6, false)],
            &[(1, false), (3, true), (4, false), (6, true)],
            &[(1, false), (2, true), (4, false), (6, true), (7, true)],
        ];
        const T_CA0_1: &[&[(usize, bool)]] = &[
            &[(0, false), (8, true)],
            &[(1, true), (8, true)],
            &[(3, true), (5, false)],
            &[(0, true), (1, true), (5, false)],
            &[(1, true), (4, false), (6, false)],
            &[(2, true), (4, false), (5, false)],
            &[(0, false), (1, false), (3, false), (5, false)],
            &[(0, true), (1, true), (4, true), (7, false)],
            &[(0, true), (2, true), (4, true), (6, true)],
            &[(2, false), (3, true), (4, false), (6, true)],
        ];
        const T_CA0_2: &[&[(usize, bool)]] = &[
            &[(0, true), (3, true), (4, true)],
            &[(1, true), (2, true), (8, false)],
            &[(0, false), (1, true), (2, true), (6, false)],
            &[(0, true), (1, true), (3, true), (5, true)],
            &[(1, false), (3, true), (6, false), (8, false)],
            &[(0, false), (2, false), (3, true), (6, true), (8, true)],
            &[(0, true), (1, false), (2, false), (3, true), (8, false)],
            &[(0, true), (1, true), (2, true), (4, true), (5, false)],
            &[(1, false), (2, true), (4, false), (5, true), (8, false)],
            &[(2, true), (3, false), (4, false), (5, true), (7, true)],
            &[(0, true), (1, false), (2, true), (5, true), (6, false), (8, false)],
            &[(0, true), (1, false), (2, true), (4, true), (5, false), (6, false), (8, true)],
        ];
        const T_CA0_3: &[&[(usize, bool)]] = &[
            &[(2, true), (3, true), (8, false)],
            &[(3, true), (4, false), (8, false)],
            &[(1, true), (3, true), (6, false), (8, false)],
            &[(0, true), (3, true), (5, true), (6, true), (8, false)],
        ];
        const T_CA1_0: &[&[(usize, bool)]] = &[
            &[(8, false)],
            &[(0, false), (2, true), (8, true)],
            &[(1, true), (4, false), (8, true)],
            &[(2, true), (5, false), (8, true)],
            &[(3, true), (6, true), (8, true)],
            &[(4, false), (6, false), (8, false)],
            &[(0, true), (1, false), (3, true), (5, false)],
            &[(0, true), (1, true), (5, true), (6, false)],
            &[(1, true), (2, true), (7, false), (8, true)],
            &[(2, true), (3, true), (4, true), (8, true)],
            &[(0, true), (1, true), (5, false), (7, false), (8, true)],
            &[(1, false), (2, false), (5, false), (6, true), (8, false)],
            &[(1, true), (3, true), (5, true), (6, true), (8, true)],
            &[(1, true), (4, false), (5, false), (6, false), (8, false)],
            &[(2, false), (3, true), (4, false), (5, true), (8, false)],
            &[(2, true), (4, false), (6, true), (7, true), (8, true)],
            &[(0, true), (1, true), (2, false), (4, true), (6, false), (8, false)],
            &[(0, true), (1, false), (2, true), (4, true), (5, false), (6, true), (8, false)],
        ];
        const T_CA1_1: &[&[(usize, bool)]] = &[
            &[(1, true), (2, true), (4, false)],
            &[(3, true), (4, true), (6, false)],
            &[(0, false), (1, false), (2, false), (5, false)],
            &[(0, true), (1, false), (6, false), (8, false)],
            &[(0, true), (2, true), (6, false), (8, false)],
            &[(1, true), (2, false), (3, true), (5, true)],
            &[(1, true), (2, true), (5, false), (6, false)],
            &[(2, true), (4, false), (5, false), (6, false)],
            &[(2, true), (4, false), (5, false), (8, true)],
            &[(0, false), (1, true), (3, true), (5, false), (8, true)],
            &[(0, true), (1, false), (3, true), (4, true), (8, true)],
            &[(0, true), (2, true), (4, true), (7, false), (8, true)],
            &[(2, false), (3, true), (4, false), (5, true), (8, false)],
            &[(0, true), (1, false), (2, true), (4, true), (5, false), (6, true), (8, false)],
        ];
        const T_CA1_2: &[&[(usize, bool)]] = &[
            &[(3, true), (4, false), (8, true)],
            &[(0, true), (1, true), (3, true), (8, true)],
            &[(0, true), (3, true), (5, true), (8, true)],
            &[(1, true), (3, true), (4, false), (5, true)],
        ];
        const T_CA2_0: &[&[(usize, bool)]] = &[
            &[(8, true)],
            &[(1, false), (3, false), (4, false), (8, false)],
            &[(2, true), (4, false), (6, true), (8, false)],
            &[(0, false), (1, false), (2, false), (5, false), (6, true)],
            &[(3, true), (4, false), (5, true), (6, true), (8, false)],
            &[(0, true), (1, false), (2, true), (4, true), (5, false), (6, true), (8, false)],
            &[(0, true), (1, true), (2, true), (4, true), (5, true), (6, false), (8, false)],
        ];
        const T_CA2_1: &[&[(usize, bool)]] = &[
            &[(0, false), (1, false), (5, false), (8, true)],
            &[(0, false), (3, true), (5, true), (6, false), (8, false)],
            &[(1, true), (2, false), (3, true), (5, true), (8, false)],
        ];
        // cB_0 == c_p identically for all m >= 1!
        const T_CB0_0: &[&[(usize, bool)]] = &[
            &[(0, false)],
            &[(8, false)],
            &[(4, false), (8, true)],
            &[(0, false), (5, true), (6, false)],
            &[(3, false), (4, true), (5, false)],
            &[(0, true), (2, false), (4, true), (5, false)],
            &[(1, false), (3, true), (5, false), (6, true)],
            &[(1, true), (4, true), (5, true), (6, false)],
            &[(0, false), (1, false), (2, true), (5, false), (6, true)],
            &[(0, true), (1, true), (4, true), (5, false), (7, false)],
        ];
        const T_CB0_1: &[&[(usize, bool)]] = &[
            &[(0, false), (5, true)],
            &[(0, false), (6, true)],
            &[(2, true), (7, false)],
            &[(3, true), (6, true)],
            &[(4, false), (8, true)],
            &[(5, true), (8, true)],
            &[(0, true), (1, true), (5, false), (7, true)],
            &[(1, false), (2, true), (4, false), (5, true)],
            &[(1, true), (2, false), (4, false), (6, true)],
            &[(1, true), (3, false), (4, false), (5, true)],
            &[(2, true), (4, true), (5, false), (6, false)],
            &[(0, true), (1, true), (2, false), (4, true), (5, false)],
        ];
        const T_CB0_2: &[&[(usize, bool)]] = &[
            &[(0, false), (1, false), (6, true)],
            &[(0, false), (1, false), (7, false)],
            &[(0, true), (5, false), (6, false)],
            &[(2, true), (4, false), (7, true)],
            &[(3, true), (4, true), (5, true)],
            &[(0, true), (3, true), (5, false), (8, true)],
            &[(1, false), (2, true), (4, false), (5, true)],
            &[(1, false), (4, true), (6, true), (8, true)],
            &[(1, true), (2, false), (4, true), (7, true)],
            &[(1, true), (3, true), (6, true), (8, true)],
            &[(1, true), (4, false), (6, false), (8, false)],
            &[(2, true), (3, true), (4, false), (8, false)],
            &[(0, false), (1, false), (3, false), (5, false), (8, false)],
            &[(0, false), (1, false), (5, false), (7, false), (8, true)],
            &[(0, true), (1, false), (5, false), (6, false), (8, false)],
            &[(1, true), (3, false), (5, true), (6, true), (8, false)],
            &[(4, false), (5, true), (6, true), (7, false), (8, true)],
            &[(0, true), (2, false), (4, true), (5, false), (6, false), (8, true)],
            &[(0, true), (1, true), (2, false), (3, false), (4, true), (5, false), (7, true), (8, false)],
            &[(1, false), (2, false), (3, false), (4, false), (5, true), (6, true), (7, true), (8, true)],
        ];
        const T_CB0_3: &[&[(usize, bool)]] = &[
            &[(3, true), (4, false)],
            &[(2, true), (5, false), (7, false)],
            &[(2, true), (7, true), (8, true)],
            &[(0, false), (3, true), (6, true), (8, true)],
            &[(0, true), (2, true), (5, true), (6, false)],
            &[(2, false), (3, true), (4, false), (8, true)],
            &[(2, true), (3, false), (5, false), (8, true)],
            &[(3, true), (5, false), (6, false), (8, false)],
            &[(0, true), (1, false), (3, true), (5, false), (8, true)],
            &[(0, true), (1, true), (2, true), (4, true), (6, true)],
            &[(1, false), (2, false), (3, false), (7, true), (8, true)],
            &[(1, true), (2, true), (4, false), (5, true), (8, false)],
            &[(1, true), (3, true), (4, true), (5, true), (8, false)],
            &[(2, true), (4, true), (5, false), (6, true), (8, false)],
            &[(1, false), (2, false), (4, false), (5, false), (6, false), (8, true)],
            &[(1, true), (3, false), (4, false), (5, true), (6, true), (8, true)],
            &[(0, false), (1, true), (2, false), (5, true), (6, true), (7, true), (8, false)],
            &[(0, true), (1, true), (2, false), (3, false), (4, true), (5, false), (7, true), (8, false)],
        ];
        const T_CB1_0: &[&[(usize, bool)]] = &[
            &[],
            &[(0, false), (1, true)],
            &[(0, false), (6, false)],
            &[(1, true), (4, true), (8, true)],
            &[(0, false), (1, true), (3, true), (5, false)],
            &[(0, false), (2, false), (6, false), (8, true)],
            &[(0, false), (5, true), (6, true), (8, true)],
            &[(1, false), (2, true), (6, false), (8, true)],
            &[(1, true), (2, true), (4, false), (6, true)],
            &[(1, true), (4, true), (5, true), (6, true)],
            &[(2, false), (5, false), (6, false), (8, false)],
            &[(2, true), (3, true), (4, false), (8, true)],
            &[(0, true), (1, false), (2, true), (5, true), (6, false)],
            &[(3, false), (4, false), (6, true), (7, true), (8, false)],
            &[(3, true), (4, false), (5, true), (6, true), (8, true)],
            &[(0, true), (2, false), (3, false), (4, true), (5, false), (7, true), (8, false)],
            &[(0, true), (1, true), (2, false), (3, false), (4, true), (5, false), (7, true), (8, true)],
        ];
        const T_CB1_1: &[&[(usize, bool)]] = &[
            &[(0, true), (2, true), (8, true)],
            &[(1, false), (3, false), (8, false)],
            &[(1, true), (3, true), (4, false)],
            &[(2, true), (7, false), (8, false)],
            &[(0, false), (1, false), (5, true), (8, true)],
            &[(0, true), (1, true), (4, true), (8, false)],
            &[(0, true), (2, false), (3, true), (6, true)],
            &[(1, true), (2, false), (4, false), (6, false)],
            &[(1, true), (2, true), (6, false), (8, true)],
            &[(2, true), (4, false), (5, true), (8, true)],
            &[(0, false), (1, true), (3, false), (6, true), (8, false)],
            &[(0, false), (2, true), (5, true), (6, false), (8, true)],
            &[(0, true), (3, false), (4, true), (5, false), (8, false)],
            &[(1, false), (2, false), (5, false), (6, true), (8, false)],
            &[(1, true), (4, false), (5, true), (6, false), (8, true)],
            &[(2, true), (3, false), (5, true), (7, true), (8, true)],
            &[(0, true), (1, true), (4, true), (5, false), (7, false), (8, true)],
            &[(1, false), (2, true), (4, false), (5, false), (6, true), (8, true)],
        ];
        const T_CB1_2: &[&[(usize, bool)]] = &[
            &[(3, true), (5, false)],
            &[(0, false), (1, false), (2, false), (5, true)],
            &[(1, false), (3, true), (4, true), (8, true)],
            &[(1, true), (4, false), (6, true), (7, true)],
            &[(2, false), (4, true), (7, true), (8, false)],
            &[(2, true), (3, true), (5, false), (8, false)],
            &[(0, true), (1, true), (2, false), (4, true), (6, false)],
            &[(2, true), (4, false), (5, false), (6, true), (8, true)],
            &[(3, true), (4, true), (5, true), (6, false), (8, false)],
            &[(0, false), (1, false), (2, false), (5, false), (6, true), (8, true)],
            &[(0, true), (1, true), (4, true), (5, false), (6, false), (8, true)],
            &[(0, false), (1, false), (2, true), (5, true), (6, true), (7, true), (8, true)],
            &[(0, true), (1, false), (2, true), (4, true), (5, false), (6, true), (8, false)],
        ];
        const T_CB2_0: &[&[(usize, bool)]] = &[
            &[],
            &[(4, false), (8, true)],
            &[(1, true), (2, true), (4, false)],
            &[(1, false), (2, true), (6, false), (8, true)],
            &[(2, true), (4, false), (6, false), (8, false)],
            &[(1, false), (2, true), (4, true), (5, false), (8, true)],
            &[(2, false), (3, true), (4, false), (5, true), (6, true)],
            &[(0, false), (1, false), (2, false), (5, false), (6, true), (8, false)],
            &[(0, true), (1, true), (2, true), (4, true), (5, true), (6, false), (8, false)],
        ];
        const T_CB2_1: &[&[(usize, bool)]] = &[
            &[(1, false), (2, false), (6, false)],
            &[(1, false), (4, false), (8, false)],
            &[(2, false), (6, false), (8, true)],
            &[(0, false), (1, false), (2, false), (5, false)],
            &[(1, false), (3, false), (7, true), (8, true)],
            &[(1, false), (5, false), (6, false), (8, true)],
            &[(2, true), (4, false), (6, true), (8, false)],
            &[(0, true), (2, false), (3, true), (5, true), (8, false)],
            &[(2, false), (3, true), (4, false), (5, true), (8, false)],
            &[(0, true), (1, false), (2, true), (4, true), (5, false), (6, true), (8, false)],
            &[(0, true), (1, true), (2, true), (4, true), (5, true), (6, false), (8, false)],
        ];
        const T_CB2_2: &[&[(usize, bool)]] = &[
            &[(1, true), (3, true), (4, false), (5, true)],
            &[(1, true), (2, false), (4, false), (5, true), (8, true)],
        ];
        const T_CB3_1: &[&[(usize, bool)]] = &[
            &[(0, false), (1, false), (5, false)],
            &[(4, true), (5, false), (8, false)],
        ];

        let run_p2 = |b: &mut B, lp: &[QubitId]| {
            let mut p2_e0 = Vec::with_capacity(lp.len() + 13);
            p2_e0.extend_from_slice(lp);
            p2_e0.extend_from_slice(&e1);
            p2_e0.extend_from_slice(&e2);
            p2_e0.extend_from_slice(&e3);
            p2_e0.extend_from_slice(&e4);
            p2_e0.push(e5);
            let mut p2_q0 = Vec::with_capacity(lp.len() + 10);
            p2_q0.extend_from_slice(lp);
            p2_q0.push(ok_cur);
            p2_q0.extend_from_slice(&e2);
            p2_q0.extend_from_slice(&e3);
            p2_q0.extend_from_slice(&e4);
            p2_q0.push(e5);
            let mut p2_e1 = Vec::with_capacity(lp.len() + 9);
            p2_e1.extend_from_slice(lp);
            p2_e1.extend_from_slice(&e2);
            p2_e1.extend_from_slice(&e3);
            p2_e1.extend_from_slice(&e4);
            p2_e1.push(e5);
            let mut p2_q1 = Vec::with_capacity(lp.len() + 6);
            p2_q1.extend_from_slice(lp);
            p2_q1.push(ok_cur);
            p2_q1.push(e3[1]);
            p2_q1.push(e3[2]);
            p2_q1.extend_from_slice(&e4);
            p2_q1.push(e5);
            let mut p2_e2 = Vec::with_capacity(lp.len() + 6);
            p2_e2.extend_from_slice(lp);
            p2_e2.extend_from_slice(&e3);
            p2_e2.extend_from_slice(&e4);
            p2_e2.push(e5);
            let mut p2_q2 = Vec::with_capacity(lp.len() + 4);
            p2_q2.extend_from_slice(lp);
            p2_q2.push(ok_cur);
            p2_q2.extend_from_slice(&e4);
            p2_q2.push(e5);
            let mut p2_e3 = Vec::with_capacity(lp.len() + 3);
            p2_e3.extend_from_slice(lp);
            p2_e3.extend_from_slice(&e4);
            p2_e3.push(e5);
            let mut p2_q3 = Vec::with_capacity(lp.len() + 2);
            p2_q3.extend_from_slice(lp);
            p2_q3.push(ok_cur);
            p2_q3.push(e5);
            let mut p2_e4 = Vec::with_capacity(lp.len() + 1);
            p2_e4.extend_from_slice(lp);
            p2_e4.push(e5);

            // Step 0: e0 = dw // v (gated ok0), then v1 = u - q0 * v (reusing idle e1[0..4]!)
            nz_probe_pool(b, a_col, ok_cur, None, &p2_e0, p_reg);
            div_rem_nr(b, dw_reg, &v_reg, &e0, Some(ok_cur), c0, h, &p2_e0, p_reg);
            nz_probe_pool(b, a_col, ok_cur, None, &p2_e0, p_reg);
            xor_esop(b, e1[0], T_Q0_0, &p2_q0);
            xor_esop(b, e1[1], T_Q0_1, &p2_q0);
            xor_esop(b, e1[2], T_Q0_2, &p2_q0);
            xor_esop(b, e1[3], T_Q0_3, &p2_q0);
            add_prod_signed(b, &u_reg, &v_reg, &e1, true, c0, h, &p2_q0, p_reg);
            xor_esop(b, e1[3], T_Q0_3, &p2_q0);
            xor_esop(b, e1[2], T_Q0_2, &p2_q0);
            xor_esop(b, e1[1], T_Q0_1, &p2_q0);
            xor_esop(b, e1[0], T_Q0_0, &p2_q0);

            // Step 1: e1 = dw // v1 (gated ok1), then v2 = v - q1 * v1 (reusing idle [e2[0..3], e3[0]]!)
            nz_probe_pool(b, a_col, ok_cur, None, &p2_e1, p_reg);
            xor_esop(b, ok_cur, &[&[(0, true), (1, false), (2, false), (3, false), (8, false)]], &p2_e1);
            div_rem_nr(b, dw_reg, &u_reg, &e1, Some(ok_cur), c0, h, &p2_e1, p_reg);
            xor_esop(b, ok_cur, &[&[(0, true), (1, false), (2, false), (3, false), (8, false)]], &p2_e1);
            nz_probe_pool(b, a_col, ok_cur, None, &p2_e1, p_reg);
            let q1_buf = [e2[0], e2[1], e2[2], e3[0]];
            xor_esop(b, q1_buf[0], T_Q1_0, &p2_q1);
            xor_esop(b, q1_buf[1], T_Q1_1, &p2_q1);
            xor_esop(b, q1_buf[2], T_Q1_2, &p2_q1);
            xor_esop(b, q1_buf[3], T_Q1_3, &p2_q1);
            add_prod_signed(b, &v_reg, &u_reg, &q1_buf, true, c0, h, &p2_q1, p_reg);
            xor_esop(b, q1_buf[3], T_Q1_3, &p2_q1);
            xor_esop(b, q1_buf[2], T_Q1_2, &p2_q1);
            xor_esop(b, q1_buf[1], T_Q1_1, &p2_q1);
            xor_esop(b, q1_buf[0], T_Q1_0, &p2_q1);

            // Step 2: e2 = dw // v2 (gated ok2), then v3 = v1 - q2 * v2 (reusing idle e3[0..3]!)
            xor_esop(b, ok_cur, T_OK2, &p2_e2);
            div_rem_nr(b, dw_reg, &v_reg, &e2, Some(ok_cur), c0, h, &p2_e2, p_reg);
            xor_esop(b, ok_cur, T_OK2, &p2_e2);
            xor_esop(b, e3[0], T_Q2_0, &p2_q2);
            xor_esop(b, e3[1], T_Q2_1, &p2_q2);
            xor_esop(b, e3[2], T_Q2_2, &p2_q2);
            add_prod_signed(b, &u_reg, &v_reg, &e3, true, c0, h, &p2_q2, p_reg);
            xor_esop(b, e3[2], T_Q2_2, &p2_q2);
            xor_esop(b, e3[1], T_Q2_1, &p2_q2);
            xor_esop(b, e3[0], T_Q2_0, &p2_q2);

            // Step 3: e3 = dw // v3 (gated ok3), then v4 = v2 - q3 * v3 (q3 in {1,2,3} when ok4==1; reuse idle e4[0..2]!)
            xor_esop(b, ok_cur, T_OK3, &p2_e3);
            div_rem_nr(b, dw_reg, &u_reg, &e3, Some(ok_cur), c0, h, &p2_e3, p_reg);
            xor_esop(b, ok_cur, T_OK3, &p2_e3);
            xor_esop(b, e4[0], T_Q3_0, &p2_q3);
            xor_esop(b, e4[1], T_Q3_1, &p2_q3);
            add_prod_signed(b, &v_reg, &u_reg, &e4, true, c0, h, &p2_q3, p_reg);
            xor_esop(b, e4[1], T_Q3_1, &p2_q3);
            xor_esop(b, e4[0], T_Q3_0, &p2_q3);

            // Step 4: e4 = dw // v4 (gated ok4), then v5 = v3 - v4 (since q4 == 1 whenever ok5 == 1!)
            xor_esop(b, ok_cur, T_OK4, &p2_e4);
            div_rem_nr(b, dw_reg, &v_reg, &e4, Some(ok_cur), c0, h, &p2_e4, p_reg);
            xor_esop(b, ok_cur, T_OK4, &p2_e4);
            xor_esop(b, ok_cur, T_OK5, &p2_e4);
            csub_fast(b, ok_cur, &u_reg, &v_reg, w, c0, h, &p2_e4, p_reg);

            // Step 5 (m==6 only, ok_cur == ok5): e5 = [dw >= v5] (1-bit!); leave ok_cur == ok5 for cA_4!
            ge_probe_pool(b, dw_reg, &u_reg, e5, Some(ok_cur), c0, lp, p_reg);
        };

        b.begin();
        run_p2(b, pool);
        let part2 = b.end();
        b.play(&part2, false);

        // Accumulate b_pl_col = (cA0*e0 + cA1*e1 + cA2*e2 + ok4*e3 + ok5*e4) mod 16
        cadd_fast(b, ok_cur, &b_pl_col, &e4, 4, c0, h, pool, p_reg);
        {
            let bit_q = pool[0];
            let p_rem = &pool[1..];
            xor_esop(b, bit_q, T_OK4, p_rem);
            cadd_fast(b, bit_q, &b_pl_col, &e3, 4, c0, h, p_rem, p_reg);
            xor_esop(b, bit_q, T_OK4, p_rem);

            for (k, terms) in [T_CA2_0, T_CA2_1].iter().enumerate() {
                xor_esop(b, bit_q, terms, p_rem);
                cadd_fast(b, bit_q, &b_pl_col[k..], &e2[..3.min(4 - k)], 4 - k, c0, h, p_rem, p_reg);
                xor_esop(b, bit_q, terms, p_rem);
            }
            for (k, terms) in [T_CA1_0, T_CA1_1, T_CA1_2].iter().enumerate() {
                xor_esop(b, bit_q, terms, p_rem);
                cadd_fast(b, bit_q, &b_pl_col[k..], &e1[..4 - k], 4 - k, c0, h, p_rem, p_reg);
                xor_esop(b, bit_q, terms, p_rem);
            }
            for (k, terms) in [T_CA0_0, T_CA0_1, T_CA0_2, T_CA0_3].iter().enumerate() {
                xor_esop(b, bit_q, terms, p_rem);
                cadd_fast(b, bit_q, &b_pl_col[k..], &e0[..4 - k], 4 - k, c0, h, p_rem, p_reg);
                xor_esop(b, bit_q, terms, p_rem);
            }
        }

        // Accumulate a_pl_col = (cB0*e0 + cB1*e1 + cB2*e2 + cB3*e3 + e4 + e5) mod 16
        add_const_1_pool(b, &a_pl_col, Some(e5), false, pool, p_reg);
        add_uncontrolled_tail(b, false, &a_pl_col[..2], &e4, &a_pl_col[2..4], c0, h, pool, p_reg);
        {
            let bit_q = pool[0];
            let p_rem = &pool[1..];
            // cB3 in {1, 2}: bit_q = [cB3 == 2], !bit_q = [cB3 == 1]
            xor_esop(b, bit_q, T_CB3_1, p_rem);
            cadd_fast(b, bit_q, &a_pl_col[1..], &e3[..3], 3, c0, h, p_rem, p_reg);
            b.x(bit_q);
            cadd_fast(b, bit_q, &a_pl_col, &e3, 4, c0, h, p_rem, p_reg);
            b.x(bit_q);
            xor_esop(b, bit_q, T_CB3_1, p_rem);

            for (k, terms) in [T_CB2_0, T_CB2_1, T_CB2_2].iter().enumerate() {
                xor_esop(b, bit_q, terms, p_rem);
                cadd_fast(b, bit_q, &a_pl_col[k..], &e2[..3.min(4 - k)], 4 - k, c0, h, p_rem, p_reg);
                xor_esop(b, bit_q, terms, p_rem);
            }
            for (k, terms) in [T_CB1_0, T_CB1_1, T_CB1_2].iter().enumerate() {
                xor_esop(b, bit_q, terms, p_rem);
                cadd_fast(b, bit_q, &a_pl_col[k..], &e1[..4 - k], 4 - k, c0, h, p_rem, p_reg);
                xor_esop(b, bit_q, terms, p_rem);
            }
            for (k, terms) in [T_CB0_0, T_CB0_1, T_CB0_2, T_CB0_3].iter().enumerate() {
                xor_esop(b, bit_q, terms, p_rem);
                cadd_fast(b, bit_q, &a_pl_col[k..], &e0[..4 - k], 4 - k, c0, h, p_rem, p_reg);
                xor_esop(b, bit_q, terms, p_rem);
            }
        }

        b.play(&part2, true);

        b.free_n(&p2_extra);
        b.free(e5);
        b.free_n(&e4);
        b.free_n(&e3);
        b.free_n(&e2);
        b.free_n(&e1);
        b.free_n(&e0);
        b.free(ok_cur);

        dw_prep(b, &dw_ext, true);
        b.free_n(&dw_ext);
    } else if borrow_q_p2 {
        // Zero-q_tmp, zero-tmp generic Pass 2 for B >= 5: borrows future e_hist/ok as q_sl (-B-1 Q!) + zero-div final step!
        let dw_ext = b.alloc_n(w + guard);
        dw_prep(b, &dw_ext, false);
        let dw_reg = &dw_ext[guard..];

        let b_p = b.alloc_n(b_step);
        let d_p = b.alloc_n(b_step);
        let a_pl = b.alloc_n(b_step);
        let b_pl = b.alloc_n(b_step);
        let ok = b.alloc_n(m_lim);
        let e_hist: Vec<Vec<QubitId>> = (0..m_lim).map(|s| b.alloc_n(fib_e_bits(b_step, s))).collect();

        let p2_extra = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, 256).max(1));
        let mut p2_pool = pool.to_vec();
        p2_pool.extend_from_slice(&p2_extra);

        let run_p2 = |b: &mut B, base_p2_pool: &[QubitId]| {
            b.cx(step0_ok, d_p[0]);

            for s in 0..m_lim {
                let qs_w = fib_e_bits(b_step, s);
                let mut fut_all: Vec<QubitId> = Vec::with_capacity(e_fib + m_lim);
                for future_e in &e_hist[s + 1..] {
                    fut_all.extend_from_slice(future_e);
                }
                fut_all.extend_from_slice(&ok[s + 1..]);

                let mut e_pool = Vec::with_capacity(base_p2_pool.len() + fut_all.len());
                e_pool.extend_from_slice(base_p2_pool);
                e_pool.extend_from_slice(&fut_all);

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
                mcx_pool(b, &eq_ctrls, ok[s], &e_pool, p_reg);
                for &q in &d_p { b.x(q); }
                for &q in &b_p { b.x(q); }
                for i in 0..b_step {
                    b.cx(a_col[i], b_p[i]);
                    b.cx(c_col[i], d_p[i]);
                }

                if s + 1 == m_lim {
                    // Final step (qs_w == 1): exact q_s == ok[s] -> ZERO u//v division, ZERO b_p/d_p update!
                    ge_probe_pool(b, &dw_reg, &v_reg, e_hist[s][0], Some(ok[s]), c0, &e_pool, p_reg);
                    cadd_fast(b, ok[s], &b_pl, &a_pl, b_step, c0, h, &e_pool, p_reg);
                    add_const_1_pool(b, &b_pl, Some(e_hist[s][0]), false, &e_pool, p_reg);
                    cswap_regs(b, ok[s], &a_pl, &b_pl);
                    continue;
                }

                // Borrow q_sl from fut_all[..qs_w]; lend e_hist[s] + fut_all[qs_w..] as u_pad during u//v & q_sl erase!
                let q_sl = &fut_all[..qs_w];
                let rem_fut = &fut_all[qs_w..];
                let mut u_pad: Vec<QubitId> = Vec::with_capacity(e_hist[s].len() + rem_fut.len());
                u_pad.extend_from_slice(&e_hist[s]);
                u_pad.extend_from_slice(rem_fut);
                let mut u_pool = Vec::with_capacity(base_p2_pool.len() + u_pad.len());
                u_pool.extend_from_slice(base_p2_pool);
                u_pool.extend_from_slice(&u_pad);

                div_rem_nr_with_pad(b, &u_reg, &v_reg, q_sl, Some(ok[s]), c0, h, base_p2_pool, p_reg, &u_pad);
                if s >= 1 {
                    add_prod_signed(b, &b_pl, &a_pl, q_sl, false, c0, h, &u_pool, p_reg);
                }

                // Update (b_p, d_p) and erase q_sl -> |0> BEFORE dividing dw // v!
                if s == 0 {
                    cswap_regs(b, ok[0], &b_p, q_sl);
                } else if s == 1 {
                    let tmp_s1 = rem_fut[0];
                    let mut pad_s1: Vec<QubitId> = Vec::with_capacity(e_hist[1].len() + rem_fut.len() - 1);
                    pad_s1.extend_from_slice(&e_hist[1]);
                    pad_s1.extend_from_slice(&rem_fut[1..]);
                    let mut pool_s1 = Vec::with_capacity(base_p2_pool.len() + pad_s1.len());
                    pool_s1.extend_from_slice(base_p2_pool);
                    pool_s1.extend_from_slice(&pad_s1);
                    let mut d_ctrls = Vec::with_capacity(b_step);
                    d_ctrls.push(ok[1]);
                    for &q in &d_p[1..] { b.x(q); d_ctrls.push(q); }
                    mcx_pool(b, &d_ctrls, tmp_s1, &pool_s1, p_reg);
                    for &q in &d_p[1..] { b.x(q); }
                    b.cx(tmp_s1, b_p[0]);
                    div_rem_nr_inv_zero_q_with_pad(b, &b_p, &d_p, q_sl, Some(ok[1]), c0, h, base_p2_pool, p_reg, &pad_s1);
                    add_const_1_pool(b, &b_p, Some(tmp_s1), false, &pool_s1, p_reg);
                    let mut d_ctrls2 = Vec::with_capacity(b_step);
                    d_ctrls2.push(ok[1]);
                    for &q in &d_p[1..] { b.x(q); d_ctrls2.push(q); }
                    mcx_pool(b, &d_ctrls2, tmp_s1, &pool_s1, p_reg);
                    for &q in &d_p[1..] { b.x(q); }
                } else {
                    div_rem_nr_inv_zero_q_with_pad(b, &b_p, &d_p, q_sl, Some(ok[s]), c0, h, base_p2_pool, p_reg, &u_pad);
                }

                // Now q_sl is back to |0> -> full fut_all available for dw // v!
                div_rem_nr_with_pad(b, &dw_reg, &v_reg, &e_hist[s], Some(ok[s]), c0, h, base_p2_pool, p_reg, &fut_all);
                let eh = &e_hist[s];
                if s == 0 {
                    for i in 0..eh.len() { b.cx(eh[i], b_pl[i]); }
                } else {
                    add_uncontrolled_tail(b, false, &b_pl[..eh.len()], eh, &b_pl[eh.len()..], c0, h, &e_pool, p_reg);
                }

                cswap_regs(b, ok[s], &u_reg, &v_reg);
                cswap_regs(b, ok[s], &b_p, &d_p);
                cswap_regs(b, ok[s], &a_pl, &b_pl);
            }
        };

        b.begin();
        run_p2(b, &p2_pool);
        let part2 = b.end();
        b.play(&part2, false);
        for i in 0..b_step {
            b.cx(a_pl[i], a_pl_col[i]);
            b.cx(b_pl[i], b_pl_col[i]);
        }
        b.play(&part2, true);

        b.free_n(&p2_extra);
        for eh in e_hist.iter().rev() { b.free_n(eh); }
        b.free_n(&ok);
        b.free_n(&b_pl);
        b.free_n(&a_pl);
        b.free_n(&d_p);
        b.free_n(&b_p);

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

        let p2_extra = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, 256).max(pf_min_qt));
        let mut p2_pool = pool.to_vec();
        p2_pool.extend_from_slice(&p2_extra);
        let base_p2_pool = &p2_pool;

        b.begin();
        b.cx(step0_ok, d_p[0]);

        for s in 0..m_lim {
            let qs_w = fib_e_bits(b_step, s);
            let q_sl = &q_tmp[..qs_w];
            let mut free_pad: Vec<QubitId> = Vec::with_capacity((b_step - qs_w) + e_fib + m_lim);
            free_pad.extend_from_slice(&q_tmp[qs_w..]);
            for future_e in &e_hist[s + 1..] {
                free_pad.extend_from_slice(future_e);
            }
            free_pad.extend_from_slice(&ok[s + 1..]);
            let mut s_pool = Vec::with_capacity(base_p2_pool.len() + free_pad.len());
            s_pool.extend_from_slice(base_p2_pool);
            s_pool.extend_from_slice(&free_pad);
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
            mcx_pool(b, &eq_ctrls, ok[s], pool, p_reg);
            for &q in &d_p { b.x(q); }
            for &q in &b_p { b.x(q); }
            for i in 0..b_step {
                b.cx(a_col[i], b_p[i]);
                b.cx(c_col[i], d_p[i]);
            }

            // Divide u // v and dw // v gated directly on ok[s] (no rejected steps to undo!)
            div_rem_nr_with_pad(b, &u_reg, &v_reg, q_sl, Some(ok[s]), c0, h, base_p2_pool, p_reg, &free_pad);
            if s + 1 == m_lim && e_hist[s].len() == 1 {
                ge_probe_pool(b, &dw_reg, &v_reg, e_hist[s][0], Some(ok[s]), c0, pool, p_reg);
            } else {
                div_rem_nr_with_pad(b, &dw_reg, &v_reg, &e_hist[s], Some(ok[s]), c0, h, base_p2_pool, p_reg, &free_pad);
            }

            let eh = &e_hist[s];
            if s == 0 {
                for i in 0..eh.len() { b.cx(eh[i], b_pl[i]); }
            } else {
                add_prod_signed(b, &b_pl, &a_pl, q_sl, false, c0, h, pool, p_reg);
                add_uncontrolled_tail(b, false, &b_pl[..eh.len()], eh, &b_pl[eh.len()..], c0, h, pool, p_reg);
            }

            // Update (b_p, d_p) and erase q_sl -> |0>
            if s == 0 {
                cswap_regs(b, ok[0], &b_p, q_sl);
            } else if s == 1 {
                let mut d_ctrls = Vec::with_capacity(b_step);
                d_ctrls.push(ok[1]);
                for &q in &d_p[1..] { b.x(q); d_ctrls.push(q); }
                mcx_pool(b, &d_ctrls, tmp, pool, p_reg);
                for &q in &d_p[1..] { b.x(q); }
                b.cx(tmp, b_p[0]);
                div_rem_nr_inv_zero_q_with_pad(b, &b_p, &d_p, q_sl, Some(ok[1]), c0, h, base_p2_pool, p_reg, &free_pad);
                add_const_1_pool(b, &b_p, Some(tmp), false, pool, p_reg);
                let mut d_ctrls2 = Vec::with_capacity(b_step);
                d_ctrls2.push(ok[1]);
                for &q in &d_p[1..] { b.x(q); d_ctrls2.push(q); }
                mcx_pool(b, &d_ctrls2, tmp, pool, p_reg);
                for &q in &d_p[1..] { b.x(q); }
            } else {
                div_rem_nr_inv_zero_q_with_pad(b, &b_p, &d_p, q_sl, Some(ok[s]), c0, h, base_p2_pool, p_reg, &free_pad);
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
    (a_pl_col, b_pl_col, false)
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
    c_p_col: Option<&[QubitId]>,
    m_par_col: QubitId,
    a_pl_col: &[QubitId],
    b_pl_col: &[QubitId],
    tie_mode: TieMode,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty_l: &[QubitId], // len >= ti + 5, disjoint from q_reg, y_reg, l_work, l_sign, pool, c0, h
) {
    stage5_reverse_euclid_uncompute_pl_inner(
        b, q_reg, y_reg, l_work, l_sign, sign_lane,
        tprev, ti, b_step, m_lim, a_col, c_col, c_p_col, m_par_col, a_pl_col, b_pl_col,
        tie_mode, false, c0, h, pool, dirty_l,
    );
}

fn stage5_reverse_euclid_uncompute_pl_inner(
    b: &mut B,
    q_reg: &[QubitId],
    y_reg: &[QubitId],
    l_work: &[QubitId],
    l_sign: QubitId,
    sign_lane: QubitId,
    tprev: usize,
    ti: usize,
    b_step: usize,
    m_lim: usize,
    a_col: &[QubitId],
    c_col: &[QubitId],
    c_p_col: Option<&[QubitId]>,
    m_par_col: QubitId,
    a_pl_col: &[QubitId],
    b_pl_col: &[QubitId],
    tie_mode: TieMode,
    l_already_twos_comp: bool,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty_l: &[QubitId],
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
    const FIB_S5: [usize; 18] = [0, 1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233, 377, 610, 987, 1597];
    let cap = lehmer_q_cap();
    let hist_sum: usize = (0..m_lim).map(|s| fib_e_bits(b_step, s)).sum();
    let last_e_is_1 = m_lim >= 3 && fib_e_bits(b_step, m_lim - 1) == 1;
    let mut s5_min_qh = 1usize;
    let mut s5_min_qt = 1usize;
    for s in 0..m_lim {
        let qs_w = fib_e_bits(b_step, s);
        let f_sh = (usize::BITS - 1 - FIB_S5[(s + 2).min(17)].leading_zeros()) as usize;
        let y_w_s = ti.saturating_sub(f_sh).max(tprev_cut).min(ti);
        let yz = ti - y_w_s;
        let future_e_qh: usize = (s + 1..m_lim).map(|k| fib_e_bits(b_step, k)).sum();
        let e_end_qt = if last_e_is_1 { m_lim - 1 } else { m_lim };
        let future_e_qt: usize = ((s + 1).min(e_end_qt)..e_end_qt).map(|k| fib_e_bits(b_step, k)).sum();
        let fut_ok = m_lim - 1 - s;
        if !(s + 1 == m_lim && qs_w == 1 && s >= 2) {
            s5_min_qh = s5_min_qh.max((qs_w + 1).saturating_sub(2 * future_e_qh + fut_ok + yz));
            s5_min_qt = s5_min_qt.max((qs_w + 1).saturating_sub((b_step - qs_w) + future_e_qt + fut_ok + yz));
        }
    }
    // Deleted a_rec + b_rec (-2*b_step Q!) + deleted m_par_s5 (-1 Q!) + alias_last_e (-1 Q when !use_q_hist)!
    let body_qh = 4 * b_step + m_lim + 2 * hist_sum + 2;
    let avail_qh = cap.saturating_sub(b.live as usize + body_qh) + pool.len();
    let use_q_hist = (b.live as usize + body_qh + s5_min_qh) <= cap && (avail_qh + 4 >= ti || b_step <= 2);
    let alias_last_e = !use_q_hist && last_e_is_1;
    let e_alloc_n = if alias_last_e { m_lim - 1 } else { m_lim };

    let ra = b.alloc_n(b_step);
    let rb = b.alloc_n(b_step);
    let rc = b.alloc_n(b_step);
    let rd = b.alloc_n(b_step);
    let s_cur_neg = b.alloc(); // s_cur_neg starts at (1 ^ sign_lane) and flips on every ok[s] => (s_cur_neg ^ sign_lane) == (1 ^ m_par_s5)! (-1 Q!)
    let ok = b.alloc_n(m_lim);
    let q_hist: Vec<Vec<QubitId>> = if use_q_hist {
        (0..m_lim).map(|s| b.alloc_n(fib_e_bits(b_step, s))).collect()
    } else {
        vec![]
    };
    let q_tmp = if use_q_hist { vec![] } else { b.alloc_n(b_step) };
    let mut e_hist: Vec<Vec<QubitId>> = (0..e_alloc_n).map(|s| b.alloc_n(fib_e_bits(b_step, s))).collect();
    if alias_last_e {
        // q_tmp is guaranteed |0> when entering final step s = m_lim - 1 (qs_w == 1, s >= 2) -> reuse q_tmp[0] as e_hist[m_lim-1][0] (-1 Q!)
        e_hist.push(vec![q_tmp[0]]);
    }
    let g_tmp = b.alloc(); // disjoint from q_ge (reused after forward pass -> -1 Q!)
    let q_ge = g_tmp;
    let s5_min = if use_q_hist { s5_min_qh } else { s5_min_qt };
    let s5_extra = b.alloc_n(extra_pool(b, cap, 0, 256).max(s5_min));
    let mut s5_pool = pool.to_vec();
    s5_pool.extend_from_slice(&s5_extra);
    let base_s5_pool = &s5_pool;

    let sub_q_with_tie = |b: &mut B, tp: &[QubitId]| match tie_mode {
        TieMode::ExactFromParity => {
            b.x(c0);
            b.cx(s_cur_neg, c0);
            add_uncontrolled_tail(b, true, &l_ext[..ti], q_reg, &l_ext[ti..], c0, h, tp, dirty_l);
            b.cx(s_cur_neg, c0);
            b.x(c0);
        }
        TieMode::ExternalParity(kp) => {
            b.cx(kp, c0);
            add_uncontrolled_tail(b, true, &l_ext[..ti], q_reg, &l_ext[ti..], c0, h, tp, dirty_l);
            b.cx(kp, c0);
        }
        TieMode::ExactFromLowProbe => {
            let kq = k_odd_q.unwrap();
            b.cx(kq, c0);
            add_uncontrolled_tail(b, true, &l_ext[..ti], q_reg, &l_ext[ti..], c0, h, tp, dirty_l);
            b.cx(kq, c0);
        }
        TieMode::Zero | TieMode::Step0LowProbeOnly | TieMode::Step0ExternalAndUncompute(_) => {
            add_uncontrolled_tail(b, true, &l_ext[..ti], q_reg, &l_ext[ti..], c0, h, tp, dirty_l);
        }
    };
    let neg_with_tie = |b: &mut B, tp: &[QubitId]| match tie_mode {
        TieMode::ExactFromParity => {
            for &q in &l_ext { b.x(q); }
            add_const_1_pool(b, &l_ext, Some(s_cur_neg), false, tp, dirty_l);
        }
        TieMode::ExternalParity(kp) => {
            for &q in &l_ext { b.x(q); }
            b.x(kp);
            add_const_1_pool(b, &l_ext, Some(kp), false, tp, dirty_l);
            b.x(kp);
        }
        TieMode::ExactFromLowProbe => {
            let kq = k_odd_q.unwrap();
            for &q in &l_ext { b.x(q); }
            b.x(kq);
            add_const_1_pool(b, &l_ext, Some(kq), false, tp, dirty_l);
            b.x(kq);
        }
        TieMode::Zero | TieMode::Step0LowProbeOnly | TieMode::Step0ExternalAndUncompute(_) => {
            neg_mod2k_pool(b, &l_ext, None, tp, dirty_l);
        }
    };

    let do_init = |b: &mut B, bp: &[QubitId]| {
        b.cx(sign_lane, s_cur_neg);
        b.x(s_cur_neg);
        if !l_already_twos_comp {
            neg_mod2k_pool(b, l_work, Some(l_sign), bp, dirty_l);
            neg_mod2k_pool(b, &l_ext, Some(s_cur_neg), bp, dirty_l);
        }
        add_uncontrolled_tail(b, false, &l_ext[..ti], y_reg, &l_ext[ti..], c0, h, bp, dirty_l);
        b.x(ra[0]);
        b.x(rd[0]);
    };

    let run_step = |b: &mut B, s: usize, erase_pl: bool, bp: &[QubitId]| {
        let qs_w = fib_e_bits(b_step, s);
        let q_sl: &[QubitId] = if use_q_hist { &q_hist[s] } else { &q_tmp[..qs_w] };
        let f_sh = (usize::BITS - 1 - FIB_S5[(s + 2).min(17)].leading_zeros()) as usize;
        let y_w_s = ti.saturating_sub(f_sh).max(tprev_cut).min(ti);
        let y_zeros = &y_reg[y_w_s..ti];
        let mut free_pad: Vec<QubitId> = Vec::with_capacity(2 * hist_sum + m_lim + y_zeros.len());
        if use_q_hist {
            for qh in &q_hist[s + 1..] { free_pad.extend_from_slice(qh); }
        } else {
            free_pad.extend_from_slice(&q_tmp[qs_w..]);
        }
        for future_e in &e_hist[(s + 1).min(e_alloc_n)..e_alloc_n] {
            free_pad.extend_from_slice(future_e);
        }
        free_pad.extend_from_slice(&ok[s + 1..]);
        free_pad.extend_from_slice(y_zeros);

        let mut u_pad: Vec<QubitId> = Vec::with_capacity(free_pad.len() + e_hist[s].len());
        u_pad.extend_from_slice(&free_pad);
        u_pad.extend_from_slice(&e_hist[s]);
        let mut u_pool = Vec::with_capacity(bp.len() + u_pad.len());
        u_pool.extend_from_slice(bp);
        u_pool.extend_from_slice(&u_pad);

        let mut s_pool = Vec::with_capacity(bp.len() + free_pad.len());
        s_pool.extend_from_slice(bp);
        s_pool.extend_from_slice(&free_pad);
        let pool = &s_pool;

        if tprev_cut < y_w_s {
            nz_probe_pool(b, &y_reg[tprev_cut..y_w_s], ok[s], None, &u_pool, dirty_l);
        }
        if s + 1 == m_lim && qs_w == 1 && s >= 2 {
            sub_q_with_tie(b, &u_pool);
            add_uncontrolled_tail(b, false, &l_ext[..y_w_s], &y_reg[..y_w_s], &l_ext[y_w_s..], c0, h, &u_pool, dirty_l);
            b.x(l_ext[ti + 2]);
            b.and_c(ok[s], l_ext[ti + 2], g_tmp);
            ge_probe_pool(b, &l_ext[..ti + 2], &y_reg[..y_w_s], e_hist[s][0], Some(g_tmp), c0, pool, dirty_l);
            b.and_u(ok[s], l_ext[ti + 2], g_tmp);
            b.x(l_ext[ti + 2]);
            if erase_pl {
                csub_fast(b, e_hist[s][0], a_pl_col, &ra, b_step, c0, h, pool, dirty_l);
                csub_fast(b, e_hist[s][0], b_pl_col, &rc, b_step, c0, h, pool, dirty_l);
            }
            cadd_fast(b, ok[s], &rb, &ra, b_step, c0, h, pool, dirty_l);
            cadd_fast(b, ok[s], &rd, &rc, b_step, c0, h, pool, dirty_l);
            cswap_regs(b, ok[s], &ra, &rb);
            cswap_regs(b, ok[s], &rc, &rd);
            b.cx(ok[s], s_cur_neg);
            if let Some(kq) = k_odd_q { b.cx(ok[s], kq); }
            if let TieMode::ExternalParity(kp) = tie_mode { b.cx(ok[s], kp); }
            return;
        }
        div_rem_nr_with_pad(b, q_reg, &y_reg[..y_w_s], q_sl, Some(ok[s]), c0, h, bp, dirty_l, &u_pad);

        // UNGATED Telescoped W = Z_s - t_{k-1} - tie_bit (tie_bit folded into c0 for 0 extra T!)
        sub_q_with_tie(b, &u_pool);

        b.x(l_ext[ti + 2]);
        b.and_c(ok[s], l_ext[ti + 2], g_tmp);
        div_rem_nr_with_pad(b, &l_ext[..ti + 2], &y_reg[..y_w_s], &e_hist[s], Some(g_tmp), c0, h, bp, dirty_l, &free_pad);
        b.and_u(ok[s], l_ext[ti + 2], g_tmp);
        b.x(l_ext[ti + 2]);

        // Advance Z_s -> Z_{s+1} = -(W + tie_bit - y_reg) = ~((W - y_reg)) + (1 - tie_bit) (0 extra T for tie!)
        if s + 1 < m_lim {
            add_uncontrolled_tail(b, true, &l_ext[..y_w_s], &y_reg[..y_w_s], &l_ext[y_w_s..], c0, h, pool, dirty_l);
            neg_with_tie(b, pool);
        }

        // Directly erase a_pl_col -= e_hist[s] * ra, b_pl_col -= e_hist[s] * rc ONCE on forward pass (0 a_rec/b_rec!)
        if erase_pl {
            if s == 0 {
                add_uncontrolled_tail(b, true, a_pl_col, &e_hist[0], &[], c0, h, pool, dirty_l);
            } else if s == 1 {
                add_prod_signed(b, a_pl_col, &ra, &e_hist[1], true, c0, h, pool, dirty_l);
                add_uncontrolled_tail(b, true, &b_pl_col[..e_hist[1].len()], &e_hist[1], &b_pl_col[e_hist[1].len()..], c0, h, pool, dirty_l);
            } else {
                add_prod_signed(b, a_pl_col, &ra, &e_hist[s], true, c0, h, pool, dirty_l);
                add_prod_signed(b, b_pl_col, &rc, &e_hist[s], true, c0, h, pool, dirty_l);
            }
        }

        cswap_regs(b, ok[s], &q_reg[..y_w_s], &y_reg[..y_w_s]);
        if use_q_hist {
            if s == 0 {
                for i in 0..q_sl.len().min(b_step) { b.cx(q_sl[i], rb[i]); }
            } else if s == 1 {
                add_prod_signed(b, &rb, &ra, q_sl, false, c0, h, pool, dirty_l);
                for i in 0..q_sl.len().min(b_step) { b.cx(q_sl[i], rd[i]); }
            } else {
                add_prod_signed(b, &rb, &ra, q_sl, false, c0, h, pool, dirty_l);
                add_prod_signed(b, &rd, &rc, q_sl, false, c0, h, pool, dirty_l);
            }
        } else if s == 0 {
            cswap_regs(b, ok[0], &rb, q_sl);
        } else if s == 1 {
            add_prod_signed(b, &rb, &ra, q_sl, false, c0, h, pool, dirty_l);
            cswap_regs(b, ok[1], &rd[..qs_w], q_sl);
        } else {
            add_prod_signed(b, &rd, &rc, q_sl, false, c0, h, pool, dirty_l);
            div_rem_nr_inv_zero_q_with_pad(b, &rb, &ra, q_sl, Some(ok[s]), c0, h, bp, dirty_l, &free_pad);
        }
        cswap_regs(b, ok[s], &ra, &rb);
        cswap_regs(b, ok[s], &rc, &rd);
        b.cx(ok[s], s_cur_neg);
        if let Some(kq) = k_odd_q { b.cx(ok[s], kq); }
        if let TieMode::ExternalParity(kp) = tie_mode { b.cx(ok[s], kp); }
    };

    // Forward pass (simultaneously zeroes a_pl_col & b_pl_col -> |0>!)
    // Keep Stage 5 pools strictly disjoint from output cols (a_col, c_col, c_p_col, m_par_col, a_pl_col, b_pl_col)
    // so any rare S1.0/S1.1 mismatch residual can never be silently reset by Hmr(and_u) into a cl=0 phase-only failure!
    b.begin();
    do_init(b, base_s5_pool);
    let init_rec = b.end();
    b.play(&init_rec, false);
    for s in 0..m_lim {
        run_step(b, s, true, base_s5_pool);
    }

    // Erase (a_col = rc, c_col = ra, c_p_col = rb, m_par_col = s_cur_neg ^ sign_lane) -> |0>!
    nz_probe_pool(b, &q_reg[tprev_cut..], q_ge, None, base_s5_pool, dirty_l);
    for i in 0..b_step {
        b.ccx(q_ge, rc[i], a_col[i]);
        b.ccx(q_ge, ra[i], c_col[i]);
    }
    if let Some(cp) = c_p_col {
        for i in 0..b_step {
            b.ccx(q_ge, rb[i], cp[i]);
        }
    }
    b.ccx(q_ge, s_cur_neg, m_par_col);
    b.ccx(q_ge, sign_lane, m_par_col);
    nz_probe_pool(b, &q_reg[tprev_cut..], q_ge, None, base_s5_pool, dirty_l);

    // Reverse pass (exact mirror of forward pass minus erase_pl, using strictly disjoint base_s5_pool!)
    for s in (0..m_lim).rev() {
        b.begin();
        run_step(b, s, false, base_s5_pool);
        let step_rec = b.end();
        b.play(&step_rec, true);
    }
    b.play(&init_rec, true);

    b.free_n(&s5_extra);
    b.free(g_tmp);
    for eh in e_hist[..e_alloc_n].iter().rev() { b.free_n(eh); }
    b.free_n(&q_tmp);
    for qh in q_hist.iter().rev() { b.free_n(qh); }
    b.free_n(&ok);
    b.free(s_cur_neg);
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
    let w0_base = pl_w0_stock(cs.tprev);
    let w0 = if lehmer_q_cap() >= 735 { w0_base.max(26) } else { w0_base };
    let lzt_hi = if lehmer_q_cap() >= 730 { 19usize } else { 17usize };
    h_col_pl_mode_cfg(
        b, ring, q_reg, p_reg, cs, sign_lane, extra_par, tie_mode,
        Step0Mode::TopSlice { w0 }, 40, 40, lzt_hi,
    );
}

pub fn h_col_pl_mode_cfg(
    b: &mut B,
    ring: &[QubitId],
    q_reg: &[QubitId],
    p_reg: &[QubitId],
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
    assert_eq!(p_reg.len(), 258);
    let (tprev, ti, b_step, w, q0_bits, m_lim, emax, tail) =
        (cs.tprev, cs.ti, cs.b_step, cs.w, cs.q0_bits, cs.m_lim, cs.emax, cs.tail);
    let a_len = 256 - tprev;
    let r_sl: Vec<QubitId> = ring[0..a_len].to_vec();
    let y_base: Vec<QubitId> = (0..tprev).map(|k| ring[255 - k]).collect();
    let q_sl: Vec<QubitId> = q_reg[0..ti].to_vec();
    let d_base: &[QubitId] = &p_reg[0..a_len];
    let l_sign = p_reg[257];

    let c0 = b.alloc();
    let h = b.alloc();

    let mut dirty_l: Vec<QubitId> = Vec::with_capacity(2 * a_len);
    dirty_l.extend_from_slice(&r_sl);
    dirty_l.extend_from_slice(d_base);

    let t0 = b.tof;
    let mut y_ovf = if tprev == 0 { b.alloc_n(b_step) } else { vec![] };
    // Under p_reg = 258: p_reg[256..=256-tprev] has (tprev+1) bits; l_pad needs (b_step+1) total.
    // For B >= 2: allocate bottom (b_step - 1) bits before Step 1.0 (total ti bits -> |L_j| < t_{j+1} < 2^{ti}),
    // deferring the top 2 sign/carry bits of l_pad until AFTER S1.1 (-2 Q at S1.1 peak!).
    // For B == 1: defer ALL 2 bits of l_pad until Step 4 (-2 Q at B=1 m_p/e_bit/map peak!).
    let mut l_pad = if b_step >= 2 { b.alloc_n(b_step - 1) } else { vec![] };

    // --- Stage 1.0: Step 0 on (r, t) + Step 0 (k = j) on (d, L) ---
    let step0_ok = match s0_mode {
        Step0Mode::BSearch { acc_w } => {
            assert!(b_step == 1 || b_step == 2, "BSearch PL requires b_step in 1..=2");
            assert!(tprev >= 1 && (tie_mode == TieMode::ExactFromParity || tie_mode == TieMode::Zero));
            let audit = lehmer_peak_audit();
            if audit { b.reset_local_peak(); }
            let (s0_ok, pl_done) = step0_bsearch_advance(
                b, &r_sl, &y_base, &q_sl, q0_bits, acc_w,
                Some((p_reg, &l_pad, sign_lane, tie_mode, &dirty_l)), c0, h, p_reg,
            );
            let pk_bs = if audit { b.reset_local_peak() } else { 0 };
            let cap = lehmer_q_cap();
            if !pl_done {
                let tpl0 = b.tof;
                let lzt_max_est = q0_bits.min(tprev.saturating_sub(1)).min(30);
                let mut dirty_d: Vec<QubitId> = Vec::with_capacity(tprev + ti + tprev + 3);
                dirty_d.extend_from_slice(&y_base);
                dirty_d.extend_from_slice(&q_sl);
                dirty_d.extend_from_slice(&p_reg[a_len..]);
                let d_extra = if dirty_d.len() < q0_bits + 4 { b.alloc_n(q0_bits + 4 - dirty_d.len()) } else { vec![] };
                dirty_d.extend_from_slice(&d_extra);
                let res_p1 = lzt_max_est + 2;
                let p_pl1 = b.alloc_n(extra_pool(b, cap, res_p1, 256));
                let e_j = step0_payload_div_d(
                    b, &r_sl, &y_base, p_reg, tprev, q0_bits, s0_ok, c0, h, &p_pl1, &dirty_d, &dirty_l,
                );
                let tpl1 = b.tof;
                b.free_n(&p_pl1);
                b.free_n(&d_extra);
                let l_pad_local = b.alloc_n(2);
                let mut l_pad_full = Vec::with_capacity(b_step + 1);
                l_pad_full.extend_from_slice(&l_pad);
                l_pad_full.extend_from_slice(&l_pad_local);
                let p_pl2 = b.alloc_n(extra_pool(b, cap, q0_bits + 2, 256));
                step0_payload_update_l_after_adv(
                    b, &y_base, &q_sl, p_reg, &l_pad_full, e_j,
                    tprev, ti, s0_ok, sign_lane, tie_mode, c0, h, &p_pl2, &dirty_l,
                );
                let tpl2 = b.tof;
                b.free_n(&p_pl2);
                b.free_n(&l_pad_local);
                if std::env::var("LEHMER_B1_PROF").is_ok() && (tprev == 100 || tprev == 127 || tprev == 126) {
                    eprintln!("  [B1_PROF PL BSearch t={tprev} B={b_step} after_adv] div_d={} | upd_l={}", tpl1 - tpl0, tpl2 - tpl1);
                }
            }
            if audit {
                let pk_pl = b.reset_local_peak();
                if pk_bs.max(pk_pl) as usize >= cap.saturating_sub(2) {
                    eprintln!("  [AUDIT PL S1.0 BSearch t={tprev}->{ti} B={b_step} q0={q0_bits} acc={acc_w}] bs={pk_bs} pl={pk_pl}");
                }
            }
            s0_ok
        }
        Step0Mode::TopSliceTucked { w0 } => {
            assert!(b_step == 1 || b_step == 2, "TopSliceTucked PL requires b_step in 1..=2");
            assert!(tprev >= q0_bits && (tie_mode == TieMode::ExactFromParity || tie_mode == TieMode::Zero));
            let cap = lehmer_q_cap();
            let audit = lehmer_peak_audit();
            if audit { b.reset_local_peak(); }
            let tt0 = b.tof;
            let q0 = step0_predict_q0_tucked_alloc_b(b, &r_sl, &y_base, &q_sl[..tprev], b_step, w0, q0_bits, c0, h, p_reg);
            let tt1 = b.tof;
            let pk_pred = if audit { b.reset_local_peak() } else { 0 };
            let s0_ok = b.alloc();
            {
                let p_ck = b.alloc_n(extra_pool(b, cap, 5, 256));
                check_t_next0_fits_inplace(b, &y_base, &q_sl[tprev..ti], &q_sl[..tprev], &q0, ti, s0_ok, c0, h, &p_ck, p_reg);
                b.free_n(&p_ck);
            }
            let tt2 = b.tof;
            // Execute step0_payload_advance BEFORE advancing (y_base, q_sl) whenever it fits -> eliminates 4x div_rem_nr!
            let lzt_max_est = q0_bits.min(tprev.saturating_sub(1)).min(30);
            let pl_done = if (b.live as usize + q0_bits.max(lzt_max_est) + 4) <= cap {
                let l_pad_local = b.alloc_n(2);
                let mut l_pad_full = Vec::with_capacity(b_step + 1);
                l_pad_full.extend_from_slice(&l_pad);
                l_pad_full.extend_from_slice(&l_pad_local);
                let mut dirty_d: Vec<QubitId> = Vec::with_capacity(tprev + tprev + tprev + 4);
                dirty_d.extend_from_slice(&y_base);
                dirty_d.extend_from_slice(&q_sl[..tprev]);
                dirty_d.extend_from_slice(&p_reg[a_len..]);
                let d_extra = if dirty_d.len() < q0_bits + 4 { b.alloc_n(q0_bits + 4 - dirty_d.len()) } else { vec![] };
                dirty_d.extend_from_slice(&d_extra);
                let p_pl = &q_sl[tprev..ti];
                step0_payload_advance(
                    b, &r_sl, &y_base, &q_sl[..tprev], p_reg, &l_pad_full,
                    tprev, ti, q0_bits, s0_ok, sign_lane, tie_mode, c0, h, p_pl, &dirty_d, &dirty_l,
                );
                b.free_n(&d_extra);
                b.free_n(&l_pad_local);
                true
            } else {
                false
            };
            let tt3 = b.tof;
            {
                let y_ovf_loc = b.alloc_n(b_step);
                let mut y_full: Vec<QubitId> = Vec::with_capacity(ti);
                y_full.extend_from_slice(&y_base);
                y_full.extend_from_slice(&y_ovf_loc);
                let adv_need = div_rem_nr_min_pad(ti, tprev, q0_bits, true);
                let p_adv = b.alloc_n(extra_pool(b, cap, 0, 256).max(1));
                if p_adv.len() >= adv_need {
                    div_rem_nr_inv(b, &y_full, &q_sl[..tprev], &q0, Some(s0_ok), c0, h, &p_adv, p_reg);
                } else {
                    div_rem_inv(b, &y_full, &q_sl[..tprev], &q0, Some(s0_ok), c0, h, &p_adv, p_reg);
                }
                cswap_regs(b, s0_ok, &y_full, &q_sl);
                b.free_n(&p_adv);
                b.free_n(&y_ovf_loc);
            }
            let tt4 = b.tof;
            let s0_ok = if b_step == 1 {
                b.cx(q_sl[tprev], s0_ok);
                b.free(s0_ok);
                b.x(q_sl[tprev]);
                step0_predict_q0_tucked_erase_b(b, &r_sl, &y_base, &q_sl[..tprev], 1, w0, q0, q_sl[tprev], c0, h, p_reg);
                b.x(q_sl[tprev]);
                let s = b.alloc();
                b.cx(q_sl[tprev], s);
                s
            } else {
                b.x(s0_ok);
                step0_predict_q0_tucked_erase_b(b, &r_sl, &y_base, &q_sl[..tprev], 2, w0, q0, s0_ok, c0, h, p_reg);
                b.x(s0_ok);
                s0_ok
            };
            let tt5 = b.tof;
            let pk_er = if audit { b.reset_local_peak() } else { 0 };
            if !pl_done {
                let mut dirty_d: Vec<QubitId> = Vec::with_capacity(tprev + ti + tprev + 3);
                dirty_d.extend_from_slice(&y_base);
                dirty_d.extend_from_slice(&q_sl);
                dirty_d.extend_from_slice(&p_reg[a_len..]);
                let d_extra = if dirty_d.len() < q0_bits + 4 { b.alloc_n(q0_bits + 4 - dirty_d.len()) } else { vec![] };
                dirty_d.extend_from_slice(&d_extra);
                let res_p1 = lzt_max_est + 2;
                let p_pl1 = b.alloc_n(extra_pool(b, cap, res_p1, 256));
                let e_j = step0_payload_div_d(
                    b, &r_sl, &y_base, p_reg, tprev, q0_bits, s0_ok, c0, h, &p_pl1, &dirty_d, &dirty_l,
                );
                b.free_n(&p_pl1);
                b.free_n(&d_extra);
                let l_pad_local = b.alloc_n(2);
                let mut l_pad_full = Vec::with_capacity(b_step + 1);
                l_pad_full.extend_from_slice(&l_pad);
                l_pad_full.extend_from_slice(&l_pad_local);
                let p_pl2 = b.alloc_n(extra_pool(b, cap, q0_bits + 2, 256));
                step0_payload_update_l_after_adv(
                    b, &y_base, &q_sl, p_reg, &l_pad_full, e_j,
                    tprev, ti, s0_ok, sign_lane, tie_mode, c0, h, &p_pl2, &dirty_l,
                );
                b.free_n(&p_pl2);
                b.free_n(&l_pad_local);
            }
            if std::env::var("LEHMER_B1_PROF").is_ok() && (tprev == 88 || tprev == 99 || tprev == 90) {
                eprintln!(
                    "  [B1_PROF PL TopSliceTucked t={tprev} B={b_step} pl_pre={}] alloc={} | chk={} | pl={} | adv={} | erase={}",
                    pl_done as u8, tt1 - tt0, tt2 - tt1, tt3 - tt2, tt4 - tt3, tt5 - tt4
                );
            }
            if audit {
                let pk_pl = b.reset_local_peak();
                if pk_pred.max(pk_er).max(pk_pl) as usize >= cap.saturating_sub(2) {
                    eprintln!("  [AUDIT PL S1.0 TopSliceTucked t={tprev}->{ti} B={b_step} w0={w0} q0={q0_bits}] pred={pk_pred} er={pk_er} pl={pk_pl}");
                }
            }
            s0_ok
        }
        Step0Mode::TopSlice { w0 } => {
            let s0_ok = b.alloc();
            step0_predict_and_advance_pl_ex(
                b, &r_sl, &y_base,
                if tprev == 0 { Some(&y_ovf) } else { None },
                &q_sl, p_reg,
                if b_step >= 2 { Some(&l_pad) } else { None },
                tprev, ti, w0, q0_bits, s0_ok, sign_lane, tie_mode, None, c0, h, &dirty_l,
            );
            s0_ok
        }
        Step0Mode::ExactMap { k_ex, emax_ex, tail: tail_ex } => {
            let s0_ok = b.alloc();
            step0_predict_and_advance_pl_ex(
                b, &r_sl, &y_base,
                if tprev == 0 { Some(&y_ovf) } else { None },
                &q_sl, p_reg,
                if b_step >= 2 { Some(&l_pad) } else { None },
                tprev, ti, 20, q0_bits, s0_ok, sign_lane, tie_mode, Some((k_ex, emax_ex, tail_ex)), c0, h, &dirty_l,
            );
            s0_ok
        }
    };
    let t1 = b.tof; let p1 = b.peak;

    // === ULTRA-LEAN B == 1 FAST PATH (ZERO Lehmer loop, ZERO Stage 5, DEFERRED l_pad_b1 -> -2 Q, ZERO d_sgn -> -1 Q!) ===
    if b_step == 1 {
        let cap = lehmer_q_cap();
        if tprev >= 1 { y_ovf = b.alloc_n(1); }
        let mut y_sl: Vec<QubitId> = Vec::with_capacity(ti);
        y_sl.extend_from_slice(&y_base);
        y_sl.extend_from_slice(&y_ovf);
        let mut dirty_d: Vec<QubitId> = Vec::with_capacity(2 * ti + tprev + 3);
        dirty_d.extend_from_slice(&y_sl);
        dirty_d.extend_from_slice(&q_sl);
        dirty_d.extend_from_slice(&p_reg[a_len..]);
        let m_p = b.alloc();
        let audit = lehmer_peak_audit();
        if audit { b.reset_local_peak(); }

        // Per-column adaptive acc_w / we / emax so ONLY tightest columns trim (exact peak <= cap!)
        let acc_w_col = b1_acc_w.min(cap.saturating_sub(525 + tprev)).max(16);
        let we_col = b1_we.min(cap.saturating_sub(525 + tprev)).max(16);
        let emax_col = if 526 + tprev + (if emax <= 15 { 4 } else { 5 }) + emax <= cap {
            emax
        } else {
            let e5 = cap.saturating_sub(531 + tprev);
            if e5 >= 16 { e5.min(emax) } else { cap.saturating_sub(530 + tprev).min(15).min(emax).max(12) }
        };
        let ez_w = if emax_col <= 15 { 4usize } else { 5usize };

        // 1. Compute m_p = step0_ok & [y_sl + q_sl < 2^{ti}] & [bit 257 of r_sl * (2*q_sl + y_sl) == 0]
        {
            let sum_ovf = b.alloc();
            let sum_fits = b.alloc();
            let acc_w = acc_w_col;
            let acc = b.alloc_n(acc_w);
            let p_b1 = b.alloc_n(extra_pool(b, cap, 0, 256));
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
            top_prod_acc_signed_zero_out(b, &acc, &r_sl, &y_ext, 258 - acc_w, false, c0, h, &p_b1, p_reg);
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
        //    Reuse idle y_ovf[0] (clean |0> before Step 3b when tprev >= 1) as extra clean pool wire!
        let e_bit = b.alloc();
        {
            let w_e = we_col;
            let u_ext = b.alloc_n(w_e + 1); // u_ext[w_e] is overflow bit >= 2^{256}
            let p_e = b.alloc_n(extra_pool(b, cap, 0, 256));
            let mut p_e_full: Vec<QubitId> = Vec::with_capacity(1 + p_e.len());
            if tprev >= 1 { p_e_full.push(y_ovf[0]); }
            p_e_full.extend_from_slice(&p_e);
            let mut dirty_e1: Vec<QubitId> = Vec::with_capacity(ti + tprev + 10);
            dirty_e1.extend_from_slice(&q_sl);
            dirty_e1.extend_from_slice(&p_reg[a_len..]);
            let mut dirty_e2: Vec<QubitId> = Vec::with_capacity(a_len + tprev + 10);
            dirty_e2.extend_from_slice(d_base);
            dirty_e2.extend_from_slice(&p_reg[a_len..]);

            b.begin();
            if tprev >= 1 {
                top_prod_acc_signed_zero_out(b, &u_ext, &y_base, d_base, 256 - w_e, false, c0, h, &p_e_full, &dirty_e1);
            } else {
                top_prod_acc_signed_zero_out(b, &u_ext, &y_sl, d_base, 256 - w_e, false, c0, h, &p_e, &dirty_e1);
            }
            top_prod_acc_signed(b, &u_ext, &r_sl, &q_sl, 256 - w_e, false, c0, h, &p_e_full, &dirty_e2);
            let e_rec = b.end();

            b.play(&e_rec, false);
            b.ccx(m_p, u_ext[w_e], e_bit);
            b.play(&e_rec, true);

            b.free_n(&p_e);
            b.free_n(&u_ext);
        }
        let pk_eb = if audit { b.reset_local_peak() } else { 0 };

        // 3a-3c. Payload d_base update mod 2^{a_len} (ZERO d_sgn needed -> -1 Q exact!) + direct t_j-preserving map_cp
        {
            let g_and = b.alloc();
            let mut map_dirty: Vec<QubitId> = p_reg.to_vec();
            if map_dirty.len() < a_len + ti.max(emax_col) + 2 && q_reg.len() > ti {
                map_dirty.extend_from_slice(&q_reg[ti..]);
            }
            let free_b1 = cap.saturating_sub(b.live as usize);
            if tprev >= 1 && should_use_map_cp_exact(a_len, ti, ti, emax_col, tail, free_b1, map_dirty.len()) {
                let z_pad = b.alloc_n(ti);
                let full_pool = b.alloc_n(extra_pool(b, cap, 0, 256).max(1));
                let mut pre_pool: Vec<QubitId> = Vec::with_capacity(full_pool.len() + z_pad.len());
                pre_pool.extend_from_slice(&full_pool);
                pre_pool.extend_from_slice(&z_pad);
                csub_fast(b, e_bit, d_base, &r_sl, a_len, c0, h, &pre_pool, &dirty_d);
                cadd_fast(b, m_p, &q_sl, &y_sl, ti, c0, h, &pre_pool, p_reg);
                b.x(m_p);
                map_cp_exact_g(b, &r_sl, &z_pad, &q_sl, &y_sl, &[], m_p, step0_ok, g_and, c0, h, &full_pool, &map_dirty);
                b.x(m_p);
                neg_mod2k_pool(b, &y_sl, Some(m_p), &pre_pool, p_reg);
                cadd_fast(b, m_p, &y_sl, &q_sl, ti, c0, h, &pre_pool, p_reg);
                cadd_fast(b, e_bit, d_base, &r_sl, a_len, c0, h, &pre_pool, &dirty_d);
                b.free_n(&full_pool);
                b.free_n(&z_pad);
            } else {
                let ez = b.alloc_n(ez_w);
                let tmp = b.alloc();
                let z_pad = b.alloc_n(emax_col);
                let full_pool = b.alloc_n(extra_pool(b, cap, 0, 256));
                let mut z_ext = Vec::with_capacity(a_len + emax_col);
                z_ext.extend_from_slice(&r_sl);
                z_ext.extend_from_slice(&z_pad);

                // 3a. Pre-subtract e_bit * r_j from d_base mod 2^{a_len}
                csub_fast(b, e_bit, d_base, &r_sl, a_len, c0, h, &full_pool, &dirty_d);

                // 3b. Direct t_j-preserving B=1 advance: q_sl <- t_{j+2} (y_sl stays t_j!), map_cp, then y_sl <- t_{j+1} = q_sl - y_sl!
                cadd_fast(b, m_p, &q_sl, &y_sl, ti, c0, h, &full_pool, p_reg);
                b.x(m_p); // m_par = !m_p (1 if m==1 -> r_{j+1}, 0 if m==2 -> r_{j+2}); c=&[] is literal 1!
                map_cp_fast_g(b, &z_ext, &q_sl, &y_sl, &[], m_p, step0_ok, emax_col, tail, &ez, tmp, g_and, c0, h, &full_pool, &map_dirty);
                b.x(m_p);
                neg_mod2k_pool(b, &y_sl, Some(m_p), &full_pool, p_reg);
                cadd_fast(b, m_p, &y_sl, &q_sl, ti, c0, h, &full_pool, p_reg);

                // 3c. Post-add e_bit * r_{j+2} to d_base mod 2^{a_len} -> exact d_{j+1} in [0, r_{j+1}) < 2^{a_len}!
                cadd_fast(b, e_bit, d_base, &r_sl, a_len, c0, h, &full_pool, &dirty_d);

                b.free_n(&full_pool);
                b.free_n(&z_pad);
                b.free(tmp);
                b.free_n(&ez);
            }
            b.free(g_and);
        }
        let pk_map = if audit { b.reset_local_peak() } else { 0 };

        // Update sign_lane ^= step0_ok (so sign_lane holds parity for step k = j + 1!)
        b.cx(step0_ok, sign_lane);
        if let TieMode::ExternalParity(kp) = tie_mode { b.cx(step0_ok, kp); }

        // 4. Exact 1-bit L update & e_bit erasure (allocate l_pad_b1(2) ONLY NOW, ~20 Q below peak!)
        {
            let l_pad_b1 = b.alloc_n(2);
            let g_and = b.alloc();
            let s4_pool = b.alloc_n(extra_pool(b, cap, 0, 256));
            let mut l_work_b1: Vec<QubitId> = Vec::with_capacity(ti + 2);
            for k in 0..(tprev + 1) { l_work_b1.push(p_reg[256 - k]); }
            l_work_b1.extend_from_slice(&l_pad_b1);
            let mut l_ext: Vec<QubitId> = Vec::with_capacity(ti + 3);
            l_ext.extend_from_slice(&l_work_b1);
            l_ext.push(l_sign);

            b.begin();
            // Ungated w1_prep (exact identity when m_p == 0 since e_bit == 0 & g_and == 0!)
            neg_mod2k_pool(b, &l_work_b1, Some(l_sign), &s4_pool, &dirty_l);
            neg_mod2k_pool(b, &l_ext, Some(sign_lane), &s4_pool, &dirty_l);

            // l_ext += 2 * y_sl - q_sl - tie_bit (tie_bit folded into c0 for 0 extra T!)
            match tie_mode {
                TieMode::ExactFromParity => {
                    b.x(c0);
                    b.cx(sign_lane, c0);
                    add_uncontrolled_tail(b, true, &l_ext[..ti], &q_sl, &l_ext[ti..], c0, h, &s4_pool, &dirty_l);
                    b.cx(sign_lane, c0);
                    b.x(c0);
                }
                TieMode::ExternalParity(kp) => {
                    b.x(c0);
                    b.cx(kp, c0);
                    add_uncontrolled_tail(b, true, &l_ext[..ti], &q_sl, &l_ext[ti..], c0, h, &s4_pool, &dirty_l);
                    b.cx(kp, c0);
                    b.x(c0);
                }
                _ => {
                    add_uncontrolled_tail(b, true, &l_ext[..ti], &q_sl, &l_ext[ti..], c0, h, &s4_pool, &dirty_l);
                }
            }
            add_uncontrolled_tail(b, false, &l_ext[1..1 + ti], &y_sl, &l_ext[1 + ti..], c0, h, &s4_pool, &dirty_l);
            let w1_prep = b.end();

            b.play(&w1_prep, false);
            cadd_fast(b, e_bit, &l_ext[..ti + 2], &y_sl, ti + 2, c0, h, &s4_pool, &dirty_l);
            // Uncompute e_bit = m_p & !l_ext[msb] & [l_ext[..ti+2] >= y_sl]!
            b.x(l_ext[ti + 2]);
            b.and_c(m_p, l_ext[ti + 2], g_and);
            ge_probe_pool(b, &l_ext[..ti + 2], &y_sl, e_bit, Some(g_and), c0, &s4_pool, &dirty_l);
            b.and_u(m_p, l_ext[ti + 2], g_and);
            b.x(l_ext[ti + 2]);
            b.play(&w1_prep, true);

            b.free_n(&s4_pool);
            b.free(g_and);
            b.free_n(&l_pad_b1);
        }

        // Final parity update
        b.cx(m_p, sign_lane);
        if let TieMode::ExternalParity(kp) = tie_mode { b.cx(m_p, kp); }
        if let Some(ep) = extra_par {
            b.cx(step0_ok, ep);
            b.cx(m_p, ep);
        }

        b.free(e_bit);

        // 5. ZERO-HISTORY UNCOMPUTE IN 2 CNOTs!
        b.cx(y_sl[tprev], m_p);
        b.cx(q_sl[tprev], step0_ok);
        b.free(m_p);
        b.free(step0_ok);

        if audit {
            let pk_s4 = b.reset_local_peak();
            if pk_mp.max(pk_eb).max(pk_map).max(pk_s4) as usize >= cap.saturating_sub(2) {
                eprintln!(
                    "  [AUDIT PL B=1 t={tprev}->{ti} aw={acc_w_col} we={we_col} em={emax_col}] mp={pk_mp} eb={pk_eb} map={pk_map} s4={pk_s4}"
                );
            }
        }
        if std::env::var("LEHMER_PROF").is_ok() {
            eprintln!("    [PL B=1 PROF tprev={}->{}] S1.0={}T(pk={}) | TOTAL={}T(pk={})", tprev, ti, t1 - t0, p1, b.tof - t0, b.peak);
        }

        b.swap(y_ovf[0], ring[255 - tprev]);
        b.free_n(&y_ovf);
        b.free(h);
        b.free(c0);
        return;
    }

    // l_work for B >= 2: [p_reg[256..=256-tprev], l_pad[0..b_step-1]], top 2 bits appended AFTER S1.1!
    let mut l_work: Vec<QubitId> = Vec::with_capacity(ti + 2);
    for k in 0..(tprev + 1) { l_work.push(p_reg[256 - k]); }
    l_work.extend_from_slice(&l_pad);

    let a_col = b.alloc_n(b_step);
    let c_col = b.alloc_n(b_step);
    let m_par_col = b.alloc();

    let audit = lehmer_peak_audit();
    if audit { b.reset_local_peak(); }
    // --- Stage 1.1: Read-only prediction of (a_col, c_col, [c_p_pre], m_par_col, A_col, B_col) ---
    let pre_cp = if b_step >= 5 {
        let cap = lehmer_q_cap();
        let b_len_s = tprev.max(1);
        let lzt_s = (if tprev < 64 { 22usize } else if tprev < 92 { 19usize } else { pl_lzt_hi })
            .min(b_len_s.saturating_sub(1));
        let e_fib_s: usize = (0..m_lim).map(|s| fib_e_bits(b_step, s)).sum();
        let y_ovf_s = if tprev == 0 { 0 } else { b_step };
        let body_qh = ((w + 2) + 7 * b_step + y_ovf_s + m_lim + 2 * e_fib_s + 7)
            .max((w + 2) + 2 * b_step + 11);
        let direct_uv = (w + lzt_s + 2) + (w + 2);
        let sep_uv = w + (w + 2);
        let live0 = b.live as usize;
        if (live0 + direct_uv + body_qh) <= cap {
            (live0 + direct_uv + body_qh + 3 * b_step) <= cap
        } else if b_step >= 4 && (live0 + w + (w + lzt_s + 2) + 11) <= cap && (live0 + sep_uv + body_qh) <= cap {
            (live0 + w + (w + lzt_s + 2) + 11 + b_step) <= cap && (live0 + sep_uv + body_qh + 3 * b_step) <= cap
        } else {
            false
        }
    } else {
        false
    };
    let c_p_pre = if pre_cp { b.alloc_n(b_step) } else { vec![] };
    let (a_pl_col, b_pl_col, cp_ready) = if b_step == 2 && m_lim == 3 && tprev >= 1 && env_usize("LEHMER_B2_EXACT_S11").unwrap_or(1) != 0 {
        let (apl, bpl) = substep11_b2_exact_pl(
            b, &r_sl, &y_base, &q_sl, d_base, p_reg, w, step0_ok, &a_col, &c_col, m_par_col, c0, h,
        );
        (apl, bpl, false)
    } else {
        substep11_predict_only_pl_cp_lzt(
            b, &r_sl, &y_base, if tprev == 0 { Some(&y_ovf) } else { None },
            &q_sl, d_base, p_reg,
            tprev, ti, b_step, w, m_lim, step0_ok,
            &a_col, &c_col, if pre_cp { Some(&c_p_pre) } else { None }, m_par_col, pl_lzt_hi, c0, h, &[],
        )
    };
    let t2 = b.tof; let p2 = b.peak;
    let lp_s11 = if audit { b.reset_local_peak() } else { 0 };

    // Defer remaining top 2 bits of l_pad until Step D (+2 Q in Step A & Step B map_cp!), and defer y_ovf until Step C!
    let y_short: &[QubitId] = if tprev == 0 { &y_ovf[0..1] } else { &y_base };
    let mut dirty_d: Vec<QubitId> = Vec::with_capacity(2 * ti + tprev + b_step + 3);
    dirty_d.extend_from_slice(&y_base);
    if tprev == 0 { dirty_d.extend_from_slice(&y_ovf); }
    dirty_d.extend_from_slice(&q_sl);
    dirty_d.extend_from_slice(&p_reg[a_len..]);
    dirty_d.extend_from_slice(&l_pad);

    // --- Stage 2-4: Direct t_j-Preserving Transport (ZERO qy_to_tj_fast_g forward/inverse, ZERO has_m2, 1.0-T/bit add_prod_signed!) ---
    let mut c_p_kept: Vec<QubitId> = vec![];
    let mut y_sl: Vec<QubitId> = Vec::with_capacity(ti);
    let s24_res = {
        let need_dd = (q0_bits + 4).max(36);
        let d_extra = if dirty_d.len() < need_dd { b.alloc_n(need_dd - dirty_d.len()) } else { vec![] };
        let mut dirty_d_s2 = dirty_d.clone();
        dirty_d_s2.extend_from_slice(&d_extra);
        let dirty_d = &dirty_d_s2;

        let ec_lim = b_step - 1;
        let mut d_mul_dirty: Vec<QubitId> = dirty_d.clone();
        d_mul_dirty.extend_from_slice(&r_sl);

        // Step A: q_sl <- c_col * t_{j+1} + c_p_out * t_j (= t_{jp} < 2^{ti}, exact NO-OP when step0_ok==0 or m==0!)
        // Skips compute_c_from_bd completely when S1.1 emitted c_p_pre AND Step B / Stage 5 stay saturated!
        {
            let cap = lehmer_q_cap();
            let c_p_out = if c_p_pre.is_empty() { b.alloc_n(b_step) } else { c_p_pre };
            let ac_hist: usize = (0..m_lim).map(|s| fib_e_bits(b_step, s)).sum();
            let ac_res_qh = 5 * b_step + m_lim + ac_hist + 9;
            let ac_res = if (b_step == 2 && m_lim == 3) || (b_step == 3 && m_lim == 4) || (b_step == 4 && m_lim == 6) {
                0
            } else if (b.live as usize + ac_res_qh) <= cap {
                ac_res_qh
            } else {
                7 * b_step + m_lim + 7
            };
            let free_b2_cp = cap.saturating_sub(b.live as usize + b_step + 1);
            let use_exact_b2 = should_use_map_cp_exact(a_len, ti, y_short.len(), emax, tail, free_b2_cp, p_reg.len());
            let map_sat_cp = if use_exact_b2 {
                free_b2_cp.saturating_sub(ti) >= ti.max(32 + b_step)
            } else {
                free_b2_cp.saturating_sub(emax + 6) >= ti + tail
            };
            let keep_cp = b_step >= 4
                && (b.live as usize + 4 * b_step + m_lim + 2 * ac_hist + 12 + if b_step == 4 { ti } else { 0 }) <= cap
                && map_sat_cp;
            if !cp_ready {
                b.cx(step0_ok, m_par_col); // m_par_col temporarily holds m_par_p = m_par_col ^ step0_ok!
                let p_ac = b.alloc_n(extra_pool(b, cap, ac_res, 64));
                compute_c_from_bd(b, &c_p_out, &a_col, &c_col, m_par_col, step0_ok, m_lim, c0, h, &p_ac, p_reg);
                b.free_n(&p_ac);
                b.cx(step0_ok, m_par_col);
            }
            {
                if (b.live as usize + b_step + 1) <= cap {
                    let q_pad = b.alloc_n(b_step);
                    let p_a = b.alloc_n(extra_pool(b, cap, 0, 256).max(1));
                    let mut q_ext: Vec<QubitId> = Vec::with_capacity(ti + b_step);
                    q_ext.extend_from_slice(&q_pad);
                    q_ext.extend_from_slice(&q_sl);
                    b.x(step0_ok);
                    b.cx(step0_ok, c_col[0]);
                    b.x(step0_ok);
                    mul_exact_inplace(b, &q_ext, &c_col, ti, c0, h, &p_a, p_reg);
                    swap_rotate_left(b, &q_ext, ti);
                    b.x(step0_ok);
                    b.cx(step0_ok, c_col[0]);
                    b.x(step0_ok);
                    let mut p_add: Vec<QubitId> = Vec::with_capacity(p_a.len() + q_pad.len());
                    p_add.extend_from_slice(&p_a);
                    p_add.extend_from_slice(&q_pad);
                    if tprev == 0 {
                        cadd_fast(b, y_ovf[0], &q_sl, &c_p_out, ti, c0, h, &p_add, p_reg);
                    } else {
                        add_prod_signed(b, &q_sl, &y_base, &c_p_out, false, c0, h, &p_add, p_reg);
                    }
                    b.free_n(&p_a);
                    b.free_n(&q_pad);
                } else {
                    let ez_a = b.alloc_n(4);
                    let tmp_a = b.alloc();
                    let g_and_a = b.alloc();
                    let p_a = b.alloc_n(extra_pool(b, cap, 0, 256));
                    b.begin();
                    v2_probe_pool(b, &c_col, &ez_a, ec_lim, Some(step0_ok), tmp_a, &p_a, &d_mul_dirty);
                    let pc_a = b.end();
                    b.play(&pc_a, false);
                    barrel_rot(b, &c_col, &ez_a, true);
                    barrel_rot(b, &q_sl, &ez_a, false);
                    mul_odd_small_exact(b, &q_sl, &c_col, None, g_and_a, c0, h, &p_a, p_reg);
                    barrel_rot(b, &c_col, &ez_a, false);
                    b.play(&pc_a, true);
                    if tprev == 0 {
                        cadd_fast(b, y_ovf[0], &q_sl, &c_p_out, ti, c0, h, &p_a, p_reg);
                    } else {
                        add_prod_signed(b, &q_sl, &y_base, &c_p_out, false, c0, h, &p_a, p_reg);
                    }
                    b.free_n(&p_a);
                    b.free(g_and_a);
                    b.free(tmp_a);
                    b.free_n(&ez_a);
                }
            }
            if !keep_cp {
                b.cx(step0_ok, m_par_col);
                let p_ac = b.alloc_n(extra_pool(b, cap, ac_res, 64));
                compute_c_from_bd(b, &c_p_out, &a_col, &c_col, m_par_col, step0_ok, m_lim, c0, h, &p_ac, p_reg);
                b.free_n(&p_ac);
                b.cx(step0_ok, m_par_col);
                b.free_n(&c_p_out);
            } else {
                c_p_kept = c_p_out;
            }
        }

        let g_and = b.alloc();

        // Update global parity
        b.cx(m_par_col, sign_lane);
        if let Some(ep) = extra_par { b.cx(m_par_col, ep); }
        if let TieMode::ExternalParity(kp) = tie_mode { b.cx(m_par_col, kp); }

        // Step B: Theorem 1 payload d transport + direct map_cp (exact-integer or 2-adic auto-selected!)
        {
            let cap = lehmer_q_cap();
            let d_pad = b.alloc_n(b_step);
            // Layout [d_pad, d_base]: mul_exact_inplace(B1) and div_exact_inplace(B3) work with ZERO swaps!
            let mut d_ext = Vec::with_capacity(a_len + b_step);
            d_ext.extend_from_slice(&d_pad);
            d_ext.extend_from_slice(d_base);

            // 1. Pre-transform d_ext <- c_col * d_j - A_col * r_j (1.0*a_len*B exact, ZERO v2_probe/barrel_rot!)
            {
                let p_d1 = b.alloc_n(extra_pool(b, cap, 0, 256).max(1));
                b.x(step0_ok);
                b.cx(step0_ok, c_col[0]);
                b.x(step0_ok);
                mul_exact_inplace(b, &d_ext, &c_col, a_len, c0, h, &p_d1, &d_mul_dirty);
                b.x(step0_ok);
                b.cx(step0_ok, c_col[0]);
                b.x(step0_ok);
                add_prod_signed(b, &d_ext, &r_sl, &a_pl_col, true, c0, h, &p_d1, &dirty_d);
                b.free_n(&p_d1);
            }

            // 2. ONE SINGLE map_cp directly with (q_sl = t_{jp}, y_short = t_j) — exact-integer when cheaper!
            {
                let mut map_dirty: Vec<QubitId> = Vec::with_capacity(p_reg.len() + 5 * b_step + 1);
                map_dirty.extend_from_slice(p_reg);
                map_dirty.extend_from_slice(&d_pad);
                map_dirty.extend_from_slice(&l_pad);
                map_dirty.extend_from_slice(&a_pl_col);
                map_dirty.extend_from_slice(&b_pl_col);
                map_dirty.extend_from_slice(&a_col);
                map_dirty.push(sign_lane);
                if map_dirty.len() < a_len + ti.max(emax) + 2 && q_reg.len() > ti {
                    map_dirty.extend_from_slice(&q_reg[ti..]);
                }
                let free_b2 = cap.saturating_sub(b.live as usize);
                if should_use_map_cp_exact(a_len, ti, y_short.len(), emax, tail, free_b2, map_dirty.len()) {
                    let z_pad = b.alloc_n(ti);
                    let p_map = b.alloc_n(extra_pool(b, cap, 0, 256).max(1));
                    map_cp_exact_g(b, &r_sl, &z_pad, &q_sl, y_short, &c_col, m_par_col, step0_ok, g_and, c0, h, &p_map, &map_dirty);
                    b.free_n(&p_map);
                    b.free_n(&z_pad);
                } else {
                    let emax_col = if (b.live as usize + (if emax <= 15 { 5 } else { 6 }) + emax) <= cap {
                        emax
                    } else {
                        let e5 = cap.saturating_sub(b.live as usize + 6);
                        if e5 >= 16 { e5.min(emax) } else { cap.saturating_sub(b.live as usize + 5).min(15).min(emax).max(12) }
                    };
                    let ez_w = if emax_col <= 15 { 4usize } else { 5usize };
                    let ez = b.alloc_n(ez_w);
                    let tmp = b.alloc();
                    let z_pad = b.alloc_n(emax_col);
                    let mut z_ext = Vec::with_capacity(a_len + emax_col);
                    z_ext.extend_from_slice(&r_sl);
                    z_ext.extend_from_slice(&z_pad);
                    let p_map = b.alloc_n(extra_pool(b, cap, 0, 256));
                    map_cp_fast_g(b, &z_ext, &q_sl, y_short, &c_col, m_par_col, step0_ok, emax_col, tail, &ez, tmp, g_and, c0, h, &p_map, &map_dirty);
                    b.free_n(&p_map);
                    b.free_n(&z_pad);
                    b.free(tmp);
                    b.free_n(&ez);
                }
            }
            b.free(g_and);

            // 3. Post-transform d_ext <- (d_ext + (A_col * a_col - B_col * c_col) * r_{jp}) / c_col = d_{jp}!
            //    Proven exact bound: -c_{m-1} <= A_col * a_col - B_col * c_col <= c_m < 2^B => kw = b_step!
            {
                let kw = b_step;
                let k_reg = b.alloc_n(kw + 1);
                let k_sgn = k_reg[kw];
                let p_d2 = b.alloc_n(extra_pool(b, cap, 0, 256));
                b.begin();
                add_prod_signed(b, &k_reg, &a_pl_col, &a_col, false, c0, h, &p_d2, &dirty_d);
                add_prod_signed(b, &k_reg, &b_pl_col, &c_col, true, c0, h, &p_d2, &dirty_d);
                neg_mod2k_pool(b, &k_reg[..kw], Some(k_sgn), &p_d2, &dirty_d);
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
                let p_d3 = b.alloc_n(extra_pool(b, cap, 0, 256).max(1));
                b.x(step0_ok);
                b.cx(step0_ok, c_col[0]);
                b.x(step0_ok);
                div_exact_inplace(b, &d_ext, &c_col, a_len, c0, h, &p_d3, &d_mul_dirty);
                b.x(step0_ok);
                b.cx(step0_ok, c_col[0]);
                b.x(step0_ok);
                b.free_n(&p_d3);
            }
            b.free_n(&d_pad);
        }

        // Allocate y_ovf NOW (at Step C) and build full ti-bit y_sl!
        if tprev >= 1 {
            y_ovf = b.alloc_n(b_step);
        }
        y_sl.extend_from_slice(&y_base);
        y_sl.extend_from_slice(&y_ovf);

        // Step C: Transform y_sl: t_j -> t_{jp-1} = ((-1)^{m_par_p} * t_j + a_col * t_{jp}) / c_col!
        {
            let y_pad = b.alloc_n(b_step);
            let mut y_ext = Vec::with_capacity(ti + b_step);
            y_ext.extend_from_slice(&y_sl);
            y_ext.extend_from_slice(&y_pad);
            let p_c = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, 256).max(1));

            b.cx(step0_ok, m_par_col);
            neg_mod2k_pool(b, &y_ext, Some(m_par_col), &p_c, p_reg);
            b.cx(step0_ok, m_par_col);

            add_prod_signed(b, &y_ext, &q_sl, &a_col, false, c0, h, &p_c, p_reg);

            b.x(step0_ok);
            b.cx(step0_ok, c_col[0]);
            b.x(step0_ok);
            div_exact_inplace(b, &y_ext, &c_col, ti, c0, h, &p_c, p_reg);
            swap_rotate_left(b, &y_ext, b_step);
            b.x(step0_ok);
            b.cx(step0_ok, c_col[0]);
            b.x(step0_ok);

            b.free_n(&p_c);
            b.free_n(&y_pad);
        }

        // Allocate remaining top 2 bits of l_pad NOW (at Step D, after Step A & Step B map_cp!)
        {
            let l_pad_hi = b.alloc_n((b_step + 1) - l_pad.len());
            l_pad.extend_from_slice(&l_pad_hi);
            l_work.extend_from_slice(&l_pad_hi);
        }
        b.free_n(&d_extra);

        // Uncompute step0_ok = [c_col != 0] BEFORE Step D + Stage 5 (+1 clean Q and keeps p_reg untouched during two's-comp l_ext!)
        {
            let p_nz = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, b_step));
            nz_probe_pool(b, &c_col, step0_ok, None, &p_nz, p_reg);
            b.free_n(&p_nz);
        }
        b.free(step0_ok);

        // Step D + Stage 5 fused l_prep: convert (l_work, l_sign) -> two's-complement M ONCE (with +43 extra clean pool Q!),
        // apply Step D update, run Stage 5 directly on two's-comp M, then play l_prep back ONCE (deletes 2x 130-bit neg_mod2k_pool/col!)
        let mut l_ext: Vec<QubitId> = Vec::with_capacity(ti + 3);
        l_ext.extend_from_slice(&l_work);
        l_ext.push(l_sign);
        {
            let p_l = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, 256));
            neg_mod2k_pool(b, &l_work, Some(l_sign), &p_l, &dirty_l);
            b.x(sign_lane);
            neg_mod2k_pool(b, &l_ext, Some(sign_lane), &p_l, &dirty_l);
            b.x(sign_lane);
            add_prod_signed(b, &l_ext, &y_sl, &a_pl_col, false, c0, h, &p_l, &dirty_l);
            add_prod_signed(b, &l_ext, &q_sl, &b_pl_col, true, c0, h, &p_l, &dirty_l);
            b.free_n(&p_l);
        }
        let t3_loc = b.tof;
        let p3_loc = b.peak;
        let lp_s24_loc = if audit { b.reset_local_peak() } else { 0 };

        // --- Stage 5: Exact reverse Euclid + L-only unwind directly on two's-comp M ---
        stage5_reverse_euclid_uncompute_pl_inner(
            b, &q_sl, &y_sl, &l_work, l_sign, sign_lane,
            tprev, ti, b_step, m_lim, &a_col, &c_col,
            if c_p_kept.is_empty() { None } else { Some(&c_p_kept) },
            m_par_col, &a_pl_col, &b_pl_col,
            tie_mode, true, c0, h, &[], &dirty_l,
        );
        {
            let p_l2 = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, 256));
            b.begin();
            neg_mod2k_pool(b, &l_work, Some(l_sign), &p_l2, &dirty_l);
            b.x(sign_lane);
            neg_mod2k_pool(b, &l_ext, Some(sign_lane), &p_l2, &dirty_l);
            b.x(sign_lane);
            let rec_back = b.end();
            b.play(&rec_back, true);
            b.free_n(&p_l2);
        }
        (t3_loc, p3_loc, lp_s24_loc)
    };
    let (t3, p3, lp_s24) = s24_res;
    let t4 = b.tof; let p4 = b.peak;
    let lp_s5 = if audit { b.reset_local_peak() } else { 0 };
    if audit && lp_s11.max(lp_s24).max(lp_s5) as usize >= lehmer_q_cap().saturating_sub(2) {
        eprintln!("  [AUDIT PL t={tprev}->{ti} B={b_step} w={w}] s11={lp_s11} s24={lp_s24} s5={lp_s5}");
    }

    if std::env::var("LEHMER_PROF").is_ok() {
        eprintln!(
            "    [PL PROF tprev={}->{} B={}] S1.0={}T(pk={}) | S1.1={}T(pk={}) | S2-4={}T(pk={}) | S5={}T(pk={})",
            tprev, ti, b_step, t1 - t0, p1, t2 - t1, p2, t3 - t2, p3, t4 - t3, p4
        );
    }

    b.free_n(&c_p_kept);

    b.free(m_par_col);
    b.free_n(&b_pl_col);
    b.free_n(&a_pl_col);
    b.free_n(&c_col);
    b.free_n(&a_col);

    // Move y_ovf[0..b_step] into ring[255 - tprev .. 256 - ti] (now |0> because r_{jp} < 2^{256 - ti}!)
    for k in 0..b_step {
        b.swap(y_ovf[k], ring[255 - tprev - k]);
    }

    // Move l_pad[m] (`0 <= m < b_step - 1`) into p_reg[255 - tprev - m] controlled on `tprev + 1 + m < bl(t_{jp})`!
    // For B == 2: single cswap_bit controlled on q_sl[ti - 1] (ZERO clz_probe!).
    // For B >= 3: thresholds are strictly `1..=n_move`, so `clz` only needs `lzt_max = n_move` (~6 T via clz_probe_pool!).
    let n_move = b_step.saturating_sub(1);
    if n_move == 1 {
        cswap_bit(b, q_sl[ti - 1], l_pad[0], p_reg[255 - tprev]);
    } else if n_move > 1 {
        let lzt_max = n_move.min(ti.saturating_sub(1));
        let lzt_new = b.alloc_n(4);
        let cmp = b.alloc();
        let ge_chain = b.alloc_n(4);
        let p_post_ex = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, lzt_max.saturating_sub(4)));
        let mut p_post = Vec::with_capacity(4 + p_post_ex.len());
        p_post.extend_from_slice(&ge_chain);
        p_post.extend_from_slice(&p_post_ex);

        b.begin();
        clz_probe_pool(b, &q_sl, &lzt_new, lzt_max, None, cmp, &p_post, &dirty_l);
        let clz_rec = b.end();
        b.play(&clz_rec, false);

        // tprev + 1 + m < ti - lzt_new  <=>  lzt_new < b_step - 1 - m  <=>  !(lzt_new >= b_step - 1 - m)
        for m in 0..n_move {
            let thresh = (b_step - 1 - m) as isize;
            ge_const(b, &lzt_new, thresh, cmp, &ge_chain);
            b.x(cmp); // cmp = [lzt_new < thresh]
            cswap_bit(b, cmp, l_pad[m], p_reg[255 - tprev - m]);
            b.x(cmp);
            ge_const(b, &lzt_new, thresh, cmp, &ge_chain);
        }

        b.play(&clz_rec, true);
        b.free_n(&p_post_ex);
        b.free_n(&ge_chain);
        b.free(cmp);
        b.free_n(&lzt_new);
    }

    b.free_n(&l_pad);
    b.free_n(&y_ovf);
    b.free(h);
    b.free(c0);
    LAST_PL_STAGE_PROF.with(|c| {
        c.set(PlStageProf {
            s10_t: t1 - t0,
            s11_t: t2 - t1,
            s24_t: t3 - t2,
            s5_t: t4 - t3,
            post_t: b.tof - t4,
            p1,
            p2,
            p3,
            p4,
            p_end: b.peak,
        });
    });
}

/// Shared midpoint `delta == 0` division + quotient erasure (`b_sw == 1` means `delta == 0`):
/// On entry: `[y_sl(128), y_hi(q0_bits)] = r_{j-1}`, `r_sl = r_j`, `q_sl = t_j`.
/// On exit:  `y_sl = r_{j+1}`, `r_sl = t_j`, `q_sl = r_j` (when `b_sw == 1`), and `y_hi` is FREED!
/// When `sw.split_l > 0`, runs 2-Stage Switch Erasure:
///   - Stage 1: `div_rem_inplace_range(L..q0)` -> LSB-to-MSB erase `q_hi` in-place -> FREE `q_hi` (`H` Q freed!)
///   - Stage 2: `div_rem_inplace_range(0..L)` -> `cswap` -> `map_cp_fast_one_g` + `div_rem_inplace` + `L` CNOTs!
fn switch_delta0_div_and_erase(
    b: &mut B,
    r_sl: &[QubitId],
    y_sl: &[QubitId],
    q_sl: &[QubitId],
    mut y_hi: Vec<QubitId>, // len == sw.q0_bits (consumed & freed!)
    b_sw: QubitId,          // 1 == delta == 0 (active!)
    sw: SwitchSpec,
    c0: QubitId,
    h: QubitId,
    dirty: &[QubitId],
    audit: bool,
) -> (u64, u64) {
    let (q0_bits, emax, tail) = (sw.q0_bits, sw.emax, sw.tail);
    let y_hi_len = sw.k_ex.unwrap_or(q0_bits + emax);
    let emax_eff = emax.min(y_hi_len).min(31);
    let ez_w = if emax_eff <= 15 { 4usize } else { 5usize };
    let cap = lehmer_q_cap();
    assert_eq!(y_hi.len(), q0_bits);

    if sw.split_l > 0 && sw.split_l < q0_bits {
        let split_l = sw.split_l;
        let h_bits = q0_bits - split_l;
        let aw_tot = sw.s1_aw.max(11);

        // Stage 1a: in-place restoring division of top h_bits (k = q0-1 down to split_l)
        // Leaves [y_sl, y_hi[0..split_l]] = r_mid = r_{j+1} + q_lo*r_j, and y_hi[split_l..q0] = q_hi!
        {
            let mut y_div = Vec::with_capacity(128 + q0_bits);
            y_div.extend_from_slice(y_sl);
            y_div.extend_from_slice(&y_hi);
            let p_sw = b.alloc_n(extra_pool(b, cap, 1, 256));
            div_rem_inplace_range(b, &y_div, r_sl, split_l, q0_bits, 0, Some(b_sw), c0, h, &p_sw, dirty);
            b.free_n(&p_sw);
        }
        let pk_a = if audit { b.reset_local_peak() } else { 0 };

        // Stage 1b: LSB-to-MSB in-place erasure of q_hi[0..h_bits] (= y_hi[split_l..q0_bits])!
        // At k == 0, reuse acc[0] as g_and with acc_k = &acc[1..] -> peak 648 + q0 + aw_tot (-1 Q exact!)
        {
            let mut r_mid_reg = Vec::with_capacity(128 + split_l);
            r_mid_reg.extend_from_slice(y_sl);
            r_mid_reg.extend_from_slice(&y_hi[..split_l]);
            let q_hi = &y_hi[split_l..q0_bits];

            let acc = b.alloc_n(aw_tot);
            let act_k = b.alloc();

            for k in 0..h_bits {
                let thresh = (split_l + k).saturating_sub(1);
                let lzw = if thresh > 15 { 5usize } else { 4usize };
                let lmax = (1usize << lzw) - 1;
                assert!(acc.len() >= 2 * lzw + 3, "Stage 1 acc too narrow for clz guard");

                // i. Compute act_k = b_sw & [clz(r_j) + clz(t_j) >= L + k - 1] using idle acc!
                let lz_r = &acc[0..lzw];
                let lz_t = &acc[lzw..2 * lzw];
                let sum_ovf = acc[2 * lzw];
                let sgn = acc[2 * lzw + 1];
                let cmp = acc[2 * lzw + 2];
                let lz_pool = &acc[2 * lzw + 3..];
                let mut lz_sum = Vec::with_capacity(lzw + 1);
                lz_sum.extend_from_slice(lz_r);
                lz_sum.push(sum_ovf);
                let mut lz_sgn = Vec::with_capacity(lzw + 2);
                lz_sgn.extend_from_slice(&lz_sum);
                lz_sgn.push(sgn);

                b.begin();
                clz_probe_pool(b, r_sl, lz_r, lmax, None, cmp, lz_pool, dirty);
                clz_probe_pool(b, q_sl, lz_t, lmax, None, cmp, lz_pool, dirty);
                add_uncontrolled_tail(b, false, &lz_sum[..lzw], lz_t, &lz_sum[lzw..], c0, h, lz_pool, dirty);
                if thresh > 0 {
                    add_const_u64(b, &lz_sgn, thresh as u64, None, true, dirty);
                }
                let guard_rec = b.end();

                b.play(&guard_rec, false);
                b.x(sgn);
                b.ccx(b_sw, sgn, act_k);
                b.x(sgn);
                b.play(&guard_rec, true);

                // ii. Compute acc_k = top(r_mid*t_j + (2^{L+k} - 2^{L-1} + sum_{m>k} q_hi[m]*2^{L+m})*r_j*t_j)
                //     NEVER reuse q_hi[0] as g_and (prevents Bug #1 phase leak if k==0 ever misses!): use acc[0] for all k!
                let g_and = acc[0];
                let acc_k = &acc[1..];
                let acc_w_k = acc_k.len() - 2;
                let s_shift_k = 256 - acc_w_k;
                let p_s1 = b.alloc_n(extra_pool(b, cap, 0, 256));

                b.begin();
                top_prod_acc_signed_zero_out(b, acc_k, &r_mid_reg, q_sl, s_shift_k, false, c0, h, &p_s1, dirty);
                if k == 0 {
                    // +2^L - 2^{L-1} == +2^{L-1}: ONE call instead of two (-1 top_prod_acc & halves truncation error!)
                    top_prod_acc_signed(b, acc_k, r_sl, q_sl, s_shift_k - (split_l - 1), false, c0, h, &p_s1, dirty);
                } else {
                    top_prod_acc_signed(b, acc_k, r_sl, q_sl, s_shift_k - (split_l + k), false, c0, h, &p_s1, dirty);
                    top_prod_acc_signed(b, acc_k, r_sl, q_sl, s_shift_k - (split_l - 1), true, c0, h, &p_s1, dirty);
                }
                for m in (k + 1)..h_bits {
                    top_prod_acc_gated(b, acc_k, q_hi[m], r_sl, q_sl, s_shift_k - (split_l + m), false, g_and, c0, h, &p_s1, dirty);
                    // +4 ULP bias compensation for unsigned top_prod_acc_gated truncation (~-5 ULPs -> ~0-mean!)
                    add_const_1_pool(b, &acc_k[2..], Some(q_hi[m]), false, &p_s1, dirty);
                }
                let s1_rec = b.end();

                b.play(&s1_rec, false);
                b.x(acc_k[acc_w_k]);
                b.x(acc_k[acc_w_k + 1]);
                b.and_c(acc_k[acc_w_k], acc_k[acc_w_k + 1], g_and);
                b.ccx(act_k, g_and, q_hi[k]);
                b.and_u(acc_k[acc_w_k], acc_k[acc_w_k + 1], g_and);
                b.x(acc_k[acc_w_k + 1]);
                b.x(acc_k[acc_w_k]);
                b.play(&s1_rec, true);

                b.free_n(&p_s1);

                // iii. Uncompute act_k -> |0>
                b.play(&guard_rec, false);
                b.x(sgn);
                b.ccx(b_sw, sgn, act_k);
                b.x(sgn);
                b.play(&guard_rec, true);
            }

            b.free(act_k);
            b.free_n(&acc);
        }

        // FREE q_hi (`h_bits` Q freed BEFORE Stage 2 allocates y_pad!!)
        let q_hi_freed = y_hi.split_off(split_l);
        b.free_n(&q_hi_freed);
        let pk_s1 = if audit { b.reset_local_peak() } else { 0 };

        // Stage 2: finish low split_l steps of div_rem_inplace -> y_sl = r_{j+1}, y_hi[0..split_l] = q_lo!
        {
            let mut r_mid_reg = Vec::with_capacity(128 + split_l);
            r_mid_reg.extend_from_slice(y_sl);
            r_mid_reg.extend_from_slice(&y_hi);
            let p_sw = b.alloc_n(extra_pool(b, cap, 1, 256));
            div_rem_inplace_range(b, &r_mid_reg, r_sl, 0, split_l, 0, Some(b_sw), c0, h, &p_sw, dirty);
            b.free_n(&p_sw);
        }
        cswap_regs(b, b_sw, r_sl, q_sl);

        // Erase q_lo (`split_l` bits) via map_cp_fast_one_g + div_rem_inplace + split_l CNOTs!
        {
            let y_pad = b.alloc_n(y_hi_len);
            let ez = b.alloc_n(ez_w);
            let tmp = b.alloc();
            let p_sw = b.alloc_n(extra_pool(b, cap, 0, 256));
            let mut y_ext = Vec::with_capacity(128 + y_hi_len);
            y_ext.extend_from_slice(y_sl);
            y_ext.extend_from_slice(&y_pad);

            b.begin();
            map_cp_fast_one_g(b, &y_ext, r_sl, q_sl, Some(b_sw), emax_eff, tail, &ez, tmp, None, c0, h, &p_sw, dirty);
            let mcp_rec = b.end();

            let mut div_pool = Vec::with_capacity(1 + p_sw.len());
            div_pool.push(tmp);
            div_pool.extend_from_slice(&p_sw);
            b.begin();
            div_rem_inplace_range(b, &y_ext, r_sl, 0, q0_bits, 0, Some(b_sw), c0, h, &div_pool, dirty);
            let div_rec = b.end();

            b.play(&mcp_rec, false);
            b.play(&div_rec, false);
            for m in 0..split_l {
                b.cx(y_pad[m], y_hi[m]);
            }
            b.play(&div_rec, true);
            b.play(&mcp_rec, true);

            b.free_n(&p_sw);
            b.free(tmp);
            b.free_n(&ez);
            b.free_n(&y_pad);
        }
        b.free_n(&y_hi);
        let pk_s2 = if audit { b.reset_local_peak() } else { 0 };
        return (pk_a.max(pk_s1), pk_s2);
    }

    // Standard single-stage combined-y_hi erasure (Q >= 690): radix-4 map_cp_fast_one_g + add_prod_signed + NR!
    let y_extra_n = y_hi_len.saturating_sub(q0_bits);
    let y_extra = b.alloc_n(y_extra_n);
    let q_sw = b.alloc_n(q0_bits);
    let mut y_div = Vec::with_capacity(128 + q0_bits);
    y_div.extend_from_slice(y_sl);
    y_div.extend_from_slice(&y_hi);
    {
        let p_sw = b.alloc_n(extra_pool(b, cap, 0, 256).max(if y_extra.is_empty() { 1 } else { 0 }));
        if y_extra.len() + p_sw.len() >= 1 {
            div_rem_nr_with_pad(b, &y_div, r_sl, &q_sw, Some(b_sw), c0, h, &p_sw, dirty, &y_extra);
        } else {
            let mut rpool = Vec::with_capacity(y_extra.len() + p_sw.len());
            rpool.extend_from_slice(&y_extra);
            rpool.extend_from_slice(&p_sw);
            div_rem_fixed(b, &y_div, r_sl, &q_sw, Some(b_sw), c0, h, &rpool, dirty);
        }
        b.free_n(&p_sw);
    }
    let pk_a = if audit { b.reset_local_peak() } else { 0 };
    cswap_regs(b, b_sw, r_sl, q_sl);
    // Fast v8b q_sw erasure: y_hi & y_extra are unconditionally |0> after div_rem_nr -> free & run step0_predict_q0 when w_sw >= 28!
    let free_after_y = cap.saturating_sub((b.live as usize).saturating_sub(y_hi.len() + y_extra.len()));
    let w_sw = ((free_after_y.saturating_sub(15)) / 2).saturating_sub(2).min(36);
    if w_sw >= 28 {
        b.free_n(&y_extra);
        b.free_n(&y_hi);
        let p_sw = b.alloc_n(extra_pool(b, cap, 2 * (w_sw + 2) + 11, 256).max(2));
        step0_predict_q0(b, r_sl, y_sl, q_sl, w_sw, &q_sw, Some(b_sw), true, c0, h, &p_sw, dirty);
        b.free_n(&p_sw);
        b.free_n(&q_sw);
    } else {
        {
            let ez = b.alloc_n(ez_w);
            let tmp = b.alloc();
            let p_sw = b.alloc_n(extra_pool(b, cap, 0, 256));
            let mut y_ext = Vec::with_capacity(128 + y_hi_len);
            y_ext.extend_from_slice(&y_div);
            y_ext.extend_from_slice(&y_extra);

            b.begin();
            map_cp_fast_one_g(b, &y_ext, r_sl, q_sl, Some(b_sw), emax_eff, tail, &ez, tmp, None, c0, h, &p_sw, dirty);
            let mcp_rec = b.end();

            b.play(&mcp_rec, false);
            // NEVER lend y_extra into sub_pool or div_rem_nr pad (Bug #2: when v_2 > emax, map_cp leaves y_extra dirty & Hmr leaks phase!)
            add_prod_signed(b, &y_div, r_sl, &q_sw, true, c0, h, &p_sw, dirty);
            if !p_sw.is_empty() {
                div_rem_nr_inv_zero_q_with_pad(b, &y_div, r_sl, &q_sw, Some(b_sw), c0, h, &p_sw, dirty, &[]);
            } else {
                let rpool = [tmp];
                div_rem_inv(b, &y_div, r_sl, &q_sw, Some(b_sw), c0, h, &rpool, dirty);
            }
            b.play(&mcp_rec, true);

            b.free_n(&p_sw);
            b.free(tmp);
            b.free_n(&ez);
        }
        b.free_n(&q_sw);
        b.free_n(&y_extra);
        b.free_n(&y_hi);
    }
    let pk_b = if audit { b.reset_local_peak() } else { 0 };
    (pk_a, pk_b)
}

/// Exact midpoint involution `SWITCH_pl` at `t_j < 2^{128} <= t_{j+1}` with known `s_y_in = (N - 2) & 1`:
///   - Entry: `ring[0..128] = r_j`, `ring[255..128] = t_{j-1}`, `q_reg[0..128] = t_j`,
///            `p_reg[0..258]` holds `(d_{j-1}, L_{j-1})`, `sign_lane = (j - 1) & 1`.
///   - Exit:  `ring[0..128] = ry[ky]`, `ring[255..128] = ty[ky-1]`, `q_reg[0..128] = ty[ky]`,
///            `p_reg[0..258]` holds exact canonical `(d_{ky-1}^y, L_{ky-1}^y)` for `(s_mid * lam) % p`,
///            `sign_lane = (ky - 1) & 1`, `m_bit_out ^= (j - 1 + delta) & 1` (`[s_mid == -1]`)!
pub fn switch_midpoint_pl(
    b: &mut B,
    ring: &[QubitId],
    q_reg: &[QubitId],
    p_reg: &[QubitId],
    sign_lane: QubitId,
    s_y_in: Option<QubitId>,
    m_bit_out: Option<QubitId>,
    q0_bits: usize,
    emax: usize,
    tail: usize,
) {
    let spec = SwitchSpec { w_ck: 30, guard_ck: 3, q0_bits, emax, tail, k_ex: None, split_l: 0, s1_aw: 0 };
    switch_midpoint_pl_spec(b, ring, q_reg, p_reg, sign_lane, s_y_in, m_bit_out, None, spec);
}

pub fn switch_midpoint_pl_spec(
    b: &mut B,
    ring: &[QubitId],
    q_reg: &[QubitId],
    p_reg: &[QubitId],
    sign_lane: QubitId,
    s_y_in: Option<QubitId>,
    m_bit_out: Option<QubitId>,
    c0_ext: Option<QubitId>, // idle |0> wire (e.g. m_bit_out when m_bit_out is None!) -> -1 Q exact!
    spec: SwitchSpec,
) {
    assert_eq!(ring.len(), 256);
    assert_eq!(q_reg.len(), 128);
    assert_eq!(p_reg.len(), 258);
    let (w_ck, guard_ck, q0_bits, emax, tail) = (spec.w_ck, spec.guard_ck, spec.q0_bits, spec.emax, spec.tail);
    let y_hi_len = spec.k_ex.unwrap_or(q0_bits + emax);
    assert!(y_hi_len >= q0_bits);
    let cap = lehmer_q_cap();
    let audit = lehmer_peak_audit();
    if audit { b.reset_local_peak(); }

    let r_sl: Vec<QubitId> = ring[0..128].to_vec();
    let y_sl: Vec<QubitId> = (0..128).map(|k| ring[255 - k]).collect();
    let q_sl: Vec<QubitId> = q_reg[0..128].to_vec();
    let l_sign = p_reg[257];

    let (c0_alloc, c0) = match c0_ext {
        Some(c) => (None, c),
        None => { let c = b.alloc(); (Some(c), c) }
    };
    let h = b.alloc();
    let b_sw = b.alloc();

    let mut dirty_d: Vec<QubitId> = Vec::with_capacity(256);
    dirty_d.extend_from_slice(&y_sl);
    dirty_d.extend_from_slice(&q_sl);

    let mut dirty_l: Vec<QubitId> = Vec::with_capacity(256);
    dirty_l.extend_from_slice(&r_sl);
    dirty_l.extend_from_slice(&p_reg[0..128]);

    // 1. Compute b_sw = delta = [p - y_sl * r_sl < q_sl << 128] WITHOUT modifying y_sl!
    {
        let guard = guard_ck;
        let u_ck = b.alloc_n(w_ck + guard);
        let p_sw = b.alloc_n(extra_pool(b, cap, 0, 256));
        b.begin();
        top_prod_acc_signed_zero_out(b, &u_ck, &y_sl, &r_sl, 256 - w_ck - guard, false, c0, h, &p_sw, p_reg);
        for &q in &u_ck { b.x(q); }
        let u_rec = b.end();
        b.play(&u_rec, false);
        b.x(b_sw);
        ge_probe_pool(b, &u_ck[guard..], &q_sl[128 - w_ck..128], b_sw, None, c0, &p_sw, p_reg);
        b.play(&u_rec, true);
        b.free_n(&p_sw);
        b.free_n(&u_ck);
    }
    let pk1 = if audit { b.reset_local_peak() } else { 0 };

    if let Some(mb) = m_bit_out {
        b.cx(sign_lane, mb);
        b.cx(b_sw, mb);
    }

    // 2. If b_sw == 0 (delta == 0): execute single Step 0 payload k = j -> (d_j, L_j).
    //    Reuses `e_j` directly inside `l_sw_pad` via `div_rem_inplace_range_inv(..., q_offset=2)` (-q0_bits Q exact!)
    {
        b.x(b_sw); // b_sw == 1 now means delta == 0!
        let e_j = {
            let lzt_max = q0_bits.min(30);
            let p_sw = b.alloc_n(extra_pool(b, cap, (q0_bits + lzt_max + 2).max(lzt_max + 12), 256).max(1));
            let e_j = step0_payload_div_d(
                b, &r_sl, &q_sl, p_reg, 128, q0_bits, b_sw, c0, h, &p_sw, &dirty_d, &dirty_l,
            );
            b.free_n(&p_sw);
            e_j
        };

        // Zero-separate-l_sw_pad: build l_sw_pad = [l_pad_lo(1), e_j(q0_bits), l_pad_hi(2)]!
        let l_pad_lo = b.alloc();
        let l_pad_hi = b.alloc_n(2);
        let mut l_sw_pad = Vec::with_capacity(q0_bits + 3);
        l_sw_pad.push(l_pad_lo);
        l_sw_pad.extend_from_slice(&e_j);
        l_sw_pad.extend_from_slice(&l_pad_hi);

        let mut l_short: Vec<QubitId> = Vec::with_capacity(130);
        for k in 0..129 { l_short.push(p_reg[256 - k]); }
        l_short.push(l_pad_lo);
        let mut l_short_ext = l_short.clone();
        l_short_ext.push(l_sign);

        let mut l_full: Vec<QubitId> = Vec::with_capacity(132 + q0_bits);
        l_full.extend_from_slice(&l_short);
        l_full.extend_from_slice(&e_j);
        l_full.extend_from_slice(&l_pad_hi);
        let mut l_full_ext = l_full.clone();
        l_full_ext.push(l_sign);

        {
            let g_tmp = b.alloc();
            let e_nz = b.alloc();
            let p_sw2 = b.alloc_n(extra_pool(b, cap, 2, 256).max(1));

            // 2a. w0_prep_short on l_short_ext (131 bits, completely disjoint from e_j!)
            b.begin();
            b.and_c(b_sw, l_sign, g_tmp);
            neg_mod2k_pool(b, &l_short, Some(g_tmp), &p_sw2, &dirty_l);
            b.and_u(b_sw, l_sign, g_tmp);
            b.and_c(b_sw, sign_lane, g_tmp);
            neg_mod2k_pool(b, &l_short_ext, Some(g_tmp), &p_sw2, &dirty_l);
            b.and_u(b_sw, sign_lane, g_tmp);
            csub_fast(b, b_sw, &l_short_ext, &y_sl, 131, c0, h, &p_sw2, &dirty_l);
            cadd_fast(b, b_sw, &l_short_ext, &q_sl, 131, c0, h, &p_sw2, &dirty_l);
            b.x(sign_lane);
            b.and_c(b_sw, sign_lane, g_tmp);
            add_const_1_pool(b, &l_short_ext, Some(g_tmp), true, &p_sw2, &dirty_l);
            b.and_u(b_sw, sign_lane, g_tmp);
            b.x(sign_lane);
            let w0_short = b.end();

            b.play(&w0_short, false);

            // 2b. In-place multiply e_j * t_j into l_full (on e_nz == 1: 0 <= W_0 < t_j < 2^{128}, so l_full[128..130] == 0!)
            nz_probe_pool(b, &e_j, e_nz, None, &p_sw2, &dirty_l);
            div_rem_inplace_range_inv(b, &l_full, &q_sl, 0, q0_bits, 2, Some(e_nz), c0, h, &p_sw2, &dirty_l);

            // 2c. Uncompute e_nz = b_sw & !l_sign & [l_full >= q_sl]
            b.x(l_sign);
            b.and_c(b_sw, l_sign, g_tmp);
            ge_probe_pool(b, &l_full, &q_sl, e_nz, Some(g_tmp), c0, &p_sw2, &dirty_l);
            b.and_u(b_sw, l_sign, g_tmp);
            b.x(l_sign);

            // 2d. Sign-extend l_sign into l_full[130..] when b_sw == 1 (NO-OP when e_j > 0 since l_sign == 0!)
            b.and_c(b_sw, l_sign, g_tmp);
            for &q in &l_full[130..] { b.cx(g_tmp, q); }
            b.and_u(b_sw, l_sign, g_tmp);

            // 2e. Play w0_prep_full reverse on l_full_ext -> canonical (|L_j|, l_sign) in [p_reg[256..=128], l_sw_pad]!
            b.begin();
            b.and_c(b_sw, l_sign, g_tmp);
            neg_mod2k_pool(b, &l_full, Some(g_tmp), &p_sw2, &dirty_l);
            b.and_u(b_sw, l_sign, g_tmp);
            b.and_c(b_sw, sign_lane, g_tmp);
            neg_mod2k_pool(b, &l_full_ext, Some(g_tmp), &p_sw2, &dirty_l);
            b.and_u(b_sw, sign_lane, g_tmp);
            csub_fast(b, b_sw, &l_full_ext, &y_sl, l_full_ext.len(), c0, h, &p_sw2, &dirty_l);
            cadd_fast(b, b_sw, &l_full_ext, &q_sl, l_full_ext.len(), c0, h, &p_sw2, &dirty_l);
            b.x(sign_lane);
            b.and_c(b_sw, sign_lane, g_tmp);
            add_const_1_pool(b, &l_full_ext, Some(g_tmp), true, &p_sw2, &dirty_l);
            b.and_u(b_sw, sign_lane, g_tmp);
            b.x(sign_lane);
            let w0_full = b.end();
            b.play(&w0_full, true);

            b.free_n(&p_sw2);
            b.free(e_nz);
            b.free(g_tmp);
        }

        // Free top 3 |0> qubits of l_sw_pad BEFORE clz_probe_pool tucking (-3 Q exact on s2!)
        let l_sw_pad_top = l_sw_pad.split_off(q0_bits);
        b.free_n(&l_sw_pad_top);

        // Tuck l_sw_pad[m] (0 <= m < q0_bits) into p_reg[127 - m] controlled on b_sw (delta==0) & [lzr >= m + 1]!
        let lzr_max = (q0_bits + 1).min(30);
        let lzr_w = if lzr_max <= 15 { 4usize } else { 5usize };
        let lzr = b.alloc_n(lzr_w);
        let cmp = b.alloc();
        let do_sw = b.alloc();
        let ge_chain = b.alloc_n(4);
        let p_clz_ex = b.alloc_n(extra_pool(b, cap, 0, lzr_max.saturating_sub(4)));
        let mut p_clz = Vec::with_capacity(4 + p_clz_ex.len());
        p_clz.extend_from_slice(&ge_chain);
        p_clz.extend_from_slice(&p_clz_ex);
        b.begin();
        clz_probe_pool(b, &r_sl, &lzr, lzr_max, None, cmp, &p_clz, &dirty_d);
        let clz_rec = b.end();
        b.play(&clz_rec, false);
        for m in 0..q0_bits {
            ge_const(b, &lzr, (m + 1) as isize, cmp, &ge_chain);
            b.and_c(b_sw, cmp, do_sw);
            cswap_bit(b, do_sw, l_sw_pad[m], p_reg[127 - m]);
            b.and_u(b_sw, cmp, do_sw);
            ge_const(b, &lzr, (m + 1) as isize, cmp, &ge_chain);
        }
        b.play(&clz_rec, true);
        b.free_n(&p_clz_ex);
        b.free_n(&ge_chain);
        b.free(do_sw);
        b.free(cmp);
        b.free_n(&lzr);

        b.x(b_sw);
        b.free_n(&l_sw_pad);
    }
    let pk2 = if audit { b.reset_local_peak() } else { 0 };

    // 3. Run midpoint SWITCH on (r_sl, y_sl, q_sl) using literal-1 radix-4 map_cp_fast_one_g + 2-Stage Switch Erasure!
    //    Decouple Step 3.1 y_hi_s31 & Step 3.3 emax_s33 (no q_lo live!) -> full 20..23-bit precision down to Q=674!
    let (pk31, pk32a, pk32b, pk33);
    {
        let y_hi_s31 = if spec.split_l > 0 { cap.saturating_sub(653).clamp(y_hi_len, 23) } else { y_hi_len };
        let emax_s31 = if spec.split_l > 0 { 20usize.min(y_hi_s31) } else { emax.min(y_hi_s31).min(31) };
        let ez_w31 = if emax_s31 <= 15 { 4usize } else { 5usize };
        let mut y_hi = b.alloc_n(y_hi_s31);
        {
            let ez = b.alloc_n(ez_w31);
            let tmp = b.alloc();
            let p_sw = b.alloc_n(extra_pool(b, cap, 0, 256));
            let mut y_ext = Vec::with_capacity(128 + y_hi_s31);
            y_ext.extend_from_slice(&y_sl);
            y_ext.extend_from_slice(&y_hi);
            map_cp_fast_one_g(b, &y_ext, &r_sl, &q_sl, None, emax_s31, tail, &ez, tmp, None, c0, h, &p_sw, p_reg);
            b.free_n(&p_sw);
            b.free(tmp);
            b.free_n(&ez);
        }

        // Free top y_hi[q0_bits..y_hi_s31] (clean |0> since r_{j-1} < 2^{128 + q0_bits}!) BEFORE Step 3.2!
        let y_hi_extra = y_hi.split_off(q0_bits);
        b.free_n(&y_hi_extra);

        b.cx(b_sw, sign_lane);
        pk31 = if audit { b.reset_local_peak() } else { 0 };

        // 3.2 If b_sw == 0 (delta == 0): divide & erase q_sw (consumes & frees y_hi!)
        b.x(b_sw);
        let (pa, pb) = switch_delta0_div_and_erase(b, &r_sl, &y_sl, &q_sl, y_hi, b_sw, spec, c0, h, p_reg, audit);
        b.x(b_sw);
        pk32a = pa;
        pk32b = pb;

        // 3.3 If b_sw == 1 (delta == 1): q_sl -> t_{j-1}, permute (r_j, r_{j-1}, t_{j-1}) -> (t_{j-1}, r_j, r_{j-1})!
        {
            let emax_s33 = if spec.split_l > 0 { cap.saturating_sub(653).clamp(emax, 20) } else { emax };
            let ez_w3 = if emax_s33 <= 15 { 4usize } else { 5usize };
            let ez = b.alloc_n(ez_w3);
            let tmp = b.alloc();
            let q_v2 = b.alloc_n(emax_s33);
            let p_sw = b.alloc_n(extra_pool(b, cap, 0, 256));
            let mut q_ext = Vec::with_capacity(128 + emax_s33);
            q_ext.extend_from_slice(&q_sl);
            q_ext.extend_from_slice(&q_v2);
            map_cp_fast_one_g(b, &q_ext, &y_sl, &r_sl, Some(b_sw), emax_s33, tail, &ez, tmp, None, c0, h, &p_sw, p_reg);
            b.free_n(&p_sw);
            b.free_n(&q_v2);
            b.free(tmp);
            b.free_n(&ez);
            cswap_regs(b, b_sw, &r_sl, &q_sl);
            cswap_regs(b, b_sw, &y_sl, &q_sl);
        }
        pk33 = if audit { b.reset_local_peak() } else { 0 };
    }

    // 3.5 Re-allocate ONLY l_sw_pad_main(q0_bits) FIRST for untucking (-3 Q at s3.5!), then add top 3 Q!
    let l_sw_pad_main = b.alloc_n(q0_bits);
    {
        b.x(b_sw);
        let lzr_max = (q0_bits + 1).min(30);
        let lzr_w = if lzr_max <= 15 { 4usize } else { 5usize };
        let lzr = b.alloc_n(lzr_w);
        let cmp = b.alloc();
        let do_sw = b.alloc();
        let ge_chain = b.alloc_n(4);
        let p_clz_ex = b.alloc_n(extra_pool(b, cap, 0, lzr_max.saturating_sub(4)));
        let mut p_clz = Vec::with_capacity(4 + p_clz_ex.len());
        p_clz.extend_from_slice(&ge_chain);
        p_clz.extend_from_slice(&p_clz_ex);
        b.begin();
        clz_probe_pool(b, &q_sl, &lzr, lzr_max, None, cmp, &p_clz, &dirty_l);
        let clz_rec = b.end();
        b.play(&clz_rec, false);
        for m in 0..q0_bits {
            ge_const(b, &lzr, (m + 1) as isize, cmp, &ge_chain);
            b.and_c(b_sw, cmp, do_sw);
            cswap_bit(b, do_sw, l_sw_pad_main[m], p_reg[127 - m]);
            b.and_u(b_sw, cmp, do_sw);
            ge_const(b, &lzr, (m + 1) as isize, cmp, &ge_chain);
        }
        b.play(&clz_rec, true);
        b.free_n(&p_clz_ex);
        b.free_n(&ge_chain);
        b.free(do_sw);
        b.free(cmp);
        b.free_n(&lzr);
        b.x(b_sw);
    }
    let pk35 = if audit { b.reset_local_peak() } else { 0 };

    // NOTE: Step 4 (`uncompute b_sw`) is DEFERRED until AFTER Step 6b (once l_sw_pad/e_ky/d_hi are freed -> -20 Q exact!)
    let l_sw_pad_hi = b.alloc_n(3);
    let mut l_sw_pad = Vec::with_capacity(q0_bits + 3);
    l_sw_pad.extend_from_slice(&l_sw_pad_main);
    l_sw_pad.extend_from_slice(&l_sw_pad_hi);

    // 5. UNIFIED 1-LINE SWITCH_pl PAYLOAD SWAP (using div_rem_inplace -> ZERO separate e_plus1, -q0_bits Q!)
    let l_sw_len = 129 + q0_bits + 3;
    let mut l_sw: Vec<QubitId> = Vec::with_capacity(l_sw_len);
    for k in 0..129 { l_sw.push(p_reg[256 - k]); }
    l_sw.extend_from_slice(&l_sw_pad);
    let mut l_sw_ext: Vec<QubitId> = Vec::with_capacity(l_sw_len + 1);
    l_sw_ext.extend_from_slice(&l_sw);
    l_sw_ext.push(l_sign);

    {
        let p_sw = b.alloc_n(extra_pool(b, cap, 0, 256));
        neg_mod2k_pool(b, &l_sw, Some(l_sign), &p_sw, &dirty_l);
        neg_mod2k_pool(b, &l_sw_ext, Some(sign_lane), &p_sw, &dirty_l);
        add_uncontrolled_tail(b, false, &l_sw_ext[..128], &r_sl, &l_sw_ext[128..], c0, h, &p_sw, &dirty_l);
        b.free_n(&p_sw);
    }

    {
        let p_sw = b.alloc_n(extra_pool(b, cap, 0, 256));
        div_rem_nr_inplace(b, &l_sw, &r_sl, q0_bits + 1, None, c0, h, &p_sw, &dirty_l);
        for k in 0..128 {
            b.swap(p_reg[k], l_sw[k]);
        }
        div_rem_nr_inplace_inv(b, &l_sw, &q_sl, q0_bits + 1, None, c0, h, &p_sw, &dirty_l);
        b.free_n(&p_sw);
    }

    {
        let p_sw = b.alloc_n(extra_pool(b, cap, 0, 256));
        add_uncontrolled_tail(b, true, &l_sw_ext[..128], &q_sl, &l_sw_ext[128..], c0, h, &p_sw, &dirty_l);
        if let Some(sy) = s_y_in {
            b.cx(sy, sign_lane);
            neg_mod2k_pool(b, &l_sw_ext, Some(sign_lane), &p_sw, &dirty_l);
        }
        neg_mod2k_pool(b, &l_sw, Some(l_sign), &p_sw, &dirty_l);
        b.free_n(&p_sw);
    }
    let pk5 = if audit { b.reset_local_peak() } else { 0 };

    // 6. UNWIND step k = ky using in-place offset division (`e_ky` in `l_sw_pad[1..1+q0_bits]`, -q0_bits Q!)
    //    and in-place `div_rem_inplace_inv` reusing `e_ky` directly as `d_hi[0..q0_bits]` (-q0_bits Q!)
    let (pk6a, pk6b);
    {
        {
            let p_sw = b.alloc_n(extra_pool(b, cap, 1, 256));
            // 6a.1 Forward w_prep on full l_sw_ext (ungated 1.0-T/bit arithmetic, ZERO g_tmp!)
            neg_mod2k_pool(b, &l_sw, Some(l_sign), &p_sw, &dirty_l);
            if s_y_in.is_some() {
                neg_mod2k_pool(b, &l_sw_ext, Some(sign_lane), &p_sw, &dirty_l);
            }
            add_uncontrolled_tail(b, true, &l_sw_ext[..128], &y_sl, &l_sw_ext[128..], c0, h, &p_sw, &dirty_l);
            add_uncontrolled_tail(b, false, &l_sw_ext[..128], &q_sl, &l_sw_ext[128..], c0, h, &p_sw, &dirty_l);
            if s_y_in.is_some() {
                b.x(sign_lane);
                add_const_1_pool(b, &l_sw_ext, Some(sign_lane), true, &p_sw, &dirty_l);
                b.x(sign_lane);
            }

            // 6a.2 Sign-unextend l_sw[130..] when l_sign == 1 (W_0 < 0 -> e_ky == 0!), then in-place div (q_offset = 2)!
            for &q in &l_sw[130..] { b.cx(l_sign, q); }
            b.x(l_sign);
            div_rem_inplace_range(b, &l_sw, &q_sl, 0, q0_bits, 2, Some(l_sign), c0, h, &p_sw, &dirty_l);
            b.x(l_sign);

            // 6a.3 Reverse w_prep_short on l_short_ext = [l_sw[0..130], l_sign] (disjoint from e_ky = l_sw[130..130+q0]!)
            let l_short = &l_sw[0..130];
            let mut l_short_ext = Vec::with_capacity(131);
            l_short_ext.extend_from_slice(l_short);
            l_short_ext.push(l_sign);
            b.begin();
            neg_mod2k_pool(b, l_short, Some(l_sign), &p_sw, &dirty_l);
            if s_y_in.is_some() {
                neg_mod2k_pool(b, &l_short_ext, Some(sign_lane), &p_sw, &dirty_l);
            }
            add_uncontrolled_tail(b, true, &l_short_ext[..128], &y_sl, &l_short_ext[128..], c0, h, &p_sw, &dirty_l);
            add_uncontrolled_tail(b, false, &l_short_ext[..128], &q_sl, &l_short_ext[128..], c0, h, &p_sw, &dirty_l);
            if s_y_in.is_some() {
                b.x(sign_lane);
                add_const_1_pool(b, &l_short_ext, Some(sign_lane), true, &p_sw, &dirty_l);
                b.x(sign_lane);
            }
            let w_short = b.end();
            b.play(&w_short, true);
            b.free_n(&p_sw);
        }

        // Free l_sw_pad[0] (|0>) and l_sw_pad[1+q0_bits..] (2 |0> wires); keep e_ky = l_sw_pad[1..1+q0_bits]!
        b.free(l_sw_pad[0]);
        let tail_free = l_sw_pad.split_off(1 + q0_bits);
        b.free_n(&tail_free);
        let e_ky: Vec<QubitId> = l_sw_pad.into_iter().skip(1).collect();
        pk6a = if audit { b.reset_local_peak() } else { 0 };

        // 6b. In-place multiply e_ky * ry[ky] into [p[0..128], e_ky, d_hi_top] (ZERO separate d_hi -> -q0_bits Q!)
        let lzt_max = q0_bits.min(30);
        let lzt_w = if lzt_max <= 15 { 4usize } else { 5usize };
        let d_hi_top = b.alloc();
        let mut d_hi = Vec::with_capacity(q0_bits + 1);
        d_hi.extend_from_slice(&e_ky);
        d_hi.push(d_hi_top);

        let mut d_full: Vec<QubitId> = Vec::with_capacity(128 + d_hi.len());
        d_full.extend_from_slice(&p_reg[0..128]);
        d_full.extend_from_slice(&d_hi);
        {
            let p_sw = b.alloc_n(extra_pool(b, cap, 0, 256));
            div_rem_nr_inplace_inv(b, &d_full, &r_sl, q0_bits, None, c0, h, &p_sw, &dirty_d);
            b.free_n(&p_sw);
        }

        let lzt = b.alloc_n(lzt_w);
        let cmp = b.alloc();
        let ge_chain = b.alloc_n(4);
        let p_clz_ex = b.alloc_n(extra_pool(b, cap, 0, lzt_max.saturating_sub(4)));
        let mut p_clz = Vec::with_capacity(4 + p_clz_ex.len());
        p_clz.extend_from_slice(&ge_chain);
        p_clz.extend_from_slice(&p_clz_ex);
        b.begin();
        clz_probe_pool(b, &q_sl, &lzt, lzt_max, None, cmp, &p_clz, &dirty_l);
        let clz_rec = b.end();
        b.play(&clz_rec, false);
        for k in 0..=lzt_max {
            if 128 + k >= 257 { break; }
            ge_const(b, &lzt, k as isize, cmp, &ge_chain);
            cswap_bit(b, cmp, p_reg[128 + k], d_hi[k]);
            ge_const(b, &lzt, k as isize, cmp, &ge_chain);
        }
        b.play(&clz_rec, true);
        b.free_n(&p_clz_ex);
        b.free_n(&ge_chain);
        b.free(cmp);
        b.free_n(&lzt);
        b.free_n(&d_hi);
        pk6b = if audit { b.reset_local_peak() } else { 0 };
    }

    // 7. DEFERRED Step 4: uncompute b_sw = [p - r_sl * y_sl < q_sl << 128] NOW (all payload scratch freed -> 668 Q!)
    {
        let guard = guard_ck;
        let u_ck = b.alloc_n(w_ck + guard);
        let p_sw = b.alloc_n(extra_pool(b, cap, 0, 256));
        b.begin();
        top_prod_acc_signed_zero_out(b, &u_ck, &y_sl, &r_sl, 256 - w_ck - guard, false, c0, h, &p_sw, p_reg);
        for &q in &u_ck { b.x(q); }
        let u_rec = b.end();
        b.play(&u_rec, false);
        b.x(b_sw);
        ge_probe_pool(b, &u_ck[guard..], &q_sl[128 - w_ck..128], b_sw, None, c0, &p_sw, p_reg);
        b.play(&u_rec, true);
        b.free_n(&p_sw);
        b.free_n(&u_ck);
    }
    b.free(b_sw);
    let pk4 = if audit { b.reset_local_peak() } else { 0 };

    if audit {
        eprintln!(
            "  [AUDIT SW_PL q0={q0_bits} yhi={y_hi_len} emax={emax} wck={w_ck} spL={} aw={}] s1={pk1} s2={pk2} s3.1={pk31} s3.2a={pk32a} s3.2b={pk32b} s3.3={pk33} s3.5={pk35} s4={pk4} s5={pk5} s6a={pk6a} s6b={pk6b}",
            spec.split_l, spec.s1_aw
        );
    }

    b.free(h);
    if let Some(c) = c0_alloc { b.free(c); }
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
    switch_midpoint_pl(b, ring, &q_reg, p_reg, sign_lane, Some(s_y_in), Some(m_bit_out), 21, 20, last.tail);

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

    switch_midpoint_pl_spec(b, ring, &q_reg, p_reg, sign_lane, None, None, Some(m_bit_out), cfg.sw_pl);

    let mut k_par: Option<QubitId> = None;
    for (idx, cs) in cfg.pl_sched.iter().enumerate().rev() {
        let tm = if cs.ti <= cfg.low_probe_max {
            let kp = *k_par.get_or_insert_with(|| b.alloc());
            TieMode::ExternalParity(kp)
        } else if cs.tprev <= cfg.low_probe_max {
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

    let mut q_reg: Vec<QubitId> = Vec::with_capacity(128);
    let mut k_par: Option<QubitId> = None;
    for (idx, cs) in cfg.pl_sched.iter().enumerate() {
        let grow = cs.ti - q_reg.len();
        q_reg.extend(b.alloc_n(grow));
        if idx == 0 { b.x(q_reg[0]); }
        let tm = if cs.ti <= cfg.low_probe_max {
            let kp = *k_par.get_or_insert_with(|| b.alloc());
            TieMode::ExternalParity(kp)
        } else if cs.tprev <= cfg.low_probe_max {
            let kp = *k_par.get_or_insert_with(|| b.alloc());
            TieMode::Step0ExternalAndUncompute(kp)
        } else {
            TieMode::Zero
        };
        h_col_pl_mode_cfg(
            b, ring, &q_reg, p_reg, cs, m_bit_out, Some(sign_lane), tm,
            cfg.pl_s0[idx], cfg.b1_acc_w, cfg.b1_we, cfg.pl_lzt_hi,
        );
        if cs.tprev <= cfg.low_probe_max && cs.ti > cfg.low_probe_max {
            if let Some(kp) = k_par.take() { b.free(kp); }
        }
    }
    if let Some(kp) = k_par { b.free(kp); }

    b.begin();
    switch_midpoint_pl_spec(b, ring, &q_reg, p_reg, sign_lane, None, None, Some(m_bit_out), cfg.sw_pl);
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

    // 2. Midpoint SWITCH_pl (unknown s_y; m_bit_out is |0> throughout SWITCH_pl -> reused as c0 for -1 Q exact!)
    let last = sched.last().unwrap();
    let sw_def = SwitchSpec { w_ck: 30, guard_ck: 3, q0_bits: 21, emax: 20, tail: last.tail, k_ex: Some(23), split_l: 0, s1_aw: 0 };
    switch_midpoint_pl_spec(b, ring, &q_reg, p_reg, sign_lane, None, None, Some(m_bit_out), sw_def);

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
    let sw_def = SwitchSpec { w_ck: 30, guard_ck: 3, q0_bits: 21, emax: 20, tail: last.tail, k_ex: Some(23), split_l: 0, s1_aw: 0 };
    b.begin();
    switch_midpoint_pl_spec(b, ring, &q_reg, p_reg, sign_lane, None, None, Some(m_bit_out), sw_def);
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
    ring: &[QubitId],
    q_reg: &[QubitId],
    cs: &ColSpec,
    sign_lane: QubitId,
    dirty: &[QubitId],
) {
    let w0_base = inv_w0_stock(cs.tprev);
    let w0 = if lehmer_q_cap() >= 735 { w0_base.max(26) } else { w0_base };
    h_col_256_cfg(b, ring, q_reg, cs, sign_lane, dirty, Step0Mode::TopSlice { w0 }, 40);
}

pub fn h_col_256_cfg(
    b: &mut B,
    ring: &[QubitId],
    q_reg: &[QubitId],
    cs: &ColSpec,
    sign_lane: QubitId,
    dirty: &[QubitId],
    s0_mode: Step0Mode,
    b1_acc_w: usize,
) {
    use super::lehmer_inv::stage5_reverse_euclid_uncompute_cp;
    let (tprev, ti, b_step, w, q0_bits, m_lim, emax, tail) =
        (cs.tprev, cs.ti, cs.b_step, cs.w, cs.q0_bits, cs.m_lim, cs.emax, cs.tail);
    let a_len = 256 - tprev;
    let r_sl: Vec<QubitId> = ring[0..a_len].to_vec();
    let y_base: Vec<QubitId> = (0..tprev).map(|k| ring[255 - k]).collect();
    let q_sl: Vec<QubitId> = q_reg[0..ti].to_vec();

    let c0 = b.alloc();
    let h = b.alloc();

    let cap = lehmer_q_cap();
    let audit = lehmer_peak_audit();
    if audit { b.reset_local_peak(); }

    let g0 = 2usize;
    let mut y_ovf = if tprev == 0 { b.alloc_n(b_step) } else { vec![] };
    let step0_ok = match s0_mode {
        Step0Mode::BSearch { acc_w } => {
            assert!(b_step == 1 || b_step == 2, "BSearch INV requires b_step in 1..=2");
            assert!(tprev >= 1);
            let (s0_ok, _) = step0_bsearch_advance(b, &r_sl, &y_base, &q_sl, q0_bits, acc_w, None, c0, h, dirty);
            if audit {
                let pk_bs = b.reset_local_peak();
                if pk_bs as usize >= cap.saturating_sub(2) {
                    eprintln!("  [AUDIT INV S1.0 BSearch t={tprev}->{ti} B={b_step} q0={q0_bits} acc={acc_w}] bs={pk_bs}");
                }
            }
            s0_ok
        }
        Step0Mode::ExactMap { k_ex, emax_ex, tail: tail_ex } => {
            let s0_ok = b.alloc();
            let b_len = tprev.max(1);
            let q0 = b.alloc_n(q0_bits);
            let y_step0_ref: &[QubitId] = if tprev == 0 { &y_ovf } else { &q_sl[tprev..ti] };
            step0_exact_q0_combined(b, &r_sl, &y_base, &q_sl[..b_len], &q0, None, false, k_ex, emax_ex, tail_ex, c0, h, dirty);
            let pk_pred = if audit { b.reset_local_peak() } else { 0 };
            {
                let p_ck = b.alloc_n(extra_pool(b, cap, 5, 256));
                check_t_next0_fits_inplace(b, &y_base, y_step0_ref, &q_sl[..b_len], &q0, ti, s0_ok, c0, h, &p_ck, dirty);
                b.free_n(&p_ck);
            }
            let pk_chk = if audit { b.reset_local_peak() } else { 0 };
            {
                let y_loc = if tprev >= 1 { b.alloc_n(b_step) } else { vec![] };
                let y_ref: &[QubitId] = if tprev == 0 { &y_ovf } else { &y_loc };
                let mut y_full: Vec<QubitId> = Vec::with_capacity(ti);
                y_full.extend_from_slice(&y_base);
                y_full.extend_from_slice(y_ref);
                let adv_need = div_rem_nr_min_pad(ti, b_len, q0_bits, true);
                let p_adv = b.alloc_n(extra_pool(b, cap, 0, 256).max(1));
                if p_adv.len() >= adv_need {
                    div_rem_nr_inv(b, &y_full, &q_sl[..b_len], &q0, Some(s0_ok), c0, h, &p_adv, dirty);
                } else {
                    div_rem_inv(b, &y_full, &q_sl[..b_len], &q0, Some(s0_ok), c0, h, &p_adv, dirty);
                }
                cswap_regs(b, s0_ok, &y_full, &q_sl);
                b.free_n(&p_adv);
                b.free_n(&y_loc);
            }
            let pk_adv = if audit { b.reset_local_peak() } else { 0 };
            b.x(s0_ok);
            step0_exact_q0_combined(b, &r_sl, &y_base, &q_sl[..b_len], &q0, Some(s0_ok), true, k_ex, emax_ex, tail_ex, c0, h, dirty);
            b.x(s0_ok);
            let pk_er = if audit { b.reset_local_peak() } else { 0 };
            b.free_n(&q0);
            if audit && pk_pred.max(pk_chk).max(pk_adv).max(pk_er) as usize >= cap.saturating_sub(2) {
                eprintln!("  [AUDIT INV S1.0 Exact t={tprev}->{ti} B={b_step} q0={q0_bits} kex={k_ex}] pred={pk_pred} chk={pk_chk} adv={pk_adv} er={pk_er}");
            }
            s0_ok
        }
        Step0Mode::TopSliceTucked { w0 } => {
            assert!(b_step == 1 || b_step == 2, "TopSliceTucked INV requires b_step in 1..=2");
            assert!(tprev >= q0_bits);
            let q0 = step0_predict_q0_tucked_alloc_b(b, &r_sl, &y_base, &q_sl[..tprev], b_step, w0, q0_bits, c0, h, dirty);
            let pk_pred = if audit { b.reset_local_peak() } else { 0 };
            let s0_ok = b.alloc();
            {
                let p_ck = b.alloc_n(extra_pool(b, cap, 5, 256));
                check_t_next0_fits_inplace(b, &y_base, &q_sl[tprev..ti], &q_sl[..tprev], &q0, ti, s0_ok, c0, h, &p_ck, dirty);
                b.free_n(&p_ck);
            }
            {
                let y_loc = b.alloc_n(b_step);
                let mut y_full: Vec<QubitId> = Vec::with_capacity(ti);
                y_full.extend_from_slice(&y_base);
                y_full.extend_from_slice(&y_loc);
                let adv_need = div_rem_nr_min_pad(ti, tprev, q0_bits, true);
                let p_adv = b.alloc_n(extra_pool(b, cap, 0, 256).max(1));
                if p_adv.len() >= adv_need {
                    div_rem_nr_inv(b, &y_full, &q_sl[..tprev], &q0, Some(s0_ok), c0, h, &p_adv, dirty);
                } else {
                    div_rem_inv(b, &y_full, &q_sl[..tprev], &q0, Some(s0_ok), c0, h, &p_adv, dirty);
                }
                cswap_regs(b, s0_ok, &y_full, &q_sl);
                b.free_n(&p_adv);
                b.free_n(&y_loc);
            }
            let s0_ok_out = if b_step == 1 {
                b.cx(q_sl[tprev], s0_ok);
                b.free(s0_ok);
                b.x(q_sl[tprev]);
                step0_predict_q0_tucked_erase_b(b, &r_sl, &y_base, &q_sl[..tprev], 1, w0, q0, q_sl[tprev], c0, h, dirty);
                b.x(q_sl[tprev]);
                let s = b.alloc();
                b.cx(q_sl[tprev], s);
                s
            } else {
                b.x(s0_ok);
                step0_predict_q0_tucked_erase_b(b, &r_sl, &y_base, &q_sl[..tprev], 2, w0, q0, s0_ok, c0, h, dirty);
                b.x(s0_ok);
                s0_ok
            };
            let pk_er = if audit { b.reset_local_peak() } else { 0 };
            if audit && pk_pred.max(pk_er) as usize >= cap.saturating_sub(2) {
                eprintln!("  [AUDIT INV S1.0 TopSliceTucked t={tprev}->{ti} B={b_step} w0={w0} q0={q0_bits}] pred={pk_pred} er={pk_er}");
            }
            s0_ok_out
        }
        Step0Mode::TopSlice { w0 } => {
            let s0_ok = b.alloc();
            let b_len = tprev.max(1);
            let q0 = b.alloc_n(q0_bits);
            let barrel_res = 2 * (w0 + g0) + 7;
            let barrel_ok = q0_bits >= 4 && (w0 + g0 + q0_bits) >= 32 && (b.live as usize + barrel_res + q0_bits + 16) <= cap;
            let fused_res = if barrel_ok { barrel_res } else { 2 * (w0 + g0) + 11 };
            let use_fused = (b.live as usize + fused_res) <= cap;
            let nr_res = if use_fused { 11usize } else { 9usize };
            let y_step0_ref: &[QubitId] = if tprev == 0 { &y_ovf } else { &q_sl[tprev..ti] };
            let (pk_pred, pk_chk, pk_adv, pk_er);
            if use_fused {
                let p_q0 = b.alloc_n(extra_pool(b, cap, fused_res, 256));
                step0_predict_q0_fused(
                    b, &r_sl, &y_base, y_step0_ref, &q_sl[..b_len], ti, w0, &q0, s0_ok, c0, h, &p_q0, dirty,
                );
                b.free_n(&p_q0);
                pk_pred = if audit { b.reset_local_peak() } else { 0 };
                pk_chk = 0;
                let y_loc = if tprev >= 1 { b.alloc_n(b_step) } else { vec![] };
                let y_ref: &[QubitId] = if tprev == 0 { &y_ovf } else { &y_loc };
                let mut y_full: Vec<QubitId> = Vec::with_capacity(ti);
                y_full.extend_from_slice(&y_base);
                y_full.extend_from_slice(y_ref);
                let adv_need = div_rem_nr_min_pad(ti, b_len, q0_bits, false);
                let p_adv = b.alloc_n(extra_pool(b, cap, 0, 256).max(1));
                if p_adv.len() >= adv_need {
                    // Exact theorem: 0 <= t_{j-1} < t_j ALWAYS holds for xr in (0, p/2], and q0 == 0 when s0_ok == 0 -> gate = None!
                    div_rem_nr_inv_zero_q(b, &y_full, &q_sl[..b_len], &q0, None, c0, h, &p_adv, dirty);
                } else {
                    div_rem_inv(b, &y_full, &q_sl[..b_len], &q0, Some(s0_ok), c0, h, &p_adv, dirty);
                }
                cswap_regs(b, s0_ok, &y_full, &q_sl);
                b.free_n(&p_adv);
                b.free_n(&y_loc);
                pk_adv = if audit { b.reset_local_peak() } else { 0 };
                pk_er = 0;
            } else {
                {
                    let p_q0 = b.alloc_n(extra_pool(b, cap, nr_res + 2 * (w0 + g0), 256));
                    step0_predict_q0(b, &r_sl, &y_base, &q_sl[..b_len], w0, &q0, None, false, c0, h, &p_q0, dirty);
                    b.free_n(&p_q0);
                }
                pk_pred = if audit { b.reset_local_peak() } else { 0 };
                {
                    let p_ck = b.alloc_n(extra_pool(b, cap, 5, 256));
                    check_t_next0_fits_inplace(b, &y_base, y_step0_ref, &q_sl[..b_len], &q0, ti, s0_ok, c0, h, &p_ck, dirty);
                    b.free_n(&p_ck);
                }
                pk_chk = if audit { b.reset_local_peak() } else { 0 };
                {
                    let y_loc = if tprev >= 1 { b.alloc_n(b_step) } else { vec![] };
                    let y_ref: &[QubitId] = if tprev == 0 { &y_ovf } else { &y_loc };
                    let mut y_full: Vec<QubitId> = Vec::with_capacity(ti);
                    y_full.extend_from_slice(&y_base);
                    y_full.extend_from_slice(y_ref);
                    let adv_need = (b_len + q0_bits).saturating_sub(ti) + 1;
                    let p_adv = b.alloc_n(extra_pool(b, cap, 0, 256).max(1));
                    if p_adv.len() >= adv_need {
                        div_rem_nr_inv(b, &y_full, &q_sl[..b_len], &q0, Some(s0_ok), c0, h, &p_adv, dirty);
                    } else {
                        div_rem_inv(b, &y_full, &q_sl[..b_len], &q0, Some(s0_ok), c0, h, &p_adv, dirty);
                    }
                    cswap_regs(b, s0_ok, &y_full, &q_sl);
                    b.free_n(&p_adv);
                    b.free_n(&y_loc);
                }
                pk_adv = if audit { b.reset_local_peak() } else { 0 };
                {
                    let p_q0 = b.alloc_n(extra_pool(b, cap, nr_res + 2 * (w0 + g0), 256));
                    b.x(s0_ok);
                    step0_predict_q0(b, &r_sl, &y_base, &q_sl[..b_len], w0, &q0, Some(s0_ok), true, c0, h, &p_q0, dirty);
                    b.x(s0_ok);
                    b.free_n(&p_q0);
                }
                pk_er = if audit { b.reset_local_peak() } else { 0 };
            }
            b.free_n(&q0);
            if audit && pk_pred.max(pk_chk).max(pk_adv).max(pk_er) as usize >= cap.saturating_sub(2) {
                eprintln!(
                    "  [AUDIT INV S1.0 t={tprev}->{ti} B={b_step} w0={w0} q0={q0_bits} fused={}] pred={pk_pred} chk={pk_chk} adv={pk_adv} er={pk_er}",
                    use_fused as u8
                );
            }
            s0_ok
        }
    };
    // === ULTRA-LEAN B == 1 FAST PATH FOR NO-PAYLOAD h_col_256 (1 single map_cp, ZERO Lehmer, ZERO Stage 5!) ===
    if b_step == 1 {
        if tprev >= 1 {
            y_ovf = b.alloc_n(1);
        }
        let mut y_sl: Vec<QubitId> = Vec::with_capacity(ti);
        y_sl.extend_from_slice(&y_base);
        y_sl.extend_from_slice(&y_ovf);
        let acc_w_col = b1_acc_w.min(cap.saturating_sub(523 + tprev)).max(16);
        let emax_col = if 523 + tprev + (if emax <= 15 { 4 } else { 5 }) + emax <= cap {
            emax
        } else {
            let e5 = cap.saturating_sub(528 + tprev);
            if e5 >= 16 { e5.min(emax) } else { cap.saturating_sub(527 + tprev).min(15).min(emax).max(12) }
        };
        let ez_w = if emax_col <= 15 { 4usize } else { 5usize };
        let m_p = b.alloc();
        if audit { b.reset_local_peak(); }
        {
            let sum_ovf = b.alloc();
            let sum_fits = b.alloc();
            let acc_w = acc_w_col;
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
            top_prod_acc_signed_zero_out(b, &acc, &r_sl, &y_ext, 258 - acc_w, false, c0, h, &p_b1, dirty);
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
            let g_and = b.alloc();
            let mut map_dirty: Vec<QubitId> = dirty.to_vec();
            if map_dirty.len() < a_len + ti.max(emax_col) + 2 && q_reg.len() > ti {
                map_dirty.extend_from_slice(&q_reg[ti..]);
            }
            let free_b1 = cap.saturating_sub(b.live as usize);
            if tprev >= 1 && should_use_map_cp_exact(a_len, ti, ti, emax_col, tail, free_b1, map_dirty.len()) {
                let z_pad = b.alloc_n(ti);
                let full_pool = b.alloc_n(extra_pool(b, cap, 0, 256).max(1));
                let mut pre_pool: Vec<QubitId> = Vec::with_capacity(full_pool.len() + z_pad.len());
                pre_pool.extend_from_slice(&full_pool);
                pre_pool.extend_from_slice(&z_pad);
                cadd_fast(b, m_p, &q_sl, &y_sl, ti, c0, h, &pre_pool, dirty);
                b.x(m_p);
                map_cp_exact_g(b, &r_sl, &z_pad, &q_sl, &y_sl, &[], m_p, step0_ok, g_and, c0, h, &full_pool, &map_dirty);
                b.x(m_p);
                neg_mod2k_pool(b, &y_sl, Some(m_p), &pre_pool, dirty);
                cadd_fast(b, m_p, &y_sl, &q_sl, ti, c0, h, &pre_pool, dirty);
                b.free_n(&full_pool);
                b.free_n(&z_pad);
            } else {
                let ez = b.alloc_n(ez_w);
                let tmp = b.alloc();
                let z_pad = b.alloc_n(emax_col);
                let full_pool = b.alloc_n(extra_pool(b, cap, 0, 256));
                let mut z_ext = Vec::with_capacity(a_len + emax_col);
                z_ext.extend_from_slice(&r_sl);
                z_ext.extend_from_slice(&z_pad);

                // Direct t_j-preserving B=1 advance: q_sl <- t_{j+2} (y_sl stays t_j!), map_cp, then y_sl <- t_{j+1} = q_sl - y_sl!
                cadd_fast(b, m_p, &q_sl, &y_sl, ti, c0, h, &full_pool, dirty);
                b.x(m_p); // m_par = !m_p (1 if m==1, 0 if m==2); c=&[] is literal 1!
                map_cp_fast_g(b, &z_ext, &q_sl, &y_sl, &[], m_p, step0_ok, emax_col, tail, &ez, tmp, g_and, c0, h, &full_pool, &map_dirty);
                b.x(m_p);
                neg_mod2k_pool(b, &y_sl, Some(m_p), &full_pool, dirty);
                cadd_fast(b, m_p, &y_sl, &q_sl, ti, c0, h, &full_pool, dirty);

                b.free_n(&full_pool);
                b.free_n(&z_pad);
                b.free(tmp);
                b.free_n(&ez);
            }
            b.free(g_and);
        }

        if audit {
            let pk_b1 = b.reset_local_peak();
            if pk_b1 as usize >= cap.saturating_sub(2) {
                eprintln!("  [AUDIT INV B=1 t={tprev}->{ti} aw={acc_w_col} em={emax_col}] pk={pk_b1}");
            }
        }
        b.cx(step0_ok, sign_lane);
        b.cx(m_p, sign_lane);
        b.cx(y_sl[tprev], m_p);
        b.cx(q_sl[tprev], step0_ok);
        b.free(m_p);
        b.free(step0_ok);
        b.swap(y_ovf[0], ring[255 - tprev]);
        b.free_n(&y_ovf);
        b.free(h);
        b.free(c0);
        return;
    }

    let a_col = b.alloc_n(b_step);
    let c_col = b.alloc_n(b_step);
    let m_par_col = b.alloc();
    if audit { b.reset_local_peak(); }
    let pre_cp = if b_step >= 5 {
        let cap = lehmer_q_cap();
        let b_len_s = tprev.max(1);
        let lzt_s = (if tprev < 64 { 22usize } else { 19usize }).min(b_len_s.saturating_sub(1));
        let hist_s: usize = (0..m_lim).map(|s| fib_e_bits(b_step, s)).sum();
        let y_ovf_s = if tprev >= 1 { b_step } else { 0 };
        let qh_body = (3 * b_step + m_lim + hist_s + 7).max(11);
        let qt_body = (4 * b_step + m_lim + 7).max(11);
        let direct_uv = (w + lzt_s + 2) + (w + 2);
        let sep_uv = w + (w + 2);
        let live0 = b.live as usize + y_ovf_s;
        if (live0 + direct_uv + qh_body) <= cap {
            (live0 + direct_uv + qh_body + 3 * b_step) <= cap
        } else if b_step >= 4 && (live0 + w + (w + lzt_s + 2) + 11) <= cap && (live0 + sep_uv + qh_body) <= cap {
            (live0 + w + (w + lzt_s + 2) + 11 + b_step) <= cap && (live0 + sep_uv + qh_body + 3 * b_step) <= cap
        } else if (live0 + direct_uv + qt_body) <= cap {
            false
        } else {
            (live0 + w + (w + lzt_s + 2) + 11 + b_step) <= cap && (live0 + sep_uv + qh_body + 3 * b_step) <= cap
        }
    } else {
        false
    };
    let c_p_pre = if pre_cp { b.alloc_n(b_step) } else { vec![] };
    let cp_ready = if b_step == 2 && m_lim == 3 && tprev >= 1 && env_usize("LEHMER_B2_EXACT_S11").unwrap_or(1) != 0 {
        substep11_b2_exact_256(
            b, &r_sl, &y_base, &q_sl, w, step0_ok, &a_col, &c_col, m_par_col, c0, h, dirty,
        );
        false
    } else {
        let y_ovf_s11 = if tprev >= 1 { b.alloc_n(b_step) } else { vec![] };
        let y_ovf_ref: &[QubitId] = if tprev == 0 { &y_ovf } else { &y_ovf_s11 };
        let mut y_s11: Vec<QubitId> = Vec::with_capacity(ti);
        y_s11.extend_from_slice(&y_base);
        y_s11.extend_from_slice(y_ovf_ref);
        let emitted = substep11_predict_only_256_cp(
            b, &r_sl, &y_s11, &q_sl, tprev, ti, b_step, w, m_lim,
            step0_ok, &a_col, &c_col, if pre_cp { Some(&c_p_pre) } else { None }, m_par_col, c0, h, &[], dirty,
        );
        b.free_n(&y_ovf_s11);
        emitted
    };
    let lp_s11 = if audit { b.reset_local_peak() } else { 0 };
    b.cx(m_par_col, sign_lane);

    // Direct t_j-preserving Stage 2-4 (ZERO qy_to_tj_fast_g forward/inverse, y_ovf deferred to Step C -> +B clean andc lanes!)
    let y_short: &[QubitId] = if tprev == 0 { &y_ovf[0..1] } else { &y_base };
    let mut c_p_kept: Vec<QubitId> = vec![];
    let mut y_sl: Vec<QubitId> = Vec::with_capacity(ti);
    {
        let ec_lim = b_step - 1;

        // Step A: q_sl: t_{j+1} -> t_{jp} = c_col * t_{j+1} + c_p_out * t_j (y_short stays t_j!)
        {
            let cap = lehmer_q_cap();
            let c_p_out = if c_p_pre.is_empty() { b.alloc_n(b_step) } else { c_p_pre };
            let ac_hist: usize = (0..m_lim).map(|s| fib_e_bits(b_step, s)).sum();
            let ac_res_qh = 5 * b_step + m_lim + ac_hist + 9;
            let ac_res = if (b_step == 2 && m_lim == 3) || (b_step == 3 && m_lim == 4) || (b_step == 4 && m_lim == 6) {
                0
            } else if (b.live as usize + ac_res_qh) <= cap {
                ac_res_qh
            } else {
                7 * b_step + m_lim + 7
            };
            let free_b_cp = cap.saturating_sub(b.live as usize + 1);
            let use_exact_b = should_use_map_cp_exact(a_len, ti, y_short.len(), emax, tail, free_b_cp, dirty.len());
            let map_sat_cp = if use_exact_b {
                free_b_cp.saturating_sub(ti) >= ti.max(32 + b_step)
            } else {
                free_b_cp.saturating_sub(emax + 6) >= ti + tail
            };
            let keep_cp = b_step >= 4
                && (b.live as usize + 5 * b_step + m_lim + ac_hist + 10 + if b_step == 4 { ti } else { 0 }) <= cap
                && map_sat_cp;
            if !cp_ready {
                b.cx(step0_ok, m_par_col);
                let p_ac = b.alloc_n(extra_pool(b, cap, ac_res, 64));
                compute_c_from_bd(b, &c_p_out, &a_col, &c_col, m_par_col, step0_ok, m_lim, c0, h, &p_ac, dirty);
                b.free_n(&p_ac);
                b.cx(step0_ok, m_par_col);
            }
            {
                if (b.live as usize + b_step + 1) <= cap {
                    let q_pad = b.alloc_n(b_step);
                    let p_a = b.alloc_n(extra_pool(b, cap, 0, 256).max(1));
                    let mut q_ext: Vec<QubitId> = Vec::with_capacity(ti + b_step);
                    q_ext.extend_from_slice(&q_pad);
                    q_ext.extend_from_slice(&q_sl);
                    b.x(step0_ok);
                    b.cx(step0_ok, c_col[0]);
                    b.x(step0_ok);
                    mul_exact_inplace(b, &q_ext, &c_col, ti, c0, h, &p_a, dirty);
                    swap_rotate_left(b, &q_ext, ti);
                    b.x(step0_ok);
                    b.cx(step0_ok, c_col[0]);
                    b.x(step0_ok);
                    let mut p_add: Vec<QubitId> = Vec::with_capacity(p_a.len() + q_pad.len());
                    p_add.extend_from_slice(&p_a);
                    p_add.extend_from_slice(&q_pad);
                    if tprev == 0 {
                        cadd_fast(b, y_ovf[0], &q_sl, &c_p_out, ti, c0, h, &p_add, dirty);
                    } else {
                        add_prod_signed(b, &q_sl, &y_base, &c_p_out, false, c0, h, &p_add, dirty);
                    }
                    b.free_n(&p_a);
                    b.free_n(&q_pad);
                } else {
                    let ez_a = b.alloc_n(4);
                    let tmp_a = b.alloc();
                    let g_and_a = b.alloc();
                    let p_a = b.alloc_n(extra_pool(b, cap, 0, 256));
                    b.begin();
                    v2_probe_pool(b, &c_col, &ez_a, ec_lim, Some(step0_ok), tmp_a, &p_a, dirty);
                    let pc_a = b.end();
                    b.play(&pc_a, false);
                    barrel_rot(b, &c_col, &ez_a, true);
                    barrel_rot(b, &q_sl, &ez_a, false);
                    mul_odd_small_exact(b, &q_sl, &c_col, None, g_and_a, c0, h, &p_a, dirty);
                    barrel_rot(b, &c_col, &ez_a, false);
                    b.play(&pc_a, true);
                    if tprev == 0 {
                        cadd_fast(b, y_ovf[0], &q_sl, &c_p_out, ti, c0, h, &p_a, dirty);
                    } else {
                        add_prod_signed(b, &q_sl, &y_base, &c_p_out, false, c0, h, &p_a, dirty);
                    }
                    b.free_n(&p_a);
                    b.free(g_and_a);
                    b.free(tmp_a);
                    b.free_n(&ez_a);
                }
            }
            if !keep_cp {
                b.cx(step0_ok, m_par_col);
                let p_ac = b.alloc_n(extra_pool(b, cap, ac_res, 64));
                compute_c_from_bd(b, &c_p_out, &a_col, &c_col, m_par_col, step0_ok, m_lim, c0, h, &p_ac, dirty);
                b.free_n(&p_ac);
                b.cx(step0_ok, m_par_col);
                b.free_n(&c_p_out);
            } else {
                c_p_kept = c_p_out;
            }
        }

        let g_and = b.alloc();

        // Step B: ONE direct map_cp with (q_sl = t_{jp}, y_short = t_j) — exact-integer when cheaper!
        {
            let cap = lehmer_q_cap();
            let mut map_dirty: Vec<QubitId> = dirty.to_vec();
            if map_dirty.len() < a_len + ti.max(emax) + 2 && q_reg.len() > ti {
                map_dirty.extend_from_slice(&q_reg[ti..]);
            }
            let free_b = cap.saturating_sub(b.live as usize);
            if should_use_map_cp_exact(a_len, ti, y_short.len(), emax, tail, free_b, map_dirty.len()) {
                let z_pad = b.alloc_n(ti);
                let p_map = b.alloc_n(extra_pool(b, cap, 0, 256).max(1));
                map_cp_exact_g(b, &r_sl, &z_pad, &q_sl, y_short, &c_col, m_par_col, step0_ok, g_and, c0, h, &p_map, &map_dirty);
                b.free_n(&p_map);
                b.free_n(&z_pad);
            } else {
                let emax_col = if (b.live as usize + (if emax <= 15 { 5 } else { 6 }) + emax) <= cap {
                    emax
                } else {
                    let e5 = cap.saturating_sub(b.live as usize + 6);
                    if e5 >= 16 { e5.min(emax) } else { cap.saturating_sub(b.live as usize + 5).min(15).min(emax).max(12) }
                };
                let ez_w = if emax_col <= 15 { 4usize } else { 5usize };
                let ez = b.alloc_n(ez_w);
                let tmp = b.alloc();
                let z_pad = b.alloc_n(emax_col);
                let mut z_ext = Vec::with_capacity(a_len + emax_col);
                z_ext.extend_from_slice(&r_sl);
                z_ext.extend_from_slice(&z_pad);
                let p_map = b.alloc_n(extra_pool(b, cap, 0, 256));
                map_cp_fast_g(b, &z_ext, &q_sl, y_short, &c_col, m_par_col, step0_ok, emax_col, tail, &ez, tmp, g_and, c0, h, &p_map, &map_dirty);
                b.free_n(&p_map);
                b.free_n(&z_pad);
                b.free(tmp);
                b.free_n(&ez);
            }
        }

        if tprev >= 1 {
            y_ovf = b.alloc_n(b_step);
        }
        y_sl.extend_from_slice(&y_base);
        y_sl.extend_from_slice(&y_ovf);

        // Step C: y_ext: t_j -> t_{jp-1} = ((-1)^{m_par_p} * t_j + a_col * t_{jp}) / c_col
        {
            let y_pad = b.alloc_n(b_step);
            let mut y_ext = Vec::with_capacity(ti + b_step);
            y_ext.extend_from_slice(&y_sl);
            y_ext.extend_from_slice(&y_pad);
            let p_c = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, 256).max(1));

            b.cx(step0_ok, m_par_col);
            neg_mod2k_pool(b, &y_ext, Some(m_par_col), &p_c, dirty);
            b.cx(step0_ok, m_par_col);

            add_prod_signed(b, &y_ext, &q_sl, &a_col, false, c0, h, &p_c, dirty);

            b.x(step0_ok);
            b.cx(step0_ok, c_col[0]);
            b.x(step0_ok);
            div_exact_inplace(b, &y_ext, &c_col, ti, c0, h, &p_c, dirty);
            swap_rotate_left(b, &y_ext, b_step);
            b.x(step0_ok);
            b.cx(step0_ok, c_col[0]);
            b.x(step0_ok);

            b.free_n(&p_c);
            b.free_n(&y_pad);
        }

        b.free(g_and);
    }
    let lp_s24 = if audit { b.reset_local_peak() } else { 0 };

    {
        let p_nz = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, b_step));
        nz_probe_pool(b, &c_col, step0_ok, None, &p_nz, dirty);
        b.free_n(&p_nz);
    }
    b.free(step0_ok);
    {
        stage5_reverse_euclid_uncompute_cp(
            b, &q_sl, &y_sl, tprev, b_step, m_lim, &a_col, &c_col,
            if c_p_kept.is_empty() { None } else { Some(&c_p_kept) },
            m_par_col, c0, h, &[], dirty,
        );
    }
    let lp_s5 = if audit { b.reset_local_peak() } else { 0 };
    if audit && lp_s11.max(lp_s24).max(lp_s5) as usize >= cap.saturating_sub(2) {
        eprintln!("  [AUDIT INV t={tprev}->{ti} B={b_step} w={w}] s11={lp_s11} s24={lp_s24} s5={lp_s5}");
    }

    b.free_n(&c_p_kept);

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
    ring: &[QubitId],
    q_reg: &[QubitId],
    q0_bits: usize,
    emax: usize,
    tail: usize,
    sign_lane: QubitId,
    m_bit_out: QubitId,
    dirty: &[QubitId],
) {
    let spec = SwitchSpec { w_ck: 30, guard_ck: 3, q0_bits, emax, tail, k_ex: None, split_l: 0, s1_aw: 0 };
    switch_midpoint_256_spec(b, ring, q_reg, spec, sign_lane, m_bit_out, dirty);
}

pub fn switch_midpoint_256_spec(
    b: &mut B,
    ring: &[QubitId],
    q_reg: &[QubitId],
    spec: SwitchSpec,
    sign_lane: QubitId,
    m_bit_out: QubitId,
    dirty: &[QubitId],
) {
    let (w_ck, guard_ck, q0_bits, emax, tail) = (spec.w_ck, spec.guard_ck, spec.q0_bits, spec.emax, spec.tail);
    let y_hi_len = spec.k_ex.unwrap_or(q0_bits + emax);
    assert!(y_hi_len >= q0_bits);
    let cap = lehmer_q_cap();
    let audit = lehmer_peak_audit();
    if audit { b.reset_local_peak(); }

    let r_sl: Vec<QubitId> = ring[0..128].to_vec();
    let y_sl: Vec<QubitId> = (0..128).map(|k| ring[255 - k]).collect();
    let q_sl: Vec<QubitId> = q_reg[0..128].to_vec();

    let c0 = b.alloc();
    let h = b.alloc();
    let b_sw = b.alloc();

    let y_hi_s1 = if spec.split_l > 0 { cap.saturating_sub(652).clamp(y_hi_len, 24) } else { y_hi_len };
    let emax_s1 = if spec.split_l > 0 { 21usize.min(y_hi_s1) } else { emax.min(y_hi_s1).min(31) };
    let ez_w1 = if emax_s1 <= 15 { 4usize } else { 5usize };
    let mut y_hi = b.alloc_n(y_hi_s1);
    {
        let ez = b.alloc_n(ez_w1);
        let tmp = b.alloc();
        let p_sw = b.alloc_n(extra_pool(b, cap, 0, 256));
        let mut y_ext = Vec::with_capacity(128 + y_hi_s1);
        y_ext.extend_from_slice(&y_sl);
        y_ext.extend_from_slice(&y_hi);

        map_cp_fast_one_g(b, &y_ext, &r_sl, &q_sl, None, emax_s1, tail, &ez, tmp, None, c0, h, &p_sw, dirty);
        b.free_n(&p_sw);
        b.free(tmp);
        b.free_n(&ez);
    }
    let pk1 = if audit { b.reset_local_peak() } else { 0 };

    // Free top y_hi[q0_bits..y_hi_s1] (clean |0>!) BEFORE Step 2!
    let y_hi_extra = y_hi.split_off(q0_bits);
    b.free_n(&y_hi_extra);

    {
        let p_mcx = b.alloc_n(extra_pool(b, cap, 0, q0_bits));
        let mut ctrls = Vec::with_capacity(q0_bits);
        for &q in &y_hi[..q0_bits] { b.x(q); ctrls.push(q); }
        mcx_pool(b, &ctrls, b_sw, &p_mcx, dirty);
        for &q in &y_hi[..q0_bits] { b.x(q); }
        b.free_n(&p_mcx);
    }
    b.cx(b_sw, sign_lane);
    b.cx(sign_lane, m_bit_out);

    b.x(b_sw);
    let (pk2a, pk2b) = switch_delta0_div_and_erase(b, &r_sl, &y_sl, &q_sl, y_hi, b_sw, spec, c0, h, dirty, audit);
    b.x(b_sw);

    {
        let emax_s3 = if spec.split_l > 0 { cap.saturating_sub(652).clamp(emax, 21) } else { emax };
        let ez_w3 = if emax_s3 <= 15 { 4usize } else { 5usize };
        let ez = b.alloc_n(ez_w3);
        let tmp = b.alloc();
        let q_v2 = b.alloc_n(emax_s3);
        let p_sw = b.alloc_n(extra_pool(b, cap, 0, 256));
        let mut q_ext = Vec::with_capacity(128 + emax_s3);
        q_ext.extend_from_slice(&q_sl);
        q_ext.extend_from_slice(&q_v2);
        map_cp_fast_one_g(b, &q_ext, &y_sl, &r_sl, Some(b_sw), emax_s3, tail, &ez, tmp, None, c0, h, &p_sw, dirty);
        b.free_n(&p_sw);
        b.free_n(&q_v2);
        b.free(tmp);
        b.free_n(&ez);
        cswap_regs(b, b_sw, &r_sl, &q_sl);
        cswap_regs(b, b_sw, &y_sl, &q_sl);
    }
    let pk3 = if audit { b.reset_local_peak() } else { 0 };

    {
        let guard = guard_ck;
        let u_ck = b.alloc_n(w_ck + guard);
        let p_sw = b.alloc_n(extra_pool(b, cap, 0, 256));
        b.begin();
        top_prod_acc_signed_zero_out(b, &u_ck, &y_sl, &r_sl, 256 - w_ck - guard, false, c0, h, &p_sw, dirty);
        for &q in &u_ck { b.x(q); }
        let u_rec = b.end();
        b.play(&u_rec, false);
        b.x(b_sw);
        ge_probe_pool(b, &u_ck[guard..], &q_sl[128 - w_ck..128], b_sw, None, c0, &p_sw, dirty);
        b.play(&u_rec, true);
        b.free_n(&p_sw);
        b.free_n(&u_ck);
    }
    let pk4 = if audit { b.reset_local_peak() } else { 0 };
    if audit {
        eprintln!(
            "  [AUDIT SW_256 q0={q0_bits} yhi={y_hi_len} emax={emax} wck={w_ck} spL={} aw={}] s1={pk1} s2a={pk2a} s2b={pk2b} s3={pk3} s4={pk4}",
            spec.split_l, spec.s1_aw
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
        switch_midpoint_256(b, ring, &q_reg, 22, 21, last.tail, sign_lane, m_bit_out, dirty);
    } else {
        b.begin();
        switch_midpoint_256(b, ring, &q_reg, 22, 21, last.tail, sign_lane, m_bit_out, dirty);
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
        h_col_256_cfg(b, ring, &q_reg, cs, sign_lane, dirty, cfg.inv_s0[idx], cfg.b1_acc_w);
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
    let pl_s0 = pl_sched.iter().map(|c| Step0Mode::TopSlice { w0: pl_w0_stock(c.tprev) }).collect();
    let inv_s0 = inv_sched.iter().map(|c| Step0Mode::TopSlice { w0: inv_w0_stock(c.tprev) }).collect();
    LehmerCfg {
        name: "stock".to_string(),
        cap: lehmer_q_cap(),
        pl_sched,
        inv_sched,
        pl_s0,
        inv_s0,
        sw_pl: SwitchSpec { w_ck: 20, guard_ck: 3, q0_bits: 18, emax: 20, tail: 31, k_ex: Some(20), split_l: 0, s1_aw: 0 },
        sw_256: SwitchSpec { w_ck: 20, guard_ck: 3, q0_bits: 19, emax: 21, tail: 31, k_ex: Some(21), split_l: 0, s1_aw: 0 },
        b1_acc_w: 28,
        b1_we: 32,
        low_probe_max: 20,
        pl_lzt_hi: 17,
    }
}

fn env_usize(key: &str) -> Option<usize> {
    std::env::var(key).ok().and_then(|v| v.trim().parse().ok())
}

fn opt_switch_qy_v6(s: usize, max_q: usize) -> (usize, usize) {
    if s >= 2 * max_q + 2 {
        return (max_q, max_q + 2);
    }
    let q0 = (s.saturating_sub(1) / 2).clamp(12, max_q);
    let y_hi = (s.saturating_sub(q0)).min(max_q + 2).max(q0);
    (q0, y_hi)
}

/// Optimal 2-stage switch parameters `(q0_bits, split_l, s1_aw, y_hi_len, emax)` for budget `cap_eff`
/// (`cap_eff = cap` for `SW_PL` base=647, `cap + 1` for `SW_256` base=646), calibrated on 25,000 walks
/// with `g_and = acc[0]` at `k == 0` (`s1 = 648 + q0 + s1_aw`, `s2 = 652 + L + y_hi` for `emax <= 15`)!
fn opt_switch_2stage(cap_eff: usize, max_q: usize) -> (usize, usize, usize, usize, usize) {
    match cap_eff {
        686.. => (19.min(max_q), 10, (cap_eff - 667).min(20), 21, 18),
        685   => (19.min(max_q), 10, 18, 21, 18),
        684   => (18.min(max_q), 9,  18, 21, 18),
        683   => (18.min(max_q), 9,  17, 20, 18),
        682   => (18.min(max_q), 10, 16, 19, 18),
        681   => (18.min(max_q), 10, 15, 19, 15),
        680   => (18.min(max_q), 10, 14, 18, 15),
        679   => (17,            10, 14, 17, 15),
        678   => (16,             9, 14, 17, 15),
        677   => (15,             9, 14, 16, 15),
        676   => (15,             8, 13, 16, 15),
        675   => (15,             8, 12, 15, 15),
        674   => (14,             8, 12, 14, 15),
        _     => (13,             7, 12, 14, 15),
    }
}

/// Closed-form sub-720 configuration generator calibrated to EXACT `sub685-super-v6` peaks (`<= cap`, 674..=720).
/// Combines `v6` exact kernels (`top_prod_acc_signed_zero_out`, `*_probe_pool`, radix-4 odd mul/div, deferred `y_ovf`)
/// with `p_reg = 258`, tucked-`q0` `BSearch`, `div_rem_inplace`, deferred `l_pad_b1`/`SW_PL` Step 4, and 2-Stage Switch!
pub fn auto_cfg(cap: usize) -> LehmerCfg {
    let emax = env_usize("LEHMER_EMAX").unwrap_or_else(|| {
        if cap >= 685 { 22 } else { 19 }
    });
    let tail = env_usize("LEHMER_TAIL").unwrap_or(31);
    let b1_acc_w = env_usize("LEHMER_ACC").unwrap_or(30);
    let b1_we = env_usize("LEHMER_WE").unwrap_or_else(|| {
        if cap >= 685 { 34 } else { 28 }
    });
    let low_probe_max = env_usize("LEHMER_LOW_PROBE").unwrap_or_else(|| {
        if cap >= 701 { 20 } else if cap >= 690 { 18 } else if cap >= 685 { 17 } else { 15 }
    });
    let pl_lzt_hi = env_usize("LEHMER_PL_LZT_HI").unwrap_or(19);
    let w_slack = env_usize("LEHMER_W_SLACK").unwrap_or(0);
    let bs_w0_thresh = env_usize("LEHMER_BS_W0");
    let bs_q0_thresh = env_usize("LEHMER_BS_Q0");
    let use_bsearch_env = env_usize("LEHMER_BSEARCH").unwrap_or(1) != 0;

    // 1. Midpoint switches (single-stage when cap_eff >= 690; 2-stage LSB-to-MSB erasure when cap_eff <= 689!)
    let build_sw = |cap_eff: usize, max_q: usize, allow_env: bool| -> SwitchSpec {
        let use_2s = env_usize("LEHMER_SW_2STAGE").map(|v| v != 0).unwrap_or(cap_eff <= 689);
        let guard_ck = if cap_eff >= 695 { 3 } else { 2 };
        // Deferred s4 peaks at 647 + w_ck + guard_ck (0 `one` qubit in v6!)
        let w_ck_def = cap_eff.saturating_sub(647 + guard_ck).clamp(18, 22);
        let w_ck = if allow_env { env_usize("LEHMER_W_CK").unwrap_or(w_ck_def) } else { w_ck_def };
        if use_2s {
            let (mut q0, mut sp_l, mut s1_aw, mut yhi, mut sw_em) = opt_switch_2stage(cap_eff, max_q);
            if allow_env {
                if let Some(ov) = env_usize("LEHMER_SW_Q") { q0 = ov; }
                if let Some(ov) = env_usize("LEHMER_SW_SPLIT_L") { sp_l = ov; }
                if let Some(ov) = env_usize("LEHMER_SW_S1_AW") { s1_aw = ov; }
                if let Some(ov) = env_usize("LEHMER_SW_YHI") { yhi = ov; }
                if let Some(ov) = env_usize("LEHMER_SW_EMAX") { sw_em = ov; }
            }
            SwitchSpec { w_ck, guard_ck, q0_bits: q0, emax: sw_em, tail, k_ex: Some(yhi), split_l: sp_l, s1_aw }
        } else {
            let s_bud = cap_eff.saturating_sub(653);
            let (mut q0, mut yhi) = opt_switch_qy_v6(s_bud, max_q);
            if allow_env {
                if let Some(ov) = env_usize("LEHMER_SW_Q") { q0 = ov; }
                if let Some(ov) = env_usize("LEHMER_SW_YHI") { yhi = ov; }
            }
            let sw_em = if allow_env {
                env_usize("LEHMER_SW_EMAX").unwrap_or_else(|| yhi.min(if cap_eff >= 700 { 20 } else { 19 }))
            } else {
                yhi.min(if cap_eff >= 700 { 21 } else { 20 })
            };
            SwitchSpec { w_ck, guard_ck, q0_bits: q0, emax: sw_em, tail, k_ex: Some(yhi), split_l: 0, s1_aw: 0 }
        }
    };
    let sw_pl = build_sw(cap, 21, true);
    let sw_256 = build_sw(cap + 1, 22, false);

    let pick_step0 = |tprev: usize, ti: usize, b_step: usize, is_pl: bool| -> (usize, Step0Mode) {
        let lpad_s10 = if is_pl && b_step >= 2 { b_step - 1 } else { 0 };
        let kp_s10 = if is_pl && tprev <= low_probe_max && ti > low_probe_max { 1 } else { 0 };
        let base_s10 = (if is_pl { 533 } else { 531 }) + ti + lpad_s10 + kp_s10;
        let q0_st = if is_pl { pl_q0_stock(tprev) } else { inv_q0_stock(tprev) };
        let w0_st = if is_pl { pl_w0_stock(tprev) } else { inv_w0_stock(tprev) };

        let mut q0_p = q0_st.max(if tprev < 114 { 22 } else { 21 });
        let mut w0_p = w0_st.max(26);
        let fused_ok = base_s10 + 2 + q0_st + 2 * w0_st <= cap;
        let eff_base = if fused_ok { base_s10 + 2 } else { base_s10 };
        while eff_base + q0_p + 2 * w0_p > cap {
            if w0_p > q0_p + 2 {
                w0_p -= 1;
            } else if q0_p > 8 && (eff_base + q0_p + 2 * w0_p == cap + 1 || q0_p >= w0_p - 1) {
                q0_p -= 1;
            } else if w0_p > 8 {
                w0_p -= 1;
            } else {
                q0_p = q0_p.saturating_sub(1);
                break;
            }
        }

        let w0_min_ok = bs_w0_thresh.unwrap_or(22);
        let q0_min_ok = bs_q0_thresh.unwrap_or(20);
        let b2_tail_on = env_usize("LEHMER_B2_TAIL").unwrap_or(1) != 0;
        let allow_b_alt = b_step == 1 || (b_step == 2 && b2_tail_on);
        if !allow_b_alt || tprev == 0 || !use_bsearch_env || (w0_p >= w0_min_ok && q0_p >= q0_min_ok) {
            return (q0_p, Step0Mode::TopSlice { w0: w0_p });
        }

        // Option A2: Tucked-q0 TopSlice! Peak: (541 PL / 539 INV) + ti + 2*w0 (B=1), +3 Q (+lpad_s10) for B=2,
        // independent of q0_bits up to 21! Replaces BSearch across ~14-16 more columns per traversal!
        let use_tt_env = env_usize("LEHMER_TOPSLICE_TUCK").unwrap_or(1) != 0;
        let b2_tt_extra = if b_step == 2 { 3usize + lpad_s10 } else { 0usize };
        let base_tt = (if is_pl { 541 } else { 539 }) + b2_tt_extra + ti;
        let max_q_tt = if is_pl { cap.saturating_sub((if b_step == 2 { 531 } else { 528 }) + tprev).min(21) } else { 21 };
        if use_tt_env && tprev >= 21 && max_q_tt >= q0_min_ok && cap >= base_tt + 2 * w0_min_ok {
            // Reserve >= 8 clean andc pool qubits for TopSliceTucked's 4 top_prod_acc_signed calls (w0_tt=22 already allows q0_tt=21!)
            let w0_tt_max = (cap - base_tt) / 2;
            let w0_tt = ((cap - base_tt).saturating_sub(6) / 2).max(w0_min_ok).min(w0_tt_max).min(26);
            let q0_tt = max_q_tt.min(w0_tt.saturating_sub(1)).min(21);
            if q0_tt >= q0_min_ok && w0_tt >= w0_min_ok {
                return (q0_tt, Step0Mode::TopSliceTucked { w0: w0_tt });
            }
        }

        // Option B1: standard untucked step0_bsearch_advance ONLY when q0 >= q0_min_ok & acc_w == bs_acc_cap
        let bs_acc_cap = env_usize("LEHMER_BS_ACC").unwrap_or(30);
        let b2_u_extra = if b_step == 2 { 3usize + lpad_s10 } else { 0usize }; // +1 ti, +1 y_ovf, +1 rev s0_ok (+1 lpad PL)
        let base_u = (if is_pl { 524 } else { 522 }) + b2_u_extra + tprev;
        let max_q0_u = if is_pl { (cap.saturating_sub((if b_step == 2 { 528 } else { 525 }) + tprev) / 2).min(21) } else { 21 };
        if cap >= base_u + q0_min_ok + bs_acc_cap && max_q0_u >= q0_min_ok {
            let rem_u = cap - base_u;
            let q0_u = (rem_u - bs_acc_cap).min(21).min(max_q0_u);
            let acc_u = (rem_u - q0_u).min(bs_acc_cap);
            return (q0_u, Step0Mode::BSearch { acc_w: acc_u });
        }

        // Option B2: Tucked-q0 step0_bsearch_advance!
        // B=1 peak: (529 PL / 527 INV) + tprev + acc_w (lzt_w=4, q0<=17) or +1 (lzt_w=5, q0=18..21).
        // B=2 peak: +4 Q (+1 lpad PL), lzt_w=4 covers q0<=18, lzt_w=5 covers q0=19..21!
        let b2_t_extra = if b_step == 2 { 4usize + lpad_s10 } else { 0usize };
        let base_t4 = (if is_pl { 529 } else { 527 }) + b2_t_extra + tprev;
        let q0_w4_max = if b_step == 2 { 18usize } else { 17usize };
        let max_q_pl = if is_pl { cap.saturating_sub((if b_step == 2 { 531 } else { 528 }) + tprev) } else { 21 };
        if cap >= base_t4 + 16 {
            let acc_4 = (cap - base_t4).min(bs_acc_cap);
            let acc_5 = cap.saturating_sub(base_t4 + 1).min(bs_acc_cap);
            let min_buf5 = if b_step == 2 { 2usize } else { 3usize };
            if acc_5 >= 24 && max_q_pl >= q0_w4_max + 1 {
                let q0_hi = 21usize.min(max_q_pl).min(acc_5.saturating_sub(min_buf5));
                if q0_hi >= q0_w4_max + 1 {
                    return (q0_hi, Step0Mode::BSearch { acc_w: acc_5 });
                }
            }
            let min_buf4 = if b_step == 2 { 1usize } else { 2usize };
            let q0_t = q0_w4_max.min(acc_4.saturating_sub(min_buf4)).min(max_q_pl).max(12);
            return (q0_t, Step0Mode::BSearch { acc_w: acc_4 });
        }

        (q0_p, Step0Mode::TopSlice { w0: w0_p })
    };

    let b2_tail_on = env_usize("LEHMER_B2_TAIL").unwrap_or(1) != 0;
    let mut pl_sched = Vec::new();
    let mut pl_s0 = Vec::new();
    let mut cur = 0usize;
    let pl_b3_fits = |c_pos: usize| -> bool {
        if c_pos + 3 > 128 { return false; }
        let ti = c_pos + 3;
        let kp_pen = if c_pos <= low_probe_max { 1 } else { 0 };
        (ti + 3 * (26 + w_slack) + 556 + kp_pen) <= cap
            && (529 + ti + 18 + emax + kp_pen) <= cap
            && (530 + ti + 43 + kp_pen) <= cap
            && (533 + ti + 2 + 22 + 50 + kp_pen) <= cap
    };
    while cur < 128 {
        let mut chosen = None;
        // M25_plB4_t0+2: w_eff >= B + 25 (+2 at tprev==0) cuts S1.1 truncation misses 16x (16/200k -> 1/200k, PL=0/200k!)
        let tiers: [(usize, usize, usize, usize, usize); 4] = [
            (5, 7, 607, 31, 28),
            (4, 6, 589, 30, 26),
            (3, 4, 556, 29, 26),
            (2, 3, 546, 24, 21),
        ];
        for &(bs, ml, c_b, w_pref, w_min) in &tiers {
            if cur + bs > 128 { continue; }
            let ti = cur + bs;
            let t0_pen = if cur == 0 { bs } else { 0 };
            let kp_pen = if cur <= low_probe_max { 1 } else { 0 };
            if bs == 2 && cur >= 1 && b2_tail_on {
                // Zero-u_hi/zero-v_hi exact 7+8-predicate PL B=2 S1.1 + deferred l_pad_hi + lean Stage 5:
                // Zero-leak floor: w_pl >= 34 (0/500k bit-exact oracle misses -> Q >= 701 is 100% B=2 to 128;
                // Q=685..700 switches only the tightest tail bits to B=1 with b1_we=34!).
                let b2_pl_min_w = env_usize("LEHMER_B2_PL_MIN_WPL").unwrap_or(34);
                if 557 + ti + kp_pen <= cap && 539 + ti + b2_pl_min_w + kp_pen <= cap {
                    let w = (cap.saturating_sub(538 + ti + kp_pen)).min(w_pref).max(20);
                    chosen = Some((2, 3, w));
                    break;
                }
            }
            if bs == 3 && b2_tail_on && (cur & 1) == 0 && !pl_b3_fits(cur + 3) && (557 + (cur + 2) + kp_pen <= cap) && (539 + (cur + 2) + env_usize("LEHMER_B2_PL_MIN_WPL").unwrap_or(34) + kp_pen <= cap) {
                // Align B=3 -> B=2 handoff onto even `cur` so the entire PL tail to 128 tiles cleanly in B=2 (ZERO B=1 cols!)
                continue;
            }
            let t0_w = if cur == 0 { 2usize } else { 0usize }; // +2 at tprev==0 compensates 1-bit shift loss + large q0
            let wp = w_pref + t0_w;
            let wm = w_min + t0_w;
            let need_min = ti + 3 * (wm + w_slack) + c_b + t0_pen + kp_pen;
            if need_min <= cap {
                let w_max = (cap - ti - c_b - t0_pen - kp_pen) / 3;
                let w = w_max.min(wp).max(wm);
                let s24_est = 529 + ti + 6 * bs + emax + kp_pen;
                let step_a_est = if bs == 2 { 540 + ti + kp_pen } else { 530 + ti + 13 * bs + ml + kp_pen };
                let s0_ok = 533 + ti + (bs - 1) + 22 + 2 * 25 + kp_pen <= cap;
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

    let mut inv_sched = Vec::new();
    let mut inv_s0 = Vec::new();
    let b2_tail_inv = env_usize("LEHMER_B2_TAIL").unwrap_or(1) != 0;
    let mut cur = 0usize;
    while cur < 128 {
        let mut chosen = None;
        // M25_plB4_t0+2: w_eff >= B + 25 (+2 at tprev==0 -> w=35 on B=7 col 0, eliminating shots 6548 & 6962!)
        let tiers: [(usize, usize, usize, usize, usize); 6] = [
            (7, 10, 588, 33, 32),
            (6, 9, 578, 32, 30),
            (5, 7, 569, 31, 29),
            (4, 6, 561, 30, 28),
            (3, 4, 552, 29, 27),
            (2, 3, 544, 24, 21),
        ];
        let inv_b3_fits = |c_pos: usize| -> bool {
            if c_pos + 3 > 128 { return false; }
            let ti = c_pos + 3;
            let lzt_m = (if c_pos < 64 { 22usize } else { 19usize }).min(c_pos.max(1).saturating_sub(1));
            (527 + ti + 34) <= cap
                && (524 + ti + 28) <= cap
                && (ti + 2 * (27 + w_slack) + 552) <= cap
                && (532 + ti + 9 + 2 * (27 + w_slack) + lzt_m) <= cap
                && (531 + ti + 69) <= cap
        };
        for &(bs, ml, c_b, w_pref, w_min) in &tiers {
            if cur + bs > 128 { continue; }
            let ti = cur + bs;
            let lzt_m = (if cur < 64 { 22usize } else { 19usize }).min(cur.max(1).saturating_sub(1));
            let step_a_pk = if bs == 2 { 531 + ti } else { 527 + ti + 10 * bs + ml };
            let s5_pk = 524 + ti + 8 * bs + ml;
            if step_a_pk > cap || s5_pk > cap { continue; }
            if bs == 2 && cur >= 1 && b2_tail_inv {
                // Zero-u_hi/zero-v_hi exact 7-predicate B=2 S1.1 + tucked TopSlice / BSearch Step 0:
                // Zero-leak floor: w_eu >= 28 (0/300k bit-exact oracle misses -> Q >= 690 is 100% B=2 to 128!).
                let b2_inv_min_w = env_usize("LEHMER_B2_INV_MIN_WEU").unwrap_or(28);
                if 534 + ti + b2_inv_min_w <= cap && 531 + ti <= cap && 543 + ti <= cap {
                    let w = (cap.saturating_sub(534 + ti)).min(w_pref).max(20);
                    chosen = Some((2, 3, w));
                    break;
                }
            }
            if bs == 3 && b2_tail_inv && (cur & 1) == 0 && !inv_b3_fits(cur + 3) && (534 + (cur + 2) + env_usize("LEHMER_B2_INV_MIN_WEU").unwrap_or(28) <= cap) {
                // Align B=3 -> B=2 handoff onto even `cur` so the entire tail to 128 tiles cleanly in B=2 (ZERO B=1 cols!)
                continue;
            }
            let t0_w = if cur == 0 { 2usize } else { 0usize };
            let wp = w_pref + t0_w;
            let wm = w_min + t0_w;
            let need_p1 = ti + 2 * (wm + w_slack) + c_b;
            let need_uv = 532 + ti + 3 * bs + 2 * (wm + w_slack) + lzt_m;
            let s0_ok = 531 + ti + 21 + 2 * 24 <= cap;
            if need_p1 <= cap && need_uv <= cap && s0_ok {
                let w_max_p1 = (cap - ti - c_b) / 2;
                let w_max_uv = cap.saturating_sub(532 + ti + 3 * bs + lzt_m) / 2;
                let w = w_max_p1.min(w_max_uv).min(wp).max(wm);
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
    use super::pointadd_frogdrop::modadd_cl;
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
        let p_pad = b.alloc_n(2);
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

    // Free all 3 clean |0> flags before sq_modp_fast so b.live == 512 (512 + 171 = 683 <= 685 -> sq_modp_fast ON at Q=685!)
    b.free(m_bit);
    b.free(sign_lane);
    b.free(refl_x);

    sq_modp_fast(b, &x, &y);
    for _ in 0..3 {
        cl_op(b, &x, &ox, true, &y);
    }

    let refl_x = b.alloc();
    let sign_lane = b.alloc();
    let m_bit = b.alloc();

    b.cx(x[255], refl_x);
    ctrl_neg_nm(b, &x, Some(refl_x), &y);

    let t2b = b.tof;
    f_self_dual_inv_256_cfg(b, &x, sign_lane, m_bit, cfg, &y, false);
    let t3 = b.tof;

    ctrl_neg_nm(b, &y, Some(m_bit), &x);
    ctrl_neg_nm(b, &y, Some(refl_x), &x);

    {
        let p_pad = b.alloc_n(2);
        let mut p_reg = y.clone();
        p_reg.extend_from_slice(&p_pad);
        f_self_dual_pl_inv_cfg(b, &x, &p_reg, sign_lane, m_bit, cfg);
        b.free_n(&p_pad);
    }
    let t4 = b.tof;

    if std::env::var("LEHMER_PROF").is_ok() {
        eprintln!(
            "=== BREAKDOWN [{} cap={}]: T1={} | T2={} | T3={} | T4={} | peak={} ===",
            cfg.name, cfg.cap, t1 - t0, t2 - t1, t3 - t2b, t4 - t3, b.peak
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

/// Exact 1.0-T/bit addition/subtraction of a 128-bit compile-time constant into `out`,
/// loading chunks into clean `pool` wires (0 Toffolis to load/clear, 1.0 T/bit add).
fn add_const_u128_pool(
    b: &mut B,
    out: &[QubitId],
    val: u128,
    sub: bool,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    if val == 0 || out.is_empty() { return; }
    let chunk_w = (pool.len() / 2).clamp(1, 32);
    let mut bit = 0usize;
    while bit < 128 && bit < out.len() {
        let w = chunk_w.min(128 - bit).min(out.len() - bit);
        let slice = (val >> bit) & if w == 128 { u128::MAX } else { (1u128 << w) - 1 };
        if slice != 0 {
            let cw = &pool[..w];
            let p_sub = &pool[w..];
            for i in 0..w {
                if ((slice >> i) & 1) == 1 { b.x(cw[i]); }
            }
            add_uncontrolled_tail(b, sub, &out[bit..bit + w], cw, &out[bit + w..], c0, h, p_sub, dirty);
            for i in 0..w {
                if ((slice >> i) & 1) == 1 { b.x(cw[i]); }
            }
        }
        bit += w;
    }
}

/// Exact zero-initialized 64-bit square `out[0..128] <- w^2` (`out` MUST be `|0>` on entry, `out.len() >= 130`):
/// Uses the exact signed-binary half-triangle identity `w^2 = sum_{j=1}^{63} (2*w_j-1)*2^j*w[0..j] + 2^64*w - Q(w)`
/// with a 0-Toffoli `+2^{2j}` running bias so every row has `nt == 2` (1 T) and lends `out[2j+2..]` as clean `andc`!
fn add_sq64_zero_out(
    b: &mut B,
    out: &[QubitId],
    w: &[QubitId],
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    assert_eq!(w.len(), 64);
    assert!(out.len() >= 130 && pool.len() >= 32);
    let ol = out.len();
    for j in 1..64usize {
        // By induction, S_{j-1} < (2/3)*4^j < 2^{2j}, so out[2j] is guaranteed |0>!
        b.x(out[2 * j]);
        let tl = &out[2 * j..2 * j + 2];
        let mut lp: Vec<QubitId> = Vec::with_capacity(pool.len() + (ol - (2 * j + 2)));
        lp.extend_from_slice(pool);
        lp.extend_from_slice(&out[2 * j + 2..ol]);
        let andc = &lp[..lp.len().min(j)];
        b.x(w[j]);
        b.cx(w[j], c0);
        add_signed_tail(b, w[j], c0, &out[j..2 * j], &w[0..j], tl, h, &[], dirty, andc);
        b.cx(w[j], c0);
        b.x(w[j]);
    }
    // + 2^{64} * w
    add_uncontrolled_tail(b, false, &out[64..128], w, &out[128..ol], c0, h, pool, dirty);
    // - Q(w) = - sum_{j=0}^{63} w_j * 4^j (split into two 63-bit halves using 31 clean |0> wires from pool[..31])
    let zeros = &pool[..31];
    let p_q = &pool[31..];
    let mut q_lo: Vec<QubitId> = Vec::with_capacity(63);
    for j in 0..32usize {
        q_lo.push(w[j]);
        if j < 31 { q_lo.push(zeros[j]); }
    }
    add_uncontrolled_tail(b, true, &out[0..63], &q_lo, &out[63..ol], c0, h, p_q, dirty);
    let mut q_hi: Vec<QubitId> = Vec::with_capacity(63);
    for j in 0..32usize {
        q_hi.push(w[32 + j]);
        if j < 31 { q_hi.push(zeros[j]); }
    }
    add_uncontrolled_tail(b, true, &out[64..127], &q_hi, &out[127..ol], c0, h, p_q, dirty);
    // Remove exact running bias sum_{j=1}^{63} 2^{2j} = (4^64 - 4) / 3 = 0x5555...5554
    const BIAS_SQ64: u128 = 0x5555_5555_5555_5555_5555_5555_5555_5554u128;
    add_const_u128_pool(b, out, BIAS_SQ64, true, c0, h, pool, dirty);
}

/// Exact zero-initialized 64x64 product `out[0..128] <- a * b_reg` (`out` MUST be `|0>` on entry, `out.len() >= 129`):
/// Uses signed-binary with a 0-Toffoli `+2^{63+k}` running bias so every row has `nt == 2` and lends `out[65+k..]`!
fn add_mul64_zero_out(
    b: &mut B,
    out: &[QubitId],
    a: &[QubitId],
    b_reg: &[QubitId],
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    assert_eq!(a.len(), 64);
    assert_eq!(b_reg.len(), 64);
    assert!(out.len() >= 129);
    let ol = out.len();
    for k in 1..64usize {
        let sh = k - 1;
        if k > 1 {
            b.cx(out[63 + k], out[64 + k]);
        }
        b.x(out[63 + k]);
        let tl = &out[63 + k..65 + k];
        let mut lp: Vec<QubitId> = Vec::with_capacity(pool.len() + (ol - (65 + k)));
        lp.extend_from_slice(pool);
        lp.extend_from_slice(&out[65 + k..ol]);
        let andc = &lp[..lp.len().min(64)];
        b.x(b_reg[k]);
        b.cx(b_reg[k], c0);
        add_signed_tail(b, b_reg[k], c0, &out[sh..sh + 64], a, tl, h, &[], dirty, andc);
        b.cx(b_reg[k], c0);
        b.x(b_reg[k]);
    }
    add_uncontrolled_tail(b, false, &out[63..127], a, &out[127..ol], c0, h, pool, dirty);
    b.x(b_reg[0]);
    csub_fast(b, b_reg[0], out, a, ol, c0, h, pool, dirty);
    b.x(b_reg[0]);
    // Remove bias 2^{127} - 2^{64} -> add +2^{64}, sub 2^{127}
    add_const_1_pool(b, &out[64..ol], None, false, pool, dirty);
    add_const_1_pool(b, &out[127..ol], None, true, pool, dirty);
}

/// Exact reversible modular addition `x <- (x + (v << sh)) mod p` (`x` in `[0, p)`, `0 <= (v << sh) < p`,
/// i.e. `sh + v.len() <= 255` or `(sh + v.len() == 256 && sh >= 33)`), using `p = 2^{256} - C` (`C = 2^{32} + 977`).
fn modadd_shifted_p(
    b: &mut B,
    x: &[QubitId],
    v: &[QubitId],
    sh: usize,
    sub: bool,
    cout: QubitId,
    hi_nz: QubitId,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    assert_eq!(x.len(), 256);
    let vl = v.len();
    if vl == 0 { return; }
    assert!(sh + vl <= 255 || (sh + vl == 256 && sh >= 33));
    assert!(pool.len() >= 34);
    const C_BITS: [usize; 7] = [0, 4, 6, 7, 8, 9, 32]; // C = 0x1_0000_03D1 = 2^32 + 977

    let do_add = |b: &mut B| {
        let mut x_full: Vec<QubitId> = Vec::with_capacity(257);
        x_full.extend_from_slice(x);
        x_full.push(cout);

        // 1. x_full <- x + (v << sh)
        add_uncontrolled_tail(b, false, &x[sh..sh + vl], v, &x_full[sh + vl..257], c0, h, pool, dirty);

        // 2. x_full += C (so cout == 1 iff x + (v << sh) >= p, and x[0..256] already equals x + (v << sh) - p!)
        let c_reg = &pool[..33];
        let p_c = &pool[33..];
        for &bit in &C_BITS { b.x(c_reg[bit]); }
        add_uncontrolled_tail(b, false, &x[0..33], c_reg, &x_full[33..257], c0, h, p_c, dirty);
        for &bit in &C_BITS { b.x(c_reg[bit]); }

        // 3. If cout == 0 (no wrap), subtract C back from x[0..256] (uncontrolled 1.0-T/bit via CNOT-loaded c_reg!)
        b.x(cout);
        for &bit in &C_BITS { b.cx(cout, c_reg[bit]); }
        add_uncontrolled_tail(b, true, &x[0..33], c_reg, &x[33..256], c0, h, p_c, dirty);
        for &bit in &C_BITS { b.cx(cout, c_reg[bit]); }
        b.x(cout);

        // 4. Uncompute cout = [x_new < (v << sh)] = [x_new[sh..256] < v]
        if sh + vl < 256 {
            nz_probe_pool(b, &x[sh + vl..256], hi_nz, None, pool, dirty);
            b.x(hi_nz);
            b.cx(hi_nz, cout);
            ge_probe_pool(b, &x[sh..sh + vl], v, cout, Some(hi_nz), c0, pool, dirty);
            b.x(hi_nz);
            nz_probe_pool(b, &x[sh + vl..256], hi_nz, None, pool, dirty);
        } else {
            b.x(cout);
            ge_probe_pool(b, &x[sh..256], v, cout, None, c0, pool, dirty);
        }
    };

    if !sub {
        do_add(b);
    } else {
        b.begin();
        do_add(b);
        let rec = b.end();
        b.play(&rec, true);
    }
}

/// Exact reversible modular addition `x <- (x +/- (v * 2^s)) mod p` for arbitrary compile-time shift `s`,
/// recursively folding bits `>= 256` via `2^{256} == C = 2^{32} + 2^{10} - 2^5 - 2^4 + 1 (mod p)`.
fn modadd_2pow_p(
    b: &mut B,
    x: &[QubitId],
    v: &[QubitId],
    s: usize,
    sub: bool,
    cout: QubitId,
    hi_nz: QubitId,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    if v.is_empty() { return; }
    if s < 256 {
        let cap_lo = if s >= 33 { 256 - s } else { 255 - s };
        let n_lo = v.len().min(cap_lo);
        if n_lo > 0 {
            modadd_shifted_p(b, x, &v[..n_lo], s, sub, cout, hi_nz, c0, h, pool, dirty);
        }
        if n_lo < v.len() {
            modadd_2pow_p(b, x, &v[n_lo..], s + n_lo, sub, cout, hi_nz, c0, h, pool, dirty);
        }
    } else {
        let sp = s - 256;
        // Precompute `chunk * C` (`cw + 33` Q) when pool allows >= 34 Q for modadd_shifted_p and chunking cuts modadd calls!
        let max_cw = pool.len().saturating_sub(67);
        if max_cw >= 2 && (v.len() <= max_cw || max_cw * 4 >= v.len()) {
            let mut pos = 0usize;
            while pos < v.len() {
                let mut cw = max_cw.min(v.len() - pos);
                let cur_sp = sp + pos;
                // Avoid tiny 1..8-bit spills over 256 when trimming cw avoids a 5-term recursive split!
                if cur_sp < 256 - 33 && cur_sp + cw + 33 > 256 && cur_sp + cw + 33 <= 256 + 16 {
                    let trimmed = 256 - 33 - cur_sp;
                    if trimmed >= 2 { cw = trimmed; }
                }
                let vc = &v[pos..pos + cw];
                let tl_len = cw + 33;
                let tmp_c = &pool[..tl_len];
                let p_rem = &pool[tl_len..];
                b.begin();
                for i in 0..cw { b.cx(vc[i], tmp_c[i]); }
                add_uncontrolled_tail(b, false, &tmp_c[32..32 + cw], vc, &tmp_c[32 + cw..tl_len], c0, h, p_rem, dirty);
                add_uncontrolled_tail(b, false, &tmp_c[10..10 + cw], vc, &tmp_c[10 + cw..tl_len], c0, h, p_rem, dirty);
                add_uncontrolled_tail(b, true, &tmp_c[5..5 + cw], vc, &tmp_c[5 + cw..tl_len], c0, h, p_rem, dirty);
                add_uncontrolled_tail(b, true, &tmp_c[4..4 + cw], vc, &tmp_c[4 + cw..tl_len], c0, h, p_rem, dirty);
                let rec = b.end();
                b.play(&rec, false);
                modadd_2pow_p(b, x, tmp_c, cur_sp, sub, cout, hi_nz, c0, h, p_rem, dirty);
                b.play(&rec, true);
                pos += cw;
            }
            return;
        }
        // 2^{256} == 2^{32} + 2^{10} - 2^5 - 2^4 + 1 (mod p)
        modadd_2pow_p(b, x, v, sp + 32, sub, cout, hi_nz, c0, h, pool, dirty);
        modadd_2pow_p(b, x, v, sp + 10, sub, cout, hi_nz, c0, h, pool, dirty);
        modadd_2pow_p(b, x, v, sp + 5, !sub, cout, hi_nz, c0, h, pool, dirty);
        modadd_2pow_p(b, x, v, sp + 4, !sub, cout, hi_nz, c0, h, pool, dirty);
        modadd_2pow_p(b, x, v, sp, sub, cout, hi_nz, c0, h, pool, dirty);
    }
}

/// Exact 100%-reversible fast secp256k1 modular squarer `x <- (lam^2 - x) mod p` (`lam` untouched, `0 <= x, lam < p`):
/// Splits `lam` into four 64-bit limbs, computes each shift group into a zero-initialized 131-bit buffer at 1.0 T/bit,
/// folds mod `p = 2^{256} - (2^{32} + 977)` via `modadd_2pow_p`, and uncomputes the buffer.
/// Cuts outer EC squaring from 905,920 T (`sq_horner`) down to ~80k T (-825k T exact!) with peak <= `lehmer_q_cap()`.
pub fn sq_modp_fast(b: &mut B, x: &[QubitId], lam: &[QubitId]) {
    use super::modp_frogdrop::ctrl_neg_nm;
    use super::pointadd_frogdrop::sq_horner;
    assert_eq!(x.len(), 256);
    assert_eq!(lam.len(), 256);

    let cap = lehmer_q_cap();
    // Need 131 (buf) + 4 (cout, hi_nz, c0, h) + >= 36 (pool) = 171 clean qubits; falls back cleanly on ultra-narrow Q!
    if (b.live as usize + 171) > cap {
        let d_sq = b.alloc();
        sq_horner(b, x, lam, d_sq);
        b.free(d_sq);
        return;
    }

    // 1. x <- (-x) mod p strictly in [0, p) (0 -> 0, x != 0 -> p - x; ctrl_neg_nm alone maps 0 -> p!)
    let buf = b.alloc_n(131);
    let cout = b.alloc();
    let hi_nz = b.alloc();
    let c0 = b.alloc();
    let h = b.alloc();
    let pool = b.alloc_n(extra_pool(b, cap, 0, 256).max(36));

    {
        let mut neg_pool: Vec<QubitId> = Vec::with_capacity(buf.len() + pool.len());
        neg_pool.extend_from_slice(&buf);
        neg_pool.extend_from_slice(&pool);
        nz_probe_pool(b, x, hi_nz, None, &neg_pool, lam);
        ctrl_neg_nm(b, x, Some(hi_nz), lam);
        nz_probe_pool(b, x, hi_nz, None, &neg_pool, lam);
    }

    let w0 = &lam[0..64];
    let w1 = &lam[64..128];
    let w2 = &lam[128..192];
    let w3 = &lam[192..256];

    let apply_group = |b: &mut B, len: usize, shift: usize, build_fn: &dyn Fn(&mut B)| {
        b.begin();
        build_fn(b);
        let rec = b.end();
        b.play(&rec, false);
        modadd_2pow_p(b, x, &buf[..len], shift, false, cout, hi_nz, c0, h, &pool, lam);
        b.play(&rec, true);
    };

    // Group 0 (s = 0): w0^2 (128 bits)
    apply_group(b, 128, 0, &|b| {
        add_sq64_zero_out(b, &buf, w0, c0, h, &pool, x);
    });
    // Group 1 (s = 65): w0 * w1 (128 bits, * 2^65 = 2 * 2^64)
    apply_group(b, 128, 65, &|b| {
        add_mul64_zero_out(b, &buf, w0, w1, c0, h, &pool, x);
    });
    // Group 2 (s = 128): w1^2 + 2 * w0 * w2 (<= 3 * 2^128 -> 130 bits)
    apply_group(b, 130, 128, &|b| {
        add_sq64_zero_out(b, &buf, w1, c0, h, &pool, x);
        add_prod_signed(b, &buf[1..131], w0, w2, false, c0, h, &pool, x);
    });
    // Group 3 (s = 193): w0 * w3 + w1 * w2 (<= 2 * 2^128 -> 129 bits, * 2^193 = 2 * 2^192)
    apply_group(b, 129, 193, &|b| {
        add_mul64_zero_out(b, &buf, w0, w3, c0, h, &pool, x);
        add_prod_signed(b, &buf[..130], w1, w2, false, c0, h, &pool, x);
    });
    // Group 4 (s = 256): w2^2 + 2 * w1 * w3 (130 bits)
    apply_group(b, 130, 256, &|b| {
        add_sq64_zero_out(b, &buf, w2, c0, h, &pool, x);
        add_prod_signed(b, &buf[1..131], w1, w3, false, c0, h, &pool, x);
    });
    // Group 5 (s = 321): w2 * w3 (128 bits, * 2^321 = 2 * 2^320)
    apply_group(b, 128, 321, &|b| {
        add_mul64_zero_out(b, &buf, w2, w3, c0, h, &pool, x);
    });
    // Group 6 (s = 384): w3^2 (128 bits)
    apply_group(b, 128, 384, &|b| {
        add_sq64_zero_out(b, &buf, w3, c0, h, &pool, x);
    });

    b.free_n(&pool);
    b.free(h);
    b.free(c0);
    b.free(hi_nz);
    b.free(cout);
    b.free_n(&buf);
}

/// Complete 256-bit secp256k1 Quantum Affine EC Point Addition `(x, y) += (ox, oy)` using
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
    use super::pointadd_frogdrop::modadd_cl;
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
        let p_pad = b.alloc_n(2);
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
    sq_modp_fast(b, &x, &y);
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
        let p_pad = b.alloc_n(2);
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

    /// Encode signed-mag (d, L_abs, L_neg) into 258-Q `p_reg`!
    fn put_pl(w: &mut [u64], p_reg: &[QubitId], shot: usize, d: &N, l_abs: &N, l_neg: bool) {
        for i in 0..258 { w[p_reg[i].0 as usize] &= !(1 << shot); }
        for i in 0..256 {
            if d.bit(i) { w[p_reg[i].0 as usize] |= 1 << shot; }
        }
        for k in 0..256 {
            if l_abs.bit(k) {
                assert!(256 - k >= d.bit_len(), "overlap d/L in put_pl!");
                w[p_reg[256 - k].0 as usize] |= 1 << shot;
            }
        }
        if l_neg { w[p_reg[257].0 as usize] |= 1 << shot; }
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
            let p_reg = b.alloc_n(258);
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
                let mut exp_p = vec![0u64; 258];
                for i in 0..256 { if c.djp.bit(i) { exp_p[i] = 1; } }
                for k in 0..256 { if c.ljp_abs.bit(k) { exp_p[256 - k] = 1; } }
                if c.ljp_neg { exp_p[257] = 1; }
                let mut got_p = vec![0u64; 258];
                for i in 0..258 { got_p[i] = (sim.q[p_reg[i].0 as usize] >> s) & 1; }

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
        let p_reg = b.alloc_n(258);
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
            let p_hi = get_n(&mut sim.q, &p_reg[256..258], s);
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
        let p_reg = b.alloc_n(258);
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
            let p_hi = get_n(&mut sim.q, &p_reg[256..258], s);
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
        let (xq, yq) = if std::env::var("LEHMER_PRESET").is_ok() {
            point_add_lehmer_from_env(&mut b)
        } else {
            let sched = tapered_schedule_q725();
            point_add_lehmer(&mut b, &sched)
        };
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
    fn lehmer_sq_modp_fast_exact_test() {
        let pm = p();
        for cap in [720usize, 764] {
            set_lehmer_q_cap(cap);
            let mut b = B::new();
            let x = b.alloc_n(256);
            let lam = b.alloc_n(256);
            let t0 = b.tof;
            sq_modp_fast(&mut b, &x, &lam);
            let tof = b.tof - t0;
            let pk = b.peak as usize;
            assert!(pk <= cap, "sq_modp_fast peak {pk} > cap {cap}");
            let mut rng = Rng::new(0x51a7_cafe_beef_1234u64 ^ cap as u64);
            let mut xs = Vec::with_capacity(64);
            let mut ls = Vec::with_capacity(64);
            let edge_x = [
                N::ZERO, N::from(1u64), pm - N::from(1u64), pm - N::from(2u64),
                N::ZERO, N::from(1u64), pm - N::from(1u64),
                N::from(0x1_0000_03D1u64), pm - N::from(0x1_0000_03D1u64), pm - N::from(0x1_0000_03D0u64),
            ];
            let edge_l = [
                N::ZERO, N::from(1u64), pm - N::from(1u64), pm - N::from(1u64),
                pm - N::from(1u64), N::ZERO, N::from(1u64),
                N::from(u64::MAX), (N::from(1u64) << 128) - N::from(1u64), pm - N::from(2u64),
            ];
            for s in 0..64 {
                let (xv, lv) = if s < edge_x.len() {
                    (edge_x[s], edge_l[s])
                } else {
                    (rng.below(256) % pm, rng.below(256) % pm)
                };
                xs.push(xv);
                ls.push(lv);
            }
            b.flush_dependency();
            let mut sim = run(&b.ops, b.width() as usize, &|w| {
                for s in 0..64 {
                    put_n(w, &x, s, &xs[s]);
                    put_n(w, &lam, s, &ls[s]);
                }
            });
            assert_eq!(sim.phase, 0, "sq_modp_fast cap={cap}: nonzero phase {:#x}", sim.phase);
            for q in 512..sim.q.len() {
                assert_eq!(sim.q[q], 0, "sq_modp_fast cap={cap}: ancilla garbage on q={q}: {:#x}", sim.q[q]);
            }
            for s in 0..64 {
                let got_x = get_n(&mut sim.q, &x, s);
                let got_l = get_n(&mut sim.q, &lam, s);
                assert_eq!(got_l, ls[s], "sq_modp_fast shot {s}: lam mutated");
                let l2 = ls[s].mul_mod(ls[s], pm);
                let exp_x = if l2 >= xs[s] { l2 - xs[s] } else { l2 + pm - xs[s] };
                assert_eq!(got_x, exp_x, "sq_modp_fast cap={cap} shot {s}: mismatch");
            }
            eprintln!("lehmer_sq_modp_fast_exact_test cap={cap}: PASS 64/64 (T={tof}, peak={pk}, saved={} vs 905,920)", 905920i64 - tof as i64);
        }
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
                let ring = b.alloc_n(256); let p_reg = b.alloc_n(258);
                let _r = b.alloc(); let sl = b.alloc(); let _m = b.alloc();
                let q_reg = b.alloc_n(cs.ti);
                let t0 = b.tof;
                h_col_pl_mode(&mut b, &ring, &q_reg, &p_reg, cs, sl, None, TieMode::ExactFromParity);
                let c_fwd = b.tof - t0;
                pl_pk = pl_pk.max(b.peak as usize);
                // inverse half (2x total across T1+T4: 2*fwd + 2*inv)
                let mut b2 = B::new();
                b2.allow_rec_free = true;
                let ring2 = b2.alloc_n(256); let p_reg2 = b2.alloc_n(258);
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

    /// Fast 64-shot exact quantum gate test of EVERY sub-685 component on super-v6:
    ///   1. `B=1` `t=127->128` with Tucked-`q0` `BSearch` + `div_rem_inplace` + `tuck_ej` + deferred `l_pad` + reused `y_ovf`
    ///   2. `switch_midpoint_pl_spec` with `p_reg=258` + `m_bit=c0` + 2-Stage Switch Erasure + `div_rem_inplace` + deferred `s4`
    ///      (explicitly includes BOTH `delta==0` with `q_hi > 0` AND `delta==1` shots!)
    ///   3. `switch_midpoint_256_spec` with 2-Stage Switch Erasure!
    #[test]
    fn lehmer_sub685_components_gate_test() {
        let pp = p();
        let mut rng = Rng::new(2026685);
        let prev_cap = set_lehmer_q_cap(680);

        // --- TEST 1: B=1 t=127->128 Tucked-q0 BSearch + tuck_ej + deferred l_pad ---
        {
            let cs = ColSpec { tprev: 127, ti: 128, b_step: 1, w: 16, q0_bits: 17, m_lim: 1, emax: 19, tail: 31 };
            let tprev_lim = N::from(1u64) << 127;
            let ti_lim = N::from(1u64) << 128;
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
                if (r[j - 1] / r[j]).bit_len() > cs.q0_bits { continue; }
                if t[jp].trailing_zeros() > 16 || t[j].trailing_zeros() > 16 { continue; }
                let (dj, lj_abs, lj_neg) = payload_to(dy, &r, &t, j);
                let (djp, ljp_abs, ljp_neg) = payload_to(dy, &r, &t, jp);
                cases.push(Case {
                    rj: r[j], tm1: t[j - 1], tj: t[j], dj, lj_abs, lj_neg, sl_in: ((j - 1) & 1) as u64,
                    rjp: r[jp], tjp1: t[jp - 1], tjp: t[jp], djp, ljp_abs, ljp_neg, sl_out: ((jp - 1) & 1) as u64,
                });
            }

            let mut b = B::new();
            let ring = b.alloc_n(256);
            let q_reg = b.alloc_n(128);
            let p_reg = b.alloc_n(258);
            let refl_dummy = b.alloc();
            let sign_lane = b.alloc();
            let m_dummy = b.alloc();
            let _ = (refl_dummy, m_dummy);

            let tof0 = b.tof;
            h_col_pl_mode_cfg(
                &mut b, &ring, &q_reg, &p_reg, &cs, sign_lane, None,
                TieMode::ExactFromParity, Step0Mode::BSearch { acc_w: 24 }, 28, 28, 19,
            );
            b.flush_dependency();
            eprintln!("=== TEST 1: B=1 t=127->128 Tucked-q0 BSearch === peak_Q={} | live_end={} | T={}", b.peak, b.live, b.tof - tof0);
            assert!(b.peak <= 680, "B=1 t=127->128 peak {} > 680", b.peak);

            let mut sim = run(&b.ops, b.peak as usize, &|w_sim| {
                for (s, c) in cases.iter().enumerate() {
                    put_n(w_sim, &ring[0..129], s, &c.rj);
                    for k in 0..127 {
                        if c.tm1.bit(k) { w_sim[ring[255 - k].0 as usize] |= 1 << s; }
                    }
                    put_n(w_sim, &q_reg[0..127], s, &c.tj);
                    put_pl(w_sim, &p_reg, s, &c.dj, &c.lj_abs, c.lj_neg);
                    if c.sl_in == 1 { w_sim[sign_lane.0 as usize] |= 1 << s; }
                }
            });
            assert_eq!(sim.phase, 0, "TEST 1 PHASE ERROR: {:016x}", sim.phase);
            for (s, c) in cases.iter().enumerate() {
                let gr = get_n(&mut sim.q, &ring[0..128], s);
                let mut gtm1 = N::ZERO;
                for k in 0..128 {
                    if (sim.q[ring[255 - k].0 as usize] >> s) & 1 == 1 { gtm1 |= N::from(1u64) << k; }
                }
                let gtjp = get_n(&mut sim.q, &q_reg, s);
                let gsl = (sim.q[sign_lane.0 as usize] >> s) & 1;
                let mut exp_p = vec![0u64; 258];
                for i in 0..256 { if c.djp.bit(i) { exp_p[i] = 1; } }
                for k in 0..256 { if c.ljp_abs.bit(k) { exp_p[256 - k] = 1; } }
                if c.ljp_neg { exp_p[257] = 1; }
                let mut got_p = vec![0u64; 258];
                for i in 0..258 { got_p[i] = (sim.q[p_reg[i].0 as usize] >> s) & 1; }
                assert_eq!(gr, c.rjp, "TEST 1 shot {s}: r_jp mismatch");
                assert_eq!(gtm1, c.tjp1, "TEST 1 shot {s}: t_{{jp-1}} mismatch");
                assert_eq!(gtjp, c.tjp, "TEST 1 shot {s}: t_jp mismatch");
                assert_eq!(gsl, c.sl_out, "TEST 1 shot {s}: sign_lane mismatch");
                assert_eq!(got_p, exp_p, "TEST 1 shot {s}: p_reg mismatch");
            }
            eprintln!("  >>> TEST 1 (64/64 B=1 Tucked-q0 BSearch + tuck_ej) PASSED 100.000%!");
        }

        // --- TEST 2 & 3: 2-Stage Switch Erasure on BOTH SW_PL and SW_256 (with >= 16 q_hi > 0 shots!) ---
        {
            let mid_lim = N::from(1u64) << 128;
            struct SwCase {
                rj: N, tjm1: N, tj: N, dj: N, lj_abs: N, lj_neg: bool, sl_in: u64, sy_in: u64,
                ry: N, tym1: N, ty: N, dy_out: N, ly_abs: N, ly_neg: bool, sl_out: u64, mb_exp: u64,
                is_qhi: bool,
            }
            let mut cases = Vec::new();
            let mut qhi_cnt = 0usize;
            while cases.len() < 64 {
                let mut xr = rng.below(256);
                if xr.is_zero() || xr >= pp { continue; }
                if xr > (pp >> 1) { xr = pp - xr; }
                let mut dy = rng.below(256);
                if dy >= pp { dy -= pp; }
                let (r, t) = euclid_walk(xr, pp);
                let nn = r.len() - 1;
                let mut j = 1usize;
                while j + 1 < nn && t[j + 1] < mid_lim { j += 1; }
                let delta = if r[j - 1] < mid_lim { 1usize } else { 0usize };
                let q_mid = r[j - 1] / r[j];
                if delta == 0 && q_mid.bit_len() > 17 { continue; }
                if delta == 0 && (t[j + 1].bit_len() + r[j].trailing_zeros() > 128 + 19 || r[j].trailing_zeros() > 15 || t[j].trailing_zeros() > 15) { continue; }
                if delta == 1 && (r[j].trailing_zeros() > 15 || r[j - 1].trailing_zeros() > 15) { continue; }
                let is_qhi = delta == 0 && (q_mid >= N::from(512u64));
                if cases.len() >= 48 && qhi_cnt < 16 && !is_qhi { continue; }
                if is_qhi { qhi_cnt += 1; }

                let y = t[nn - 1];
                let sy_in = ((nn - 2) & 1) as u64;
                let (ry_w, ty_w) = euclid_walk(y, pp);
                let nny = ry_w.len() - 1;
                let mut ky = 1usize;
                while ky + 1 < nny && ty_w[ky + 1] < mid_lim { ky += 1; }
                let (dj, lj_abs, lj_neg) = payload_to(dy, &r, &t, j);
                let mb_exp = ((j - 1 + delta) & 1) as u64;
                let mut lam = dy.mul_mod(y, pp);
                if sy_in == 1 && !lam.is_zero() { lam = pp - lam; }
                let lam_s = if mb_exp == 1 && !lam.is_zero() { pp - lam } else { lam };
                let (dy_out, ly_abs, ly_neg) = payload_to(lam_s, &ry_w, &ty_w, ky);
                cases.push(SwCase {
                    rj: r[j], tjm1: t[j - 1], tj: t[j], dj, lj_abs, lj_neg,
                    sl_in: ((j - 1) & 1) as u64, sy_in,
                    ry: ry_w[ky], tym1: ty_w[ky - 1], ty: ty_w[ky], dy_out, ly_abs, ly_neg,
                    sl_out: ((ky - 1) & 1) as u64, mb_exp, is_qhi,
                });
            }

            // TEST 2: SW_PL (unknown s_y: c0_ext = Some(m_bit), s_y_in = None, m_bit_out = None, Q <= 680!)
            {
                let sw = SwitchSpec { w_ck: 22, guard_ck: 2, q0_bits: 17, emax: 15, tail: 31, k_ex: Some(19), split_l: 9, s1_aw: 14 };
                let mut b = B::new();
                let ring = b.alloc_n(256);
                let q_reg = b.alloc_n(128);
                let p_reg = b.alloc_n(258);
                let refl_dummy = b.alloc();
                let sign_lane = b.alloc();
                let m_bit = b.alloc();
                let _ = refl_dummy;
                let tof0 = b.tof;
                switch_midpoint_pl_spec(&mut b, &ring, &q_reg, &p_reg, sign_lane, None, None, Some(m_bit), sw);
                b.flush_dependency();
                eprintln!("=== TEST 2: SW_PL 2-Stage Erasure (q_hi>0 shots={}) === peak_Q={} | live_end={} | T={}", qhi_cnt, b.peak, b.live, b.tof - tof0);
                assert!(b.peak <= 680, "SW_PL peak {} > 680", b.peak);

                let mut sim = run(&b.ops, b.peak as usize, &|w_sim| {
                    for (s, c) in cases.iter().enumerate() {
                        put_n(w_sim, &ring[0..128], s, &c.rj);
                        for k in 0..128 {
                            if c.tjm1.bit(k) { w_sim[ring[255 - k].0 as usize] |= 1 << s; }
                        }
                        put_n(w_sim, &q_reg, s, &c.tj);
                        put_pl(w_sim, &p_reg, s, &c.dj, &c.lj_abs, c.lj_neg);
                        if c.sl_in == 1 { w_sim[sign_lane.0 as usize] |= 1 << s; }
                    }
                });
                assert_eq!(sim.phase, 0, "TEST 2 SW_PL PHASE ERROR: {:016x}", sim.phase);
                assert_eq!(sim.q[m_bit.0 as usize], 0, "TEST 2 SW_PL m_bit (reused c0) not restored to 0!");
                for (s, c) in cases.iter().enumerate() {
                    let gr = get_n(&mut sim.q, &ring[0..128], s);
                    let mut gtm1 = N::ZERO;
                    for k in 0..128 {
                        if (sim.q[ring[255 - k].0 as usize] >> s) & 1 == 1 { gtm1 |= N::from(1u64) << k; }
                    }
                    let gty = get_n(&mut sim.q, &q_reg, s);
                    let gsl = (sim.q[sign_lane.0 as usize] >> s) & 1;
                    assert_eq!(gr, c.ry, "TEST 2 shot {s} (qhi={}): ry mismatch", c.is_qhi);
                    assert_eq!(gtm1, c.tym1, "TEST 2 shot {s} (qhi={}): tym1 mismatch", c.is_qhi);
                    assert_eq!(gty, c.ty, "TEST 2 shot {s} (qhi={}): ty mismatch", c.is_qhi);
                    assert_eq!(gsl, c.mb_exp, "TEST 2 shot {s}: sign_lane (s_mid) mismatch");
                    let mut exp_p = vec![0u64; 258];
                    let exp_l_neg = if c.sl_out == 1 && !c.ly_abs.is_zero() { !c.ly_neg } else { c.ly_neg };
                    for i in 0..256 { if c.dy_out.bit(i) { exp_p[i] = 1; } }
                    for k in 0..256 { if c.ly_abs.bit(k) { exp_p[256 - k] = 1; } }
                    if exp_l_neg { exp_p[257] = 1; }
                    let mut got_p = vec![0u64; 258];
                    for i in 0..258 { got_p[i] = (sim.q[p_reg[i].0 as usize] >> s) & 1; }
                    assert_eq!(got_p, exp_p, "TEST 2 shot {s} (qhi={}): p_reg mismatch!", c.is_qhi);
                }
                eprintln!("  >>> TEST 2 (64/64 SW_PL 2-Stage Erasure, {} q_hi>0 shots) PASSED 100.000%!", qhi_cnt);
            }

            // TEST 3: SW_256 (2-Stage Switch Erasure, Q <= 680!)
            {
                let sw = SwitchSpec { w_ck: 22, guard_ck: 2, q0_bits: 17, emax: 15, tail: 31, k_ex: Some(19), split_l: 9, s1_aw: 14 };
                let mut b = B::new();
                let ring = b.alloc_n(256);
                let q_reg = b.alloc_n(128);
                let dirty = b.alloc_n(256);
                let refl_dummy = b.alloc();
                let sign_lane = b.alloc();
                let m_bit = b.alloc();
                let _ = refl_dummy;
                let tof0 = b.tof;
                switch_midpoint_256_spec(&mut b, &ring, &q_reg, sw, sign_lane, m_bit, &dirty);
                b.flush_dependency();
                eprintln!("=== TEST 3: SW_256 2-Stage Erasure === peak_Q={} | live_end={} | T={}", b.peak, b.live, b.tof - tof0);
                assert!(b.peak <= 680, "SW_256 peak {} > 680", b.peak);

                let mut sim = run(&b.ops, b.peak as usize, &|w_sim| {
                    for (s, c) in cases.iter().enumerate() {
                        put_n(w_sim, &ring[0..128], s, &c.rj);
                        for k in 0..128 {
                            if c.tjm1.bit(k) { w_sim[ring[255 - k].0 as usize] |= 1 << s; }
                        }
                        put_n(w_sim, &q_reg, s, &c.tj);
                        if c.sl_in == 1 { w_sim[sign_lane.0 as usize] |= 1 << s; }
                    }
                });
                assert_eq!(sim.phase, 0, "TEST 3 SW_256 PHASE ERROR: {:016x}", sim.phase);
                for (s, c) in cases.iter().enumerate() {
                    let gr = get_n(&mut sim.q, &ring[0..128], s);
                    let mut gtm1 = N::ZERO;
                    for k in 0..128 {
                        if (sim.q[ring[255 - k].0 as usize] >> s) & 1 == 1 { gtm1 |= N::from(1u64) << k; }
                    }
                    let gty = get_n(&mut sim.q, &q_reg, s);
                    let gsl = (sim.q[sign_lane.0 as usize] >> s) & 1;
                    let gmb = (sim.q[m_bit.0 as usize] >> s) & 1;
                    assert_eq!(gr, c.ry, "TEST 3 shot {s}: ry mismatch");
                    assert_eq!(gtm1, c.tym1, "TEST 3 shot {s}: tym1 mismatch");
                    assert_eq!(gty, c.ty, "TEST 3 shot {s}: ty mismatch");
                    assert_eq!(gsl, c.mb_exp, "TEST 3 shot {s}: sign_lane mismatch");
                    assert_eq!(gmb, c.mb_exp, "TEST 3 shot {s}: m_bit mismatch");
                }
                eprintln!("  >>> TEST 3 (64/64 SW_256 2-Stage Erasure) PASSED 100.000%!");
            }
        }
        set_lehmer_q_cap(prev_cap);
    }

    #[test]
    fn lehmer_step0_tucked_topslice_test() {
        let pp = p();
        let mut rng = Rng::new(0x2026_1215_u64);
        let tprev = 100usize;
        let a_len = 256 - tprev;
        let ti = tprev + 1;
        let q0_bits = 21usize;
        let w0 = 22usize;
        let t_lim = N::from(1u64) << tprev;

        struct S0Case {
            rj: N,
            tm1: N,
            tj: N,
            q_exp: N,
            s0_ok: bool,
            t_next: N,
        }
        let mut cases: Vec<S0Case> = Vec::with_capacity(64);
        let mut n_ok = 0usize;
        let mut n_no = 0usize;
        while cases.len() < 64 {
            let mut x = rng.below(256);
            if x.is_zero() || x >= pp { continue; }
            if x > (pp >> 1) { x = pp - x; }
            let (r, t) = euclid_walk(x, pp);
            let nn = r.len() - 1;
            let mut j = 1usize;
            while j + 1 < nn && t[j + 1] < t_lim { j += 1; }
            if j == 0 || j + 1 >= nn { continue; }
            let q_true = r[j - 1] / r[j];
            if q_true.bit_len() > q0_bits { continue; }
            let t_next = t[j - 1] + q_true * t[j];
            let s0_ok = t_next < (N::from(1u64) << ti);
            if cases.len() >= 48 && n_no < 16 && s0_ok { continue; }
            if s0_ok { n_ok += 1; } else { n_no += 1; }
            cases.push(S0Case { rj: r[j], tm1: t[j - 1], tj: t[j], q_exp: q_true, s0_ok, t_next });
        }

        // Test BOTH NR mode (cap = 694) and Restoring tight mode (cap = 686 -> exact peak = 541 + 101 + 44 = 686!)
        let prev_cap = lehmer_q_cap();
        for &(cap_test, label) in &[(694usize, "NR"), (686usize, "Restoring")] {
            set_lehmer_q_cap(cap_test);
            let mut b = B::new();
            let ring = b.alloc_n(256);
            let p_reg = b.alloc_n(258);
            let q_reg = b.alloc_n(ti);
            let dummy = b.alloc_n(3); // matches refl+sign+m_bit -> entry live = 517 + ti (+ c0,h = 519 + ti)
            let _ = dummy;
            let c0 = b.alloc();
            let h = b.alloc();
            let r_sl: Vec<QubitId> = ring[0..a_len].to_vec();
            let y_base: Vec<QubitId> = (0..tprev).map(|k| ring[255 - k]).collect();

            let t0 = b.tof;
            let q0 = step0_predict_q0_tucked_alloc(&mut b, &r_sl, &y_base, &q_reg[..tprev], w0, q0_bits, c0, h, &p_reg);
            let step0_ok = b.alloc();
            {
                let p_ck = b.alloc_n(cap_test.saturating_sub(b.live as usize).saturating_sub(5).min(64));
                check_t_next0_fits_inplace(&mut b, &y_base, &q_reg[tprev..ti], &q_reg[..tprev], &q0, ti, step0_ok, c0, h, &p_ck, &p_reg);
                b.free_n(&p_ck);
            }
            {
                let y_ovf = b.alloc_n(1);
                let mut y_full = Vec::with_capacity(ti);
                y_full.extend_from_slice(&y_base);
                y_full.extend_from_slice(&y_ovf);
                let p_adv = b.alloc_n(cap_test.saturating_sub(b.live as usize).min(64).max(1));
                div_rem_nr_inv(&mut b, &y_full, &q_reg[..tprev], &q0, Some(step0_ok), c0, h, &p_adv, &p_reg);
                cswap_regs(&mut b, step0_ok, &y_full, &q_reg);
                b.free_n(&p_adv);
                b.free_n(&y_ovf);
            }
            b.cx(q_reg[tprev], step0_ok);
            b.free(step0_ok);
            b.x(q_reg[tprev]);
            step0_predict_q0_tucked_erase(&mut b, &r_sl, &y_base, &q_reg[..tprev], w0, q0, q_reg[tprev], c0, h, &p_reg);
            b.x(q_reg[tprev]);
            let t_tot = b.tof - t0;
            b.flush_dependency();
            eprintln!("TopSliceTucked[{label}] (t=100->101, w0={w0}, q0={q0_bits}, ok={n_ok}/no={n_no}): peak={} (cap={}) | T={t_tot}", b.peak, cap_test);
            assert!(b.peak as usize <= cap_test, "TopSliceTucked[{label}] peak {} > cap {cap_test}", b.peak);

            let mut sim = run(&b.ops, b.peak as usize, &|w_sim| {
                for (s, c) in cases.iter().enumerate() {
                    put_n(w_sim, &r_sl, s, &c.rj);
                    put_n(w_sim, &y_base, s, &c.tm1);
                    put_n(w_sim, &q_reg[..tprev], s, &c.tj);
                }
            });
            assert_eq!(sim.phase, 0, "TopSliceTucked[{label}] PHASE ERROR: {:016x}", sim.phase);
            for (s, c) in cases.iter().enumerate() {
                let got_ok = ((sim.q[q_reg[tprev].0 as usize] >> s) & 1) == 1;
                let got_r = get_n(&mut sim.q, &r_sl, s);
                let got_y = get_n(&mut sim.q, &y_base, s);
                let got_q = get_n(&mut sim.q, &q_reg, s);
                assert_eq!(got_r, c.rj, "shot {s}: r mutated");
                assert_eq!(got_ok, c.s0_ok, "shot {s}: step0_ok mismatch (q_exp={})", c.q_exp);
                if c.s0_ok {
                    assert_eq!(got_y, c.tj, "shot {s}: y_out mismatch");
                    assert_eq!(got_q, c.t_next, "shot {s}: q_out mismatch");
                } else {
                    assert_eq!(got_y, c.tm1, "shot {s}: inactive y mutated");
                    assert_eq!(got_q, c.tj, "shot {s}: inactive q mutated");
                }
            }
            assert_eq!(sim.q[c0.0 as usize], 0, "c0 garbage");
            assert_eq!(sim.q[h.0 as usize], 0, "h garbage");
            for (i, &qi) in p_reg.iter().enumerate() { assert_eq!(sim.q[qi.0 as usize], 0, "p_reg[{i}] mutated"); }
            eprintln!("  >>> TopSliceTucked[{label}] 64/64 PASS (0 bad, phase=0x0, anc=0)!");
        }
        set_lehmer_q_cap(prev_cap);
    }

    #[test]
    fn lehmer_b2_tail_inv_test() {
        let pp = p();
        let mut rng = Rng::new(0xB2_7A11_u64);
        let prev_cap = lehmer_q_cap();
        let cap_test = 685usize;
        set_lehmer_q_cap(cap_test);

        // Test full INV h_col_256_cfg at tprev=126 -> ti=128 (BSearch tucked + Mode B S1.1) AND tprev=92 -> ti=94 (TopSliceTucked + Mode A S1.1)!
        for &(tprev, s0_mode, label) in &[
            (92usize, Step0Mode::TopSliceTucked { w0: 22 }, "t92-TopSliceTucked-ModeA"),
            (126usize, Step0Mode::BSearch { acc_w: 27 }, "t126-BSearchTucked-ModeB"),
        ] {
            let ti = tprev + 2;
            let a_len = 256 - tprev;
            let t_lim = N::from(1u64) << tprev;
            let ti_lim = N::from(1u64) << ti;
            let q0_bits = 21usize;

            struct B2Case {
                rj: N,
                tm1: N,
                tj: N,
                sl_in: u64,
                r_out: N,
                tm1_out: N,
                t_out: N,
                sl_out: u64,
            }
            let mut cases: Vec<B2Case> = Vec::with_capacity(64);
            while cases.len() < 64 {
                let mut x = rng.below(256);
                if x.is_zero() || x >= pp { continue; }
                if x > (pp >> 1) { x = pp - x; }
                let (r, t) = euclid_walk(x, pp);
                let nn = r.len() - 1;
                let mut j = 1usize;
                while j + 1 < nn && t[j + 1] < t_lim { j += 1; }
                if j == 0 || j + 1 >= nn { continue; }
                let q0 = r[j - 1] / r[j];
                if q0.bit_len() > q0_bits { continue; }
                let mut jp = j;
                while jp + 1 < nn && t[jp + 1] < ti_lim { jp += 1; }
                // Require at least 1 step0_ok == 0 case among last 16
                if cases.len() >= 52 && jp > j { continue; }
                cases.push(B2Case {
                    rj: r[j],
                    tm1: t[j - 1],
                    tj: t[j],
                    sl_in: ((j - 1) & 1) as u64,
                    r_out: r[jp],
                    tm1_out: t[jp - 1],
                    t_out: t[jp],
                    sl_out: ((jp - 1) & 1) as u64,
                });
            }

            let mut b = B::new();
            let ring = b.alloc_n(256);
            let x_reg = b.alloc_n(256);
            let q_reg = b.alloc_n(ti);
            let sign_lane = b.alloc();
            let dummy_outer = b.alloc_n(2); // refl + m_bit -> exact live = 515 + ti (+ c0,h = 517 + ti)!
            let _ = dummy_outer;
            let cs = ColSpec { tprev, ti, b_step: 2, w: 23, q0_bits, m_lim: 3, emax: 20, tail: 28 };
            let t0 = b.tof;
            h_col_256_cfg(&mut b, &ring, &q_reg, &cs, sign_lane, &x_reg, s0_mode, 28);
            let t_tot = b.tof - t0;
            b.flush_dependency();
            eprintln!("B2-INV[{label}] t={tprev}->{ti}: peak={} (cap={cap_test}) | T={t_tot}", b.peak);
            assert!(b.peak as usize <= cap_test, "B2-INV[{label}] peak {} > {cap_test}", b.peak);

            let mut sim = run(&b.ops, b.peak as usize, &|w_sim| {
                for (s, c) in cases.iter().enumerate() {
                    put_n(w_sim, &ring[0..a_len], s, &c.rj);
                    for k in 0..tprev {
                        if c.tm1.bit(k) { w_sim[ring[255 - k].0 as usize] |= 1 << s; }
                    }
                    put_n(w_sim, &q_reg[..tprev], s, &c.tj);
                    if c.sl_in == 1 { w_sim[sign_lane.0 as usize] |= 1 << s; }
                }
            });
            assert_eq!(sim.phase, 0, "B2-INV[{label}] PHASE ERROR: {:016x}", sim.phase);
            let a_out = 256 - ti;
            for (s, c) in cases.iter().enumerate() {
                let gr = get_n(&mut sim.q, &ring[0..a_out], s);
                let mut gtm1 = N::ZERO;
                for k in 0..ti {
                    if (sim.q[ring[255 - k].0 as usize] >> s) & 1 == 1 { gtm1 |= N::from(1u64) << k; }
                }
                let gt = get_n(&mut sim.q, &q_reg, s);
                let gsl = (sim.q[sign_lane.0 as usize] >> s) & 1;
                assert_eq!(gr, c.r_out, "B2-INV[{label}] shot {s}: r_out mismatch");
                assert_eq!(gtm1, c.tm1_out, "B2-INV[{label}] shot {s}: tm1_out mismatch");
                assert_eq!(gt, c.t_out, "B2-INV[{label}] shot {s}: t_out mismatch");
                assert_eq!(gsl, c.sl_out, "B2-INV[{label}] shot {s}: sign_lane mismatch");
            }
            for (i, &qi) in x_reg.iter().enumerate() { assert_eq!(sim.q[qi.0 as usize], 0, "x_reg[{i}] mutated"); }
            eprintln!("  >>> B2-INV[{label}] 64/64 PASS (0 bad, phase=0x0, anc=0, peak={})!", b.peak);
        }
        set_lehmer_q_cap(prev_cap);
    }

    #[test]
    fn lehmer_b2_tail_pl_test() {
        let pp = p();
        let mut rng = Rng::new(0xB2_91_7A11_u64);
        let prev_cap = lehmer_q_cap();
        let cap_test = 685usize;
        set_lehmer_q_cap(cap_test);

        for &(tprev, s0_mode, label) in &[
            (66usize, Step0Mode::TopSlice { w0: 25 }, "t66-TopSlice-ModeA3"),
            (88usize, Step0Mode::TopSliceTucked { w0: 22 }, "t88-TopSliceTucked-HybridAB"),
            (126usize, Step0Mode::BSearch { acc_w: 24 }, "t126-BSearchTucked-ModeB-Stage5Lean"),
        ] {
            let ti = tprev + 2;
            let a_len = 256 - tprev;
            let t_lim = N::from(1u64) << tprev;
            let ti_lim = N::from(1u64) << ti;
            let q0_bits = 21usize;

            struct B2PlCase {
                rj: N,
                tm1: N,
                tj: N,
                d_in: N,
                l_abs_in: N,
                l_neg_in: bool,
                sl_in: u64,
                r_out: N,
                tm1_out: N,
                t_out: N,
                d_out: N,
                l_abs_out: N,
                l_neg_out: bool,
                sl_out: u64,
            }
            let mut cases: Vec<B2PlCase> = Vec::with_capacity(64);
            while cases.len() < 64 {
                let mut x = rng.below(256);
                let y = rng.below(256);
                if x.is_zero() || x >= pp || y.is_zero() || y >= pp { continue; }
                if x > (pp >> 1) { x = pp - x; }
                let (r, t) = euclid_walk(x, pp);
                let nn = r.len() - 1;
                let mut j = 1usize;
                while j + 1 < nn && t[j + 1] < t_lim { j += 1; }
                if j == 0 || j + 1 >= nn { continue; }
                let q0 = r[j - 1] / r[j];
                if q0.bit_len() > q0_bits { continue; }
                let mut jp = j;
                while jp + 1 < nn && t[jp + 1] < ti_lim { jp += 1; }
                if cases.len() >= 52 && jp > j { continue; }
                let (d_in, l_abs_in, l_neg_in) = payload_to(y, &r, &t, j);
                let (d_out, l_abs_out, l_neg_out) = payload_to(y, &r, &t, jp);
                cases.push(B2PlCase {
                    rj: r[j],
                    tm1: t[j - 1],
                    tj: t[j],
                    d_in,
                    l_abs_in,
                    l_neg_in,
                    sl_in: ((j - 1) & 1) as u64,
                    r_out: r[jp],
                    tm1_out: t[jp - 1],
                    t_out: t[jp],
                    d_out,
                    l_abs_out,
                    l_neg_out,
                    sl_out: ((jp - 1) & 1) as u64,
                });
            }

            let mut b = B::new();
            let ring = b.alloc_n(256);
            let p_reg = b.alloc_n(258);
            let q_reg = b.alloc_n(ti);
            let sign_lane = b.alloc();
            let dummy_outer = b.alloc_n(2); // refl + m_bit -> exact live = 517 + ti (+ c0,h = 519 + ti)!
            let _ = dummy_outer;
            let cs = ColSpec { tprev, ti, b_step: 2, w: 23, q0_bits, m_lim: 3, emax: 20, tail: 28 };
            let t0 = b.tof;
            h_col_pl_mode_cfg(
                &mut b, &ring, &q_reg, &p_reg, &cs, sign_lane, None,
                TieMode::ExactFromParity, s0_mode, 28, 32, 19,
            );
            let t_tot = b.tof - t0;
            b.flush_dependency();
            eprintln!("B2-PL[{label}] t={tprev}->{ti}: peak={} (cap={cap_test}) | T={t_tot}", b.peak);
            assert!(b.peak as usize <= cap_test, "B2-PL[{label}] peak {} > {cap_test}", b.peak);

            let mut sim = run(&b.ops, b.peak as usize, &|w_sim| {
                for (s, c) in cases.iter().enumerate() {
                    put_n(w_sim, &ring[0..a_len], s, &c.rj);
                    for k in 0..tprev {
                        if c.tm1.bit(k) { w_sim[ring[255 - k].0 as usize] |= 1 << s; }
                    }
                    put_n(w_sim, &q_reg[..tprev], s, &c.tj);
                    for i in 0..256 {
                        if c.d_in.bit(i) { w_sim[p_reg[i].0 as usize] |= 1 << s; }
                    }
                    for k in 0..256 {
                        if c.l_abs_in.bit(k) { w_sim[p_reg[256 - k].0 as usize] |= 1 << s; }
                    }
                    if c.l_neg_in { w_sim[p_reg[257].0 as usize] |= 1 << s; }
                    if c.sl_in == 1 { w_sim[sign_lane.0 as usize] |= 1 << s; }
                }
            });
            assert_eq!(sim.phase, 0, "B2-PL[{label}] PHASE ERROR: {:016x}", sim.phase);
            let a_out = 256 - ti;
            for (s, c) in cases.iter().enumerate() {
                let gr = get_n(&mut sim.q, &ring[0..a_out], s);
                let mut gtm1 = N::ZERO;
                for k in 0..ti {
                    if (sim.q[ring[255 - k].0 as usize] >> s) & 1 == 1 { gtm1 |= N::from(1u64) << k; }
                }
                let gt = get_n(&mut sim.q, &q_reg, s);
                let gsl = (sim.q[sign_lane.0 as usize] >> s) & 1;
                let mut exp_p = vec![0u64; 258];
                for i in 0..256 { if c.d_out.bit(i) { exp_p[i] = 1; } }
                for k in 0..256 { if c.l_abs_out.bit(k) { exp_p[256 - k] = 1; } }
                if c.l_neg_out { exp_p[257] = 1; }
                let mut got_p = vec![0u64; 258];
                for i in 0..258 { got_p[i] = (sim.q[p_reg[i].0 as usize] >> s) & 1; }
                assert_eq!(gr, c.r_out, "B2-PL[{label}] shot {s}: r_out mismatch");
                assert_eq!(gtm1, c.tm1_out, "B2-PL[{label}] shot {s}: tm1_out mismatch");
                assert_eq!(gt, c.t_out, "B2-PL[{label}] shot {s}: t_out mismatch");
                assert_eq!(gsl, c.sl_out, "B2-PL[{label}] shot {s}: sign_lane mismatch");
                assert_eq!(got_p, exp_p, "B2-PL[{label}] shot {s}: p_reg mismatch");
            }
            eprintln!("  >>> B2-PL[{label}] 64/64 PASS (0 bad, phase=0x0, anc=0, peak={})!", b.peak);
        }
        set_lehmer_q_cap(prev_cap);
    }

    /// Permanent deterministic-Hmr (`r = u64::MAX`) regression gate for Bug #1 (2-stage switch `q_hi[0]` + `acc_w_k=15`)
    /// and Bug #3 (`substep11_b2_payload_core` reverse-traversal `cl=0, ph=true, anc=false` witnesses `ph_audit_18` & `ph_audit_25`).
    #[test]
    fn lehmer_phase_leak_regression_test() {
        let prev_cap = lehmer_q_cap();
        set_lehmer_q_cap(685);
        let pp = p();
        let h_u = |s: &str| N::from_str_radix(s, 16).unwrap();
        let sub_mod = |a: N, b: N| -> N { if a >= b { a - b } else { pp - (b - a) } };
        let add_mod = |a: N, b: N| -> N { let (s, c) = a.overflowing_add(b); if c || s >= pp { s.wrapping_sub(pp) } else { s } };

        let run_det_hmr = |ops: &[crate::circuit::Op], _nq: usize, q: &mut [u64], active_mask: u64| -> (u64, usize) {
            let mut phase = 0u64;
            let mut prev_phase = 0u64;
            let mut leaks = 0usize;
            let mut i = 0usize;
            while i < ops.len() {
                let op = &ops[i];
                use crate::circuit::OperationType::*;
                match op.kind {
                    CCX => q[op.q_target.0 as usize] ^= q[op.q_control1.0 as usize] & q[op.q_control2.0 as usize],
                    CX => q[op.q_target.0 as usize] ^= q[op.q_control1.0 as usize],
                    X => q[op.q_target.0 as usize] ^= active_mask,
                    Swap => q.swap(op.q_control1.0 as usize, op.q_target.0 as usize),
                    CCZ => phase ^= q[op.q_target.0 as usize] & q[op.q_control1.0 as usize] & q[op.q_control2.0 as usize],
                    CZ => phase ^= q[op.q_target.0 as usize] & q[op.q_control1.0 as usize],
                    Z => phase ^= q[op.q_target.0 as usize],
                    Hmr => {
                        let qt = q[op.q_target.0 as usize] & active_mask;
                        phase ^= qt;
                        q[op.q_target.0 as usize] = 0;
                        if i + 1 < ops.len() && ops[i + 1].kind == CZ && ops[i + 1].c_condition == op.c_target {
                            let op2 = &ops[i + 1];
                            phase ^= (q[op2.q_target.0 as usize] & q[op2.q_control1.0 as usize]) & active_mask;
                            i += 1;
                        }
                        if (phase & active_mask) != (prev_phase & active_mask) {
                            leaks += 1;
                            prev_phase = phase & active_mask;
                        }
                    }
                    R => {
                        let qt = q[op.q_target.0 as usize] & active_mask;
                        if qt != 0 { leaks += 1; phase ^= qt; }
                        q[op.q_target.0 as usize] = 0;
                    }
                    _ => {}
                }
                i += 1;
            }
            (phase & active_mask, leaks)
        };

        // 1. Bug #1 regression: 2-stage switch witness x = 0xf579... at Q=685!
        {
            let cfg = auto_cfg(685);
            let mut x = h_u("f579d42676f049d39800c9f1153bece729ba2150751da81eee5d2cc10fdbcc17");
            if x > (pp >> 1) { x = pp - x; }
            let (r, t) = euclid_walk(x, pp);
            let nn = r.len() - 1;
            let mut j = 1usize;
            let lim128 = N::from(1u64) << 128;
            while j + 1 < nn && t[j + 1] < lim128 { j += 1; }
            let y_inv = t[nn - 1];
            let (ry, ty) = euclid_walk(y_inv, pp);
            let nny = ry.len() - 1;
            let mut ky = 1usize;
            while ky + 1 < nny && ty[ky + 1] < lim128 { ky += 1; }
            let sy_neg = ((nn - 2) & 1) as u64;

            let mut b = B::new();
            let ring = b.alloc_n(256);
            let q_reg = b.alloc_n(128);
            let dirty = b.alloc_n(258);
            let sign_lane = b.alloc();
            let m_bit_out = b.alloc();
            switch_midpoint_256_spec(&mut b, &ring, &q_reg, cfg.sw_pl, sign_lane, m_bit_out, &dirty);
            b.flush_dependency();
            assert!(b.peak <= 685, "Bug #1 switch peak {} > 685", b.peak);
            let mut q = vec![0u64; b.peak as usize];
            put_n(&mut q, &ring[0..128], 0, &r[j]);
            for k in 0..128 { if t[j - 1].bit(k) { q[ring[255 - k].0 as usize] |= 1; } }
            put_n(&mut q, &q_reg, 0, &t[j]);
            if ((j - 1) & 1) == 1 { q[sign_lane.0 as usize] |= 1; }
            let _ = sy_neg;
            let (ph, leaks) = run_det_hmr(&b.ops, b.peak as usize, &mut q, 1u64);
            let gr = get_n(&mut q, &ring[0..128], 0);
            let mut gtm1 = N::ZERO;
            for k in 0..128 { if (q[ring[255 - k].0 as usize] & 1) != 0 { gtm1 |= N::from(1u64) << k; } }
            let gt = get_n(&mut q, &q_reg, 0);
            assert_eq!(ph & 1, 0, "Bug #1 REGRESSION: 2-stage switch phase leak on witness x! leaks={leaks}");
            assert_eq!(gr, ry[ky], "Bug #1 r_out mismatch");
            assert_eq!(gtm1, ty[ky - 1], "Bug #1 tm1_out mismatch");
            assert_eq!(gt, ty[ky], "Bug #1 t_out mismatch");
            eprintln!("  >>> Bug #1 2-stage switch regression PASS (peak={}, det_phase=0, leaks=0)!", b.peak);
        }

        // 2. Bug #3 regression: ph_audit_18 & ph_audit_25 at Q=685 PL tprev=104->106 REVERSED!
        {
            let cfg = auto_cfg(685);
            let idx = cfg.pl_sched.iter().position(|c| c.tprev == 104).expect("tprev=104 col");
            let cs = cfg.pl_sched[idx];
            let s0m = cfg.pl_s0[idx];
            let ec_pairs = [
                ("18",
                 h_u("5a596b0edf608d220c50833ff27535b293613cfdb1cd3ae93f3fd1e95c258f14"),
                 h_u("bff974e9bd1f9b1d8652fbdaf80525b4d7c46cff9d017709e2218c407104f747"),
                 h_u("c978fbe560fbce9756ad4ac7fc244ce7c644626d9323e08ddb797be327007d7b"),
                 h_u("12fed17c9cc255778b6d0cfe842d290132d96fe48252af2603d45b6b03a15e5c")),
                ("25",
                 h_u("6f1e3c3465e444e85c254aafd8709fb2aa723703c159b01b5be4ea78fd683cbe"),
                 h_u("c2ffbcc727a670d936e0f6234bb0e174e7529738c41e121b17f5f566e68ae69e"),
                 h_u("aa5c8de71b8b49cdf6f3f22babdfc27503056bba3b2341ce18f1863828facca"),
                 h_u("91598e8b2a48f2f3d615cbb42e88a70f471bdb71b61986154a8d3170ccd94913")),
            ];
            let tprev_lim = N::from(1u64) << cs.tprev;
            let ti_lim = N::from(1u64) << cs.ti;
            struct RCase { rj: N, tm1: N, tj: N, dj: N, lj_abs: N, lj_neg: bool, sl_in: u64, rjp: N, tjp1: N, tjp: N, djp: N, ljp_abs: N, ljp_neg: bool, sl_out: u64 }
            let mut cases = Vec::new();
            for (_tag, px, py, qx, qy) in ec_pairs {
                let dx1 = sub_mod(qx, px); let dy1 = sub_mod(qy, py);
                let (xr1, dy1s) = if dx1 > (pp >> 1) { (pp - dx1, if dy1.is_zero() { N::ZERO } else { pp - dy1 }) } else { (dx1, dy1) };
                let (r1, t1) = euclid_walk(xr1, pp);
                let y1 = t1[r1.len() - 2]; let sy1 = (r1.len() - 3) & 1;
                let mut lam1 = dy1s.mul_mod(y1, pp);
                if sy1 == 1 && !lam1.is_zero() { lam1 = pp - lam1; }
                let rx = sub_mod(sub_mod(lam1.mul_mod(lam1, pp), px), qx);
                let ry = sub_mod(lam1.mul_mod(sub_mod(px, rx), pp), py);
                let dx4 = sub_mod(qx, rx); let dy4 = add_mod(ry, qy);
                let (xr4, dy4s) = if dx4 > (pp >> 1) { (pp - dx4, if dy4.is_zero() { N::ZERO } else { pp - dy4 }) } else { (dx4, dy4) };
                let (r4, t4) = euclid_walk(xr4, pp);
                let y4 = t4[r4.len() - 2]; let sy4 = (r4.len() - 3) & 1;
                let mut lam4 = dy4s.mul_mod(y4, pp);
                if sy4 == 1 && !lam4.is_zero() { lam4 = pp - lam4; }
                for (x, dy) in [(xr1, dy1s), (y1, lam1), (y1, pp - lam1), (xr4, dy4s), (y4, lam4), (y4, pp - lam4)] {
                    let (r, t) = euclid_walk(x, pp);
                    let nn = r.len() - 1;
                    let mut j = 1usize; while j + 1 < nn && t[j + 1] < tprev_lim { j += 1; }
                    let mut jp = j; while jp + 1 < nn && t[jp + 1] < ti_lim { jp += 1; }
                    let (dj, lj_abs, lj_neg) = payload_to(dy, &r, &t, j);
                    let (djp, ljp_abs, ljp_neg) = payload_to(dy, &r, &t, jp);
                    cases.push(RCase { rj: r[j], tm1: t[j - 1], tj: t[j], dj, lj_abs, lj_neg, sl_in: ((j - 1) & 1) as u64,
                                       rjp: r[jp], tjp1: t[jp - 1], tjp: t[jp], djp, ljp_abs, ljp_neg, sl_out: ((jp - 1) & 1) as u64 });
                }
            }
            let mut b = B::new();
            let ring = b.alloc_n(256);
            let p_reg = b.alloc_n(258);
            let _pad2 = b.alloc_n(2);
            let sign_lane = b.alloc();
            let q_reg = b.alloc_n(cs.ti);
            b.allow_rec_free = true;
            b.begin();
            h_col_pl_mode_cfg(&mut b, &ring, &q_reg, &p_reg, &cs, sign_lane, None, TieMode::Zero, s0m, cfg.b1_acc_w, cfg.b1_we, cfg.pl_lzt_hi);
            let rec = b.end();
            b.play(&rec, true);
            b.flush_dependency();
            assert!(b.peak <= 685, "Bug #3 idx41 peak {} > 685", b.peak);
            let mut q = vec![0u64; b.peak as usize];
            for (s, c) in cases.iter().enumerate() {
                put_n(&mut q, &ring[0..256 - cs.ti], s, &c.rjp);
                for k in 0..cs.ti { if c.tjp1.bit(k) { q[ring[255 - k].0 as usize] |= 1 << s; } }
                put_n(&mut q, &q_reg[0..cs.ti], s, &c.tjp);
                put_pl(&mut q, &p_reg, s, &c.djp, &c.ljp_abs, c.ljp_neg);
                if c.sl_out == 1 { q[sign_lane.0 as usize] |= 1 << s; }
            }
            let (ph, leaks) = run_det_hmr(&b.ops, b.peak as usize, &mut q, (1u64 << cases.len()) - 1);
            assert_eq!(ph & ((1u64 << cases.len()) - 1), 0, "Bug #3 REGRESSION: PL REV idx41 phase leak ph={ph:#x} leaks={leaks}");
            for (s, c) in cases.iter().enumerate() {
                assert_eq!(get_n(&mut q, &ring[0..256 - cs.tprev], s), c.rj, "shot {s} r mismatch");
                assert_eq!(get_n(&mut q, &q_reg[0..cs.tprev], s), c.tj, "shot {s} t mismatch");
                assert_eq!(get_n(&mut q, &q_reg[cs.tprev..cs.ti], s), N::ZERO, "shot {s} t_hi dirty");
            }
            eprintln!("  >>> Bug #3 ph_audit_18 & ph_audit_25 PL REV regression PASS (12/12 shots, peak={}, det_phase=0, leaks=0)!", b.peak);
        }

        // 3. Bug #5 regression: q685 s20 shot 6548 AND q719 shot 6962 on T2_rev col 0 (tprev=0->7, B=7)!
        for &(cap_t, tag_t, x_hex) in &[
            (685usize, "q685_s20_shot6548", "61f9add380123b5278180d1417508d4068a96a67ff48f7d23ee442d14dc7162b"),
            (719usize, "q719_shot6962",     "53c8253b7a9029c749f1146d5bf8f80d7de1eced2b0dccf8a2dc8c418b4c0a4b"),
        ] {
            set_lehmer_q_cap(cap_t);
            let cfg = auto_cfg(cap_t);
            let cs = cfg.inv_sched[0];
            let x_in = h_u(x_hex);
            let (r, t) = euclid_walk(x_in, pp);
            let lim = N::from(1u64) << cs.ti;
            let mut j1 = 1usize;
            while j1 + 1 < r.len() - 1 && t[j1 + 1] < lim { j1 += 1; }
            for &inv_dir in &[false, true] {
                let mut b = B::new();
                let ring = b.alloc_n(256);
                let dirty = b.alloc_n(256);
                let sign_lane = b.alloc();
                let q_reg = b.alloc_n(cs.ti);
                b.allow_rec_free = true;
                b.begin();
                h_col_256_cfg(&mut b, &ring, &q_reg, &cs, sign_lane, &dirty, cfg.inv_s0[0], cfg.b1_acc_w);
                let rec = b.end();
                b.play(&rec, inv_dir);
                b.flush_dependency();
                assert!(b.peak as usize <= cap_t, "Bug #5 {tag_t} peak {} > {cap_t}", b.peak);
                let mut q = vec![0u64; b.peak as usize];
                if !inv_dir {
                    put_n(&mut q, &ring[0..256], 0, &r[1]);
                    put_n(&mut q, &q_reg[0..cs.ti], 0, &t[1]);
                } else {
                    put_n(&mut q, &ring[0..256 - cs.ti], 0, &r[j1]);
                    for k in 0..cs.ti { if t[j1 - 1].bit(k) { q[ring[255 - k].0 as usize] |= 1; } }
                    put_n(&mut q, &q_reg[0..cs.ti], 0, &t[j1]);
                    if ((j1 - 1) & 1) == 1 { q[sign_lane.0 as usize] |= 1; }
                }
                let (ph, leaks) = run_det_hmr(&b.ops, b.peak as usize, &mut q, 1u64);
                let anc: usize = (513 + cs.ti..q.len()).filter(|&qi| (q[qi] & 1) != 0).count();
                let gr = get_n(&mut q, &ring[0..256 - if !inv_dir { cs.ti } else { 0 }], 0);
                let gt = get_n(&mut q, &q_reg[0..cs.ti], 0);
                assert_eq!(ph & 1, 0, "Bug #5 REGRESSION {tag_t} inv={inv_dir}: det_phase=1 leaks={leaks}");
                assert_eq!(leaks, 0, "Bug #5 REGRESSION {tag_t} inv={inv_dir}: Hmr leaks={leaks}");
                assert_eq!(anc, 0, "Bug #5 REGRESSION {tag_t} inv={inv_dir}: anc_garbage={anc}");
                assert_eq!(gr, if !inv_dir { r[j1] } else { r[1] }, "Bug #5 {tag_t} inv={inv_dir} r mismatch");
                assert_eq!(gt, if !inv_dir { t[j1] } else { t[1] }, "Bug #5 {tag_t} inv={inv_dir} t mismatch");
            }
            eprintln!("  >>> Bug #5 {tag_t} (Q={cap_t} t=0->{} B={} w={}) FWD+REV regression PASS (det_phase=0, leaks=0, anc=0)!", cs.ti, cs.b_step, cs.w);
        }
        set_lehmer_q_cap(prev_cap);
    }
}
