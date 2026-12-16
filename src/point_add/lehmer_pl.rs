//! Macro-Block Payload Carrier for Self-Dual Bounded-Overshoot Lehmer 3-of-4 Euclid Inversion:
//!   F_pl = H_pl^{-1} o SWITCH_pl o H_pl : (x, dy) -> (+-1/x, +-dy/x mod p)
//! Attribution: Built on solver dvvord (1f9783a7 & 26a81281), collaborating-fleet exact-v5 (dea835b), collaborating-fleet exact-v6 (a6b0442), collaborating-fleet sub685-super-v6 (8086299: p_reg=258 layout, zero-lzt mcx_pool, tuck_ej, ctx_holds), and collaborating-fleet sub720-structural.patch, with L1+L2+L2b in-place chunked switches (`switch_midpoint_pl_l1_c0`, `switch_midpoint_256_l1`, `bsw_inplace_probe`, and `m_bit_out`-as-`c0` reuse credited to dvvord/26a81281), L3+L3b+L3c streaming BSearch, L4+L4b (`lehmer_l4`), and L5 sub-679 compression levers.
//!
//! Payload register `p_reg[0..258]` layout at every column boundary (holding `(d_{j-1}, L_{j-1})`, per sub685-super-v6 8086299):
//!   - `d_{j-1}` in `p_reg[0 .. 257 - bl(t_j))` (LSB-first, `0 <= d_{j-1} < r_{j-1}`)
//!   - `|L_{j-1}|` reversed from `p_reg[256]` downwards: bit `k` at `p_reg[256 - k]` (`0 <= k < bl(t_j)`)
//!   - `l_sign = p_reg[257]` (`0` if `L >= 0`, `1` if `L < 0`; canonical `|L| == 0 => l_sign == 0`)
//! Since `r_{j-1} * t_j < p < 2^{256}`, `bl(r_{j-1}) + bl(t_j) <= 257` unconditionally, so `d_{j-1}` and
//! `|L_{j-1}|` fit disjointly inside `p_reg[0..257]` (`-1 Q` globally across T1/T4 and SWITCH_pl)!

#![allow(dead_code)]

use super::arith::cswap_regs;
use super::builder::B;
use super::lehmer_inv::{
    add_const_1_pool, add_prod_signed, add_uncontrolled_tail, barrel_rot, cadd_fast,
    check_t_next0_fits_inplace, clz_probe_pool, compute_c_from_bd, csub_fast, div_odd_small_exact,
    div_rem_fixed, div_rem_inplace, div_rem_inv, div_rem_inv_inplace, div_rem_nr, div_rem_nr_inv,
    div_rem_nr_inv_with_pad, div_rem_nr_inv_zero_q, div_rem_nr_inv_zero_q_with_pad,
    div_rem_nr_with_pad, ge_probe_pool, map_cp_fast, map_cp_fast_g, map_cp_fast_one_g, mcx_pool,
    mul_odd_small_exact, neg_mod2k_pool, nz_probe_pool, step0_predict_q0,
    step0_predict_q0_fused, substep11_predict_only_256, top_prod_acc, top_prod_acc_signed,
    top_prod_acc_signed_zero_out, v2_probe_pool, ColSpec,
};
use super::mask::ge_const;
use crate::circuit::QubitId;

use std::cell::Cell;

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
    static LAST_PL_STAGE_PROF: Cell<PlStageProf> = Cell::new(PlStageProf::default());
}

pub fn last_pl_stage_prof() -> PlStageProf {
    LAST_PL_STAGE_PROF.with(|c| c.get())
}

/// Target peak qubit cap for adaptive clean `andc`/`anc` pool sizing (default: 673 Q; supports 682/679/675/673/672/670/669).
pub const LEHMER_Q_CAP: usize = 673;

thread_local! {
    static TL_Q_CAP: Cell<usize> = const { Cell::new(0) };
    static TL_NO_POOL: Cell<bool> = const { Cell::new(false) };
    static TL_W0_MIN: Cell<usize> = const { Cell::new(0) };
}

pub fn set_lehmer_q_cap(cap: usize) {
    TL_Q_CAP.with(|c| c.set(cap));
}

pub fn set_lehmer_no_pool(v: bool) {
    TL_NO_POOL.with(|c| c.set(v));
}

pub fn set_lehmer_w0_min(w: usize) {
    TL_W0_MIN.with(|c| c.set(w));
}

#[inline]
pub fn lehmer_w0_min() -> usize {
    let cur = TL_W0_MIN.with(|c| c.get());
    if cur != 0 {
        return cur;
    }
    static ENV_W: std::sync::OnceLock<usize> = std::sync::OnceLock::new();
    *ENV_W.get_or_init(|| {
        std::env::var("LEHMER_W0_MIN")
            .ok()
            .and_then(|s| s.trim().parse::<usize>().ok())
            .filter(|&v| v >= 16)
            .unwrap_or(25)
    })
}

#[inline]
pub fn lehmer_no_pool() -> bool {
    if TL_NO_POOL.with(|c| c.get()) {
        return true;
    }
    static NP: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *NP.get_or_init(|| std::env::var("LEHMER_NO_POOL").map(|v| v == "1").unwrap_or(false))
}

#[inline]
pub fn lehmer_peak_audit() -> bool {
    static PA: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *PA.get_or_init(|| std::env::var("LEHMER_PEAK_AUDIT").map(|v| v == "1").unwrap_or(false))
}

#[inline]
pub fn lehmer_q_cap() -> usize {
    let cur = TL_Q_CAP.with(|c| c.get());
    if cur != 0 {
        return cur;
    }
    static ENV_CAP: std::sync::OnceLock<usize> = std::sync::OnceLock::new();
    *ENV_CAP.get_or_init(|| {
        std::env::var("LEHMER_Q_CAP")
            .or_else(|_| std::env::var("LEHMER_CAP"))
            .ok()
            .and_then(|s| s.trim().parse::<usize>().ok())
            .filter(|&v| v >= 646)
            .unwrap_or(LEHMER_Q_CAP)
    })
}

#[inline]
pub(crate) fn extra_pool(b: &B, cap: usize, reserve: usize, max_extra: usize) -> usize {
    if lehmer_no_pool() { return 0; }
    cap.saturating_sub(b.live as usize + reserve).min(max_extra)
}

/// Parameterized midpoint switch specification (combining collaborating-fleet sub720 `y_hi_len`
/// with L1 chunked `chunk_c`-bit Step 3.2 + zero-alloc `div_rem_inplace`).
#[derive(Clone, Copy, Debug)]
pub struct SwitchSpec {
    pub q0_bits: usize,
    pub y_hi_len: usize, // combined y_pad + v2 pad; MUST be >= q0_bits + 1 for chunked L1
    pub emax: usize,     // <= y_hi_len.min(31)
    pub chunk_c: usize,  // L1 chunk width (e.g. 4); if >= q0_bits uses single chunk
    pub w_ck: usize,
    pub guard_ck: usize,
    pub tail: usize,
}

#[inline]
pub(crate) fn env_usize_min(key: &str, min_v: usize) -> Option<usize> {
    std::env::var(key)
        .ok()
        .and_then(|s| s.trim().parse::<usize>().ok())
        .filter(|&v| v >= min_v)
}

#[inline]
fn default_sw_chunk() -> usize {
    let cap = lehmer_q_cap();
    let auto_c = if cap <= 676 { 1 } else if cap <= 679 { 2 } else if cap == 680 { 3 } else { 4 };
    env_usize_min("LEHMER_SW_CHUNK", 1).unwrap_or(auto_c)
}

#[inline]
fn default_sw_wck() -> usize {
    env_usize_min("LEHMER_SW_WCK", 16).unwrap_or(40).min(128)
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
        let mut lp_pool = Vec::with_capacity(pool.len() + nr_pad.len());
        lp_pool.extend_from_slice(pool);
        lp_pool.extend_from_slice(&nr_pad);
        nz_probe_pool(b, v_sl, ok[s], None, &lp_pool, dirty);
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
            mcx_pool(b, &d_ctrls, tmp, &lp_pool, dirty);
            for &q in &d_p[1..] { b.x(q); }
            b.cx(tmp, b_p[0]);
            if use_nr {
                div_rem_nr_inv_zero_q_with_pad(b, &b_p, &d_p, q_sl, Some(ok[1]), c0, h, pool, dirty, &nr_pad);
            } else {
                div_rem_inv(b, &b_p, &d_p, q_sl, Some(ok[1]), c0, h, pool, dirty);
            }
            add_const_1_pool(b, &b_p, Some(tmp), false, &lp_pool, dirty);
            let mut d_ctrls2 = Vec::with_capacity(w);
            d_ctrls2.push(ok[1]);
            for &q in &d_p[1..] { b.x(q); d_ctrls2.push(q); }
            mcx_pool(b, &d_ctrls2, tmp, &lp_pool, dirty);
            for &q in &d_p[1..] { b.x(q); }
        } else {
            if use_nr {
                div_rem_nr_inv_zero_q_with_pad(b, &b_p, &d_p, q_sl, Some(ok[s]), c0, h, pool, dirty, &nr_pad);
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
    pool: &[QubitId], // len >= 4
    dirty_d: &[QubitId], // disjoint from p_reg[0..256-tprev], r_reg, d_hi, e_j, pool, c0, h
    dirty_l: &[QubitId], // len >= ti + 5, disjoint from l_work, l_sign, tm1, tj, pool, c0, h
) {
    let a_len = 256 - tprev;
    let b_len = tj.len();
    let l_sign = p_reg[257];

    // l_work: [p[256], p[255], ..., p[256-tprev], l_pad[0..b_step+1]], len = tprev + 1 + (b_step + 1) = ti + 2
    let mut l_work: Vec<QubitId> = Vec::with_capacity(ti + 2);
    for k in 0..(tprev + 1) {
        l_work.push(p_reg[256 - k]);
    }
    l_work.extend_from_slice(l_pad);
    assert_eq!(l_work.len(), ti + 2);

    // 0. Hoist low_euclid_parity_probe BEFORE e_j allocation (saves 23 Q at peak so w=20 fits Q <= 720!)
    // If the early column parity loan has ended but a long
    // crossing still leaves an eight-bit denominator, recover parity
    // from the two small coefficients. Mask the copies to zero otherwise.
    let small_tie = tie_mode == TieMode::Zero && tprev <= 25 && tprev > 20 && ti > 25;
    let probe = |b: &mut B, tq| {
        if !small_tie {
            low_euclid_parity_probe(b, tj, tm1, tq, c0, h, pool, dirty_l);
            return;
        }
        let g = b.alloc();
        let a = b.alloc_n(8);
        let d = b.alloc_n(8);
        b.begin();
        for &q in &tj[8..] { b.x(q); }
        mcx_pool(b, &tj[8..], g, pool, dirty_l);
        for &q in &tj[8..] { b.x(q); }
        for k in 0..8 { b.and_c(g,tj[k],a[k]); b.and_c(g,tm1[k],d[k]); }
        let init = b.end();
        b.play(&init,false);
        b.x(tq);
        b.cx(g,tq);
        low_euclid_parity_probe(b, &a, &d, tq, c0, h, pool, dirty_l);
        b.play(&init,true);
        b.free_n(&a); b.free_n(&d); b.free(g);
    };
    let use_low_probe = small_tie || tie_mode == TieMode::ExactFromLowProbe || tie_mode == TieMode::Step0LowProbeOnly;
    let tie_q = if use_low_probe { Some(b.alloc()) } else { None };
    if let Some(tq) = tie_q {
        // tq = [j is odd] = 1 ^ ((j - 1) & 1)
        b.x(tq);
        probe(b, tq);
    }

    // 1. Divide d_{j-1} by r_j -> d_j (< r_j < 2^{a_len}) and e_j (when step0_ok == 1)!
    // Allocate e_j AFTER lzt/cmp/do_sw are freed AND claim all remaining headroom up to cap for local p_div_ex!
    let e_j = if tprev == 0 {
        let e_j = b.alloc_n(q0_bits);
        let p_div_ex = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, 256));
        let mut p_div = Vec::with_capacity(pool.len() + p_div_ex.len());
        p_div.extend_from_slice(pool);
        p_div.extend_from_slice(&p_div_ex);
        div_rem_nr(b, &p_reg[0..256], r_reg, &e_j, Some(step0_ok), c0, h, &p_div, dirty_d);
        b.free_n(&p_div_ex);
        e_j
    } else {
        let lzt_max = (q0_bits).min(b_len.saturating_sub(1)).min(30);
        let d_hi = b.alloc_n(lzt_max + 1);
        prefix_exchange(b,step0_ok,tj,0,&d_hi,&p_reg[a_len..],dirty_l);

        let e_j = b.alloc_n(q0_bits);
        let mut d_full: Vec<QubitId> = Vec::with_capacity(a_len + d_hi.len());
        d_full.extend_from_slice(&p_reg[0..a_len]);
        d_full.extend_from_slice(&d_hi);
        let p_div_ex = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, 256));
        let mut p_div = Vec::with_capacity(pool.len() + p_div_ex.len());
        p_div.extend_from_slice(pool);
        p_div.extend_from_slice(&p_div_ex);
        div_rem_nr(b, &d_full, r_reg, &e_j, Some(step0_ok), c0, h, &p_div, dirty_d);
        b.free_n(&p_div_ex);

        b.free_n(&d_hi);
        e_j
    };

    // 2. Update L_{j-1} -> L_j AND erase e_j -> |0> in ONE div_rem_inv!
    // Reclaim freed d_hi qubits into local pool for 1.0-T/bit d_g-masked div_rem_nr_inv!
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
    // Ungated w0_prep (exact identity U^dag U = I when step0_ok == 0 since e_nz == 0 & g_tmp == 0!):
    // 2a. Signed-mag -> two's comp, then multiply by s_j (1.0 T/bit via neg_mod2k_pool!)
    neg_mod2k_pool(b, &l_work, Some(l_sign), pool_l, dirty_l);
    // Conditional complement omits +sign_lane, supplied by the
    // incoming carry on the final addition. A zero subtract carry
    // simultaneously applies the optional tie decrement.
    for &q in &l_ext { b.cx(sign_lane,q); }
    let (tie,inv) = match tie_mode {
        TieMode::ExactFromParity => (Some(sign_lane),true),
        TieMode::ExternalParity(kp) | TieMode::Step0ExternalAndUncompute(kp) => (Some(kp),true),
        TieMode::Zero if !small_tie => (None,false),
        _ => (tie_q,false),
    };
    if tprev > 0 {
        if inv { b.x(c0); }
        if let Some(q) = tie { b.cx(q,c0); }
        add_uncontrolled_tail(b, true, &l_ext[..tprev], tm1, &l_ext[tprev..], c0, h, pool_l, dirty_l);
        if let Some(q) = tie { b.cx(q,c0); }
        if inv { b.x(c0); }
    } else if let Some(q) = tie {
        if inv { b.x(q); }
        add_const_1_pool(b, &l_ext, Some(q), true, pool_l, dirty_l);
        if inv { b.x(q); }
    }
    b.cx(sign_lane,c0);
    add_uncontrolled_tail(b, false, &l_ext[..b_len], tj, &l_ext[b_len..], c0, h, pool_l, dirty_l);
    b.cx(sign_lane,c0);
    let w0_prep = b.end();

    b.play(&w0_prep, false);

    // Compute e_nz = [e_j != 0] (already 0 whenever step0_ok == 0!)
    nz_probe_pool(b, &e_j, e_nz, None, pool_l, dirty_l);
    // Single 1.0-T/bit non-restoring div_rem_nr_inv_zero_q (e_nz == 0 => e_j == 0!) -> adds e_j * tj AND erases e_j -> |0>!
    div_rem_nr_inv_zero_q(b, &l_ext[..ti + 2], tj, &e_j, Some(e_nz), c0, h, pool_l, dirty_l);

    // Uncompute e_nz = step0_ok & !l_ext[msb] & [l_ext[..ti+2] >= tj]!
    b.x(l_ext[ti + 2]);
    b.and_c(step0_ok, l_ext[ti + 2], g_tmp);
    ge_probe_pool(b, &l_ext[..ti + 2], tj, e_nz, Some(g_tmp), c0, pool_l, dirty_l);
    b.and_u(step0_ok, l_ext[ti + 2], g_tmp);
    b.x(l_ext[ti + 2]);

    // Reverse w0_prep: restores L_j into canonical signed-magnitude (l_work, l_sign)!
    b.play(&w0_prep, true);

    b.free_n(&p_l_extra);
    b.free(e_nz);
    b.free(g_tmp);
    b.free_n(&e_j);
    if let Some(tq) = tie_q {
        probe(b, tq);
        b.x(tq);
        b.free(tq);
    }
    if let TieMode::Step0ExternalAndUncompute(kp) = tie_mode {
        low_euclid_parity_probe(b, tj, tm1, kp, c0, h, pool, dirty_l);
    }
}

/// 100% EXACT Step 0 quotient computation / erasure at `tprev >= 125`:
/// Uses exact `map_cp_fast` (`y_ext: t_{j-1} -> r_{j-1} = (p - t_{j-1} * r_j) / t_j`) + `div_rem_fixed` / `div_rem_inv`.
/// - `!erase` (`gate == None`): computes exact `q0 = floor(r_{j-1} / r_j)` into `q0`, restoring `y_base = t_{j-1}`.
/// - `erase` (`gate == Some(act)`): erases `q0` to `|0>` when `act == 1`; exact identity when `act == 0` (`q0 == 0`).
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
    let a_len = r_sl.len();
    let tprev = y_base.len();
    let q0_bits = q0.len();
    let y_div_len = a_len + q0_bits;
    assert!(y_div_len > tprev);
    let y_pad_len = y_div_len - tprev;
    let emax_ex = 19usize;

    let y_pad = b.alloc_n(y_pad_len);
    let y_v2 = b.alloc_n(emax_ex);
    let ez = b.alloc_n(5);
    let tmp = b.alloc();
    let one_c = b.alloc();
    let p_ex = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, 256).max(2));

    let mut y_div = Vec::with_capacity(y_div_len);
    y_div.extend_from_slice(y_base);
    y_div.extend_from_slice(&y_pad);

    let mut y_ext = Vec::with_capacity(y_div_len + emax_ex);
    y_ext.extend_from_slice(&y_div);
    y_ext.extend_from_slice(&y_v2);

    b.begin();
    b.x(one_c);
    map_cp_fast(b, &y_ext, r_sl, tj, &[one_c], one_c, emax_ex, 28, &ez, tmp, c0, h, &p_ex, dirty);
    b.x(one_c);
    let mcp_rec = b.end();

    b.play(&mcp_rec, false);
    if !erase {
        div_rem_nr_with_pad(b, &y_div, r_sl, q0, gate, c0, h, &p_ex, dirty, &y_v2);
        let mut add_pool = p_ex.clone();
        add_pool.extend_from_slice(&y_v2);
        add_prod_signed(b, &y_div, r_sl, q0, false, c0, h, &add_pool, dirty);
    } else {
        // NOTE: `y_v2` is NOT guaranteed |0> on inactive shots; `div_rem_nr_inv_zero_q` uses 1.0-T/bit!
        add_prod_signed(b, &y_div, r_sl, q0, true, c0, h, &p_ex, dirty);
        div_rem_nr_inv_zero_q(b, &y_div, r_sl, q0, gate, c0, h, &p_ex, dirty);
    }
    b.play(&mcp_rec, true);

    b.free_n(&p_ex);
    b.free(one_c);
    b.free(tmp);
    b.free_n(&ez);
    b.free_n(&y_v2);
    b.free_n(&y_pad);
}

/// Complete Step 1.0 of `h_col_pl`: predicts `q0`, computes `step0_ok`, executes Step 0 payload
/// BEFORE mutating `(y_reg, q_reg)`, then advances `(y_reg, q_reg)` to `(t_j, t_{j+1})` and erases `q0`.
/// Note: `y_ovf` returns `|0>` after `cswap_regs` for ALL `B >= 1`; `l_pad` returns `|0>` after
/// `step0_payload_advance` iff `B <= 2` (`|L_j| < 2^{ti} <= 2^{tprev + 2}`).
pub fn step0_predict_and_advance_pl(
    b: &mut B,
    r_reg: &[QubitId],
    y_base: &[QubitId],            // len tprev
    y_ovf_ext: Option<&[QubitId]>, // Some(y_ovf) at tprev == 0 (since t_1 = 1 sits in y_ovf[0]!); None for tprev >= 1!
    q_reg: &[QubitId],             // len ti
    p_reg: &[QubitId],
    l_pad_ext: Option<&[QubitId]>, // Some(l_pad) when B >= 3; None when B <= 2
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
    // L4b: Hoist `low_euclid_parity_probe` completely outside `q0(q0_bits)`, `l_pad_local`, and `p_pl`
    // so `H_pl^{-1}` tie-boundary (`tprev <= 20 < ti`) peaks at <= 673 Q (EC_ADD) instead of 701 Q!
    if let TieMode::Step0ExternalAndUncompute(kp) = tie_mode {
        super::lehmer_l4::step0_external_and_uncompute_pl(
            b, r_reg, y_base, y_ovf_ext, q_reg, p_reg, l_pad_ext,
            tprev, ti, w, q0_bits, step0_ok, sign_lane, kp, c0, h, dirty_l,
        );
        return;
    }

    let b_len = tprev.max(1);
    let b_step = ti - tprev;
    let a_len = 256 - tprev;
    let q0 = b.alloc_n(q0_bits);
    // 0-T fail-loud dirty-guard at q0 entry/exit (exact identity when q0 == |0>, closes free-list Hmr trap on any w0 miss!)
    if b_step == 1 && tprev >= 2 {
        for (k, &qk) in q0.iter().enumerate() {
            if k < r_reg.len() { b.cx(qk, r_reg[k]); }
        }
    }
    let g0 = 2usize;
    // Zero-overhead fused Step 0 reuses q_reg[tprev..ti] as y_ovf (0 alloc!) and [u_hi(2), active, prev_neg, tmp] as ovf_cnt(5)!
    let fused_res = 2 * (w + g0) + 11;
    let use_fused = (b.live as usize + fused_res) <= lehmer_q_cap();
    let nr_res = if use_fused { 11usize } else { 9usize };
    let y_ovf_step0: &[QubitId] = y_ovf_ext.unwrap_or(&q_reg[tprev..ti]);

    if use_fused {
        // Zero-overhead fused single-pass Step 0: computes BOTH step0_ok and q0 = step0_ok ? q0_pred : 0 in ONE pass!
        let p_q0 = b.alloc_n(extra_pool(b, lehmer_q_cap(), fused_res, 256));
        step0_predict_q0_fused(
            b, r_reg, y_base, y_ovf_step0, &q_reg[..b_len], ti, w, &q0, step0_ok, c0, h, &p_q0, p_reg,
        );
        b.free_n(&p_q0);
    } else {
        // 1. Predict q0 (tight restoring fallback when slack < 2*(w+2)+11)
        {
            let p_q0 = b.alloc_n(extra_pool(b, lehmer_q_cap(), nr_res + 2 * (w + g0), 256));
            step0_predict_q0(b, r_reg, y_base, &q_reg[..b_len], w, &q0, None, false, c0, h, &p_q0, p_reg);
            b.free_n(&p_q0);
        }

        // 2. Check step0_ok = [t_{j-1} + q0 * t_j < 2^{ti}] in-place (only 5 ancillas, reuses q_reg[tprev..ti] as y_ovf!)
        {
            let p_ck = b.alloc_n(extra_pool(b, lehmer_q_cap(), 5, 256));
            check_t_next0_fits_inplace(b, y_base, y_ovf_step0, &q_reg[..b_len], &q0, ti, step0_ok, c0, h, &p_ck, p_reg);
            b.free_n(&p_ck);
        }
    }

    // 3. Execute Step 0 payload while y_base == t_{j-1} and q_reg[..b_len] == t_j!
    //    For B >= 3, l_pad_ext carries ONLY the (b_step - 2) low overflow bits; top 2 bits return |0> on exit -> allocate/free locally!
    //    For B == 1 when tight (tprev >= 69 at 682Q/679Q): use zero-e_j-overlap step0_payload_div_d_inplace + update_l_before_adv (-24 Q!).
    let lzt_max_s3 = q0_bits.min(b_len.saturating_sub(1)).min(30);
    let use_inplace_pl = b_step == 1
        && tprev >= 2
        && l_pad_ext.is_none()
        && matches!(tie_mode, TieMode::ExactFromParity | TieMode::Zero | TieMode::ExternalParity(_))
        && (b.live as usize + 1 + 4 + q0_bits + lzt_max_s3 + 2 > lehmer_q_cap());
    if use_inplace_pl {
        let mut dirty_d: Vec<QubitId> = Vec::with_capacity(tprev + ti + tprev + 3);
        dirty_d.extend_from_slice(y_base);
        dirty_d.extend_from_slice(q_reg);
        dirty_d.extend_from_slice(&p_reg[a_len..]);
        let d_extra = if dirty_d.len() < q0_bits + 4 { b.alloc_n(q0_bits + 4 - dirty_d.len()) } else { vec![] };
        dirty_d.extend_from_slice(&d_extra);
        let e_j = step0_payload_div_d_inplace(
            b, r_reg, &q_reg[..b_len], p_reg, tprev, q0_bits, step0_ok, c0, h, &dirty_d, dirty_l,
        );
        b.free_n(&d_extra);
        let l_pad_local = b.alloc_n(2);
        step0_payload_update_l_before_adv(
            b, y_base, &q_reg[..b_len], p_reg, &l_pad_local, e_j,
            tprev, ti, step0_ok, sign_lane, tie_mode, c0, h, dirty_l, 0,
        );
        b.free_n(&l_pad_local);
    } else {
        let l_pad_local = match l_pad_ext {
            None => b.alloc_n(b_step + 1),
            Some(lo) => b.alloc_n((b_step + 1) - lo.len()),
        };
        let mut l_pad_full: Vec<QubitId> = Vec::with_capacity(b_step + 1);
        if let Some(lo) = l_pad_ext { l_pad_full.extend_from_slice(lo); }
        l_pad_full.extend_from_slice(&l_pad_local);
        let l_pad_ref: &[QubitId] = &l_pad_full;
        let mut dirty_d: Vec<QubitId> = Vec::with_capacity(tprev + ti + tprev + b_step + 3);
        dirty_d.extend_from_slice(y_base);
        dirty_d.extend_from_slice(q_reg);
        dirty_d.extend_from_slice(&p_reg[a_len..]);
        dirty_d.extend_from_slice(l_pad_ref);
        let d_extra = if dirty_d.len() < q0_bits + 4 { b.alloc_n(q0_bits + 4 - dirty_d.len()) } else { vec![] };
        dirty_d.extend_from_slice(&d_extra);

        let lzt_max = q0_bits.min(b_len.saturating_sub(1)).min(30);
        let lp_res = match tie_mode {
            TieMode::ExactFromLowProbe | TieMode::Step0ExternalAndUncompute(_) => 6 * b_len + 38,
            TieMode::Step0LowProbeOnly => 5 * b_len + 36,
            _ => 0,
        };
        let res_pl = (q0_bits + lzt_max + 2).max(lzt_max + 9).max(lp_res + 4);
        let p_pl = b.alloc_n(extra_pool(b, lehmer_q_cap(), res_pl, if lp_res > 0 { 24 } else { 4 }).max(4));
        step0_payload_advance(
            b, r_reg, y_base, &q_reg[..b_len], p_reg, l_pad_ref,
            tprev, ti, q0_bits, step0_ok, sign_lane, tie_mode, c0, h, &p_pl, &dirty_d, dirty_l,
        );
        b.free_n(&p_pl);
        b.free_n(&d_extra);
        b.free_n(&l_pad_local);
    }

    // 4. Advance (y_reg, q_reg) -> (t_j, t_{j+1}) using temporary y_ovf (returns |0> after cswap_regs for tprev >= 1!)
    {
        let y_ovf_local = if y_ovf_ext.is_none() { b.alloc_n(b_step) } else { vec![] };
        let y_ovf_ref: &[QubitId] = y_ovf_ext.unwrap_or(&y_ovf_local);
        let mut y_full: Vec<QubitId> = Vec::with_capacity(ti);
        y_full.extend_from_slice(y_base);
        y_full.extend_from_slice(y_ovf_ref);
        let p_adv = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, 256).max(1));
        if use_fused {
            div_rem_nr_inv_zero_q(b, &y_full, &q_reg[..b_len], &q0, Some(step0_ok), c0, h, &p_adv, p_reg);
        } else {
            div_rem_nr_inv(b, &y_full, &q_reg[..b_len], &q0, Some(step0_ok), c0, h, &p_adv, p_reg);
        }
        cswap_regs(b, step0_ok, &y_full, q_reg);
        b.free_n(&p_adv);
        b.free_n(&y_ovf_local);
    }

    // 5. Erase q0 on inactive shots (!step0_ok) ONLY if non-fused path was taken!
    if !use_fused {
        let p_q0 = b.alloc_n(extra_pool(b, lehmer_q_cap(), nr_res + 2 * (w + g0), 256));
        b.x(step0_ok);
        step0_predict_q0(b, r_reg, y_base, &q_reg[..b_len], w, &q0, Some(step0_ok), true, c0, h, &p_q0, p_reg);
        b.x(step0_ok);
        b.free_n(&p_q0);
    }
    if b_step == 1 && tprev >= 2 {
        for (k, &qk) in q0.iter().enumerate() {
            if k < r_reg.len() { b.cx(qk, r_reg[k]); }
        }
    }
    b.free_n(&q0);
}

// Lever L3 (Lever L3, built on solver `dvvord` `1f9783a7`,
// collaborating-fleet `exact-v5` `dea835b`, collaborating-fleet `sub720-structural.patch`, and Lever L1 `06658a4`):
// Thread-local override to force Lever L3 Zero-`q0` Streaming BSearch on any `B = 1` column (`tprev >= 2`).
thread_local! {
    static TL_FORCE_L3: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

pub fn set_lehmer_force_l3(v: bool) {
    TL_FORCE_L3.with(|c| c.set(v));
}

#[inline]
pub fn lehmer_force_l3() -> bool {
    if TL_FORCE_L3.with(|c| c.get()) {
        return true;
    }
    static FL3: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *FL3.get_or_init(|| std::env::var("LEHMER_FORCE_L3").map(|v| v == "1").unwrap_or(false))
}

/// Adaptive L3 streaming BSearch accumulator width (legacy L3 helper; L3b uses `l3b_streaming_plan`).
#[inline]
pub fn l3_streaming_acc_w(live_at_stage10: usize, cap: usize) -> usize {
    if let Some(v) = env_usize_min("LEHMER_L3_ACC_W", 20) {
        return v;
    }
    let live_before_acc = live_at_stage10 + 5;
    cap.saturating_sub(live_before_acc).clamp(28, 40)
}

#[cfg(test)]
std::thread_local! {
    /// Test-only forced 1-bit miss hook `(tprev, k_bit)` used by `RR-ANDU` / forced-miss gates.
    /// Compiled out completely in non-test `build_circuit` binaries.
    pub static L3C_TEST_FORCE_MISS: std::cell::Cell<Option<(usize, usize)>> = const { std::cell::Cell::new(None) };
}

/// Adaptive Lever L3c (Lever L3c, built on solver `dvvord` `1f9783a7` + `26a81281`,
/// collaborating-fleet `exact-v5` `dea835b` + `exact-v6` `a6b0442` + `sub685-super-v6` `8086299` +
/// `sub720-structural.patch`, Lever L1/L2/L2b, Lever L4 L4/L4b/679Q, release gate,
/// and RR-ANDU audit gate) hybrid `(ws_w, chunk_c)` planner for `B = 1` Step 0 BSearch:
///   - Avoids measured carries in the inherited `dvvord 26a81281` (`lehmer_pl.rs:764-803`) unwritten `q0[..k]`/`q_buf` recycling
///     (which turned rare reversed-traversal approximation misses into silent `ph_without_cls` `AndU` violations),
///     pairs it with a 0-Toffoli fail-loud `CX(q0, r_sl)` dirty-guard before `b.free_n`, and raises `ws_cap`
///     to `72` (strictly `<= cap`) with adaptive 3-pass/2-pass zoom (`29..36`-bit effective precision).
///   - Zone 1 (`budget_z1 >= q0_bits + ws_min`, overhead `3 Q` via `ovf = q_reg[tprev]` from `dvvord 26a81281`):
///     Full-`q0` BSearch (`chunk_c = q0_bits`, ZERO `erase_qchunk` calls, ZERO reverse BSearch via
///     `step0_l3c_finish_advance`). Covers `PL t=71..120` & `INV t=73..122` at `682 Q`
///     (and `PL t=71..116` & `INV t=73..119` at `679 Q`)!
///   - Zone 2 (`budget_z1 < q0_bits + ws_min`, overhead `4 Q` with separate `sum_ovf`):
///     Minimal `c = ceil(q0_bits / n_chunks)` chunked streaming BSearch (2 chunks `c=10..11` at `682 Q` & `679 Q`!)
///     maximizing `ws_w = (budget_z2 - c).min(ws_cap)`, with adaptive 3-pass/2-pass zoom + deferred bottom-chunk erasure.
/// Guarantees exact `live_at_stage10 + (3 if Zone1 else 4) + chunk_c + ws_w <= cap`!
#[inline]
pub fn l3b_streaming_plan(live_at_stage10: usize, q0_bits: usize, cap: usize) -> (usize, usize) {
    let q0_min1 = q0_bits.max(1);
    let budget_z1 = cap.saturating_sub(live_at_stage10 + 3);
    let budget_z2 = cap.saturating_sub(live_at_stage10 + 4);
    let ws_min = env_usize_min("LEHMER_L3C_WS_MIN", 12).unwrap_or_else(||
        if (666..=673).contains(&cap) && budget_z2 < 22 { 13 } else { 17 });
    let ws_cap = env_usize_min("LEHMER_L3B_ACC_CAP", 16).unwrap_or(72).min(80);
    if let Some(forced_ws) = env_usize_min("LEHMER_L3_ACC_W", 16) {
        let c = env_usize_min("LEHMER_L3_CHUNK", 1)
            .unwrap_or_else(|| {
                if budget_z1 >= q0_min1 + forced_ws {
                    q0_min1
                } else {
                    budget_z2.saturating_sub(forced_ws).clamp(1, q0_min1)
                }
            })
            .min(q0_min1);
        return (forced_ws, c);
    }
    if let Some(forced_c) = env_usize_min("LEHMER_L3_CHUNK", 1) {
        let c = forced_c.min(q0_min1);
        let bgt = if c == q0_min1 { budget_z1 } else { budget_z2 };
        let ws = bgt.saturating_sub(c).clamp(16, ws_cap);
        return (ws, c);
    }
    // Zone 1: Full-q0 BSearch (ZERO erase_qchunk, ZERO reverse BSearch!)
    if budget_z1 >= q0_min1 + ws_min {
        let ws_w = (budget_z1 - q0_min1).clamp(ws_min, ws_cap);
        return (ws_w, q0_min1);
    }
    // Zone 2: Choose fewest chunks n_chunks >= 2 with minimal c = ceil(q0 / n_chunks) to maximize ws_w!
    for n_chunks in 2..=q0_min1 {
        let c = q0_min1.div_ceil(n_chunks);
        if budget_z2 >= c + ws_min {
            let ws_w = (budget_z2 - c).clamp(ws_min, ws_cap);
            return (ws_w, c);
        }
    }
    let c = budget_z2.saturating_sub(16).clamp(1, q0_min1);
    // The last two PL columns below 668 use smaller zoom windows.
    let ws_w = budget_z2.saturating_sub(c).max(if cap < 668 { 12 } else { 16 });
    (ws_w, c)
}

// Test-only zoom mutant mode (Audit Item B4: 0 = normal RC2 L3c, 1 = flip Pass-2 polarity, 2 = disable Pass 2):
#[cfg(test)]
thread_local! {
    static TL_L3C_ZOOM_MUT: Cell<u8> = const { Cell::new(0) };
}
#[cfg(test)]
pub fn set_l3c_zoom_mutant_mode(mode: u8) {
    TL_L3C_ZOOM_MUT.with(|c| c.set(mode));
}
#[inline]
fn l3c_zoom_mutant_mode() -> u8 {
    #[cfg(test)]
    {
        TL_L3C_ZOOM_MUT.with(|c| c.get())
    }
    #[cfg(not(test))]
    {
        0
    }
}

/// Lever L3c single-bit BSearch step (credit: `dvvord` `26a81281` 2-pass zoom extended to 3-pass zoom,
/// stacked on collaborating-fleet `exact-v6` `top_prod_acc_signed_zero_out` / `mcx_pool` / `cadd_fast` / `csub_fast`):
/// `clean` contains ONLY dedicated freshly-allocated `ws` qubits (ZERO `q0`/`q_buf` recycling — removes the
/// inherited `dvvord 26a81281` `lehmer_pl.rs:764-803` silent `ph_without_cls` defect!). Allocates ZERO qubits!
#[allow(clippy::too_many_arguments)]
fn l3c_bsearch_bit_step(
    b: &mut B,
    r_sl: &[QubitId],
    y_sl: &[QubitId],
    y_ext: &[QubitId], // [y_sl..., ovf]
    tj: &[QubitId],
    ovf: QubitId,
    fits: QubitId,
    try_ok: QubitId,
    q_slot: QubitId,
    k: usize,
    first: bool,
    last: bool,
    overflow_only: bool,
    gate: Option<QubitId>,
    history: &[QubitId],
    limit: &[QubitId],
    clean: &[QubitId],
    c0: QubitId,
    h: QubitId,
    dirty: &[QubitId],
) {
    let ti = y_sl.len();
    let tprev = tj.len();
    let hi_start = ti - k;
    let nm = tprev.min(hi_start + 1);
    let hi_bits = if hi_start < tprev { &tj[hi_start..tprev] } else { &[] };

    let mut probe = vec![try_ok,c0,h];
    probe.extend_from_slice(clean);
    let set_fits = |b: &mut B| {
        if hi_bits.is_empty() {
            match gate {
                None => b.x(fits),
                Some(g) => b.cx(g, fits),
            }
        } else {
            let mut ctrls = Vec::with_capacity(hi_bits.len() + 1);
            if let Some(g) = gate {
                ctrls.push(g);
            }
            for &q in hi_bits {
                b.x(q);
                ctrls.push(q);
            }
            if ctrls.len() == 1 {
                b.cx(ctrls[0], fits);
            } else if ctrls.len() == 2 {
                b.ccx(ctrls[0], ctrls[1], fits);
            } else {
                mcx_pool(b, &ctrls, fits, &probe, dirty);
            }
            for &q in hi_bits {
                b.x(q);
            }
        }
    };

    // Non-restoring trial within ONE chunk. Work modulo 2^(ti+1), including ovf.
    // A disabled trial can use any Y because every predicate includes fits.
    // Use fits AND the written bit, even on a dirty quotient in reverse playback.
    if first {
        let mut work = clean.to_vec();
        work.extend_from_slice(&[try_ok,fits]);
        add_uncontrolled_tail(b, false, &y_ext[k..k + nm], &tj[..nm], &y_ext[k + nm..], c0, h, &work, dirty);
    }
    set_fits(b);

    // The three-pass comparison borrows try_ok and h only while the
    // trial is live. Neither is used as a carry during the loan.
    let zmut = l3c_zoom_mutant_mode();
    let cap = lehmer_q_cap();
    let fast = (666..=673).contains(&cap);
    let original = clean;
    let lend = zmut != 2 && clean.len() >= 12
        && (clean.len() < 16 || (cap <= 665 && clean.len() == 16));
    let mut tmp;
    let clean = if lend {
        tmp = clean.to_vec();
        tmp.extend_from_slice(&[try_ok, h]);
        &tmp[..]
    } else { clean };
    let cl = clean.len();
    // Preserve the final two quotient trials at 29 and 28 bits. For
    // earlier trials the shift grows with k, down to a 16-bit floor.
    // The near-switch trials can be within 2^-26 of the boundary.
    let near_switch = (118..=121).contains(&tprev);
    let base = if near_switch && k <= 7 { 31usize }
        else if fast && k >= 2 { 28usize } else { 29usize };
    let w_target = base.saturating_sub(k).clamp(16, 29);
    let use_3pass = (near_switch && cl <= 18 && k <= 3) || lend || (13..=16).contains(&cl)
        || (!fast && (17..=19).contains(&cl) && (k <= 4 || (cl == 17 && k == 5)));
    let refine = k <= 7 || (tprev >= 120 && cl <= 18 && (!fast || k <= 9))
        || (cap <= 665 && k <= 12 && cl <= 21);
    let use_zoom = cl >= 12 && cl - 1 < w_target && refine;
    let (w_cap_z, zsh_sub, zsh_cap) = (20usize, 7usize, 14usize);
    let mut readout = vec![c0];
    if !lend && !(use_zoom && !use_3pass && fast && cl < 20) && h!=c0 { readout.push(h); }
    // hi_bits are zero whenever fits is set. Unwritten low
    // quotient bits may carry a fault in reverse. Use both only for
    // high accumulator DATA (never AndC targets) and restore before
    // uncomputing fits. Preserve the final signed product shift.
    let base_w=(cl-3).clamp(10,18);
    let goal=if use_3pass {
        base_w+2*base_w.saturating_sub(6).clamp(4,10)+usize::from(lend && base_w<=12)
    } else if !fast && use_zoom {
        let w=(cl-2).clamp(10,20);
        w+w.saturating_sub(7).clamp(4,14)
    } else { w_target };
    let room=original.len()+hi_bits.len()+history.len();
    let wide=2*room>=goal+6;
    let single=room+1>=goal;
    // A B-bit step can have B product bits above the threshold.
    // Test all of them, including on the final direct trial.
    let span = (ti + r_sl.len()).saturating_sub(256);
    if span >= 2 && limit.is_empty() {
        let prec = 30usize.saturating_sub(k).max(18);
        b.x(ovf);
        below_one(b, r_sl, y_sl, &[fits, ovf], q_slot, original, span, prec, try_ok, c0, h, dirty);
        b.x(ovf);
    } else if limit.is_empty() && !overflow_only && gate.is_none() && zmut==0 &&
        (use_3pass || use_zoom) && (wide || single) && (use_3pass || !fast || cl+2<goal) && (!hi_bits.is_empty() || !history.is_empty()) {
        let mut v=original.to_vec();
        v.extend_from_slice(&[try_ok,h]);
        let n=v.len();
        v.extend_from_slice(hi_bits);
        v.extend_from_slice(history);
        let product=|b:&mut B,acc:&[QubitId],bits:usize,clean_end:usize|{
            b.begin();
            super::lehmer_inv::top_window(b,acc,r_sl,y_sl,256-bits,false,c0,c0,&[],dirty,clean_end);
            b.end()
        };
        b.x(ovf);
        if single {
            let rec=product(b,&v[..=goal],goal,n.min(goal+1));
            b.play(&rec,false);
            b.x(v[goal]);
            mcx_pool(b,&[fits,ovf,v[goal]],q_slot,&[c0],dirty);
            b.x(v[goal]);
            b.play(&rec,true);
        } else {
            let near=v[0];
            let w=(goal+6-room).max(9);
            let acc=&v[1..=w+1];
            let first=product(b,acc,w,(n-1).min(w+1));
            let second=product(b,&v[1..=room+1],goal,n-1);
            b.begin();
            b.play(&first,false);
            for &x in &acc[5..w] { b.cx(acc[w],x); }
            mcx_pool(b,&acc[5..w],near,&[c0],dirty);
            for &x in &acc[5..w] { b.cx(acc[w],x); }
            let test=b.end();
            b.play(&test,false);
            b.x(near);
            b.x(acc[w]);
            mcx_pool(b,&[fits,ovf,near,acc[w]],q_slot,&[c0],dirty);
            b.x(acc[w]);
            b.x(near);
            b.play(&first,true);
            b.play(&second,false);
            mcx_pool(b,&[fits,ovf,near,v[room+1]],q_slot,&[c0],dirty);
            b.play(&second,true);
            b.play(&first,false);
            b.play(&test,true);
        }
        b.x(ovf);
    } else if !limit.is_empty() {
        // An unnormalized r cannot overflow the product. Otherwise
        // compare the trial prefix directly to the common reciprocal.
        let high = &y_sl[ti-limit.len()..];
        let cmp = super::arith::up_m(b,limit,high,c0,true);
        b.play(&cmp,false);
        b.x(ovf);
        b.and_c(fits,ovf,try_ok);
        b.cx(try_ok,q_slot);
        // When all B leading divisor bits vanish the reciprocal
        // exceeds the comparison word and every fitting trial passes.
        if span >= 2 {
            let hi = &r_sl[r_sl.len() - span..];
            b.and_c(try_ok, high[high.len() - 1], h);
            b.cx(h, q_slot);
            for &v in hi { b.x(v); }
            let mut checks = vec![h];
            checks.extend_from_slice(hi);
            mcx_pool(b, &checks, q_slot, &[], dirty);
            for &v in hi { b.x(v); }
            b.and_u(try_ok, high[high.len() - 1], h);
        } else {
            b.and_c(try_ok, r_sl[r_sl.len() - 1], h);
            b.ccx(h, high[high.len() - 1], q_slot);
            b.and_u(try_ok, r_sl[r_sl.len() - 1], h);
        }
        b.and_u(fits,ovf,try_ok);
        b.x(ovf);
        b.play(&cmp,true);
    } else if overflow_only {
        debug_assert!(gate.is_some());
        b.x(ovf);
        b.ccx(fits, ovf, q_slot);
        b.x(ovf);
    } else if zmut == 0 && !lend && gate.is_none() && (
        (fast && use_zoom && !use_3pass && cl+2 >= w_target) ||
        (use_3pass && (16..=17).contains(&cl))
    ) {
        // Defer fits to readout so all three wires can be borrowed.
        // Keep exactly the original final signed-product cutoff.
        // 16/17 wires originally used 13+7+7 or 14+8+8 bits.
        // Now use 17+10 or 18+12. A signed truncation error is
        // bounded by the number of nonzero rows plus two. With
        // a 32-unit band, 32+20+32/1024 < 64, so the finer pass
        // cannot wrap onto the opposite side of the boundary.
        set_fits(b);
        let mut v = clean.to_vec();
        v.extend_from_slice(&[try_ok,h,fits]);
        let read = |b:&mut B, flags:&[QubitId]| {
            let mut ctrls = vec![ovf];
            ctrls.extend_from_slice(hi_bits);
            for &q in &ctrls { b.x(q); }
            ctrls.extend_from_slice(flags);
            mcx_pool(b,&ctrls,q_slot,&[c0],dirty);
            for &q in &ctrls[..1+hi_bits.len()] { b.x(q); }
        };
        let product = |b:&mut B, acc:&[QubitId], free:&[QubitId], w:usize| {
            b.begin();
            top_prod_acc_signed_zero_out(b,acc,r_sl,y_sl,256-w,false,c0,c0,free,dirty);
            b.end()
        };
        if use_3pass {
            let goal = 3*(cl-3)-12;
            let w = cl+1;
            let near = v[0];
            let acc = &v[1..];
            let first = product(b,acc,&[],w);
            let second = product(b,acc,&[],goal);
            b.begin();
            b.play(&first,false);
            for &x in &acc[5..w] { b.cx(acc[w],x); }
            mcx_pool(b,&acc[5..w],near,&[c0],dirty);
            for &x in &acc[5..w] { b.cx(acc[w],x); }
            let test = b.end();
            b.play(&test,false);
            b.x(near);
            b.x(acc[w]);
            read(b,&[near,acc[w]]);
            b.x(acc[w]);
            b.x(near);
            b.play(&first,true);
            b.play(&second,false);
            read(b,&[near,acc[w]]);
            b.play(&second,true);
            b.play(&first,false);
            b.play(&test,true);
        } else {
            let (acc,free) = v.split_at(w_target+1);
            let rec = product(b,acc,free,w_target);
            b.play(&rec,false);
            b.x(acc[w_target]);
            read(b,&[acc[w_target]]);
            b.x(acc[w_target]);
            b.play(&rec,true);
        }
        set_fits(b);
    } else if use_3pass && zmut != 2 {
        let h = if lend { c0 } else { h };
        let near1 = clean[0];
        let near2 = clean[1];
        let w_acc = (cl - 3).clamp(10, 18);
        let s1 = w_acc.saturating_sub(6).clamp(4, 10);
        let extra = lend && w_acc <= 12;
        let shift = s1 + usize::from(extra);
        let cutoff = if extra { 4 } else { 5 };
        let acc = &clean[2..2 + w_acc + 1];
        let pool = &clean[2 + w_acc + 1..];
        let mut tp_pool = Vec::with_capacity(pool.len() + 1);
        if !lend { tp_pool.push(try_ok); }
        tp_pool.extend_from_slice(pool);

        b.begin();
        top_prod_acc_signed_zero_out(b, acc, r_sl, y_sl, 256 - w_acc, false, c0, h, &tp_pool, dirty);
        let p_rec1 = b.end();
        b.begin();
        top_prod_acc_signed_zero_out(b, acc, r_sl, y_sl, 256 - (w_acc + shift), false, c0, h, &tp_pool, dirty);
        let p_rec2 = b.end();
        b.begin();
        top_prod_acc_signed_zero_out(b, acc, r_sl, y_sl, 256 - (w_acc + shift + s1), false, c0, h, &tp_pool, dirty);
        let p_rec3 = b.end();

        // Pass 1 boundary is 2^{w_acc}: |acc1 - 2^{w_acc}| < 32 <=> acc1[5..=w_acc] == 011..1 or 100..0
        let flip_near1 = |b: &mut B| {
            for &q in &acc[cutoff..w_acc] { b.cx(acc[w_acc], q); }
            {
                let mut probes = vec![c0];
                if h != c0 { probes.push(h); }
                probes.extend_from_slice(&tp_pool);
                mcx_pool(b, &acc[cutoff..w_acc], near1, &probes, dirty);
            }
            for &q in &acc[cutoff..w_acc] { b.cx(acc[w_acc], q); }
        };
        // Pass 2 boundary is 0 (mod 2^{w_acc+1}): near2 = near1 & (acc2[5..=w_acc] == 11..1 or 00..0)
        let flip_near2 = |b: &mut B| {
            let mut ctrls = Vec::with_capacity(w_acc - 5 + 2);
            ctrls.push(near1);
            ctrls.extend_from_slice(&acc[5..w_acc]);
            for &q in &acc[5..w_acc] { b.cx(acc[w_acc], q); b.x(q); }
            {
                let mut probes = vec![c0];
                if h != c0 { probes.push(h); }
                probes.extend_from_slice(&tp_pool);
                mcx_pool(b, &ctrls, near2, &probes, dirty);
            }
            for &q in &acc[5..w_acc] { b.x(q); b.cx(acc[w_acc], q); }
        };

        b.play(&p_rec1, false);
        flip_near1(b);
        b.x(ovf);
        b.x(near1);
        b.x(acc[w_acc]);
        mcx_pool(b, &[fits, ovf, near1, acc[w_acc]], q_slot, &readout, dirty);
        b.x(acc[w_acc]);
        b.x(near1);
        b.x(ovf);
        b.play(&p_rec1, true);

        b.play(&p_rec2, false);
        flip_near2(b);
        b.x(ovf);
        b.x(near2);
        if zmut == 1 { b.x(acc[w_acc]); }
        mcx_pool(b, &[fits, ovf, near1, near2, acc[w_acc]], q_slot, &readout, dirty);
        if zmut == 1 { b.x(acc[w_acc]); }
        b.x(near2);
        b.x(ovf);
        b.play(&p_rec2, true);

        b.play(&p_rec3, false);
        b.x(ovf);
        if zmut == 1 { b.x(acc[w_acc]); }
        mcx_pool(b, &[fits, ovf, near2, acc[w_acc]], q_slot, &readout, dirty);
        if zmut == 1 { b.x(acc[w_acc]); }
        b.x(ovf);
        b.play(&p_rec3, true);

        b.play(&p_rec2, false);
        flip_near2(b);
        b.play(&p_rec2, true);

        b.play(&p_rec1, false);
        flip_near1(b);
        b.play(&p_rec1, true);
    } else if use_zoom && zmut != 2 {
        let mut scratch;
        // Two windows with a six-bit overlap can deliver 2*w-6
        // retained bits. Allocate only the width the trial needs.
        let extend = fast && cl < 20;
        let clean = if extend {
            scratch = clean.to_vec();
            scratch.push(try_ok);
            scratch.push(h);
            &scratch[..]
        } else { clean };
        let h = if extend { c0 } else { h };
        let near = clean[0];
        let w_acc = if fast {
            (clean.len() - 2).min((w_target + 7) / 2)
        } else { (cl - 2).clamp(10, w_cap_z) };
        let zoom_sh = if fast {
            w_target.saturating_sub(w_acc).min(w_acc - 6)
        } else { w_acc.saturating_sub(zsh_sub).clamp(3, zsh_cap) };
        let acc = &clean[1..1 + w_acc + 1];
        let pool = &clean[1 + w_acc + 1..];
        let mut tp_pool = Vec::with_capacity(pool.len() + 1);
        if !extend { tp_pool.push(try_ok); }
        tp_pool.extend_from_slice(pool);

        b.begin();
        top_prod_acc_signed_zero_out(b, acc, r_sl, y_sl, 256 - w_acc, false, c0, h, &tp_pool, dirty);
        let p_rec = b.end();
        b.begin();
        top_prod_acc_signed_zero_out(b, acc, r_sl, y_sl, 256 - (w_acc + zoom_sh), false, c0, h, &tp_pool, dirty);
        let p_rec2 = b.end();

        let flip_near = |b: &mut B| {
            for &q in &acc[5..w_acc] { b.cx(acc[w_acc], q); }
            {
                let mut probes = vec![c0];
                if h != c0 { probes.push(h); }
                probes.extend_from_slice(&tp_pool);
                mcx_pool(b, &acc[5..w_acc], near, &probes, dirty);
            }
            for &q in &acc[5..w_acc] { b.cx(acc[w_acc], q); }
        };

        b.play(&p_rec, false);
        flip_near(b);
        b.x(ovf);
        b.x(near);
        b.x(acc[w_acc]);
        mcx_pool(b, &[fits, ovf, near, acc[w_acc]], q_slot, &readout, dirty);
        b.x(acc[w_acc]);
        b.x(near);
        b.x(ovf);
        b.play(&p_rec, true);

        b.play(&p_rec2, false);
        b.x(ovf);
        if zmut == 1 { b.x(acc[w_acc]); }
        mcx_pool(b, &[fits, ovf, near, acc[w_acc]], q_slot, &readout, dirty);
        if zmut == 1 { b.x(acc[w_acc]); }
        b.x(ovf);
        b.play(&p_rec2, true);

        b.play(&p_rec, false);
        flip_near(b);
        b.play(&p_rec, true);
    } else {
        let w_acc = if use_3pass && zmut == 2 {
            (cl - 3).clamp(10, 18)
        } else if use_zoom && zmut == 2 {
            (cl - 2).clamp(10, w_cap_z)
        } else {
            (cl - 1).min(w_target)
        };
        let acc = &clean[..w_acc + 1];
        let pool = &clean[w_acc + 1..];
        let mut tp_pool = Vec::with_capacity(pool.len() + 1);
        tp_pool.push(try_ok);
        tp_pool.extend_from_slice(pool);

        b.begin();
        top_prod_acc_signed_zero_out(b, acc, r_sl, y_sl, 256 - w_acc, false, c0, h, &tp_pool, dirty);
        let p_rec = b.end();

        b.play(&p_rec, false);
        b.x(ovf);
        b.and_c(fits, ovf, try_ok);
        b.x(ovf);
        b.x(acc[w_acc]);
        b.ccx(try_ok, acc[w_acc], q_slot);
        b.x(acc[w_acc]);
        b.x(ovf);
        b.and_u(fits, ovf, try_ok);
        b.x(ovf);
        b.play(&p_rec, true);
    }

    #[cfg(test)]
    if let Some((miss_t, miss_k)) = L3C_TEST_FORCE_MISS.with(|c| c.get()) {
        if tprev == miss_t && k == miss_k && gate.is_none() {
            // Test-only forced 1-bit miss at (tprev, k) to prove non-silent failure!
            b.x(q_slot);
        }
    }

    let clean = original;
    // If accepted, the next trial adds half this weight. If rejected,
    // undoing this weight then adding half is just subtracting half.
    // Complementing the whole destination conjugates addition to subtraction.
    b.and_c(fits, q_slot, try_ok);
    b.x(try_ok);
    if last {
        csub_fast(b, try_ok, &y_ext[k..], &tj[..nm], ti + 1 - k, c0, h, clean, dirty);
    } else {
        let j = k - 1;
        let n = tprev.min(ti + 1 - j);
        let dst = &y_ext[j..];
        for &q in dst { b.cx(try_ok, q); }
        add_uncontrolled_tail(b, false, &dst[..n], &tj[..n], &dst[n..], c0, h, clean, dirty);
        for &q in dst { b.cx(try_ok, q); }
    }
    b.x(try_ok);
    b.and_u(fits, q_slot, try_ok);
    set_fits(b);
}

/// Lever L3c Zone 1 single-register MSB-to-LSB binary search (credit solver `dvvord` `26a81281`,
/// with data-only loans and the fail-loud CX guard):
/// Uses `ovf = q_reg[tprev]` (guaranteed `|0>` on entry, `-1 Q`!), `k`-adaptive `w_target(k)`,
/// and adaptive 2-pass / 3-pass zoom on tight `ws`.
#[allow(clippy::too_many_arguments)]
fn step0_l3c_binary_compute(
    b: &mut B,
    r_sl: &[QubitId],
    y_sl: &[QubitId], // len ti = tprev + 1
    q_reg: &[QubitId], // len ti = tprev + 1; q_reg[..tprev] = tj, q_reg[tprev] == |0> used as ovf!
    q0: &[QubitId],
    fits: QubitId,
    try_ok: QubitId,
    ws: &[QubitId],
    c0: QubitId,
    h: QubitId,
    dirty: &[QubitId],
) {
    let ti = y_sl.len();
    let tprev = ti - 1;
    let tj = &q_reg[..tprev];
    let ovf = q_reg[tprev];
    let q0_bits = q0.len();

    let mut y_ext = Vec::with_capacity(ti + 1);
    y_ext.extend_from_slice(y_sl);
    y_ext.push(ovf);

    // 0-T fail-loud dirty-guard: identity in forward (q0 == |0>), converts any reverse miss into
    // visible cls_ok = false BEFORE b.free_n(&q0) (closes the free-list Hmr trap closed by RR-ANDU gate!).
    for (k, &qk) in q0.iter().enumerate() {
        if k < r_sl.len() {
            b.cx(qk, r_sl[k]);
        }
    }

    // Normalize the reciprocal numerator to 2^(2w-span)-1.
    // The bottom w bits are borrowed data from r, disjoint from
    // the divisor. They change the numerator by less than 2^w.
    // Leaving cut low trials for direct tests lends cut more high
    // bits from q0 and reduces the reciprocal precision by cut.
    // Restore both loans before writing any of those trial bits.
    let span = (ti + r_sl.len()).saturating_sub(256).max(1);
    let need = 30 + span;
    let cut = need.saturating_sub(ws.len()).div_ceil(2);
    let w = (need - cut).min(ti).min(r_sl.len()).min(ws.len() + cut);
    let enabled = w >= 17 && w + cut >= need && q0_bits.min(ti) >= cut + 5
        && l3c_zoom_mutant_mode() == 0 && r_sl.len() >= 2 * w && tprev < 118;
    if enabled {
        let mut storage = r_sl[..w].to_vec();
        storage.extend_from_slice(&q0[..cut]);
        storage.extend_from_slice(ws);
        let (word, work) = storage.split_at(2 * w);
        let d=&r_sl[r_sl.len()-w..];
        b.begin();
        for &q in &word[..2 * w - span] { b.x(q); }
        for k in (0..w).rev() {
            let dst=&word[k..k+w+1];
            if k+1==w {
                add_uncontrolled_tail(b,true,&dst[..w],d,&dst[w..],c0,h,work,dirty);
            } else {
                let prev=word[k+w+1];
                for &q in dst { b.cx(prev,q); }
                add_uncontrolled_tail(b,false,&dst[..w],d,&dst[w..],c0,h,work,dirty);
                for &q in dst { b.cx(prev,q); }
            }
            b.x(dst[w]);
        }
        let rec=b.end();
        b.play(&rec,false);
        for k in (cut..q0_bits.min(ti)).rev() {
            l3c_bsearch_bit_step(b,r_sl,y_sl,&y_ext,tj,ovf,fits,try_ok,q0[k],k,k+1==q0_bits.min(ti),k==0,false,None,&[],&word[w..],work,c0,h,dirty);
        }
        b.play(&rec,true);
    }
    for k in (0..if enabled {cut} else {q0_bits.min(ti)}).rev() {
        l3c_bsearch_bit_step(b,r_sl,y_sl,&y_ext,tj,ovf,fits,try_ok,q0[k],k,k+1==q0_bits.min(ti),k==0,false,None,&q0[..k],&[],ws,c0,h,dirty);
    }
}

/// Lever L3c `step0_ok` computation (credit `dvvord` `26a81281` + collaborating-fleet `exact-v5` `add_uncontrolled_tail`):
/// Computes `step0_ok ^= !((y_sl + tj >= 2^{ti}) & (r_sl * (y_sl + tj) < 2^{256}))` with 1.0-T/bit uncontrolled
/// add + adaptive 2-pass `+7..9`-bit zoom whenever `ws.len() <= 26`. Allocates ZERO qubits!
#[allow(clippy::too_many_arguments)]
fn step0_l3c_binary_ok(
    b: &mut B,
    r_sl: &[QubitId],
    y_sl: &[QubitId],
    tj: &[QubitId],
    ovf: QubitId,
    step0_ok: QubitId,
    try_ok: QubitId,
    ws: &[QubitId],
    c0: QubitId,
    h: QubitId,
    dirty: &[QubitId],
) {
    let ti = y_sl.len();
    let tprev = tj.len();
    assert_eq!(ti, tprev + 1);

    let mut y_ext = Vec::with_capacity(ti + 1);
    y_ext.extend_from_slice(y_sl);
    y_ext.push(ovf);

    b.begin();
    add_uncontrolled_tail(b, false, &y_ext[..tprev], tj, &y_ext[tprev..], c0, h, ws, dirty);
    let add_rec = b.end();

    b.play(&add_rec, false);
    b.x(step0_ok);

    let span = (ti + r_sl.len()).saturating_sub(256);
    if span >= 2 {
        // Include the extra carry of y + tj as well as the B high bits.
        below_one(b, r_sl, &y_ext, &[ovf], step0_ok, ws, span+1, 29, try_ok, c0, h, dirty);
        b.play(&add_rec, true);
        return;
    }
    let zmut = l3c_zoom_mutant_mode();
    let use_zoom = ws.len() >= 12 && ws.len() <= 30;
    let (w_cap_z, zsh_sub, zsh_cap, w_cap_1p) = (20usize, 7usize, 14usize, 30usize);
    let limit = if tprev == 119 { 19 } else { 16 };
    if (12..=limit).contains(&ws.len()) && zmut == 0 {
        let mut work = ws.to_vec();
        work.push(try_ok);
        let h = if lehmer_q_cap() <= 665 || ws.len() < 16 { work.push(h); c0 } else { h };
        super::lehmer_l4::refine_product(b, r_sl, &y_ext, ovf, step0_ok, 256, &work, c0, h, dirty);
    } else if use_zoom && zmut != 2 {
        let near = ws[0];
        let w_acc = (ws.len() - 2).clamp(10, w_cap_z);
        let zoom_sh = w_acc.saturating_sub(zsh_sub).clamp(3, zsh_cap);
        let acc = &ws[1..1 + w_acc + 1];
        let pool = &ws[1 + w_acc + 1..];
        let mut tp_pool = Vec::with_capacity(pool.len() + 1);
        tp_pool.push(try_ok);
        tp_pool.extend_from_slice(pool);

        b.begin();
        top_prod_acc_signed_zero_out(b, acc, r_sl, &y_ext, 256 - w_acc, false, c0, h, &tp_pool, dirty);
        let p_rec = b.end();
        b.begin();
        top_prod_acc_signed_zero_out(b, acc, r_sl, &y_ext, 256 - (w_acc + zoom_sh), false, c0, h, &tp_pool, dirty);
        let p_rec2 = b.end();

        let flip_near = |b: &mut B| {
            for &q in &acc[5..w_acc] { b.cx(acc[w_acc], q); }
            {
                let mut probes = vec![c0];
                if h != c0 { probes.push(h); }
                probes.extend_from_slice(&tp_pool);
                mcx_pool(b, &acc[5..w_acc], near, &probes, dirty);
            }
            for &q in &acc[5..w_acc] { b.cx(acc[w_acc], q); }
        };

        b.play(&p_rec, false);
        flip_near(b);
        b.x(near);
        b.x(acc[w_acc]);
        mcx_pool(b, &[ovf, near, acc[w_acc]], step0_ok, &tp_pool, dirty);
        b.x(acc[w_acc]);
        b.x(near);
        b.play(&p_rec, true);

        b.play(&p_rec2, false);
        if zmut == 1 { b.x(acc[w_acc]); }
        mcx_pool(b, &[ovf, near, acc[w_acc]], step0_ok, &tp_pool, dirty);
        if zmut == 1 { b.x(acc[w_acc]); }
        b.play(&p_rec2, true);

        b.play(&p_rec, false);
        flip_near(b);
        b.play(&p_rec, true);
    } else {
        let w_acc = if use_zoom && zmut == 2 {
            (ws.len() - 2).clamp(10, w_cap_z)
        } else {
            (ws.len() - 1).min(w_cap_1p)
        };
        let acc = &ws[..w_acc + 1];
        let pool = &ws[w_acc + 1..];
        let mut tp_pool = Vec::with_capacity(pool.len() + 1);
        tp_pool.push(try_ok);
        tp_pool.extend_from_slice(pool);

        b.begin();
        top_prod_acc_signed_zero_out(b, acc, r_sl, &y_ext, 256 - w_acc, false, c0, h, &tp_pool, dirty);
        let p_rec = b.end();

        b.play(&p_rec, false);
        b.x(acc[w_acc]);
        b.ccx(ovf, acc[w_acc], step0_ok);
        b.x(acc[w_acc]);
        b.play(&p_rec, true);
    }

    b.play(&add_rec, true);
}

// Prepare the remainder for the joint inverse division. On an
// active lane keep u, otherwise keep !Y. The high bit is clear
// on both branches because Y+d overflows on inactive lanes.
fn step0_remainder(b:&mut B,y_sl:&[QubitId],tj:&[QubitId],q0:&[QubitId],
    step0_ok:QubitId,y_already_restored:bool,c0:QubitId,h:QubitId,
    p_adv:&[QubitId],dirty:&[QubitId]) {
    let ti=y_sl.len();
    let tprev=tj.len();
    let q0_bits=q0.len();
    let (mask, work) = p_adv.split_first().unwrap();
    if y_already_restored {
        b.x(step0_ok);
        for &y in y_sl { b.cx(step0_ok, y); }
    }
    // Starts from u (inactive !u) if restored, otherwise Y on both.
    // Subtract the product only on the branch missing its remainder.
    // With m[k] = step0_ok & q[k], use the exact expansion
    // m = 2^(n-1) + sum_{k>0} (2*m[k]-1)*2^(k-1) - !m[0].
    // Each digit lives for just one signed row.
    let n = q0_bits.min(ti);
    if n > 0 {
        for k in 1..n {
            let dst = &y_sl[k-1..];
            let len = tprev.min(dst.len());
            b.and_c(step0_ok, q0[k], *mask);
            for &q in dst { b.cx(*mask,q); }
            add_uncontrolled_tail(b,false,&dst[..len],&tj[..len],&dst[len..],c0,h,work,dirty);
            for &q in dst { b.cx(*mask,q); }
            b.and_u(step0_ok, q0[k], *mask);
        }
        let dst = &y_sl[n-1..];
        let len = tprev.min(dst.len());
        add_uncontrolled_tail(b,true,&dst[..len],&tj[..len],&dst[len..],c0,h,work,dirty);
        b.and_c(step0_ok, q0[0], *mask);
        b.x(*mask);
        cadd_fast(b,*mask,y_sl,tj,ti,c0,h,work,dirty);
        b.x(*mask);
        b.and_u(step0_ok, q0[0], *mask);
    }
    if y_already_restored {
        b.x(step0_ok);
    } else {
        b.x(step0_ok);
        for &y in y_sl { b.cx(step0_ok, y); }
        b.x(step0_ok);
    }

}

fn step0_join(b:&mut B,y_sl:&[QubitId],q_reg:&[QubitId],q0:&[QubitId],
    step0_ok:QubitId,c0:QubitId,h:QubitId,p_adv:&[QubitId],dirty:&[QubitId]) {
    let tj=&q_reg[..y_sl.len()-1];
    super::lehmer_inv::growing_inverse(b,y_sl,tj,q0,None,c0,h,p_adv,dirty);
    b.x(step0_ok);
    for &y in y_sl { b.cx(step0_ok, y); }
    b.x(step0_ok);
    cswap_regs(b, step0_ok, y_sl, q_reg);

}

/// Lever L3c Zone 1 zero-reverse-BSearch dual-branch advance & `q0` erasure (credit `dvvord` `26a81281`
/// + collaborating-fleet `exact-v5` `div_rem_nr_inv_zero_q`):
///   - `step0_ok == 1`: restores `y_sl = t_{j-1}` (if `!y_already_restored`), advances `y_sl -> t_{j+1}`
///     and erases `q0 -> |0>` via `div_rem_nr_inv`/`div_rem_inv`, then `cswap_regs(y_sl, q_reg)`.
///   - `step0_ok == 0`: exact erasure of `q0 = floor((2^{ti} - 1 - t_{j-1}) / t_j)` via bitwise-NOT `y_sl`
///     + `csub_fast` + `div_rem_nr_inv_zero_q`/`div_rem_inv` — ZERO reverse BSearch!
#[allow(clippy::too_many_arguments)]
fn step0_l3c_finish_advance(
    b: &mut B,
    y_sl: &[QubitId],
    q_reg: &[QubitId],
    q0: &[QubitId],
    step0_ok: QubitId,
    y_already_restored: bool,
    c0: QubitId,
    h: QubitId,
    dirty: &[QubitId],
) {
    let ti = y_sl.len();
    let tprev = ti - 1;
    let tj = &q_reg[..tprev];
    let cap = lehmer_q_cap();
    let p_adv = b.alloc_n(extra_pool(b, cap, 0, 64).max(1));
    // Join the two branches before erasing q. Let u=tm1, d=tj, Y=u+q*d.
    // Active needs (u,q) -> Y. Inactive has Y+d >= 2^ti so !Y < d,
    // and (!Y,q) -> !u by the very same ungated inverse division.
    step0_remainder(b,y_sl,tj,q0,step0_ok,y_already_restored,c0,h,&p_adv,dirty);
    step0_join(b,y_sl,q_reg,q0,step0_ok,c0,h,&p_adv,dirty);
    b.free_n(&p_adv);
}

/// Lever L3c (Lever L3c, built on solver `dvvord` `1f9783a7` + `26a81281`,
/// collaborating-fleet `exact-v5` `dea835b` + `sub720-structural.patch`, and Lever L1/L2):
///
/// Chunked `c`-bit streaming greedy MSB-to-LSB binary search for `B = 1` Step 0 (`ti = tprev + 1`):
/// processes bits `0..q0_bits` in bottom-aligned chunks of width `c = q_buf.len()` (`[0..c), [c..2c), ...`)
/// from top to bottom. Within each chunk, allocates `ws[ws_w]` ONCE, recycles unwritten `q_buf[0..(k-k_lo)]`
/// (and any unused top-chunk tail `q_buf[chunk_len..]`) into `acc` + Gidney carry pool with adaptive
/// 2-pass `+7..9`-bit zoom, then frees `ws` immediately before a SINGLE `erase_qchunk_streaming_lzt`!
/// Peak live delta over caller (with `q_buf` already live): exact `3 + ws_w` (`sum_ovf + fits + g_and + ws[ws_w]`).
pub fn step0_streaming_bsearch_core_chunked(
    b: &mut B,
    r_sl: &[QubitId],      // len 256 - tprev, holds r_j
    y_sl: &[QubitId],      // len ti = tprev + 1 (modified in place: t_{j-1} -> Y(q^*))
    tj: &[QubitId],        // len tprev >= 2
    q_buf: &[QubitId],     // len chunk_c (1 <= chunk_c <= q0_bits); |0> on entry
    q0_bits: usize,
    ws_w: usize,
    gate: Option<QubitId>, // None (forward) or Some(!q_reg[tprev]) (reverse on inactive shots)
    erase_last: bool,
    c0: QubitId,
    h: QubitId,
    dirty: &[QubitId],     // disjoint dirty wires (len >= ws_w + 2, e.g. p_reg[0..259])
) {
    l3_chunk_core(b, r_sl, y_sl, tj, q_buf, q0_bits, ws_w, gate, erase_last, c0, h, dirty, false, None);
}

// Non-restoring quotient readout. Each previous sign is outside the next
// update window. Keep it there until the entire recorded subtraction is
// reversed. The gate controls only readout, including on inactive inputs.
// If space is short, split on whether the divisor fits in n-r bits.
// For a small divisor use the actual high bits of y in the first r pad
// positions. For a large divisor y/d < 2^(r+1). The two divisions run
// unconditionally and only their XOR readouts are selected.
fn prefix_fits(bits: usize, n: usize, space: usize) -> bool {
    space >= bits - 1 || (space * 2 > bits && n > bits - space)
}

fn erase_split(b: &mut B, y: &[QubitId], d: &[QubitId], lo: usize, bits: usize,
    chunk: &[QubitId], gate: Option<QubitId>, c0: QubitId, h: QubitId,
    space: &[QubitId], dirty: &[QubitId]) {
    if space.len() >= bits - 1 {
        erase_signed_prefix(b, y, d, lo, bits, chunk, gate, c0, h, space, dirty);
        return;
    }
    let (&small, free) = space.split_first().unwrap();
    let r = bits - 1 - free.len();
    assert!(r <= free.len() && r < d.len());
    let n = d.len() - r;
    let mut controls = d[n..].to_vec();
    if let Some(g) = gate { controls.push(g); }
    let flag = |b: &mut B| {
        for &q in &d[n..] { b.x(q); }
        mcx_pool(b, &controls, small, free, dirty);
        for &q in &d[n..] { b.x(q); }
    };
    flag(b);
    let mut padded = y[n+1..].to_vec();
    padded.extend_from_slice(free);
    erase_signed_prefix(b, &y[..n+1], &d[..n], lo, bits, chunk, Some(small), c0, h, &padded, dirty);
    if lo <= r {
        let flip = |b: &mut B| {
            if let Some(g) = gate { b.cx(g, small); } else { b.x(small); }
        };
        flip(b);
        let count = chunk.len().min(r + 1 - lo);
        erase_signed_prefix(b, y, d, lo, r + 1, &chunk[..count], Some(small), c0, h, free, dirty);
        flip(b);
    }
    flag(b);
}

fn erase_signed_prefix(b: &mut B, y: &[QubitId], d: &[QubitId], lo: usize, bits: usize,
    chunk: &[QubitId], gate: Option<QubitId>, c0: QubitId, h: QubitId,
    space: &[QubitId], dirty: &[QubitId]) {
    let n = d.len();
    assert_eq!(y.len(), n+1);
    let (pad, work)=space.split_at(bits-1);
    let mut s = y.to_vec();
    s.extend_from_slice(pad);
    b.begin();
    for k in (lo..bits).rev() {
        let t = &s[k..k+n];
        let high = &s[k+n..k+n+1];
        if k+1==bits {
            add_uncontrolled_tail(b, true, t, d, high, c0, h, work, dirty);
        } else {
            let prev = s[k+n+1];
            b.x(prev);
            b.cx(prev, c0);
            super::lehmer_inv::add_signed_tail(b, prev, c0, t, d, high, h, &[], dirty, &work[..work.len().min(n)]);
            b.cx(prev, c0);
            b.x(prev);
        }
    }
    let rec = b.end();
    b.play(&rec, false);
    for (i, &q) in chunk.iter().enumerate() {
        let sign = s[n+lo+i];
        b.x(sign);
        if let Some(g)=gate { b.ccx(g, sign, q); } else { b.cx(sign, q); }
        b.x(sign);
    }
    b.play(&rec, true);
}


#[allow(clippy::too_many_arguments)]

fn l3_chunk_core(
    b: &mut B,
    r_sl: &[QubitId],      // len 256 - tprev, holds r_j
    y_sl: &[QubitId],      // len ti = tprev + 1 (modified in place: t_{j-1} -> Y(q^*))
    tj: &[QubitId],        // len tprev >= 2
    q_buf: &[QubitId],     // len chunk_c (1 <= chunk_c <= q0_bits); |0> on entry
    q0_bits: usize,
    ws_w: usize,
    gate: Option<QubitId>, // None (forward) or Some(!q_reg[tprev]) (reverse on inactive shots)
    erase_last: bool,
    c0: QubitId,
    h: QubitId,
    dirty: &[QubitId],     // disjoint dirty wires (len >= ws_w + 2, e.g. p_reg[0..259])
    overflow_only: bool,
    top: Option<QubitId>,
) {
    let ti = y_sl.len();
    let tprev = tj.len();
    let chunk_c = q_buf.len();
    assert_eq!(ti, tprev + 1, "step0_streaming_bsearch_core_chunked requires B = 1 (ti == tprev + 1)");
    assert!(tprev >= 2, "step0_streaming_bsearch_core_chunked requires tprev >= 2");
    assert!(ws_w >= 2 && chunk_c >= 1);
    let eff_q0 = q0_bits.min(ti);
    if eff_q0 == 0 {
        return;
    }
    let cap = lehmer_q_cap();

    let sum_ovf = top.unwrap_or_else(|| b.alloc());
    let fits = b.alloc();
    let g_and = b.alloc();

    let mut y_ext = Vec::with_capacity(ti + 1);
    y_ext.extend_from_slice(y_sl);
    y_ext.push(sum_ovf);

    // Bottom-aligned chunk list: [0..c), [c..2c), ..., executed top-down so k_lo == 0 gets a full chunk!
    // Only the bottom chunk is shared with the forward search.
    // Higher chunks replay a width test, so spend unused product
    // space on more quotient bits, retaining room for split erasure.
    let spare = if overflow_only && !lehmer_no_pool() && tj.len() > q0_bits {
        ws_w.saturating_sub((q0_bits/2+1).saturating_sub(4).max(2))
    } else { 0 };
    let count = spare.min((eff_q0-chunk_c.min(eff_q0)).saturating_sub(chunk_c));
    let more = b.alloc_n(count);
    let mut buf = q_buf.to_vec();
    buf.extend_from_slice(&more);
    let q_buf = &buf;
    let ws_w = ws_w-count;
    let mut chunks: Vec<(usize, usize)> = Vec::new();
    let mut lo = 0usize;
    while lo < eff_q0 {
        let hi = (lo + if lo == 0 { chunk_c } else { q_buf.len() }).min(eff_q0);
        chunks.push((lo, hi));
        lo = hi;
    }

    for &(k_lo, k_end) in chunks.iter().rev() {
        let chunk_len = k_end - k_lo;
        if gate.is_none() {
            for local_k in 0..chunk_len {
                let rk = k_lo + local_k;
                if rk < r_sl.len() {
                    b.cx(q_buf[local_k], r_sl[rk]);
                }
            }
        }
        // 1. Only the allocated workspace can supply clean carries.
        {
            let ws_base = b.alloc_n(ws_w);
            let p_extra = b.alloc_n(extra_pool(b, cap, 0, 72usize.saturating_sub(ws_w)));
            let mut ws_all = Vec::with_capacity(ws_base.len() + p_extra.len());
            ws_all.extend_from_slice(&ws_base);
            ws_all.extend_from_slice(&p_extra);

            for k in (k_lo..k_end).rev() {
                let local_k = k - k_lo;
                l3c_bsearch_bit_step(
                    b, r_sl, y_sl, &y_ext, tj, sum_ovf, fits, g_and, q_buf[local_k], k, k + 1 == k_end, k == k_lo, overflow_only, gate, &q_buf[..local_k], &[], &ws_all, c0, h, dirty,
                );
            }

            b.free_n(&p_extra);
            b.free_n(&ws_base);
        }

        // 2. Erase all (k_end - k_lo) bits of q_buf in ONE single erase_qchunk_streaming_lzt (after ws freed!).
        if k_lo > 0 || erase_last {
            let loan = &[sum_ovf,fits,g_and,h];
            if prefix_fits(q0_bits, tj.len(), extra_pool(b, cap, 0, 64) + loan.len()) {
                let p_er = b.alloc_n(extra_pool(b, cap, 0, 64));
                let mut space = loan.to_vec();
                space.extend_from_slice(&p_er);
                erase_split(b, y_sl, tj, k_lo, q0_bits, &q_buf[..chunk_len], gate, c0,c0,&space,dirty);
                b.free_n(&p_er);
            } else {
                let p_er = b.alloc_n(extra_pool(b, cap, 12, 64));
                super::lehmer_inv::erase_qchunk_streaming_lzt(
                    b, y_sl, sum_ovf, tj, k_lo, q0_bits, &q_buf[..chunk_len], gate, g_and, c0, h, &p_er, dirty,
                );
                b.free_n(&p_er);
            }
            if gate.is_none() {
                for local_k in 0..chunk_len {
                    let rk = k_lo + local_k;
                    if rk < r_sl.len() {
                        b.cx(q_buf[local_k], r_sl[rk]);
                    }
                }
            }
        }
    }

    b.free(g_and);
    b.free(fits);
    b.free_n(&more);
    if top.is_none() { b.free(sum_ovf); }
}

/// 1-bit wrapper preserving the Lever L3 `step0_streaming_bsearch_core` signature.
pub fn step0_streaming_bsearch_core(
    b: &mut B,
    r_sl: &[QubitId],
    y_sl: &[QubitId],
    tj: &[QubitId],
    q0_bits: usize,
    acc_w: usize,
    gate: Option<QubitId>,
    c0: QubitId,
    h: QubitId,
    dirty: &[QubitId],
) {
    let qk = b.alloc();
    step0_streaming_bsearch_core_chunked(
        b, r_sl, y_sl, tj, std::slice::from_ref(&qk), q0_bits, acc_w, gate, true, c0, h, dirty,
    );
    b.free(qk);
}

/// Lever L3c complete `B = 1` Step 0 advance via Hybrid Full-`q0` (Zone 1, `dvvord 26a81281` single-pass
/// `step0_l3c_binary_compute` + `step0_l3c_finish_advance`, ZERO reverse BSearch, `ovf = q_reg[tprev]`!) /
/// Chunked `c`-Bit Streaming BSearch (Zone 2, recycled `q_buf` + adaptive 2-pass `+7..9`-bit zoom):
///   - Exact `NO_POOL` peak over entry (with `c0, h` allocated, `step0_ok` NOT allocated):
///     - Zone 1 (`chunk_c >= q0_bits`): `entry_live + 3 + q0_bits + ws_w` (`-1 Q` via `ovf = q_reg[tprev]`!)
///     - Zone 2 (`1 <= chunk_c < q0_bits`): `entry_live + 4 + chunk_c + ws_w`
pub fn step0_streaming_bsearch_advance_chunked(
    b: &mut B,
    r_sl: &[QubitId],      // len 256 - tprev
    y_base: &[QubitId],    // len tprev >= 2
    q_reg: &[QubitId],     // len ti = tprev + 1
    q0_bits: usize,
    ws_w: usize,
    chunk_c: usize,
    c0: QubitId,
    h: QubitId,
    dirty: &[QubitId],     // disjoint dirty wires (len >= ws_w + 2)
) -> QubitId {
    advance_with_capture(b,r_sl,y_base,q_reg,q0_bits,ws_w,chunk_c,c0,h,dirty,None)
}

fn advance_with_capture(
    b: &mut B,
    r_sl: &[QubitId],      // len 256 - tprev
    y_base: &[QubitId],    // len tprev >= 2
    q_reg: &[QubitId],     // len ti = tprev + 1
    q0_bits: usize,
    ws_w: usize,
    chunk_c: usize,
    c0: QubitId,
    h: QubitId,
    dirty: &[QubitId],     // disjoint dirty wires (len >= ws_w + 2)
    capture: Option<&mut Vec<QubitId>>,
) -> QubitId {
    let tprev = y_base.len();
    let ti = q_reg.len();
    assert_eq!(ti, tprev + 1, "step0_streaming_bsearch_advance_chunked requires B = 1");
    assert!(tprev >= 2, "step0_streaming_bsearch_advance_chunked requires tprev >= 2");
    let eff_q0 = q0_bits.min(ti);
    let buf_len = chunk_c.clamp(1, eff_q0.max(1));
    let cap = lehmer_q_cap();
    let tj = &q_reg[..tprev];

    // Zone 1 (FULL_Q0): single-pass BSearch with ovf=q_reg[tprev],
    // adaptive +7..9-bit zoom, and ZERO-reverse-BSearch dual-branch step0_l3c_finish_advance!
    if eff_q0 > 0 && buf_len == eff_q0 && eff_q0 == q0_bits {
        let y_ovf = b.alloc();
        let q0 = b.alloc_n(q0_bits);
        let mut y_sl = Vec::with_capacity(ti);
        y_sl.extend_from_slice(y_base);
        y_sl.push(y_ovf);

        let fits = b.alloc();
        let try_ok = b.alloc();
        let ws_base = b.alloc_n(ws_w);
        let p_extra = b.alloc_n(extra_pool(b, cap, 0, 72usize.saturating_sub(ws_w)));
        let mut ws = Vec::with_capacity(ws_base.len() + p_extra.len());
        ws.extend_from_slice(&ws_base);
        ws.extend_from_slice(&p_extra);

        step0_l3c_binary_compute(b, r_sl, &y_sl, q_reg, &q0, fits, try_ok, &ws, c0, h, dirty);
        // fits is guaranteed |0> after step0_l3c_binary_compute -> free BEFORE allocating step0_ok (0 extra Q!)
        b.free(fits);
        let step0_ok = b.alloc();
        step0_l3c_binary_ok(b, r_sl, &y_sl, tj, q_reg[tprev], step0_ok, try_ok, &ws, c0, h, dirty);

        b.free_n(&p_extra);
        b.free_n(&ws_base);
        b.free(try_ok);

        step0_l3c_finish_advance(b, &y_sl, q_reg, &q0, step0_ok, false, c0, h, dirty);
        for (k, &qk) in q0.iter().enumerate() {
            if k < r_sl.len() { b.cx(qk, r_sl[k]); }
        }

        b.free_n(&q0);
        b.free(y_ovf);
        return step0_ok;
    }

    // Zone 2 (CHUNKED): minimal c-bit chunked BSearch with q_buf recycling + zoom + deferred k_lo=0 erase
    // The top q_reg bit is still clear through the forward search.
    // Lend it to overflow and spend the saved wire on a wider chunk.
    let buf_len = (buf_len + usize::from(!lehmer_no_pool())).min(eff_q0);
    let y_ovf = b.alloc();
    let q_buf = b.alloc_n(buf_len);
    let mut y_sl = Vec::with_capacity(ti);
    y_sl.extend_from_slice(y_base);
    y_sl.push(y_ovf);

    // 1. Forward chunked BSearch (leaves bottom chunk [0..last_len) in q_buf!).
    let last_len = buf_len.min(eff_q0);
    l3_chunk_core(
        b, r_sl, &y_sl, tj, &q_buf, q0_bits, ws_w, None, false, c0, h, dirty, false, Some(q_reg[tprev]),
    );

    // 2. Compute step0_ok using adaptive 2-pass zoom + 1.0-T/bit add_uncontrolled_tail!
    //    Peak = entry + 3 + c + ws_w, with q_reg[tprev] lent as sum_ovf.
    let step0_ok = b.alloc();
    {
        let sum_ovf = q_reg[tprev];
        let try_ok = b.alloc();
        let ws_base = b.alloc_n(ws_w);
        let p_extra = b.alloc_n(extra_pool(b, cap, 0, 72usize.saturating_sub(ws_w)));
        let mut ws = Vec::with_capacity(ws_base.len() + p_extra.len());
        ws.extend_from_slice(&ws_base);
        ws.extend_from_slice(&p_extra);

        step0_l3c_binary_ok(b, r_sl, &y_sl, tj, sum_ovf, step0_ok, try_ok, &ws, c0, h, dirty);

        b.free_n(&p_extra);
        b.free_n(&ws_base);
        b.free(try_ok);
    }

    // On either branch Y = R + q*d with 0 <= R < d. When
    // space permits, unpack all signed quotient trials directly
    // into the high extension. The bottom digits are duplicated
    // in the chunk, so clear those signs with XORs.
    if !lehmer_no_pool() && eff_q0 == q0_bits && last_len >= 3 && cap > b.live as usize + q0_bits-last_len &&
        extra_pool(b,cap,0,64) + 3 >= q0_bits {
        let short = extra_pool(b,cap,0,64)+2 < q0_bits;
        let mut pad = b.alloc_n(q0_bits-2-usize::from(short));
        if short { pad.insert(0,h); }
        let mut word = y_sl.clone();
        word.push(q_reg[tprev]);
        word.extend_from_slice(&pad);
        let work = b.alloc_n(extra_pool(b,cap,0,64));
        for k in (0..q0_bits).rev() {
            let row = &word[k..k+tprev];
            let hi = &word[k+tprev..k+tprev+1];
            if k+1 == q0_bits {
                add_uncontrolled_tail(b,true,row,tj,hi,c0,h,&work,dirty);
            } else {
                let prev=word[k+tprev+1];
                b.cx(prev,c0);
                super::lehmer_inv::add_signed_tail(b,prev,c0,row,tj,hi,h,&[],dirty,&work);
                b.cx(prev,c0);
            }
            b.x(hi[0]);
        }
        b.x(word[tprev]);
        if short {
            let up = super::arith::up_m(b,&word[..tprev],tj,c0,false);
            let dn = super::arith::down_m(b,&word[..tprev],tj,c0,super::arith::Dm::Cond(word[tprev]),false);
            b.play(&up,false);
            b.play(&dn,false);
        } else {
            cadd_fast(b,word[tprev],&word[..tprev],tj,0,c0,h,&work,dirty);
        }
        b.x(word[tprev]);
        b.free_n(&work);
        let mut q=q_buf.clone();
        q.extend_from_slice(&word[tprev+last_len..]);
        for k in 0..last_len { b.cx(q_buf[k],word[tprev+k]); }
        let spare = last_len-2;
        b.free_n(&pad[usize::from(short)..spare]);
        if let Some(out)=capture {
            let work=b.alloc_n(extra_pool(b,cap,0,64));
            step0_remainder(b,&y_sl,tj,&q,step0_ok,true,c0,h,&work,dirty);
            b.free_n(&work);
            b.free(y_ovf);
            *out=q;
            return step0_ok;
        }
        step0_l3c_finish_advance(b,&y_sl,q_reg,&q,step0_ok,true,c0,h,dirty);
        for (k,&bit) in q.iter().enumerate().take(r_sl.len()) { b.cx(bit,r_sl[k]); }
        b.free_n(&pad[spare..]);
        b.free_n(&q_buf);
        b.free(y_ovf);
        return step0_ok;
    }
    // 3. On step0_ok == 1: single deferred erase_qchunk_streaming_lzt at k_lo == 0, then cswap_regs!
    if last_len > 0 {
        let sum_ovf = q_reg[tprev];
        let g_sub = b.alloc();
        let loan = &[sum_ovf,g_sub,h];
        if prefix_fits(q0_bits, tj.len(), extra_pool(b, cap, 0, 64) + loan.len()) {
            let p_er = b.alloc_n(extra_pool(b, cap, 0, 64));
            let mut space = loan.to_vec();
            space.extend_from_slice(&p_er);
            erase_split(b, &y_sl, tj, 0, q0_bits, &q_buf[..last_len], Some(step0_ok), c0,c0,&space,dirty);
            b.free_n(&p_er);
        } else {
            let p_er = b.alloc_n(extra_pool(b, cap, 12, 64));
            super::lehmer_inv::erase_qchunk_streaming_lzt(
                b, &y_sl, sum_ovf, tj, 0, q0_bits, &q_buf[..last_len], Some(step0_ok), g_sub, c0, h, &p_er, dirty,
            );
            b.free_n(&p_er);
        }
        b.free(g_sub);
    }
    cswap_regs(b, step0_ok, &y_sl, q_reg);

    // 4. Free step0_ok via exact identity q_reg[tprev] == step0_ok, then reverse chunked core on !q_reg[tprev]!
    b.cx(q_reg[tprev], step0_ok);
    b.free(step0_ok);
    {
        let prev_allow = b.allow_rec_free;
        b.allow_rec_free = true;
        b.x(q_reg[tprev]);
        b.begin();
        // Only the inactive branch runs here. Its final Y satisfies
        // Y + tj >= 2^ti, hence the accepted quotient is the largest
        // representable prefix fitting the width. Replay needs no product.
        l3_chunk_core(
            b, r_sl, &y_sl, tj, &q_buf, q0_bits, ws_w-1, Some(q_reg[tprev]), false, c0, h, dirty, true, None,
        );
        let rev_rec = b.end();
        b.play(&rev_rec, true);
        b.x(q_reg[tprev]);
        b.allow_rec_free = prev_allow;
    }

    for (k, &qk) in q_buf.iter().enumerate() {
        if k < r_sl.len() { b.cx(qk, r_sl[k]); }
    }
    b.free_n(&q_buf);
    b.free(y_ovf);
    let step0_ok_out = b.alloc();
    b.cx(q_reg[tprev], step0_ok_out);
    step0_ok_out
}

/// 1-bit chunk wrapper preserving the Lever L3 `step0_streaming_bsearch_advance` signature (`chunk_c = 1`).
pub fn step0_streaming_bsearch_advance(
    b: &mut B,
    r_sl: &[QubitId],
    y_base: &[QubitId],
    q_reg: &[QubitId],
    q0_bits: usize,
    acc_w: usize,
    c0: QubitId,
    h: QubitId,
    dirty: &[QubitId],
) -> QubitId {
    step0_streaming_bsearch_advance_chunked(b, r_sl, y_base, q_reg, q0_bits, acc_w, 1, c0, h, dirty)
}

fn prefix_exchange(b:&mut B, gate:QubitId, denom:&[QubitId], skip:usize,
    left:&[QubitId], right:&[QubitId], dirty:&[QubitId]) {
    // The threshold predicates are nested. Echo the same disjoint
    // swaps twice, toggling the first prefix only once. Arbitrary
    // initial ladder values cancel, including off the enabled branch.
    let n=left.len();
    if n==0 { return; }
    let depth=skip+n-1;
    if skip==0 { b.cswap(gate,left[0],right[0]); }
    if depth==0 { return; }
    let top=&denom[denom.len()-depth..];
    let aux:Vec<_>=dirty.iter().copied().filter(|q| *q!=gate && !left.contains(q) &&
        !right.contains(q) && !top.contains(q)).take(depth).collect();
    assert_eq!(aux.len(),depth);
    for &v in top { b.x(v); }
    for start in [0,1] {
        b.begin();
        for j in start..depth {
            let prev=if j==0 {gate} else {aux[j-1]};
            b.ccx(prev,top[depth-1-j],aux[j]);
        }
        let ladder=b.end();
        b.play(&ladder,false);
        for j in usize::from(skip==0)..n { b.cswap(aux[j+skip-1],left[j],right[j]); }
        b.play(&ladder,true);
    }
    for &v in top { b.x(v); }
}

/// Extract the active high dividend and divide in place, reusing
/// its extension for the payload quotient.
pub fn step0_payload_div_d_inplace(
    b: &mut B,
    r_reg: &[QubitId],  // len a_len = 256 - tprev, holds r_j
    tj: &[QubitId],     // len tprev >= 2, holds t_j when step0_ok == 1
    p_reg: &[QubitId],  // len 259
    tprev: usize,
    q0_bits: usize,
    step0_ok: QubitId,
    c0: QubitId,
    h: QubitId,
    dirty_d: &[QubitId], // disjoint from p_reg[0..a_len], r_reg, d_hi, step0_ok, c0, h, pool
    dirty_l: &[QubitId], // disjoint from tj, p_reg[a_len..], d_hi, step0_ok, c0, h, pool
) -> Vec<QubitId> {
    let a_len = 256 - tprev;
    let b_len = tj.len();
    assert_eq!(b_len, tprev);
    assert!(tprev >= 2 && q0_bits >= 1);
    let cap = lehmer_q_cap();

    // Since e_j < 2^{q0_bits} => d_{j-1} < 2^{q0_bits} * r_j < 2^{a_len + q0_bits}, bit a_len + q0_bits is ALWAYS 0,
    // and clz(t_j) <= q0_bits - 1 whenever step0_ok == 1 and q0 < 2^{q0_bits}!
    let lzt_max = q0_bits.saturating_sub(1).min(b_len - 1).min(30);
    assert!(a_len + lzt_max < 257, "d_hi swap index out of p_reg bounds");
    // The packed tail uses the duplicate of the active flag for
    // the high quotient bit. Its caller has already cleared that wire.
    let packed = tprev == 127 && (665..=666).contains(&cap) && q0_bits == 18;
    let mut d_hi = b.alloc_n(q0_bits - usize::from(packed));
    if packed { d_hi.push(h); }
    prefix_exchange(b,step0_ok,tj,0,&d_hi[..=lzt_max],&p_reg[a_len..],dirty_l);

    // In-place restoring division directly on d_full = [p_reg[0..a_len], d_hi[0..q0_bits], d_hi_top(1)]:
    // Leaves d_j in p_reg[0..a_len], |0> in d_hi[0], and e_j[0..q0_bits] in [d_hi[1..q0_bits], d_hi_top]!
    if packed {
        let mut d = p_reg[..a_len].to_vec();
        d.extend_from_slice(&d_hi);
        for k in (0..q0_bits).rev() {
            super::lehmer_inv::pack_step(b, &d[k..], r_reg, step0_ok, dirty_d[0], None);
        }
        return d_hi;
    }
    let d_hi_top = b.alloc();
    // The incoming D high extension is zero if the step is off.
    // Its n-bit base therefore fits a signed (n+1)-bit accumulator.
    // When enabled, D < r_j * 2^q0_bits. Run the growing inverse
    // backwards, contracting one redundant sign per quotient digit.
    let p_div = b.alloc_n(extra_pool(b, cap, 0, 64));
    let mut low = p_reg[..a_len].to_vec();
    low.push(d_hi[0]);
    let mut digits = d_hi[1..].to_vec();
    digits.push(d_hi_top);
    b.begin();
    super::lehmer_inv::growing_inverse(b,&low,r_reg,&digits,Some(step0_ok),c0,h,&p_div,dirty_d);
    let divide = b.end();
    b.play(&divide,true);
    b.free_n(&p_div);
    let d0_zero = d_hi.remove(0);
    b.free(d0_zero);
    d_hi.push(d_hi_top); // exact len q0_bits holding e_j!
    d_hi
}

/// Lever L3 Phase 2 of `B = 1` Step 0 payload advance AFTER `(y_base, q_reg)` have advanced to `(t_j, t_{j+1})`:
///   Uses `div_rem_inplace_lzt_add_rem` (ZERO `q_tmp`, ZERO `ge_chain`!) to subtract/add `t_{j-1} = t_{j+1} % t_j`,
///   frees `e_j` IMMEDIATELY after `div_rem_inv` / `div_rem_nr_inv_zero_q`, and uses `exact-v5` ungated 1.0-T/bit
///   `sign_prep` & `tj_tie_prep`!
///
/// Peak live over `(base + c0 + h + step0_ok + e_j[q0_bits] + l_pad[1])`:
///   ONLY `+9 Q` (`g_tmp(1) + q_pad0(1) + q_pad1(1) + lzt(5) + do_div(1)`):
///   - `tprev = 127, q0 = 20`: **`679 Q <= 681 Q`** (`NO_POOL`)!
///   - `tprev = 127, q0 = 22`: **`681 Q <= 681 Q`** (`NO_POOL`)!
///   - `tprev = 127, q0 = 23`: **`682 Q <= 682 Q`** (`NO_POOL`)!
pub fn step0_payload_update_l_after_adv_lzt(
    b: &mut B,
    y_base: &[QubitId],  // len tprev >= 2, holds t_j when step0_ok == 1
    q_reg: &[QubitId],   // len ti = tprev + 1, holds t_{j+1} when step0_ok == 1
    p_reg: &[QubitId],   // len 259
    l_pad: &[QubitId],   // len 1 (clean |0> on entry AND exit!)
    e_j: Vec<QubitId>,   // len q0_bits (erased to |0> and freed inside!)
    tprev: usize,
    ti: usize,
    step0_ok: QubitId,
    sign_lane: QubitId,
    tie_mode: TieMode,
    c0: QubitId,
    h: QubitId,
    dirty_l: &[QubitId], // len >= ti + 5, disjoint from l_work, l_sign, y_base, q_reg, e_j, c0, h, pool
) {
    assert!(tprev >= 2 && ti == tprev + 1);
    assert!(
        matches!(tie_mode, TieMode::ExactFromParity | TieMode::Zero | TieMode::ExternalParity(_)),
        "step0_payload_update_l_after_adv_lzt requires ExactFromParity, Zero, or ExternalParity"
    );
    let a_len = 256 - tprev;
    let q0_bits = e_j.len();
    let cap = lehmer_q_cap();
    let l_sign = p_reg[257];
    let mut l_work: Vec<QubitId> = Vec::with_capacity(ti + 2);
    for k in 0..(tprev + 1) {
        l_work.push(p_reg[256 - k]);
    }
    l_work.extend_from_slice(l_pad);
    // With one pad, tprev+2 magnitude bits plus sign. On an active
    // transition the updated offset is below t_next + t_j < 3*2^tprev.
    // Before untuck, U < 3*t_j. Inactive prep is undone unchanged.
    assert!(l_pad.len() == 1 || l_pad.len() == 2);
    let mag = l_work.len();

    let mut l_ext: Vec<QubitId> = Vec::with_capacity(ti + 3);
    l_ext.extend_from_slice(&l_work);
    l_ext.push(l_sign);

    // The fused divider uses h only outside g_tmp lifetimes.
    let share_h = l_pad.len() == 1;
    // At the packed endpoint h is the magnitude pad, and the
    // high quotient bit occupies the duplicated step0_ok wire.
    let packed = l_pad == [h];
    let h = if packed { c0 } else { h };
    let g_tmp = if share_h { h } else { b.alloc() };

    // Ungated 1.0-T/bit sign_prep & tj_tie_prep with local pool allocation (exact U^dag U = I when step0_ok == 0!)
    let apply_sign_prep = |b: &mut B, inv: bool| {
        let p_s = b.alloc_n(extra_pool(b, cap, 0, 64));
        b.begin();
        neg_mod2k_pool(b, &l_work, Some(l_sign), &p_s, dirty_l);
        // Defer the low +sign_lane into the y_base add.
        for &q in &l_ext { b.cx(sign_lane,q); }
        let rec = b.end();
        b.play(&rec, inv);
        b.free_n(&p_s);
    };

    let apply_tj_tie_prep = |b: &mut B, inv: bool| {
        let p_t = b.alloc_n(extra_pool(b, cap, 0, 64));
        b.begin();
        b.cx(sign_lane,c0);
        add_uncontrolled_tail(b, false, &l_ext[..tprev], y_base, &l_ext[tprev..], c0, h, &p_t, dirty_l);
        b.cx(sign_lane,c0);
        match tie_mode {
            TieMode::ExactFromParity => {
                b.x(sign_lane);
                add_const_1_pool(b, &l_ext, Some(sign_lane), true, &p_t, dirty_l);
                b.x(sign_lane);
            }
            TieMode::ExternalParity(kp) => {
                b.x(kp);
                add_const_1_pool(b, &l_ext, Some(kp), true, &p_t, dirty_l);
                b.x(kp);
            }
            TieMode::Zero => {}
            _ => unreachable!(),
        }
        let rec = b.end();
        b.play(&rec, inv);
        b.free_n(&p_t);
    };

    // 1. Forward w0_prep: signed-mag -> two's comp -> * s_j -> - t_{j-1} + t_j - tie_bit.
    //    L5-D1 (tuck_ej credited to sub685-super-v6 8086299): when div_rem_inplace_lzt_add_rem's +8 Q scratch
    //    would exceed cap, shift to non-negative U = s_j*L_{j-1} + 2*t_j - tie (in [t_j-1, 3*t_j) < 2^{bl(t_j)+2}),
    //    tuck e_j[3..q0] into guaranteed-zero p_reg[a_len + (m - 3)], lend &e_j[3..] as ZERO-alloc scratch + pool
    //    for div_rem_inplace_lzt_add_rem_with_scratch (-8 Q peak!), untuck e_j[3..], and subtract the extra t_j!
    let lzt_max_u = q0_bits.saturating_sub(1).min(tprev - 1).min(30);
    let lzt_w_u = if lzt_max_u == 0 { 0usize } else if lzt_max_u <= 15 { 4usize } else { 5usize };
    let need_scr_u = 3 + lzt_w_u;
    let can_tuck_ej = q0_bits >= 3 + need_scr_u && tprev >= q0_bits && a_len + (q0_bits - 3) <= 256;
    let use_tuck_ej = can_tuck_ej && ((b.live as usize + need_scr_u) > cap || lehmer_no_pool());

    if use_tuck_ej {
        apply_sign_prep(b, false);
        apply_tj_tie_prep(b, false);
        {
            let p_u = b.alloc_n(extra_pool(b, cap, 0, 64));
            add_uncontrolled_tail(b, false, &l_ext[..tprev], y_base, &l_ext[tprev..], c0, h, &p_u, dirty_l);
            b.free_n(&p_u);
        }
        let tuck_ej = |b: &mut B| {
            prefix_exchange(b,step0_ok,y_base,2,&e_j[3..],&p_reg[a_len..],dirty_l);
        };
        tuck_ej(b);
        {
            let p_tm1 = b.alloc_n(extra_pool(b, cap, 0, 64));
            if packed {
                // Copy the control before the divider modifies q_reg.
                b.cx(step0_ok, e_j[3]);
                super::lehmer_inv::div_rem_inplace_lzt_add_rem_with_scratch(
                    b, &l_ext, q_reg, y_base, q0_bits, e_j[3], true, g_tmp, e_j[4], e_j[5], &e_j[6..], &p_tm1, dirty_l,
                );
                b.cx(step0_ok, e_j[3]);
            } else {
                super::lehmer_inv::div_rem_inplace_lzt_add_rem_with_scratch(
                    b, &l_ext, q_reg, y_base, q0_bits, step0_ok, true, g_tmp, c0, h, &e_j[3..], &p_tm1, dirty_l,
                );
            }
            b.free_n(&p_tm1);
        }
        tuck_ej(b);
        {
            let p_u = b.alloc_n(extra_pool(b, cap, 0, 64));
            add_uncontrolled_tail(b, true, &l_ext[..tprev], y_base, &l_ext[tprev..], c0, h, &p_u, dirty_l);
            b.free_n(&p_u);
        }
    } else {
        apply_sign_prep(b, false);
        {
            let p_tm1 = b.alloc_n(extra_pool(b, cap, 8, 64));
            super::lehmer_inv::div_rem_inplace_lzt_add_rem(
                b, &l_ext, q_reg, y_base, q0_bits, step0_ok, true, g_tmp, c0, h, &p_tm1, dirty_l,
            );
            b.free_n(&p_tm1);
        }
        apply_tj_tie_prep(b, false);
    }

    if packed {
        // Bootstrap inverse division with no carry wire. On nonzero e,
        // the first sum A is below 2*t_j, so at most one bit above n
        // is needed. The low comparison XOR that high bit is [A >= t_j].
        let nz = c0;
        nz_probe_pool(b, &e_j, nz, None, &[], dirty_l);
        let low = &l_ext[..tprev];
        let hi = l_ext[tprev];
        super::arith::ttk_add(b, y_base, low, Some(e_j[0]), Some((hi, dirty_l[0])));
        for &q in low { b.x(q); }
        super::arith::ttk_carry(b, y_base, low, nz, e_j[0], dirty_l[0]);
        for &q in low { b.x(q); }
        b.cx(nz, e_j[0]);
        b.ccx(nz, hi, e_j[0]);
        // Each recovered zero is available as a carry for the next digit.
        for k in 1..q0_bits {
            b.begin();
            super::lehmer_inv::quotient_sub(b, &l_ext[k..mag], y_base, e_j[k], Some(nz), None, e_j[0], e_j[k], &[], dirty_l);
            let rec = b.end();
            b.play(&rec, true);
        }
        b.x(l_sign);
        b.and_c(step0_ok, l_sign, e_j[1]);
        ge_probe_pool(b, &l_ext[..mag], y_base, nz, Some(e_j[1]), e_j[0], &[], dirty_l);
        b.and_u(step0_ok, l_sign, e_j[1]);
        b.x(l_sign);
        apply_tj_tie_prep(b, true);
        b.cx(step0_ok, e_j[3]);
        super::lehmer_inv::div_rem_inplace_lzt_add_rem_with_scratch(
            b, &l_ext, q_reg, y_base, q0_bits, e_j[3], false, g_tmp, e_j[4], e_j[5], &e_j[6..], &[], dirty_l,
        );
        b.cx(step0_ok, e_j[3]);
        apply_sign_prep(b, true);
        b.free_n(&e_j[..q0_bits - 1]);
        return;
    }

    // 2. Update L_{j-1} -> L_j AND erase e_j -> |0>, then FREE e_j IMMEDIATELY before reverse sub_tm1!
    {
        // When no space remains, step0_ok is duplicated in q_reg[tprev].
        // Neither the division nor the comparator writes q_reg here.
        let tight = b.live as usize >= cap;
        let active = if tight { q_reg[tprev] } else { step0_ok };
        let e_nz = if tight { b.cx(active, step0_ok); step0_ok } else { b.alloc() };
        let p_mid = b.alloc_n(extra_pool(b, cap, 0, 64));
        let mut probe = p_mid.clone();
        probe.push(c0);
        if h!=c0 { probe.push(h); }
        if g_tmp!=h && g_tmp!=c0 { probe.push(g_tmp); }
        nz_probe_pool(b, &e_j, e_nz, None, &probe, dirty_l);
        if !p_mid.is_empty() || (g_tmp!=h && g_tmp!=c0) {
            let mut space = p_mid.clone();
            if g_tmp!=h && g_tmp!=c0 { space.push(g_tmp); }
            super::lehmer_inv::growing_inverse(b, &l_ext[..mag], y_base, &e_j, Some(e_nz), c0, h, &space, dirty_l);
        } else {
            let inv_pool = std::slice::from_ref(&g_tmp);
            div_rem_inv(b, &l_ext[..mag], y_base, &e_j, Some(e_nz), c0, h, inv_pool, dirty_l);
        }

        // Uncompute e_nz = step0_ok & !l_ext[msb] & [l_ext[..ti+2] >= t_j]
        b.x(l_ext[mag]);
        b.and_c(active, l_ext[mag], g_tmp);
        ge_probe_pool(b, &l_ext[..mag], y_base, e_nz, Some(g_tmp), c0, &p_mid, dirty_l);
        b.and_u(active, l_ext[mag], g_tmp);
        b.x(l_ext[mag]);

        b.free_n(&p_mid);
        if tight { b.cx(active, step0_ok); } else { b.free(e_nz); }
    }
    b.free_n(&e_j);

    // 3. Reverse w0_prep in exact opposite order (now with e_j freed -> >=20 Q extra slack!)
    apply_tj_tie_prep(b, true);
    {
        let p_tm1 = b.alloc_n(extra_pool(b, cap, 8, 64));
        super::lehmer_inv::div_rem_inplace_lzt_add_rem(b, &l_ext, q_reg, y_base, q0_bits, step0_ok, false, g_tmp, c0, h, &p_tm1, dirty_l);
        b.free_n(&p_tm1);
    }
    apply_sign_prep(b, true);

    if !share_h { b.free(g_tmp); }
}

/// Lever L3c Zone 1A direct `L` payload update BEFORE `(y_base, q_sl)` swap (while `y_base == t_{j-1}`
/// and `tj == q_sl[..tprev] == t_j`): ZERO `div_rem_inplace_lzt_add_rem` calls (`-59k` T/col on PL t=71..108!),
/// using `exact-v5` 1.0-T/bit `add_uncontrolled_tail` + `div_rem_nr_inv_zero_q`/`div_rem_inv`, freeing `e_j`
/// before reverse `w0_prep`.
#[allow(clippy::too_many_arguments)]
fn step0_payload_update_l_before_adv(
    b: &mut B,
    tm1: &[QubitId],     // len tprev >= 2, holds t_{j-1}
    tj: &[QubitId],      // len tprev >= 2, holds t_j
    p_reg: &[QubitId],   // len 259
    l_pad: &[QubitId],   // length ti - tprev + 1, clean on entry and exit
    e_j: Vec<QubitId>,   // len q0_bits (erased to |0> and freed inside!)
    tprev: usize,
    ti: usize,
    step0_ok: QubitId,
    sign_lane: QubitId,
    tie_mode: TieMode,
    c0: QubitId,
    h: QubitId,
    dirty_l: &[QubitId],
    tucked: usize,
) {
    assert!(tprev >= 2 && (1..=5).contains(&(ti - tprev)));
    assert!(
        matches!(tie_mode, TieMode::ExactFromParity | TieMode::Zero | TieMode::ExternalParity(_)),
        "step0_payload_update_l_before_adv requires ExactFromParity, Zero, or ExternalParity"
    );
    let cap = lehmer_q_cap();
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

    let apply_w0_prep = |b: &mut B, inv: bool| {
        let p_w = b.alloc_n(extra_pool(b, cap, 0, 64));
        b.begin();
        neg_mod2k_pool(b, &l_work, Some(l_sign), &p_w, dirty_l);
        // Complement on parity p, take !tie as the subtract
        // carry and p as the add carry. Net signed offset is -tie.
        for &v in &l_ext { b.cx(sign_lane,v); }
        let tie = match tie_mode {
            TieMode::ExactFromParity => Some(sign_lane),
            TieMode::ExternalParity(kp) => Some(kp),
            TieMode::Zero => None,
            _ => unreachable!(),
        };
        // During the subtraction lend the leading zeros of tj
        // to the packed digits. Record their count before moving them.
        b.begin();
        if tucked>0 {
            // Neither h nor g_tmp is used by a plain addition
            // with a multi-bit tail. Return c0 before the tie.
            let mut count=p_w[..3].to_vec();
            count.extend_from_slice(&[h,g_tmp]);
            let lz=&count;
            let pool=&p_w[3..];
            clz_probe_pool(b,tj,lz,tucked,None,c0,pool,dirty_l);
            b.x(c0);
            for k in 0..=tucked {
                for (j,&q) in lz.iter().enumerate() { if k>>j&1==0 { b.x(q); } }
                mcx_pool(b,lz,c0,pool,dirty_l);
                for (j,&q) in lz.iter().enumerate() { if k>>j&1==0 { b.x(q); } }
                if k<tucked { b.cswap(c0,tm1[tprev-1-k],tj[tprev-1-k]); }
            }
        }
        let loan=b.end();
        b.play(&loan,false);
        if let Some(q)=tie { b.x(c0); b.cx(q,c0); }
        add_uncontrolled_tail(b,true,&l_ext[..tprev],tm1,&l_ext[tprev..],c0,h,if tucked>0 {&p_w[3..]} else {&p_w},dirty_l);
        if let Some(q)=tie { b.cx(q,c0); b.x(c0); }
        b.play(&loan,true);
        b.cx(sign_lane,c0);
        add_uncontrolled_tail(b,false,&l_ext[..tprev],tj,&l_ext[tprev..],c0,h,&p_w,dirty_l);
        b.cx(sign_lane,c0);
        let rec = b.end();
        b.play(&rec, inv);
        b.free_n(&p_w);
    };

    apply_w0_prep(b, false);

    {
        let e_nz = b.alloc();
        let p_mid = b.alloc_n(extra_pool(b, cap, 0, 64));
        let mut probe = p_mid.clone();
        probe.push(c0);
        if h!=c0 { probe.push(h); }
        if g_tmp!=h && g_tmp!=c0 { probe.push(g_tmp); }
        nz_probe_pool(b, &e_j, e_nz, None, &probe, dirty_l);
        if !p_mid.is_empty() || (g_tmp!=h && g_tmp!=c0) {
            let mut space = p_mid.clone();
            if g_tmp!=h && g_tmp!=c0 { space.push(g_tmp); }
            super::lehmer_inv::growing_inverse(b, &l_ext[..ti + 2], tj, &e_j, Some(e_nz), c0, h, &space, dirty_l);
        } else {
            let inv_pool = std::slice::from_ref(&g_tmp);
            div_rem_inv(b, &l_ext[..ti + 2], tj, &e_j, Some(e_nz), c0, h, inv_pool, dirty_l);
        }

        b.x(l_ext[ti + 2]);
        b.and_c(step0_ok, l_ext[ti + 2], g_tmp);
        ge_probe_pool(b, &l_ext[..ti + 2], tj, e_nz, Some(g_tmp), c0, &p_mid, dirty_l);
        b.and_u(step0_ok, l_ext[ti + 2], g_tmp);
        b.x(l_ext[ti + 2]);

        b.free_n(&p_mid);
        b.free(e_nz);
    }
    b.free_n(&e_j);

    apply_w0_prep(b, true);
    b.free(g_tmp);
}

/// Complete Lever L3c `B = 1` Stage 1.0 (Zone 1A full-`q0` + direct pre-swap payload, Zone 1B full-`q0`
/// + post-swap zero-`q_tmp` payload, and Zone 2 minimal 2-chunk zoom BSearch) for `h_col_pl_mode`
/// (`tprev >= 2`, `ti == tprev + 1`).
#[allow(clippy::too_many_arguments)]
pub fn step0_streaming_bsearch_pl_chunked(
    b: &mut B,
    r_sl: &[QubitId],
    y_base: &[QubitId],
    q_sl: &[QubitId],
    p_reg: &[QubitId],
    tprev: usize,
    ti: usize,
    q0_bits: usize,
    ws_w: usize,
    chunk_c: usize,
    sign_lane: QubitId,
    tie_mode: TieMode,
    c0: QubitId,
    h: QubitId,
    dirty_l: &[QubitId],
) -> QubitId {
    let a_len = 256 - tprev;
    let cap = lehmer_q_cap();
    let eff_q0 = q0_bits.min(ti);
    let is_zone1 = eff_q0 > 0 && chunk_c >= eff_q0 && eff_q0 == q0_bits;
    let direct = is_zone1 && b.live as usize + 2*q0_bits+5 <= cap;
    let chunk = (chunk_c+1).min(q0_bits);
    let spare = cap.saturating_sub(b.live as usize);
    let tuck = !direct && !lehmer_no_pool() && tprev>=q0_bits && q0_bits>=3 && q0_bits<=32
        && spare>=q0_bits+9 && (is_zone1 || (chunk>=3 && spare>=q0_bits+chunk));

    let audit = lehmer_peak_audit();
    if audit { b.reset_local_peak(); }
    if direct || tuck {
        let mut q0=Vec::new();
        let s0_ok = if !is_zone1 {
            advance_with_capture(b,r_sl,y_base,q_sl,q0_bits,ws_w,chunk_c,c0,h,p_reg,Some(&mut q0))
        } else {
            q0=b.alloc_n(q0_bits);
            let y_ovf = b.alloc();
            let fits = b.alloc();
            let try_ok = b.alloc();
            let ws_base = b.alloc_n(ws_w);
            let p_extra = b.alloc_n(extra_pool(b, cap, 0, 72usize.saturating_sub(ws_w)));
            let mut ws = Vec::with_capacity(ws_base.len() + p_extra.len());
            ws.extend_from_slice(&ws_base);
            ws.extend_from_slice(&p_extra);
            let mut y_sl = Vec::with_capacity(ti);
            y_sl.extend_from_slice(y_base);
            y_sl.push(y_ovf);

            step0_l3c_binary_compute(b, r_sl, &y_sl, q_sl, &q0, fits, try_ok, &ws, c0, h, p_reg);
            b.free(fits);
            let s0_ok = b.alloc();
            step0_l3c_binary_ok(b, r_sl, &y_sl, &q_sl[..tprev], q_sl[tprev], s0_ok, try_ok, &ws, c0, h, p_reg);

            // The payload reads u only on active lanes. Keep the
            // inactive remainder here to avoid another full q*d pass.
            ws.push(try_ok);
            step0_remainder(b,&y_sl,&q_sl[..tprev],&q0,s0_ok,false,c0,h,&ws,p_reg);
            b.free_n(&p_extra);
            b.free_n(&ws_base);
            b.free(try_ok);
            b.free(y_ovf);
            s0_ok
        };
        assert_eq!(q0.len(),q0_bits);
        // q[k] set implies tj < 2^(ti-k). On either branch
        // m < tj, so the top k-1 bits of m are available.
        let exchange=|b:&mut B,q:&[QubitId]| {
            let top:Vec<_>=y_base.iter().rev().take(q.len()-2).copied().collect();
            b.x(c0);
            prefix_exchange(b,c0,&q_sl[..tprev],1,&q[2..],&top,r_sl);
            b.x(c0);
        };
        if tuck {
            exchange(b,&q0);
            b.free_n(&q0[2..]);
            q0.truncate(2);
        }
        let pk_bs = if audit { b.reset_local_peak() } else { 0 };

        let mut dirty_d: Vec<QubitId> = Vec::with_capacity(tprev + ti + tprev + 3);
        dirty_d.extend_from_slice(y_base);
        dirty_d.extend_from_slice(q_sl);
        dirty_d.extend_from_slice(&p_reg[a_len..]);
        let d_extra = if dirty_d.len() < q0_bits + 4 {
            b.alloc_n(q0_bits + 4 - dirty_d.len())
        } else {
            vec![]
        };
        dirty_d.extend_from_slice(&d_extra);

        let e_j = step0_payload_div_d_inplace(
            b, r_sl, &q_sl[..tprev], p_reg, tprev, q0_bits, s0_ok, c0, h, &dirty_d, dirty_l,
        );
        b.free_n(&d_extra);
        let pk_divd = if audit { b.reset_local_peak() } else { 0 };

        let l_pad_local = b.alloc_n(2);
        step0_payload_update_l_before_adv(
            b, y_base, &q_sl[..tprev], p_reg, &l_pad_local, e_j,
            tprev, ti, s0_ok, sign_lane, tie_mode, c0, h, dirty_l, if tuck {q0_bits-2} else {0},
        );
        b.free_n(&l_pad_local);
        if tuck {
            q0.extend(b.alloc_n(q0_bits-2));
            exchange(b,&q0);
        }
        let pk_updl = if audit { b.reset_local_peak() } else { 0 };

        {
            let y_ovf = b.alloc();
            let mut y_sl = Vec::with_capacity(ti);
            y_sl.extend_from_slice(y_base);
            y_sl.push(y_ovf);
            let work=b.alloc_n(extra_pool(b,cap,0,64));
            step0_join(b,&y_sl,q_sl,&q0,s0_ok,c0,h,&work,p_reg);
            b.free_n(&work);
            b.free(y_ovf);
        }
        for (k, &qk) in q0.iter().enumerate() {
            if k < r_sl.len() { b.cx(qk, r_sl[k]); }
        }
        b.free_n(&q0);
        if audit {
            let pk_fin = b.reset_local_peak();
            if pk_bs.max(pk_divd).max(pk_updl).max(pk_fin) >= 675 {
                eprintln!(
                    "  [AUDIT L3c-1A S1.0 t={}->{} q0={} ws={} c={}] bs={} div_d={} upd_l={} fin={}",
                    tprev, ti, q0_bits, ws_w, chunk_c, pk_bs, pk_divd, pk_updl, pk_fin
                );
            }
        }
        return s0_ok;
    }

    // If the quotient cannot stay live even when packed, use the post-swap update.
    // Search all 19 quotient bits even if an inactive final column cannot
    // allocate that many payload slots. Only a successful step uses the payload.
    let search = if (664..=667).contains(&cap) && tprev >= 124 { q0_bits.max(19) } else { q0_bits };
    let s0_ok = step0_streaming_bsearch_advance_chunked(
        b, r_sl, y_base, q_sl, search, ws_w, chunk_c, c0, h, p_reg,
    );
    let pk_bs = if audit { b.reset_local_peak() } else { 0 };

    let mut dirty_d: Vec<QubitId> = Vec::with_capacity(tprev + ti + tprev + 3);
    dirty_d.extend_from_slice(y_base);
    dirty_d.extend_from_slice(q_sl);
    dirty_d.extend_from_slice(&p_reg[a_len..]);
    let d_extra = if dirty_d.len() < q0_bits + 4 {
        b.alloc_n(q0_bits + 4 - dirty_d.len())
    } else {
        vec![]
    };
    dirty_d.extend_from_slice(&d_extra);

    if tprev == 127 && (665..=666).contains(&cap) && q0_bits == 18 {
        let active = q_sl[tprev];
        b.cx(active, s0_ok);
        let e = step0_payload_div_d_inplace(
            b, r_sl, y_base, p_reg, tprev, q0_bits, active, c0, s0_ok, &dirty_d, dirty_l,
        );
        step0_payload_update_l_after_adv_lzt(b, y_base, q_sl, p_reg, &[h], e, tprev, ti, active, sign_lane, tie_mode, c0, h, dirty_l);
        b.cx(active, s0_ok);
        return s0_ok;
    }
    let e_j = step0_payload_div_d_inplace(
        b, r_sl, y_base, p_reg, tprev, q0_bits, s0_ok, c0, h, &dirty_d, dirty_l,
    );
    b.free_n(&d_extra);
    let pk_divd = if audit { b.reset_local_peak() } else { 0 };

    let l_pad_local = b.alloc_n(if b.live as usize + 3 > cap { 1 } else { 2 });
    step0_payload_update_l_after_adv_lzt(
        b, y_base, q_sl, p_reg, &l_pad_local, e_j,
        tprev, ti, s0_ok, sign_lane, tie_mode, c0, h, dirty_l,
    );
    b.free_n(&l_pad_local);
    if audit {
        let pk_updl = b.reset_local_peak();
        if pk_bs.max(pk_divd).max(pk_updl) >= 675 {
            eprintln!(
                "  [AUDIT L3c S1.0 t={}->{} q0={} ws={} c={}] bs={} div_d={} upd_l={}",
                tprev, ti, q0_bits, ws_w, chunk_c, pk_bs, pk_divd, pk_updl
            );
        }
    }
    s0_ok
}

/// 1-bit chunk wrapper preserving the Lever L3 `step0_streaming_bsearch_pl` signature.
pub fn step0_streaming_bsearch_pl(
    b: &mut B,
    r_sl: &[QubitId],
    y_base: &[QubitId],
    q_sl: &[QubitId],
    p_reg: &[QubitId],
    tprev: usize,
    ti: usize,
    q0_bits: usize,
    acc_w: usize,
    sign_lane: QubitId,
    tie_mode: TieMode,
    c0: QubitId,
    h: QubitId,
    dirty_l: &[QubitId],
) -> QubitId {
    step0_streaming_bsearch_pl_chunked(
        b, r_sl, y_base, q_sl, p_reg, tprev, ti, q0_bits, acc_w, 1, sign_lane, tie_mode, c0, h, dirty_l,
    )
}

/// Stage 1.0 dispatcher for `h_col_pl_mode`: automatically uses Lever L3b Hybrid Full-`q0` / Chunked
/// Streaming BSearch on `B = 1` columns (`tprev >= 2`) whenever stock `Predict`/`PL` exceeds `lehmer_q_cap()`
/// (or `LEHMER_FORCE_L3=1`), otherwise delegates identically to `step0_predict_and_advance_pl`.
#[allow(clippy::too_many_arguments)]
fn step0_stage10_dispatch_pl(
    b: &mut B,
    r_sl: &[QubitId],
    y_base: &[QubitId],
    y_ovf_ext: Option<&[QubitId]>,
    q_sl: &[QubitId],
    p_reg: &[QubitId],
    l_pad_ext: Option<&[QubitId]>,
    tprev: usize,
    ti: usize,
    b_step: usize,
    w0: usize,
    q0_bits: usize,
    sign_lane: QubitId,
    tie_mode: TieMode,
    c0: QubitId,
    h: QubitId,
    dirty_l: &[QubitId],
) -> QubitId {
    // B extension wires, two flags and a 30+B trial word.
    let multi = (b_step == 2 && tprev >= 52) || ((3..=5).contains(&b_step) && tprev >= 32);
    if (665..=673).contains(&lehmer_q_cap()) && multi
        && b.live as usize + q0_bits + 22 + 2 * b_step <= lehmer_q_cap() {
        let q = b.alloc_n(q0_bits);
        let ok = b.alloc();
        let ext = b.alloc_n(b_step);
        let mut y = y_base.to_vec();
        y.extend_from_slice(&ext);
        let tmp = b.alloc();
        let work = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, 72).max(20 + b_step));
        step0_l3c_binary_compute(b, r_sl, &y, q_sl, &q, ok, tmp, &work, c0, h, p_reg);
        step0_l3c_binary_ok(b, r_sl, &y, &q_sl[..ti - 1], q_sl[ti - 1], ok, tmp, &work, c0, h, p_reg);
        step0_remainder(b, &y, &q_sl[..ti - 1], &q, ok, false, c0, h, &work, p_reg);
        b.free_n(&work);
        b.free(tmp);
        let mut dirty_d = y.clone();
        dirty_d.extend_from_slice(q_sl);
        dirty_d.extend_from_slice(&p_reg[256 - tprev..]);
        let ej = step0_payload_div_d_inplace(b, r_sl, &q_sl[..tprev], p_reg, tprev, q0_bits, ok, c0, h, &dirty_d, dirty_l);
        let pad = b.alloc_n(2);
        let mut lp = l_pad_ext.unwrap().to_vec();
        lp.extend_from_slice(&pad);
        step0_payload_update_l_before_adv(b, y_base, &q_sl[..tprev], p_reg, &lp, ej, tprev, ti, ok, sign_lane, tie_mode, c0, h, dirty_l, 0);
        b.free_n(&pad);
        let work = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, 64));
        step0_join(b, &y, q_sl, &q, ok, c0, h, &work, p_reg);
        b.free_n(&work);
        for (&v, &r) in q.iter().zip(r_sl) { b.cx(v, r); }
        b.free_n(&ext);
        b.free_n(&q);
        return ok;
    }
    let cap_s10 = lehmer_q_cap();
    let w0_min = lehmer_w0_min();
    let lzt_max_pl = q0_bits.min(tprev.saturating_sub(1)).min(30);
    let lzt_w_pl = if lzt_max_pl == 0 { 0usize } else if lzt_max_pl <= 15 { 4usize } else { 5usize };
    // With in-place B=1 payload fallback inside step0_predict_and_advance_pl, payload peak is live + 1 + 2*q0 + lzt_w.max(3) + 2!
    let stock_pl_peak = if b_step == 1 && l_pad_ext.is_none() {
        b.live as usize + 1 + 2 * q0_bits + lzt_w_pl.max(3) + 2
    } else {
        b.live as usize + 1 + q0_bits + (b_step + 1) + 4 + (q0_bits + lzt_max_pl + 2)
    };
    // Adaptive w0 for TopSlice fused predict: peak = live + 1(s0_ok) + q0 + 2*(w_eff+2) + 11 <= cap_s10
    //   - B == 1: down to lehmer_w0_min() (default 21) when in-place payload also fits cap_s10
    //   - B >= 2: down to 24 (enables extended B=2 cols at t=66..70 PL without overshooting cap!)
    let w0_fit = (cap_s10.saturating_sub(b.live as usize + 1 + q0_bits + 15) / 2).min(w0);
    let w0_eff = if b_step == 1 {
        if w0_min < w0 && w0_fit >= w0_min && stock_pl_peak <= cap_s10 {
            w0_fit
        } else {
            w0
        }
    } else {
        w0_fit.max(24).min(w0)
    };
    let stock_predict_peak = b.live as usize + 1 + q0_bits + 2 * (w0_eff + 2) + 11;
    let use_l3_bsearch = b_step == 1
        && tprev >= 2
        && matches!(tie_mode, TieMode::ExactFromParity | TieMode::Zero | TieMode::ExternalParity(_))
        && (lehmer_force_l3() || stock_predict_peak.max(stock_pl_peak) > cap_s10);
    if use_l3_bsearch {
        let (acc_w, chunk_c) = l3b_streaming_plan(b.live as usize, q0_bits, cap_s10);
        step0_streaming_bsearch_pl_chunked(
            b, r_sl, y_base, q_sl, p_reg, tprev, ti, q0_bits, acc_w, chunk_c,
            sign_lane, tie_mode, c0, h, dirty_l,
        )
    } else {
        let s0_ok = b.alloc();
        step0_predict_and_advance_pl(
            b, r_sl, y_base, y_ovf_ext, q_sl, p_reg, l_pad_ext,
            tprev, ti, w0_eff, q0_bits, s0_ok, sign_lane, tie_mode, c0, h, dirty_l,
        );
        s0_ok
    }
}

/// Read-only Sub-step 1.1 prediction for `h_col_pl`:
/// Outputs `(a_col, c_col, m_par_col, a_pl_col, b_pl_col)` using `(D0, U1, dw)` top-slice Lehmer!
/// Frees ALL internal `S1.1` scratch before returning.
pub fn substep11_predict_only_pl(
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
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
) -> (Vec<QubitId>, Vec<QubitId>) {
    let a_len = r_reg.len();
    let b_len = tprev.max(1);
    let guard = 2usize;
    let use_signed = w >= 21;
    let bias = (w + guard) / 4 + 1;
    let lzt_max = (if tprev < 64 {
        22usize
    } else if tprev < 92 || lehmer_q_cap() >= 730 {
        19usize
    } else {
        17usize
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
    let y_ovf_n = if y_ovf_ext.is_none() { b_step } else { 0 };
    let fused_qh_body = ((w + guard) + 7 * b_step + y_ovf_n + m_lim + 2 * e_fib + 5 + pf_min_qh)
        .max((w + guard) + 2 * b_step + 11);
    let fused_qt_body = ((w + guard) + 8 * b_step + y_ovf_n + m_lim + e_fib + 5 + pf_min_qt)
        .max((w + guard) + 2 * b_step + 11);
    let p1_body = 4 * b_step + y_ovf_n + m_lim + 6;
    let p2_body = 2 * b_step + if b_step == 2 && m_lim == 3 {
        (w + guard) + 12
    } else {
        (w + guard) + 5 * b_step + m_lim + e_fib + 1 + pf_min_qt
    };
    let twopass_peak = 11usize.max(p1_body).max(p2_body);

    let live0 = b.live as usize;
    let direct_uv = (w + lzt_max + guard) + (w + guard);
    let sep_uv = w + (w + guard);
    let sep_v_ok = (live0 + w + (w + lzt_max + guard) + 11) <= q_cap;
    let (use_fused, use_direct_v, use_q_hist) = if b_step >= 3 && (live0 + direct_uv + fused_qh_body) <= q_cap {
        (true, true, true)
    } else if b_step >= 3 && (live0 + direct_uv + fused_qt_body) <= q_cap {
        (true, true, false)
    } else if b_step >= 3 && sep_v_ok && (live0 + sep_uv + fused_qh_body) <= q_cap {
        (true, false, true)
    } else if b_step >= 3 && sep_v_ok && (live0 + sep_uv + fused_qt_body) <= q_cap {
        (true, false, false)
    } else if (live0 + direct_uv + twopass_peak) <= q_cap {
        (false, true, false)
    } else {
        (false, false, false)
    };

    let slim = super::lehmer_inv::sliced_prediction(q_cap, tprev, b_step, m_lim, w);
    if use_fused && !slim {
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

        let use_q_work = use_q_hist && (b.live as usize + b_step + 1) <= q_cap;
        let q_work = if use_q_work { b.alloc_n(b_step) } else { vec![] };
        let pf_min = if use_q_work { 1 } else if use_q_hist { pf_min_qh } else { pf_min_qt };
        let pf_extra = b.alloc_n(extra_pool(b, q_cap, 0, 256).max(pf_min));
        let mut pf_pool = pool.to_vec();
        pf_pool.extend_from_slice(&pf_extra);
        let base_pool = &pf_pool;

        b.begin();
        b.cx(step0_ok, d_p[0]);

        for s in 0..m_lim {
            let qs_w = fib_e_bits(b_step, s);
            let q_sl: &[QubitId] = if use_q_hist { &q_hist[s] } else { &q_tmp[..qs_w] };
            let q_cur: &[QubitId] = if use_q_work { &q_work[..qs_w] } else { q_sl };
            let mut free_pad: Vec<QubitId> = Vec::with_capacity(2 * e_fib + m_lim + b_step);
            if use_q_hist {
                for qh in &q_hist[s + 1..] { free_pad.extend_from_slice(qh); }
                if use_q_work {
                    free_pad.extend_from_slice(&q_work[qs_w..]);
                }
            } else {
                free_pad.extend_from_slice(&q_tmp[qs_w..]);
            }
            for future_e in &e_hist[s + 1..] {
                free_pad.extend_from_slice(future_e);
            }
            free_pad.extend_from_slice(&ok[s + 1..]);

            // Before `dw // v`, `e_hist[s]` (and `q_hist[s]` before cswap) is ALSO |0>!
            let mut u_pad: Vec<QubitId> = Vec::with_capacity(free_pad.len() + e_hist[s].len() + qs_w);
            u_pad.extend_from_slice(&free_pad);
            u_pad.extend_from_slice(&e_hist[s]);
            if use_q_work {
                u_pad.extend_from_slice(&q_hist[s]);
            }
            let mut u_pool = Vec::with_capacity(base_pool.len() + u_pad.len());
            u_pool.extend_from_slice(base_pool);
            u_pool.extend_from_slice(&u_pad);

            let mut undo_pad: Vec<QubitId> = Vec::with_capacity(free_pad.len() + e_hist[s].len());
            undo_pad.extend_from_slice(&free_pad);
            undo_pad.extend_from_slice(&e_hist[s]);
            let mut undo_pool = Vec::with_capacity(base_pool.len() + undo_pad.len());
            undo_pool.extend_from_slice(base_pool);
            undo_pool.extend_from_slice(&undo_pad);

            let mut after_pad: Vec<QubitId> = Vec::with_capacity(free_pad.len() + qs_w);
            after_pad.extend_from_slice(&free_pad);
            if use_q_work {
                after_pad.extend_from_slice(&q_work[..qs_w]);
            }
            let mut s_pool = Vec::with_capacity(base_pool.len() + after_pad.len());
            s_pool.extend_from_slice(base_pool);
            s_pool.extend_from_slice(&after_pad);

            let prev_ok = if s == 0 { step0_ok } else { ok[s - 1] };
            nz_probe_pool(b, v_reg, v_nz, None, &u_pool, p_reg);
            b.and_c(prev_ok, v_nz, g_run);

            div_rem_nr_with_pad(b, u_reg, v_reg, q_cur, Some(g_run), c0, h, base_pool, p_reg, &u_pad);
            add_prod_signed(b, &th_ext, th_cur, q_cur, false, c0, h, &u_pool, p_reg);

            ge_probe_pool(b, u_reg, v_reg, u_ge_v, None, c0, &u_pool, p_reg);
            nz_probe_pool(b, q_cur, tmp, None, &u_pool, p_reg);
            let mut ctrls = Vec::with_capacity(3 + th_ovf.len());
            ctrls.push(g_run);
            b.x(u_ge_v); ctrls.push(u_ge_v);
            ctrls.push(tmp);
            for &q in &th_ovf { b.x(q); ctrls.push(q); }
            mcx_pool(b, &ctrls, ok[s], &u_pool, p_reg);
            for &q in &th_ovf { b.x(q); }
            b.x(u_ge_v);
            nz_probe_pool(b, q_cur, tmp, None, &u_pool, p_reg);
            ge_probe_pool(b, u_reg, v_reg, u_ge_v, None, c0, &u_pool, p_reg);

            if use_q_work {
                cswap_regs(b, ok[s], q_cur, &q_hist[s]);
            }

            b.x(ok[s]);
            b.and_c(g_run, ok[s], g_undo);
            b.x(ok[s]);
            if use_q_work {
                add_prod_signed(b, &th_ext, th_cur, q_cur, true, c0, h, &undo_pool, p_reg);
                div_rem_nr_inv_zero_q_with_pad(b, u_reg, v_reg, q_cur, Some(g_undo), c0, h, base_pool, p_reg, &undo_pad);
            } else {
                if qs_w >= 3 && undo_pool.len() >= qs_w + 3 {
                    let gq = &undo_pool[..qs_w];
                    let p_sub = &undo_pool[qs_w..];
                    for i in 0..qs_w { b.and_c(g_undo, q_sl[i], gq[i]); }
                    add_prod_signed(b, &th_ext, th_cur, gq, true, c0, h, p_sub, p_reg);
                    for i in (0..qs_w).rev() { b.and_u(g_undo, q_sl[i], gq[i]); }
                } else {
                    for (k, &qk) in q_sl.iter().enumerate() {
                        if k < th_ext.len() {
                            let nm = th_cur.len().min(th_ext.len() - k);
                            b.and_c(g_undo, qk, tmp);
                            csub_fast(b, tmp, &th_ext[k..], &th_cur[..nm], th_ext.len(), c0, h, &undo_pool, p_reg);
                            b.and_u(g_undo, qk, tmp);
                        }
                    }
                }
                div_rem_nr_inv_with_pad(b, u_reg, v_reg, q_sl, Some(g_undo), c0, h, base_pool, p_reg, &undo_pad);
            }
            b.x(ok[s]);
            b.and_u(g_run, ok[s], g_undo);
            b.x(ok[s]);

            b.and_u(prev_ok, v_nz, g_run);
            nz_probe_pool(b, v_reg, v_nz, None, &s_pool, p_reg);

            // Payload step gated directly on ok[s] (ZERO Pass 2, ZERO rejected payload steps!)
            div_rem_nr_with_pad(b, dw_reg, v_reg, &e_hist[s], Some(ok[s]), c0, h, base_pool, p_reg, &after_pad);
            let eh = &e_hist[s];
            if s == 0 {
                for i in 0..eh.len() { b.cx(eh[i], b_pl[i]); }
            } else {
                add_prod_signed(b, &b_pl, &a_pl, q_sl, false, c0, h, &s_pool, p_reg);
                add_uncontrolled_tail(b, false, &b_pl[..eh.len()], eh, &b_pl[eh.len()..], c0, h, &s_pool, p_reg);
            }

            if use_q_hist {
                if s == 0 {
                    for i in 0..q_sl.len().min(b_step) { b.cx(q_sl[i], b_p[i]); }
                } else {
                    add_prod_signed(b, &b_p, &d_p, q_sl, false, c0, h, &s_pool, p_reg);
                }
            } else if s == 0 {
                cswap_regs(b, ok[0], &b_p, q_sl);
            } else if s == 1 {
                let mut d_ctrls = Vec::with_capacity(b_step);
                d_ctrls.push(ok[1]);
                for &q in &d_p[1..] { b.x(q); d_ctrls.push(q); }
                mcx_pool(b, &d_ctrls, tmp, &s_pool, p_reg);
                for &q in &d_p[1..] { b.x(q); }
                b.cx(tmp, b_p[0]);
                div_rem_nr_inv_zero_q_with_pad(b, &b_p, &d_p, q_sl, Some(ok[1]), c0, h, base_pool, p_reg, &after_pad);
                add_const_1_pool(b, &b_p, Some(tmp), false, &s_pool, p_reg);
                let mut d_ctrls2 = Vec::with_capacity(b_step);
                d_ctrls2.push(ok[1]);
                for &q in &d_p[1..] { b.x(q); d_ctrls2.push(q); }
                mcx_pool(b, &d_ctrls2, tmp, &s_pool, p_reg);
                for &q in &d_p[1..] { b.x(q); }
            } else {
                div_rem_nr_inv_zero_q_with_pad(b, &b_p, &d_p, q_sl, Some(ok[s]), c0, h, base_pool, p_reg, &after_pad);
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
        b.free_n(&q_work);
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
        return (a_pl_col, b_pl_col);
    }

    // Two-pass path (B == 2 decoded Pass 2 OR tight Q): still uses direct_v + shared prep when slack permits!
    let n = if slim && b_step == 2 && w == 25 { 26usize } else { 32usize };
    let (v_storage, u_ext) = if slim {
        let v_storage = b.alloc_n(n);
        super::lehmer_inv::next_slice(b, &v_storage, w, r_reg, &y_base[..tprev], q_reg, c0, h, p_reg, false);
        (v_storage, vec![])
    } else if use_direct_v {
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
    let v_reg: &[QubitId] = if slim { &v_storage[n - w..] } else if use_direct_v {
        &v_storage[guard + lzt_max..guard + lzt_max + w]
    } else {
        &v_storage
    };
    let u_reg = if slim { &r_reg[r_reg.len() - w..] } else {&u_ext[guard..]};

    // === PASS 1: Compute (a_col, c_col, m_par_col) with running (th_prev, th_cur) — ZERO dw/e_hist/a_pl/b_pl! ===
    if slim && b_step == 2 {
        let pad = b.alloc_n(2);
        let mut y = y_base.to_vec();
        y.extend_from_slice(&pad);
        super::lehmer_inv::predict_two(b, u_reg, v_reg, &y, q_reg, step0_ok, a_col, c_col, m_par_col, c0, h, p_reg);
        b.free_n(&pad);
    } else {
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
            let mut free_pad: Vec<QubitId> = Vec::with_capacity((b_step - qs_w) + m_lim);
            free_pad.extend_from_slice(&q_tmp[qs_w..]);
            free_pad.extend_from_slice(&ok[s + 1..]);
            let mut s_pool = Vec::with_capacity(base_p1_pool.len() + free_pad.len());
            s_pool.extend_from_slice(base_p1_pool);
            s_pool.extend_from_slice(&free_pad);
            let pool = &s_pool;
            let use_nr_s = pool.len() >= qs_w + 1;
            let prev_ok = if s == 0 { step0_ok } else { ok[s - 1] };
            nz_probe_pool(b, &v_reg, v_nz, None, pool, p_reg);
            b.and_c(prev_ok, v_nz, g_run);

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

            b.and_u(prev_ok, v_nz, g_run);
            nz_probe_pool(b, &v_reg, v_nz, None, pool, p_reg);

            if s == 0 {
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
        let dw_ext = if slim { vec![] } else {b.alloc_n(w + guard)};
        if !slim { dw_prep(b, &dw_ext, false); }
        let dw_reg = if slim { &d_base[d_base.len() - w..] } else {&dw_ext[guard..]};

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
        div_rem_nr(b, dw_reg, &v_reg, &e0, Some(ok0), c0, h, &p2_e0, &dirty_pl);

        // Compute v1 = u - q0 * v in u_reg (q0 = 1 if ok1 ^ q0_2, q0 = 2 if q0_2)
        b.cx(q0_2, ok1);
        csub_fast(b, ok1, &u_reg, &v_reg, w, c0, h, &p2_e0, &dirty_pl);
        b.cx(q0_2, ok1);
        csub_fast(b, q0_2, &u_reg[1..], &v_reg[..w - 1], w - 1, c0, h, &p2_e0, &dirty_pl);

        // Step 1: e1 = dw // v1 (gated on ok1; e2 is |0> so pool gets +1 clean wire -> >= 4!)
        let mut p2_e1 = pool.to_vec();
        p2_e1.push(e2);
        div_rem_nr(b, dw_reg, &u_reg, &e1, Some(ok1), c0, h, &p2_e1, &dirty_pl);

        // Step 2 (case 7 only, ok2 == 1): v2 = v - v1 in v_reg, e2 = [dw >= v2] (1-bit!)
        csub_fast(b, ok2, &v_reg, &u_reg, w, c0, h, pool, &dirty_pl);
        ge_probe_pool(b, dw_reg, &v_reg, e2, Some(ok2), c0, pool, &dirty_pl);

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

        if !slim { dw_prep(b, &dw_ext, true); }
        b.free_n(&dw_ext);
    } else {
        // The second pass can divide the live high D slice directly.
        // Exclude it from dirty workspace through the inverse playback.
        let dw_ext = if slim { vec![] } else { b.alloc_n(w + guard) };
        if !slim { dw_prep(b, &dw_ext, false); }
        let dw_reg = if slim { &d_base[d_base.len() - w..] } else { &dw_ext[guard..] };
        let p_reg = if slim { dirty_pl.as_slice() } else { p_reg };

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
            div_rem_nr_with_pad(b, &dw_reg, &v_reg, &e_hist[s], Some(ok[s]), c0, h, base_p2_pool, p_reg, &free_pad);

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

        if !slim { dw_prep(b, &dw_ext, true); }
        b.free_n(&dw_ext);
    }

    if slim {
        super::lehmer_inv::next_slice(b, &v_storage, w, r_reg, &y_base[..tprev], q_reg, c0, h, p_reg, true);
        b.free_n(&v_storage);
    } else if use_direct_v {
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
    let cap = lehmer_q_cap();
    let hist_sum: usize = (0..m_lim).map(|s| fib_e_bits(b_step, s)).sum();
    let mut s5_min_qh = 1usize;
    let mut s5_min_qt = 1usize;
    for s in 0..m_lim {
        let qs_w = fib_e_bits(b_step, s);
        let future_e: usize = (s + 1..m_lim).map(|k| fib_e_bits(b_step, k)).sum();
        let fut_ok = m_lim - 1 - s;
        s5_min_qh = s5_min_qh.max((qs_w + 1).saturating_sub(2 * future_e + fut_ok));
        s5_min_qt = s5_min_qt.max((qs_w + 1).saturating_sub((b_step - qs_w) + future_e + fut_ok));
    }
    let use_q_hist = (b.live as usize + 6 * b_step + m_lim + 2 * hist_sum + 3 + s5_min_qh) <= cap;

    let ra = b.alloc_n(b_step);
    let rb = b.alloc_n(b_step);
    let rc = b.alloc_n(b_step);
    let rd = b.alloc_n(b_step);
    let a_rec = b.alloc_n(b_step);
    let b_rec = b.alloc_n(b_step);
    let m_par_s5 = b.alloc();
    let s_cur_neg = b.alloc();
    let ok = b.alloc_n(m_lim);
    let q_hist: Vec<Vec<QubitId>> = if use_q_hist {
        (0..m_lim).map(|s| b.alloc_n(fib_e_bits(b_step, s))).collect()
    } else {
        vec![]
    };
    let q_tmp = if use_q_hist { vec![] } else { b.alloc_n(b_step) };
    let e_hist: Vec<Vec<QubitId>> = (0..m_lim).map(|s| b.alloc_n(fib_e_bits(b_step, s))).collect();
    let g_tmp = b.alloc(); // disjoint from q_ge (reused after s5_rec -> -1 Q!)
    let q_ge = g_tmp;
    let s5_min = if use_q_hist { s5_min_qh } else { s5_min_qt };
    let s5_extra = b.alloc_n(extra_pool(b, cap, 0, 256).max(s5_min));
    let mut s5_pool = pool.to_vec();
    s5_pool.extend_from_slice(&s5_extra);
    let base_s5_pool = &s5_pool;

    b.begin();
    // Convert (l_work, l_sign) to two's complement l_ext ONCE, maintain telescoped Z_s = M_k + t_k!
    neg_mod2k_pool(b, l_work, Some(l_sign), base_s5_pool, dirty_l);
    // s_cur_neg = 1 ^ sign_lane -> 0 iff k = jp - 1 has s_cur == +1, 1 iff -1!
    b.cx(sign_lane, s_cur_neg);
    b.x(s_cur_neg);
    neg_mod2k_pool(b, &l_ext, Some(s_cur_neg), base_s5_pool, dirty_l);
    // Telescoped offset: Z_0 = M_{jp-1} + t_{jp-1} (1.0 T/bit ONCE -> cuts >55% of w_prep adders!)
    add_uncontrolled_tail(b, false, &l_ext[..ti], y_reg, &l_ext[ti..], c0, h, base_s5_pool, dirty_l);
    // Init R = [[1, 0], [0, 1]]: ra = 1, rb = 0, rc = 0, rd = 1
    b.x(ra[0]);
    b.x(rd[0]);

    for s in 0..m_lim {
        let qs_w = fib_e_bits(b_step, s);
        let q_sl: &[QubitId] = if use_q_hist { &q_hist[s] } else { &q_tmp[..qs_w] };
        let mut free_pad: Vec<QubitId> = Vec::with_capacity(2 * hist_sum + m_lim);
        if use_q_hist {
            for qh in &q_hist[s + 1..] { free_pad.extend_from_slice(qh); }
        } else {
            free_pad.extend_from_slice(&q_tmp[qs_w..]);
        }
        for future_e in &e_hist[s + 1..] {
            free_pad.extend_from_slice(future_e);
        }
        free_pad.extend_from_slice(&ok[s + 1..]);

        let mut u_pad: Vec<QubitId> = Vec::with_capacity(free_pad.len() + e_hist[s].len());
        u_pad.extend_from_slice(&free_pad);
        u_pad.extend_from_slice(&e_hist[s]);
        let mut u_pool = Vec::with_capacity(base_s5_pool.len() + u_pad.len());
        u_pool.extend_from_slice(base_s5_pool);
        u_pool.extend_from_slice(&u_pad);

        let mut s_pool = Vec::with_capacity(base_s5_pool.len() + free_pad.len());
        s_pool.extend_from_slice(base_s5_pool);
        s_pool.extend_from_slice(&free_pad);
        let pool = &s_pool;
        // ok[s] = [y_reg >= Tprev]
        nz_probe_pool(b, &y_reg[tprev_cut..], ok[s], None, &u_pool, dirty_l);
        // q_reg = t_{k+1}, y_reg = t_k -> div_rem_nr sets q_reg = t_{k-1}, q_sl = q_k
        div_rem_nr_with_pad(b, q_reg, y_reg, q_sl, Some(ok[s]), c0, h, base_s5_pool, dirty_l, &u_pad);

        // UNGATED Telescoped W = Z_s - t_{k-1} - tie_bit (1.0 T/bit! Exact identity on ok[s]==0 since l_ext is unread after loop and s5_rec plays in reverse!)
        add_uncontrolled_tail(b, true, &l_ext[..ti], q_reg, &l_ext[ti..], c0, h, &u_pool, dirty_l);
        let apply_tie = |b: &mut B, sub: bool, tp: &[QubitId]| match tie_mode {
            TieMode::ExactFromParity => {
                b.x(s_cur_neg);
                add_const_1_pool(b, &l_ext, Some(s_cur_neg), sub, tp, dirty_l);
                b.x(s_cur_neg);
            }
            TieMode::Zero | TieMode::Step0LowProbeOnly | TieMode::Step0ExternalAndUncompute(_) => {}
            TieMode::ExternalParity(kp) => {
                add_const_1_pool(b, &l_ext, Some(kp), sub, tp, dirty_l);
            }
            TieMode::ExactFromLowProbe => {
                let kq = k_odd_q.unwrap();
                add_const_1_pool(b, &l_ext, Some(kq), sub, tp, dirty_l);
            }
        };
        apply_tie(b, true, &u_pool);

        // w_nonneg = ok[s] & !l_ext[msb]
        b.x(l_ext[ti + 2]);
        b.and_c(ok[s], l_ext[ti + 2], g_tmp);
        div_rem_nr_with_pad(b, &l_ext[..ti + 2], y_reg, &e_hist[s], Some(g_tmp), c0, h, base_s5_pool, dirty_l, &free_pad);
        b.and_u(ok[s], l_ext[ti + 2], g_tmp);
        b.x(l_ext[ti + 2]);

        // Advance Z_s -> Z_{s+1} = M_{k-1} + t_{k-1} (UNGATED 1.0 T/bit! SKIP entirely on final step s == m_lim - 1!)
        if s + 1 < m_lim {
            apply_tie(b, false, pool);
            add_uncontrolled_tail(b, true, &l_ext[..ti], y_reg, &l_ext[ti..], c0, h, pool, dirty_l);
            neg_mod2k_pool(b, &l_ext, None, pool, dirty_l);
        }

        // Accumulate A_rec += e_hist[s] * ra, B_rec += e_hist[s] * rc (s=0/1 exact zero-Toffoli fast paths!)
        if s == 0 {
            for i in 0..e_hist[0].len() { b.cx(e_hist[0][i], a_rec[i]); }
        } else if s == 1 {
            add_prod_signed(b, &a_rec, &ra, &e_hist[1], false, c0, h, pool, dirty_l);
            for i in 0..e_hist[1].len() { b.cx(e_hist[1][i], b_rec[i]); }
        } else {
            add_prod_signed(b, &a_rec, &ra, &e_hist[s], false, c0, h, pool, dirty_l);
            add_prod_signed(b, &b_rec, &rc, &e_hist[s], false, c0, h, pool, dirty_l);
        }

        // Swap (q_reg, y_reg) -> (t_k, t_{k-1})
        cswap_regs(b, ok[s], q_reg, y_reg);
        // Update R: rb += q_sl * ra, rd += q_sl * rc!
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
            div_rem_nr_inv_zero_q_with_pad(b, &rb, &ra, q_sl, Some(ok[s]), c0, h, base_s5_pool, dirty_l, &free_pad);
        }
        cswap_regs(b, ok[s], &ra, &rb);
        cswap_regs(b, ok[s], &rc, &rd);
        b.cx(ok[s], m_par_s5);
        b.cx(ok[s], s_cur_neg);
        if let Some(kq) = k_odd_q { b.cx(ok[s], kq); }
        if let TieMode::ExternalParity(kp) = tie_mode { b.cx(ok[s], kp); }
    }
    let s5_rec = b.end();
    b.play(&s5_rec, false);

    // Erase (a_col = rc, c_col = ra, c_p_col = rb, m_par_col = 1 ^ m_par_s5) gated on q_ge = [q_reg >= Tprev],
    // AND erase (a_pl_col = a_rec, b_pl_col = b_rec)!
    nz_probe_pool(b, &q_reg[tprev_cut..], q_ge, None, base_s5_pool, dirty_l);
    for i in 0..b_step {
        b.ccx(q_ge, rc[i], a_col[i]);
        b.ccx(q_ge, ra[i], c_col[i]);
        b.cx(a_rec[i], a_pl_col[i]);
        b.cx(b_rec[i], b_pl_col[i]);
    }
    if let Some(cp) = c_p_col {
        for i in 0..b_step {
            b.ccx(q_ge, rb[i], cp[i]);
        }
    }
    b.cx(q_ge, m_par_col);
    b.ccx(q_ge, m_par_s5, m_par_col);
    nz_probe_pool(b, &q_reg[tprev_cut..], q_ge, None, base_s5_pool, dirty_l);

    // Play s5_rec backwards -> restores (q_reg, y_reg, l_work, l_sign) and zeroes ALL Stage 5 scratch!
    b.play(&s5_rec, true);

    b.free_n(&s5_extra);
    b.free(g_tmp);
    for eh in e_hist.iter().rev() { b.free_n(eh); }
    b.free_n(&q_tmp);
    for qh in q_hist.iter().rev() { b.free_n(qh); }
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
    ring: &[QubitId],  // exact len 256!
    q_reg: &[QubitId], // len >= ti
    p_reg: &[QubitId], // exact len 258 (per sub685-super-v6 8086299)!
    cs: &ColSpec,
    sign_lane: QubitId,
    extra_par: Option<QubitId>,
    tie_mode: TieMode,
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

    // dirty_l: disjoint from l_work, l_sign, y_sl, q_sl, pool, c0, h (uses r_sl + d_base -> >= 256 wires!)
    let mut dirty_l: Vec<QubitId> = Vec::with_capacity(2 * a_len);
    dirty_l.extend_from_slice(&r_sl);
    dirty_l.extend_from_slice(d_base);

    let t0 = b.tof;
    // Allocate y_ovf BEFORE Step 1.0 at tprev == 0 (since t_1 = 1 lands in y_ovf[0]!);
    // under p_reg = 258, l_pad needs (b_step + 1) total: for B >= 2, ONLY the low (b_step - 1) bits survive Step 0
    // -> defer top 2 bits until AFTER S1.1 (-2 Q at S1.1 peak!). For B == 1, defer ALL 2 bits until Step 4!
    let mut y_ovf = if tprev == 0 { b.alloc_n(b_step) } else { vec![] };
    let mut l_pad = if b_step >= 2 { b.alloc_n(b_step - 1) } else { vec![] };

    // --- Stage 1.0: Step 0 on (r, t) + Step 0 (k = j) on (d, L) ---
    let w0 = if tprev >= 126 { 20usize } else if tprev >= 123 { 21usize } else if tprev >= 121 { 22usize } else if tprev >= 118 { 23usize } else if tprev >= 111 { 24usize } else if tprev >= 104 { 25usize } else if tprev >= 97 { 26usize } else if tprev >= 45 { 27usize } else { 28usize };
    let w0 = if lehmer_q_cap() >= 735 { w0.max(26) } else { w0 };
    let step0_ok = step0_stage10_dispatch_pl(
        b, &r_sl, &y_base,
        if tprev == 0 { Some(&y_ovf) } else { None },
        &q_sl, p_reg,
        if b_step >= 2 { Some(&l_pad) } else { None },
        tprev, ti, b_step, w0, q0_bits, sign_lane, tie_mode, c0, h, &dirty_l,
    );
    let t1 = b.tof; let p1 = b.peak;

    // === L4 ULTRA-LEAN B == 1 FAST PATH (deferred l_pad, freed step0_ok/y_ovf, adaptive w_mp/w_e, tapered emax!) ===
    if b_step == 1 && tprev >= 1 {
        super::lehmer_l4::b1_post_step0_pl(
            b, ring, q_reg, p_reg, &r_sl, &y_base, &q_sl, d_base,
            cs, sign_lane, extra_par, tie_mode, c0, h, step0_ok, &dirty_l,
        );
        if std::env::var("LEHMER_PROF").is_ok() {
            eprintln!("    [PL B=1 L4 PROF tprev={}->{}] S1.0={}T(pk={}) | TOTAL={}T(pk={})", tprev, ti, t1 - t0, p1, b.tof - t0, b.peak);
        }
        return;
    }

    // For B == 1 (tprev == 0 only), allocate l_pad(2) now; for B >= 2, defer remaining l_pad (top 2 bits!) AND y_ovf until AFTER S1.1 (-2 Q at S1.1 peak!)
    if b_step == 1 {
        l_pad = b.alloc_n(2);
    }

    // l_work for B == 1 only (rebuilt for B >= 2 after S1.1 allocates remaining l_pad!)
    let mut l_work: Vec<QubitId> = Vec::with_capacity(ti + 2);
    for k in 0..(tprev + 1) { l_work.push(p_reg[256 - k]); }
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
        // 1. Compute m_p = step0_ok & [y_sl + q_sl < 2^{ti}] & [bit 257 of r_sl * (2*q_sl + y_sl) == 0]
        {
            let sum_ovf = b.alloc();
            let sum_fits = b.alloc();
            let acc = b.alloc_n(40);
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
            top_prod_acc_signed_zero_out(b, &acc, &r_sl, &y_ext, 258 - 40, false, c0, h, &p_b1, p_reg);
            let b1_rec = b.end();

            b.play(&b1_rec, false);
            b.x(acc[39]);
            b.ccx(sum_fits, acc[39], m_p);
            b.x(acc[39]);
            b.play(&b1_rec, true);

            b.free_n(&p_b1);
            b.free_n(&acc);
            b.free(sum_fits);
            b.free(sum_ovf);
        }

        // 2. Compute e_bit = m_p & [d_j * t_j + r_j * t_{j+1} >= p] (Corollary 1c: exact 1-bit payload criterion without r_{j+1}!)
        let e_bit = b.alloc();
        {
            let w_e = 40usize; // 40-bit signed -> < 2^{-39} even under large q0!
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
            top_prod_acc_signed_zero_out(b, &u_ext, &y_sl, d_base, 256 - w_e, false, c0, h, &p_e, &dirty_e1);
            top_prod_acc_signed(b, &u_ext, &r_sl, &q_sl, 256 - w_e, false, c0, h, &p_e, &dirty_e2);
            let e_rec = b.end();

            b.play(&e_rec, false);
            b.ccx(m_p, u_ext[w_e], e_bit);
            b.play(&e_rec, true);

            b.free_n(&p_e);
            b.free_n(&u_ext);
        }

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

        // 3b. Direct t_j-preserving B=1 advance (credit: Lane B d4e1e07):
        //     q_sl <- t_{j+2} (y_sl stays t_j!), map_cp, then y_sl <- t_{j+1} = q_sl - y_sl!
        cadd_fast(b, m_p, &q_sl, &y_sl, ti, c0, h, &full_pool, p_reg);
        b.x(m_p); // m_par = !m_p (1 if m==1 -> r_{j+1}, 0 if m==2 -> r_{j+2}); c=&[] is literal 1!
        map_cp_fast_g(b, &z_ext, &q_sl, &y_sl, &[], m_p, step0_ok, emax, tail, &ez, tmp, g_and, c0, h, &full_pool, &map_dirty);
        b.x(m_p);
        neg_mod2k_pool(b, &y_sl, Some(m_p), &full_pool, p_reg);
        cadd_fast(b, m_p, &y_sl, &q_sl, ti, c0, h, &full_pool, p_reg);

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
            // Ungated w1_prep (exact identity when m_p == 0 since e_bit == 0 & g_and == 0!)
            neg_mod2k_pool(b, &l_work, Some(l_sign), &full_pool, &dirty_l);
            neg_mod2k_pool(b, &l_ext, Some(sign_lane), &full_pool, &dirty_l);

            // l_ext += 2 * y_sl - q_sl (= -t_j + t_{j+1} when m_p == 1)
            add_uncontrolled_tail(b, true, &l_ext[..ti], &q_sl, &l_ext[ti..], c0, h, &full_pool, &dirty_l);
            add_uncontrolled_tail(b, false, &l_ext[1..1 + ti], &y_sl, &l_ext[1 + ti..], c0, h, &full_pool, &dirty_l);
            match tie_mode {
                TieMode::ExactFromParity => {
                    b.x(sign_lane);
                    add_const_1_pool(b, &l_ext, Some(sign_lane), true, &full_pool, &dirty_l);
                    b.x(sign_lane);
                }
                TieMode::ExternalParity(kp) => {
                    b.x(kp);
                    add_const_1_pool(b, &l_ext, Some(kp), true, &full_pool, &dirty_l);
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
            ge_probe_pool(b, &l_ext[..ti + 2], &y_sl, e_bit, Some(g_and), c0, &full_pool, &dirty_l);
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

    // --- Stage 1.1: Read-only prediction of (a_col, c_col, m_par_col, A_col, B_col) ---
    let (a_pl_col, b_pl_col) = substep11_predict_only_pl(
        b, &r_sl, &y_base, if tprev == 0 { Some(&y_ovf) } else { None },
        &q_sl, d_base, p_reg,
        tprev, ti, b_step, w, m_lim, step0_ok,
        &a_col, &c_col, m_par_col, c0, h, &[],
    );
    let t2 = b.tof; let p2 = b.peak;

    // Allocate remaining top 2 bits of l_pad AFTER S1.1 peak; defer y_ovf (for tprev >= 1) until Step C (+B clean andc lanes in Step A & B)!
    {
        let l_pad_hi = b.alloc_n((b_step + 1) - l_pad.len());
        l_pad.extend_from_slice(&l_pad_hi);
        l_work.extend_from_slice(&l_pad_hi);
    }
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
    {
        let need_dd = (q0_bits + 4).max(36);
        let d_extra = if dirty_d.len() < need_dd { b.alloc_n(need_dd - dirty_d.len()) } else { vec![] };
        let mut dirty_d_s2 = dirty_d.clone();
        dirty_d_s2.extend_from_slice(&d_extra);
        let dirty_d = &dirty_d_s2;

        let ec_lim = b_step - 1;
        let mut d_mul_dirty: Vec<QubitId> = dirty_d.clone();
        d_mul_dirty.extend_from_slice(&r_sl);

        // Step A: q_sl <- c_col * t_{j+1} + c_p_out * t_j (= t_{jp} < 2^{ti}, exact NO-OP when step0_ok==0 or m==0!)
        // Uses lean c_p-only `compute_c_from_bd`; keeps c_p_out to Stage 5 whenever p_map is already andc-saturated!
        {
            let cap = lehmer_q_cap();
            let c_p_out = b.alloc_n(b_step);
            let ac_hist: usize = (0..m_lim).map(|s| fib_e_bits(b_step, s)).sum();
            let ac_res_qh = 5 * b_step + m_lim + ac_hist + 9;
            let ac_res = if (b.live as usize + ac_res_qh) <= cap { ac_res_qh } else { 7 * b_step + m_lim + 7 };
            let keep_cp = (b.live as usize + 7 * b_step + m_lim + 2 * ac_hist + 12) <= cap
                && extra_pool(b, cap, 2 * b_step + emax + 12, 256) >= ti + tail + b_step + 4;
            b.cx(step0_ok, m_par_col); // m_par_col temporarily holds m_par_p = m_par_col ^ step0_ok!
            {
                let p_ac = b.alloc_n(extra_pool(b, cap, ac_res, 64));
                compute_c_from_bd(b, &c_p_out, &a_col, &c_col, m_par_col, step0_ok, m_lim, c0, h, &p_ac, p_reg);
                b.free_n(&p_ac);
            }
            {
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
            if !keep_cp {
                let p_ac = b.alloc_n(extra_pool(b, cap, ac_res, 64));
                compute_c_from_bd(b, &c_p_out, &a_col, &c_col, m_par_col, step0_ok, m_lim, c0, h, &p_ac, p_reg);
                b.free_n(&p_ac);
                b.cx(step0_ok, m_par_col);
                b.free_n(&c_p_out);
            } else {
                b.cx(step0_ok, m_par_col);
                c_p_kept = c_p_out;
            }
        }

        let ez = b.alloc_n(5);
        let tmp = b.alloc();
        let g_and = b.alloc();

        // Update global parity
        b.cx(m_par_col, sign_lane);
        if let Some(ep) = extra_par { b.cx(m_par_col, ep); }
        if let TieMode::ExternalParity(kp) = tie_mode { b.cx(m_par_col, kp); }

        // Step B: Theorem 1 payload d transport + ONE direct map_cp_fast_g (q_sl = t_{jp}, y_short = t_j of len max(1, tprev)!)
        {
            let d_pad = b.alloc_n(b_step);
            let mut d_ext = Vec::with_capacity(a_len + b_step);
            d_ext.extend_from_slice(d_base);
            d_ext.extend_from_slice(&d_pad);

            // 1. Pre-transform d_ext <- c_col * d_j - A_col * r_j (while r_sl == r_j, BEFORE allocating z_pad!)
            {
                let p_d1 = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, 256));
                b.begin();
                v2_probe_pool(b, &c_col, &ez[..4], ec_lim, Some(step0_ok), tmp, &p_d1, &d_mul_dirty);
                let pc_d1 = b.end();
                b.play(&pc_d1, false);
                barrel_rot(b, &c_col, &ez[..4], true);
                barrel_rot(b, &d_ext, &ez[..4], false);
                mul_odd_small_exact(b, &d_ext, &c_col, None, g_and, c0, h, &p_d1, &d_mul_dirty);
                barrel_rot(b, &c_col, &ez[..4], false);
                b.play(&pc_d1, true);
                add_prod_signed(b, &d_ext, &r_sl, &a_pl_col, true, c0, h, &p_d1, &dirty_d);
                b.free_n(&p_d1);
            }

            // 2. ONE SINGLE map_cp_fast_g directly with (q_sl = t_{jp}, y_short = t_j) — ZERO y_ovf overhead!
            {
                let z_pad = b.alloc_n(emax);
                let mut z_ext = Vec::with_capacity(a_len + emax);
                z_ext.extend_from_slice(&r_sl);
                z_ext.extend_from_slice(&z_pad);
                let mut map_dirty: Vec<QubitId> = p_reg.to_vec();
                if map_dirty.len() < z_ext.len() + 2 && q_reg.len() > ti {
                    map_dirty.extend_from_slice(&q_reg[ti..]);
                }
                let p_map = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, 256));
                map_cp_fast_g(b, &z_ext, &q_sl, y_short, &c_col, m_par_col, step0_ok, emax, tail, &ez, tmp, g_and, c0, h, &p_map, &map_dirty);
                b.free_n(&p_map);
                b.free_n(&z_pad);
            }

            // 3. Post-transform d_ext <- (d_ext + (A_col * a_col - B_col * c_col) * r_{jp}) / c_col = d_{jp}!
            {
                let kw = b_step + 1;
                let k_reg = b.alloc_n(kw + 1);
                let k_sgn = k_reg[kw];
                let p_d2 = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, 256));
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
                let p_d3 = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, 256));
                b.begin();
                v2_probe_pool(b, &c_col, &ez[..4], ec_lim, Some(step0_ok), tmp, &p_d3, &d_mul_dirty);
                let pc_d3 = b.end();
                b.play(&pc_d3, false);
                barrel_rot(b, &c_col, &ez[..4], true);
                div_odd_small_exact(b, &d_ext, &c_col, None, g_and, c0, h, &p_d3, &d_mul_dirty);
                barrel_rot(b, &d_ext, &ez[..4], true);
                barrel_rot(b, &c_col, &ez[..4], false);
                b.play(&pc_d3, true);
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
            let p_c = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, 256));

            b.cx(step0_ok, m_par_col);
            neg_mod2k_pool(b, &y_ext, Some(m_par_col), &p_c, p_reg);
            b.cx(step0_ok, m_par_col);

            add_prod_signed(b, &y_ext, &q_sl, &a_col, false, c0, h, &p_c, p_reg);

            b.begin();
            v2_probe_pool(b, &c_col, &ez[..4], ec_lim, Some(step0_ok), tmp, &p_c, &d_mul_dirty);
            let pc_c = b.end();
            b.play(&pc_c, false);
            barrel_rot(b, &c_col, &ez[..4], true);
            div_odd_small_exact(b, &y_ext, &c_col, None, g_and, c0, h, &p_c, p_reg);
            barrel_rot(b, &y_ext, &ez[..4], true);
            barrel_rot(b, &c_col, &ez[..4], false);
            b.play(&pc_c, true);

            b.free_n(&p_c);
            b.free_n(&y_pad);
        }

        // Step D: Update L_j -> L_{jp-1}: L += s_{jp-1} * (A_col * t_{jp-1} - B_col * t_{jp})
        {
            let mut l_ext: Vec<QubitId> = Vec::with_capacity(ti + 3);
            l_ext.extend_from_slice(&l_work);
            l_ext.push(l_sign);
            let p_l = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, 256));

            b.begin();
            neg_mod2k_pool(b, &l_work, Some(l_sign), &p_l, &dirty_l);
            b.x(sign_lane);
            neg_mod2k_pool(b, &l_ext, Some(sign_lane), &p_l, &dirty_l);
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
    let t3 = b.tof; let p3 = b.peak;

    // Uncompute step0_ok = [c_col != 0] before Stage 5 erases c_col!
    {
        let p_nz = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, b_step));
        nz_probe_pool(b, &c_col, step0_ok, None, &p_nz, p_reg);
        b.free_n(&p_nz);
    }
    b.free(step0_ok);

    // --- Stage 5: Exact reverse Euclid + L-only unwind erases (a_col, c_col, [c_p_kept], m_par_col, A_col, B_col) ---
    stage5_reverse_euclid_uncompute_pl(
        b, &q_sl, &y_sl, &l_work, l_sign, sign_lane,
        tprev, ti, b_step, m_lim, &a_col, &c_col,
        if c_p_kept.is_empty() { None } else { Some(&c_p_kept) },
        m_par_col, &a_pl_col, &b_pl_col,
        tie_mode, c0, h, &[], &dirty_l,
    );
    let t4 = b.tof; let p4 = b.peak;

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
    // Under p_reg = 258 (per sub685-super-v6 8086299): for B == 2, single cswap_bit on q_sl[ti - 1] (ZERO clz_probe!);
    // for B >= 3, thresholds are strictly `1..=n_move`, so `clz` only needs `lzt_max = n_move`!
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

/// Exact midpoint involution `SWITCH_pl` at `t_j < 2^{128} <= t_{j+1}` with known `s_y_in = (N - 2) & 1`:
///   - Entry: `ring[0..128] = r_j`, `ring[255..128] = t_{j-1}`, `q_reg[0..128] = t_j`,
///            `p_reg[0..259]` holds `(d_{j-1}, L_{j-1})`, `sign_lane = (j - 1) & 1`.
///   - Exit:  `ring[0..128] = ry[ky]`, `ring[255..128] = ty[ky-1]`, `q_reg[0..128] = ty[ky]`,
/// L2 Zero-Alloc In-Place Midpoint `delta` Probe (L2 on dvvord 1f9783a7 + collaborating-fleet exact-v5):
///   Computes `b_sw ^= [y_sl * r_sl + (q_sl << 128) >= 2^{256}] == [p - y_sl * r_sl < q_sl << 128]`
///   directly in-place on `acc = [q_sl[128 - w_l2 .. 128], sgn]` via `exact-v5` `top_prod_acc_signed(..., false)`!
///   Allocates ONLY 1 clean qubit (`sgn`), eliminating `u_ck[33]` and `ge_probe` (`-32 Q` peak:
///   `SW_PL` s1 `682 -> 650 Q`, s4 `702 -> 670 Q`; `SW_256` s4 `679 -> 647 Q`!).
///   At `w_l2 = 40`: truncation error <= 40 < 2^6 => 34-bit effective precision (`16x` tighter than stock `w_ck=30`),
///   borrowing `<= w_l2 + 1` wires from `dirty` (100% disjoint from `q_sl, y_sl, r_sl, b_sw, c0, h, pool`).
pub fn bsw_inplace_probe(
    b: &mut B,
    q_sl: &[QubitId],
    y_sl: &[QubitId],
    r_sl: &[QubitId],
    b_sw: QubitId,
    w_l2: usize,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    assert!(w_l2 >= 16 && w_l2 <= 128, "bsw_inplace_probe w_l2={w_l2} out of [16, 128]");
    assert_eq!(q_sl.len(), 128);
    assert_eq!(y_sl.len(), 128);
    assert_eq!(r_sl.len(), 128);
    // All rows including the correction have a nonempty tail, so
    // top_prod_acc_signed never uses h as an AND carry.
    let loan = b.live as usize >= lehmer_q_cap();
    let sgn = if loan { h } else { b.alloc() };
    let mut acc = Vec::with_capacity(w_l2 + 1);
    acc.extend_from_slice(&q_sl[128 - w_l2..128]);
    acc.push(sgn);
    b.begin();
    top_prod_acc_signed(b, &acc, y_sl, r_sl, 256 - w_l2, false, c0, h, pool, dirty);
    let u_rec = b.end();
    b.play(&u_rec, false);
    b.cx(sgn, b_sw);
    b.play(&u_rec, true);
    if !loan { b.free(sgn); }
}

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
    switch_midpoint_pl_c0(b, ring, q_reg, p_reg, sign_lane, s_y_in, m_bit_out, None, q0_bits, emax, tail);
}

/// Cap-aware `SWITCH_pl` wrapper with optional external clean `|0>` `c0_ext` qubit (reusing `m_bit_out`
/// during `T1`/`T4`, credited to solver `dvvord` row `26a81281` -> `-1 Q` across every `SW_PL` substep!).
pub fn switch_midpoint_pl_c0(
    b: &mut B,
    ring: &[QubitId],  // len 256
    q_reg: &[QubitId], // len 128
    p_reg: &[QubitId], // len 259
    sign_lane: QubitId,
    s_y_in: Option<QubitId>,
    m_bit_out: Option<QubitId>,
    c0_ext: Option<QubitId>,
    q0_bits: usize,
    emax: usize,
    tail: usize,
) {
    let cap = lehmer_q_cap();
    let chunk_c = default_sw_chunk();
    // Under p_reg = 258 + L5-C (zero-lzt mcx_pool, tmp==g_and, y_hi=q0 via ez[0]):
    //   Step 3.2 peak = base + y_hi_len + chunk_c + ez(4 if <=15 else 5) + 1(g_and)
    //   base = 647 (c0_ext = m_bit_out) or 648 (own c0).
    let base = if c0_ext.is_some() { 647usize } else { 648usize };
    let budget_s32 = cap.saturating_sub(base + chunk_c + 1); // y_hi + ez <= budget_s32
    let max_yhi = if budget_s32 >= 21 {
        budget_s32 - 5 // ez = 5 (emax >= 16)
    } else if budget_s32 >= 19 {
        15 // ez = 4 (emax <= 15) -> 15 + 4 = 19!
    } else {
        budget_s32.saturating_sub(4).max(2)
    };
    let max_q0 = max_yhi.min(cap.saturating_sub(base + 5)).max(2); // Step 2b: base + q0 + 5 <= cap
    let default_q0 = q0_bits.min(if cap == 664 { 17 } else if cap == 665 { 18 } else if (666..=673).contains(&cap) { 19 } else { max_q0 });
    let default_yhi = if cap == 664 { 18 } else if (665..=673).contains(&cap) { 19 } else { (default_q0 + 2).min(max_yhi).max(default_q0) };
    let default_em = emax.min(default_yhi);
    let q0 = env_usize_min("LEHMER_SW_Q0", 2).unwrap_or(default_q0);
    let em = env_usize_min("LEHMER_SW_EMAX", 2).unwrap_or(default_em);
    let yhi = env_usize_min("LEHMER_SW_YHI", q0)
        .unwrap_or_else(|| default_yhi.max(q0).max(em).min(max_yhi.max(q0)))
        .max(q0);
    let sw = SwitchSpec {
        q0_bits: q0,
        y_hi_len: yhi,
        emax: em.min(yhi).min(31),
        chunk_c,
        w_ck: default_sw_wck(),
        guard_ck: 0,
        tail,
    };
    switch_midpoint_pl_l1_c0(b, ring, q_reg, p_reg, sign_lane, s_y_in, m_bit_out, c0_ext, sw);
}

/// L1-upgraded midpoint involution `SWITCH_pl` (L1+L2 on dvvord 1f9783a7 & 26a81281 + collaborating-fleet exact-v5 & sub720):
///   - Step 2: Zero-alloc `div_rem_inplace` + `div_rem_inv_inplace` morphing `d_hi[q0+1]` -> `l_sw_pad[q0+2]` (ZERO separate `e_j`!).
///   - Step 3.1/3.2: Combined `y_hi[y_hi_len]` + `map_cp_fast_one_g` + chunked `chunk_c`-bit Step 3.2 using `div_rem_inplace` (`-16..-19 Q`).
///   - Step 5: Zero-alloc `div_rem_inplace` + `div_rem_inv_inplace` on `l_sw` (ZERO `e_plus1`, disjoint `dirty = y_sl` fixing stock `dirty_l` aliasing!).
///   - Step 6: Zero-alloc `div_rem_inplace` + `div_rem_inv_inplace` morphing `l_sw_pad[q0+2]` -> `e_ky` -> `d_hi` (ZERO separate `e_ky` or `d_hi`!).
pub fn switch_midpoint_pl_l1(
    b: &mut B,
    ring: &[QubitId],  // len 256
    q_reg: &[QubitId], // len 128
    p_reg: &[QubitId], // len 259
    sign_lane: QubitId,
    s_y_in: Option<QubitId>,
    m_bit_out: Option<QubitId>,
    sw: SwitchSpec,
) {
    switch_midpoint_pl_l1_c0(b, ring, q_reg, p_reg, sign_lane, s_y_in, m_bit_out, None, sw);
}

/// L1+L2+L2b midpoint involution `SWITCH_pl` with optional external clean `|0>` `c0_ext` qubit
/// (credited to solver `dvvord` row `26a81281`: reuses `m_bit_out` as `c0` in `T1`/`T4` where `m_bit_out == |0>`!).
pub fn switch_midpoint_pl_l1_c0(
    b: &mut B,
    ring: &[QubitId],  // len 256
    q_reg: &[QubitId], // len 128
    p_reg: &[QubitId], // len 259
    sign_lane: QubitId,
    s_y_in: Option<QubitId>,
    m_bit_out: Option<QubitId>,
    c0_ext: Option<QubitId>,
    sw: SwitchSpec,
) {
    let (q0_bits, y_hi_len, emax, chunk_c, w_ck, guard_ck, _tail) =
        (sw.q0_bits, sw.y_hi_len, sw.emax, sw.chunk_c.max(1), sw.w_ck, sw.guard_ck, sw.tail);
    assert!(q0_bits >= 2, "switch_midpoint_pl_l1_c0 requires q0_bits >= 2");
    assert!(y_hi_len >= q0_bits, "switch_midpoint_pl_l1_c0 requires y_hi_len >= q0_bits");
    assert_eq!(ring.len(), 256);
    assert_eq!(q_reg.len(), 128);
    assert_eq!(p_reg.len(), 258);
    if let (Some(mb), Some(ce)) = (m_bit_out, c0_ext) {
        assert_ne!(mb, ce, "switch_midpoint_pl_l1_c0: c0_ext cannot alias m_bit_out");
    }
    let r_sl: Vec<QubitId> = ring[0..128].to_vec();
    let y_sl: Vec<QubitId> = (0..128).map(|k| ring[255 - k]).collect();
    let q_sl: Vec<QubitId> = q_reg[0..128].to_vec();
    let l_sign = p_reg[257];

    let c0_owned = if c0_ext.is_none() { Some(b.alloc()) } else { None };
    let c0 = c0_ext.unwrap_or_else(|| c0_owned.unwrap());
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

    // 1. L2 in-place b_sw = delta = [y_sl * r_sl + (q_sl << 128) >= 2^{256}] (1 sgn qubit ONLY, -32 Q!)
    {
        let p_sw = b.alloc_n(extra_pool(b, cap, 1, 256));
        bsw_inplace_probe(b, &q_sl, &y_sl, &r_sl, b_sw, w_ck + guard_ck, c0, h, &p_sw, p_reg);
        b.free_n(&p_sw);
    }
    let pk1 = if audit { b.reset_local_peak() } else { 0 };

    if let Some(mb) = m_bit_out {
        b.cx(sign_lane, mb);
        b.cx(b_sw, mb);
    }

    // 2. If b_sw == 0 (delta == 0): L1 IN-PLACE Step 0 payload k = j -> (d_j, L_j),
    //    morphing d_hi[q0+1] -> e_j -> l_sw_pad[q0+2] (ZERO separate e_j register!), then tuck into p_reg[127-m]!
    let (pk2a, pk2b);
    // At Q664 and Q665 the physical extension is 17 and 18 bits,
    // respectively. Store one more quotient bit in place.
    let packed = (664..=665).contains(&cap) && q0_bits == cap - 647 && y_hi_len == q0_bits;
    let extra = usize::from(packed);
    {
        b.x(b_sw); // b_sw == 1 now means delta == 0!

        let q0_bits = q0_bits + extra;
        // 2a. Extract d_hi[0..q0_bits] from p_reg[128..128+q0_bits] controlled on b_sw & [clz(q_sl) >= k]
        //     L5-C1 (zero-lzt mcx_pool fallback per sub685-super-v6 8086299): saves -10 Q when tight!
        // h holds the first upper dividend bit until the last division
        // step clears it. All quotient slots start at zero if disabled.
        let mut d_hi_full = vec![h];
        d_hi_full.extend(b.alloc_n(q0_bits - 1));
        prefix_exchange(b,b_sw,&q_sl,0,&d_hi_full,&p_reg[128..],&dirty_l);
        // Allocate the top division wire after the exchange.
        if !packed { d_hi_full.push(b.alloc()); }
        {
            let p_sw = b.alloc_n(extra_pool(b, cap, 0, 256));
            let mut d_full: Vec<QubitId> = Vec::with_capacity(128 + q0_bits + 1);
            d_full.extend_from_slice(&p_reg[0..128]);
            d_full.extend_from_slice(&d_hi_full);
            if packed {
                for k in (0..q0_bits).rev() {
                    super::lehmer_inv::pack_step(b, &d_full[k..], &r_sl, b_sw, dirty_d[0], None);
                }
                // The first extraction freed p_reg[128] on the active branch.
                cswap_bit(b, b_sw, h, p_reg[128]);
            } else {
                super::lehmer_inv::strip_switch(b, &d_full, &r_sl, 0, q0_bits, b_sw, c0, h, &p_sw, &dirty_d);
            }
            b.free_n(&p_sw);
        }
        pk2a = if audit { b.reset_local_peak() } else { 0 };

        // 2b. Update L_{j-1} -> L_j AND consume e_j IN-PLACE, reusing the quotient slots for l_sw_pad.
        // At entry |L| < t_j < 2^128. W0 = +/- L + t_j - t_prev - bit
        // fits 129 magnitude bits and one sign bit. After consuming e_j
        // keep the original dividend wires above bit 128 in numeric order.
        let l_base: Vec<QubitId> = (0..129 - extra).map(|k| p_reg[256 - k]).collect();
        let mut l_base_ext = l_base.clone();
        l_base_ext.push(l_sign);
        if packed { d_hi_full[0] = p_reg[128]; }
        let l_sw_pad = d_hi_full[1 - extra..].to_vec();

        let mut l_sw: Vec<QubitId> = Vec::with_capacity(129 + q0_bits);
        l_sw.extend_from_slice(&l_base);
        l_sw.extend_from_slice(&l_sw_pad);
        let mut l_sw_ext: Vec<QubitId> = Vec::with_capacity(130 + q0_bits);
        l_sw_ext.extend_from_slice(&l_sw);
        l_sw_ext.push(l_sign);

        {
            let g_tmp = h;
            let e_nz = h;
            let p_sw = b.alloc_n(extra_pool(b, cap, 0, 256));

            // W0 lies between -tj and tj. Packed mode uses 128 magnitude bits plus sign.
            b.and_c(b_sw, l_sign, g_tmp);
            neg_mod2k_pool(b, &l_base, Some(g_tmp), &p_sw, &dirty_l);
            b.and_u(b_sw, l_sign, g_tmp);
            b.and_c(b_sw, sign_lane, g_tmp);
            neg_mod2k_pool(b, &l_base_ext, Some(g_tmp), &p_sw, &dirty_l);
            b.and_u(b_sw, sign_lane, g_tmp);
            csub_fast(b, b_sw, &l_base_ext, &y_sl, 131, c0, h, &p_sw, &dirty_l);
            cadd_fast(b, b_sw, &l_base_ext, &q_sl, 131, c0, h, &p_sw, &dirty_l);
            b.x(sign_lane);
            b.and_c(b_sw, sign_lane, g_tmp);
            add_const_1_pool(b, &l_base_ext, Some(g_tmp), true, &p_sw, &dirty_l);
            b.and_u(b_sw, sign_lane, g_tmp);
            b.x(sign_lane);

            // Compute e_nz = [e_j != 0] (always 0 when b_sw == 0; when e_nz == 1, 0 <= W0 < tj < 2^128!)
            nz_probe_pool(b, &l_sw_pad, e_nz, None, &p_sw, &dirty_l);

            // When e_nz is set W0 < t_j, so bit 128 is already
            // zero. Inactive quotient bits are zero by construction.
            b.begin();
            if packed {
                for k in (0..q0_bits).rev() {
                    super::lehmer_inv::pack_step(b, &l_sw[k..], &q_sl, e_nz, dirty_l[0], Some(c0));
                }
            } else {
                super::lehmer_inv::strip_switch(b, &l_sw, &q_sl, 0, q0_bits, e_nz, c0, h, &p_sw, &dirty_l);
            }
            let consume = b.end();
            b.play(&consume, true);
            b.x(e_nz);
            b.and_c(b_sw, e_nz, c0);
            for &q in &l_sw_pad { b.ccx(c0, l_sign, q); }
            b.and_u(b_sw, e_nz, c0);
            b.x(e_nz);
            super::lehmer_inv::clear_positive(b, &l_sw, &q_sl, l_sign, b_sw, e_nz, c0, &dirty_l);

            // Reverse w0_prep on full l_sw_ext -> canonical signed-magnitude (l_base, l_sw_pad, l_sign) = L_j!
            b.begin();
            b.and_c(b_sw, l_sign, g_tmp);
            neg_mod2k_pool(b, &l_sw, Some(g_tmp), &p_sw, &dirty_l);
            b.and_u(b_sw, l_sign, g_tmp);
            b.and_c(b_sw, sign_lane, g_tmp);
            neg_mod2k_pool(b, &l_sw_ext, Some(g_tmp), &p_sw, &dirty_l);
            b.and_u(b_sw, sign_lane, g_tmp);
            csub_fast(b, b_sw, &l_sw_ext, &y_sl, l_sw_ext.len(), c0, h, &p_sw, &dirty_l);
            cadd_fast(b, b_sw, &l_sw_ext, &q_sl, l_sw_ext.len(), c0, h, &p_sw, &dirty_l);
            b.x(sign_lane);
            b.and_c(b_sw, sign_lane, g_tmp);
            add_const_1_pool(b, &l_sw_ext, Some(g_tmp), true, &p_sw, &dirty_l);
            b.and_u(b_sw, sign_lane, g_tmp);
            b.x(sign_lane);
            let w0_full_rec = b.end();
            b.play(&w0_full_rec, true);

            b.free_n(&p_sw);
        }

        // Tuck l_sw_pad[m] (0 <= m < q0_bits) into p_reg[127 - m] controlled on b_sw (delta==0) & [lzr >= m + 1]!
        // L5-C1: zero-lzt mcx_pool fallback saves -10 Q when tight!
        let l_sw_pad = &l_sw_pad[extra..];
        let q0_bits = q0_bits - extra;
        let top:Vec<_>=p_reg[..128].iter().rev().take(q0_bits).copied().collect();
        prefix_exchange(b,b_sw,&r_sl,1,&l_sw_pad[..q0_bits],&top,&dirty_d);

        b.x(b_sw); // restore b_sw == delta!
        b.free_n(&l_sw_pad);
    }
    pk2b = if audit { b.reset_local_peak() } else { 0 };

    // 3. Midpoint SWITCH on (r_sl, y_sl, q_sl) using COMBINED y_hi + L1 CHUNKED c-bit Step 3.2!
    let (pk31, pk32, pk33);
    {
        let y_hi = b.alloc_n(y_hi_len);
        let q0_bits = q0_bits + extra;
        let emax_eff = emax.min(y_hi_len).min(31);

        // 3.1 y_ext <- r_{j-1} = (p - t_{j-1} * r_j) / t_j (ungated map_cp_fast_one_g: 0 one_act, 0 g_and!)
        {
            let p_sw = b.alloc_n(extra_pool(b, cap, 0, 256));
            let mut y_ext = Vec::with_capacity(128 + y_hi_len);
            y_ext.extend_from_slice(&y_sl);
            y_ext.extend_from_slice(&y_hi);
            if packed { y_ext.push(h); }
            let marker = if packed { c0 } else { h };
            super::lehmer_inv::marker_map(b, &y_ext, &r_sl, &q_sl, None, b_sw, emax_eff, marker, c0, c0, h, &p_sw, p_reg);
            b.free_n(&p_sw);

        }
        b.cx(b_sw, sign_lane);
        pk31 = if audit { b.reset_local_peak() } else { 0 };

        // 3.2 If b_sw == 0 (delta == 0): L1+L5-C2 CHUNKED c-bit Step 3.2!
        {
            if !packed && (666..=672).contains(&cap) && env_usize_min("LEHMER_SW_CHUNK", 1).is_none() && q0_bits == 19 && y_hi_len == 19 {
                let mut word = y_sl.clone();
                word.extend_from_slice(&y_hi);
                let pool = b.alloc_n(extra_pool(b,cap,0,32));
                let mut all = vec![c0,h];
                all.extend_from_slice(&pool);
                let n = usize::from(cap >= 669).min(all.len()-1);
                b.x(b_sw);
                super::lehmer_inv::switch_digits(b,&word,&r_sl,&q_sl,b_sw,emax_eff,&all[n..],&all[..n],p_reg);
                cswap_regs(b,b_sw,&r_sl,&q_sl);
                b.x(b_sw);
                b.free_n(&pool);
            } else {
                // h serves as the delimiter during the map and the extra top
                // bit during prefix stripping. Select the measured chunk length.
                // With no room for a chunk, use h for its one bit and
                // c0 first for the folded map, then for the top strip bit.
                let folded = packed || b.live as usize >= cap;
                let room = cap.saturating_sub(b.live as usize).max(1);
                let wanted = if (664..=673).contains(&cap) && q0_bits == 19 && y_hi_len == 19 {
                    env_usize_min("LEHMER_SW_CHUNK", 1).unwrap_or([1, 1, 1, 1, 2, 3, 4, 5, 5, 7][cap - 664])
                } else { chunk_c + 1 };
                let c_eff = if packed { 1 } else { wanted.min(room).min(q0_bits) };
                let q_ch = if folded { vec![h] } else { b.alloc_n(c_eff) };
                let g_and = h;
                let p_sw = b.alloc_n(extra_pool(b, cap, 0, 256));

                let has_y_top = y_hi_len > q0_bits;
                let mut y_div = Vec::with_capacity(128 + q0_bits + 1);
                y_div.extend_from_slice(&y_sl);
                y_div.extend_from_slice(&y_hi[..q0_bits - extra]);
                y_div.push(if folded { c0 } else if has_y_top { y_hi[q0_bits] } else { h });
                let y_extra: &[QubitId] = if has_y_top { &y_hi[q0_bits + 1..] } else { &[] };

                let mut y_ext = Vec::with_capacity(128 + y_hi_len);
                y_ext.extend_from_slice(&y_sl);
                y_ext.extend_from_slice(&y_hi);

                let mut rpool = Vec::with_capacity(1 + y_extra.len() + p_sw.len());
                rpool.push(g_and);
                rpool.extend_from_slice(y_extra);
                rpool.extend_from_slice(&p_sw);

                let mut sub_pool = Vec::with_capacity(y_extra.len() + p_sw.len());
                sub_pool.extend_from_slice(y_extra);
                sub_pool.extend_from_slice(&p_sw);

                b.x(b_sw); // b_sw == 1 means delta == 0!
                // Build MSB-to-LSB chunk list covering 0..q0_bits
                let mut chunks: Vec<(usize, usize)> = Vec::new();
                let mut rem = q0_bits;
                while rem > 0 {
                    let cw = rem.min(c_eff);
                    let sh = rem - cw;
                    chunks.push((sh, cw));
                    rem -= cw;
                }

                b.begin();
                if packed {
                    // During the map h holds the quotient and c0 is the top
                    // dividend bit. Only dirty helpers are available here.
                    super::lehmer_inv::borrowed_map(b, &y_div, &q_sl, &r_sl, b_sw, emax_eff, p_reg);
                } else {
                    super::lehmer_inv::marker_map(b, &y_ext, &q_sl, &r_sl, Some(b_sw), b_sw, emax_eff, if folded { c0 } else { h }, c0, c0, h, &p_sw, p_reg);
                }
                let mcp_rec = b.end();

                for &(sh, cw) in &chunks {
                    let q_sl_ch = &q_ch[..cw];
                    let y_ch_sl = &y_div[sh..128 + sh + cw];
                    // (a) Extract cw-bit chunk q_ch from y_div[sh..128+sh+cw] by r_sl (y_div < r_sl * 2^{sh+cw})
                    if packed && sh == q0_bits - 1 {
                        super::lehmer_inv::folded_step(b, y_ch_sl, &r_sl, h, b_sw, p_reg[0], true);
                    } else if folded {
                        super::lehmer_inv::quotient_sub(b, y_ch_sl, &r_sl, h, Some(b_sw), None, c0, h, &[], p_reg);
                    } else {
                        div_rem_fixed(b, y_ch_sl, &r_sl, q_sl_ch, Some(b_sw), c0, h, &rpool, p_reg);
                    }

                    // (b) Map r_cur -> t_cur = (p - r_cur * t_j) / r_j in y_ext
                    b.play(&mcp_rec, false);

                    // (c) Strip higher chunks in-place via div_rem_inplace (ZERO extra wires, nt=1!)
                    let hi_bits = q0_bits - (sh + cw);
                    let strip_rec = if hi_bits > 0 {
                        b.begin();
                        if folded {
                            for k in (sh + cw..q0_bits).rev() {
                                if packed {
                                    super::lehmer_inv::pack_step(b, &y_div[k..], &q_sl, b_sw, p_reg[0], None);
                                } else {
                                    super::lehmer_inv::folded_step(b, &y_div[k..], &q_sl, y_div[k + 129], b_sw, p_reg[0], true);
                                }
                            }
                        } else {
                            super::lehmer_inv::strip_switch(b, &y_div, &q_sl, sh + cw, hi_bits, b_sw, c0, h, &sub_pool, p_reg);
                        }
                        let r = b.end();
                        b.play(&r, false);
                        Some(r)
                    } else {
                        None
                    };

                    // (d) Subtract q_ch * (t_j << sh) -> leaves (t_{j-1} >> sh) < t_j in y_ch_sl, then erase q_ch!
                    // After stripping, the first bit above the remainder is zero.
                    if folded {
                        super::lehmer_inv::folded_step(b, y_ch_sl, &q_sl, h, b_sw, p_reg[0], false);
                    } else {
                        let tmp_top = y_div[128 + sh + cw];
                        let restore_pool = [tmp_top];
                        for (k, &qk) in q_sl_ch.iter().enumerate() {
                            let nm = q_sl.len().min(y_ch_sl.len() - k);
                            csub_fast(b, qk, &y_ch_sl[k..], &q_sl[..nm], y_ch_sl.len() - k, c0, tmp_top, &sub_pool, p_reg);
                        }
                        div_rem_inv(b, y_ch_sl, &q_sl, q_sl_ch, Some(b_sw), c0, tmp_top, &restore_pool, p_reg);
                    }

                    // (e) Restore higher chunks & unmap t_cur -> r_cur!
                    if let Some(ref r) = strip_rec {
                        b.play(r, true);
                    }
                    b.play(&mcp_rec, true);
                }

                cswap_regs(b, b_sw, &r_sl, &q_sl);
                b.x(b_sw);

                b.free_n(&p_sw);
                if !folded { b.free_n(&q_ch); }
            }
        }
        b.free_n(&y_hi);
        pk32 = if audit { b.reset_local_peak() } else { 0 };

        // 3.3 If b_sw == 1 (delta == 1): q_sl -> t_{j-1}, permute (r_j, r_{j-1}, t_{j-1}) -> (t_{j-1}, r_j, r_{j-1})!
        {
            let q_v2 = b.alloc_n(emax_eff);
            let p_sw = b.alloc_n(extra_pool(b, cap, 0, 256));
            let mut q_ext = Vec::with_capacity(128 + emax_eff);
            q_ext.extend_from_slice(&q_sl);
            q_ext.extend_from_slice(&q_v2);
            super::lehmer_inv::marker_map(b, &q_ext, &y_sl, &r_sl, Some(b_sw), b_sw, emax_eff, h, c0, c0, h, &p_sw, p_reg);
            b.free_n(&p_sw);
            b.free_n(&q_v2);

            cswap_regs(b, b_sw, &r_sl, &q_sl);
            cswap_regs(b, b_sw, &y_sl, &q_sl);
        }
        pk33 = if audit { b.reset_local_peak() } else { 0 };
    }

    // 3.5 Recover the payload extension using the leading zeros of q_sl.
    //     Defer the top dividend bit until after Step 4.
    let mut l_sw_pad = b.alloc_n(q0_bits);
    {
        b.x(b_sw); // b_sw == 1 means delta == 0!
        let top:Vec<_>=p_reg[..128].iter().rev().take(q0_bits).copied().collect();
        prefix_exchange(b,b_sw,&q_sl,1,&l_sw_pad[..q0_bits],&top,&dirty_d);
        b.x(b_sw);
    }
    let pk35 = if audit { b.reset_local_peak() } else { 0 };

    // 4. L2 in-place uncompute b_sw = [y_sl * r_sl + (q_sl << 128) >= 2^{256}] (1 sgn qubit ONLY -> 670 Q, -32 Q!)
    {
        let p_sw = b.alloc_n(extra_pool(b, cap, 1, 256));
        bsw_inplace_probe(b, &q_sl, &y_sl, &r_sl, b_sw, w_ck + guard_ck, c0, h, &p_sw, p_reg);
        b.free_n(&p_sw);
    }
    b.free(b_sw);
    let pk4 = if audit { b.reset_local_peak() } else { 0 };

    // Allocate the top zero wire of l_sw_pad NOW (len = q0_bits + 1, p_reg = 258)
    l_sw_pad.extend(b.alloc_n(1));

    // 5. UNIFIED 1-LINE SWITCH_pl PAYLOAD SWAP — L1 IN-PLACE (ZERO e_plus1 register, disjoint dirty = &y_sl!)
    let l_base: Vec<QubitId> = (0..129).map(|k| p_reg[256 - k]).collect();
    let l_sw_len = 129 + q0_bits + 1;
    let mut l_sw: Vec<QubitId> = Vec::with_capacity(l_sw_len);
    l_sw.extend_from_slice(&l_base);
    l_sw.extend_from_slice(&l_sw_pad);
    let mut l_sw_ext: Vec<QubitId> = Vec::with_capacity(l_sw_len + 1);
    l_sw_ext.extend_from_slice(&l_sw);
    l_sw_ext.push(l_sign);

    // 5a. Compute d0_pos = s_mid * L_old + ry[ky] >= 0 in l_sw_ext (l_sign returns |0>!; disjoint dirty = &dirty_d!)
    {
        let p_sw = b.alloc_n(extra_pool(b, cap, 0, 256));
        neg_mod2k_pool(b, &l_sw, Some(l_sign), &p_sw, &dirty_d);
        neg_mod2k_pool(b, &l_sw_ext, Some(sign_lane), &p_sw, &dirty_d);
        add_uncontrolled_tail(b, false, &l_sw_ext[..128], &r_sl, &l_sw_ext[128..], c0, h, &p_sw, &dirty_d);
        b.free_n(&p_sw);
    }

    // 5b-5d. L1 IN-PLACE divide d0_pos by ry[ky] -> e_plus1 in l_sw[129..130+q0_bits] (ZERO e_plus1 alloc!),
    //        swap p_reg[0..128] <-> l_sw[0..128], then div_rem_inv_inplace by ty[ky] (disjoint dirty = &y_sl!)
    {
        let p_sw = b.alloc_n(extra_pool(b, cap, 0, 256));
        div_rem_inplace(b, &l_sw, &r_sl, 0, q0_bits + 1, None, None, c0, h, &p_sw, &y_sl);
        for k in 0..128 {
            b.swap(p_reg[k], l_sw[k]);
        }
        div_rem_inv_inplace(b, &l_sw, &q_sl, 0, q0_bits + 1, None, None, c0, h, &p_sw, &y_sl);
        b.free_n(&p_sw);
    }

    // 5e. L_rel = L_pos - ty[ky], multiply by s_ky -> canonical signed-magnitude L_sw!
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

    // 6. L1 IN-PLACE UNWIND step k = ky (p_reg = 258; ZERO separate e_ky, ZERO separate d_hi!)
    let (pk6a, pk6b);
    {
        let l_base = &l_base[..129 - extra];
        let mut l_base_ext = l_base.to_vec();
        l_base_ext.push(l_sign);
        let q0_bits = q0_bits + extra;

        // 6a. w_prep_full -> div_rem_inplace(l_sw, q_sl, q0_bits, Some(!l_sign)) -> morph l_sw_pad -> e_ky -> w_prep_base^dag!
        {
            let g_and = h;
            let p_sw = b.alloc_n(extra_pool(b, cap, 0, 256));

            // Forward w_prep on full l_sw_ext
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

            // Divide l_sw by q_sl in-place when l_sign == 0 (pos == 1):
            //   l_base[0..128] = W0 < q_sl, l_base[128] = |0>, l_sw_pad[0..q0_bits] = e_ky[0..q0_bits],
            //   l_sw_pad[q0_bits] = |0>.
            b.x(l_sign);
            if packed {
                for k in (0..q0_bits).rev() {
                    super::lehmer_inv::pack_step(b, &l_sw[k..], &q_sl, l_sign, dirty_l[0], Some(c0));
                }
            } else {
                div_rem_inplace(b, &l_sw, &q_sl, 0, q0_bits, Some(l_sign), Some(g_and), c0, h, &p_sw, &dirty_l);
            }

            b.x(l_sign);

            // Clear the entire sign extension when the offset is negative.
            for &q in &l_sw[129 - extra..] { b.cx(l_sign, q); }

            // Reverse on the same base and sign as Step 2b.
            b.begin();
            neg_mod2k_pool(b, &l_base, Some(l_sign), &p_sw, &dirty_l);
            if s_y_in.is_some() {
                neg_mod2k_pool(b, &l_base_ext, Some(sign_lane), &p_sw, &dirty_l);
            }
            add_uncontrolled_tail(b, true, &l_base_ext[..128], &y_sl, &l_base_ext[128..], c0, h, &p_sw, &dirty_l);
            add_uncontrolled_tail(b, false, &l_base_ext[..128], &q_sl, &l_base_ext[128..], c0, h, &p_sw, &dirty_l);
            if s_y_in.is_some() {
                b.x(sign_lane);
                add_const_1_pool(b, &l_base_ext, Some(sign_lane), true, &p_sw, &dirty_l);
                b.x(sign_lane);
            }
            let w_base_rec = b.end();
            b.play(&w_base_rec, true);

            b.free_n(&p_sw);
        }
        pk6a = if audit { b.reset_local_peak() } else { 0 };

        // 6b. Reuse remaining q0_bits + 1 wires of l_sw_pad as [d_hi_0 (|0>), e_ky[0..q0_bits]]:
        //     div_rem_inv_inplace adds e_ky * r_sl into [p_reg[0..128], d_hi_0, e_ky], leaving
        //     d_hi_vec[0..q0_bits] = high bits of d_{ky-1} and e_ky[q0_bits-1] = |0>!
        let d_hi_vec = if packed {
            let mut d_hi_vec = vec![h];
            b.swap(h, p_reg[128]);
            d_hi_vec.extend_from_slice(&l_sw_pad[..q0_bits - 1]);
            b.free(l_sw_pad[q0_bits - 1]);
            let mut d_full = p_reg[..128].to_vec();
            d_full.extend_from_slice(&d_hi_vec);
            b.x(c0);
            b.begin();
            for k in (0..q0_bits).rev() {
                super::lehmer_inv::pack_step(b, &d_full[k..], &r_sl, c0, dirty_d[0], None);
            }
            let mul = b.end();
            b.play(&mul, true);
            b.x(c0);
            d_hi_vec
        } else {
            let e_ky_vec = &l_sw_pad[..q0_bits];
            let d_hi_0 = l_sw_pad[q0_bits];
            let mut d_full: Vec<QubitId> = Vec::with_capacity(129 + q0_bits);
            d_full.extend_from_slice(&p_reg[0..128]);
            d_full.push(d_hi_0);
            d_full.extend_from_slice(e_ky_vec);
            {
                let p_sw = b.alloc_n(extra_pool(b, cap, 0, 256));
                div_rem_inv_inplace(b, &d_full, &r_sl, 0, q0_bits, None, None, c0, h, &p_sw, &dirty_d);
                b.free_n(&p_sw);
            }
            // Free the guaranteed-|0> top wire e_ky_vec[q0_bits - 1] BEFORE untuck (-1 Q peak!)
            b.free(e_ky_vec[q0_bits - 1]);
            let mut d_hi_vec: Vec<QubitId> = Vec::with_capacity(q0_bits);
            d_hi_vec.push(d_hi_0);
            d_hi_vec.extend_from_slice(&e_ky_vec[0..q0_bits - 1]);
            d_hi_vec
        };

        b.x(c0);
        prefix_exchange(b,c0,&q_sl,0,&d_hi_vec,&p_reg[128..],&dirty_l);
        b.x(c0);
        b.free_n(&d_hi_vec[extra..]);
        pk6b = if audit { b.reset_local_peak() } else { 0 };
    }

    if audit {
        eprintln!(
            "  [AUDIT SW_PL_L1 q0={} yhi={} emax={} c={} wck={}+{} c0ext={}] s1={} s2a={} s2b={} s3.1={} s3.2={} s3.3={} s3.5={} s4={} s5={} s6a={} s6b={}",
            q0_bits, y_hi_len, emax, chunk_c, w_ck, guard_ck, usize::from(c0_ext.is_some()),
            pk1, pk2a, pk2b, pk31, pk32, pk33, pk35, pk4, pk5, pk6a, pk6b
        );
    }

    b.free(h);
    if let Some(c) = c0_owned { b.free(c); }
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

    // 2. Midpoint SWITCH_pl (unknown s_y; m_bit_out stays |0> and is reused directly as c0 -> -1 Q! Credit: dvvord/26a81281)
    let last = sched.last().unwrap();
    switch_midpoint_pl_c0(b, ring, &q_reg, p_reg, sign_lane, None, None, Some(m_bit_out), 21, 20, last.tail);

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

    // Reverse of step 2: exact inverse of switch_midpoint_pl (m_bit_out is |0> now -> reused as c0! Credit: dvvord/26a81281)
    let last = sched.last().unwrap();
    b.begin();
    switch_midpoint_pl_c0(b, ring, &q_reg, p_reg, sign_lane, None, None, Some(m_bit_out), 21, 20, last.tail);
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
    dirty: &[QubitId], // len >= 259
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

    let w0 = if tprev >= 126 { 21usize } else if tprev >= 124 { 22usize } else if tprev >= 122 { 23usize } else if tprev >= 116 { 24usize } else if tprev >= 108 { 25usize } else if tprev >= 99 { 26usize } else if tprev >= 45 { 27usize } else { 28usize };
    let w0 = if lehmer_q_cap() >= 735 { w0.max(26) } else { w0 };
    let g0 = 2usize;
    let mut y_ovf = if tprev == 0 { b.alloc_n(b_step) } else { vec![] };
    let cap_s10 = lehmer_q_cap();
    let w0_min = lehmer_w0_min();
    let w0_fit = (cap_s10.saturating_sub(b.live as usize + 1 + q0_bits + 15) / 2).min(w0);
    let w0 = if b_step == 1 {
        if w0_min < w0 && w0_fit >= w0_min { w0_fit } else { w0 }
    } else {
        w0_fit.max(24).min(w0)
    };
    let stock_predict_peak = b.live as usize + 1 + q0_bits + 2 * (w0 + g0) + 11;
    let use_l3_bsearch = b_step == 1
        && tprev >= 2
        && (lehmer_force_l3() || stock_predict_peak > cap_s10);
    let step0_ok: QubitId;
    if super::lehmer_inv::sliced_prediction(cap_s10, tprev, b_step, m_lim, w)
        && b.live as usize + q0_bits + 22 + 2 * b_step <= cap_s10 {
        let pad = b.alloc_n(b_step - 1);
        let mut v = y_base.clone();
        v.extend_from_slice(&pad);
        step0_ok = step0_streaming_bsearch_advance_chunked(b, &r_sl, &v, &q_sl, q0_bits, 20 + b_step, q0_bits, c0, h, dirty);
        b.free_n(&pad);
    } else if use_l3_bsearch {
        let audit = lehmer_peak_audit();
        if audit { b.reset_local_peak(); }
        let (acc_w, chunk_c) = l3b_streaming_plan(b.live as usize, q0_bits, cap_s10);
        step0_ok = step0_streaming_bsearch_advance_chunked(
            b, &r_sl, &y_base, &q_sl, q0_bits, acc_w, chunk_c, c0, h, dirty,
        );
        if audit {
            let pk_bs = b.reset_local_peak();
            if pk_bs >= 675 {
                eprintln!("  [AUDIT L3b INV S1.0 t={}->{} q0={} acc={} c={}] bs={}", tprev, ti, q0_bits, acc_w, chunk_c, pk_bs);
            }
        }
    } else {
        step0_ok = b.alloc();
        let b_len = tprev.max(1);
        let q0 = b.alloc_n(q0_bits);
        if b_step == 1 && tprev >= 2 {
            for (k, &qk) in q0.iter().enumerate() {
                if k < r_sl.len() { b.cx(qk, r_sl[k]); }
            }
        }
        let fused_res = 2 * (w0 + g0) + 11;
        let use_fused = (b.live as usize + fused_res) <= lehmer_q_cap();
        let nr_res = if use_fused { 11usize } else { 9usize };
        let y_step0_ref: &[QubitId] = if tprev == 0 { &y_ovf } else { &q_sl[tprev..ti] };
        if use_fused {
            let p_q0 = b.alloc_n(extra_pool(b, lehmer_q_cap(), fused_res, 256));
            step0_predict_q0_fused(
                b, &r_sl, &y_base, y_step0_ref, &q_sl[..b_len], ti, w0, &q0, step0_ok, c0, h, &p_q0, dirty,
            );
            b.free_n(&p_q0);
            let y_loc = if tprev >= 1 { b.alloc_n(b_step) } else { vec![] };
            let y_ref: &[QubitId] = if tprev == 0 { &y_ovf } else { &y_loc };
            let mut y_full: Vec<QubitId> = Vec::with_capacity(ti);
            y_full.extend_from_slice(&y_base);
            y_full.extend_from_slice(y_ref);
            let p_adv = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, 256).max(1));
            div_rem_nr_inv_zero_q(b, &y_full, &q_sl[..b_len], &q0, Some(step0_ok), c0, h, &p_adv, dirty);
            cswap_regs(b, step0_ok, &y_full, &q_sl);
            b.free_n(&p_adv);
            b.free_n(&y_loc);
        } else {
            {
                let p_q0 = b.alloc_n(extra_pool(b, lehmer_q_cap(), nr_res + 2 * (w0 + g0), 256));
                step0_predict_q0(b, &r_sl, &y_base, &q_sl[..b_len], w0, &q0, None, false, c0, h, &p_q0, dirty);
                b.free_n(&p_q0);
            }
            {
                let p_ck = b.alloc_n(extra_pool(b, lehmer_q_cap(), 5, 256));
                check_t_next0_fits_inplace(b, &y_base, y_step0_ref, &q_sl[..b_len], &q0, ti, step0_ok, c0, h, &p_ck, dirty);
                b.free_n(&p_ck);
                let y_loc = if tprev >= 1 { b.alloc_n(b_step) } else { vec![] };
                let y_ref: &[QubitId] = if tprev == 0 { &y_ovf } else { &y_loc };
                let mut y_full: Vec<QubitId> = Vec::with_capacity(ti);
                y_full.extend_from_slice(&y_base);
                y_full.extend_from_slice(y_ref);
                let p_adv = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, 256).max(1));
                div_rem_nr_inv(b, &y_full, &q_sl[..b_len], &q0, Some(step0_ok), c0, h, &p_adv, dirty);
                cswap_regs(b, step0_ok, &y_full, &q_sl);
                b.free_n(&p_adv);
                b.free_n(&y_loc);
            }
            {
                let p_q0 = b.alloc_n(extra_pool(b, lehmer_q_cap(), nr_res + 2 * (w0 + g0), 256));
                b.x(step0_ok);
                step0_predict_q0(b, &r_sl, &y_base, &q_sl[..b_len], w0, &q0, Some(step0_ok), true, c0, h, &p_q0, dirty);
                b.x(step0_ok);
                b.free_n(&p_q0);
            }
        }
        if b_step == 1 && tprev >= 2 {
            for (k, &qk) in q0.iter().enumerate() {
                if k < r_sl.len() { b.cx(qk, r_sl[k]); }
            }
        }
        b.free_n(&q0);
    }
    // === L4 ULTRA-LEAN B == 1 FAST PATH FOR NO-PAYLOAD h_col_256 (freed step0_ok/y_ovf, adaptive w_mp, tapered emax!) ===
    if b_step == 1 && tprev >= 1 {
        super::lehmer_l4::b1_post_step0_256(
            b, ring, q_reg, &r_sl, &y_base, &q_sl,
            cs, sign_lane, c0, h, step0_ok, dirty,
        );
        return;
    }

    // === ULTRA-LEAN B == 1 FAST PATH FOR NO-PAYLOAD h_col_256 (1 single map_cp, ZERO Lehmer, ZERO Stage 5!) ===
    if b_step == 1 {
        if tprev >= 1 {
            y_ovf = b.alloc_n(1);
        }
        let mut y_sl: Vec<QubitId> = Vec::with_capacity(ti);
        y_sl.extend_from_slice(&y_base);
        y_sl.extend_from_slice(&y_ovf);
        let m_p = b.alloc();
        {
            let sum_ovf = b.alloc();
            let sum_fits = b.alloc();
            let acc = b.alloc_n(40);
            let p_b1 = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, 256));
            let mut y_ext = Vec::with_capacity(ti + 1);
            y_ext.extend_from_slice(&y_sl);
            y_ext.push(sum_ovf);

            b.begin();
            cadd_fast(b, step0_ok, &y_ext, &q_sl, ti + 1, c0, h, &p_b1, dirty);
            b.x(sum_ovf);
            b.and_c(step0_ok, sum_ovf, sum_fits);
            b.x(sum_ovf);
            cadd_fast(b, sum_fits, &y_ext, &q_sl, ti + 1, c0, h, &p_b1, dirty);
            top_prod_acc_signed_zero_out(b, &acc, &r_sl, &y_ext, 258 - 40, false, c0, h, &p_b1, dirty);
            let b1_rec = b.end();

            b.play(&b1_rec, false);
            b.x(acc[39]);
            b.ccx(sum_fits, acc[39], m_p);
            b.x(acc[39]);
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
            let full_pool = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, 256));
            let mut z_ext = Vec::with_capacity(a_len + emax);
            z_ext.extend_from_slice(&r_sl);
            z_ext.extend_from_slice(&z_pad);
            let mut map_dirty: Vec<QubitId> = dirty.to_vec();
            if map_dirty.len() < z_ext.len() + 2 && q_reg.len() > ti {
                map_dirty.extend_from_slice(&q_reg[ti..]);
            }

            // Direct t_j-preserving B=1 advance: q_sl <- t_{j+2} (y_sl stays t_j!), map_cp, then y_sl <- t_{j+1} = q_sl - y_sl!
            cadd_fast(b, m_p, &q_sl, &y_sl, ti, c0, h, &full_pool, dirty);
            b.x(m_p); // m_par = !m_p (1 if m==1, 0 if m==2); c=&[] is literal 1!
            map_cp_fast_g(b, &z_ext, &q_sl, &y_sl, &[], m_p, step0_ok, emax, tail, &ez, tmp, g_and, c0, h, &full_pool, &map_dirty);
            b.x(m_p);
            neg_mod2k_pool(b, &y_sl, Some(m_p), &full_pool, dirty);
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
        let y_ovf_s11 = if tprev >= 1 { b.alloc_n(b_step) } else { vec![] };
        let y_ovf_ref: &[QubitId] = if tprev == 0 { &y_ovf } else { &y_ovf_s11 };
        let mut y_s11: Vec<QubitId> = Vec::with_capacity(ti);
        y_s11.extend_from_slice(&y_base);
        y_s11.extend_from_slice(y_ovf_ref);
        substep11_predict_only_256(
            b, &r_sl, &y_s11, &q_sl, tprev, ti, b_step, w, m_lim,
            step0_ok, &a_col, &c_col, m_par_col, c0, h, &[], dirty,
        );
        b.free_n(&y_ovf_s11);
    }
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
            let c_p_out = b.alloc_n(b_step);
            let ac_hist: usize = (0..m_lim).map(|s| fib_e_bits(b_step, s)).sum();
            let ac_res_qh = 5 * b_step + m_lim + ac_hist + 9;
            let ac_res = if (b.live as usize + ac_res_qh) <= cap { ac_res_qh } else { 7 * b_step + m_lim + 7 };
            let keep_cp = (b.live as usize + 5 * b_step + m_lim + ac_hist + 10) <= cap
                && extra_pool(b, cap, b_step + emax + 12, 256) >= ti + tail + b_step + 4;
            b.cx(step0_ok, m_par_col);
            {
                let p_ac = b.alloc_n(extra_pool(b, cap, ac_res, 64));
                compute_c_from_bd(b, &c_p_out, &a_col, &c_col, m_par_col, step0_ok, m_lim, c0, h, &p_ac, dirty);
                b.free_n(&p_ac);
            }
            {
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
            if !keep_cp {
                let p_ac = b.alloc_n(extra_pool(b, cap, ac_res, 64));
                compute_c_from_bd(b, &c_p_out, &a_col, &c_col, m_par_col, step0_ok, m_lim, c0, h, &p_ac, dirty);
                b.free_n(&p_ac);
                b.cx(step0_ok, m_par_col);
                b.free_n(&c_p_out);
            } else {
                b.cx(step0_ok, m_par_col);
                c_p_kept = c_p_out;
            }
        }

        let ez = b.alloc_n(5);
        let tmp = b.alloc();
        let g_and = b.alloc();

        // Step B: ONE direct map_cp_fast_g with (q_sl = t_{jp}, y_short = t_j of len max(1, tprev)!)
        {
            let z_pad = b.alloc_n(emax);
            let mut z_ext = Vec::with_capacity(a_len + emax);
            z_ext.extend_from_slice(&r_sl);
            z_ext.extend_from_slice(&z_pad);
            let mut map_dirty: Vec<QubitId> = dirty.to_vec();
            if map_dirty.len() < z_ext.len() + 2 && q_reg.len() > ti {
                map_dirty.extend_from_slice(&q_reg[ti..]);
            }
            let p_map = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, 256));
            map_cp_fast_g(b, &z_ext, &q_sl, y_short, &c_col, m_par_col, step0_ok, emax, tail, &ez, tmp, g_and, c0, h, &p_map, &map_dirty);
            b.free_n(&p_map);
            b.free_n(&z_pad);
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
            let p_c = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, 256));

            b.cx(step0_ok, m_par_col);
            neg_mod2k_pool(b, &y_ext, Some(m_par_col), &p_c, dirty);
            b.cx(step0_ok, m_par_col);

            add_prod_signed(b, &y_ext, &q_sl, &a_col, false, c0, h, &p_c, dirty);

            b.begin();
            v2_probe_pool(b, &c_col, &ez[..4], ec_lim, Some(step0_ok), tmp, &p_c, dirty);
            let pc = b.end();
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

    {
        let p_nz = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, b_step));
        nz_probe_pool(b, &c_col, step0_ok, None, &p_nz, dirty);
        b.free_n(&p_nz);
    }
    b.free(step0_ok);
    {
        let cap = lehmer_q_cap();
        let s5_hist: usize = (0..m_lim).map(|s| fib_e_bits(b_step, s)).sum();
        let res_s5_qh = 4 * b_step + m_lim + s5_hist + 2;
        let res_s5 = if (b.live as usize + res_s5_qh + 2) <= cap { res_s5_qh } else { 5 * b_step + m_lim + 2 };
        let p_s5 = b.alloc_n(extra_pool(b, cap, res_s5, 256).max(2));
        stage5_reverse_euclid_uncompute_cp(
            b, &q_sl, &y_sl, tprev, b_step, m_lim, &a_col, &c_col,
            if c_p_kept.is_empty() { None } else { Some(&c_p_kept) },
            m_par_col, c0, h, &p_s5, dirty,
        );
        b.free_n(&p_s5);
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
    ring: &[QubitId],  // exact len 256
    q_reg: &[QubitId], // exact len 128
    q0_bits: usize,
    emax: usize,
    tail: usize,
    sign_lane: QubitId,
    m_bit_out: QubitId,
    dirty: &[QubitId],
) {
    let cap = lehmer_q_cap();
    let chunk_c = default_sw_chunk();
    // L5-A2 + L5-C2: m_bit_out reused as c0 (-1 Q, identical to L2b in SW_PL!) + tmp==g_and (-1 Q) + y_hi=q0 via ez[0]:
    //   base_256 = 643 + h(1) + b_sw(1) = 645 Q -> Step 3.2 peak = 645 + y_hi_len + chunk_c + ez(4/5) + 1(g_and).
    let base_256 = 645usize;
    let budget_s32 = cap.saturating_sub(base_256 + chunk_c + 1);
    let max_yhi = if budget_s32 >= 21 {
        budget_s32 - 5
    } else if budget_s32 >= 19 {
        15
    } else {
        budget_s32.saturating_sub(4).max(2)
    };
    let default_q0 = q0_bits.min(if cap == 664 { 18 } else if (665..=673).contains(&cap) { 19 } else { max_yhi });
    let default_yhi = if cap == 664 { 18 } else if (665..=673).contains(&cap) { 19 } else { (default_q0 + 2).min(max_yhi).max(default_q0) };
    let default_em = emax.min(default_yhi);
    let q0 = env_usize_min("LEHMER_SW_Q0", 2).unwrap_or(default_q0);
    let em = env_usize_min("LEHMER_SW_EMAX", 2).unwrap_or(default_em);
    let yhi = env_usize_min("LEHMER_SW_YHI", q0)
        .unwrap_or_else(|| default_yhi.max(q0).max(em).min(max_yhi.max(q0)))
        .max(q0);
    let sw = SwitchSpec {
        q0_bits: q0,
        y_hi_len: yhi,
        emax: em.min(yhi).min(31),
        chunk_c,
        w_ck: default_sw_wck(),
        guard_ck: 0,
        tail,
    };
    switch_midpoint_256_l1(b, ring, q_reg, sw, sign_lane, m_bit_out, dirty);
}

/// L1+L5-A2+L5-C2 midpoint SWITCH (no payload, `base = 643 Q`):
///   - Reuses idle `|0>` `m_bit_out` as `c0` (`-1 Q`, deferring `cx(sign_lane, m_bit_out)` to exit, credited to dvvord/26a81281).
///   - Uses h for both marker and top division pad at separate times.
pub fn switch_midpoint_256_l1(
    b: &mut B,
    ring: &[QubitId],  // exact len 256
    q_reg: &[QubitId], // exact len 128
    sw: SwitchSpec,
    sign_lane: QubitId,
    m_bit_out: QubitId,
    dirty: &[QubitId],
) {
    let (q0_bits, y_hi_len, emax, chunk_c, w_ck, guard_ck, _tail) =
        (sw.q0_bits, sw.y_hi_len, sw.emax, sw.chunk_c.max(1), sw.w_ck, sw.guard_ck, sw.tail);
    assert!(y_hi_len >= q0_bits, "switch_midpoint_256_l1 requires y_hi_len >= q0_bits");
    let r_sl: Vec<QubitId> = ring[0..128].to_vec();
    let y_sl: Vec<QubitId> = (0..128).map(|k| ring[255 - k]).collect();
    let q_sl: Vec<QubitId> = q_reg[0..128].to_vec();

    let c0 = m_bit_out; // L5-A2: m_bit_out is guaranteed |0> throughout SWITCH_256 until deferred cx at exit!
    let h = b.alloc();
    let b_sw = b.alloc();

    let cap = lehmer_q_cap();
    let audit = lehmer_peak_audit();
    if audit { b.reset_local_peak(); }

    let y_hi = b.alloc_n(y_hi_len);
    let emax_eff = emax.min(y_hi_len).min(31);
    let ez_w = if cap <= 665 { 0 } else { 1 };
    {
        let ez = b.alloc_n(ez_w);
        let tmp = b.alloc();
        let p_sw = b.alloc_n(extra_pool(b, cap, 0, 256));
        let mut y_ext = Vec::with_capacity(128 + y_hi_len);
        y_ext.extend_from_slice(&y_sl);
        y_ext.extend_from_slice(&y_hi);
        super::lehmer_inv::marker_map(b, &y_ext, &r_sl, &q_sl, None, b_sw, emax_eff, if ez_w == 0 { h } else { ez[0] }, tmp, c0, h, &p_sw, dirty);
        b.free_n(&p_sw);
        b.free(tmp);
        b.free_n(&ez);
    }
    let pk1 = if audit { b.reset_local_peak() } else { 0 };

    {
        let p_mcx = b.alloc_n(extra_pool(b, cap, 0, q0_bits));
        let mut ctrls = Vec::with_capacity(q0_bits);
        for &q in &y_hi[..q0_bits] { b.x(q); ctrls.push(q); }
        mcx_pool(b, &ctrls, b_sw, &p_mcx, dirty);
        for &q in &y_hi[..q0_bits] { b.x(q); }
        b.free_n(&p_mcx);
    }
    b.cx(b_sw, sign_lane);

    {
        if matches!(cap,665..=668 | 670 | 673) && env_usize_min("LEHMER_SW_CHUNK", 1).is_none() && q0_bits == 19 && y_hi_len == 19 {
            let mut word = y_sl.clone();
            word.extend_from_slice(&y_hi);
            let pool = b.alloc_n(extra_pool(b,cap,0,32));
            let mut all = vec![c0,h];
            all.extend_from_slice(&pool);
            let n = usize::from(cap >= 667).min(all.len()-1);
            b.x(b_sw);
            super::lehmer_inv::switch_digits(b,&word,&r_sl,&q_sl,b_sw,emax_eff,&all[n..],&all[..n],dirty);
            cswap_regs(b,b_sw,&r_sl,&q_sl);
            b.x(b_sw);
            b.free_n(&pool);
        } else {
            // h serves as the delimiter during the map and the extra top
            // bit during prefix stripping. Select the measured chunk length.
            let room = cap.saturating_sub(b.live as usize).max(1);
            let wanted = if (664..=673).contains(&cap) && q0_bits == 19 && y_hi_len == 19 {
                env_usize_min("LEHMER_SW_CHUNK", 1).unwrap_or([1, 1, 2, 3, 4, 5, 5, 7, 7, 7][cap - 664])
            } else { chunk_c + 1 };
            let c_eff = wanted.min(room).min(q0_bits);
            let q_ch = b.alloc_n(c_eff);
            let g_and = h;
            let p_sw = b.alloc_n(extra_pool(b, cap, 0, 256));

            let has_y_top = y_hi_len > q0_bits;
            let mut y_div = Vec::with_capacity(128 + q0_bits + 1);
            y_div.extend_from_slice(&y_sl);
            y_div.extend_from_slice(&y_hi[..q0_bits]);
            y_div.push(if has_y_top { y_hi[q0_bits] } else { h });
            let y_extra: &[QubitId] = if has_y_top { &y_hi[q0_bits + 1..] } else { &[] };

            let mut y_ext = Vec::with_capacity(128 + y_hi_len);
            y_ext.extend_from_slice(&y_sl);
            y_ext.extend_from_slice(&y_hi);

            let mut rpool = Vec::with_capacity(1 + y_extra.len() + p_sw.len());
            rpool.push(g_and);
            rpool.extend_from_slice(y_extra);
            rpool.extend_from_slice(&p_sw);

            let mut sub_pool = Vec::with_capacity(y_extra.len() + p_sw.len());
            sub_pool.extend_from_slice(y_extra);
            sub_pool.extend_from_slice(&p_sw);

            b.x(b_sw);
            let mut chunks: Vec<(usize, usize)> = Vec::new();
            let mut rem = q0_bits;
            while rem > 0 {
                let cw = rem.min(c_eff);
                let sh = rem - cw;
                chunks.push((sh, cw));
                rem -= cw;
            }

            b.begin();
            super::lehmer_inv::marker_map(b, &y_ext, &q_sl, &r_sl, Some(b_sw), b_sw, emax_eff, h, c0, c0, h, &p_sw, dirty);
            let mcp_rec = b.end();

            for &(sh, cw) in &chunks {
                let q_sl_ch = &q_ch[..cw];
                let y_ch_sl = &y_div[sh..128 + sh + cw];
                div_rem_fixed(b, y_ch_sl, &r_sl, q_sl_ch, Some(b_sw), c0, h, &rpool, dirty);

                b.play(&mcp_rec, false);

                let hi_bits = q0_bits - (sh + cw);
                let strip_rec = if hi_bits > 0 {
                    b.begin();
                    super::lehmer_inv::strip_switch(b, &y_div, &q_sl, sh + cw, hi_bits, b_sw, c0, h, &sub_pool, dirty);
                    let r = b.end();
                    b.play(&r, false);
                    Some(r)
                } else {
                    None
                };

                // After stripping, the first bit above the remainder is zero.
                let tmp_top = y_div[128 + sh + cw];
                let restore_pool = [tmp_top];
                for (k, &qk) in q_sl_ch.iter().enumerate() {
                    let nm = q_sl.len().min(y_ch_sl.len() - k);
                    csub_fast(b, qk, &y_ch_sl[k..], &q_sl[..nm], y_ch_sl.len() - k, c0, tmp_top, &sub_pool, dirty);
                }
                div_rem_inv(b, y_ch_sl, &q_sl, q_sl_ch, Some(b_sw), c0, tmp_top, &restore_pool, dirty);

                if let Some(ref r) = strip_rec {
                    b.play(r, true);
                }
                b.play(&mcp_rec, true);
            }

            cswap_regs(b, b_sw, &r_sl, &q_sl);
            b.x(b_sw);

            b.free_n(&p_sw);
            b.free_n(&q_ch);
        }
    }
    b.free_n(&y_hi);
    let pk2 = if audit { b.reset_local_peak() } else { 0 };

    {
        let ez = b.alloc_n(ez_w);
        let g_and = b.alloc();
        let q_v2 = b.alloc_n(emax_eff);
        let p_sw = b.alloc_n(extra_pool(b, cap, 0, 256));
        let mut q_ext = Vec::with_capacity(128 + emax_eff);
        q_ext.extend_from_slice(&q_sl);
        q_ext.extend_from_slice(&q_v2);
        super::lehmer_inv::marker_map(b, &q_ext, &y_sl, &r_sl, Some(b_sw), b_sw, emax_eff, if ez_w == 0 { h } else { ez[0] }, g_and, c0, h, &p_sw, dirty);
        b.free_n(&p_sw);
        b.free_n(&q_v2);
        b.free(g_and);
        b.free_n(&ez);
        cswap_regs(b, b_sw, &r_sl, &q_sl);
        cswap_regs(b, b_sw, &y_sl, &q_sl);
    }
    let pk3 = if audit { b.reset_local_peak() } else { 0 };

    {
        let p_sw = b.alloc_n(extra_pool(b, cap, 1, 256));
        bsw_inplace_probe(b, &q_sl, &y_sl, &r_sl, b_sw, w_ck + guard_ck, c0, h, &p_sw, dirty);
        b.free_n(&p_sw);
    }
    if audit {
        let pk4 = b.reset_local_peak();
        eprintln!(
            "  [AUDIT SW_256_L1 q0={} yhi={} emax={} c={} wck={}+{}] s1={} s2={} s3={} s4={}",
            q0_bits, y_hi_len, emax, chunk_c, w_ck, guard_ck, pk1, pk2, pk3, pk4
        );
    }

    b.free(b_sw);
    b.free(h);
    // Deferred m_bit_out write AFTER freeing h/b_sw (c0 == m_bit_out is now idle |0> -> sets m_bit_out = sign_lane)!
    b.cx(sign_lane, m_bit_out);
}

/// Ultra-low-qubit tapered payload schedule (`Q <= 715`, 54 cols!) with `B = 6 -> 5 -> 4 -> 3 -> 2 -> 1`,
/// hitting `ti = 16` cleanly for `ExactFromLowProbe`!
#[allow(unused_imports)]
pub use super::lehmer_l4::{inv_sched_q679, inv_sched_q682, pl_sched_q679, pl_sched_q682};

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

    // 3. T1 = F_pl(xr, dy) -> (inv_xr, (-1)^{m_bit + refl_x} * lambda, s_y, m_bit) (p_reg = 258: p_pad = 2!)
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

    // 5. T2 = F^{-1}(inv_xr) -> restores xr, uncomputes sign_lane and m_bit! (p_pad freed -> +2 Q!)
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

    // 8. T3 = F(xr') -> (inv_xr', s_y', m_bit') (p_pad freed -> +2 Q!)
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

        let sched = tapered_schedule_q725();
        let mut b = B::new();
        let (xq, yq) = point_add_lehmer(&mut b, &sched);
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
        // collaborating-fleet out/756 and out/764 exact schedules (plus B=6/7 probe)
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

    /// L1 Hard-Assert + Dual-Dirty-Passenger + Mutant Test for `div_rem_inplace` & `div_rem_inv_inplace`
    /// (L1 on dvvord 1f9783a7 + collaborating-fleet exact-v5).
    #[test]
    fn l1_div_rem_inplace_hard_assert_test() {
        let mut rng = Rng::new(2026121401);
        for &(gated, sh, k_bits) in &[(false, 0usize, 20usize), (true, 0, 20), (true, 8, 12)] {
            let dl = 128usize;
            let al = dl + sh + k_bits + 1;
            struct Case { a: N, d: N, g: u64, dirty1: N, dirty2: N }
            let mut cases = Vec::with_capacity(64);
            for s in 0..64 {
                let mut d = rng.below(dl);
                if d.is_zero() { d = N::from(1u64); }
                let q = rng.below(k_bits);
                let r_lo = rng.below(dl + sh) % (d << sh);
                let a = r_lo + ((q * d) << sh);
                let g = if gated { (s & 1) as u64 } else { 1 };
                let dirty1 = rng.below(128);
                let dirty2 = rng.below(128);
                cases.push(Case { a, d, g, dirty1, dirty2 });
            }

            // Build forward `div_rem_inplace` circuit (ZERO pool!)
            let mut b = B::new();
            let a_reg = b.alloc_n(al);
            let d_reg = b.alloc_n(dl);
            let dirty = b.alloc_n(128);
            let g_bit = if gated { Some(b.alloc()) } else { None };
            let base_live = b.live;
            let c0 = b.alloc();
            let h = b.alloc();
            let g_and = if gated { Some(b.alloc()) } else { None };
            div_rem_inplace(&mut b, &a_reg, &d_reg, sh, k_bits, g_bit, g_and, c0, h, &[], &dirty);
            if let Some(ga) = g_and { b.free(ga); }
            b.free(h);
            b.free(c0);
            b.flush_dependency();

            // Hard assert ZERO hidden carry allocation!
            let expected_peak = base_live + 2 + if gated { 1 } else { 0 };
            assert_eq!(
                b.peak, expected_peak,
                "div_rem_inplace (gated={gated}, sh={sh}, k={k_bits}) allocated hidden carries: peak={} exp={}",
                b.peak, expected_peak
            );
            assert_eq!(b.live, base_live);

            // Run with TWO independent random dirty contents and verify (a) dirty restored bit-for-bit,
            // (b) outputs & phase invariant to dirty content, (c) EVERY scratch qubit == 0!
            let mut prev_out: Option<Vec<(N, N)>> = None;
            for pass in 0..2 {
                let mut sim = run(&b.ops, b.peak as usize, &|w| {
                    for (s, c) in cases.iter().enumerate() {
                        put_n(w, &a_reg, s, &c.a);
                        put_n(w, &d_reg, s, &c.d);
                        put_n(w, &dirty, s, if pass == 0 { &c.dirty1 } else { &c.dirty2 });
                        if let Some(gb) = g_bit {
                            if c.g == 1 { w[gb.0 as usize] |= 1 << s; }
                        }
                    }
                });
                assert_eq!(sim.phase, 0, "div_rem_inplace pass={pass}: phase error {:016x}", sim.phase);
                // Hard assert EVERY scratch qubit >= base_live returned |0>!
                for q in (base_live as usize)..(b.peak as usize) {
                    assert_eq!(sim.q[q], 0, "div_rem_inplace scratch q{q} dirty: {:016x}", sim.q[q]);
                }
                let mut cur_out = Vec::with_capacity(64);
                for (s, c) in cases.iter().enumerate() {
                    let gd = get_n(&mut sim.q, &d_reg, s);
                    let gdirty = get_n(&mut sim.q, &dirty, s);
                    let exp_dirty = if pass == 0 { c.dirty1 } else { c.dirty2 };
                    assert_eq!(gd, c.d, "divisor modified shot {s}");
                    assert_eq!(gdirty, exp_dirty, "dirty wire corrupted pass={pass} shot {s}");
                    if c.g == 1 {
                        let grem = get_n(&mut sim.q, &a_reg[0..dl + sh], s);
                        let gzero = (sim.q[a_reg[dl + sh].0 as usize] >> s) & 1;
                        let gq = get_n(&mut sim.q, &a_reg[dl + sh + 1..dl + sh + 1 + k_bits], s);
                        let exp_q = c.a / (c.d << sh);
                        let exp_rem = c.a % (c.d << sh);
                        assert_eq!(gzero, 0, "separator bit not 0 shot {s}");
                        assert_eq!(grem, exp_rem, "rem mismatch shot {s}");
                        assert_eq!(gq, exp_q, "q mismatch shot {s}");
                        cur_out.push((grem, gq));
                    } else {
                        let ga = get_n(&mut sim.q, &a_reg, s);
                        assert_eq!(ga, c.a, "inactive shot {s} mutated!");
                        cur_out.push((ga, N::ZERO));
                    }
                }
                if let Some(ref p_out) = prev_out {
                    assert_eq!(&cur_out, p_out, "output depended on dirty passenger content!");
                }
                prev_out = Some(cur_out);
            }

            // Round-trip test: div_rem_inplace followed by div_rem_inv_inplace -> exact identity!
            let mut br = B::new();
            let a_r = br.alloc_n(al);
            let d_r = br.alloc_n(dl);
            let dirt_r = br.alloc_n(128);
            let g_r = if gated { Some(br.alloc()) } else { None };
            let c0_r = br.alloc();
            let h_r = br.alloc();
            let ga_r = if gated { Some(br.alloc()) } else { None };
            div_rem_inplace(&mut br, &a_r, &d_r, sh, k_bits, g_r, ga_r, c0_r, h_r, &[], &dirt_r);
            div_rem_inv_inplace(&mut br, &a_r, &d_r, sh, k_bits, g_r, ga_r, c0_r, h_r, &[], &dirt_r);
            if let Some(ga) = ga_r { br.free(ga); }
            br.free(h_r);
            br.free(c0_r);
            br.flush_dependency();
            let mut sim_r = run(&br.ops, br.peak as usize, &|w| {
                for (s, c) in cases.iter().enumerate() {
                    put_n(w, &a_r, s, &c.a);
                    put_n(w, &d_r, s, &c.d);
                    put_n(w, &dirt_r, s, &c.dirty1);
                    if let Some(gb) = g_r { if c.g == 1 { w[gb.0 as usize] |= 1 << s; } }
                }
            });
            assert_eq!(sim_r.phase, 0);
            for (s, c) in cases.iter().enumerate() {
                assert_eq!(get_n(&mut sim_r.q, &a_r, s), c.a);
                assert_eq!(get_n(&mut sim_r.q, &dirt_r, s), c.dirty1);
            }
            eprintln!(
                "PASS l1_div_rem_inplace (gated={gated}, sh={sh}, k={k_bits}): 64/64 x2-dirty EXACT, peak={} (0 hidden carries), round-trip OK!",
                b.peak
            );
        }

        // Mutant test: overflowing dividend (q = 2^k) MUST be caught by separator/quotient assert!
        let mut bm = B::new();
        let a_m = bm.alloc_n(128 + 4 + 1);
        let d_m = bm.alloc_n(128);
        let dirt_m = bm.alloc_n(128);
        let c0_m = bm.alloc();
        let h_m = bm.alloc();
        div_rem_inplace(&mut bm, &a_m, &d_m, 0, 4, None, None, c0_m, h_m, &[], &dirt_m);
        bm.free(h_m);
        bm.free(c0_m);
        bm.flush_dependency();
        let d_val = N::from(1000u64);
        let a_ovf = d_val * N::from(17u64) + N::from(7u64); // q = 17 >= 2^4 = 16!
        let mut sim_m = run(&bm.ops, bm.peak as usize, &|w| {
            put_n(w, &a_m, 0, &a_ovf);
            put_n(w, &d_m, 0, &d_val);
        });
        let got_rem = get_n(&mut sim_m.q, &a_m[0..128], 0);
        assert_ne!(got_rem, N::from(7u64), "MUTANT NOT CAUGHT: overflowing q=17 should corrupt rem!");
        eprintln!("PASS l1_div_rem_inplace MUTANT CAUGHT (ovf q=17 -> rem={got_rem} != 7)!");
    }

    /// L1 Hard-Assert + Dual-Dirty-Passenger + Mutant Test for `switch_midpoint_pl_l1` (base=646 Q)
    /// and `switch_midpoint_256_l1` (base=643 Q) under Design A (`q0=20, y_hi=22, emax=20, c=4`) + NO_POOL!
    #[test]
    fn l1_switch_midpoint_pl_and_256_hard_assert_test() {
        let pp = p();
        let mut rng = Rng::new(2026121407);
        let lim128 = N::from(1u64) << 128;

        struct SwCase {
            // Entry state (forward walk at t_j < 2^128 <= t_{j+1})
            rj: N, tm1: N, tj: N, sl_in: u64, sy_in: u64,
            // TWO independent random payloads dy1, dy2 on the SAME midpoint (tests p_reg dirty invariance!)
            dj: [N; 2], lj_abs: [N; 2], lj_neg: [bool; 2],
            // Expected exit state (dual walk y = x^{-1} mod p at ty[ky] < 2^128 <= ty[ky+1])
            ry_out: N, tym1_out: N, ty_out: N,
            dy_out: [N; 2], ly_abs_out: [N; 2], ly_neg_out: [bool; 2],
            sl_out_known_sy: u64, sl_out_unknown_sy: u64, mb_out: u64,
            delta: usize, q_bl: usize,
            dirty1: N, dirty2: N,
            ydirty1: N, ydirty2: N,
        }

        let mut cases = Vec::with_capacity(64);
        let mut n_d0 = 0usize;
        let mut n_d1 = 0usize;
        let mut n_hi_q = 0usize;
        while cases.len() < 64 {
            let mut xr = rng.below(256);
            if xr.is_zero() || xr >= pp { continue; }
            if xr > (pp >> 1) { xr = pp - xr; }
            let mut dy0 = rng.below(256);
            if dy0 >= pp { dy0 -= pp; }
            let mut dy1 = rng.below(256);
            if dy1 >= pp { dy1 -= pp; }
            let (r, t) = euclid_walk(xr, pp);
            let nn = r.len() - 1;
            let mut j = 1usize;
            while j + 1 < nn && t[j + 1] < lim128 { j += 1; }
            let delta = if r[j - 1] < lim128 { 1 } else { 0 };
            let qj = r[j - 1] / r[j];
            let q_bl = qj.bit_len();
            if q_bl > 20 { continue; }
            let v2_ok = if delta == 0 {
                r[j].trailing_zeros() <= 20
                    && t[j].trailing_zeros() <= 20
                    && r[j + 1].trailing_zeros() <= 20
                    && r[j - 1].bit_len() + t[j].trailing_zeros() <= 128 + 22
                    && t[j + 1].bit_len() + r[j].trailing_zeros() <= 128 + 22
            } else {
                r[j].trailing_zeros() <= 20
                    && t[j].trailing_zeros() <= 20
                    && r[j - 1].trailing_zeros() <= 20
                    && r[j - 1].bit_len() + t[j].trailing_zeros() <= 128 + 22
                    && t[j - 1].bit_len() + r[j].trailing_zeros() <= 128 + 22
            };
            if !v2_ok { continue; }
            // Ensure rich mix: at least 8 delta==1 shots and at least 8 high-q (q_bl >= 8, exercises >=3 chunks!)
            if cases.len() >= 48 && n_d1 < 8 && delta == 0 { continue; }
            if cases.len() >= 56 && n_hi_q < 8 && (delta == 1 || q_bl < 8) { continue; }

            let y_inv = t[nn - 1];
            let sy_in = ((nn - 2) & 1) as u64;
            let (ry, ty) = euclid_walk(y_inv, pp);
            let ny = ry.len() - 1;
            let mut ky = 1usize;
            while ky + 1 < ny && ty[ky + 1] < lim128 { ky += 1; }
            let mb_out = ((j - 1 + delta) & 1) as u64;

            let (dj0, lj0_abs, lj0_neg) = payload_to(dy0, &r, &t, j);
            let (dj1, lj1_abs, lj1_neg) = payload_to(dy1, &r, &t, j);
            let make_out = |dy: N| {
                let mut lam = dy.mul_mod(y_inv, pp);
                if sy_in == 1 && !lam.is_zero() { lam = pp - lam; }
                let lam_signed = if mb_out == 1 && !lam.is_zero() { pp - lam } else { lam };
                payload_to(lam_signed, &ry, &ty, ky)
            };
            let (dy0_out, ly0_abs_out, ly0_neg_out) = make_out(dy0);
            let (dy1_out, ly1_abs_out, ly1_neg_out) = make_out(dy1);

            if delta == 0 { n_d0 += 1; } else { n_d1 += 1; }
            if delta == 0 && q_bl >= 8 { n_hi_q += 1; }

            cases.push(SwCase {
                rj: r[j], tm1: t[j - 1], tj: t[j],
                sl_in: ((j - 1) & 1) as u64, sy_in,
                dj: [dj0, dj1], lj_abs: [lj0_abs, lj1_abs], lj_neg: [lj0_neg, lj1_neg],
                ry_out: ry[ky], tym1_out: ty[ky - 1], ty_out: ty[ky],
                dy_out: [dy0_out, dy1_out], ly_abs_out: [ly0_abs_out, ly1_abs_out], ly_neg_out: [ly0_neg_out, ly1_neg_out],
                sl_out_known_sy: ((ky - 1) & 1) as u64,
                sl_out_unknown_sy: mb_out,
                mb_out,
                delta, q_bl,
                dirty1: rng.below(256),
                dirty2: rng.below(256),
                ydirty1: rng.below(128),
                ydirty2: rng.below(128),
            });
        }
        let max_q_bl = cases.iter().map(|c| c.q_bl).max().unwrap();
        eprintln!("Sampled 64 real secp256k1 midpoints: delta0={n_d0}, delta1={n_d1}, hi_q(>=8b)={n_hi_q}, max_q_bl={max_q_bl}");

        // --- PART A1: FULL `switch_midpoint_pl_l1` (L1+L2, s_y_in = Some, T2/T3 mode) at exact base = 646 Q under NO_POOL,
        //              run with TWO independent random p_reg payloads (dy0, dy1) on the SAME 64 midpoints! ---
        set_lehmer_no_pool(true);
        let sw_pl = SwitchSpec { q0_bits: 20, y_hi_len: 22, emax: 20, chunk_c: 4, w_ck: 40, guard_ck: 0, tail: 31 };
        let mut b = B::new();
        b.allow_rec_free = true;
        let ring = b.alloc_n(256);
        let p_reg = b.alloc_n(258);
        let q_reg = b.alloc_n(128);
        let refl_x = b.alloc(); // mirror exact T1/T4 645 Q persistent floor (use as s_y_in here!)
        let sign_lane = b.alloc();
        let m_bit = b.alloc();
        assert_eq!(b.live, 645, "persistent base must be exact 645 Q");

        let tof0 = b.tof;
        b.reset_local_peak();
        switch_midpoint_pl_l1(&mut b, &ring, &q_reg, &p_reg, sign_lane, Some(refl_x), Some(m_bit), sw_pl);
        b.flush_dependency();
        let sw_pl_peak = b.peak;
        let sw_pl_tof = b.tof - tof0;
        assert_eq!(b.live, 645, "switch_midpoint_pl_l1 leaked qubits: live={}", b.live);
        assert!(sw_pl_peak <= 682, "SW_PL_L1+L2 peak {} > 682 Q!", sw_pl_peak);

        let mut prev_pl_walk: Option<Vec<(N, N, N, u64, u64)>> = None;
        for pass in 0..2 {
            let mut sim = run(&b.ops, b.peak as usize, &|w| {
                for (s, c) in cases.iter().enumerate() {
                    put_n(w, &ring[0..128], s, &c.rj);
                    for k in 0..128 { if c.tm1.bit(k) { w[ring[255 - k].0 as usize] |= 1 << s; } }
                    put_n(w, &q_reg, s, &c.tj);
                    put_pl(w, &p_reg, s, &c.dj[pass], &c.lj_abs[pass], c.lj_neg[pass]);
                    if c.sl_in == 1 { w[sign_lane.0 as usize] |= 1 << s; }
                    if c.sy_in == 1 { w[refl_x.0 as usize] |= 1 << s; }
                }
            });
            assert_eq!(sim.phase, 0, "SW_PL_L1 pass={pass} PHASE ERROR: {:016x}", sim.phase);
            for q in 645..(b.peak as usize) {
                assert_eq!(sim.q[q], 0, "SW_PL_L1 SCRATCH LEAK pass={pass} on q{q}: {:016x}", sim.q[q]);
            }
            let mut cur_walk = Vec::with_capacity(64);
            for (s, c) in cases.iter().enumerate() {
                let gr = get_n(&mut sim.q, &ring[0..128], s);
                let mut gtm1 = N::ZERO;
                for k in 0..128 { if (sim.q[ring[255 - k].0 as usize] >> s) & 1 == 1 { gtm1 |= N::from(1u64) << k; } }
                let gt = get_n(&mut sim.q, &q_reg, s);
                let gsl = (sim.q[sign_lane.0 as usize] >> s) & 1;
                let gmb = (sim.q[m_bit.0 as usize] >> s) & 1;
                let gsy = (sim.q[refl_x.0 as usize] >> s) & 1;
                let mut exp_p = vec![0u64; 258];
                for i in 0..256 { if c.dy_out[pass].bit(i) { exp_p[i] = 1; } }
                for k in 0..256 { if c.ly_abs_out[pass].bit(k) { exp_p[256 - k] = 1; } }
                if c.ly_neg_out[pass] { exp_p[257] = 1; }
                let mut got_p = vec![0u64; 258];
                for i in 0..258 { got_p[i] = (sim.q[p_reg[i].0 as usize] >> s) & 1; }

                assert_eq!(gr, c.ry_out, "SW_PL_L1 pass={pass} shot {s} (d={}, qb={}): r_out mismatch", c.delta, c.q_bl);
                assert_eq!(gtm1, c.tym1_out, "SW_PL_L1 pass={pass} shot {s}: tym1_out mismatch");
                assert_eq!(gt, c.ty_out, "SW_PL_L1 pass={pass} shot {s}: ty_out mismatch");
                assert_eq!(gsl, c.sl_out_known_sy, "SW_PL_L1 pass={pass} shot {s}: sign_lane mismatch");
                assert_eq!(gmb, c.mb_out, "SW_PL_L1 pass={pass} shot {s}: m_bit mismatch");
                assert_eq!(gsy, c.sy_in, "SW_PL_L1 pass={pass} shot {s}: s_y_in mutated!");
                assert_eq!(got_p, exp_p, "SW_PL_L1 pass={pass} shot {s} (d={}, qb={}): p_reg (d, L) mismatch!", c.delta, c.q_bl);
                cur_walk.push((gr, gtm1, gt, gsl, gmb));
            }
            if let Some(ref prev) = prev_pl_walk {
                assert_eq!(&cur_walk, prev, "SW_PL_L1 walk outputs depended on p_reg dirty passenger content!");
            }
            prev_pl_walk = Some(cur_walk);
        }
        eprintln!(
            "PASS SW_PL_L1 (s_y=Some, q0=20,yhi=22,c=4,NO_POOL): 64/64 x2-p_reg EXACT, 0 phase, ALL scratch q>=645 CLEAN, peak={} Q, T={}",
            sw_pl_peak, sw_pl_tof
        );

        // --- PART A2: FULL `switch_midpoint_pl` via EXACT `f_self_dual_pl` default call (21, 20, 31)
        //              at cap = 682 + NO_POOL ---
        {
            set_lehmer_q_cap(682);
            let mut bn = B::new();
            bn.allow_rec_free = true;
            let ring_n = bn.alloc_n(256);
            let p_reg_n = bn.alloc_n(258);
            let q_reg_n = bn.alloc_n(128);
            let _refl_n = bn.alloc();
            let sl_n = bn.alloc();
            let _mb_n = bn.alloc();
            assert_eq!(bn.live, 645);
            bn.begin();
            switch_midpoint_pl(&mut bn, &ring_n, &q_reg_n, &p_reg_n, sl_n, None, None, 21, 20, 31);
            let fwd_rec = bn.end();
            bn.play(&fwd_rec, false);
            bn.flush_dependency();
            assert_eq!(bn.live, 645);
            assert!(bn.peak <= 682, "default f_self_dual_pl SW_PL call at cap=682 peak {} > 682 Q!", bn.peak);
            set_lehmer_q_cap(LEHMER_Q_CAP);
            let sim_n = run(&bn.ops, bn.peak as usize, &|w| {
                for (s, c) in cases.iter().enumerate() {
                    put_n(w, &ring_n[0..128], s, &c.rj);
                    for k in 0..128 { if c.tm1.bit(k) { w[ring_n[255 - k].0 as usize] |= 1 << s; } }
                    put_n(w, &q_reg_n, s, &c.tj);
                    put_pl(w, &p_reg_n, s, &c.dj[0], &c.lj_abs[0], c.lj_neg[0]);
                    if c.sl_in == 1 { w[sl_n.0 as usize] |= 1 << s; }
                }
            });
            assert_eq!(sim_n.phase, 0, "SW_PL_L1(s_y=None) PHASE ERROR: {:016x}", sim_n.phase);
            for q in 645..(bn.peak as usize) {
                assert_eq!(sim_n.q[q], 0, "SW_PL_L1(s_y=None) SCRATCH LEAK q{q}: {:016x}", sim_n.q[q]);
            }
            let mut sim_n_q = sim_n.q;
            for (s, c) in cases.iter().enumerate() {
                let gr = get_n(&mut sim_n_q, &ring_n[0..128], s);
                let gt = get_n(&mut sim_n_q, &q_reg_n, s);
                let gsl = (sim_n_q[sl_n.0 as usize] >> s) & 1;
                assert_eq!(gr, c.ry_out, "SW_PL_L1(s_y=None) shot {s}: r_out mismatch");
                assert_eq!(gt, c.ty_out, "SW_PL_L1(s_y=None) shot {s}: ty_out mismatch");
                assert_eq!(gsl, c.sl_out_unknown_sy, "SW_PL_L1(s_y=None) shot {s}: sign_lane mismatch");
            }
            // Exact round-trip fwd followed by inv restores exact entry state!
            bn.play(&fwd_rec, true);
            bn.flush_dependency();
            let mut sim_rt = run(&bn.ops, bn.peak as usize, &|w| {
                for (s, c) in cases.iter().enumerate() {
                    put_n(w, &ring_n[0..128], s, &c.rj);
                    for k in 0..128 { if c.tm1.bit(k) { w[ring_n[255 - k].0 as usize] |= 1 << s; } }
                    put_n(w, &q_reg_n, s, &c.tj);
                    put_pl(w, &p_reg_n, s, &c.dj[0], &c.lj_abs[0], c.lj_neg[0]);
                    if c.sl_in == 1 { w[sl_n.0 as usize] |= 1 << s; }
                }
            });
            assert_eq!(sim_rt.phase, 0, "SW_PL_L1(s_y=None) round-trip PHASE ERROR!");
            for q in 645..(bn.peak as usize) {
                assert_eq!(sim_rt.q[q], 0, "SW_PL_L1(s_y=None) round-trip SCRATCH LEAK q{q}");
            }
            for (s, c) in cases.iter().enumerate() {
                assert_eq!(get_n(&mut sim_rt.q, &ring_n[0..128], s), c.rj, "RT rj shot {s}");
                assert_eq!(get_n(&mut sim_rt.q, &q_reg_n, s), c.tj, "RT tj shot {s}");
                assert_eq!((sim_rt.q[sl_n.0 as usize] >> s) & 1, c.sl_in, "RT sl shot {s}");
            }
            eprintln!("PASS SW_PL_L1 (s_y=None, T1/T4 mode, NO_POOL): 64/64 EXACT + round-trip OK, 0 phase, ALL scratch CLEAN!");
        }

        // --- PART A3: Isolated Step 5b-5d `y_sl` dirty-borrow passenger invariance (TWO random 128-bit `y_sl` contents!) ---
        {
            let mut bs5 = B::new();
            let l_sw_5 = bs5.alloc_n(130 + 20 + 2);
            let p_lo_5 = bs5.alloc_n(128);
            let r_sl_5 = bs5.alloc_n(128);
            let q_sl_5 = bs5.alloc_n(128);
            let y_sl_5 = bs5.alloc_n(128); // borrowed dirty passenger!
            let c0_5 = bs5.alloc();
            let h_5 = bs5.alloc();
            let base5 = bs5.live as usize;
            div_rem_inplace(&mut bs5, &l_sw_5, &r_sl_5, 0, 21, None, None, c0_5, h_5, &[], &y_sl_5);
            for k in 0..128 { bs5.swap(p_lo_5[k], l_sw_5[k]); }
            div_rem_inv_inplace(&mut bs5, &l_sw_5, &q_sl_5, 0, 21, None, None, c0_5, h_5, &[], &y_sl_5);
            bs5.flush_dependency();
            assert_eq!(bs5.peak as usize, base5, "Step 5b-5d leaked hidden carry qubits!");

            let mut prev5: Option<Vec<(N, N)>> = None;
            for pass in 0..2 {
                let mut sim5 = run(&bs5.ops, bs5.peak as usize, &|w| {
                    for (s, c) in cases.iter().enumerate() {
                        // Construct valid d0_pos = r_rem + e * ry_out (e < 2^19) and d_old < ty_out
                        let d_rem = c.dj[0] % c.ry_out;
                        let e_val: u64 = (0..18).fold(0u64, |acc, k| acc | ((c.dirty1.bit(k) as u64) << k));
                        let d0_pos = d_rem + c.ry_out * N::from(e_val);
                        let d_old = c.dj[1] % c.ty_out;
                        put_n(w, &l_sw_5, s, &d0_pos);
                        put_n(w, &p_lo_5, s, &d_old);
                        put_n(w, &r_sl_5, s, &c.ry_out);
                        put_n(w, &q_sl_5, s, &c.ty_out);
                        put_n(w, &y_sl_5, s, if pass == 0 { &c.ydirty1 } else { &c.ydirty2 });
                    }
                });
                assert_eq!(sim5.phase, 0, "Step 5b-5d pass={pass} PHASE ERROR: {:016x}", sim5.phase);
                assert_eq!(sim5.q[c0_5.0 as usize], 0);
                assert_eq!(sim5.q[h_5.0 as usize], 0);
                let mut cur5 = Vec::with_capacity(64);
                for (s, c) in cases.iter().enumerate() {
                    let gy = get_n(&mut sim5.q, &y_sl_5, s);
                    let exp_y = if pass == 0 { c.ydirty1 } else { c.ydirty2 };
                    assert_eq!(gy, exp_y, "Step 5b-5d y_sl dirty corrupted pass={pass} shot {s}");
                    let gl = get_n(&mut sim5.q, &l_sw_5, s);
                    let gp = get_n(&mut sim5.q, &p_lo_5, s);
                    let d_rem = c.dj[0] % c.ry_out;
                    let e_val: u64 = (0..18).fold(0u64, |acc, k| acc | ((c.dirty1.bit(k) as u64) << k));
                    let d_old = c.dj[1] % c.ty_out;
                    let exp_l = d_old + c.ty_out * N::from(e_val);
                    assert_eq!(gp, d_rem, "Step 5b-5d d_sw mismatch pass={pass} shot {s}");
                    assert_eq!(gl, exp_l, "Step 5b-5d L_pos mismatch pass={pass} shot {s}");
                    cur5.push((gl, gp));
                }
                if let Some(ref prev) = prev5 {
                    assert_eq!(&cur5, prev, "Step 5b-5d outputs depended on y_sl dirty passenger content!");
                }
                prev5 = Some(cur5);
            }
            eprintln!("PASS SW_PL_L1 Step 5b-5d (y_sl dirty borrow, NO_POOL): 64/64 x2-y_sl EXACT, 0 phase, 0 hidden carries!");
        }

        // --- PART B: FULL `switch_midpoint_256_l1` (L1+L2) at base = 643 Q with TWO RANDOM DIRTY CONTENTS! ---
        let sw_256 = SwitchSpec { q0_bits: 20, y_hi_len: 22, emax: 20, chunk_c: 4, w_ck: 40, guard_ck: 0, tail: 31 };
        let mut b2 = B::new();
        b2.allow_rec_free = true;
        let ring2 = b2.alloc_n(256);
        let dirty2 = b2.alloc_n(256);
        let q_reg2 = b2.alloc_n(128);
        let _refl2 = b2.alloc();
        let sl2 = b2.alloc();
        let mb2 = b2.alloc();
        assert_eq!(b2.live, 643, "SW_256 persistent base must be exact 643 Q");

        let tof2_0 = b2.tof;
        switch_midpoint_256_l1(&mut b2, &ring2, &q_reg2, sw_256, sl2, mb2, &dirty2);
        b2.flush_dependency();
        let sw_256_peak = b2.peak;
        let sw_256_tof = b2.tof - tof2_0;
        assert_eq!(b2.live, 643);
        assert!(sw_256_peak <= 679, "SW_256_L1 peak {} > 679 Q!", sw_256_peak);

        let mut prev_256_out: Option<Vec<(N, N, N, u64, u64)>> = None;
        for pass in 0..2 {
            let mut sim2 = run(&b2.ops, b2.peak as usize, &|w| {
                for (s, c) in cases.iter().enumerate() {
                    put_n(w, &ring2[0..128], s, &c.rj);
                    for k in 0..128 { if c.tm1.bit(k) { w[ring2[255 - k].0 as usize] |= 1 << s; } }
                    put_n(w, &q_reg2, s, &c.tj);
                    put_n(w, &dirty2, s, if pass == 0 { &c.dirty1 } else { &c.dirty2 });
                    if c.sl_in == 1 { w[sl2.0 as usize] |= 1 << s; }
                }
            });
            assert_eq!(sim2.phase, 0, "SW_256_L1 pass={pass} PHASE ERROR: {:016x}", sim2.phase);
            for q in 643..(b2.peak as usize) {
                assert_eq!(sim2.q[q], 0, "SW_256_L1 SCRATCH LEAK pass={pass} q{q}: {:016x}", sim2.q[q]);
            }
            let mut cur = Vec::with_capacity(64);
            for (s, c) in cases.iter().enumerate() {
                let gr = get_n(&mut sim2.q, &ring2[0..128], s);
                let mut gtm1 = N::ZERO;
                for k in 0..128 { if (sim2.q[ring2[255 - k].0 as usize] >> s) & 1 == 1 { gtm1 |= N::from(1u64) << k; } }
                let gt = get_n(&mut sim2.q, &q_reg2, s);
                let gsl = (sim2.q[sl2.0 as usize] >> s) & 1;
                let gmb = (sim2.q[mb2.0 as usize] >> s) & 1;
                let gdirty = get_n(&mut sim2.q, &dirty2, s);
                let exp_dirty = if pass == 0 { c.dirty1 } else { c.dirty2 };
                assert_eq!(gdirty, exp_dirty, "SW_256_L1 dirty corrupted pass={pass} shot {s}");
                assert_eq!(gr, c.ry_out, "SW_256_L1 shot {s}: r_out mismatch");
                assert_eq!(gtm1, c.tym1_out, "SW_256_L1 shot {s}: tym1_out mismatch");
                assert_eq!(gt, c.ty_out, "SW_256_L1 shot {s}: ty_out mismatch");
                assert_eq!(gsl, c.sl_out_unknown_sy, "SW_256_L1 shot {s}: sign_lane mismatch");
                assert_eq!(gmb, c.mb_out, "SW_256_L1 shot {s}: m_bit mismatch");
                cur.push((gr, gtm1, gt, gsl, gmb));
            }
            if let Some(ref prev) = prev_256_out {
                assert_eq!(&cur, prev, "SW_256_L1 outputs depended on dirty passenger content!");
            }
            prev_256_out = Some(cur);
        }
        eprintln!(
            "PASS SW_256_L1 (q0=20,yhi=22,c=4,NO_POOL): 64/64 x2-dirty EXACT, 0 phase, ALL scratch q>=643 CLEAN, peak={} Q (== 679!), T={}",
            sw_256_peak, sw_256_tof
        );

        // --- PART C: MUTANT CAUGHT — shrink q0_bits to 6 (< max_q_bl = 11) and verify high-q shots fail! ---
        {
            let sw_mut = SwitchSpec { q0_bits: 6, y_hi_len: 22, emax: 20, chunk_c: 4, w_ck: 30, guard_ck: 3, tail: 31 };
            let mut bm = B::new();
            bm.allow_rec_free = true;
            let ring_m = bm.alloc_n(256);
            let dirty_m = bm.alloc_n(256);
            let q_reg_m = bm.alloc_n(128);
            let _refl_m = bm.alloc();
            let sl_m = bm.alloc();
            let mb_m = bm.alloc();
            switch_midpoint_256_l1(&mut bm, &ring_m, &q_reg_m, sw_mut, sl_m, mb_m, &dirty_m);
            bm.flush_dependency();
            let mut sim_m = run(&bm.ops, bm.peak as usize, &|w| {
                for (s, c) in cases.iter().enumerate() {
                    put_n(w, &ring_m[0..128], s, &c.rj);
                    for k in 0..128 { if c.tm1.bit(k) { w[ring_m[255 - k].0 as usize] |= 1 << s; } }
                    put_n(w, &q_reg_m, s, &c.tj);
                    put_n(w, &dirty_m, s, &c.dirty1);
                    if c.sl_in == 1 { w[sl_m.0 as usize] |= 1 << s; }
                }
            });
            let mut caught = 0usize;
            for (s, c) in cases.iter().enumerate() {
                let mut gtm1 = N::ZERO;
                for k in 0..128 { if (sim_m.q[ring_m[255 - k].0 as usize] >> s) & 1 == 1 { gtm1 |= N::from(1u64) << k; } }
                let gr = get_n(&mut sim_m.q, &ring_m[0..128], s);
                let scratch_bad = (643..(bm.peak as usize)).any(|q| ((sim_m.q[q] >> s) & 1) != 0);
                if gtm1 != c.tym1_out || gr != c.ry_out || scratch_bad { caught += 1; }
            }
            assert!(caught >= n_hi_q, "SW_256_L1 mutant q0=6 should catch >= {n_hi_q} high-q shots, caught {caught}");
            eprintln!("PASS SW_256_L1 MUTANT CAUGHT (q0=6 < max_q_bl={max_q_bl} -> {caught}/64 corrupted tym1/scratch)!");
        }
        set_lehmer_no_pool(false);
    }

    /// L2 Hard-Assert + Dual-Dirty-Passenger + Mutant Test for isolated `bsw_inplace_probe` (W=40, NO_POOL)
    /// on BOTH Step 1 (pre-switch) AND Step 4 (post-switch) inputs of 64 real secp256k1 midpoints!
    #[test]
    fn l2_bsw_inplace_hard_assert_test() {
        let pp = p();
        let mut rng = Rng::new(2026121409);
        let lim128 = N::from(1u64) << 128;

        struct BswCase {
            // Step 1: (q_sl=t_j, y_sl=t_{j-1}, r_sl=r_j)
            q1: N, y1: N, r1: N,
            // Step 4: delta==0 -> (r_j, r_{j+1}, t_j); delta==1 -> (r_{j-1}, r_j, t_{j-1})
            q4: N, y4: N, r4: N,
            delta: u64,
            dirty1: N, dirty2: N,
        }
        let mut cases = Vec::with_capacity(64);
        let mut n_d1 = 0usize;
        while cases.len() < 64 {
            let mut xr = rng.below(256);
            if xr.is_zero() || xr >= pp { continue; }
            if xr > (pp >> 1) { xr = pp - xr; }
            let (r, t) = euclid_walk(xr, pp);
            let nn = r.len() - 1;
            let mut j = 1usize;
            while j + 1 < nn && t[j + 1] < lim128 { j += 1; }
            let delta = if r[j - 1] < lim128 { 1u64 } else { 0u64 };
            if cases.len() >= 40 && n_d1 < 24 && delta == 0 { continue; }
            if delta == 1 { n_d1 += 1; }
            let (q4, y4, r4) = if delta == 0 { (r[j], r[j + 1], t[j]) } else { (r[j - 1], r[j], t[j - 1]) };
            cases.push(BswCase {
                q1: t[j], y1: t[j - 1], r1: r[j],
                q4, y4, r4,
                delta,
                dirty1: rng.below(256),
                dirty2: rng.below(256),
            });
        }

        // Build isolated bsw_inplace_probe circuit under NO_POOL (pool = [])!
        let w_l2 = 40usize;
        let mut b = B::new();
        b.allow_rec_free = true;
        let q_sl = b.alloc_n(128);
        let y_sl = b.alloc_n(128);
        let r_sl = b.alloc_n(128);
        let dirty = b.alloc_n(256);
        let b_sw = b.alloc();
        let c0 = b.alloc();
        let h = b.alloc();
        let base_live = b.live;
        let tof0 = b.tof;
        bsw_inplace_probe(&mut b, &q_sl, &y_sl, &r_sl, b_sw, w_l2, c0, h, &[], &dirty);
        b.flush_dependency();
        let tof_l2 = b.tof - tof0;
        // HARD ASSERT: EXACTLY 1 clean qubit allocated (sgn ONLY, 0 hidden carries!)
        assert_eq!(b.peak, base_live + 1, "bsw_inplace_probe allocated hidden carries: peak={} exp={}", b.peak, base_live + 1);
        assert_eq!(b.live, base_live);

        for (step_name, use_s4) in [("Step1", false), ("Step4", true)] {
            let mut prev_out: Option<Vec<u64>> = None;
            for pass in 0..2 {
                let mut sim = run(&b.ops, b.peak as usize, &|w| {
                    for (s, c) in cases.iter().enumerate() {
                        let (qv, yv, rv) = if use_s4 { (&c.q4, &c.y4, &c.r4) } else { (&c.q1, &c.y1, &c.r1) };
                        put_n(w, &q_sl, s, qv);
                        put_n(w, &y_sl, s, yv);
                        put_n(w, &r_sl, s, rv);
                        put_n(w, &dirty, s, if pass == 0 { &c.dirty1 } else { &c.dirty2 });
                    }
                });
                assert_eq!(sim.phase, 0, "bsw_inplace {step_name} pass={pass} PHASE ERROR: {:016x}", sim.phase);
                assert_eq!(sim.q[c0.0 as usize], 0, "c0 dirty");
                assert_eq!(sim.q[h.0 as usize], 0, "h dirty");
                for q in (base_live as usize)..(b.peak as usize) {
                    assert_eq!(sim.q[q], 0, "bsw_inplace scratch q{q} leaked!");
                }
                let mut cur = Vec::with_capacity(64);
                for (s, c) in cases.iter().enumerate() {
                    let (qv, yv, rv) = if use_s4 { (c.q4, c.y4, c.r4) } else { (c.q1, c.y1, c.r1) };
                    assert_eq!(get_n(&mut sim.q, &q_sl, s), qv, "{step_name} q_sl mutated shot {s}");
                    assert_eq!(get_n(&mut sim.q, &y_sl, s), yv, "{step_name} y_sl mutated shot {s}");
                    assert_eq!(get_n(&mut sim.q, &r_sl, s), rv, "{step_name} r_sl mutated shot {s}");
                    let exp_d = if pass == 0 { c.dirty1 } else { c.dirty2 };
                    assert_eq!(get_n(&mut sim.q, &dirty, s), exp_d, "{step_name} dirty corrupted pass={pass} shot {s}");
                    let gb = (sim.q[b_sw.0 as usize] >> s) & 1;
                    assert_eq!(gb, c.delta, "{step_name} b_sw mismatch pass={pass} shot {s}");
                    cur.push(gb);
                }
                if let Some(ref prev) = prev_out {
                    assert_eq!(&cur, prev, "{step_name} output depended on dirty passenger content!");
                }
                prev_out = Some(cur);
            }
            eprintln!("PASS l2_bsw_inplace ({step_name}, W={w_l2}, d1={n_d1}/64, NO_POOL): 64/64 x2-dirty EXACT, 0 phase, +1 Q ONLY, T={tof_l2}!");
        }

        // Mutant caught: wrong s_shift (off by +1 bit => compares against 2^{257}, always 0) must catch all delta==1 shots!
        {
            let mut bm = B::new();
            let qm = bm.alloc_n(128);
            let ym = bm.alloc_n(128);
            let rm = bm.alloc_n(128);
            let dm = bm.alloc_n(256);
            let bsw_m = bm.alloc();
            let c0m = bm.alloc();
            let hm = bm.alloc();
            let sgn_m = bm.alloc();
            let mut acc_m = Vec::with_capacity(w_l2 + 1);
            acc_m.extend_from_slice(&qm[128 - w_l2..128]);
            acc_m.push(sgn_m);
            bm.begin();
            top_prod_acc_signed(&mut bm, &acc_m, &ym, &rm, 256 - w_l2 + 1, false, c0m, hm, &[], &dm); // BUG: s_shift + 1!
            let rec_m = bm.end();
            bm.play(&rec_m, false);
            bm.cx(sgn_m, bsw_m);
            bm.play(&rec_m, true);
            bm.free(sgn_m);
            bm.flush_dependency();
            let sim_m = run(&bm.ops, bm.peak as usize, &|w| {
                for (s, c) in cases.iter().enumerate() {
                    put_n(w, &qm, s, &c.q1);
                    put_n(w, &ym, s, &c.y1);
                    put_n(w, &rm, s, &c.r1);
                    put_n(w, &dm, s, &c.dirty1);
                }
            });
            let mut caught = 0usize;
            for (s, c) in cases.iter().enumerate() {
                if ((sim_m.q[bsw_m.0 as usize] >> s) & 1) != c.delta { caught += 1; }
            }
            assert!(caught >= 10, "bsw_inplace mutant shift+1 should catch >=10 mismatches, caught {caught}");
            eprintln!("PASS l2_bsw_inplace MUTANT CAUGHT (s_shift+1 -> {caught}/64 mismatches)!");
        }
    }

    /// L2b Hard-Assert + Dual-Dirty-Passenger + Round-Trip + Mutant Test:
    /// Reuses clean `|0>` `m_bit_out` as `c0` in `switch_midpoint_pl_c0` / `switch_midpoint_pl_l1_c0`
    /// (credit: solver `dvvord` row `26a81281` on top of `dvvord` `1f9783a7` + collaborating-fleet `exact-v5`/`sub720`).
    /// Verifies:
    ///   (1) `cap = 682` (`NO_POOL`): `SW_PL` hits EXACT `682 Q` at FULL stock `q0=21, yhi=23, emax=20, c=4`!
    ///   (2) `cap = 679` (`NO_POOL`): `SW_PL` hits EXACT `679 Q` at FULL Design A `q0=20, yhi=22, emax=20, c=2`!
    ///   (3) `cap = 679` (`NO_POOL`): `SW_256` hits EXACT `679 Q` at FULL stock `q0=22, yhi=24, emax=21, c=2`!
    ///   (4) 64/64 real secp256k1 midpoints x 2 independent dirty passenger contents (`p_reg` / `dirty`),
    ///       `m_bit == 0` exact on exit, `phase == 0`, ALL scratch wires clean, exact `fwd + inv` round-trip!
    ///   (5) Two mutants caught (`MUT_C0EXT_DIRTY_ENTRY`, `MUT_C0EXT_FLIP_EXIT`).
    #[test]
    fn l2b_sw_c0ext_mbit_reuse_hard_assert_test() {
        let pp = p();
        let mut rng = Rng::new(2026121501);
        let lim128 = N::from(1u64) << 128;

        struct SwC0Case {
            rj: N, tm1: N, tj: N, sl_in: u64,
            dj: [N; 2], lj_abs: [N; 2], lj_neg: [bool; 2],
            ry_out: N, tym1_out: N, ty_out: N,
            dy_out: [N; 2], ly_abs_out: [N; 2], ly_neg_out: [bool; 2],
            sl_out_unknown_sy: u64, sl_out_known_sy: u64, mb_out: u64,
            delta: usize, q_bl: usize,
            dirty1: N, dirty2: N,
        }

        let mut cases = Vec::with_capacity(64);
        let (mut n_d0, mut n_d1, mut n_hi_q) = (0usize, 0usize, 0usize);
        while cases.len() < 64 {
            let mut xr = rng.below(256);
            if xr.is_zero() || xr >= pp { continue; }
            if xr > (pp >> 1) { xr = pp - xr; }
            let mut dy0 = rng.below(256);
            if dy0 >= pp { dy0 -= pp; }
            let mut dy1 = rng.below(256);
            if dy1 >= pp { dy1 -= pp; }
            let (r, t) = euclid_walk(xr, pp);
            let nn = r.len() - 1;
            let mut j = 1usize;
            while j + 1 < nn && t[j + 1] < lim128 { j += 1; }
            let delta = if r[j - 1] < lim128 { 1 } else { 0 };
            let qj = r[j - 1] / r[j];
            let q_bl = qj.bit_len();
            if q_bl > 20 { continue; }
            let v2_ok = if delta == 0 {
                r[j].trailing_zeros() <= 20
                    && t[j].trailing_zeros() <= 20
                    && r[j + 1].trailing_zeros() <= 20
                    && r[j - 1].bit_len() + t[j].trailing_zeros() <= 128 + 22
                    && t[j + 1].bit_len() + r[j].trailing_zeros() <= 128 + 22
            } else {
                r[j].trailing_zeros() <= 20
                    && t[j].trailing_zeros() <= 20
                    && r[j - 1].trailing_zeros() <= 20
                    && r[j - 1].bit_len() + t[j].trailing_zeros() <= 128 + 22
                    && t[j - 1].bit_len() + r[j].trailing_zeros() <= 128 + 22
            };
            if !v2_ok { continue; }
            if cases.len() >= 48 && n_d1 < 8 && delta == 0 { continue; }
            if cases.len() >= 56 && n_hi_q < 8 && (delta == 1 || q_bl < 8) { continue; }

            let y_inv = t[nn - 1];
            let sy_in = ((nn - 2) & 1) as u64;
            let (ry, ty) = euclid_walk(y_inv, pp);
            let ny = ry.len() - 1;
            let mut ky = 1usize;
            while ky + 1 < ny && ty[ky + 1] < lim128 { ky += 1; }
            let mb_out = ((j - 1 + delta) & 1) as u64;

            let (dj0, lj0_abs, lj0_neg) = payload_to(dy0, &r, &t, j);
            let (dj1, lj1_abs, lj1_neg) = payload_to(dy1, &r, &t, j);
            let make_out = |dy: N| {
                let mut lam = dy.mul_mod(y_inv, pp);
                if sy_in == 1 && !lam.is_zero() { lam = pp - lam; }
                let lam_signed = if mb_out == 1 && !lam.is_zero() { pp - lam } else { lam };
                payload_to(lam_signed, &ry, &ty, ky)
            };
            let (dy0_out, ly0_abs_out, ly0_neg_out) = make_out(dy0);
            let (dy1_out, ly1_abs_out, ly1_neg_out) = make_out(dy1);

            if delta == 0 { n_d0 += 1; } else { n_d1 += 1; }
            if delta == 0 && q_bl >= 8 { n_hi_q += 1; }

            cases.push(SwC0Case {
                rj: r[j], tm1: t[j - 1], tj: t[j],
                sl_in: ((j - 1) & 1) as u64,
                dj: [dj0, dj1], lj_abs: [lj0_abs, lj1_abs], lj_neg: [lj0_neg, lj1_neg],
                ry_out: ry[ky], tym1_out: ty[ky - 1], ty_out: ty[ky],
                dy_out: [dy0_out, dy1_out], ly_abs_out: [ly0_abs_out, ly1_abs_out], ly_neg_out: [ly0_neg_out, ly1_neg_out],
                sl_out_unknown_sy: mb_out,
                sl_out_known_sy: ((ky - 1) & 1) as u64,
                mb_out, delta, q_bl,
                dirty1: rng.below(256),
                dirty2: rng.below(256),
            });
        }
        eprintln!("L2b sampled 64 real secp256k1 midpoints: delta0={n_d0}, delta1={n_d1}, hi_q(>=8b)={n_hi_q}");

        set_lehmer_no_pool(true);

        // --- PART 1 & 2: SW_PL with c0_ext = Some(m_bit) at cap=682, cap=679, AND cap=673 (NO_POOL) ---
        for (cap, exp_peak) in [(682usize, 680u64), (679usize, 678u64), (673usize, 673u64)] {
            set_lehmer_q_cap(cap);
            let mut b = B::new();
            b.allow_rec_free = true;
            let ring = b.alloc_n(256);
            let p_reg = b.alloc_n(258);
            let q_reg = b.alloc_n(128);
            let _refl_x = b.alloc();
            let sign_lane = b.alloc();
            let m_bit = b.alloc(); // enters |0>, reused as c0 inside SWITCH_pl!
            assert_eq!(b.live, 645, "base live must be exact 645 Q");

            let tof0 = b.tof;
            b.begin();
            switch_midpoint_pl_c0(&mut b, &ring, &q_reg, &p_reg, sign_lane, None, None, Some(m_bit), 21, 20, 31);
            let fwd_rec = b.end();
            b.play(&fwd_rec, false);
            b.flush_dependency();
            let sw_tof = b.tof - tof0;
            let sw_peak = b.peak;
            assert_eq!(b.live, 645, "SW_PL(c0_ext, cap={cap}) leaked qubits: live={}", b.live);
            assert!(sw_peak <= cap as u64 && sw_peak <= exp_peak, "SW_PL(c0_ext, cap={cap}) peak {sw_peak} > {exp_peak} Q!");

            let mut prev_walk: Option<Vec<(N, N, N, u64)>> = None;
            for pass in 0..2 {
                let mut sim = run(&b.ops, sw_peak as usize, &|w| {
                    for (s, c) in cases.iter().enumerate() {
                        put_n(w, &ring[0..128], s, &c.rj);
                        for k in 0..128 { if c.tm1.bit(k) { w[ring[255 - k].0 as usize] |= 1 << s; } }
                        put_n(w, &q_reg, s, &c.tj);
                        put_pl(w, &p_reg, s, &c.dj[pass], &c.lj_abs[pass], c.lj_neg[pass]);
                        if c.sl_in == 1 { w[sign_lane.0 as usize] |= 1 << s; }
                    }
                });
                assert_eq!(sim.phase, 0, "SW_PL(c0_ext, cap={cap}) pass={pass} PHASE ERROR: {:016x}", sim.phase);
                assert_eq!(sim.q[m_bit.0 as usize], 0, "SW_PL(c0_ext, cap={cap}) pass={pass} m_bit(c0_ext) DIRTY: {:016x}", sim.q[m_bit.0 as usize]);
                for q in 645..(sw_peak as usize) {
                    assert_eq!(sim.q[q], 0, "SW_PL(c0_ext, cap={cap}) pass={pass} SCRATCH LEAK q{q}: {:016x}", sim.q[q]);
                }
                let mut cur_walk = Vec::with_capacity(64);
                for (s, c) in cases.iter().enumerate() {
                    let gr = get_n(&mut sim.q, &ring[0..128], s);
                    let mut gtm1 = N::ZERO;
                    for k in 0..128 { if (sim.q[ring[255 - k].0 as usize] >> s) & 1 == 1 { gtm1 |= N::from(1u64) << k; } }
                    let gt = get_n(&mut sim.q, &q_reg, s);
                    let gsl = (sim.q[sign_lane.0 as usize] >> s) & 1;
                    assert_eq!(gr, c.ry_out, "cap={cap} pass={pass} shot {s} r_out mismatch");
                    assert_eq!(gtm1, c.tym1_out, "cap={cap} pass={pass} shot {s} tym1_out mismatch");
                    assert_eq!(gt, c.ty_out, "cap={cap} pass={pass} shot {s} ty_out mismatch");
                    assert_eq!(gsl, c.sl_out_unknown_sy, "cap={cap} pass={pass} shot {s} sign_lane mismatch");
                    cur_walk.push((gr, gtm1, gt, gsl));
                }
                if let Some(ref prev) = prev_walk {
                    assert_eq!(&cur_walk, prev, "cap={cap} walk depended on p_reg dirty content!");
                }
                prev_walk = Some(cur_walk);
            }

            // Round-trip: fwd followed by inv restores exact entry state (including p_reg and m_bit == 0)!
            b.play(&fwd_rec, true);
            b.flush_dependency();
            let mut sim_rt = run(&b.ops, b.peak as usize, &|w| {
                for (s, c) in cases.iter().enumerate() {
                    put_n(w, &ring[0..128], s, &c.rj);
                    for k in 0..128 { if c.tm1.bit(k) { w[ring[255 - k].0 as usize] |= 1 << s; } }
                    put_n(w, &q_reg, s, &c.tj);
                    put_pl(w, &p_reg, s, &c.dj[1], &c.lj_abs[1], c.lj_neg[1]);
                    if c.sl_in == 1 { w[sign_lane.0 as usize] |= 1 << s; }
                }
            });
            assert_eq!(sim_rt.phase, 0, "SW_PL(c0_ext, cap={cap}) RT PHASE ERROR");
            assert_eq!(sim_rt.q[m_bit.0 as usize], 0, "SW_PL(c0_ext, cap={cap}) RT m_bit DIRTY");
            for q in 645..(b.peak as usize) {
                assert_eq!(sim_rt.q[q], 0, "SW_PL(c0_ext, cap={cap}) RT SCRATCH LEAK q{q}");
            }
            for (s, c) in cases.iter().enumerate() {
                assert_eq!(get_n(&mut sim_rt.q, &ring[0..128], s), c.rj, "RT rj shot {s}");
                assert_eq!(get_n(&mut sim_rt.q, &q_reg, s), c.tj, "RT tj shot {s}");
                assert_eq!((sim_rt.q[sign_lane.0 as usize] >> s) & 1, c.sl_in, "RT sl shot {s}");
                let mut exp_p = vec![0u64; 258];
                for i in 0..256 { if c.dj[1].bit(i) { exp_p[i] = 1; } }
                for k in 0..256 { if c.lj_abs[1].bit(k) { exp_p[256 - k] = 1; } }
                if c.lj_neg[1] { exp_p[257] = 1; }
                let got_p: Vec<u64> = (0..258).map(|i| (sim_rt.q[p_reg[i].0 as usize] >> s) & 1).collect();
                assert_eq!(got_p, exp_p, "RT p_reg shot {s} mutated!");
            }
            eprintln!(
                "PASS L2b SW_PL(c0_ext=m_bit, cap={cap}, NO_POOL): peak={sw_peak} Q <= {exp_peak} Q, 64/64 x2-p_reg + RT EXACT, m_bit==0, 0 phase, ALL scratch CLEAN, T={sw_tof}!"
            );

            // --- MUTANT 1 & 2 (run once at cap=673): dirty c0_ext on entry + flipped c0_ext on exit ---
            if cap == 673 {
                let mut bm = B::new();
                bm.allow_rec_free = true;
                let rm = bm.alloc_n(256);
                let pm = bm.alloc_n(258);
                let qm = bm.alloc_n(128);
                let _rxm = bm.alloc();
                let slm = bm.alloc();
                let mbm = bm.alloc();
                switch_midpoint_pl_c0(&mut bm, &rm, &qm, &pm, slm, None, None, Some(mbm), 21, 20, 31);
                bm.flush_dependency();
                // MUT_C0EXT_DIRTY_ENTRY: set m_bit = |1> on entry (violating |0> carry precondition)
                let mut sim_m1 = run(&bm.ops, bm.peak as usize, &|w| {
                    w[mbm.0 as usize] = !0u64; // BUG: c0_ext enters |1>!
                    for (s, c) in cases.iter().enumerate() {
                        put_n(w, &rm[0..128], s, &c.rj);
                        for k in 0..128 { if c.tm1.bit(k) { w[rm[255 - k].0 as usize] |= 1 << s; } }
                        put_n(w, &qm, s, &c.tj);
                        put_pl(w, &pm, s, &c.dj[0], &c.lj_abs[0], c.lj_neg[0]);
                        if c.sl_in == 1 { w[slm.0 as usize] |= 1 << s; }
                    }
                });
                let mut bad_m1 = 0usize;
                let mut bad_rqt = 0usize;
                let mut bad_scr = 0usize;
                let mut bad_ph = 0usize;
                for (s, c) in cases.iter().enumerate() {
                    let rqt_bad = get_n(&mut sim_m1.q, &rm[0..128], s) != c.ry_out
                        || get_n(&mut sim_m1.q, &qm, s) != c.ty_out
                        || ((sim_m1.q[mbm.0 as usize] >> s) & 1) != 0;
                    let scr_bad = (645..(bm.peak as usize)).any(|q| ((sim_m1.q[q] >> s) & 1) != 0);
                    let ph_bad = ((sim_m1.phase >> s) & 1) != 0;
                    if rqt_bad { bad_rqt += 1; }
                    if scr_bad { bad_scr += 1; }
                    if ph_bad { bad_ph += 1; }
                    if rqt_bad || scr_bad || ph_bad {
                        bad_m1 += 1;
                    }
                }
                assert!(
                    bad_m1 > 0,
                    "MUT_C0EXT_DIRTY_ENTRY must fail >=1/64 shots, got {bad_m1} (rqt={bad_rqt} scr={bad_scr} ph={bad_ph})"
                );
                eprintln!(
                    "PASS L2b MUT_C0EXT_DIRTY_ENTRY CAUGHT ({bad_m1}/64 shots corrupted/dirty: rqt={bad_rqt} scr={bad_scr} ph={bad_ph})!"
                );

                // MUT_C0EXT_FLIP_EXIT: flip m_bit at end -> must be caught by m_bit == 0 assert!
                bm.x(mbm);
                bm.flush_dependency();
                let sim_m2 = run(&bm.ops, bm.peak as usize, &|w| {
                    for (s, c) in cases.iter().enumerate() {
                        put_n(w, &rm[0..128], s, &c.rj);
                        for k in 0..128 { if c.tm1.bit(k) { w[rm[255 - k].0 as usize] |= 1 << s; } }
                        put_n(w, &qm, s, &c.tj);
                        put_pl(w, &pm, s, &c.dj[0], &c.lj_abs[0], c.lj_neg[0]);
                        if c.sl_in == 1 { w[slm.0 as usize] |= 1 << s; }
                    }
                });
                assert_eq!(sim_m2.q[mbm.0 as usize], !0u64, "MUT_C0EXT_FLIP_EXIT must be caught on 64/64 shots!");
                eprintln!("PASS L2b MUT_C0EXT_FLIP_EXIT CAUGHT (64/64 shots m_bit!=0)!");
            }
        }

        // --- PART 3: SW_256 at cap=679 AND cap=673 (NO_POOL, L5-A2 m_bit_out as c0 + L5-C2!) ---
        for &cap256 in &[679usize, 673usize] {
            set_lehmer_q_cap(cap256);
            let mut b2 = B::new();
            b2.allow_rec_free = true;
            let ring2 = b2.alloc_n(256);
            let dirty2 = b2.alloc_n(256);
            let q_reg2 = b2.alloc_n(128);
            let _refl2 = b2.alloc();
            let sl2 = b2.alloc();
            let mb2 = b2.alloc();
            assert_eq!(b2.live, 643, "SW_256 base live must be exact 643 Q");
            let tof0 = b2.tof;
            switch_midpoint_256(&mut b2, &ring2, &q_reg2, 22, 21, 31, sl2, mb2, &dirty2);
            b2.flush_dependency();
            let tof2 = b2.tof - tof0;
            assert_eq!(b2.live, 643);
            assert!(b2.peak <= cap256 as u64, "SW_256(cap={cap256}) peak {} > {cap256} Q!", b2.peak);

            let mut prev_out: Option<Vec<(N, N, N, u64, u64)>> = None;
            for pass in 0..2 {
                let mut sim2 = run(&b2.ops, b2.peak as usize, &|w| {
                    for (s, c) in cases.iter().enumerate() {
                        put_n(w, &ring2[0..128], s, &c.rj);
                        for k in 0..128 { if c.tm1.bit(k) { w[ring2[255 - k].0 as usize] |= 1 << s; } }
                        put_n(w, &q_reg2, s, &c.tj);
                        put_n(w, &dirty2, s, if pass == 0 { &c.dirty1 } else { &c.dirty2 });
                        if c.sl_in == 1 { w[sl2.0 as usize] |= 1 << s; }
                    }
                });
                assert_eq!(sim2.phase, 0, "SW_256({cap256}) pass={pass} PHASE ERROR");
                for q in 643..(b2.peak as usize) {
                    assert_eq!(sim2.q[q], 0, "SW_256({cap256}) pass={pass} SCRATCH LEAK q{q}");
                }
                let mut cur = Vec::with_capacity(64);
                for (s, c) in cases.iter().enumerate() {
                    let gr = get_n(&mut sim2.q, &ring2[0..128], s);
                    let mut gtm1 = N::ZERO;
                    for k in 0..128 { if (sim2.q[ring2[255 - k].0 as usize] >> s) & 1 == 1 { gtm1 |= N::from(1u64) << k; } }
                    let gt = get_n(&mut sim2.q, &q_reg2, s);
                    let gsl = (sim2.q[sl2.0 as usize] >> s) & 1;
                    let gmb = (sim2.q[mb2.0 as usize] >> s) & 1;
                    let gd = get_n(&mut sim2.q, &dirty2, s);
                    let exp_d = if pass == 0 { c.dirty1 } else { c.dirty2 };
                    assert_eq!(gd, exp_d, "SW_256({cap256}) pass={pass} shot {s} dirty corrupted!");
                    assert_eq!(gr, c.ry_out);
                    assert_eq!(gtm1, c.tym1_out);
                    assert_eq!(gt, c.ty_out);
                    assert_eq!(gsl, c.sl_out_unknown_sy);
                    assert_eq!(gmb, c.mb_out);
                    cur.push((gr, gtm1, gt, gsl, gmb));
                }
                if let Some(ref prev) = prev_out {
                    assert_eq!(&cur, prev, "SW_256({cap256}) output depended on dirty passenger content!");
                }
                prev_out = Some(cur);
            }
            eprintln!("PASS L2b+L5 SW_256(cap={cap256}, NO_POOL): peak={} Q <= {cap256} Q, 64/64 x2-dirty EXACT, 0 phase, ALL scratch CLEAN, T={tof2}!", b2.peak);
        }

        set_lehmer_q_cap(LEHMER_Q_CAP);
        set_lehmer_no_pool(false);
    }
}

// Compare against 2^256. When the requested triangle does not fit,
// use a coarse product to select a band around one, then recompute
// only the low window there. Keep all high overflow bits in the
// coarse test so higher integer crossings cannot alias one.
fn below_one(b: &mut B, r: &[QubitId], y: &[QubitId], gate: &[QubitId], out: QubitId,
    ws: &[QubitId], span: usize, prec: usize, near: QubitId, c0: QubitId, h: QubitId, dirty: &[QubitId]) {
    // Lend the two scratch bits before resorting to a second window.
    if ws.len() + 2 >= prec + span {
        let mut buf = ws.to_vec();
        buf.extend_from_slice(&[near, h]);
        let (acc, work) = buf.split_at(prec + span);
        b.begin();
        super::lehmer_inv::top_window(b, acc, r, y, 256 - prec, false, c0, c0, work, dirty, acc.len());
        let rec = b.end();
        b.play(&rec, false);
        let mut test = gate.to_vec();
        test.extend_from_slice(&acc[prec..]);
        for &v in &acc[prec..] { b.x(v); }
        mcx_pool(b, &test, out, &[c0], dirty);
        for &v in &acc[prec..] { b.x(v); }
        b.play(&rec, true);
        return;
    }
    // A coarse signed triangle has at most one discarded unit per
    // row. Reserve five low bits for that error, then one more for
    // the sign of the refined difference from the threshold.
    let w = ws.len() - span;
    let sign = prec - w + 6;
    assert!(w > 5 && sign < ws.len());
    let mut band = ws[5..w].to_vec();
    band.extend_from_slice(&ws[w + 1..]);
    b.begin();
    top_prod_acc_signed_zero_out(b, ws, r, y, 256 - w, false, c0, h, &[], dirty);
    let first = b.end();
    b.begin();
    b.play(&first, false);
    for &v in &ws[w + 1..] { b.x(v); }
    for &v in &ws[5..w] { b.cx(ws[w], v); }
    mcx_pool(b, &band, near, &[c0, h], dirty);
    for &v in &ws[5..w] { b.cx(ws[w], v); }
    for &v in &ws[w + 1..] { b.x(v); }
    let marked = b.end();
    b.play(&marked, false);
    let mut far = gate.to_vec();
    far.push(near);
    far.extend_from_slice(&ws[w..]);
    for &v in &far[gate.len()..] { b.x(v); }
    mcx_pool(b, &far, out, &[c0, h], dirty);
    for &v in &far[gate.len()..] { b.x(v); }
    b.play(&first, true);
    b.begin();
    top_prod_acc_signed_zero_out(b, &ws[..=sign], r, y, 256 - prec, false, c0, h, &ws[sign + 1..], dirty);
    let second = b.end();
    b.play(&second, false);
    let mut close = gate.to_vec();
    close.extend_from_slice(&[near, ws[sign]]);
    mcx_pool(b, &close, out, &[c0, h], dirty);
    b.play(&second, true);
    b.play(&first, false);
    b.play(&marked, true);
}
