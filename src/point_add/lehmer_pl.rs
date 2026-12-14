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
    add_const_u64, add_mod2k_c, barrel_rot, cadd_fast, check_t_next0_fits_inplace, clz_probe,
    csub_fast, div_odd_signed, div_odd_small_exact, div_rem_fixed, div_rem_inv, div_rem_nr,
    div_rem_nr_inv, div_rem_nr_inv_with_pad, div_rem_nr_with_pad, erase_q_via_lincomb, ge_probe,
    map_cp_fast, map_cp_fast_g, mul_odd_signed, mul_odd_small_exact, neg_mod2k, nz_probe,
    qy_to_tj_fast_g, step0_predict_q0, step0_predict_q0_fused, sub_mod2k_c, top_prod_acc,
    top_prod_acc_signed, uncompute_ac_from_bd, v2_probe, v2_probe_g, ColSpec,
};
use super::mask::{ge_const, mcx_dirty};
use crate::circuit::QubitId;

/// Target peak qubit cap for adaptive clean `andc`/`anc` pool sizing.
pub const LEHMER_Q_CAP: usize = 685;

#[inline]
fn extra_pool(b: &B, cap: usize, reserve: usize, max_extra: usize) -> usize {
    cap.saturating_sub(b.live as usize + reserve).min(max_extra)
}

/// Exact Fibonacci upper bound on `bl(e_s)` at Lehmer step `s` inside a `B`-bit macro-block:
/// `t_{j+1+s} >= F_{s+1} * Tprev` and `t_{j+2+s} = q_s * t_{j+1+s} + t_{j+s} < 2^B * Tprev`,
/// with `0 <= dw_s <= u_s => e_s = dw_s // v_s <= u_s // v_s = q_s <= (2^B - 1 - F_s) / F_{s+1}`.
#[inline]
fn fib_e_bits(b_step: usize, s: usize) -> usize {
    const FIB: [usize; 12] = [0, 1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89];
    let f_prev = if s == 0 { 0 } else { FIB[s.min(11)] };
    let f_cur = FIB[(s + 1).min(11)];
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
    let use_nr = (b.live as usize + w + 2) <= LEHMER_Q_CAP;
    let nr_pad = if use_nr { b.alloc_n(w + 2) } else { vec![] };

    b.begin();
    for i in 0..w { b.cx(a_reg[i], u[i]); }
    for (i, &q) in b_reg.iter().enumerate() { if i < w { b.cx(q, v[i]); } }
    b.x(d_p[0]);

    for s in 0..max_steps {
        nz_probe(b, &v, ok[s], None, dirty);
        if use_nr {
            div_rem_nr_with_pad(b, &u, &v, &q_tmp, Some(ok[s]), c0, h, pool, dirty, &nr_pad);
        } else {
            div_rem_fixed(b, &u, &v, &q_tmp, Some(ok[s]), c0, h, pool, dirty);
        }
        cswap_regs(b, ok[s], &u, &v);
        if s == 0 {
            cswap_regs(b, ok[0], &b_p, &q_tmp);
        } else if s == 1 {
            let mut d_ctrls = Vec::with_capacity(w);
            d_ctrls.push(ok[1]);
            for &q in &d_p[1..] { b.x(q); d_ctrls.push(q); }
            mcx_dirty(b, &d_ctrls, tmp, dirty);
            for &q in &d_p[1..] { b.x(q); }
            b.cx(tmp, b_p[0]);
            if use_nr {
                div_rem_nr_inv_with_pad(b, &b_p, &d_p, &q_tmp, Some(ok[1]), c0, h, pool, dirty, &nr_pad);
            } else {
                div_rem_inv(b, &b_p, &d_p, &q_tmp, Some(ok[1]), c0, h, pool, dirty);
            }
            add_const_u64(b, &b_p, 1, Some(tmp), false, dirty);
            let mut d_ctrls2 = Vec::with_capacity(w);
            d_ctrls2.push(ok[1]);
            for &q in &d_p[1..] { b.x(q); d_ctrls2.push(q); }
            mcx_dirty(b, &d_ctrls2, tmp, dirty);
            for &q in &d_p[1..] { b.x(q); }
        } else {
            if use_nr {
                div_rem_nr_inv_with_pad(b, &b_p, &d_p, &q_tmp, Some(ok[s]), c0, h, pool, dirty, &nr_pad);
            } else {
                div_rem_inv(b, &b_p, &d_p, &q_tmp, Some(ok[s]), c0, h, pool, dirty);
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
    let _ = step0_payload_advance_core(
        b, r_reg, tm1, tj, p_reg, Some(l_pad), 0, tprev, ti, q0_bits,
        step0_ok, sign_lane, tie_mode, c0, h, pool, dirty_d, dirty_l,
    );
}

/// Core Step 0 payload advance supporting deferred `l_pad` allocation AFTER `d_hi` is freed
/// (`l_pad_ext = None, defer_lpad_len > 0` returns the newly allocated `l_pad` holding overflow bits of `|L_j|`).
fn step0_payload_advance_core(
    b: &mut B,
    r_reg: &[QubitId],
    tm1: &[QubitId],
    tj: &[QubitId],
    p_reg: &[QubitId],
    l_pad_ext: Option<&[QubitId]>,
    defer_lpad_len: usize,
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
) -> Vec<QubitId> {
    let a_len = 256 - tprev;
    let b_len = tj.len();
    let l_sign = p_reg[258];

    // 0. Hoist low_euclid_parity_probe BEFORE e_j allocation (saves 23 Q at peak!)
    let use_low_probe = tie_mode == TieMode::ExactFromLowProbe || tie_mode == TieMode::Step0LowProbeOnly;
    let tie_q = if use_low_probe { Some(b.alloc()) } else { None };
    if let Some(tq) = tie_q {
        // tq = [j is odd] = 1 ^ ((j - 1) & 1)
        b.x(tq);
        low_euclid_parity_probe(b, tj, tm1, tq, c0, h, pool, dirty_l);
    }

    // 1. Divide d_{j-1} by r_j -> d_j (< r_j < 2^{a_len}) and e_j (when step0_ok == 1)!
    // Allocate e_j AFTER lzt/cmp/do_sw are freed -> saves -7 Q at peak!
    let e_j = if tprev == 0 {
        let e_j = b.alloc_n(q0_bits);
        let nr_need = (r_reg.len() + q0_bits).saturating_sub(256) + 2;
        if b.live as usize + nr_need.saturating_sub(pool.len()) <= LEHMER_Q_CAP {
            div_rem_nr(b, &p_reg[0..256], r_reg, &e_j, Some(step0_ok), c0, h, pool, dirty_d);
        } else {
            div_rem_fixed(b, &p_reg[0..256], r_reg, &e_j, Some(step0_ok), c0, h, pool, dirty_d);
        }
        e_j
    } else {
        let lzt_max = (q0_bits).min(b_len.saturating_sub(1)).min(30);
        let lzt_w = if lzt_max <= 15 { 4usize } else { 5usize };
        let lzt = b.alloc_n(lzt_w);
        let d_hi = b.alloc_n(lzt_max + 1);
        let cmp = b.alloc();
        let do_sw = b.alloc();
        let ge_chain = b.alloc_n(lzt_w - 1);

        b.begin();
        clz_probe(b, tj, &lzt, lzt_max, cmp, dirty_l);
        let clz_rec = b.end();
        b.play(&clz_rec, false);

        for k in 0..=lzt_max {
            if a_len + k >= 258 { break; }
            ge_const(b, &lzt, k as isize, cmp, &ge_chain);
            b.and_c(step0_ok, cmp, do_sw);
            cswap_bit(b, do_sw, p_reg[a_len + k], d_hi[k]);
            b.and_u(step0_ok, cmp, do_sw);
            ge_const(b, &lzt, k as isize, cmp, &ge_chain);
        }

        b.play(&clz_rec, true);
        b.free_n(&ge_chain);
        b.free(do_sw);
        b.free(cmp);
        b.free_n(&lzt);

        let e_j = b.alloc_n(q0_bits);
        let mut d_full: Vec<QubitId> = Vec::with_capacity(a_len + d_hi.len());
        d_full.extend_from_slice(&p_reg[0..a_len]);
        d_full.extend_from_slice(&d_hi);
        let nr_need = (r_reg.len() + q0_bits).saturating_sub(d_full.len()) + 2;
        if b.live as usize + nr_need.saturating_sub(pool.len()) <= LEHMER_Q_CAP {
            div_rem_nr(b, &d_full, r_reg, &e_j, Some(step0_ok), c0, h, pool, dirty_d);
        } else {
            div_rem_fixed(b, &d_full, r_reg, &e_j, Some(step0_ok), c0, h, pool, dirty_d);
        }

        b.free_n(&d_hi);
        e_j
    };

    // Allocate deferred l_pad NOW (after d_hi is freed -> saves -q0_bits Q at peak!)
    let l_pad_owned = if l_pad_ext.is_none() {
        b.alloc_n(defer_lpad_len)
    } else {
        vec![]
    };
    let l_pad_ref: &[QubitId] = l_pad_ext.unwrap_or(&l_pad_owned);

    // l_work: [p[257], p[256], ..., p[256-tprev], l_pad[0..b_step]], len = tprev + 2 + b_step = ti + 2
    let mut l_work: Vec<QubitId> = Vec::with_capacity(ti + 2);
    for k in 0..(tprev + 2) {
        l_work.push(p_reg[257 - k]);
    }
    l_work.extend_from_slice(l_pad_ref);
    assert_eq!(l_work.len(), ti + 2);

    // 2. Update L_{j-1} -> L_j AND erase e_j -> |0> in ONE div_rem_inv!
    // l_ext = [l_work[0..ti+2], l_sign] (len ti + 3, two's complement!)
    let mut l_ext: Vec<QubitId> = Vec::with_capacity(ti + 3);
    l_ext.extend_from_slice(&l_work);
    l_ext.push(l_sign);

    let g_tmp_owned = if pool.is_empty() { Some(b.alloc()) } else { None };
    let g_tmp = g_tmp_owned.unwrap_or_else(|| pool[0]);
    let e_nz = b.alloc();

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
        csub_fast(b, step0_ok, &l_ext, tm1, ti + 3, c0, h, pool, dirty_l);
    }
    cadd_fast(b, step0_ok, &l_ext, tj, ti + 3, c0, h, pool, dirty_l);
    match tie_mode {
        TieMode::ExactFromParity => {
            b.x(sign_lane);
            b.and_c(step0_ok, sign_lane, g_tmp);
            add_const_u64(b, &l_ext, 1, Some(g_tmp), true, dirty_l);
            b.and_u(step0_ok, sign_lane, g_tmp);
            b.x(sign_lane);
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
    // Use non-restoring div_rem_nr_inv when pad fits LEHMER_Q_CAP, else zero-pad restoring div_rem_inv!
    let nr_inv_need = (tj.len() + e_j.len()).saturating_sub(ti + 2) + 2;
    if b.live as usize + nr_inv_need.saturating_sub(pool.len()) <= LEHMER_Q_CAP {
        div_rem_nr_inv(b, &l_ext[..ti + 2], tj, &e_j, Some(e_nz), c0, h, pool, dirty_l);
    } else {
        div_rem_inv(b, &l_ext[..ti + 2], tj, &e_j, Some(e_nz), c0, h, pool, dirty_l);
    }

    // Uncompute e_nz = step0_ok & !l_ext[msb] & [l_ext[..ti+2] >= tj]!
    b.x(l_ext[ti + 2]);
    b.and_c(step0_ok, l_ext[ti + 2], g_tmp);
    ge_probe(b, &l_ext[..ti + 2], tj, e_nz, Some(g_tmp), c0, dirty_l);
    b.and_u(step0_ok, l_ext[ti + 2], g_tmp);
    b.x(l_ext[ti + 2]);

    // Reverse w0_prep: restores L_j into canonical signed-magnitude (l_work, l_sign)!
    b.play(&w0_prep, true);

    b.free(e_nz);
    if let Some(gt) = g_tmp_owned { b.free(gt); }
    b.free_n(&e_j);
    if let Some(tq) = tie_q {
        low_euclid_parity_probe(b, tj, tm1, tq, c0, h, pool, dirty_l);
        b.x(tq);
        b.free(tq);
    }
    l_pad_owned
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
    let p_ex = b.alloc_n(extra_pool(b, LEHMER_Q_CAP, 0, 64).max(2));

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
        for (k, &qk) in q0.iter().enumerate() {
            if k >= y_div_len { break; }
            let nm = a_len.min(y_div_len - k);
            cadd_fast(b, qk, &y_div[k..], &r_sl[..nm], y_div_len, c0, h, &add_pool, dirty);
        }
    } else {
        // NOTE: `y_v2` is NOT guaranteed |0> on inactive shots; `div_rem_nr_inv` only needs 2 wires from `p_ex`!
        for (k, &qk) in q0.iter().enumerate() {
            if k >= y_div_len { break; }
            let nm = a_len.min(y_div_len - k);
            csub_fast(b, qk, &y_div[k..], &r_sl[..nm], y_div_len, c0, h, &p_ex, dirty);
        }
        div_rem_nr_inv(b, &y_div, r_sl, q0, gate, c0, h, &p_ex, dirty);
    }
    b.play(&mcp_rec, true);

    b.free_n(&p_ex);
    b.free(one_c);
    b.free(tmp);
    b.free_n(&ez);
    b.free_n(&y_v2);
    b.free_n(&y_pad);
}

/// Unsigned bias-compensated gated `top_prod_acc` using fast `cadd_fast`/`csub_fast` (3.5x fewer T than `sub_mod2k_c`!).
fn top_prod_acc_gated_u(
    b: &mut B,
    out: &[QubitId],
    a: &[QubitId],
    b_reg: &[QubitId],
    s_shift: usize,
    sub: bool,
    gate: Option<QubitId>,
    g_and: QubitId,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    let ol = out.len();
    let mut rows = 0usize;
    for (k, &bk) in b_reg.iter().enumerate() {
        if k + a.len() <= s_shift { continue; }
        let ia_lo = s_shift.saturating_sub(k);
        let out_lo = (k + ia_lo).saturating_sub(s_shift);
        if out_lo >= ol || ia_lo >= a.len() { continue; }
        let nm = (a.len() - ia_lo).min(ol - out_lo);
        if ia_lo > 0 { rows += 1; }
        match gate {
            None => {
                if sub {
                    csub_fast(b, bk, &out[out_lo..], &a[ia_lo..ia_lo + nm], ol - out_lo, c0, h, pool, dirty);
                } else {
                    cadd_fast(b, bk, &out[out_lo..], &a[ia_lo..ia_lo + nm], ol - out_lo, c0, h, pool, dirty);
                }
            }
            Some(g) => {
                b.and_c(g, bk, g_and);
                if sub {
                    csub_fast(b, g_and, &out[out_lo..], &a[ia_lo..ia_lo + nm], ol - out_lo, c0, h, pool, dirty);
                } else {
                    cadd_fast(b, g_and, &out[out_lo..], &a[ia_lo..ia_lo + nm], ol - out_lo, c0, h, pool, dirty);
                }
                b.and_u(g, bk, g_and);
            }
        }
    }
    let bias = ((rows + 2) / 4) as u64;
    if bias > 0 {
        add_const_u64(b, out, bias, gate, sub, dirty);
    }
}

/// Constant-`c=1, m_par=1` specialization of `map_cp_fast`: `z <- (p - z * x_new) / y (mod 2^L)`
/// without allocating a `one_c` qubit (`-1 Q` at midpoint Stage 3.1!).
fn map_cp_fast_const1(
    b: &mut B,
    z: &[QubitId],
    x_new: &[QubitId],
    y: &[QubitId],
    emax: usize,
    tail: usize,
    ez: &[QubitId],
    tmp: QubitId,
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    assert!(z.len() <= 256);
    // 1. z <- z * x_new (mod 2^L)
    let ex_lim = emax.min(x_new.len() - 1);
    b.begin();
    v2_probe(b, &x_new[..ex_lim + 1], ez, ex_lim, tmp, dirty);
    let px = b.end();
    b.play(&px, false);
    barrel_rot(b, x_new, ez, true);
    barrel_rot(b, z, ez, false);
    mul_odd_signed(b, z, x_new, tail, tmp, c0, h, pool, dirty);
    barrel_rot(b, x_new, ez, false);
    b.play(&px, true);

    // 2. z <- p - z (mod 2^L) = -(z + 2^32 + 977) (mod 2^L) since L <= 256!
    neg_mod2k(b, z, None, dirty);
    add_const_u64(b, z, (1u64 << 32) + 977, None, true, dirty);

    // 3. z <- z / y (mod 2^L)
    let ey_lim = emax.min(y.len() - 1);
    b.begin();
    v2_probe(b, &y[..ey_lim + 1], ez, ey_lim, tmp, dirty);
    let py = b.end();
    b.play(&py, false);
    barrel_rot(b, y, ez, true);
    div_odd_signed(b, z, y, tail, tmp, c0, h, pool, dirty);
    barrel_rot(b, z, ez, true);
    barrel_rot(b, y, ez, false);
    b.play(&py, true);
}

/// Low-qubit LSB-to-MSB shifted-mod exact `q_sw` erasure for midpoint Stage 3.2 (ZERO `y_pad`, ZERO `y_v2`!):
/// Outer loop over `k = 0..q0_bits` recycles already-erased `q_sw[0..k]` to grow `acc` precision (`ol_cur`)
/// and pool `p_er`; uses 2-pass `+6`-bit zoom whenever `ol_cur <= 16`!
fn erase_q_sw_shifted_mod(
    b: &mut B,
    y_sl: &[QubitId], // r_{j+1} (128)
    r_sl: &[QubitId], // t_j (128)
    q_sl: &[QubitId], // r_j (128)
    q_sw: &[QubitId], // q0_bits <= 18
    b_sw: QubitId,    // 1 means active (delta == 0), 0 means inactive (q_sw == 0)
    _ol_hint: usize,
    c0: QubitId,
    h: QubitId,
    dirty: &[QubitId],
) {
    let q0_bits = q_sw.len();
    let lz_lim = if q0_bits <= 15 { 15usize } else { 17usize };
    let lz_w = if lz_lim <= 15 { 4usize } else { 5usize };
    let lz = b.alloc_n(lz_w);
    let g_and = b.alloc();

    // 1. Compute lz = (clz(r_j) + clz(t_j)) mod 2^{lz_w} using temp lz2 freed before acc!
    // IMPORTANT: `clz_probe` is a forward counter, so ALWAYS uncompute via `b.play(&rec, true)`!
    let prev_allow = b.allow_rec_free;
    b.allow_rec_free = true;
    let lz_step = |b: &mut B, inv: bool| {
        let lz2 = b.alloc_n(lz_w);
        b.begin();
        clz_probe(b, q_sl, &lz, lz_lim, g_and, dirty);
        let clz_q = b.end();
        b.begin();
        clz_probe(b, r_sl, &lz2, lz_lim, g_and, dirty);
        let clz_r = b.end();
        if !inv {
            b.play(&clz_q, false);
            b.play(&clz_r, false);
            add_mod2k_c(b, &lz, &lz2, None, g_and, dirty);
            b.play(&clz_r, true);
        } else {
            b.play(&clz_r, false);
            sub_mod2k_c(b, &lz, &lz2, None, g_and, dirty);
            b.play(&clz_r, true);
            b.play(&clz_q, true);
        }
        b.free_n(&lz2);
    };
    lz_step(b, false);

    // 2. Allocate base workspace up to LEHMER_Q_CAP and erase q_sw[k] OUTER k=0..q0_bits,
    //    recycling guaranteed-|0> q_sw[0..k] into acc (up to ol=22) and p_er!
    let avail = LEHMER_Q_CAP.saturating_sub(b.live as usize).max(14);
    let base_ws = b.alloc_n(avail.min(40));

    let run_acc = |b: &mut B, acc: &[QubitId], p_er: &[QubitId], s_shift: usize, k: usize, k_lim: usize| {
        let ol = acc.len();
        let p_top: u64 = if 256 - s_shift >= ol {
            (1u64 << ol) - 1
        } else {
            (1u64 << (256 - s_shift)) - 1
        };
        for bit in 0..ol {
            if ((p_top >> bit) & 1) == 1 { b.x(acc[bit]); }
        }
        top_prod_acc_gated_u(b, acc, y_sl, r_sl, s_shift, true, None, g_and, c0, h, p_er, dirty);
        top_prod_acc_gated_u(b, acc, q_sl, r_sl, s_shift - k, true, None, g_and, c0, h, p_er, dirty);
        for m in (k + 1)..k_lim {
            top_prod_acc_gated_u(b, acc, q_sl, r_sl, s_shift - m, true, Some(q_sw[m]), g_and, c0, h, p_er, dirty);
        }
    };

    for k in 0..q0_bits {
        // Free clean qubits available at step k: base_ws + already-erased q_sw[0..k]
        let mut clean: Vec<QubitId> = Vec::with_capacity(base_ws.len() + k);
        clean.extend_from_slice(&base_ws);
        clean.extend_from_slice(&q_sw[..k]);

        let lz_min = k.saturating_sub(1);
        for lz_val in lz_min..=lz_lim {
            let k_lim = q0_bits.min(lz_val + 2);
            if k >= k_lim { continue; }
            // Run zoom on (clean<=19 && lz<=6) OR (clean<=16 && lz<=15) -> kills all k<=4 and high-lz k<=2 misses!
            let use_zoom = (clean.len() <= 19 && lz_val <= 6) || (clean.len() <= 16 && lz_val <= 15);
            let (near_opt, ol_cur, p_er_start) = if use_zoom {
                let near = clean[0];
                let ol = (clean.len() - 1).min(18);
                (Some(near), ol, 1 + ol)
            } else {
                let ol = clean.len().min(22);
                (None, ol, ol)
            };
            let acc_start = if use_zoom { 1 } else { 0 };
            let acc = &clean[acc_start..acc_start + ol_cur];
            let p_er = &clean[p_er_start..];
            let s_shift = (256 - lz_val + k) - (ol_cur - 1);

            if let Some(near) = near_opt {
                // 2-pass zoom (+6 bits at ol=13, +7 bits at ol>=14) when |acc1| < 32 (mod 2^{ol_cur})!
                let z_sh = if ol_cur <= 13 { 6usize } else { 7usize };
                b.begin();
                run_acc(b, acc, p_er, s_shift, k, k_lim);
                let prep1 = b.end();
                b.begin();
                run_acc(b, acc, p_er, s_shift - z_sh, k, k_lim);
                let prep2 = b.end();

                let flip_near = |b: &mut B| {
                    // near ^= [acc[5..ol_cur] == all-0s] ^ [acc[5..ol_cur] == all-1s] (disjoint!)
                    let hi = &acc[5..ol_cur];
                    mcx_dirty(b, hi, near, dirty);
                    for &q in hi { b.x(q); }
                    mcx_dirty(b, hi, near, dirty);
                    for &q in hi { b.x(q); }
                };

                b.play(&prep1, false);
                flip_near(b);
                // Coarse flip iff b_sw & [lz == lz_val] & !near & !acc[ol_cur - 1]
                let mut ctrls = Vec::with_capacity(lz_w + 3);
                ctrls.push(b_sw);
                for bit in 0..lz_w {
                    if ((lz_val >> bit) & 1) == 0 { b.x(lz[bit]); }
                    ctrls.push(lz[bit]);
                }
                b.x(near);
                ctrls.push(near);
                b.x(acc[ol_cur - 1]);
                ctrls.push(acc[ol_cur - 1]);
                mcx_dirty(b, &ctrls, q_sw[k], dirty);
                b.x(acc[ol_cur - 1]);
                b.x(near);
                for bit in 0..lz_w {
                    if ((lz_val >> bit) & 1) == 0 { b.x(lz[bit]); }
                }
                b.play(&prep1, true);

                // Zoom pass: fine flip iff b_sw & [lz == lz_val] & near & !acc2[ol_cur - 1]
                b.play(&prep2, false);
                let mut ctrls2 = Vec::with_capacity(lz_w + 3);
                ctrls2.push(b_sw);
                for bit in 0..lz_w {
                    if ((lz_val >> bit) & 1) == 0 { b.x(lz[bit]); }
                    ctrls2.push(lz[bit]);
                }
                ctrls2.push(near);
                b.x(acc[ol_cur - 1]);
                ctrls2.push(acc[ol_cur - 1]);
                mcx_dirty(b, &ctrls2, q_sw[k], dirty);
                b.x(acc[ol_cur - 1]);
                for bit in 0..lz_w {
                    if ((lz_val >> bit) & 1) == 0 { b.x(lz[bit]); }
                }
                b.play(&prep2, true);

                // Uncompute near from prep1
                b.play(&prep1, false);
                flip_near(b);
                b.play(&prep1, true);
            } else {
                b.begin();
                run_acc(b, acc, p_er, s_shift, k, k_lim);
                let prep = b.end();

                b.play(&prep, false);
                let mut ctrls = Vec::with_capacity(lz_w + 2);
                ctrls.push(b_sw);
                for bit in 0..lz_w {
                    if ((lz_val >> bit) & 1) == 0 { b.x(lz[bit]); }
                    ctrls.push(lz[bit]);
                }
                b.x(acc[ol_cur - 1]);
                ctrls.push(acc[ol_cur - 1]);
                mcx_dirty(b, &ctrls, q_sw[k], dirty);
                b.x(acc[ol_cur - 1]);
                for bit in 0..lz_w {
                    if ((lz_val >> bit) & 1) == 0 { b.x(lz[bit]); }
                }
                b.play(&prep, true);
            }
        }
    }
    b.free_n(&base_ws);

    lz_step(b, true);
    b.allow_rec_free = prev_allow;
    b.free(g_and);
    b.free_n(&lz);
}

/// Single-register MSB-to-LSB binary search for Step 0 quotient (`b_step == 1` tight tail):
/// Maps `(y_sl = t_{j-1}, q0 = 0) -> (y_sl = t_{j-1} + q_trial * t_j, q0 = q_trial)` where
/// `q_trial = min(q_j, floor((2^{ti} - 1 - t_{j-1}) / t_j))`, using `ovf = q_sl[tprev]` (guaranteed `|0>` on entry!).
/// Recycles unwritten `q0[0..k]` (guaranteed `|0>`) into `acc` + Gidney pool at each step `k`,
/// and uses 2-pass `+7`-bit zoom whenever `clean.len() <= 21` (`w_acc <= 20`)!
fn step0_binary_compute(
    b: &mut B,
    r_sl: &[QubitId],
    y_sl: &[QubitId], // len ti = tprev + 1
    q_sl: &[QubitId], // len ti = tprev + 1; q_sl[..tprev] = t_j, q_sl[tprev] == |0> used as ovf!
    q0: &[QubitId],
    fits: QubitId,
    try_ok: QubitId,
    ws: &[QubitId],   // clean workspace (len >= 16)
    c0: QubitId,
    h: QubitId,
    dirty: &[QubitId],
) {
    let ti = y_sl.len();
    let tprev = ti - 1;
    let tj = &q_sl[..tprev];
    let ovf = q_sl[tprev];
    let q0_bits = q0.len();

    let mut y_ext = Vec::with_capacity(ti + 1);
    y_ext.extend_from_slice(y_sl);
    y_ext.push(ovf);

    for k in (0..q0_bits).rev() {
        if k >= ti { continue; }
        let nm = tprev.min(ti - k);

        // Clean qubits at bit k: ws + unwritten q0[0..k] (all guaranteed |0>!)
        let mut clean: Vec<QubitId> = Vec::with_capacity(ws.len() + k);
        clean.extend_from_slice(ws);
        clean.extend_from_slice(&q0[..k]);

        let use_zoom = clean.len() <= 21 || (clean.len() <= 25 && k <= 1);
        let (near_opt, w_acc, pool_start) = if use_zoom {
            let near = clean[0];
            let wa = (clean.len() - 2).clamp(14, 23);
            (Some(near), wa, 1 + wa + 1)
        } else {
            let wa = (clean.len() - 1).clamp(21, 26);
            (None, wa, wa + 1)
        };
        let acc_start = if use_zoom { 1 } else { 0 };
        let acc = &clean[acc_start..acc_start + w_acc + 1];
        let pool = &clean[pool_start..];
        let mut tp_pool = Vec::with_capacity(pool.len() + 1);
        tp_pool.push(try_ok);
        tp_pool.extend_from_slice(pool);

        // 1. fits = [tj[ti - k .. tprev] == 0]
        if k <= 1 {
            b.x(fits);
        } else {
            let hi_sl = &tj[ti - k..tprev];
            for &q in hi_sl { b.x(q); }
            mcx_dirty(b, hi_sl, fits, dirty);
            for &q in hi_sl { b.x(q); }
        }
        // 2. Trial add: y_ext[k..] += fits * tj[..nm] (uses full clean workspace for Gidney carries!)
        cadd_fast(b, fits, &y_ext[k..], &tj[..nm], ti + 1 - k, c0, h, &clean, dirty);
        // 3. Compute acc = top(r_sl * y_sl) using &[try_ok, pool...] (try_ok == |0> -> 0 extra allocs!)
        b.begin();
        top_prod_acc_signed(b, acc, r_sl, y_sl, 256 - w_acc, false, c0, h, &tp_pool, dirty);
        let p_rec = b.end();

        if let Some(near) = near_opt {
            // 2-pass +7-bit zoom when |acc1 - 2^{w_acc}| < 32!
            b.begin();
            top_prod_acc_signed(b, acc, r_sl, y_sl, 256 - (w_acc + 7), false, c0, h, &tp_pool, dirty);
            let p_rec2 = b.end();

            let flip_near = |b: &mut B| {
                b.x(acc[w_acc]);
                mcx_dirty(b, &acc[5..=w_acc], near, dirty);
                b.x(acc[w_acc]);
                for &q in &acc[5..w_acc] { b.x(q); }
                mcx_dirty(b, &acc[5..=w_acc], near, dirty);
                for &q in &acc[5..w_acc] { b.x(q); }
            };

            b.play(&p_rec, false);
            flip_near(b);
            b.x(ovf);
            b.x(near);
            b.x(acc[w_acc]);
            mcx_dirty(b, &[fits, ovf, near, acc[w_acc]], q0[k], dirty);
            b.x(acc[w_acc]);
            b.x(near);
            b.x(ovf);
            b.play(&p_rec, true);

            b.play(&p_rec2, false);
            b.x(ovf);
            mcx_dirty(b, &[fits, ovf, near, acc[w_acc]], q0[k], dirty);
            b.x(ovf);
            b.play(&p_rec2, true);

            b.play(&p_rec, false);
            flip_near(b);
            b.play(&p_rec, true);
        } else {
            b.play(&p_rec, false);
            // 4. try_ok = fits & !ovf; q0[k] ^= try_ok & !acc[w_acc]; uncompute try_ok
            b.x(ovf);
            b.and_c(fits, ovf, try_ok);
            b.x(ovf);
            b.x(acc[w_acc]);
            b.ccx(try_ok, acc[w_acc], q0[k]);
            b.x(acc[w_acc]);
            b.x(ovf);
            b.and_u(fits, ovf, try_ok);
            b.x(ovf);
            // 5. Uncompute acc
            b.play(&p_rec, true);
        }

        // 6. Undo add iff fits & !q0[k] (restores ovf -> |0> unconditionally!)
        b.x(q0[k]);
        b.and_c(fits, q0[k], try_ok);
        b.x(q0[k]);
        csub_fast(b, try_ok, &y_ext[k..], &tj[..nm], ti + 1 - k, c0, h, &clean, dirty);
        b.x(q0[k]);
        b.and_u(fits, q0[k], try_ok);
        b.x(q0[k]);
        // 7. Uncompute fits
        if k <= 1 {
            b.x(fits);
        } else {
            let hi_sl = &tj[ti - k..tprev];
            for &q in hi_sl { b.x(q); }
            mcx_dirty(b, hi_sl, fits, dirty);
            for &q in hi_sl { b.x(q); }
        }
    }
}

/// Computes `step0_ok ^= !((y_sl + tj >= 2^{ti}) & (r_sl * (y_sl + tj) < p))` after `step0_binary_compute`,
/// leaving `(y_sl, q_sl, ws, try_ok)` unchanged. Uses 2-pass `+7`-bit zoom whenever `ws.len() <= 22`.
fn step0_binary_ok(
    b: &mut B,
    r_sl: &[QubitId],
    y_sl: &[QubitId],
    q_sl: &[QubitId],
    step0_ok: QubitId,
    try_ok: QubitId,
    ws: &[QubitId],
    c0: QubitId,
    h: QubitId,
    dirty: &[QubitId],
) {
    let ti = y_sl.len();
    let tprev = ti - 1;
    let tj = &q_sl[..tprev];
    let ovf = q_sl[tprev];

    let use_zoom = ws.len() <= 22;
    let (near_opt, w_acc, pool_start) = if use_zoom {
        let near = ws[0];
        let wa = (ws.len() - 2).clamp(14, 20);
        (Some(near), wa, 1 + wa + 1)
    } else {
        let wa = (ws.len() - 1).clamp(22, 26);
        (None, wa, wa + 1)
    };
    let acc_start = if use_zoom { 1 } else { 0 };
    let acc = &ws[acc_start..acc_start + w_acc + 1];
    let pool = &ws[pool_start..];

    let mut y_ext = Vec::with_capacity(ti + 1);
    y_ext.extend_from_slice(y_sl);
    y_ext.push(ovf);

    let mut tp_pool = Vec::with_capacity(pool.len() + 1);
    tp_pool.push(try_ok);
    tp_pool.extend_from_slice(pool);

    b.begin();
    b.x(try_ok);
    cadd_fast(b, try_ok, &y_ext, tj, ti + 1, c0, h, ws, dirty);
    b.x(try_ok);
    let add_rec = b.end();

    b.play(&add_rec, false);
    b.x(step0_ok);

    b.begin();
    top_prod_acc_signed(b, acc, r_sl, &y_ext, 256 - w_acc, false, c0, h, &tp_pool, dirty);
    let p_rec = b.end();

    if let Some(near) = near_opt {
        b.begin();
        top_prod_acc_signed(b, acc, r_sl, &y_ext, 256 - (w_acc + 7), false, c0, h, &tp_pool, dirty);
        let p_rec2 = b.end();

        let flip_near = |b: &mut B| {
            b.x(acc[w_acc]);
            mcx_dirty(b, &acc[5..=w_acc], near, dirty);
            b.x(acc[w_acc]);
            for &q in &acc[5..w_acc] { b.x(q); }
            mcx_dirty(b, &acc[5..=w_acc], near, dirty);
            for &q in &acc[5..w_acc] { b.x(q); }
        };

        b.play(&p_rec, false);
        flip_near(b);
        b.x(near);
        b.x(acc[w_acc]);
        mcx_dirty(b, &[ovf, near, acc[w_acc]], step0_ok, dirty);
        b.x(acc[w_acc]);
        b.x(near);
        b.play(&p_rec, true);

        b.play(&p_rec2, false);
        mcx_dirty(b, &[ovf, near, acc[w_acc]], step0_ok, dirty);
        b.play(&p_rec2, true);

        b.play(&p_rec, false);
        flip_near(b);
        b.play(&p_rec, true);
    } else {
        b.play(&p_rec, false);
        b.x(acc[w_acc]);
        b.ccx(ovf, acc[w_acc], step0_ok);
        b.x(acc[w_acc]);
        b.play(&p_rec, true);
    }

    b.play(&add_rec, true);
}

/// Advance `(y_sl, q_sl)` and erase `q0 -> |0>` on BOTH `step0_ok == 1` and `step0_ok == 0` shots
/// after `step0_binary_compute` has produced `(y_sl = t_{j-1} + q0 * t_j, q0 = q_trial)`.
fn step0_binary_finish_advance(
    b: &mut B,
    y_sl: &[QubitId],
    q_sl: &[QubitId],
    q0: &[QubitId],
    step0_ok: QubitId,
    y_already_restored: bool,
    c0: QubitId,
    h: QubitId,
    dirty: &[QubitId],
) {
    let ti = y_sl.len();
    let tprev = ti - 1;
    let tj = &q_sl[..tprev];
    let q0_bits = q0.len();
    let p_adv = b.alloc_n(extra_pool(b, LEHMER_Q_CAP, 0, 64).max(1));

    // 1. Restore y_sl = t_{j-1} (keep q0) unless caller already restored it
    if !y_already_restored {
        for k in 0..q0_bits {
            if k >= ti { break; }
            let nm = tprev.min(ti - k);
            csub_fast(b, q0[k], &y_sl[k..], &tj[..nm], ti - k, c0, h, &p_adv, dirty);
        }
    }
    // 2. Advance & erase q0 on step0_ok == 1 via zero-pad restoring div_rem_inv (or NR if fits)
    let nr_need = (tprev + q0_bits).saturating_sub(ti) + 2;
    if b.live as usize + nr_need.saturating_sub(p_adv.len()) <= LEHMER_Q_CAP {
        div_rem_nr_inv(b, y_sl, tj, q0, Some(step0_ok), c0, h, &p_adv, dirty);
    } else {
        div_rem_inv(b, y_sl, tj, q0, Some(step0_ok), c0, h, &p_adv, dirty);
    }
    cswap_regs(b, step0_ok, y_sl, q_sl);

    // 3. Exact erasure of q0 = floor((2^{ti} - 1 - t_{j-1}) / t_j) on step0_ok == 0 shots!
    b.x(step0_ok);
    for &q in y_sl { b.cx(step0_ok, q); }
    for k in 0..q0_bits {
        if k >= ti { break; }
        let nm = tprev.min(ti - k);
        csub_fast(b, q0[k], &y_sl[k..], &tj[..nm], ti - k, c0, h, &p_adv, dirty);
    }
    if b.live as usize + nr_need.saturating_sub(p_adv.len()) <= LEHMER_Q_CAP {
        div_rem_nr_inv(b, y_sl, tj, q0, Some(step0_ok), c0, h, &p_adv, dirty);
    } else {
        div_rem_inv(b, y_sl, tj, q0, Some(step0_ok), c0, h, &p_adv, dirty);
    }
    for &q in y_sl { b.cx(step0_ok, q); }
    b.x(step0_ok);

    b.free_n(&p_adv);
}

/// Complete low-qubit `step0_predict_and_advance_pl` for `b_step == 1`:
/// Keeps `q0` live (1x binary compute!) whenever `q0 + step0_payload_advance` fits `LEHMER_Q_CAP`;
/// otherwise frees `q0` around `step0_payload_advance` (saves `-q0_bits` Q on the last ~15 cols!).
fn step0_binary_and_advance_pl(
    b: &mut B,
    r_reg: &[QubitId],
    y_base: &[QubitId],
    q_reg: &[QubitId],
    p_reg: &[QubitId],
    tprev: usize,
    ti: usize,
    q0_bits: usize,
    step0_ok: QubitId,
    sign_lane: QubitId,
    tie_mode: TieMode,
    c0: QubitId,
    h: QubitId,
    dirty_l: &[QubitId],
) {
    assert_eq!(ti, tprev + 1);
    let a_len = 256 - tprev;
    let b_len = tprev;
    let lzt_max = q0_bits.min(b_len.saturating_sub(1)).min(30);
    let lzt_w = if lzt_max <= 15 { 4usize } else { 5usize };
    let min_p = 1usize;
    let res_pl = (q0_bits + lzt_max + 1).max(lzt_max + 2 * lzt_w + 2);
    let can_keep_q0 = (b.live as usize + q0_bits + min_p + res_pl) <= LEHMER_Q_CAP;

    if can_keep_q0 {
        // Fast 1-pass binary step0: compute q0 & step0_ok, restore y_base, run payload with q0 live, advance & erase!
        let q0 = b.alloc_n(q0_bits);
        {
            let y_ovf_loc = b.alloc_n(1);
            let fits = b.alloc();
            let try_ok = b.alloc();
            let ws_len = LEHMER_Q_CAP.saturating_sub(b.live as usize).clamp(16, 48);
            let ws = b.alloc_n(ws_len);
            let mut y_sl = Vec::with_capacity(ti);
            y_sl.extend_from_slice(y_base);
            y_sl.extend_from_slice(&y_ovf_loc);

            step0_binary_compute(b, r_reg, &y_sl, q_reg, &q0, fits, try_ok, &ws, c0, h, p_reg);
            step0_binary_ok(b, r_reg, &y_sl, q_reg, step0_ok, try_ok, &ws, c0, h, p_reg);
            // Restore y_sl = t_{j-1} (y_ovf_loc -> |0>) while keeping q0!
            for k in 0..q0_bits {
                if k >= ti { break; }
                let nm = tprev.min(ti - k);
                csub_fast(b, q0[k], &y_sl[k..], &q_reg[..nm], ti - k, c0, h, &ws, p_reg);
            }
            b.free_n(&ws);
            b.free(try_ok);
            b.free(fits);
            b.free_n(&y_ovf_loc);
        }
        {
            let mut dirty_d: Vec<QubitId> = Vec::with_capacity(tprev + ti + tprev + 4);
            dirty_d.extend_from_slice(y_base);
            dirty_d.extend_from_slice(q_reg);
            dirty_d.extend_from_slice(&p_reg[a_len..]);
            let d_extra = if dirty_d.len() < q0_bits + 4 { b.alloc_n(q0_bits + 4 - dirty_d.len()) } else { vec![] };
            dirty_d.extend_from_slice(&d_extra);
            let p_pl = b.alloc_n(extra_pool(b, LEHMER_Q_CAP, res_pl, 96).max(min_p));
            let l_pad_local = step0_payload_advance_core(
                b, r_reg, y_base, &q_reg[..b_len], p_reg, None, 1,
                tprev, ti, q0_bits, step0_ok, sign_lane, tie_mode, c0, h, &p_pl, &dirty_d, dirty_l,
            );
            b.free_n(&l_pad_local);
            b.free_n(&p_pl);
            b.free_n(&d_extra);
        }
        {
            let y_ovf_loc = b.alloc_n(1);
            let mut y_sl = Vec::with_capacity(ti);
            y_sl.extend_from_slice(y_base);
            y_sl.extend_from_slice(&y_ovf_loc);
            step0_binary_finish_advance(b, &y_sl, q_reg, &q0, step0_ok, true, c0, h, p_reg);
            b.free_n(&y_ovf_loc);
        }
        b.free_n(&q0);
        return;
    }

    // Ultra-tight path: free q0 BEFORE step0_payload_advance (saves -q0_bits Q at ti = 113..128!)
    {
        let y_ovf_loc = b.alloc_n(1);
        let q0 = b.alloc_n(q0_bits);
        let fits = b.alloc();
        let try_ok = b.alloc();
        let ws_len = LEHMER_Q_CAP.saturating_sub(b.live as usize).clamp(16, 48);
        let ws = b.alloc_n(ws_len);
        let mut y_sl = Vec::with_capacity(ti);
        y_sl.extend_from_slice(y_base);
        y_sl.extend_from_slice(&y_ovf_loc);

        b.begin();
        step0_binary_compute(b, r_reg, &y_sl, q_reg, &q0, fits, try_ok, &ws, c0, h, p_reg);
        let bin_rec = b.end();
        b.play(&bin_rec, false);
        step0_binary_ok(b, r_reg, &y_sl, q_reg, step0_ok, try_ok, &ws, c0, h, p_reg);
        b.play(&bin_rec, true);

        b.free_n(&ws);
        b.free(try_ok);
        b.free(fits);
        b.free_n(&q0);
        b.free_n(&y_ovf_loc);
    }

    // 2. Step 0 payload advance with q0 FREED and l_pad DEFERRED (peak <= 685 Q at ti = 128, q0 = 17!)
    {
        let mut dirty_d: Vec<QubitId> = Vec::with_capacity(tprev + ti + tprev + 4);
        dirty_d.extend_from_slice(y_base);
        dirty_d.extend_from_slice(q_reg);
        dirty_d.extend_from_slice(&p_reg[a_len..]);
        let d_extra = if dirty_d.len() < q0_bits + 4 { b.alloc_n(q0_bits + 4 - dirty_d.len()) } else { vec![] };
        dirty_d.extend_from_slice(&d_extra);

        let p_pl = b.alloc_n(extra_pool(b, LEHMER_Q_CAP, res_pl, 96).max(min_p));
        let l_pad_local = step0_payload_advance_core(
            b, r_reg, y_base, &q_reg[..b_len], p_reg, None, 1,
            tprev, ti, q0_bits, step0_ok, sign_lane, tie_mode, c0, h, &p_pl, &dirty_d, dirty_l,
        );
        b.free_n(&l_pad_local);
        b.free_n(&p_pl);
        b.free_n(&d_extra);
    }

    // 3. Recompute q0 once, advance (y_sl, q_sl) on step0_ok == 1, erase q0 on both branches!
    {
        let y_ovf_loc = b.alloc_n(1);
        let q0 = b.alloc_n(q0_bits);
        let mut y_sl = Vec::with_capacity(ti);
        y_sl.extend_from_slice(y_base);
        y_sl.extend_from_slice(&y_ovf_loc);
        {
            let fits = b.alloc();
            let try_ok = b.alloc();
            let ws_len = LEHMER_Q_CAP.saturating_sub(b.live as usize).clamp(16, 48);
            let ws = b.alloc_n(ws_len);
            step0_binary_compute(b, r_reg, &y_sl, q_reg, &q0, fits, try_ok, &ws, c0, h, p_reg);
            b.free_n(&ws);
            b.free(try_ok);
            b.free(fits);
        }
        step0_binary_finish_advance(b, &y_sl, q_reg, &q0, step0_ok, false, c0, h, p_reg);
        b.free_n(&q0);
        b.free_n(&y_ovf_loc);
    }
}

/// Complete low-qubit Step 0 for no-payload `h_col_256` (`b_step == 1`): only runs `step0_binary_compute` ONCE!
fn step0_binary_256(
    b: &mut B,
    r_sl: &[QubitId],
    y_base: &[QubitId],
    q_sl: &[QubitId],
    q0_bits: usize,
    step0_ok: QubitId,
    c0: QubitId,
    h: QubitId,
    dirty: &[QubitId],
) {
    let ti = q_sl.len();
    let y_ovf_loc = b.alloc_n(1);
    let q0 = b.alloc_n(q0_bits);
    let mut y_sl = Vec::with_capacity(ti);
    y_sl.extend_from_slice(y_base);
    y_sl.extend_from_slice(&y_ovf_loc);
    {
        let fits = b.alloc();
        let try_ok = b.alloc();
        let ws_len = LEHMER_Q_CAP.saturating_sub(b.live as usize).clamp(16, 48);
        let ws = b.alloc_n(ws_len);
        step0_binary_compute(b, r_sl, &y_sl, q_sl, &q0, fits, try_ok, &ws, c0, h, dirty);
        step0_binary_ok(b, r_sl, &y_sl, q_sl, step0_ok, try_ok, &ws, c0, h, dirty);
        b.free_n(&ws);
        b.free(try_ok);
        b.free(fits);
    }
    step0_binary_finish_advance(b, &y_sl, q_sl, &q0, step0_ok, false, c0, h, dirty);
    b.free_n(&q0);
    b.free_n(&y_ovf_loc);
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
    let b_len = tprev.max(1);
    let b_step = ti - tprev;
    let a_len = 256 - tprev;
    let g0 = 2usize;
    let nr_res = if w >= 25 { 12usize } else { 9usize };
    let std_peak = b.live as usize + q0_bits + nr_res + 2 * (w + g0);
    let pl_peak = b.live as usize + q0_bits + b_step + 4 + 2 * q0_bits + 2;
    if b_step == 1 && tprev >= 1 && y_ovf_ext.is_none() && l_pad_ext.is_none() && (std_peak > LEHMER_Q_CAP || pl_peak > LEHMER_Q_CAP) {
        step0_binary_and_advance_pl(
            b, r_reg, y_base, q_reg, p_reg, tprev, ti, q0_bits, step0_ok, sign_lane, tie_mode, c0, h, dirty_l,
        );
        return;
    }

    let q0 = b.alloc_n(q0_bits);
    let y_ovf_need = if y_ovf_ext.is_none() { b_step } else { 0 };
    let fused_res = 2 * (w + g0) + q0_bits + 19 + y_ovf_need;
    let use_fused = (b.live as usize + fused_res) <= LEHMER_Q_CAP;

    if use_fused {
        // Fused single-pass Step 0: computes BOTH step0_ok and q0_act = step0_ok ? q0 : 0 in ONE pass!
        let y_ovf_local = if y_ovf_ext.is_none() { b.alloc_n(b_step) } else { vec![] };
        let y_ovf_ref: &[QubitId] = y_ovf_ext.unwrap_or(&y_ovf_local);
        let p_q0 = b.alloc_n(extra_pool(b, LEHMER_Q_CAP, 2 * (w + g0) + q0_bits + 19, 64));
        step0_predict_q0_fused(
            b, r_reg, y_base, y_ovf_ref, &q_reg[..b_len], ti, w, &q0, step0_ok, c0, h, &p_q0, p_reg,
        );
        b.free_n(&p_q0);
        b.free_n(&y_ovf_local);
    } else {
        // 1. Predict q0
        {
            let p_q0 = b.alloc_n(extra_pool(b, LEHMER_Q_CAP, nr_res + 2 * (w + g0), 64));
            step0_predict_q0(b, r_reg, y_base, &q_reg[..b_len], w, &q0, None, false, c0, h, &p_q0, p_reg);
            b.free_n(&p_q0);
        }

        // 2. Check step0_ok = [t_{j-1} + q0 * t_j < 2^{ti}] in-place (only 7 ancillas + y_ovf!)
        {
            let y_ovf_local = if y_ovf_ext.is_none() { b.alloc_n(b_step) } else { vec![] };
            let y_ovf_ref: &[QubitId] = y_ovf_ext.unwrap_or(&y_ovf_local);
            let p_ck = b.alloc_n(extra_pool(b, LEHMER_Q_CAP, 7, 64));
            check_t_next0_fits_inplace(b, y_base, y_ovf_ref, &q_reg[..b_len], &q0, ti, step0_ok, c0, h, &p_ck, p_reg);
            b.free_n(&p_ck);
            b.free_n(&y_ovf_local);
        }
    }

    // 3. Execute Step 0 payload while y_base == t_{j-1} and q_reg[..b_len] == t_j!
    {
        let l_pad_local = if l_pad_ext.is_none() { b.alloc_n(b_step) } else { vec![] };
        let l_pad_ref: &[QubitId] = l_pad_ext.unwrap_or(&l_pad_local);
        let mut dirty_d: Vec<QubitId> = Vec::with_capacity(tprev + ti + tprev + b_step + 3);
        dirty_d.extend_from_slice(y_base);
        dirty_d.extend_from_slice(q_reg);
        dirty_d.extend_from_slice(&p_reg[a_len..]);
        dirty_d.extend_from_slice(l_pad_ref);
        let d_extra = if dirty_d.len() < q0_bits + 4 { b.alloc_n(q0_bits + 4 - dirty_d.len()) } else { vec![] };
        dirty_d.extend_from_slice(&d_extra);

        let lzt_max = q0_bits.min(b_len.saturating_sub(1)).min(30);
        let lp_res = if tie_mode == TieMode::ExactFromLowProbe { 6 * b_len + 38 } else if tie_mode == TieMode::Step0LowProbeOnly { 5 * b_len + 36 } else { 0 };
        let res_pl = (q0_bits + lzt_max + 2).max(lzt_max + 9).max(lp_res + 4);
        let p_pl = b.alloc_n(extra_pool(b, LEHMER_Q_CAP, res_pl, 96).max(4));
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
        let p_adv = b.alloc_n(extra_pool(b, LEHMER_Q_CAP, 0, 96).max(1));
        let nr_adv_need = (b_len + q0_bits).saturating_sub(ti) + 2;
        if b.live as usize + nr_adv_need.saturating_sub(p_adv.len()) <= LEHMER_Q_CAP {
            div_rem_nr_inv(b, &y_full, &q_reg[..b_len], &q0, Some(step0_ok), c0, h, &p_adv, p_reg);
        } else {
            div_rem_inv(b, &y_full, &q_reg[..b_len], &q0, Some(step0_ok), c0, h, &p_adv, p_reg);
        }
        cswap_regs(b, step0_ok, &y_full, q_reg);
        b.free_n(&p_adv);
        b.free_n(&y_ovf_local);
    }

    // 5. Erase q0 on inactive shots (!step0_ok) ONLY if non-fused path was taken!
    if !use_fused {
        let p_q0 = b.alloc_n(extra_pool(b, LEHMER_Q_CAP, nr_res + 2 * (w + g0), 64));
        b.x(step0_ok);
        step0_predict_q0(b, r_reg, y_base, &q_reg[..b_len], w, &q0, Some(step0_ok), true, c0, h, &p_q0, p_reg);
        b.x(step0_ok);
        b.free_n(&p_q0);
    }
    b.free_n(&q0);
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
    let lzt_max = (if tprev < 64 { 22usize } else if tprev < 92 { 19usize } else { 17usize }).min(b_len.saturating_sub(1));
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
        let p_uv = b.alloc_n(extra_pool(b, LEHMER_Q_CAP, 0, w + lzt_max + guard + 8));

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
        let p_uv = b.alloc_n(extra_pool(b, LEHMER_Q_CAP, 0, w + guard + 8));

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
        let p_uv = b.alloc_n(extra_pool(b, LEHMER_Q_CAP, 0, w + guard + 8));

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

    // Delayed + direct u_ext allocation: compute v_reg (freeing p_buf!), then direct u_ext (-w Q, 2x fewer u top_prod!)
    let v_reg = b.alloc_n(w);
    do_v(b, &v_reg);
    let u_ext = b.alloc_n(w + guard);
    u_prep(b, &u_ext, false);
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
        let u_ge_v = b.alloc();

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
        let th_ovf = b.alloc_n(b_step + 1);
        let mut th_ext = Vec::with_capacity(ti_hi_bits + b_step + 1);
        th_ext.extend_from_slice(th_prev);
        th_ext.extend_from_slice(&th_ovf);

        let p1_extra = b.alloc_n(extra_pool(b, LEHMER_Q_CAP, 0, 32).max(1));
        let mut p1_pool = pool.to_vec();
        p1_pool.extend_from_slice(&p1_extra);
        let pool = &p1_pool;

        b.begin();
        b.cx(step0_ok, d_p[0]);

        for s in 0..m_lim {
            let prev_ok = if s == 0 { step0_ok } else { ok[s - 1] };
            nz_probe(b, &v_reg, v_nz, None, p_reg);
            b.and_c(prev_ok, v_nz, g_run);

            div_rem_fixed(b, &u_reg, &v_reg, &q_tmp, Some(g_run), c0, h, pool, p_reg);
            for (k, &qk) in q_tmp.iter().enumerate() {
                if k < th_ext.len() {
                    let nm = th_cur.len().min(th_ext.len() - k);
                    cadd_fast(b, qk, &th_ext[k..], &th_cur[..nm], th_ext.len(), c0, h, pool, p_reg);
                }
            }

            ge_probe(b, &u_reg, &v_reg, u_ge_v, None, c0, p_reg);
            nz_probe(b, &q_tmp, tmp, None, p_reg);
            let mut ctrls = Vec::with_capacity(3 + th_ovf.len());
            ctrls.push(g_run);
            b.x(u_ge_v); ctrls.push(u_ge_v);
            ctrls.push(tmp);
            for &q in &th_ovf { b.x(q); ctrls.push(q); }
            mcx_dirty(b, &ctrls, ok[s], p_reg);
            for &q in &th_ovf { b.x(q); }
            b.x(u_ge_v);
            nz_probe(b, &q_tmp, tmp, None, p_reg);
            ge_probe(b, &u_reg, &v_reg, u_ge_v, None, c0, p_reg);

            b.x(ok[s]);
            b.and_c(g_run, ok[s], g_undo);
            b.x(ok[s]);
            for (k, &qk) in q_tmp.iter().enumerate() {
                if k < th_ext.len() {
                    let nm = th_cur.len().min(th_ext.len() - k);
                    b.and_c(g_undo, qk, tmp);
                    csub_fast(b, tmp, &th_ext[k..], &th_cur[..nm], th_ext.len(), c0, h, pool, p_reg);
                    b.and_u(g_undo, qk, tmp);
                }
            }
            div_rem_inv(b, &u_reg, &v_reg, &q_tmp, Some(g_undo), c0, h, pool, p_reg);
            b.x(ok[s]);
            b.and_u(g_run, ok[s], g_undo);
            b.x(ok[s]);

            b.and_u(prev_ok, v_nz, g_run);
            nz_probe(b, &v_reg, v_nz, None, p_reg);

            if s == 0 {
                cswap_regs(b, ok[0], &b_p, &q_tmp);
            } else if s == 1 {
                let mut d_ctrls = Vec::with_capacity(b_step);
                d_ctrls.push(ok[1]);
                for &q in &d_p[1..] { b.x(q); d_ctrls.push(q); }
                mcx_dirty(b, &d_ctrls, tmp, p_reg);
                for &q in &d_p[1..] { b.x(q); }
                b.cx(tmp, b_p[0]);
                div_rem_inv(b, &b_p, &d_p, &q_tmp, Some(ok[1]), c0, h, pool, p_reg);
                add_const_u64(b, &b_p, 1, Some(tmp), false, p_reg);
                let mut d_ctrls2 = Vec::with_capacity(b_step);
                d_ctrls2.push(ok[1]);
                for &q in &d_p[1..] { b.x(q); d_ctrls2.push(q); }
                mcx_dirty(b, &d_ctrls2, tmp, p_reg);
                for &q in &d_p[1..] { b.x(q); }
            } else {
                div_rem_inv(b, &b_p, &d_p, &q_tmp, Some(ok[s]), c0, h, pool, p_reg);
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
        b.free(u_ge_v);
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
    {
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

        let p2_extra = b.alloc_n(extra_pool(b, LEHMER_Q_CAP, 0, 32).max(b_step + 2));
        let mut p2_pool = pool.to_vec();
        p2_pool.extend_from_slice(&p2_extra);
        let pool = &p2_pool;

        b.begin();
        b.cx(step0_ok, d_p[0]);

        for s in 0..m_lim {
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
            div_rem_nr(b, &u_reg, &v_reg, &q_tmp, Some(ok[s]), c0, h, pool, p_reg);
            div_rem_nr(b, &dw_reg, &v_reg, &e_hist[s], Some(ok[s]), c0, h, pool, p_reg);

            if s > 0 {
                for (k, &qk) in q_tmp.iter().enumerate() {
                    if k < b_step {
                        let nm = b_step - k;
                        cadd_fast(b, qk, &b_pl[k..], &a_pl[..nm], b_step, c0, h, pool, p_reg);
                    }
                }
            }
            cadd_fast(b, ok[s], &b_pl, &e_hist[s], b_step, c0, h, pool, p_reg);

            // Update (b_p, d_p) and erase q_tmp -> |0>
            if s == 0 {
                cswap_regs(b, ok[0], &b_p, &q_tmp);
            } else if s == 1 {
                let mut d_ctrls = Vec::with_capacity(b_step);
                d_ctrls.push(ok[1]);
                for &q in &d_p[1..] { b.x(q); d_ctrls.push(q); }
                mcx_dirty(b, &d_ctrls, tmp, p_reg);
                for &q in &d_p[1..] { b.x(q); }
                b.cx(tmp, b_p[0]);
                div_rem_inv(b, &b_p, &d_p, &q_tmp, Some(ok[1]), c0, h, pool, p_reg);
                add_const_u64(b, &b_p, 1, Some(tmp), false, p_reg);
                let mut d_ctrls2 = Vec::with_capacity(b_step);
                d_ctrls2.push(ok[1]);
                for &q in &d_p[1..] { b.x(q); d_ctrls2.push(q); }
                mcx_dirty(b, &d_ctrls2, tmp, p_reg);
                for &q in &d_p[1..] { b.x(q); }
            } else {
                div_rem_inv(b, &b_p, &d_p, &q_tmp, Some(ok[s]), c0, h, pool, p_reg);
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

    u_prep(b, &u_ext, true);
    b.free_n(&u_ext);
    do_v(b, &v_reg);
    b.free_n(&v_reg);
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
        let p_lp = b.alloc_n(extra_pool(b, LEHMER_Q_CAP, 6 * q_reg.len() + 38, 32).max(1));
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
    let e_hist: Vec<Vec<QubitId>> = (0..m_lim).map(|_| b.alloc_n(b_step)).collect();
    let q_ge = b.alloc();
    let g_tmp = b.alloc();
    let x_new = b.alloc_n(b_step + 2);
    let x_cur = b.alloc_n(b_step + 2);
    let s5_extra = b.alloc_n(extra_pool(b, LEHMER_Q_CAP, 0, 128).max(b_step + 2));
    let mut s5_pool = pool.to_vec();
    s5_pool.extend_from_slice(&s5_extra);
    let pool = &s5_pool;

    b.begin();
    // Convert (l_work, l_sign) to two's complement l_ext ONCE
    neg_mod2k(b, l_work, Some(l_sign), dirty_l);
    // s_cur_neg = 1 ^ sign_lane -> 0 iff k = jp - 1 has s_cur == +1, 1 iff -1!
    b.cx(sign_lane, s_cur_neg);
    b.x(s_cur_neg);
    // Init R = [[1, 0], [0, 1]]: ra = 1, rb = 0, rc = 0, rd = 1
    b.x(ra[0]);
    b.x(rd[0]);

    for s in 0..m_lim {
        // ok[s] = [y_reg >= Tprev]
        nz_probe(b, &y_reg[tprev_cut..], ok[s], None, dirty_l);
        // q_reg = t_{k+1}, y_reg = t_k -> div_rem_nr sets q_reg = t_{k-1}, q_tmp = q_k
        div_rem_nr(b, q_reg, y_reg, &q_tmp, Some(ok[s]), c0, h, pool, dirty_l);

        // Extract e_k AND unwind l_ext: L_k -> L_{k-1}!
        b.begin();
        b.and_c(ok[s], s_cur_neg, g_tmp);
        neg_mod2k(b, &l_ext, Some(g_tmp), dirty_l);
        b.and_u(ok[s], s_cur_neg, g_tmp);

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
            TieMode::Zero | TieMode::Step0LowProbeOnly => {}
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

        // Accumulate A_rec += e_hist[s] * ra, B_rec += e_hist[s] * rc
        for (k, &ek) in e_hist[s].iter().enumerate() {
            if k < b_step {
                let nm = b_step - k;
                cadd_fast(b, ek, &a_rec[k..], &ra[..nm], b_step, c0, h, pool, dirty_l);
                cadd_fast(b, ek, &b_rec[k..], &rc[..nm], b_step, c0, h, pool, dirty_l);
            }
        }

        // Swap (q_reg, y_reg) -> (t_k, t_{k-1})
        cswap_regs(b, ok[s], q_reg, y_reg);
        // Update R: rb += q_tmp * ra, rd += q_tmp * rc; erase q_tmp via X = rd + 2*rb < rc + 2*ra!
        for (k, &qk) in q_tmp.iter().enumerate() {
            if k < b_step {
                let nm = b_step - k;
                cadd_fast(b, qk, &rb[k..], &ra[..nm], b_step, c0, h, pool, dirty_l);
                cadd_fast(b, qk, &rd[k..], &rc[..nm], b_step, c0, h, pool, dirty_l);
            }
        }
        erase_q_via_lincomb(b, &rd, &rb, &rc, &ra, &q_tmp, ok[s], &x_new, &x_cur, c0, h, pool, dirty_l);
        cswap_regs(b, ok[s], &ra, &rb);
        cswap_regs(b, ok[s], &rc, &rd);
        b.cx(ok[s], m_par_s5);
        b.cx(ok[s], s_cur_neg);
        if let Some(kq) = k_odd_q { b.cx(ok[s], kq); }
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
        let p_lp = b.alloc_n(extra_pool(b, LEHMER_Q_CAP, 6 * q_reg.len() + 38, 32).max(1));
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
    p_reg: &[QubitId], // exact len 259!
    cs: &ColSpec,
    sign_lane: QubitId,
    extra_par: Option<QubitId>,
    tie_mode: TieMode,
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
    let step0_ok = b.alloc();

    // dirty_l: disjoint from l_work, l_sign, y_sl, q_sl, pool, c0, h (uses r_sl + d_base -> >= 256 wires!)
    let mut dirty_l: Vec<QubitId> = Vec::with_capacity(2 * a_len);
    dirty_l.extend_from_slice(&r_sl);
    dirty_l.extend_from_slice(d_base);

    let t0 = b.tof;
    // Allocate y_ovf BEFORE Step 1.0 at tprev == 0 (since t_1 = 1 lands in y_ovf[0]!);
    // allocate l_pad BEFORE Step 1.0 when B >= 3 (can hold bits of L_j >= 2^{tprev+2}).
    let mut y_ovf = if tprev == 0 { b.alloc_n(b_step) } else { vec![] };
    let mut l_pad = if b_step >= 3 { b.alloc_n(b_step) } else { vec![] };

    // --- Stage 1.0: Step 0 on (r, t) + Step 0 (k = j) on (d, L) ---
    let w0 = if tprev >= 126 { 20usize } else if tprev >= 123 { 21usize } else if tprev >= 121 { 22usize } else if tprev >= 118 { 23usize } else if tprev >= 111 { 24usize } else if tprev >= 104 { 25usize } else if tprev >= 97 { 26usize } else if tprev >= 45 { 27usize } else { 28usize };
    step0_predict_and_advance_pl(
        b, &r_sl, &y_base,
        if tprev == 0 { Some(&y_ovf) } else { None },
        &q_sl, p_reg,
        if b_step >= 3 { Some(&l_pad) } else { None },
        tprev, ti, w0, q0_bits, step0_ok, sign_lane, tie_mode, c0, h, &dirty_l,
    );
    let t1 = b.tof; let p1 = b.peak;

    // Allocate l_pad (for B <= 2) NOW; defer y_ovf (for tprev >= 1, B >= 2) until AFTER S1.1 (-b_step Q at Pass 2 peak!)
    if b_step <= 2 {
        l_pad = b.alloc_n(b_step);
    }

    // l_work = [p[257..256-tprev], l_pad[0..b_step]], len = ti + 2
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
        // 1. Compute m_p = step0_ok & [y_sl + q_sl < 2^{ti}] & [bit 257 of r_sl * (2*q_sl + y_sl) == 0]
        {
            let sum_ovf = b.alloc();
            let sum_fits = b.alloc();
            let acc_len = if LEHMER_Q_CAP < 700 {
                LEHMER_Q_CAP.saturating_sub(b.live as usize + 1).clamp(26, 36)
            } else {
                40usize
            };
            let acc = b.alloc_n(acc_len);
            let p_b1 = b.alloc_n(extra_pool(b, LEHMER_Q_CAP, 0, 48));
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
            top_prod_acc_signed(b, &acc, &r_sl, &y_ext, 258 - acc_len, false, c0, h, &p_b1, p_reg);
            let b1_rec = b.end();

            b.play(&b1_rec, false);
            b.x(acc[acc_len - 1]);
            b.ccx(sum_fits, acc[acc_len - 1], m_p);
            b.x(acc[acc_len - 1]);
            b.play(&b1_rec, true);

            b.free_n(&p_b1);
            b.free_n(&acc);
            b.free(sum_fits);
            b.free(sum_ovf);
        }

        // 2. Compute e_bit = m_p & [d_j * t_j + r_j * t_{j+1} >= p] (Corollary 1c: exact 1-bit payload criterion without r_{j+1}!)
        let e_bit = b.alloc();
        {
            let w_e = if LEHMER_Q_CAP < 700 {
                LEHMER_Q_CAP.saturating_sub(b.live as usize + 2).clamp(26, 36)
            } else {
                40usize
            };
            let u_ext = b.alloc_n(w_e + 1); // u_ext[w_e] is overflow bit >= 2^{256}
            let p_e = b.alloc_n(extra_pool(b, LEHMER_Q_CAP, 0, 48));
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

        let ez = b.alloc_n(if emax <= 15 { 4 } else { 5 });
        let tmp = b.alloc();
        let g_and = b.alloc();
        let one = b.alloc();
        let d_sgn = b.alloc();
        let z_pad = b.alloc_n(emax);
        let full_pool = b.alloc_n(extra_pool(b, LEHMER_Q_CAP, 1, 128));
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
        b.x(one);
        b.x(m_p); // m_par = !m_p (1 if m==1 -> r_{j+1}, 0 if m==2 -> r_{j+2})!
        map_cp_fast_g(b, &z_ext, &q_sl, &y_sl, &[one], m_p, step0_ok, emax, tail, &ez, tmp, g_and, c0, h, &full_pool, &map_dirty);
        b.x(m_p);
        b.x(one);
        b.play(&ytj_rec, true);

        // 3c. Post-add e_bit * r_{j+2} to d_ext -> exact d_{j+1}, restoring d_sgn cleanly to |0>!
        cadd_fast(b, e_bit, &d_ext, &r_sl, a_len + 1, c0, h, &full_pool, &dirty_d);

        // Update sign_lane ^= step0_ok (so sign_lane holds parity for step k = j + 1!)
        b.cx(step0_ok, sign_lane);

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
            if tie_mode == TieMode::ExactFromParity {
                b.x(sign_lane);
                b.and_c(m_p, sign_lane, g_and);
                add_const_u64(b, &l_ext, 1, Some(g_and), true, &dirty_l);
                b.and_u(m_p, sign_lane, g_and);
                b.x(sign_lane);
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
        if let Some(ep) = extra_par {
            b.cx(step0_ok, ep);
            b.cx(m_p, ep);
        }

        b.free_n(&full_pool);
        b.free_n(&z_pad);
        b.free(d_sgn);
        b.free(one);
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

    // Allocate y_ovf (for tprev >= 1) AFTER S1.1 Pass 2 peak!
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

    // --- Stage 2-4 (FUSED Step B1 -> S2A -> B2 -> S2B + Payload d, L updates!) ---
    {
        let d_extra = if dirty_d.len() < q0_bits + 4 { b.alloc_n(q0_bits + 4 - dirty_d.len()) } else { vec![] };
        let mut dirty_d_s2 = dirty_d.clone();
        dirty_d_s2.extend_from_slice(&d_extra);
        let dirty_d = &dirty_d_s2;

        let a_p_out = b.alloc_n(b_step);
        let c_p_out = b.alloc_n(b_step);
        b.cx(step0_ok, m_par_col); // m_par_col temporarily holds m_par_p = m_par_col ^ step0_ok!
        {
            let p_ac = b.alloc_n(extra_pool(b, LEHMER_Q_CAP, 14 * b_step + m_lim + 14, 32).max(1));
            uncompute_ac_from_bd(b, &a_p_out, &c_p_out, &a_col, &c_col, m_par_col, step0_ok, m_lim, c0, h, &p_ac, p_reg);
            b.free_n(&p_ac);
        }

        let has_m2 = b.alloc();
        nz_probe(b, &a_col, has_m2, None, p_reg);

        let ez = b.alloc_n(5);
        let tmp = b.alloc();
        let g_and = b.alloc();
        let y_pad = b.alloc_n(b_step);
        let z_pad = b.alloc_n(emax);
        let d_pad = b.alloc_n(2 * b_step);
        let full_pool = b.alloc_n(extra_pool(b, LEHMER_Q_CAP, 2 * b_step + 2, 128));
        let mut y_ext = Vec::with_capacity(ti + b_step);
        y_ext.extend_from_slice(&y_sl);
        y_ext.extend_from_slice(&y_pad);
        let mut z_ext = Vec::with_capacity(a_len + emax);
        z_ext.extend_from_slice(&r_sl);
        z_ext.extend_from_slice(&z_pad);
        let mut d_ext = Vec::with_capacity(a_len + 2 * b_step);
        d_ext.extend_from_slice(d_base);
        d_ext.extend_from_slice(&d_pad);

        let mut map_dirty: Vec<QubitId> = p_reg.to_vec();
        if map_dirty.len() < z_ext.len() + 2 && q_reg.len() > ti {
            map_dirty.extend_from_slice(&q_reg[ti..]);
        }
        let mut d_mul_dirty: Vec<QubitId> = dirty_d.clone();
        d_mul_dirty.extend_from_slice(&r_sl);

        // Step B1 + B2 (gated on has_m2): advance (y_sl, q_sl) from (t_j, t_{j+1}) -> (t_{jp-1}, t_{jp})!
        let ec_lim = b_step - 1;
        b.begin();
        v2_probe_g(b, &a_col, &ez[..4], ec_lim, Some(has_m2), tmp, p_reg);
        let pa = b.end();
        b.play(&pa, false);
        barrel_rot(b, &a_col, &ez[..4], true);
        barrel_rot(b, &q_sl, &ez[..4], false);
        mul_odd_small_exact(b, &q_sl, &a_col, Some(has_m2), g_and, c0, h, &full_pool, p_reg);
        barrel_rot(b, &a_col, &ez[..4], false);
        b.play(&pa, true);

        for (k, &apk) in a_p_out.iter().enumerate() {
            if k < ti {
                let nm = ti - k;
                b.and_c(apk, has_m2, g_and);
                cadd_fast(b, g_and, &q_sl[k..], &y_sl[..nm], ti, c0, h, &full_pool, p_reg);
                b.and_u(apk, has_m2, g_and);
            }
        }

        b.x(m_par_col);
        b.and_c(has_m2, m_par_col, g_and);
        neg_mod2k(b, &y_ext, Some(g_and), p_reg);
        b.and_u(has_m2, m_par_col, g_and);
        b.x(m_par_col);

        for (k, &ck) in c_col.iter().enumerate() {
            if k < y_ext.len() {
                let nm = ti.min(y_ext.len() - k);
                b.and_c(ck, has_m2, g_and);
                cadd_fast(b, g_and, &y_ext[k..], &q_sl[..nm], ti + b_step, c0, h, &full_pool, p_reg);
                b.and_u(ck, has_m2, g_and);
            }
        }

        b.play(&pa, false);
        barrel_rot(b, &a_col, &ez[..4], true);
        div_odd_small_exact(b, &y_ext, &a_col, Some(has_m2), g_and, c0, h, &full_pool, p_reg);
        barrel_rot(b, &y_ext, &ez[..4], true);
        barrel_rot(b, &a_col, &ez[..4], false);
        b.play(&pa, true);

        cswap_regs(b, has_m2, &y_sl, &q_sl);

        // Restore m_par_col (= (jp - j) & 1) and update global parity
        b.cx(step0_ok, m_par_col);
        b.cx(m_par_col, sign_lane);
        if let Some(ep) = extra_par { b.cx(m_par_col, ep); }

        // === THEOREM 1: SINGLE-map_cp PAYLOAD TRANSPORT ===
        // c_col * d_{jp} = c_col * d_j - A_col * r_j + (A_col * a_col - B_col * c_col) * r_{jp} (exact mod 2^{a_len + 2*b_step}!)
        b.begin();
        v2_probe_g(b, &c_col, &ez[..4], ec_lim, Some(has_m2), tmp, &d_mul_dirty);
        let pc = b.end();

        // 1. Pre-transform d_ext <- c_col * d_j - A_col * r_j (while r_sl == r_j!)
        b.play(&pc, false);
        barrel_rot(b, &c_col, &ez[..4], true);
        barrel_rot(b, &d_ext, &ez[..4], false);
        mul_odd_small_exact(b, &d_ext, &c_col, Some(has_m2), g_and, c0, h, &full_pool, &d_mul_dirty);
        barrel_rot(b, &c_col, &ez[..4], false);
        b.play(&pc, true);

        for (k, &ak) in a_pl_col.iter().enumerate() {
            if k < d_ext.len() {
                let nm = a_len.min(d_ext.len() - k);
                csub_fast(b, ak, &d_ext[k..], &r_sl[..nm], d_ext.len(), c0, h, &full_pool, &dirty_d);
            }
        }

        // 2. ONE SINGLE map_cp_fast_g: r_sl: r_j -> r_{jp} directly (identical to h_col_256!)
        b.begin();
        qy_to_tj_fast_g(b, &y_ext, &q_sl, &a_col, &c_col, m_par_col, step0_ok, ti + b_step, &ez[..4], tmp, g_and, c0, h, &full_pool, &map_dirty);
        let qy_rec = b.end();
        b.play(&qy_rec, false);
        map_cp_fast_g(b, &z_ext, &q_sl, &y_ext[..ti], &c_col, m_par_col, step0_ok, emax, tail, &ez, tmp, g_and, c0, h, &full_pool, &map_dirty);
        b.play(&qy_rec, true);

        // 3. Post-transform d_ext <- (d_ext + (A_col * a_col - B_col * c_col) * r_{jp}) / c_col = d_{jp}!
        {
            let kw = 2 * b_step;
            let k_reg = b.alloc_n(kw + 1); // [k_abs(2*b_step), k_sgn(1)]
            let k_sgn = k_reg[kw];
            b.begin();
            for (k, &ak) in a_col.iter().enumerate() {
                cadd_fast(b, ak, &k_reg[k..], &a_pl_col, kw + 1, c0, h, &full_pool, &dirty_d);
            }
            for (k, &ck) in c_col.iter().enumerate() {
                csub_fast(b, ck, &k_reg[k..], &b_pl_col, kw + 1, c0, h, &full_pool, &dirty_d);
            }
            neg_mod2k(b, &k_reg[..kw], Some(k_sgn), &dirty_d);
            let k_rec = b.end();

            b.play(&k_rec, false);
            for &q in &d_ext { b.cx(k_sgn, q); }
            for (k, &kk) in k_reg[..kw].iter().enumerate() {
                if k < d_ext.len() {
                    let nm = a_len.min(d_ext.len() - k);
                    cadd_fast(b, kk, &d_ext[k..], &r_sl[..nm], d_ext.len(), c0, h, &full_pool, &dirty_d);
                }
            }
            for &q in &d_ext { b.cx(k_sgn, q); }
            b.play(&k_rec, true);
            b.free_n(&k_reg);
        }

        b.play(&pc, false);
        barrel_rot(b, &c_col, &ez[..4], true);
        div_odd_small_exact(b, &d_ext, &c_col, Some(has_m2), g_and, c0, h, &full_pool, &d_mul_dirty);
        barrel_rot(b, &d_ext, &ez[..4], true);
        barrel_rot(b, &c_col, &ez[..4], false);
        b.play(&pc, true);

        // Update L_j -> L_{jp-1}: L += s_{jp-1} * A_col * t_{jp-1} - s_{jp-1} * B_col * t_{jp}
        // Recall sign_lane == (jp - 1) & 1 -> s_{jp-1} == -1 iff sign_lane == 0 (i.e. !sign_lane)!
        {
            let mut l_ext: Vec<QubitId> = Vec::with_capacity(ti + 3);
            l_ext.extend_from_slice(&l_work);
            l_ext.push(l_sign);

            b.begin();
            b.and_c(has_m2, l_sign, g_and);
            neg_mod2k(b, &l_work, Some(g_and), &dirty_l);
            b.and_u(has_m2, l_sign, g_and);

            b.x(sign_lane);
            b.and_c(has_m2, sign_lane, g_and);
            neg_mod2k(b, &l_ext, Some(g_and), &dirty_l);
            b.and_u(has_m2, sign_lane, g_and);
            b.x(sign_lane);
            let l_prep = b.end();

            b.play(&l_prep, false);
            for (k, &ak) in a_pl_col.iter().enumerate() {
                if k < l_ext.len() {
                    let nm = ti.min(l_ext.len() - k);
                    cadd_fast(b, ak, &l_ext[k..], &y_sl[..nm], ti + 3, c0, h, &full_pool, &dirty_l);
                }
            }
            for (k, &bk) in b_pl_col.iter().enumerate() {
                if k < l_ext.len() {
                    let nm = ti.min(l_ext.len() - k);
                    csub_fast(b, bk, &l_ext[k..], &q_sl[..nm], ti + 3, c0, h, &full_pool, &dirty_l);
                }
            }
            b.play(&l_prep, true);
        }

        // Uncompute has_m2 = [a_col != 0] and FREE z_pad/y_pad/full_pool BEFORE uncompute_ac_from_bd (-45 Q!)
        nz_probe(b, &a_col, has_m2, None, p_reg);

        b.free_n(&full_pool);
        b.free_n(&d_pad);
        b.free_n(&z_pad);
        b.free_n(&y_pad);
        b.free(g_and);
        b.free(tmp);
        b.free_n(&ez);
        b.free(has_m2);

        b.cx(step0_ok, m_par_col);
        {
            let p_ac = b.alloc_n(extra_pool(b, LEHMER_Q_CAP, 14 * b_step + m_lim + 14, 32).max(1));
            uncompute_ac_from_bd(b, &a_p_out, &c_p_out, &a_col, &c_col, m_par_col, step0_ok, m_lim, c0, h, &p_ac, p_reg);
            b.free_n(&p_ac);
        }
        b.cx(step0_ok, m_par_col);

        b.free_n(&c_p_out);
        b.free_n(&a_p_out);
        b.free_n(&d_extra);
    }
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
    let t4 = b.tof; let p4 = b.peak;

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
    switch_midpoint_pl_c0(b, ring, q_reg, p_reg, sign_lane, s_y_in, m_bit_out, None, q0_bits, emax, tail);
}

fn switch_midpoint_pl_c0(
    b: &mut B,
    ring: &[QubitId],  // len 256
    q_reg: &[QubitId], // len 128
    p_reg: &[QubitId], // len 259
    sign_lane: QubitId,
    s_y_in: Option<QubitId>,
    m_bit_out: Option<QubitId>,
    c0_ext: Option<QubitId>, // optional external clean |0> qubit reused as c0 (e.g. m_bit_out when None!)
    q0_bits: usize,
    emax: usize,
    tail: usize,
) {
    assert_eq!(ring.len(), 256);
    assert_eq!(q_reg.len(), 128);
    assert_eq!(p_reg.len(), 259);
    let r_sl: Vec<QubitId> = ring[0..128].to_vec();
    let y_sl: Vec<QubitId> = (0..128).map(|k| ring[255 - k]).collect();
    let q_sl: Vec<QubitId> = q_reg[0..128].to_vec();
    let l_sign = p_reg[258];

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

    // 1. Compute b_sw = delta = [p - y_sl * r_sl < q_sl << 128] WITHOUT modifying y_sl!
    {
        let (w_ck, guard) = if LEHMER_Q_CAP < 700 { (24usize, 3usize) } else { (30usize, 3usize) };
        let u_ck = b.alloc_n(w_ck + guard);
        let p_sw = b.alloc_n(extra_pool(b, LEHMER_Q_CAP, 0, 64).max(1));
        b.begin();
        for &q in &u_ck { b.x(q); }
        top_prod_acc_signed(b, &u_ck, &y_sl, &r_sl, 256 - w_ck - guard, true, c0, h, &p_sw, p_reg);
        let u_rec = b.end();
        b.play(&u_rec, false);
        b.x(b_sw);
        ge_probe(b, &u_ck[guard..], &q_sl[128 - w_ck..128], b_sw, None, c0, p_reg);
        b.play(&u_rec, true);
        b.free_n(&p_sw);
        b.free_n(&u_ck);
    }

    // Output m_bit_out ^= (j - 1 + delta) & 1 = sign_lane ^ b_sw (when caller does not derive it via s_rel_lane)!
    if let Some(mb) = m_bit_out {
        b.cx(sign_lane, mb);
        b.cx(b_sw, mb);
    }

    // 2. If b_sw == 0 (delta == 0): execute single Step 0 payload k = j -> (d_j, L_j),
    //    deferring l_sw_pad allocation until AFTER d_hi is freed (-q0_bits Q!), then TUCK into p_reg[127 - m]!
    {
        b.x(b_sw); // b_sw == 1 now means delta == 0!
        let lzt_max = q0_bits.min(30);
        let lzt_w = if lzt_max <= 15 { 4usize } else { 5usize };
        let min_p = 1usize;
        let res2 = (2 * q0_bits + 2).max(lzt_max + 2 * lzt_w + 2);
        let p_sw = b.alloc_n(extra_pool(b, LEHMER_Q_CAP, res2, 64).max(min_p));
        let l_sw_pad = step0_payload_advance_core(
            b, &r_sl, &y_sl, &q_sl, p_reg, None, q0_bits + 1,
            128, 128 + q0_bits + 1, q0_bits, b_sw, sign_lane, TieMode::ExactFromParity, c0, h, &p_sw, &dirty_d, &dirty_l,
        );
        b.free_n(&p_sw);

        // Tuck l_sw_pad[m] (0 <= m < q0_bits) into p_reg[127 - m] controlled on b_sw (delta==0) & [lzr >= m + 2]!
        let lzr_max = (q0_bits + 2).min(30);
        let lzr_w = if lzr_max <= 15 { 4usize } else { 5usize };
        let lzr = b.alloc_n(lzr_w);
        let cmp = b.alloc();
        let do_sw = b.alloc();
        let ge_chain = b.alloc_n(lzr_w - 1);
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

    // 3. Run standard midpoint SWITCH on (r_sl, y_sl, q_sl) + sign_lane ^= b_sw!
    {
        let y_pad = b.alloc_n(q0_bits);
        // 3.1 y_ext <- r_{j-1} = (p - t_{j-1} * r_j) / t_j (const c=1, no one_c -> -1 Q!)
        {
            let ez = b.alloc_n(if emax <= 15 { 4 } else { 5 });
            let tmp = b.alloc();
            let y_v2 = b.alloc_n(emax);
            let p_sw = b.alloc_n(extra_pool(b, LEHMER_Q_CAP, 0, 64));
            let mut y_ext = Vec::with_capacity(128 + q0_bits + emax);
            y_ext.extend_from_slice(&y_sl);
            y_ext.extend_from_slice(&y_pad);
            y_ext.extend_from_slice(&y_v2);
            map_cp_fast_const1(b, &y_ext, &r_sl, &q_sl, emax, tail, &ez, tmp, c0, h, &p_sw, p_reg);
            b.free_n(&p_sw);
            b.free_n(&y_v2);
            b.free(tmp);
            b.free_n(&ez);
        }

        b.cx(b_sw, sign_lane);

        // 3.2 If b_sw == 0 (delta == 0): y_div -> r_{j+1}, swap(r_sl, q_sl), exact q_sw erasure!
        {
            let q_sw = b.alloc_n(q0_bits);
            let mut y_div = Vec::with_capacity(128 + q0_bits);
            y_div.extend_from_slice(&y_sl);
            y_div.extend_from_slice(&y_pad);
            b.x(b_sw);
            {
                let p_sw = b.alloc_n(extra_pool(b, LEHMER_Q_CAP, 0, 64).max(1));
                let nr_need = (r_sl.len() + q0_bits).saturating_sub(y_div.len()) + 2;
                if b.live as usize + nr_need.saturating_sub(p_sw.len()) <= LEHMER_Q_CAP {
                    div_rem_nr(b, &y_div, &r_sl, &q_sw, Some(b_sw), c0, h, &p_sw, p_reg);
                } else {
                    div_rem_fixed(b, &y_div, &r_sl, &q_sw, Some(b_sw), c0, h, &p_sw, p_reg);
                }
                b.free_n(&p_sw);
            }
            cswap_regs(b, b_sw, &r_sl, &q_sl);
            if LEHMER_Q_CAP < 715 {
                // Free y_pad IMMEDIATELY (r_{j+1} < 2^{128}) and run fast LSB-to-MSB shifted-mod erasure!
                b.free_n(&y_pad);
                let ol = LEHMER_Q_CAP.saturating_sub(b.live as usize + 5).clamp(17, 20);
                erase_q_sw_shifted_mod(b, &y_sl, &r_sl, &q_sl, &q_sw, b_sw, ol, c0, h, p_reg);
            } else {
                // Exact q_sw erasure (zero approximation): map r_{j+1} -> t_{j+1} = (p - r_{j+1}*t_j)/r_j,
                // subtract q_sw * t_j to get t_{j-1} < t_j, erase q_sw via div_rem_nr_inv, then unmap!
                {
                    let y_v2 = b.alloc_n(emax);
                    let ez = b.alloc_n(5);
                    let tmp = b.alloc();
                    let g_and = b.alloc();
                    let one_c = b.alloc();
                    let p_sw = b.alloc_n(extra_pool(b, LEHMER_Q_CAP, 0, 64).max(1));
                    let mut y_ext = Vec::with_capacity(128 + q0_bits + emax);
                    y_ext.extend_from_slice(&y_div);
                    y_ext.extend_from_slice(&y_v2);

                    b.begin();
                    b.x(one_c);
                    map_cp_fast_g(b, &y_ext, &r_sl, &q_sl, &[one_c], one_c, b_sw, emax, tail, &ez, tmp, g_and, c0, h, &p_sw, p_reg);
                    b.x(one_c);
                    let mcp_rec = b.end();

                    b.play(&mcp_rec, false);
                    let mut sub_pool = p_sw.clone();
                    sub_pool.extend_from_slice(&y_v2);
                    for (k, &qk) in q_sw.iter().enumerate() {
                        let nm = r_sl.len().min(y_div.len() - k);
                        csub_fast(b, qk, &y_div[k..], &r_sl[..nm], y_div.len(), c0, h, &sub_pool, p_reg);
                    }
                    div_rem_nr_inv_with_pad(b, &y_div, &r_sl, &q_sw, Some(b_sw), c0, h, &p_sw, p_reg, &y_v2);
                    b.play(&mcp_rec, true);

                    b.free_n(&p_sw);
                    b.free(one_c);
                    b.free(g_and);
                    b.free(tmp);
                    b.free_n(&ez);
                    b.free_n(&y_v2);
                }
                b.free_n(&y_pad);
            }
            b.x(b_sw);
            b.free_n(&q_sw);
        }

        // 3.3 If b_sw == 1 (delta == 1): q_sl -> t_{j-1}, permute (r_j, r_{j-1}, t_{j-1}) -> (t_{j-1}, r_j, r_{j-1})!
        {
            let ez = b.alloc_n(if emax <= 15 { 4 } else { 5 });
            let tmp = b.alloc();
            let g_and = b.alloc();
            let one = b.alloc();
            let q_v2 = b.alloc_n(emax);
            let p_sw = b.alloc_n(extra_pool(b, LEHMER_Q_CAP, 0, 64));
            let mut q_ext = Vec::with_capacity(128 + emax);
            q_ext.extend_from_slice(&q_sl);
            q_ext.extend_from_slice(&q_v2);
            b.x(one);
            map_cp_fast_g(b, &q_ext, &y_sl, &r_sl, &[one], one, b_sw, emax, tail, &ez, tmp, g_and, c0, h, &p_sw, p_reg);
            b.x(one);
            b.free_n(&p_sw);
            b.free_n(&q_v2);
            b.free(one);
            b.free(g_and);
            b.free(tmp);
            b.free_n(&ez);
            cswap_regs(b, b_sw, &r_sl, &q_sl);
            cswap_regs(b, b_sw, &y_sl, &q_sl);
        }
    }

    // 3.5 Re-allocate l_sw_pad and UNTUCK from p_reg[127 - m] using clz(q_sl) (q_sl == r_j when delta == 0!)
    let l_sw_pad = b.alloc_n(q0_bits + 1);
    {
        b.x(b_sw); // b_sw == 1 means delta == 0!
        let lzr_max = (q0_bits + 2).min(30);
        let lzr_w = if lzr_max <= 15 { 4usize } else { 5usize };
        let lzr = b.alloc_n(lzr_w);
        let cmp = b.alloc();
        let do_sw = b.alloc();
        let ge_chain = b.alloc_n(lzr_w - 1);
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

    // 4. Uncompute b_sw = [p - r_sl * y_sl < q_sl << 128] NOW (frees b_sw before payload swap!)
    {
        let (w_ck, guard) = if LEHMER_Q_CAP < 700 { (16usize, 2usize) } else { (30usize, 3usize) };
        let u_ck = b.alloc_n(w_ck + guard);
        let p_sw = b.alloc_n(extra_pool(b, LEHMER_Q_CAP, 0, 64).max(1));
        b.begin();
        for &q in &u_ck { b.x(q); }
        top_prod_acc_signed(b, &u_ck, &y_sl, &r_sl, 256 - w_ck - guard, true, c0, h, &p_sw, p_reg);
        let u_rec = b.end();
        b.play(&u_rec, false);
        b.x(b_sw);
        ge_probe(b, &u_ck[guard..], &q_sl[128 - w_ck..128], b_sw, None, c0, p_reg);
        b.play(&u_rec, true);
        b.free_n(&p_sw);
        b.free_n(&u_ck);
    }
    b.free(b_sw);

    // 5. UNIFIED 1-LINE SWITCH_pl PAYLOAD SWAP!
    let l_sw_len = 130 + q0_bits + 1;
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
        let one = b.alloc();
        let p_sw = b.alloc_n(extra_pool(b, LEHMER_Q_CAP, 0, 64));
        b.x(one);
        cadd_fast(b, one, &l_sw_ext, &r_sl, l_sw_len + 1, c0, h, &p_sw, &dirty_l);
        b.x(one);
        b.free_n(&p_sw);
        b.free(one);
    }

    // 5b-5d. Divide d0_pos by ry[ky] into e_plus1, swap d_old <-> d_sw, L_pos = d_old + e_plus1 * ty[ky]!
    {
        let e_plus1 = b.alloc_n(q0_bits + 1);
        let p_sw = b.alloc_n(extra_pool(b, LEHMER_Q_CAP, 0, 64).max(1));
        div_rem_fixed(b, &l_sw, &r_sl, &e_plus1, None, c0, h, &p_sw, &dirty_l);
        for k in 0..128 {
            b.swap(p_reg[k], l_sw[k]);
        }
        div_rem_inv(b, &l_sw, &q_sl, &e_plus1, None, c0, h, &p_sw, &dirty_l);
        b.free_n(&p_sw);
        b.free_n(&e_plus1);
    }

    // 5e. L_rel = L_pos - ty[ky] in l_sw_ext (two's comp), flip sign_lane ^= s_y_in -> (ky - 1) & 1,
    //     and multiply by s_ky -> l_sw_ext holds L_sw = s_ky * L_rel in two's complement!
    {
        let one = b.alloc();
        let p_sw = b.alloc_n(extra_pool(b, LEHMER_Q_CAP, 0, 64));
        b.x(one);
        csub_fast(b, one, &l_sw_ext, &q_sl, l_sw_len + 1, c0, h, &p_sw, &dirty_l);
        b.x(one);
        b.free_n(&p_sw);
        b.free(one);
    }
    if let Some(sy) = s_y_in {
        b.cx(sy, sign_lane); // sign_lane now holds (ky - 1) & 1!
        neg_mod2k(b, &l_sw_ext, Some(sign_lane), &dirty_l);
    }
    neg_mod2k(b, &l_sw, Some(l_sign), &dirty_l);

    // 6. UNWIND step k = ky (EXACT inverse of step0_payload_advance at tprev = 128)!
    {
        let e_ky = b.alloc_n(q0_bits);
        let g_tmp = b.alloc();
        {
            let p_sw = b.alloc_n(extra_pool(b, LEHMER_Q_CAP, 0, 64).max(1));
            b.begin();
            neg_mod2k(b, &l_sw, Some(l_sign), &dirty_l);
            if s_y_in.is_some() {
                neg_mod2k(b, &l_sw_ext, Some(sign_lane), &dirty_l);
            }
            b.x(g_tmp);
            csub_fast(b, g_tmp, &l_sw_ext, &y_sl, l_sw_len + 1, c0, h, &p_sw, &dirty_l);
            cadd_fast(b, g_tmp, &l_sw_ext, &q_sl, l_sw_len + 1, c0, h, &p_sw, &dirty_l);
            b.x(g_tmp);
            if s_y_in.is_some() {
                b.x(sign_lane);
                add_const_u64(b, &l_sw_ext, 1, Some(sign_lane), true, &dirty_l);
                b.x(sign_lane);
            }
            let w_prep = b.end();

            b.play(&w_prep, false);
            b.x(l_sw_ext[l_sw_len]);
            div_rem_fixed(b, &l_sw, &q_sl, &e_ky, Some(l_sw_ext[l_sw_len]), c0, h, &p_sw, &dirty_l);
            b.x(l_sw_ext[l_sw_len]);
            b.play(&w_prep, true);
            b.free_n(&p_sw);
        }

        // l_sw_pad is guaranteed |0> now (|L_{ky-1}| < t_ky < 2^{128}) -> FREE BEFORE d_hi (-17..23 Q!!)!
        b.free_n(&l_sw_pad);

        // 6b. Add e_ky * ry[ky] into [p[0..128], d_hi] AND erase e_ky -> |0> in ONE div_rem_inv!
        let lzt_max = q0_bits.min(30);
        let lzt_w = if lzt_max <= 15 { 4usize } else { 5usize };
        let d_hi = b.alloc_n(lzt_max + 1);

        let mut d_full: Vec<QubitId> = Vec::with_capacity(128 + d_hi.len());
        d_full.extend_from_slice(&p_reg[0..128]);
        d_full.extend_from_slice(&d_hi);
        {
            let p_sw = b.alloc_n(extra_pool(b, LEHMER_Q_CAP, 0, 64));
            div_rem_inv(b, &d_full, &r_sl, &e_ky, None, c0, h, &p_sw, &dirty_d);
            b.free_n(&p_sw);
        }
        b.free_n(&e_ky);

        let lzt = b.alloc_n(lzt_w);
        let cmp = b.alloc();
        let ge_chain = b.alloc_n(lzt_w - 1);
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
        b.free(g_tmp);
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

    // 2. Midpoint SWITCH_pl (unknown s_y; m_bit_out stays |0> and is reused directly as c0 inside SWITCH -> -1 Q!)
    let last = sched.last().unwrap();
    let (sw_q0, sw_em) = if LEHMER_Q_CAP <= 690 { (17usize, 15usize) } else { (21usize, 20usize) };
    switch_midpoint_pl_c0(b, ring, &q_reg, p_reg, sign_lane, None, None, Some(m_bit_out), sw_q0, sw_em, last.tail);

    // 3. Inverse half H_pl^{-1} using m_bit_out directly as relative sign `s_rel_lane` (0 -> (ky - 1) & 1)!
    let lp_max = if LEHMER_Q_CAP <= 690 { 16usize } else { 20usize };
    for (idx, cs) in sched.iter().enumerate().rev() {
        let tm = if cs.ti <= lp_max { TieMode::ExactFromLowProbe } else if cs.tprev <= lp_max { TieMode::Step0LowProbeOnly } else { TieMode::Zero };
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
    let lp_max = if LEHMER_Q_CAP <= 690 { 16usize } else { 20usize };
    let mut q_reg: Vec<QubitId> = Vec::with_capacity(128);
    for (idx, cs) in sched.iter().enumerate() {
        let grow = cs.ti - q_reg.len();
        q_reg.extend(b.alloc_n(grow));
        if idx == 0 { b.x(q_reg[0]); }
        let tm = if cs.ti <= lp_max { TieMode::ExactFromLowProbe } else if cs.tprev <= lp_max { TieMode::Step0LowProbeOnly } else { TieMode::Zero };
        h_col_pl_mode(b, ring, &q_reg, p_reg, cs, m_bit_out, Some(sign_lane), tm);
    }

    // Reverse of step 2: exact inverse of switch_midpoint_pl (m_bit_out is |0> now -> reused as c0!)
    let last = sched.last().unwrap();
    let (sw_q0, sw_em) = if LEHMER_Q_CAP <= 690 { (17usize, 15usize) } else { (21usize, 20usize) };
    b.begin();
    switch_midpoint_pl_c0(b, ring, &q_reg, p_reg, sign_lane, None, None, Some(m_bit_out), sw_q0, sw_em, last.tail);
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
    use super::lehmer_inv::{
        qy_to_tj_fast_g, stage5_reverse_euclid_uncompute,
        substep11_predict_and_advance,
    };
    let (tprev, ti, b_step, w, q0_bits, m_lim, emax, tail) =
        (cs.tprev, cs.ti, cs.b_step, cs.w, cs.q0_bits, cs.m_lim, cs.emax, cs.tail);
    let a_len = 256 - tprev;
    let r_sl: Vec<QubitId> = ring[0..a_len].to_vec();
    let y_base: Vec<QubitId> = (0..tprev).map(|k| ring[255 - k]).collect();
    let q_sl: Vec<QubitId> = q_reg[0..ti].to_vec();

    let c0 = b.alloc();
    let h = b.alloc();
    let step0_ok = b.alloc();

    let w0 = if tprev >= 126 { 21usize } else if tprev >= 124 { 22usize } else if tprev >= 122 { 23usize } else if tprev >= 116 { 24usize } else if tprev >= 108 { 25usize } else if tprev >= 99 { 26usize } else if tprev >= 45 { 27usize } else { 28usize };
    let g0 = 2usize;
    let nr_res = if w0 >= 25 { 12usize } else { 9usize };
    let mut y_ovf = if tprev == 0 { b.alloc_n(b_step) } else { vec![] };
    let std_peak_256 = b.live as usize + q0_bits + nr_res + 2 * (w0 + g0);
    if b_step == 1 && tprev >= 1 && std_peak_256 > LEHMER_Q_CAP {
        step0_binary_256(b, &r_sl, &y_base, &q_sl, q0_bits, step0_ok, c0, h, dirty);
    } else {
        let b_len = tprev.max(1);
        let q0 = b.alloc_n(q0_bits);
        let y_ovf_need = if tprev >= 1 { b_step } else { 0 };
        let fused_res = 2 * (w0 + g0) + q0_bits + 19 + y_ovf_need;
        let use_fused = (b.live as usize + fused_res) <= LEHMER_Q_CAP;
        if use_fused {
            let y_loc = if tprev >= 1 { b.alloc_n(b_step) } else { vec![] };
            let y_ref: &[QubitId] = if tprev == 0 { &y_ovf } else { &y_loc };
            let p_q0 = b.alloc_n(extra_pool(b, LEHMER_Q_CAP, 2 * (w0 + g0) + q0_bits + 19, 64));
            step0_predict_q0_fused(
                b, &r_sl, &y_base, y_ref, &q_sl[..b_len], ti, w0, &q0, step0_ok, c0, h, &p_q0, dirty,
            );
            b.free_n(&p_q0);
            let mut y_full: Vec<QubitId> = Vec::with_capacity(ti);
            y_full.extend_from_slice(&y_base);
            y_full.extend_from_slice(y_ref);
            let p_adv = b.alloc_n(extra_pool(b, LEHMER_Q_CAP, 0, 96).max(1));
            let nr_adv_need = (b_len + q0_bits).saturating_sub(ti) + 2;
            if b.live as usize + nr_adv_need.saturating_sub(p_adv.len()) <= LEHMER_Q_CAP {
                div_rem_nr_inv(b, &y_full, &q_sl[..b_len], &q0, Some(step0_ok), c0, h, &p_adv, dirty);
            } else {
                div_rem_inv(b, &y_full, &q_sl[..b_len], &q0, Some(step0_ok), c0, h, &p_adv, dirty);
            }
            cswap_regs(b, step0_ok, &y_full, &q_sl);
            b.free_n(&p_adv);
            b.free_n(&y_loc);
        } else {
            {
                let p_q0 = b.alloc_n(extra_pool(b, LEHMER_Q_CAP, nr_res + 2 * (w0 + g0), 64));
                step0_predict_q0(b, &r_sl, &y_base, &q_sl[..b_len], w0, &q0, None, false, c0, h, &p_q0, dirty);
                b.free_n(&p_q0);
            }
            {
                let y_loc = if tprev >= 1 { b.alloc_n(b_step) } else { vec![] };
                let y_ref: &[QubitId] = if tprev == 0 { &y_ovf } else { &y_loc };
                let p_ck = b.alloc_n(extra_pool(b, LEHMER_Q_CAP, 7, 64));
                check_t_next0_fits_inplace(b, &y_base, y_ref, &q_sl[..b_len], &q0, ti, step0_ok, c0, h, &p_ck, dirty);
                b.free_n(&p_ck);
                let mut y_full: Vec<QubitId> = Vec::with_capacity(ti);
                y_full.extend_from_slice(&y_base);
                y_full.extend_from_slice(y_ref);
                let p_adv = b.alloc_n(extra_pool(b, LEHMER_Q_CAP, 0, 96).max(1));
                let nr_adv_need = (b_len + q0_bits).saturating_sub(ti) + 2;
                if b.live as usize + nr_adv_need.saturating_sub(p_adv.len()) <= LEHMER_Q_CAP {
                    div_rem_nr_inv(b, &y_full, &q_sl[..b_len], &q0, Some(step0_ok), c0, h, &p_adv, dirty);
                } else {
                    div_rem_inv(b, &y_full, &q_sl[..b_len], &q0, Some(step0_ok), c0, h, &p_adv, dirty);
                }
                cswap_regs(b, step0_ok, &y_full, &q_sl);
                b.free_n(&p_adv);
                b.free_n(&y_loc);
            }
            {
                let p_q0 = b.alloc_n(extra_pool(b, LEHMER_Q_CAP, nr_res + 2 * (w0 + g0), 64));
                b.x(step0_ok);
                step0_predict_q0(b, &r_sl, &y_base, &q_sl[..b_len], w0, &q0, Some(step0_ok), true, c0, h, &p_q0, dirty);
                b.x(step0_ok);
                b.free_n(&p_q0);
            }
        }
        b.free_n(&q0);
    }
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
            let acc_len = if LEHMER_Q_CAP < 700 {
                LEHMER_Q_CAP.saturating_sub(b.live as usize + 1).clamp(26, 36)
            } else {
                40usize
            };
            let acc = b.alloc_n(acc_len);
            let p_b1 = b.alloc_n(extra_pool(b, LEHMER_Q_CAP, 0, 48));
            let mut y_ext = Vec::with_capacity(ti + 1);
            y_ext.extend_from_slice(&y_sl);
            y_ext.push(sum_ovf);

            b.begin();
            cadd_fast(b, step0_ok, &y_ext, &q_sl, ti + 1, c0, h, &p_b1, dirty);
            b.x(sum_ovf);
            b.and_c(step0_ok, sum_ovf, sum_fits);
            b.x(sum_ovf);
            cadd_fast(b, sum_fits, &y_ext, &q_sl, ti + 1, c0, h, &p_b1, dirty);
            top_prod_acc_signed(b, &acc, &r_sl, &y_ext, 258 - acc_len, false, c0, h, &p_b1, dirty);
            let b1_rec = b.end();

            b.play(&b1_rec, false);
            b.x(acc[acc_len - 1]);
            b.ccx(sum_fits, acc[acc_len - 1], m_p);
            b.x(acc[acc_len - 1]);
            b.play(&b1_rec, true);

            b.free_n(&p_b1);
            b.free_n(&acc);
            b.free(sum_fits);
            b.free(sum_ovf);
        }

        // Advance (y_sl, q_sl) -> (t_{jp-1}, t_{jp}) controlled on m_p, then ONE single map_cp(c=1, m_par=!m_p)!
        {
            let ez = b.alloc_n(if emax <= 15 { 4 } else { 5 });
            let tmp = b.alloc();
            let g_and = b.alloc();
            let one = b.alloc();
            let z_pad = b.alloc_n(emax);
            let full_pool = b.alloc_n(extra_pool(b, LEHMER_Q_CAP, 0, 128));
            let mut z_ext = Vec::with_capacity(a_len + emax);
            z_ext.extend_from_slice(&r_sl);
            z_ext.extend_from_slice(&z_pad);
            let mut map_dirty: Vec<QubitId> = dirty.to_vec();
            if map_dirty.len() < z_ext.len() + 2 && q_reg.len() > ti {
                map_dirty.extend_from_slice(&q_reg[ti..]);
            }

            cadd_fast(b, m_p, &y_sl, &q_sl, ti, c0, h, &full_pool, dirty);
            cswap_regs(b, m_p, &y_sl, &q_sl);

            b.begin();
            neg_mod2k(b, &y_sl, Some(m_p), dirty);
            cadd_fast(b, m_p, &y_sl, &q_sl, ti, c0, h, &full_pool, dirty);
            let ytj_rec = b.end();

            b.play(&ytj_rec, false);
            b.x(one);
            b.x(m_p); // m_par = !m_p (1 if m==1, 0 if m==2)!
            map_cp_fast_g(b, &z_ext, &q_sl, &y_sl, &[one], m_p, step0_ok, emax, tail, &ez, tmp, g_and, c0, h, &full_pool, &map_dirty);
            b.x(m_p);
            b.x(one);
            b.play(&ytj_rec, true);

            b.free_n(&full_pool);
            b.free_n(&z_pad);
            b.free(one);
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
        let g_s11 = if w <= 22 { 2usize } else { 3usize };
        let lzt_m = (if tprev < 64 { 22usize } else { 19usize }).min(tprev.max(1).saturating_sub(1));
        let res_p1 = 2 * w + g_s11 + 4 * b_step + m_lim + 9;
        let res_uv = 2 * w + lzt_m + g_s11 + 11;
        let res_pb = 16 * b_step + m_lim + 14;
        let p_s11 = b.alloc_n(extra_pool(b, LEHMER_Q_CAP, res_p1.max(res_uv).max(res_pb), 64).max(1));
        substep11_predict_and_advance(
            b, &r_sl, &y_sl, &q_sl, tprev, ti, b_step, w, m_lim,
            step0_ok, &a_col, &c_col, m_par_col, c0, h, &p_s11, dirty,
        );
        b.free_n(&p_s11);
    }
    b.cx(m_par_col, sign_lane);

    {
        let ez = b.alloc_n(5);
        let tmp = b.alloc();
        let g_and = b.alloc();
        let y_pad = b.alloc_n(b_step);
        let z_pad = b.alloc_n(emax);
        let full_pool = b.alloc_n(extra_pool(b, LEHMER_Q_CAP, 0, 128));
        let mut y_ext = Vec::with_capacity(ti + b_step);
        y_ext.extend_from_slice(&y_sl);
        y_ext.extend_from_slice(&y_pad);
        let mut z_ext = Vec::with_capacity(a_len + emax);
        z_ext.extend_from_slice(&r_sl);
        z_ext.extend_from_slice(&z_pad);
        let mut map_dirty: Vec<QubitId> = dirty.to_vec();
        if map_dirty.len() < z_ext.len() + 2 && q_reg.len() > ti {
            map_dirty.extend_from_slice(&q_reg[ti..]);
        }

        b.begin();
        qy_to_tj_fast_g(b, &y_ext, &q_sl, &a_col, &c_col, m_par_col, step0_ok, ti + b_step, &ez[..4], tmp, g_and, c0, h, &full_pool, &map_dirty);
        let qy_rec = b.end();
        b.play(&qy_rec, false);
        // After qy_to_tj_fast_g, y_ext holds t_j < 2^{tprev} < 2^{ti}, so y_ext[..ti] has exact same len as q_sl!
        map_cp_fast_g(b, &z_ext, &q_sl, &y_ext[..ti], &c_col, m_par_col, step0_ok, emax, tail, &ez, tmp, g_and, c0, h, &full_pool, &map_dirty);
        b.play(&qy_rec, true);

        b.free_n(&full_pool);
        b.free_n(&z_pad);
        b.free_n(&y_pad);
        b.free(g_and);
        b.free(tmp);
        b.free_n(&ez);
    }

    nz_probe(b, &c_col, step0_ok, None, dirty);
    b.free(step0_ok);
    {
        let res_s5 = 8 * b_step + m_lim + 12;
        let p_s5 = b.alloc_n(extra_pool(b, LEHMER_Q_CAP, res_s5, 128).max(1));
        stage5_reverse_euclid_uncompute(b, &q_sl, &y_sl, tprev, b_step, m_lim, &a_col, &c_col, m_par_col, c0, h, &p_s5, dirty);
        b.free_n(&p_s5);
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
    let r_sl: Vec<QubitId> = ring[0..128].to_vec();
    let y_sl: Vec<QubitId> = (0..128).map(|k| ring[255 - k]).collect();
    let q_sl: Vec<QubitId> = q_reg[0..128].to_vec();

    let c0 = b.alloc();
    let h = b.alloc();
    let b_sw = b.alloc();

    let y_pad = b.alloc_n(q0_bits);
    {
        let ez = b.alloc_n(if emax <= 15 { 4 } else { 5 });
        let tmp = b.alloc();
        let y_v2 = b.alloc_n(emax);
        let p_sw = b.alloc_n(extra_pool(b, LEHMER_Q_CAP, 0, 64));
        let mut y_ext = Vec::with_capacity(128 + q0_bits + emax);
        y_ext.extend_from_slice(&y_sl);
        y_ext.extend_from_slice(&y_pad);
        y_ext.extend_from_slice(&y_v2);

        map_cp_fast_const1(b, &y_ext, &r_sl, &q_sl, emax, tail, &ez, tmp, c0, h, &p_sw, dirty);
        b.free_n(&p_sw);
        b.free_n(&y_v2);
        b.free(tmp);
        b.free_n(&ez);
    }

    {
        let mut ctrls = Vec::with_capacity(q0_bits);
        for &q in &y_pad { b.x(q); ctrls.push(q); }
        mcx_dirty(b, &ctrls, b_sw, dirty);
        for &q in &y_pad { b.x(q); }
    }
    b.cx(b_sw, sign_lane);
    b.cx(sign_lane, m_bit_out);

    {
        let q_sw = b.alloc_n(q0_bits);
        let mut y_div = Vec::with_capacity(128 + q0_bits);
        y_div.extend_from_slice(&y_sl);
        y_div.extend_from_slice(&y_pad);
        b.x(b_sw);
        {
            let p_sw = b.alloc_n(extra_pool(b, LEHMER_Q_CAP, 0, 64).max(1));
            let nr_need = (r_sl.len() + q0_bits).saturating_sub(y_div.len()) + 2;
            if b.live as usize + nr_need.saturating_sub(p_sw.len()) <= LEHMER_Q_CAP {
                div_rem_nr(b, &y_div, &r_sl, &q_sw, Some(b_sw), c0, h, &p_sw, dirty);
            } else {
                div_rem_fixed(b, &y_div, &r_sl, &q_sw, Some(b_sw), c0, h, &p_sw, dirty);
            }
            b.free_n(&p_sw);
        }
        cswap_regs(b, b_sw, &r_sl, &q_sl);
        if LEHMER_Q_CAP < 715 {
            b.free_n(&y_pad);
            let ol = LEHMER_Q_CAP.saturating_sub(b.live as usize + 5).clamp(17, 20);
            erase_q_sw_shifted_mod(b, &y_sl, &r_sl, &q_sl, &q_sw, b_sw, ol, c0, h, dirty);
        } else {
            {
                let y_v2 = b.alloc_n(emax);
                let ez = b.alloc_n(5);
                let tmp = b.alloc();
                let g_and = b.alloc();
                let one_c = b.alloc();
                let p_sw = b.alloc_n(extra_pool(b, LEHMER_Q_CAP, 0, 64).max(1));
                let mut y_ext = Vec::with_capacity(128 + q0_bits + emax);
                y_ext.extend_from_slice(&y_div);
                y_ext.extend_from_slice(&y_v2);

                b.begin();
                b.x(one_c);
                map_cp_fast_g(b, &y_ext, &r_sl, &q_sl, &[one_c], one_c, b_sw, emax, tail, &ez, tmp, g_and, c0, h, &p_sw, dirty);
                b.x(one_c);
                let mcp_rec = b.end();

                b.play(&mcp_rec, false);
                let mut sub_pool = p_sw.clone();
                sub_pool.extend_from_slice(&y_v2);
                for (k, &qk) in q_sw.iter().enumerate() {
                    let nm = r_sl.len().min(y_div.len() - k);
                    csub_fast(b, qk, &y_div[k..], &r_sl[..nm], y_div.len(), c0, h, &sub_pool, dirty);
                }
                div_rem_nr_inv_with_pad(b, &y_div, &r_sl, &q_sw, Some(b_sw), c0, h, &p_sw, dirty, &y_v2);
                b.play(&mcp_rec, true);

                b.free_n(&p_sw);
                b.free(one_c);
                b.free(g_and);
                b.free(tmp);
                b.free_n(&ez);
                b.free_n(&y_v2);
            }
            b.free_n(&y_pad);
        }
        b.x(b_sw);
        b.free_n(&q_sw);
    }

    {
        let ez = b.alloc_n(if emax <= 15 { 4 } else { 5 });
        let tmp = b.alloc();
        let g_and = b.alloc();
        let one = b.alloc();
        let q_v2 = b.alloc_n(emax);
        let p_sw = b.alloc_n(extra_pool(b, LEHMER_Q_CAP, 0, 64));
        let mut q_ext = Vec::with_capacity(128 + emax);
        q_ext.extend_from_slice(&q_sl);
        q_ext.extend_from_slice(&q_v2);
        b.x(one);
        map_cp_fast_g(b, &q_ext, &y_sl, &r_sl, &[one], one, b_sw, emax, tail, &ez, tmp, g_and, c0, h, &p_sw, dirty);
        b.x(one);
        b.free_n(&p_sw);
        b.free_n(&q_v2);
        b.free(one);
        b.free(g_and);
        b.free(tmp);
        b.free_n(&ez);
        cswap_regs(b, b_sw, &r_sl, &q_sl);
        cswap_regs(b, b_sw, &y_sl, &q_sl);
    }

    {
        let w_ck = if LEHMER_Q_CAP < 700 { 23usize } else { 30usize };
        let guard = 3usize;
        let u_ck = b.alloc_n(w_ck + guard);
        let p_sw = b.alloc_n(extra_pool(b, LEHMER_Q_CAP, 0, 64));
        b.begin();
        for &q in &u_ck { b.x(q); }
        top_prod_acc_signed(b, &u_ck, &y_sl, &r_sl, 256 - w_ck - guard, true, c0, h, &p_sw, dirty);
        let u_rec = b.end();
        b.play(&u_rec, false);
        b.x(b_sw);
        ge_probe(b, &u_ck[guard..], &q_sl[128 - w_ck..128], b_sw, None, c0, dirty);
        b.play(&u_rec, true);
        b.free_n(&p_sw);
        b.free_n(&u_ck);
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

pub fn pl_sched_q685() -> Vec<ColSpec> {
    let mut v = Vec::new();
    let mut cur = 0usize;
    // t = 0..16: 4 x B=4 (tapered w=26,26,25,24 -> STRICT Q <= 685!)
    for i in 0..4 {
        let w = if i < 2 { 26 } else if i == 2 { 25 } else { 24 };
        v.push(ColSpec { tprev: cur, ti: cur + 4, b_step: 4, w, q0_bits: 22, m_lim: 6, emax: 22, tail: 31 });
        cur += 4;
    }
    // t = 16..34: 6 x B=3 (w=25 everywhere -> eliminates B=3 Lehmer w=24 stalls, STRICT Q <= 685!)
    for _ in 0..6 {
        v.push(ColSpec { tprev: cur, ti: cur + 3, b_step: 3, w: 25, q0_bits: 22, m_lim: 4, emax: 22, tail: 31 });
        cur += 3;
    }
    // t = 34..50: 8 x B=2 (w=24..23, q0=22 -> eliminates tight w=22 B=2 cols, STRICT Q <= 685!)
    for i in 0..8 {
        let w = if i < 4 { 24 } else { 23 };
        v.push(ColSpec { tprev: cur, ti: cur + 2, b_step: 2, w, q0_bits: 22, m_lim: 3, emax: 22, tail: 31 });
        cur += 2;
    }
    // t = 50..128: 78 x B=1 (tight-to-cap q0 = 22..17, emax = 22 EVERYWHERE -> STRICT Q <= 685!)
    for _ in 0..78 {
        let ti = cur + 1;
        let q0 = if ti <= 60 { 22 } else if ti <= 116 { 21 } else if ti <= 118 { 20 } else if ti <= 120 { 19 } else if ti <= 124 { 18 } else { 17 };
        v.push(ColSpec { tprev: cur, ti, b_step: 1, w: 16, q0_bits: q0, m_lim: 1, emax: 22, tail: 31 });
        cur += 1;
    }
    assert_eq!(cur, 128);
    v
}

pub fn inv_sched_q685() -> Vec<ColSpec> {
    let mut v = Vec::new();
    let mut cur = 0usize;
    // t = 0..45: 9 x B=5
    for i in 0..9 {
        let w = if i < 7 { 28 } else { 27 };
        v.push(ColSpec { tprev: cur, ti: cur + 5, b_step: 5, w, q0_bits: 22, m_lim: 7, emax: 22, tail: 31 });
        cur += 5;
    }
    // t = 45..65: 5 x B=4
    for i in 0..5 {
        let w = if i < 4 { 27 } else { 26 };
        v.push(ColSpec { tprev: cur, ti: cur + 4, b_step: 4, w, q0_bits: 22, m_lim: 6, emax: 22, tail: 31 });
        cur += 4;
    }
    // t = 65..74: 3 x B=3 (STRICT Q <= 685!)
    for i in 0..3 {
        let w = if i < 2 { 25 } else { 24 };
        v.push(ColSpec { tprev: cur, ti: cur + 3, b_step: 3, w, q0_bits: 22, m_lim: 4, emax: 22, tail: 31 });
        cur += 3;
    }
    // t = 74..128: 54 x B=1 (tight-to-cap q0 = 22..18, emax = 22 EVERYWHERE -> STRICT Q <= 685!)
    for _ in 0..54 {
        let ti = cur + 1;
        let q0 = if ti <= 116 { 22 } else if ti <= 120 { 20 } else if ti <= 124 { 19 } else { 18 };
        v.push(ColSpec { tprev: cur, ti, b_step: 1, w: 16, q0_bits: q0, m_lim: 1, emax: 22, tail: 31 });
        cur += 1;
    }
    assert_eq!(cur, 128);
    v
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
    let (sw_q0, sw_em) = if LEHMER_Q_CAP <= 690 { (18usize, 15usize) } else { (22usize, 21usize) };
    if !invert {
        switch_midpoint_256(b, ring, &q_reg, sw_q0, sw_em, last.tail, sign_lane, m_bit_out, dirty);
    } else {
        b.begin();
        switch_midpoint_256(b, ring, &q_reg, sw_q0, sw_em, last.tail, sign_lane, m_bit_out, dirty);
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
    let p1 = b.peak;

    // 4. Fix lambda sign -> y[0..256] = +lambda
    ctrl_neg_nm(b, &y, Some(m_bit), &x);
    ctrl_neg_nm(b, &y, Some(refl_x), &x);

    // 5. T2 = F^{-1}(inv_xr) -> restores xr, uncomputes sign_lane and m_bit! (p_pad freed -> +3 Q!)
    f_self_dual_inv_256(b, &x, sign_lane, m_bit, inv_sched, &y, true);
    let t2 = b.tof;
    let p2 = b.peak;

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
    let p3 = b.peak;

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
            "=== BREAKDOWN: T1={}(pk={}) | T2={}(pk={}) | T3={}(pk={}) | T4={}(pk={}) ===",
            t1 - t0, p1, t2 - t1, p2, t3 - t2b, p3, t4 - t3, b.peak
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

}
