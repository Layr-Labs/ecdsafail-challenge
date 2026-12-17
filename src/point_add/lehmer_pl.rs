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
    add_const_u64, add_signed_tail, add_unsigned, advance_denominators, cofactor_numerator, scale_cofactors, barrel_rot, cadd_fast, check_t_next0_fits_inplace, clz_probe, csub_fast,
    div_rem_inplace_gated, div_rem_inplace_gated_inv, div_rem_inplace_gated_inv_zero_rctl, ge_probe_mcx,
    div_rem_nr_inplace, div_rem_nr_inplace_inv, ge_const_cubes_mcx, step0_bezout_bsearch_buf,
    step0_bezout_bsearch_buf_guarded, step0_bezout_test_ok_buf, step0_bezout_test_ok_buf_guarded,
    step0_zero_q0_bezout_advance_and_erase, step0_zero_q0_bezout_erase_only,
    step0_zero_q0_bezout_fwd, step0_zero_q0_bezout_test_ok,
    step0_zero_q0_bezout_zero_lzt_p1, step0_zero_q0_bezout_zero_lzt_p3,
    erase_qsw_clz_sliced,
    tuck_qsw_from_ypad_nolr, tuck_qsw_from_ypad_nolr_zero_tmp, tuck_qsw_from_ypad_nolr_staged, erase_qsw_tucked_and_untuck_nolr_zoom_ex,
    div_rem_fixed, div_rem_inv, div_rem_inv_gated2, div_rem_nr, div_rem_nr_inv,
    div_rem_nr_inv_with_pad, div_rem_nr_with_pad, erase_midpoint_quotient, fib_drop, ge_probe,
    history_width_rev, map_cp_fast, ge_probe_pool, map_cp_bounded, map_cp_bounded_compressed,
    map_cp_fast_g, map_cp_zero_ez, map_cp_chart, ZeroEzAct, neg_with_pool, nz_probe, nz_probe_pool, predict_denominators, predict_trial,
    predict_trial_common, multithresh_direct_ac_need, multithresh_min_need, multithresh_min_need_nocp, trial_mcx,
    prepare_prediction_inputs, reverse_digit, ReverseDigits, short_mac,
    step0_division, step0_predict_q0, step0_predict_q0_from_u, step0_predict_q0_fused,
    top_prod_acc_signed, top_prod_min_rows, uncompute_ac_from_bd, v2_probe_pool, ColSpec,
};
use super::mask::{ge_const, mcx_dirty};
use crate::circuit::QubitId;
use std::sync::OnceLock;

#[inline]
pub(crate) fn lehmer_w0_max() -> usize {
    let outer = lehmer_outer_q_cap();
    if staged_v4() || staged_products(outer) { return 26; }
    // Verified on W12 (cs-v43-mega 0affc6b) by t1h (pinned FIX_N=12800, id-set identical):
    //   719 (-120k), 720 (-112k), 724 (-69.6k), 728 (-68.5k), 735 (-54.7k), 850 (-19k), 900 (-16.3k), >=1000.
    //   764 & 800 EXCLUDED. Re-certify on W13 tree via t1h.
    let def = 26usize;
    std::env::var("LEHMER_W0_MAX").ok().and_then(|s| s.trim().parse().ok()).unwrap_or(def)
}

#[inline]
fn env_usize(name: &str, default: usize) -> usize {
    std::env::var(name).ok().and_then(|s| s.trim().parse().ok()).unwrap_or(default)
}

#[inline]
pub(crate) fn low_lambda_mode() -> bool {
    env_usize("LEHMER_LOW_LAMBDA", 0) != 0
}

#[inline]
fn use_zero_refl(cap: usize) -> bool {
    cap <= 657 || (cap < 680 && low_lambda_mode())
}

/// Target peak qubit cap for adaptive clean `andc`/`anc` pool sizing.
pub const LEHMER_Q_CAP: usize = 750;

thread_local! {
    static LEHMER_Q_CAP_TLS: std::cell::Cell<usize> = std::cell::Cell::new(
        std::env::var("LEHMER_Q_CAP")
            .ok()
            .and_then(|v| v.trim().parse().ok())
            .unwrap_or(LEHMER_Q_CAP)
    );
    static LEHMER_OUTER_Q_CAP_TLS: std::cell::Cell<usize> = std::cell::Cell::new(
        std::env::var("LEHMER_Q_CAP")
            .ok()
            .and_then(|v| v.trim().parse().ok())
            .unwrap_or(LEHMER_Q_CAP)
    );
}

#[inline]
pub fn set_lehmer_q_cap(cap: usize) {
    LEHMER_Q_CAP_TLS.with(|c| c.set(cap));
}

#[inline]
pub fn lehmer_q_cap() -> usize {
    LEHMER_Q_CAP_TLS.with(|c| c.get())
}

/// Set once at circuit entry (mod.rs / E2E gate) right next to `set_lehmer_q_cap(cap)`.
/// Unlike `LEHMER_Q_CAP_TLS`, `T2/T3` lowering `set_lehmer_q_cap(cap_lo)` never touches this,
/// and empty-env `./benchmark.sh` locks that only bake `cap` in `mod.rs` stay 100% consistent.
#[inline]
pub fn set_lehmer_outer_q_cap(cap: usize) {
    LEHMER_OUTER_Q_CAP_TLS.with(|c| c.set(cap));
}

#[inline]
pub fn lehmer_outer_q_cap() -> usize {
    LEHMER_OUTER_Q_CAP_TLS.with(|c| c.get())
}

/// True when the outer circuit cap is on the 3REG frontier (Q >= 1,000).
/// Stays true across T2/T3 even when `set_lehmer_q_cap(cap_lo)` lowers TLS cap,
/// so all 4 traversals use the `t1h`-verified Wave 9 CN21+PAD25+MAP_TAIL=31 stack
/// while Q < 1,000 preserves low-λ defaults.
#[inline]
pub fn lehmer_w9_3reg() -> bool {
    lehmer_outer_q_cap() >= 1000
}

#[inline]
pub(crate) fn lehmer_local_tape_enabled() -> bool {
    std::env::var("LEHMER_LOCAL_TAPE").map(|v| v != "0").unwrap_or(true)
}

#[inline]
fn extra_pool(b: &B, cap: usize, reserve: usize, max_extra: usize) -> usize {
    cap.saturating_sub(b.live as usize + reserve).min(max_extra)
}

/// Exact Fibonacci upper bound on `bl(e_s)` at Lehmer step `s` inside a `B`-bit macro-block:
/// `t_{j+1+s} >= F_{s+1} * Tprev` and `t_{j+2+s} = q_s * t_{j+1+s} + t_{j+s} < 2^B * Tprev`,
/// with `0 <= dw_s <= u_s => e_s = dw_s // v_s <= u_s // v_s = q_s <= (2^B - 1 - F_s) / F_{s+1}`.
#[inline]
pub(crate) fn fib_e_bits(b_step: usize, s: usize) -> usize {
    const FIB: [usize; 37] = [
        0, 1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233, 377, 610, 987, 1597, 2584, 4181,
        6765, 10946, 17711, 28657, 46368, 75025, 121393, 196418, 317811, 514229, 832040, 1346269, 2178309,
        3524578, 5702887, 9227465, 14930352,
    ];
    let f_prev = if s == 0 { 0 } else { FIB[s.min(36)] };
    let f_cur = FIB[(s + 1).min(36)];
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
    ExactFromLane(QubitId),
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
    // The parity probe reverses its entire Euclid walk. At the 18-bit
    // waypoint the caller already has two disjoint, full-size operands.
    // Run on those wires and restore them before returning.
    let in_place = (650..=665).contains(&lehmer_q_cap()) && w == 18 && b_reg.len() == w;
    let u = if in_place { a_reg.to_vec() } else { b.alloc_n(w) };
    let v = if in_place { b_reg.to_vec() } else { b.alloc_n(w) };
    let b_p = b.alloc_n(w);
    let d_p = b.alloc_n(w);
    let ok = b.alloc_n(max_steps);
    let q_tmp = b.alloc_n(w);
    // Step 1 restores tmp before the third step is reached. The
    // recorded ok flags themselves carry the parity at the midpoint.
    let tmp = ok[2];
    let use_nr = (b.live as usize + w + 2) <= lehmer_q_cap();
    let nr_pad = if use_nr { b.alloc_n(w + 2) } else { vec![] };

    b.begin();
    if !in_place {
        for i in 0..w { b.cx(a_reg[i], u[i]); }
        for (i, &q) in b_reg.iter().enumerate() { if i < w { b.cx(q, v[i]); } }
    }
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
    }
    let rec = b.end();
    b.play(&rec, false);
    for &bit in &ok { b.cx(bit, steps_par_out); }
    b.play(&rec, true);

    b.free_n(&nr_pad);
    b.free_n(&q_tmp);
    b.free_n(&ok);
    b.free_n(&d_p);
    b.free_n(&b_p);
    if !in_place {
        b.free_n(&v);
        b.free_n(&u);
    }
}

/// Controlled swap of two single qubits `a <-> b` controlled on `ctl`.
#[inline]
fn cswap_bit(b: &mut B, ctl: QubitId, a: QubitId, q: QubitId) {
    b.cx(q, a);
    b.ccx(ctl, a, q);
    b.cx(q, a);
}

/// Each selected bit uses the next prefix of the same leading-zero run.
/// For offset zero the first swap is controlled by the gate alone.
/// Swaps leave the prefix inputs intact, so a single AND ladder suffices.
fn swap_zero_prefix(
    b: &mut B, gate: QubitId, x: &[QubitId], offset: usize,
    left: &[QubitId], right: &[QubitId], path: &[QubitId],
) {
    assert_eq!(left.len(), right.len());
    if left.is_empty() { return; }
    let n = offset + left.len() - 1;
    assert!(n <= x.len() && n <= path.len());
    let prefix = |k: usize| if k == 0 { gate } else { path[k - 1] };
    for k in 0..n {
        let bit = x[x.len() - 1 - k];
        b.x(bit);
        b.and_c(prefix(k), bit, prefix(k + 1));
    }
    for (k, (&a, &d)) in left.iter().zip(right).enumerate() {
        cswap_bit(b, prefix(k + offset), a, d);
    }
    for k in (0..n).rev() {
        let bit = x[x.len() - 1 - k];
        b.and_u(prefix(k), bit, prefix(k + 1));
        b.x(bit);
    }
}

/// W = (-1)^negative L - previous + current - tie. The carry into
/// the subtraction supplies the tie, and the other carry completes
/// the optional two's complement. This preparation always runs in
/// matched forward and inverse pairs around a gated payload update.
fn prepare_payload_w(
    b: &mut B, l: &[QubitId], negative: QubitId, previous: &[QubitId], current: &[QubitId],
    tie: Option<(QubitId, bool)>, zero: QubitId, c0: QubitId, h: QubitId,
    pool: &[QubitId], dirty: &[QubitId],
) {
    for &q in l { b.cx(negative, q); }
    let toggle = |b: &mut B| {
        if let Some((bit, invert)) = tie {
            b.cx(bit, c0);
            if invert { b.x(c0); }
        }
    };
    // The first column can have an empty previous cofactor and a tie.
    let pad = [zero];
    let rhs = if previous.is_empty() { &pad[..] } else { previous };
    toggle(b);
    add_unsigned(b, l, rhs, true, c0, h, pool, dirty);
    toggle(b);
    b.cx(negative, c0);
    add_unsigned(b, l, current, false, c0, h, pool, dirty);
    b.cx(negative, c0);
}

fn add_zero_c0(b: &mut B, out: &[QubitId], src: &[QubitId], sub: bool, dirty: &[QubitId]) {
    use super::arith::ttk_add;
    let ol = out.len();
    let n = src.len().min(ol);
    if n == 0 || ol == 0 { return; }
    b.begin();
    if ol == 1 {
        b.cx(src[0], out[0]);
    } else if n == ol {
        ttk_add(b, &src[..n], out, None, None);
    } else {
        let pad = ol - n;
        let d = &dirty[..pad];
        let mut a_ext = Vec::with_capacity(ol);
        a_ext.extend_from_slice(&src[..n]);
        a_ext.extend_from_slice(d);
        ttk_add(b, &a_ext, out, None, None);
        if pad == 1 {
            b.cx(d[0], out[n]);
        } else {
            b.begin();
            ttk_add(b, d, &out[n..], None, None);
            let sub_rec = b.end();
            b.play(&sub_rec, true);
        }
    }
    let rec = b.end();
    b.play(&rec, sub);
}

fn prepare_payload_w_zero_h(
    b: &mut B, l: &[QubitId], negative: QubitId, previous: &[QubitId], current: &[QubitId],
    tie: Option<(QubitId, bool)>, c0: QubitId, pool: &[QubitId], dirty: &[QubitId],
) {
    for &q in l { b.cx(negative, q); }
    add_zero_c0(b, l, previous, true, dirty);
    if let Some((bit, invert)) = tie {
        b.cx(bit, c0);
        if invert { b.x(c0); }
        b.begin();
        super::frogdrop::inc_mixed(b, c0, l, pool, dirty);
        let inc_rec = b.end();
        b.play(&inc_rec, true);
        if invert { b.x(c0); }
        b.cx(bit, c0);
    }
    add_zero_c0(b, l, current, false, dirty);
    super::frogdrop::inc_mixed(b, negative, l, pool, dirty);
}

/// Gated variant of `prepare_payload_w`: exact NO-OP when `gate == 0`, computes
/// `W = (-1)^negative L - previous + current - tie` when `gate == 1` using ONE clean `zero` wire.
fn prepare_payload_w_gated(
    b: &mut B, l: &[QubitId], negative: QubitId, previous: &[QubitId], current: &[QubitId],
    tie: Option<(QubitId, bool)>, gate: QubitId, zero: QubitId, c0: QubitId, h: QubitId,
    pool: &[QubitId], dirty: &[QubitId],
) {
    b.and_c(gate, negative, zero);
    for &q in l { b.cx(zero, q); }
    b.and_u(gate, negative, zero);

    if !previous.is_empty() {
        csub_fast(b, gate, l, previous, l.len(), c0, h, pool, dirty);
    }
    if let Some((bit, invert)) = tie {
        if invert { b.x(bit); }
        b.and_c(gate, bit, c0);
        if invert { b.x(bit); }
        add_unsigned(b, l, &[zero], true, c0, h, pool, dirty);
        if invert { b.x(bit); }
        b.and_u(gate, bit, c0);
        if invert { b.x(bit); }
    }

    cadd_fast(b, gate, l, current, l.len(), c0, h, pool, dirty);
    b.and_c(gate, negative, c0);
    add_unsigned(b, l, &[zero], false, c0, h, pool, dirty);
    b.and_u(gate, negative, c0);
}

/// Exact zero-collision `257 Q -> 256 Q + |0>` payload compressor (Wave 10 — `644 Q` persistent floor!):
/// Given `p257[0..257]` holding `(quot, rem)` packed from opposite ends with divisor `div` (len `tprev = 256 - a_len`):
///   - `rem` (`0 <= rem < div < 2^{tprev - lzt}`) in `[p257[256], p257[255], ..., p257[a_len + 1]]` (LSB-first)
///   - `quot_lo = quot mod 2^{a_len + 1}` in `p257[0..a_len + 1]` (LSB-first)
///   - `quot_hi = quot >> (a_len + 1)` (`< 2^{lzt}`) in `p257[a_len + 1..a_len + 1 + lzt]` (LSB-first)
///   - Invariant: `rem + quot * div < p < 2^{256}`.
/// Computes `M = rem + quot * div < 2^{256}` in-place inside `m_reg = [rem_rev[0..tprev], p257[0..a_len]]`,
/// leaving `p257[a_len]` (`m_reg[256]`) IDENTICALLY `|0>` on 100% of inputs (when `gate` is `None` or `|1>`)!
fn pack_pl_256_core(
    b: &mut B,
    p257: &[QubitId],
    div: &[QubitId],
    lzt_max: usize,
    gate: Option<QubitId>,
    c0: QubitId,
    h: QubitId,
    p_div_ext: Option<QubitId>,
    dirty_div: &[QubitId],
    dirty_m: &[QubitId],
) {
    assert_eq!(p257.len(), 257);
    let tprev = div.len();
    let a_len = 256 - tprev;
    let cap_pk = if tprev == 128 { switch_budget(lehmer_q_cap()) } else { lehmer_q_cap() };
    let need_clz_pack = lzt_max > 0 && (b.live as usize + lzt_max + usize::from(p_div_ext.is_none())) > cap_pk;
    if need_clz_pack {
        // 1-qubit CLZ-sliced exact 257 -> 256+0 compressor: handles ANY lzt_max <= 15 using ONLY 1 clean qubit!
        let eq_a = b.alloc();
        let p_div_owned = if p_div_ext.is_none() { b.alloc_n(extra_pool(b, cap_pk, 0, 1)) } else { vec![] };
        let p_div: &[QubitId] = match p_div_ext {
            Some(ref q) => std::slice::from_ref(q),
            None => &p_div_owned,
        };
        for a in 0..=lzt_max {
            let bw = tprev.saturating_sub(a);
            if bw < 2 { break; }
            let mut ctrls = Vec::with_capacity(a + 2);
            if let Some(g) = gate { ctrls.push(g); }
            ctrls.push(div[tprev - 1 - a]);
            for &q in &div[tprev - a..tprev] { b.x(q); ctrls.push(q); }
            mcx_dirty(b, &ctrls, eq_a, dirty_div);
            for &q in &div[tprev - a..tprev] { b.x(q); }

            let mut m_reg: Vec<QubitId> = Vec::with_capacity(257);
            for k in 0..bw { m_reg.push(p257[256 - k]); }
            m_reg.extend_from_slice(&p257[..a_len + 1 + a]);
            div_rem_inplace_gated_inv(b, &m_reg, &div[..bw], a_len + 1 + a, Some(eq_a), c0, h, p_div, dirty_m);
            if a > 0 {
                cswap_bit(b, eq_a, p257[a_len], p257[a_len + a]);
            }

            for &q in &div[tprev - a..tprev] { b.x(q); }
            mcx_dirty(b, &ctrls, eq_a, dirty_div);
            for &q in &div[tprev - a..tprev] { b.x(q); }
        }
        b.free_n(&p_div_owned);
        b.free(eq_a);
        return;
    }
    let d_hi = b.alloc_n(lzt_max);

    // 1. Extract quot_hi[0..lzt] from p257[a_len + 1 + m] into d_hi[m] using h as clean |0> cmp!
    for m in 0..lzt_max {
        let hi = &div[tprev - 1 - m..tprev];
        let mut ctrls = Vec::with_capacity(m + 2);
        if let Some(g) = gate { ctrls.push(g); }
        for &q in hi { b.x(q); ctrls.push(q); }
        mcx_dirty(b, &ctrls, h, dirty_div);
        for &q in hi { b.x(q); }
        cswap_bit(b, h, p257[a_len + 1 + m], d_hi[m]);
        for &q in hi { b.x(q); }
        mcx_dirty(b, &ctrls, h, dirty_div);
        for &q in hi { b.x(q); }
    }

    // 2. M_lo = rem + quot_lo * div < 2^{256} in m_reg (leaving m_reg[256] == p257[a_len] == |0>!)
    let mut m_reg: Vec<QubitId> = Vec::with_capacity(257);
    for k in 0..tprev { m_reg.push(p257[256 - k]); }
    m_reg.extend_from_slice(&p257[..a_len + 1]);
    let p_div_owned = if p_div_ext.is_none() { b.alloc_n(1) } else { vec![] };
    let p_div: &[QubitId] = match p_div_ext {
        Some(ref q) => std::slice::from_ref(q),
        None => &p_div_owned,
    };
    if gate.is_none() {
        div_rem_nr_inplace_inv(b, &m_reg, div, a_len + 1, c0, h, p_div, dirty_m);
    } else {
        div_rem_inplace_gated_inv(b, &m_reg, div, a_len + 1, gate, c0, h, p_div, dirty_m);
    }

    // 3. M[a_len + 1..256] += quot_hi * div[..tprev - 1] and erase d_hi -> |0> gated on (gate & !div[tprev - 1])!
    if lzt_max > 0 {
        b.x(div[tprev - 1]);
        if let Some(g) = gate {
            div_rem_inv_gated2(b, &m_reg[a_len + 1..256], &div[..tprev - 1], &d_hi, g, div[tprev - 1], c0, h, p_div, dirty_m);
        } else {
            div_rem_inv(b, &m_reg[a_len + 1..256], &div[..tprev - 1], &d_hi, Some(div[tprev - 1]), c0, h, p_div, dirty_m);
        }
        b.x(div[tprev - 1]);
    }
    b.free_n(&p_div_owned);
    b.free_n(&d_hi);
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
    let _ = step0_payload_advance_opt(
        b, r_reg, tm1, tj, p_reg, Some(l_pad), tprev, ti, q0_bits,
        step0_ok, sign_lane, tie_mode, c0, h, pool, dirty_d, dirty_l,
    );
}

/// Same as `step0_payload_advance`, but when `l_pad_in` is `None`, allocates `ti - tprev` qubits
/// AFTER `d_hi` is freed (avoiding `d_hi` + `l_pad` overlap!) and returns the allocated `l_pad`.
pub fn step0_payload_advance_opt(
    b: &mut B,
    r_reg: &[QubitId],
    tm1: &[QubitId],
    tj: &[QubitId],
    p_reg: &[QubitId],
    l_pad_in: Option<&[QubitId]>,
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
    step0_payload_inner(b, r_reg, tm1, tj, p_reg, l_pad_in, tprev, ti, q0_bits, step0_ok,
                        sign_lane, tie_mode, c0, h, pool, dirty_d, dirty_l, &[])
}

fn step0_payload_inner(
    b: &mut B,
    r_reg: &[QubitId],
    tm1: &[QubitId],
    tj: &[QubitId],
    p_reg: &[QubitId],
    l_pad_in: Option<&[QubitId]>,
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
    loan: &[QubitId],
) -> Vec<QubitId> {
    let a_len = 256 - tprev;
    let b_len = tj.len();
    let l_top = p_reg.len() - 2;
    let l_sign = p_reg[p_reg.len() - 1];
    let l_gap = p_reg.len() - 257; // 2 for 259-Q, 1 for 258-Q

    // 0. Hoist low_euclid_parity_probe BEFORE e_j allocation (saves 23 Q at peak so w=20 fits Q <= 720!)
    let use_low_probe = tie_mode == TieMode::ExactFromLowProbe || tie_mode == TieMode::Step0LowProbeOnly;
    let tie_q = if use_low_probe { Some(b.alloc()) } else { None };
    if let Some(tq) = tie_q {
        // tq = [j is odd] = 1 ^ ((j - 1) & 1)
        b.x(tq);
        low_euclid_parity_probe(b, tj, tm1, tq, c0, h, pool, dirty_l);
    }

    // 1. Divide d_{j-1} by r_j -> d_j (< r_j < 2^{a_len}) and e_j (when step0_ok == 1)!
    let cap_s1 = if tprev == 128 { switch_budget(lehmer_q_cap()) } else { lehmer_q_cap() };
    // Wave 10: 2-qubit CLZ-sliced Step 0 payload advance (cap <= 656)!
    // Eliminates the q0_bits-qubit d_hi register completely so ANY q0_bits <= 15 fits at peak <= 650 Q!
    let use_clz_slice_s0 = cap_s1 <= 660
        && loan.is_empty()
        && tprev > 0
        && ti == tprev + 1
        && b_len == tprev
        && l_gap == 1
        && tie_q.is_none()
        && l_pad_in.is_some()
        && q0_bits >= 2
        && (b.live as usize + q0_bits) > cap_s1;
    if use_clz_slice_s0 {
        let l_pad0 = l_pad_in.unwrap()[0];
        let eq_a = b.alloc();
        let e_nz = b.alloc();
        let p_sl_extra = b.alloc_n(extra_pool(b, cap_s1, 0, 64));
        let pool_sl = &[pool, &p_sl_extra].concat()[..];
        let mut dirty_s1: Vec<QubitId> = Vec::with_capacity(tm1.len() + tj.len());
        dirty_s1.extend_from_slice(tm1);
        dirty_s1.extend_from_slice(tj);
        let tie = match tie_mode {
            TieMode::ExactFromParity => Some((sign_lane, true)),
            TieMode::ExactFromLane(ep) => Some((ep, true)),
            TieMode::Zero => None,
            _ => unreachable!(),
        };
        let mut l_div_full: Vec<QubitId> = Vec::with_capacity(ti + 1);
        for k in 0..ti { l_div_full.push(p_reg[l_top - k]); }
        l_div_full.push(l_pad0);
        let mut l_ext_full = l_div_full.clone();
        l_ext_full.push(l_sign);

        for a in 0..q0_bits {
            let bw = b_len.saturating_sub(a);
            if bw < 2 { break; }
            let mut ctrls = Vec::with_capacity(a + 2);
            ctrls.push(step0_ok);
            ctrls.push(tj[b_len - 1 - a]);
            for &q in &tj[b_len - a..b_len] { b.x(q); ctrls.push(q); }
            mcx_dirty(b, &ctrls, eq_a, dirty_l);
            for &q in &tj[b_len - a..b_len] { b.x(q); }

            // 1. In-place division of d_{j-1} in [p_reg[0..a_len+a+1], l_pad0] by r_reg -> (d_j, e_j < 2^{a+2})
            //    Note: q_0 < 2^{a+2} (since t_{j+1} < 2^{ti} and t_j >= 2^{b_len - a - 1}), so e_j needs a+2 bits!
            //    Appending l_pad0 (already |0>) gives the exact (a+2)-th bit of e_j at bit ti of l_div_full!
            let mut d_full: Vec<QubitId> = Vec::with_capacity(a_len + a + 2);
            d_full.extend_from_slice(&p_reg[..a_len + a + 1]);
            d_full.push(l_pad0);
            div_rem_inplace_gated(b, &d_full, r_reg, a + 2, Some(eq_a), c0, h, pool_sl, &dirty_s1);

            // 2. Reverse e_sl = p_reg[a_len..a_len+a+1] into e_rev = [p_reg[a_len+a]..=p_reg[a_len]]
            for k in 0..((a + 1) / 2) {
                cswap_bit(b, eq_a, p_reg[a_len + k], p_reg[a_len + a - k]);
            }

            // 3. Forward w0_prep_short on [l_base[0..bw], l_sign] (exact: -2^bw < W0 < t_j < 2^bw!)
            let l_base = &l_div_full[..bw];
            let mut l_ext_short: Vec<QubitId> = Vec::with_capacity(bw + 1);
            l_ext_short.extend_from_slice(l_base);
            l_ext_short.push(l_sign);
            b.and_c(eq_a, l_sign, e_nz);
            neg_with_pool(b, l_base, e_nz, pool_sl, dirty_l);
            b.and_u(eq_a, l_sign, e_nz);
            prepare_payload_w_gated(b, &l_ext_short, sign_lane, &tm1[..bw], &tj[..bw], tie, eq_a, e_nz, c0, h, pool_sl, dirty_l);

            // 4. Add e_j * t_j and erase e_j in place on l_div_full = [l_base, e_rev, l_pad0] (q_bits = a + 2)!
            //    MUST use div_rem_inplace_gated_inv (NOT zero_rctl!) because l_div_full[bw..] is nonzero when eq_a == 0!
            b.x(l_sign);
            b.and_c(eq_a, l_sign, e_nz);
            div_rem_inplace_gated_inv(b, &l_div_full, &tj[..bw], a + 2, Some(e_nz), c0, h, pool_sl, dirty_l);
            b.and_u(eq_a, l_sign, e_nz);
            b.x(l_sign);

            // 5. Sign-extend l_sign into [e_rev, l_pad0] and play full w0_prep backwards gated on eq_a!
            b.and_c(eq_a, l_sign, e_nz);
            for &q in &l_div_full[bw..] { b.cx(e_nz, q); }
            b.and_u(eq_a, l_sign, e_nz);

            b.begin();
            b.and_c(eq_a, l_sign, e_nz);
            neg_with_pool(b, &l_div_full, e_nz, pool_sl, dirty_l);
            b.and_u(eq_a, l_sign, e_nz);
            prepare_payload_w_gated(b, &l_ext_full, sign_lane, &tm1[..bw], &tj[..bw], tie, eq_a, e_nz, c0, h, pool_sl, dirty_l);
            let w0_full_rec = b.end();
            b.play(&w0_full_rec, true);

            for &q in &tj[b_len - a..b_len] { b.x(q); }
            mcx_dirty(b, &ctrls, eq_a, dirty_l);
            for &q in &tj[b_len - a..b_len] { b.x(q); }
        }
        b.free_n(&p_sl_extra);
        b.free(e_nz);
        b.free(eq_a);
        return vec![];
    }
    // At the midpoint d[128] is zero on the bypass branch. On the
    // active branch it can become the low bit of the quotient in situ.
    // W has a separate sign, so its 128-bit body ends just above d[128].
    let compact_gap = cap_s1 == 652 && tprev == 128 && l_gap == 1
        && l_pad_in.is_none() && ti == tprev + q0_bits && q0_bits == 8;
    let e_j = if tprev == 0 {
        let e_j = b.alloc_n(q0_bits);
        step0_division(b, &p_reg[..256], r_reg, &e_j, step0_ok, c0, h, pool, dirty_d, &[], false);
        e_j
    } else {
        let lzt_max = (q0_bits).min(b_len.saturating_sub(1)).min(30);
        let use_inplace_div = cap_s1 < 680
            && loan.is_empty()
            && q0_bits >= 2
            && lzt_max + 1 >= q0_bits
            && (b.live as usize + q0_bits + lzt_max + 1) > cap_s1;
        if use_inplace_div {
            // Exact bound: e_j < 2^{q0_bits} and r_j < 2^{a_len} => d_{j-1} < 2^{a_len + q0_bits},
            // so d_hi only needs q0_bits wires; ge_const_cubes_mcx needs ZERO ge_chain / do_sw (-4 Q!).
            let lzt_ip_max = (q0_bits - 1).min(b_len.saturating_sub(1)).min(30);
            let d_hi = if compact_gap {
                [&[p_reg[a_len]][..], &b.alloc_n(q0_bits - 1)].concat()
            } else { b.alloc_n(q0_bits) };
            // When l_pad_in is provided and pool is empty (Phase 2 tight Q<=656), l_pad_in[0] is |0> throughout Step 1!
            let s1_loan: Option<QubitId> = if pool.is_empty() { l_pad_in.and_then(|lp| lp.first().copied()) } else { None };
            if cap_s1 < 665 || (cap_s1 < 680 && low_lambda_mode()) {
                // Wave 7/10 ultra-low-Q (cap < 665): direct mcx_dirty on !tj[b_len - m .. b_len] (ZERO lzt -> -4 Q!)
                // At cap_s1 <= 656, reuse clean c0 as cmp (-1 Q FREE!)
                let cmp_opt = if pool.is_empty() && s1_loan.is_none() && cap_s1 > 656 { Some(b.alloc()) } else { None };
                let cmp = cmp_opt.unwrap_or_else(|| if !pool.is_empty() { pool[0] } else if let Some(lq) = s1_loan { lq } else { c0 });
                if !compact_gap { cswap_bit(b, step0_ok, p_reg[a_len], d_hi[0]); }
                for m in 1..=lzt_ip_max {
                    let hi = &tj[b_len - m..b_len];
                    let mut ctrls = Vec::with_capacity(m + 1);
                    ctrls.push(step0_ok);
                    for &q in hi { b.x(q); ctrls.push(q); }
                    mcx_dirty(b, &ctrls, cmp, dirty_l);
                    for &q in hi { b.x(q); }
                    cswap_bit(b, cmp, p_reg[a_len + m], d_hi[m]);
                    for &q in hi { b.x(q); }
                    mcx_dirty(b, &ctrls, cmp, dirty_l);
                    for &q in hi { b.x(q); }
                }
                if let Some(c) = cmp_opt { b.free(c); }
            } else {
                let lzt_ip_w = if lzt_ip_max <= 7 { 3usize } else if lzt_ip_max <= 15 { 4usize } else { 5usize };
                let lzt = b.alloc_n(lzt_ip_w);
                let cmp = b.alloc();

                b.begin();
                clz_probe(b, tj, &lzt, lzt_ip_max, cmp, dirty_l);
                let clz_rec = b.end();
                b.play(&clz_rec, false);
                cswap_bit(b, step0_ok, p_reg[a_len], d_hi[0]);
                for m in 1..=lzt_ip_max {
                    ge_const_cubes_mcx(b, &lzt, m, cmp, &[step0_ok], dirty_l);
                    cswap_bit(b, cmp, p_reg[a_len + m], d_hi[m]);
                    ge_const_cubes_mcx(b, &lzt, m, cmp, &[step0_ok], dirty_l);
                }
                b.play(&clz_rec, true);
                b.free(cmp);
                b.free_n(&lzt);
            }

            let full = [&p_reg[..a_len], &d_hi].concat();
            let p_div = b.alloc_n(extra_pool(b, cap_s1, 0, 64));
            let mut div_pool = [pool, &p_div].concat();
            if div_pool.is_empty() {
                if let Some(lq) = s1_loan { div_pool.push(lq); }
            }
            div_rem_inplace_gated(b, &full, r_reg, q0_bits, Some(step0_ok), c0, h, &div_pool, dirty_d);
            b.free_n(&p_div);
            d_hi
        } else {
            let lzt_w = if lzt_max <= 15 { 4usize } else { 5usize };
            let extra = b.alloc_n(lzt_max + 1 - loan.len());
            let d_hi = [loan, &extra].concat();
            // If q0[k] is set then tj * 2^k < 2^ti. Thus tj, and
            // consequently tm1, have at least k-B leading zero bits.
            // Park those digits in tm1 only for the division of d by r.
            let park = |b: &mut B, count: &[QubitId], flag: QubitId| {
                for (i, &bit) in loan.iter().enumerate() {
                    let k = q0_bits - loan.len() + i;
                    let threshold = (k - (ti - tprev)) as isize;
                    ge_const(b, count, threshold, flag, pool);
                    cswap_bit(b, flag, tm1[tprev - 1 - i], bit);
                    ge_const(b, count, threshold, flag, pool);
                }
            };
            if !loan.is_empty() {
                let count = b.alloc_n(lzt_w);
                let flag = b.alloc();
                b.begin();
                clz_probe(b, tj, &count, lzt_max, flag, dirty_l);
                let rec = b.end();
                b.play(&rec, false);
                park(b, &count, flag);
                b.play(&rec, true);
                b.free(flag);
                b.free_n(&count);
            }
            let e_j = b.alloc_n(q0_bits);
            // The quotient is still clean. Bit k of d_hi is present iff
            // the first k bits of tj are zero and this column advances.
            swap_zero_prefix(b, step0_ok, tj, 0, &p_reg[a_len..a_len + d_hi.len()], &d_hi, &e_j);

            // The high limb only exists on enabled inputs. Treat the
            // low limb as the inactive width. The biased divider touches
            // the high inputs only by XOR with !step0_ok, which is zero
            // when they contain data. Its narrowing rows can now reuse
            // the sign extension immediately. One-bit trials instead use
            // a comparison over the complete dividend.
            if q0_bits >= 2 {
                step0_division(b, &p_reg[..a_len], r_reg, &e_j, step0_ok, c0, h, pool, dirty_d, &d_hi, false);
            } else {
                let full = [&p_reg[..a_len], &d_hi].concat();
                div_rem_nr(b, &full, r_reg, &e_j, Some(step0_ok), c0, h, pool, dirty_d);
            }

            b.free_n(&extra);
            if !loan.is_empty() {
                let count = b.alloc_n(lzt_w);
                let flag = b.alloc();
                b.begin();
                clz_probe(b, tj, &count, lzt_max, flag, dirty_l);
                let rec = b.end();
                b.play(&rec, false);
                park(b, &count, flag);
                b.play(&rec, true);
                b.free(flag);
                b.free_n(&count);
            }
            e_j
        }
    };

    // 2. Update L_{j-1} -> L_j AND erase e_j -> |0> in ONE div_rem_inv!
    // Wave 3/5 in-place Step 2 (strictly cap_s1 < 680): reuse e_j directly as l_pad_owned
    // when l_pad_in is None and ti - tprev == q0_bits (e.g. SWITCH Block 2 -> saves -q0_bits Q!)
    let use_inplace_lpad = cap_s1 < 680
        && l_pad_in.is_none()
        && ti > tprev
        && (ti - tprev) == q0_bits
        && q0_bits >= 2
        && tprev == b_len
        && (b.live as usize + q0_bits + 2) > cap_s1;
    if use_inplace_lpad {
        let l_gap = if compact_gap { 0 } else { l_gap };
        let mut l_work_short: Vec<QubitId> = Vec::with_capacity(tprev + l_gap);
        for k in 0..(tprev + l_gap) { l_work_short.push(p_reg[l_top - k]); }
        let mut l_ext_short = l_work_short.clone();
        l_ext_short.push(l_sign);

        let mut l_work = l_work_short.clone();
        l_work.extend_from_slice(&e_j);
        let mut l_ext = l_work.clone();
        l_ext.push(l_sign);

        let drop_gtmp = cap_s1 <= 657;
        let reuse_c0_enz = h == c0 && drop_gtmp && cap_s1 <= 654 && !tm1.is_empty();
        let g_tmp_opt = if drop_gtmp { None } else { Some(b.alloc()) };
        let e_nz_opt = if reuse_c0_enz { None } else { Some(b.alloc()) };
        let e_nz = e_nz_opt.unwrap_or(c0);
        let p_s2_extra = b.alloc_n(extra_pool(b, cap_s1, 0, 96));
        let pool_s2 = &[pool, &p_s2_extra].concat()[..];

        let tie = match tie_mode {
            TieMode::ExactFromParity => Some((sign_lane, true)),
            TieMode::ExactFromLowProbe | TieMode::Step0LowProbeOnly => Some((tie_q.unwrap(), false)),
            TieMode::ExactFromLane(ep) => Some((ep, true)),
            TieMode::Zero => None,
        };

        // 2a. Forward w0_prep on short (tprev+l_gap+1)-wire register (fits exact W0 in two's complement!)
        // When drop_gtmp, e_nz is still |0> here so lend it to prepare_payload_w (as h if h==c0, else as zero)!
        let h_prep = if h == c0 { e_nz } else { h };
        let g_prep = g_tmp_opt.unwrap_or(e_nz);
        neg_with_pool(b, &l_work_short, l_sign, pool_s2, dirty_l);
        if reuse_c0_enz {
            prepare_payload_w_zero_h(b, &l_ext_short, sign_lane, tm1, tj, tie, c0, pool_s2, dirty_l);
        } else {
            prepare_payload_w(b, &l_ext_short, sign_lane, tm1, tj, tie, g_prep, c0, h_prep, pool_s2, dirty_l);
        }

        // 2b. Compute e_nz = [e_j != 0] and run div_rem_inplace_gated_inv on [l_work_short[..tprev], e_j]!
        nz_probe(b, &e_j, e_nz, None, dirty_l);
        let mut l_div: Vec<QubitId> = Vec::with_capacity(tprev + q0_bits);
        l_div.extend_from_slice(&l_work_short[..tprev]);
        l_div.extend_from_slice(&e_j);
        if drop_gtmp {
            div_rem_inplace_gated_inv_zero_rctl(b, &l_div, tj, q0_bits, e_nz, c0, h, pool_s2, dirty_l);
        } else {
            let g_tmp = g_tmp_opt.unwrap();
            let div_pool_owned = if pool_s2.is_empty() { vec![g_tmp] } else { vec![] };
            let div_pool: &[QubitId] = if pool_s2.is_empty() { &div_pool_owned } else { pool_s2 };
            div_rem_inplace_gated_inv(b, &l_div, tj, q0_bits, Some(e_nz), c0, h, div_pool, dirty_l);
        }

        // Shift bits [tprev..tprev+l_gap] from e_j[0..l_gap] into l_work_short[tprev..tprev+l_gap], cyclic-right-shift e_j by l_gap!
        for j in 0..l_gap {
            cswap_bit(b, e_nz, l_work_short[tprev + j], e_j[j]);
        }
        for _ in 0..l_gap {
            for i in 0..(q0_bits - 1) {
                cswap_bit(b, e_nz, e_j[i], e_j[i + 1]);
            }
        }

        // 2c. Uncompute e_nz = step0_ok & !l_sign & [l_work >= tj]
        let lw_full = ti + l_gap;
        b.x(l_ext[lw_full]);
        if reuse_c0_enz {
            let d_msb = dirty_l[0];
            let d_rest = &dirty_l[1..];
            let mut l_cmp = Vec::with_capacity(lw_full + 1);
            l_cmp.extend_from_slice(&l_ext[..lw_full]);
            l_cmp.push(d_msb);
            mcx_dirty(b, &[step0_ok, l_ext[lw_full], d_msb], e_nz, d_rest);
            add_zero_c0(b, &l_cmp, tj, true, d_rest);
            mcx_dirty(b, &[step0_ok, l_ext[lw_full], d_msb], e_nz, d_rest);
            add_zero_c0(b, &l_cmp, tj, false, d_rest);
            mcx_dirty(b, &[step0_ok, l_ext[lw_full]], e_nz, dirty_l);
        } else if let Some(g_tmp) = g_tmp_opt {
            b.and_c(step0_ok, l_ext[lw_full], g_tmp);
            ge_probe_pool(b, &l_ext[..lw_full], tj, e_nz, Some(g_tmp), c0, pool_s2, dirty_l);
            b.and_u(step0_ok, l_ext[lw_full], g_tmp);
        } else {
            ge_probe_mcx(b, &l_ext[..lw_full], tj, e_nz, &[step0_ok, l_ext[lw_full]], None, c0, pool_s2, dirty_l);
        }
        b.x(l_ext[lw_full]);

        // 2d. Unconditionally sign-extend l_sign into e_j, then play full ungated w0_prep backwards!
        for &q in &e_j { b.cx(l_sign, q); }
        b.begin();
        neg_with_pool(b, &l_work, l_sign, pool_s2, dirty_l);
        if reuse_c0_enz {
            prepare_payload_w_zero_h(b, &l_ext, sign_lane, tm1, tj, tie, c0, pool_s2, dirty_l);
        } else {
            prepare_payload_w(b, &l_ext, sign_lane, tm1, tj, tie, g_prep, c0, h_prep, pool_s2, dirty_l);
        }
        let w0_prep_full = b.end();
        b.play(&w0_prep_full, true);

        b.free_n(&p_s2_extra);
        if let Some(en) = e_nz_opt { b.free(en); }
        if let Some(g_tmp) = g_tmp_opt { b.free(g_tmp); }
        if let Some(tq) = tie_q {
            low_euclid_parity_probe(b, tj, tm1, tq, c0, h, pool, dirty_l);
            b.x(tq);
            b.free(tq);
        }
        return if compact_gap { e_j[1..].to_vec() } else { e_j };
    }
    // Allocate l_pad NOW (after d_hi is freed!) if caller deferred it!
    let l_pad_owned = if l_pad_in.is_none() { b.alloc_n(ti - tprev) } else { vec![] };
    let l_pad_ref: &[QubitId] = l_pad_in.unwrap_or(&l_pad_owned);
    let mut l_work: Vec<QubitId> = Vec::with_capacity(ti + l_gap);
    for k in 0..(tprev + l_gap) {
        l_work.push(p_reg[l_top - k]);
    }
    l_work.extend_from_slice(l_pad_ref);
    assert_eq!(l_work.len(), ti + l_gap);

    // l_ext = [l_work[0..ti+l_gap], l_sign] (len ti + l_gap + 1, two's complement!)
    let mut l_ext: Vec<QubitId> = Vec::with_capacity(ti + l_gap + 1);
    l_ext.extend_from_slice(&l_work);
    l_ext.push(l_sign);

    let cap = if tprev == 128 { switch_budget(lehmer_q_cap()) } else { lehmer_q_cap() };
    let drop_gtmp_p2 = cap <= 660 && tprev > 0 && (b.live as usize + 1) > cap;
    let g_tmp_opt = if drop_gtmp_p2 { None } else { Some(b.alloc()) };
    let p_s2_extra = b.alloc_n(extra_pool(b, cap, 0, 128));
    let pool_s2 = &[pool, &p_s2_extra].concat()[..];

    b.begin();
    neg_with_pool(b, &l_work, l_sign, pool_s2, dirty_l);
    let tie = match tie_mode {
        TieMode::ExactFromParity => Some((sign_lane, true)),
        TieMode::ExactFromLowProbe | TieMode::Step0LowProbeOnly => Some((tie_q.unwrap(), false)),
        TieMode::ExactFromLane(ep) => Some((ep, true)),
        TieMode::Zero => None,
    };
    let g_prep = g_tmp_opt.unwrap_or(c0);
    prepare_payload_w(b, &l_ext, sign_lane, tm1, tj, tie, g_prep, c0, h, pool_s2, dirty_l);
    let w0_prep = b.end();
    b.play(&w0_prep, false);

    // The reverse payload digit is zero for negative W and floor(W/tj)
    // otherwise. Adding e_j*tj preserves the sign. Thus nonnegative
    // W with e_j=0 is a valid zero quotient too, including W=0.
    // On disabled inputs the two preparations simply cancel.
    b.x(l_sign);
    if let Some(g_tmp) = g_tmp_opt {
        b.and_c(step0_ok, l_sign, g_tmp);
        let pad_n_l = (b_len + q0_bits).saturating_sub(ti + l_gap) + 1;
        let extra_l = (pad_n_l + 1).saturating_sub(pool_s2.len());
        if (b.live as usize + extra_l) <= lehmer_q_cap() {
            step0_division(b, &l_ext[..ti + l_gap], tj, &e_j, g_tmp, c0, h, pool_s2, dirty_l, &[], true);
        } else {
            div_rem_inv(b, &l_ext[..ti + l_gap], tj, &e_j, Some(g_tmp), c0, h, pool_s2, dirty_l);
        }
        b.and_u(step0_ok, l_sign, g_tmp);
    } else {
        div_rem_inv_gated2(b, &l_ext[..ti + l_gap], tj, &e_j, step0_ok, l_sign, c0, h, pool_s2, dirty_l);
    }
    b.x(l_sign);

    // Reverse w0_prep: restores L_j into canonical signed-magnitude (l_work, l_sign)!
    b.play(&w0_prep, true);

    b.free_n(&p_s2_extra);
    if let Some(g_tmp) = g_tmp_opt { b.free(g_tmp); }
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
    top_margin: usize,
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
    let y_v2_len = top_margin.saturating_sub(q0_bits).max(2);
    let emax_ex = 19usize.min(q0_bits + y_v2_len - 1);

    let y_pad = b.alloc_n(y_pad_len);
    let y_v2 = b.alloc_n(y_v2_len);
    let ez = b.alloc_n(5);
    let tmp = b.alloc();
    let one_c = b.alloc();
    let g_and_opt = if gate.is_some() { Some(b.alloc()) } else { None };
    let p_ex = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, 64));

    let mut y_div = Vec::with_capacity(y_div_len);
    y_div.extend_from_slice(y_base);
    y_div.extend_from_slice(&y_pad);

    let mut y_ext = Vec::with_capacity(y_div_len + y_v2_len);
    y_ext.extend_from_slice(&y_div);
    y_ext.extend_from_slice(&y_v2);

    b.begin();
    b.x(one_c);
    if let Some(act) = gate {
        map_cp_fast_g(b, &y_ext, r_sl, tj, &[one_c], one_c, act, emax_ex, 28, &ez, tmp, g_and_opt.unwrap(), c0, h, &p_ex, dirty);
    } else {
        map_cp_fast(b, &y_ext, r_sl, tj, &[one_c], one_c, emax_ex, 28, &ez, tmp, c0, h, &p_ex, dirty);
    }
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
        let mut sub_pool = p_ex.clone();
        sub_pool.extend_from_slice(&y_v2);
        for (k, &qk) in q0.iter().enumerate() {
            if k >= y_div_len { break; }
            let nm = a_len.min(y_div_len - k);
            csub_fast(b, qk, &y_div[k..], &r_sl[..nm], y_div_len, c0, h, &sub_pool, dirty);
        }
        div_rem_nr_inv_with_pad(b, &y_div, r_sl, q0, gate, c0, h, &p_ex, dirty, &y_v2);
    }
    b.play(&mcp_rec, true);

    b.free_n(&p_ex);
    if let Some(ga) = g_and_opt { b.free(ga); }
    b.free(one_c);
    b.free(tmp);
    b.free_n(&ez);
    b.free_n(&y_v2);
    b.free_n(&y_pad);
}

/// Late Step 0. Digit k>0 is written only when sh >= k, where
/// sh = (clz(r) + clz(tj) + d_shift) mod 32 and d_shift <= 1.
/// In that branch there are at least k-1 leading zeros across r and
/// tm1 <= tj. Set aside digit 1 as well, then borrow the zero prefix.
/// Either side of the division restores the original input layout before
/// the fit test. This keeps the fused predictor's product truncations.
fn step0_compact(
    b: &mut B, r: &[QubitId], tm1: &[QubitId], ovf: &[QubitId], tj: &[QubitId],
    w: usize, q: &[QubitId], ok: QubitId, c0: QubitId, h: QubitId, dirty: &[QubitId],
) {
    use super::lehmer_inv::{add_mod2k_c, check_t_next0_fits_inplace, div_shifted_u0_by_d0};
    let n = w + if low_pareto() { 3 } else { 2 };
    let u = b.alloc_n(n);
    let numerator = |b: &mut B, inverse: bool| {
        let pool = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, 64));
        b.begin();
        if lehmer_q_cap() <= 703 {
            top_prod_acc_signed(b, &u, tm1, r, 256 - n, false, c0, h, &pool, dirty);
        } else {
            top_prod_min_rows(b, &u, r, tm1, 256 - n, false, c0, h, &pool, dirty);
        }
        for &bit in &u { b.x(bit); }
        let rec = b.end();
        b.play(&rec, inverse);
        b.free_n(&pool);
    };
    numerator(b, false);

    let rt = &r[r.len() - n - 26..];
    let tt = &tj[tj.len() - n - 26..];
    let slots = [&tm1[tm1.len() - 26..], &rt[..26]].concat();
    let tmp = ovf[0];
    let low = 2;
    let digits = [&q[..low], &slots[26..26 + q.len() - low]].concat();
    for erase in [false, true] {
        let pad = b.alloc_n(n - (q.len() - low));
        let d = [&q[low..], &pad].concat();
        let shift = b.alloc_n(5);
        let aux = b.alloc_n(5);
        let d_shift = aux[4];
        let pool = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, 64));
        let work = [&pool[..], &ovf[1..]].concat();
        b.begin();
        let rev_t: Vec<_> = tt.iter().rev().copied().collect();
        v2_probe_pool(b, &rev_t, &aux, 26, None, tmp, &work, dirty);
        let count_t = b.end();

        b.begin();
        let rev_r: Vec<_> = rt.iter().rev().copied().collect();
        v2_probe_pool(b, &rev_r, &shift, 26, None, tmp, &work, dirty);
        b.play(&count_t, false);
        barrel_rot(b, rt, &shift, false);
        // The low 26 bits of normalized r are never read by the signed
        // product. Move the two adjacent zero runs to start at slots[26].
        barrel_rot(b, &slots, &aux, false);
        add_mod2k_c(b, &shift, &aux, None, tmp, dirty);
        let normalize = b.end();

        // The transfer uses [shift >= k-1]. Even when d_shift=0
        // and digit k was skipped, the corresponding slot is zero.
        b.begin();
        for k in low..q.len() {
            let threshold = (k - 1) as isize;
            if work.len() >= 4 {
                ge_const(b, &shift, threshold, tmp, &work);
                cswap_bit(b, tmp, digits[k], q[k]);
                ge_const(b, &shift, threshold, tmp, &work);
            } else {
                // Equality at k-2 toggles the running [shift < k-1].
                let mask = |b: &mut B| {
                    for (i, &bit) in shift.iter().enumerate() {
                        if ((k - 2) >> i) & 1 == 0 { b.x(bit); }
                    }
                };
                mask(b);
                mcx_dirty(b, &shift, tmp, dirty);
                mask(b);
                b.x(tmp);
                cswap_bit(b, tmp, digits[k], q[k]);
                b.x(tmp);
            }
        }
        if work.len() < 4 {
            // Close the running predicate from the first differing bit.
            let bound = q.len() - low;
            for i in 0..shift.len() {
                if bound >> i & 1 == 0 { continue; }
                let mask = |b: &mut B| {
                    b.x(shift[i]);
                    for (j, &bit) in shift.iter().enumerate().skip(i+1) {
                        if (bound >> j) & 1 == 0 { b.x(bit); }
                    }
                };
                mask(b);
                mcx_dirty(b, &shift[i..], tmp, dirty);
                mask(b);
            }
        }
        let transfer = b.end();

        b.begin();
        barrel_rot(b, tt, &aux, false);
        top_prod_acc_signed(b, &d, rt, tt, rt.len() + tt.len() - n, false, c0, h, &work, dirty);
        barrel_rot(b, tt, &aux, true);
        b.play(&count_t, true);
        b.x(d_shift);
        b.cx(d[n-1], d_shift);
        for i in (1..n).rev() { cswap_bit(b, d_shift, d[i], d[i-1]); }
        add_const_u64(b, &shift, 1, Some(d_shift), false, dirty);
        let divisor = b.end_carry_pair();

        b.play(&normalize, false);
        if erase { b.play(&transfer, true); }
        b.play(&divisor, false);
        let div_pool = [&aux[3..4], &work].concat();
        if erase { b.x(ok); }
        div_shifted_u0_by_d0(b, &u, &aux[..2], &d, &shift, &digits,
                             erase.then_some(ok), erase, tmp, aux[2], c0, h, &div_pool, dirty);
        if erase { b.x(ok); }
        b.play(&divisor, true);
        b.play(&transfer, false);
        b.play(&normalize, true);
        b.free_n(&pool);
        b.free_n(&aux);
        b.free_n(&shift);
        b.free_n(&pad);
        if !erase {
            let check = b.alloc_n(extra_pool(b, lehmer_q_cap(), 6, 64));
            check_t_next0_fits_inplace(b, tm1, ovf, tj, q, tj.len() + ovf.len(), ok, c0, h, &check, dirty);
            b.free_n(&check);
        }
    }
    numerator(b, true);
    b.free_n(&u);
}

/// When the full-width fused predictor spills, borrow the quotient's
/// high wires instead. Keep the tiered exact fallback for smaller layouts.
fn compact_width(live: usize, tprev: usize, _step: usize, qbits: usize, w: usize) -> Option<usize> {
    let cap = lehmer_q_cap();
    let w_target = w.max(lehmer_w0_max());
    let trig_w = w.max(env_usize("LEHMER_COMPACT_TRIG", 24));
    let t_min_compact = if cap < 680 { 55usize } else { 70usize };
    if tprev < t_min_compact || !(3..=28).contains(&qbits) || live + 2*trig_w + 13 <= cap { return None; }
    let room = cap.saturating_sub(live - qbits + 16) / 2;
    let width = room.min(cap.saturating_sub(live + 8)).min(w_target);
    let non_compact_fits = live + 2*w + 13 <= cap;
    let floor = if non_compact_fits { w + 1 } else if cap >= 720 { w } else if cap >= 700 { 16 } else if cap >= 680 { 12 } else if low_lambda_mode() { 20 } else { 16 };
    (width >= floor && width + 4 >= qbits && live + width + 8 <= cap).then_some(width)
}

#[inline]
fn single_w_min_for_cap(tprev: usize) -> usize {
    let cap = lehmer_q_cap();
    let def = if cap >= 680 {
        if tprev >= 114 { 22 } else { 19 }
    } else if low_lambda_mode() {
        if tprev >= 118 { 20 } else { 19 }
    } else if tprev >= 118 {
        if cap >= 674 { 19 } else { 17 }
    } else if tprev >= 114 {
        23
    } else {
        17
    };
    env_usize("LEHMER_SINGLE_WMIN", def)
}

#[inline]
fn single_cap_threshold() -> usize {
    env_usize("LEHMER_SINGLE_CAP", 695)
}

#[inline]
fn pl_tie_cut(cap: usize) -> usize {
    if cap < 670 { 18 } else { 20 }
}

/// When two normalized products no longer fit, use a single high product
/// to test each possible bit of the next cofactor. Only B=1 guarantees
/// that r * candidate fits the extra product bit. The overflow lane of
/// the growing q register is still clean here. Return y unchanged and
/// leave a zero digit on disabled paths, as in step0_compact.
fn step0_single(
    b: &mut B, r: &[QubitId], tm1: &[QubitId], ovf: &[QubitId], tj: &[QubitId],
    q: &[QubitId], ok: QubitId, c0: QubitId, h: QubitId, dirty: &[QubitId],
) {
    assert_eq!(ovf.len(), 1);
    // Keep eight guard bits even after multiplication by the
    // largest q-bit digit. Only this prefix is changed and restored.
    let w = lehmer_q_cap().saturating_sub(b.live as usize + 3).clamp(17, 28);
    b.col_sig.0.extend([34, w as u64]);
    let cut = tj.len().saturating_sub(w + q.len() + 8);
    let tj = &tj[cut..];
    let y = [&tm1[cut..], ovf].concat();
    let hi = b.alloc();
    let fits = b.alloc();
    let acc = b.alloc_n(w + 1);
    let pool = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, 48));
    let use_guarded_ok = lehmer_q_cap() < 680 && w < 19;
    if use_guarded_ok {
        step0_bezout_bsearch_buf_guarded(b, r, &y, tj, q, None, w, hi, fits, &acc, c0, h, &pool, dirty);
    } else {
        step0_bezout_bsearch_buf(b, r, &y, tj, q, None, w, hi, fits, &acc, c0, h, &pool, dirty);
    }
    let ext = [&acc[..], &[fits]].concat();
    if use_guarded_ok {
        step0_bezout_test_ok_buf_guarded(b, r, &y, tj, ok, w, hi, &ext, c0, h, &pool, dirty);
    } else {
        step0_bezout_test_ok_buf(b, r, &y, tj, ok, w, hi, &ext, c0, h, &pool, dirty);
    }
    b.x(ok);
    b.begin();
    if use_guarded_ok {
        step0_bezout_bsearch_buf_guarded(b, r, &y, tj, q, Some(ok), w, hi, fits, &acc, c0, h, &pool, dirty);
    } else {
        step0_bezout_bsearch_buf(b, r, &y, tj, q, Some(ok), w, hi, fits, &acc, c0, h, &pool, dirty);
    }
    let reject = b.end();
    b.play(&reject, true);
    b.x(ok);
    let work = [&pool[..], &ext, &[hi]].concat();
    short_mac(b, &y, tj, q, true, c0, h, &work, dirty);
    b.free_n(&pool);
    b.free_n(&acc);
    b.free(fits);
    b.free(hi);
}

fn stream_digits(cap: usize, tprev: usize, live: usize) -> bool {
    (652..=660).contains(&cap) && tprev >= 110 && live + 7 <= cap + 2
        && (live + 15 > cap || (cap <= 653 && tprev >= 115)
            || (cap >= 657 && tprev >= 115 && (live + 23 > cap || tprev == 117)))
}

// Let D = t_j, Y = t_{j-1} < D, N = 2^ti. The next cofactor is the
// largest Y+kD below p/r_j. Its fit test needs only ONE comparison:
// take the first C = Y+kD >= N and test r_j C > p. The search for C
// uses carries, never a product. On the enabled branch stream the actual
// digits with the same restoring ladder. A digit at shift k is recoverable
// immediately as bit k of floor(Y_updated/D), so no quotient or CLZ field
// survives a trial. The product windows retain the low-width approximation.
fn streamed_step0(
    b: &mut B, r: &[QubitId], y_base: &[QubitId], q: &[QubitId], ok: QubitId,
    advance: bool, max_shift: usize, work: &[QubitId], dirty: &[QubitId],
) {
    let (&digit, d) = q.split_last().unwrap();
    let n = y_base.len();
    let midpoint = d.len() <= n && n >= 128;
    assert!(work.len() >= 7 && max_shift < n);
    let (ovf, hi) = (work[0], work[1]);
    let scratch = &work[2..];
    let y = [y_base, &[ovf]].concat();
    let ext = [&y[..], &[hi]].concat();
    let (c0, h) = (scratch[0], scratch[1]);
    let gate = advance.then_some(ok);

    // Each strip [lo,hi] denotes the possible highest quotient bit.
    // On that strip the top lo-1 bits of d are zero. Lend them to
    // the restoring comparisons and restore them before re-testing
    // the strip. Outside the strip the entire division cancels.
    // On wider tiers store a suffix of accepted quotient bits while
    // there is room. A single restoring division at k=0 then gives
    // all of them, in addition to the parity bit.
    let batch = (659..=660).contains(&lehmer_q_cap()) && !midpoint;
    let saved = if batch && advance {
        work.len().saturating_sub(if max_shift > 13 { 11 } else { 10 }).min(max_shift)
    } else { 0 };
    let erase = |b: &mut B, k: usize| {
        // Compare the same leading window used by the fit test.
        // At a cut of c bits, a trial quotient q changes the
        // cross-multiplied residual by less than (q+1)*2^c.
        let cut = if lehmer_q_cap() >= 655 { n.saturating_sub(52) } else { 0 };
        let (used, held) = work.split_at(work.len() - if k == 0 { saved } else { 0 });
        let ws = &used[1..];
        let flag = ws[0];
        let mut slots = ws[2..].to_vec();
        if midpoint { slots.push(ok); }
        let mut lo = k.max(y.len() - d.len());
        while lo <= max_shift {
            let m = y.len() - lo;
            let top = max_shift.min(k + slots.len() + d.len() - m);
            assert!(top >= lo);
            let select = |b: &mut B| {
                let mut cc = Vec::new();
                if let Some(g) = gate { cc.push(g); }
                for &v in &d[m..] { b.x(v); cc.push(v); }
                mcx_dirty(b, &cc, flag, dirty);
                if top < max_shift {
                    for &v in &d[n-top..m] { b.x(v); cc.push(v); }
                    mcx_dirty(b, &cc, flag, dirty);
                    for &v in &d[n-top..m] { b.x(v); }
                }
                for &v in &d[m..] { b.x(v); }
            };
            select(b);
            if midpoint { b.cx(flag, ok); }
            b.begin();
            for (j, &bit) in (k+1..=top).rev().zip(slots.iter().chain(&d[m..])) {
                ge_probe(b, &y[j+cut..], &d[cut..m], bit, None, ws[1], dirty);
                if midpoint {
                    super::lehmer_inv::csub_zero_c0(b, bit, &y[j+cut..], &d[cut..m], dirty);
                } else {
                    csub_fast(b, bit, &y[j+cut..], &d[cut..m], y.len(), ws[1], ws[1], &[], dirty);
                }
            }
            let div = b.end();
            b.play(&div, false);
            for (j, &bit) in (k+1..=top).rev().zip(slots.iter().chain(&d[m..])) {
                if j <= held.len() { b.ccx(flag, bit, held[j-1]); }
            }
            ge_probe(b, &y[k+cut..], &d[cut..m], digit, Some(flag), ws[1], dirty);
            b.play(&div, true);
            if midpoint { b.cx(flag, ok); }
            select(b);
            lo = top + 1;
        }
    };
    // P1 gets reversed immediately after the product. Spend surplus
    // scratch on its low digits, which otherwise take the most steps
    // to regenerate. P3 must erase every digit before it returns.
    let keep = if !advance && lehmer_q_cap() >= 657 {
        scratch.len().saturating_sub(if max_shift > 13 { 9 } else { 7 }).min(max_shift + 1)
    } else { 0 };
    if !advance { b.begin(); }
    for k in (0..=max_shift).rev() {
        let held = keep.saturating_sub(k+1) + saved.saturating_sub(k);
        let scratch = &scratch[..scratch.len() - held];
        let m = d.len().min(y.len() - k);
        b.begin();
        if midpoint {
            super::lehmer_inv::cadd_zero_c0(b, ok, &ext[k..], &d[..m], dirty);
        } else if advance {
            cadd_fast(b, ok, &ext[k..], &d[..m], y.len()+1, c0, h, &scratch[2..], dirty);
        } else {
            add_unsigned(b, &ext[k..], &d[..m], false, c0, h, &scratch[2..], dirty);
        }
        let trial = b.end();
        b.play(&trial, false);
        if advance {
            // Overflow implies ok, hence hi XOR ok = ok AND !overflow.
            // Fold the high-zero test into this flag. On that branch
            // both ok and every omitted cofactor bit can be lent to
            // the product, whose *only* net action is gated on hi.
            b.cx(ok, hi);
            b.x(ok);
            if midpoint {
                let mut cc = vec![hi];
                for &v in &d[m..] { b.x(v); cc.push(v); }
                mcx_dirty(b, &cc, digit, dirty);
                // The ok wire and the normalized t prefix are available
                // only on the enabled branch. Use a unitary product.
                let loan = [scratch, &[ok]].concat();
                streamed_product_ge(b, r, &y, 256, &cc, digit, &loan, dirty);
                for &v in &d[m..] { b.x(v); }
            } else if m < n {
                // Keep one flag for the conjunction while the product runs.
                let f = scratch[0];
                let mut cc = vec![hi];
                for &v in &d[m..] { b.x(v); cc.push(v); }
                mcx_dirty(b, &cc, f, dirty);
                for &v in &d[m..] { b.x(v); }
                b.cx(f, hi);
                b.cx(f, digit);
                let loan = [&scratch[1..], &[ok,hi], &d[m..]].concat();
                streamed_product_ge(b, r, &y, n + r.len(), &[f], digit, &loan, dirty);
                b.cx(f, hi);
                for &v in &d[m..] { b.x(v); }
                mcx_dirty(b, &cc, f, dirty);
                for &v in &d[m..] { b.x(v); }
            } else {
                b.cx(hi, digit);
                streamed_product_ge(b, r, &y, n + r.len(), &[hi], digit, &[scratch, &[ok]].concat(), dirty);
            }
            b.x(ok);
            b.cx(ok, hi);
        } else {
            let mut controls = vec![hi];
            controls.extend_from_slice(&d[m..]);
            for &v in &controls { b.x(v); }
            mcx_dirty(b, &controls, digit, dirty);
            for &v in &controls { b.x(v); }
        }
        b.play(&trial, true);
        if midpoint {
            super::lehmer_inv::cadd_zero_c0(b, digit, &y[k..], &d[..m], dirty);
        } else {
            cadd_fast(b, digit, &y[k..], &d[..m], y.len(), c0, h, &scratch[2..], dirty);
        }
        if k < keep || (k > 0 && k <= saved) {
            b.swap(digit, *scratch.last().unwrap());
        } else {
            erase(b, k);
        }
    }
    if !advance {
        let scratch = &scratch[..scratch.len()-keep];
        add_unsigned(b, &ext, d, false, c0, h, &scratch[2..], dirty);
        let to_boundary = b.end();
        b.play(&to_boundary, false);
        // C < 3*2^n. For r >= 2^(a-1) the test always succeeds.
        // Otherwise r*C < 1.5*2^256, so one integer bit suffices.
        let (&msb, low) = r.split_last().unwrap();
        b.cx(msb, ok);
        b.x(msb);
        streamed_product_ge(b, low, &ext, n + r.len(), &[msb], ok, &[scratch, &[digit]].concat(), dirty);
        b.x(msb);
        b.play(&to_boundary, true);
    }
}

// Compare against a power of two using successively finer windows only
// when the previous one straddles the boundary. The lower product bits
// are accumulated in dirty wires, undone before each reuse.
fn streamed_product_ge(
    b: &mut B, r: &[QubitId], y: &[QubitId], scale: usize, controls: &[QubitId],
    dst: QubitId, work: &[QubitId], dirty: &[QubitId],
) {
    let guard = 10;
    let (carry, buf) = if work.len() >= 9 && y.len() <= 128 { (Some(work[0]), &work[1..]) } else { (None, work) };
    // When the late columns can afford a full 17-bit decision
    // window in one pass, no intermediate zone flag is needed.
    if (659..=660).contains(&lehmer_q_cap()) && r.len() <= 138 && y.len() <= 128 && buf.len() >= 18 {
        let acc = &buf[..18];
        let full = [&dirty[..guard], acc].concat();
        b.begin();
        super::lehmer_inv::top_prod_acc_zero_anc(b, &full, r, y, scale - 17 - guard, &dirty[guard..]);
        let prod = b.end();
        b.play(&prod, false);
        let mut cc = controls.to_vec();
        cc.push(acc[17]);
        mcx_dirty(b,&cc,dst,&dirty[guard..]);
        b.play(&prod,true);
        return;
    }
    let excess = if y.len() > 128 { r.len() + y.len() - 1 - scale } else { 0 };
    zoom_ge(b, controls, dst, buf, excess, &dirty[guard..], |b, acc, prec| {
        if let Some(c) = carry {
            super::lehmer_inv::top_prod_acc_dirty_guard_g(b, acc, r, y, scale - prec, guard, c, c, &[], dirty);
        } else {
            let full = [&dirty[..guard], acc].concat();
            super::lehmer_inv::top_prod_acc_zero_anc(b, &full, r, y, scale - prec - guard, &dirty[guard..]);
        }
    });
}

// Classify a product sum around one power of two. If the leading
// window straddles the decision, keep a single bit and slide down.
// On a selected branch buf is clean. Other branches only see a
// compute/uncompute pair, including any borrowed control wires.
fn zoom_ge(
    b: &mut B, controls: &[QubitId], dst: QubitId, buf: &[QubitId],
    excess: usize, scratch: &[QubitId], product: impl Fn(&mut B, &[QubitId], usize),
) {
    let mut prec = 0usize;
    let mut records = Vec::new();
    let mut prev = None;
    for i in 0..6 {
        let avail = buf.len() - i;
        let last = avail <= 4 || (i == 0 && avail >= 22) || (i > 0 && prec + avail - 2 >= 21) || i == 5;
        let width = avail - usize::from(!last);
        let acc = &buf[..width];
        prec = if i == 0 { width - 1 - excess } else { (prec + width - 2).min(23) };
        b.begin();
        product(b, acc, prec);
        let prod = b.end();
        b.play(&prod, false);
        let mut cc = controls.to_vec();
        cc.extend(prev);
        let unit = if i == 0 { prec } else { width-1 };
        if i == 0 && excess > 0 {
            // In a group of CLZ values the candidate may exceed
            // the threshold by more than one integer bit.
            mcx_dirty(b, &cc, dst, scratch);
            for &v in &acc[unit..] { b.x(v); cc.push(v); }
            mcx_dirty(b, &cc, dst, scratch);
            for &v in &acc[unit..] { b.x(v); cc.pop(); }
        }
        cc.push(acc[unit]);
        // In later windows the threshold is zero modulo the window.
        // A negative offset wraps to the upper half.
        if i > 0 { b.x(acc[width-1]); }
        if i != 0 || excess == 0 { mcx_dirty(b, &cc, dst, scratch); }
        if i > 0 { b.x(acc[width-1]); }
        if last { b.play(&prod, true); break; }
        let z = buf[avail-1];
        b.begin();
        let mut eq = Vec::new();
        eq.extend(prev);
        eq.extend_from_slice(acc);
        if i == 0 { for &v in &acc[unit..] { b.x(v); } }
        mcx_dirty(b, &eq, z, scratch);
        for &v in &acc[..=unit] { b.x(v); }
        mcx_dirty(b, &eq, z, scratch);
        for &v in &acc[..=unit] { b.x(v); }
        if i == 0 { for &v in &acc[unit..] { b.x(v); } }
        let zone = b.end();
        b.play(&zone, false);
        cc.push(z);
        if i > 0 { b.x(acc[width-1]); }
        mcx_dirty(b, &cc, dst, scratch);
        if i > 0 { b.x(acc[width-1]); }
        b.play(&prod, true);
        records.push((prod, zone));
        prev = Some(z);
    }
    for (prod, zone) in records.into_iter().rev() {
        b.play(&prod, false);
        b.play(&zone, true);
        b.play(&prod, true);
    }
}


// Delta is the sign of r*t_prev + 2^128*t - p. The low 12 bits
// of t_prev are below every product window. Use them for the dirty
// guard so the predicate can be replayed after the payload changes.
fn midpoint_delta(
    b: &mut B, y: &[QubitId], r: &[QubitId], t: &[QubitId], dst: QubitId,
    work: &[QubitId], dirty: &[QubitId],
) {
    let (guard, high) = y.split_at(12);
    zoom_ge(b, &[], dst, work, 0, dirty, |b, acc, prec| {
        let full = [guard, acc].concat();
        let shift = 256 - prec - guard.len();
        super::lehmer_inv::top_prod_acc_zero_anc(b, &full, high, r, shift-guard.len(), dirty);
        add_zero_c0(b, &full, &t[shift-128..], false, dirty);
    });
}

// In the non-crossed branch p = t*r_prev + t_prev*r, with t_prev<t.
// Thus r_prev is the largest r_next + k*r below p/t. Reverse the same
// digit stream with t and r interchanged. For clz(t)=l, r_prev needs
// only 129+l bits. Process long cases first, recycling each high bit of
// the dividend when it is cleared. The l high zeros of t cover the l
// high dividend bits still occupied in this case, independently of l.
fn streamed_midpoint(
    b: &mut B, t: &[QubitId], r: &[QubitId], rem: &[QubitId], pad: &[QubitId],
    enabled: QubitId, space: &[QubitId], dirty: &[QubitId],
) {
    let (flag, digit, hi) = (space[0], space[1], space[2]);
    let q = [r, &[digit]].concat();
    let ext = [rem, pad].concat();
    // Group nearby leading-zero counts when the scratch budget can
    // pay for the extra integer bits in the first product window.
    let base = space.len() + pad.len() - 1;
    let mut end = pad.len();
    while end > 0 {
        let l = end - 1;
        let merge = if lehmer_q_cap() >= 655 {
            base.saturating_sub(9).min(base.saturating_sub(end+2)).min(3).min(l)
        } else { 0 };
        let m = t.len() - (l-merge);
        let select = |b: &mut B| {
            let mut cc = vec![enabled];
            for &v in &t[m..] { b.x(v); cc.push(v); }
            mcx_dirty(b, &cc, flag, dirty);
            for &v in &t[t.len()-end..m] { b.x(v); cc.push(v); }
            mcx_dirty(b, &cc, flag, dirty);
            for &v in &t[t.len()-end..] { b.x(v); }
        };
        select(b);
        b.x(enabled);
        let work = [&[pad[l], hi][..], &space[3..], &pad[l+1..], &t[m..], &[enabled]].concat();
        let max_shift = (l + 8).min(13);
        b.begin();
        streamed_step0(b, &t[..m], &ext[..128+l], &q, flag, true, max_shift, &work, dirty);
        let rec = b.end();
        b.play(&rec, true);
        b.x(enabled);
        select(b);
        end -= merge + 1;
    }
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
    let mut c0_mut = c0;
    let mut h_mut = h;
    let mut s0_mut = step0_ok;
    step0_predict_and_advance_pl_ex(
        b, r_reg, y_base, y_ovf_ext, q_reg, p_reg, l_pad_ext,
        tprev, ti, w, q0_bits, &mut s0_mut, sign_lane, tie_mode, &mut c0_mut, &mut h_mut, false, dirty_l,
    );
}

fn step0_predict_and_advance_pl_ex(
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
    step0_ok_ref: &mut QubitId,
    sign_lane: QubitId,
    tie_mode: TieMode,
    c0_ref: &mut QubitId,
    h_ref: &mut QubitId,
    allow_free_h: bool,
    dirty_l: &[QubitId],
) {
    let step0_ok = *step0_ok_ref;
    let c0 = *c0_ref;
    let h = *h_ref;
    let b_len = tprev.max(1);
    let b_step = ti - tprev;
    let a_len = 256 - tprev;
    let cap = lehmer_q_cap();
    // Wave 5 ZERO-q0 In-Place Bezout Step 0: STRICTLY cap < 680 (zero change for cap >= 680!)
    if cap < 680 && b_step == 1 && tprev >= 1 {
        let live0 = b.live as usize;
        let w0_fit0 = cap.saturating_sub(live0 + q0_bits + 13) / 2;
        let exact_base0 = live0 + q0_bits + a_len.saturating_sub(tprev) + 8;
        let exact_top0 = cap.saturating_sub(exact_base0).min(25);
        let fused0_fits = w0_fit0 >= if low_lambda_mode() { 20 } else { 18 };
        let use_exact0 = tprev >= 118 && !fused0_fits && exact_top0 >= 18 && exact_top0 >= q0_bits + 2;
        let single_w_min = single_w_min_for_cap(tprev);
        let single_overrides_compact0 = tprev >= 95 && live0 + 48 > cap && !(cap < 680 && low_lambda_mode());
        let compact0_fits = !single_overrides_compact0 && compact_width(live0 + q0_bits, tprev, b_step, q0_bits, w).is_some();
        let single_fits0 = tprev >= 95 && !use_exact0 && (live0 + q0_bits + 3 + single_w_min) <= cap;
        if !fused0_fits && !compact0_fits && !use_exact0 && !single_fits0 {
            if stream_digits(cap, tprev, live0) {
                let extra = b.alloc_n(cap - live0);
                let work = [&[c0, h][..], &extra].concat();
                let k = if tprev < 118 { 16 } else if cap >= 655 { 11 } else { 13 };
                let cut = tprev.saturating_sub(52);
                let tight = work.len() == 7 && p_reg.len() == 258;
                let pack = |b: &mut B, advanced: bool| {
                    let on_idle = advanced.then_some(step0_ok);
                    if advanced { b.x(step0_ok); }
                    pack_pl_256_core(b, &p_reg[..257], &q_reg[..tprev], q0_bits.max(11),
                        on_idle, c0, h, Some(q_reg[tprev]), r_reg, &[r_reg, y_base].concat());
                    if advanced {
                        b.x(step0_ok);
                        let mut joint = p_reg[..a_len].to_vec();
                        joint.extend(p_reg[a_len..257].iter().rev());
                        div_rem_inplace_gated_inv(b, &joint, r_reg, ti, Some(step0_ok),
                            c0, h, &[q_reg[tprev]], &[&q_reg[..tprev], y_base].concat());
                    }
                };
                let predict = |b: &mut B, advance: bool, work: &[QubitId]| {
                    let cut = if advance { 0 } else { cut };
                    if tight {
                        b.free(work[2]);
                        b.begin();
                        pack(b, advance);
                        let packed = b.end();
                        b.acquire(work[2]);
                        b.play(&packed, false);
                        let gap = a_len;
                        let dirty = [&p_reg[..gap], &p_reg[gap+1..]].concat();
                        let work = [work, &[p_reg[gap]]].concat();
                        streamed_step0(b, r_reg, &y_base[cut..], &q_reg[cut..], step0_ok, advance, k, &work, &dirty);
                        // c0 is the new high cofactor bit, equal to the
                        // fit predicate. Restore the packer's clean carry.
                        if advance { b.cx(step0_ok, c0); }
                        b.play(&packed, true);
                        if advance { b.cx(step0_ok, c0); }
                    } else {
                        streamed_step0(b, r_reg, &y_base[cut..], &q_reg[cut..], step0_ok, advance, k, work, p_reg);
                    }
                };
                predict(b, false, &work);
                b.free_n(&extra);
                // The CLZ-sliced path also needs a slice for a 10-bit
                // leading-zero count even if the payload digit fits 10 bits.
                let q0_bits = q0_bits.max(11);
                let lp = &q_reg[tprev..];
                let dirty_d = [y_base, &q_reg[..tprev]].concat();
                let p2 = b.alloc_n(extra_pool(b, cap, if live0 + q0_bits > cap { 2 } else { q0_bits }, 64));
                let pad = step0_payload_advance_opt(
                    b, r_reg, y_base, &q_reg[..tprev], p_reg, Some(lp), tprev, ti,
                    q0_bits, step0_ok, sign_lane, tie_mode, c0, h, &p2, &dirty_d, dirty_l,
                );
                b.free_n(&pad);
                b.free_n(&p2);
                let extra = b.alloc_n(cap - live0);
                let work = [&[c0, h][..], &extra].concat();
                predict(b, true, &work);
                let y_full = [y_base, &[c0]].concat();
                cswap_regs(b, step0_ok, &y_full, q_reg);
                b.free_n(&extra);
                return;
            }
            let head_raw = cap.saturating_sub(live0);
            let free_h_z0 = allow_free_h && cap < 663 && head_raw <= 13;
            let free_step0_z0 = false;
            let head_z0_base = cap.saturating_sub(live0 - usize::from(free_h_z0) - usize::from(free_step0_z0));
            let l_gap_z0 = p_reg.len() - 257;
            let pack_p256_z0 = free_h_z0 && cap <= 656 && tprev >= 125 && l_gap_z0 == 1 && head_z0_base <= 10;
            let use_zero_lzt = free_h_z0 && cap <= 659 && (head_z0_base + usize::from(pack_p256_z0) <= 11 || (!pack_p256_z0 && head_z0_base <= 12 && tprev >= 124));
            let free_c0_z0 = free_h_z0 && use_zero_lzt && cap <= 654 && (head_z0_base + usize::from(pack_p256_z0) <= 10);
            let head_z0 = head_z0_base + usize::from(free_c0_z0) + usize::from(pack_p256_z0);
            let lzt_w = if use_zero_lzt { 1usize } else if low_lambda_mode() && head_z0 >= 18 { 5usize } else if head_z0 >= 12 { 4usize } else { 3usize };
            let w_raw = head_z0.saturating_sub(if use_zero_lzt { 4 } else { 4 + lzt_w });
            let use_zoom = use_zero_lzt || w_raw < (if low_lambda_mode() { 22 } else if cap <= 658 { 15 } else { 13 }) || (tprev == 117 && w_raw < 21);
            let use_zero_yhi = !use_zero_lzt && use_zoom && (head_z0 <= 15 || (tprev == 117 && cap <= 656));
            let use_zero_q0msb = use_zero_yhi && (free_h_z0 || (tprev == 117 && cap <= 656));
            let w_cap_def = if low_lambda_mode() { if use_zoom { 12usize } else { 24usize } } else if cap >= 673 { 21usize } else if cap <= 658 && head_z0 >= 28 { 19usize } else { 17usize };
            // At tprev == 117, >= 21 bits clears Shot 15; when zooming, w_acc = 12 gives 23 bits + frees carry pool p_z0!
            let w_cap = if tprev == 117 {
                if use_zoom { 12usize } else { 24usize }
            } else {
                env_usize("LEHMER_Z0_WCAP", w_cap_def)
            };
            let z0_fixed = if use_zero_lzt {
                // Zero-q0_msb (-1 Q EXACT!): y_ovf_z0(1) + eq_l(1) + y_hi(1) + zoom(1) + acc(w_acc+1) = 5 + w_acc!
                5usize
            } else if use_zero_q0msb {
                // Zero-q0_msb + Zero-y_hi (-2 Q EXACT!): y_ovf_z0(1) + lzt(lzt_w) + zoom(1) + acc(w_acc+1) = 3 + lzt_w + w_acc!
                3 + lzt_w
            } else if use_zero_yhi {
                4 + lzt_w
            } else if use_zoom {
                5 + lzt_w
            } else {
                4 + lzt_w
            };
            let w_acc = if use_zoom {
                w_cap.min(head_z0.saturating_sub(z0_fixed)).max(4)
            } else {
                w_cap.min(w_raw).max(8)
            };
            // On 258-Q p_reg (l_gap == 1), p_reg[a_len] is l_work[tprev] (|0> in Phase 1, NOT guaranteed |0> in Phase 3!).
            let lzt_cap_def = if low_lambda_mode() { if lzt_w >= 5 { if tprev >= 118 { 18usize } else { 17usize } } else { 15usize } } else if cap >= 673 { 15usize } else if cap >= 669 { 14usize } else { 12usize };
            let lzt_cap = if use_zero_lzt {
                if tprev <= 117 { 14usize } else { env_usize("LEHMER_Z0_LZT", lzt_cap_def) }
            } else {
                let cap_early = if lzt_w >= 5 { 21usize } else { 15usize };
                ((1usize << lzt_w) - 1).min(if tprev <= 117 { cap_early } else { env_usize("LEHMER_Z0_LZT", lzt_cap_def) })
            };
            let base_erase_slots = (w_acc + 1 - usize::from(use_zero_yhi)) + usize::from(use_zoom);
            let max_lzt_2pass = if base_erase_slots >= 4 {
                (2 * (base_erase_slots - 2)).max(base_erase_slots)
            } else {
                base_erase_slots
            };
            let lzt_max = if use_zero_lzt || free_h_z0 {
                // erase_zero_slot handles ANY lzt_max <= (1 << lzt_w) - 1 with zero slot cap!
                lzt_cap.min(tprev.saturating_sub(1))
            } else {
                lzt_cap.min(max_lzt_2pass).min(tprev.saturating_sub(1))
            };
            let prec_p1 = if use_zoom {
                if use_zero_lzt && w_acc <= 5 && w_acc >= 4 {
                    (4 * w_acc - 6).min(22)
                } else if w_acc <= 8 && w_acc >= 4 {
                    (3 * w_acc - 4).min(22).max(2 * w_acc - 2)
                } else {
                    (2 * w_acc - 1).min(28)
                }
            } else {
                w_acc
            };
            let cut = tprev.saturating_sub(prec_p1 + lzt_max + 14);

            // Phase 1: compute step0_ok with ZERO q0 & ZERO active live (sliced prefix!), then FREE all Bezout scratch before Phase 2 payload!
            {
                let lzt_pack_p1 = if pack_p256_z0 { if cap <= 656 { q0_bits.max(11) } else { cap.saturating_sub(b.live as usize).min(q0_bits).max(6) } } else { 0 };
                let mut dirty_pack = Vec::new();
                if pack_p256_z0 {
                    dirty_pack.reserve(256);
                    dirty_pack.extend_from_slice(r_reg);
                    dirty_pack.extend_from_slice(y_base);
                    pack_pl_256_core(b, &p_reg[..257], &q_reg[..tprev], lzt_pack_p1, None, *c0_ref, *h_ref, Some(q_reg[tprev]), r_reg, &dirty_pack);
                }
                if free_step0_z0 { b.free(*step0_ok_ref); }
                let s0_p1 = if free_step0_z0 { q_reg[tprev] } else { *step0_ok_ref };
                if free_h_z0 { b.free(*h_ref); }
                if free_c0_z0 { b.free(*c0_ref); }
                let h_z0 = if free_h_z0 { *c0_ref } else { *h_ref };
                let y_ovf_z0 = b.alloc();
                let mut y_sl: Vec<QubitId> = Vec::with_capacity(ti - cut);
                y_sl.extend_from_slice(&y_base[cut..]);
                y_sl.push(y_ovf_z0);
                if use_zero_lzt {
                    let eq_l = b.alloc();
                    let y_hi_opt = if pack_p256_z0 { None } else { Some(b.alloc()) };
                    let y_hi = y_hi_opt.unwrap_or(p_reg[a_len]);
                    let zoom = b.alloc();
                    let acc = b.alloc_n(w_acc + 1);
                    let dirty_z0: Vec<QubitId> = if pack_p256_z0 {
                        p_reg.iter().copied().filter(|&q| q != p_reg[a_len]).collect()
                    } else {
                        p_reg.to_vec()
                    };
                    step0_zero_q0_bezout_zero_lzt_p1(
                        b, r_reg, &y_sl, &q_reg[cut..], lzt_max, eq_l, s0_p1,
                        w_acc, cut, y_hi, &acc, zoom, if free_c0_z0 { None } else { Some(*c0_ref) }, &dirty_z0,
                    );
                    b.free_n(&acc);
                    b.free(zoom);
                    if let Some(yh) = y_hi_opt { b.free(yh); }
                    b.free(eq_l);
                } else {
                    let lzt = b.alloc_n(lzt_w);
                    let q0_msb_opt = if use_zero_q0msb { None } else { Some(b.alloc()) };
                    let y_hi_opt = if use_zero_yhi { None } else { Some(b.alloc()) };
                    let zoom_owned = if use_zoom && !pack_p256_z0 { Some(b.alloc()) } else { None };
                    let zoom = if use_zoom { Some(zoom_owned.unwrap_or(p_reg[a_len])) } else { None };
                    let acc = b.alloc_n(w_acc + 1);
                    let p_z0 = b.alloc_n(extra_pool(b, cap, 0, 64));
                    let clz_tmp = y_hi_opt.unwrap_or(acc[0]);
                    let dirty_z0: Vec<QubitId> = if pack_p256_z0 {
                        p_reg.iter().copied().filter(|&q| q != p_reg[a_len]).collect()
                    } else {
                        p_reg.to_vec()
                    };

                    b.begin();
                    clz_probe(b, &q_reg[..tprev], &lzt, lzt_max, clz_tmp, &dirty_z0);
                    let clz_rec = b.end();
                    b.play(&clz_rec, false);

                    b.begin();
                    step0_zero_q0_bezout_fwd(
                        b, r_reg, &y_sl, &q_reg[cut..], &lzt, lzt_max, q0_msb_opt, None,
                        w_acc, cut, y_hi_opt, &acc, zoom, *c0_ref, h_z0, &p_z0, &dirty_z0,
                    );
                    let bs_rec = b.end();
                    b.play(&bs_rec, false);
                    step0_zero_q0_bezout_test_ok(
                        b, r_reg, &y_sl, &q_reg[cut..], &lzt, lzt_max, s0_p1,
                        w_acc, cut, y_hi_opt, &acc, zoom, *c0_ref, h_z0, &p_z0, &dirty_z0,
                    );
                    b.play(&bs_rec, true);
                    b.play(&clz_rec, true);

                    b.free_n(&p_z0);
                    b.free_n(&acc);
                    if let Some(z) = zoom_owned { b.free(z); }
                    if let Some(yh) = y_hi_opt { b.free(yh); }
                    if let Some(qm) = q0_msb_opt { b.free(qm); }
                    b.free_n(&lzt);
                }
                b.free(y_ovf_z0);
                if free_c0_z0 { *c0_ref = b.alloc(); }
                if free_h_z0 { *h_ref = b.alloc(); }
                if free_step0_z0 {
                    *step0_ok_ref = b.alloc();
                    b.cx(q_reg[tprev], *step0_ok_ref);
                    b.cx(*step0_ok_ref, q_reg[tprev]);
                }
                if pack_p256_z0 {
                    b.begin();
                    pack_pl_256_core(b, &p_reg[..257], &q_reg[..tprev], lzt_pack_p1, None, *c0_ref, *h_ref, Some(q_reg[tprev]), r_reg, &dirty_pack);
                    let rec = b.end();
                    b.play(&rec, true);
                }
            }
            let step0_ok = *step0_ok_ref;

            // Phase 2: Step 0 payload advance with ZERO q0 register live!
            // When tight (cap <= 658 or low_lambda_mode), q_reg[tprev] is guaranteed |0> before Phase 3 -> borrow as h_p2 (-1 Q FREE),
            // and when cap <= 656 & ultra-tight, borrow q_reg[tprev] as l_pad_in AND h_p2 = c0 (zero-h add/div -> -2 Q FREE)!
            {
                let c0 = *c0_ref;
                let use_clz_p2 = cap <= 654
                    && tprev > 0
                    && ti == tprev + 1
                    && b_len == tprev
                    && l_gap_z0 == 1
                    && tie_mode != TieMode::ExactFromLowProbe
                    && tie_mode != TieMode::Step0LowProbeOnly
                    && (b.live as usize + q0_bits) > cap;
                let borrow_q_lpad = !use_clz_p2 && allow_free_h && cap <= 657 && (b.live as usize + q0_bits + 1) > cap;
                let free_h_p2 = !use_clz_p2 && (borrow_q_lpad || (allow_free_h && (cap <= 658 || (cap < 680 && low_lambda_mode())) && (b.live as usize + q0_bits + 2) > cap));
                if free_h_p2 { b.free(*h_ref); }
                let h_p2 = if borrow_q_lpad { c0 } else if free_h_p2 { q_reg[tprev] } else { *h_ref };
                let l_pad_p2: Option<&[QubitId]> = if use_clz_p2 || borrow_q_lpad { Some(&q_reg[tprev..tprev + 1]) } else { None };
                let mut dirty_d: Vec<QubitId> = Vec::with_capacity(tprev + ti + tprev + b_step + 3);
                dirty_d.extend_from_slice(y_base);
                if free_h_p2 || use_clz_p2 {
                    dirty_d.extend_from_slice(&q_reg[..tprev]);
                } else {
                    dirty_d.extend_from_slice(q_reg);
                }
                dirty_d.extend_from_slice(&p_reg[a_len..]);
                let d_extra = if dirty_d.len() < q0_bits + 4 { b.alloc_n(q0_bits + 4 - dirty_d.len()) } else { vec![] };
                dirty_d.extend_from_slice(&d_extra);

                let lzt_max_pl = q0_bits.min(b_len.saturating_sub(1)).min(30);
                let lp_res = if tie_mode == TieMode::ExactFromLowProbe { 6 * b_len + 38 } else if tie_mode == TieMode::Step0LowProbeOnly { 5 * b_len + 36 } else { 0 };
                let res_pl = if borrow_q_lpad {
                    (q0_bits + 1).max(lp_res + 4)
                } else if cap < 665 || low_lambda_mode() {
                    (q0_bits + 2).max(lp_res + 4)
                } else {
                    (lzt_max_pl + 6).max(lp_res + 4)
                };
                let p_pl = b.alloc_n(extra_pool(b, cap, res_pl, 128).max(if cap < 665 || low_lambda_mode() { 0 } else { 1 }));
                let l_pad_owned = step0_payload_advance_opt(
                    b, r_reg, y_base, &q_reg[..b_len], p_reg, l_pad_p2,
                    tprev, ti, q0_bits, step0_ok, sign_lane, tie_mode, c0, h_p2, &p_pl, &dirty_d, dirty_l,
                );
                b.free_n(&l_pad_owned);
                b.free_n(&p_pl);
                b.free_n(&d_extra);
                if free_h_p2 { *h_ref = b.alloc(); }
            }

            // Phase 3: Advance (y_reg, q_reg) -> (t_j, t_{j+1}) gated on step0_ok and erase q0 in place!
            {
                let y_ovf_z0 = b.alloc();
                let mut y_full: Vec<QubitId> = Vec::with_capacity(ti);
                y_full.extend_from_slice(y_base);
                y_full.push(y_ovf_z0);
                let lzt_pack_p3 = if pack_p256_z0 { if cap <= 656 { q0_bits.max(11) } else { cap.saturating_sub(b.live as usize).min(q0_bits).max(6) } } else { 0 };
                let mut dirty_pack = Vec::new();
                let mut dirty_ok1 = Vec::new();
                let mut m_reg_ok1 = Vec::new();
                if pack_p256_z0 {
                    dirty_pack.reserve(256);
                    dirty_pack.extend_from_slice(r_reg);
                    dirty_pack.extend_from_slice(y_base);
                    dirty_ok1.reserve(256);
                    dirty_ok1.extend_from_slice(&q_reg[..tprev]);
                    dirty_ok1.extend_from_slice(y_base);
                    m_reg_ok1.reserve(257);
                    m_reg_ok1.extend_from_slice(&p_reg[..a_len]);
                    for k in 0..ti { m_reg_ok1.push(p_reg[256 - k]); }
                    b.x(step0_ok);
                    pack_pl_256_core(b, &p_reg[..257], &q_reg[..tprev], lzt_pack_p3, Some(step0_ok), *c0_ref, *h_ref, Some(q_reg[tprev]), r_reg, &dirty_pack);
                    b.x(step0_ok);
                    div_rem_inplace_gated_inv(b, &m_reg_ok1, r_reg, ti, Some(step0_ok), *c0_ref, *h_ref, &[q_reg[tprev]], &dirty_ok1);
                }
                if free_step0_z0 {
                    b.cx(*step0_ok_ref, q_reg[tprev]);
                    b.cx(q_reg[tprev], *step0_ok_ref);
                    b.free(*step0_ok_ref);
                }
                let s0_p3 = if free_step0_z0 { q_reg[tprev] } else { *step0_ok_ref };
                if free_h_z0 { b.free(*h_ref); }
                if free_c0_z0 { b.free(*c0_ref); }
                let h_z0 = if free_h_z0 { *c0_ref } else { *h_ref };
                if use_zero_lzt {
                    let eq_l = b.alloc();
                    let y_hi_opt = if pack_p256_z0 { None } else { Some(b.alloc()) };
                    let y_hi = y_hi_opt.unwrap_or(p_reg[a_len]);
                    let zoom = b.alloc();
                    let acc = b.alloc_n(w_acc + 1);
                    let dirty_z0: Vec<QubitId> = if pack_p256_z0 {
                        p_reg.iter().copied().filter(|&q| q != p_reg[a_len]).collect()
                    } else {
                        p_reg.to_vec()
                    };
                    step0_zero_q0_bezout_zero_lzt_p3(
                        b, r_reg, &y_full, q_reg, lzt_max, eq_l, s0_p3,
                        w_acc, y_hi, &acc, zoom, if free_c0_z0 { None } else { Some(*c0_ref) }, &dirty_z0,
                    );
                    b.free_n(&acc);
                    b.free(zoom);
                    if let Some(yh) = y_hi_opt { b.free(yh); }
                    b.free(eq_l);
                } else {
                    let c0 = *c0_ref;
                    let lzt = b.alloc_n(lzt_w);
                    let q0_msb_opt = if use_zero_q0msb { None } else { Some(b.alloc()) };
                    let y_hi_opt = if use_zero_yhi { None } else { Some(b.alloc()) };
                    let zoom_owned = if use_zoom && !pack_p256_z0 { Some(b.alloc()) } else { None };
                    let zoom = if use_zoom { Some(zoom_owned.unwrap_or(p_reg[a_len])) } else { None };
                    let acc = b.alloc_n(w_acc + 1);
                    let p_z0 = b.alloc_n(extra_pool(b, cap, 0, 64));
                    let clz_tmp = y_hi_opt.unwrap_or(acc[0]);
                    let dirty_z0: Vec<QubitId> = if pack_p256_z0 {
                        p_reg.iter().copied().filter(|&q| q != p_reg[a_len]).collect()
                    } else {
                        p_reg.to_vec()
                    };

                    b.begin();
                    clz_probe(b, &q_reg[..tprev], &lzt, lzt_max, clz_tmp, &dirty_z0);
                    let clz_rec = b.end();
                    b.play(&clz_rec, false);
                    step0_zero_q0_bezout_advance_and_erase(
                        b, r_reg, &y_full, q_reg, &lzt, lzt_max, q0_msb_opt, s0_p3,
                        w_acc, y_hi_opt, &acc, zoom, c0, h_z0, &p_z0, &dirty_z0,
                    );
                    b.play(&clz_rec, true);

                    b.free_n(&p_z0);
                    b.free_n(&acc);
                    if let Some(z) = zoom_owned { b.free(z); }
                    if let Some(yh) = y_hi_opt { b.free(yh); }
                    if let Some(qm) = q0_msb_opt { b.free(qm); }
                    b.free_n(&lzt);
                }
                if free_step0_z0 {
                    *step0_ok_ref = b.alloc();
                    b.cx(q_reg[tprev], *step0_ok_ref);
                    b.cx(*step0_ok_ref, q_reg[tprev]);
                }
                let step0_ok = *step0_ok_ref;
                if pack_p256_z0 {
                    if free_c0_z0 { *c0_ref = b.alloc(); }
                    if free_h_z0 { *h_ref = b.alloc(); }
                    b.begin();
                    b.x(step0_ok);
                    pack_pl_256_core(b, &p_reg[..257], &q_reg[..tprev], lzt_pack_p3, Some(step0_ok), *c0_ref, *h_ref, Some(q_reg[tprev]), r_reg, &dirty_pack);
                    b.x(step0_ok);
                    div_rem_inplace_gated_inv(b, &m_reg_ok1, r_reg, ti, Some(step0_ok), *c0_ref, *h_ref, &[q_reg[tprev]], &dirty_ok1);
                    let unp_rec = b.end();
                    b.play(&unp_rec, true);
                    cswap_regs(b, step0_ok, &y_full, q_reg);
                    b.free(y_ovf_z0);
                } else {
                    cswap_regs(b, step0_ok, &y_full, q_reg);
                    b.free(y_ovf_z0);
                    if free_c0_z0 { *c0_ref = b.alloc(); }
                    if free_h_z0 { *h_ref = b.alloc(); }
                }
            }
            return;
        }
    }

    let q0 = b.alloc_n(q0_bits);
    // At tprev > 0 the newly grown high bits of q_reg are still zero -> borrow them as y_ovf!
    // Fused peak inside step0_predict_q0_fused is only 2*(w + g0) + 9 -> 100% fused across ALL columns for cap >= 720,
    // and cap-adaptive w / exact-q0 fallback for cap < 720!
    let g0 = shared_step0_guard();
    let y_ref = y_ovf_ext.unwrap_or(&q_reg[b_len..]);
    let compact = compact_width(b.live as usize, tprev, b_step, q0_bits, w);
    let w0_fit = cap.saturating_sub(b.live as usize + 13) / 2;
    let exact_base = b.live as usize + a_len.saturating_sub(tprev) + 8;
    let exact_top = cap.saturating_sub(exact_base).min(25);
    let exact_min_top = if cap < 700 { 18usize } else { 20usize };
    let w0_floor = if cap < 700 { 12usize } else { 16usize };
    let use_exact = cap < 720
        && tprev >= 118
        && w0_fit < 18
        && exact_top >= exact_min_top
        && exact_top >= q0_bits + 2;
    let w = if cap < 720 && !use_exact {
        w.min(w0_fit).max(w0_floor)
    } else {
        w
    };
    let fused_res = 2 * (w + g0) + 9;
    let use_fused = !use_exact && (cap >= 720 || ((b.live as usize + fused_res) <= cap && !(cap < 680 && low_lambda_mode() && w < 20)));
    let nr_res = if (b.live as usize + 12 + 2 * (w + g0)) <= cap { 12usize } else { 9usize };

    // Below 16 normalized bits (or when step0_compact cannot reach 22 bits at 690<=cap<720),
    // prefer step0_single (for B=1, up to 28 bits) or use_exact (when feasible) rather than
    // letting narrow step0_compact shadow them — while NEVER falling down to w=12 fused!
    let c_floor = env_usize("LEHMER_COMPACT_FLOOR", 22);
    let narrow_compact = compact.map_or(w0_fit < c_floor, |cw| cw < c_floor);
    let single_t_min = if cap < 680 { 95usize } else { 110usize };
    let single_force_ll = cap < 680 && low_lambda_mode() && b_step == 1 && tprev >= 95
        && !use_exact && !use_fused && compact.is_none()
        && cap.saturating_sub(b.live as usize + 3) >= 17;
    let single = single_force_ll || (b_step == 1 && (
        (cap < single_cap_threshold() && tprev >= single_t_min
            && b.live as usize - q0_bits + 2 * 16 + 16 > cap && !use_exact
            && !(cap < 680 && low_lambda_mode() && compact.is_some()))
        || (cap >= 690 && cap < 720 && tprev >= 110 && narrow_compact && b.live as usize + 20 <= cap)
    ));
    let prefer_exact = cap >= 690 && cap < 720 && use_exact && narrow_compact;
    if single {
        step0_single(b, r_reg, y_base, y_ref, &q_reg[..b_len], &q0, step0_ok, c0, h, p_reg);
    } else if let Some(width) = compact.filter(|_| !prefer_exact) {
        step0_compact(b, r_reg, y_base, y_ref, &q_reg[..b_len], width, &q0, step0_ok, c0, h, p_reg);
    } else if use_fused {
        let p_q0 = b.alloc_n(extra_pool(b, cap, fused_res, 128));
        step0_predict_q0_fused(
            b, r_reg, y_base, y_ref, &q_reg[..b_len], ti, w, &q0, step0_ok, c0, h, &p_q0, p_reg,
        );
        b.free_n(&p_q0);
    } else {
        if use_exact {
            step0_exact_q0(b, r_reg, y_base, &q_reg[..b_len], &q0, None, false, exact_top, c0, h, p_reg);
        } else {
            let p_q0 = b.alloc_n(extra_pool(b, cap, nr_res + 2 * (w + g0), 128));
            step0_predict_q0(b, r_reg, y_base, &q_reg[..b_len], w, &q0, None, false, c0, h, &p_q0, p_reg);
            b.free_n(&p_q0);
        }
        let p_ck = b.alloc_n(extra_pool(b, cap, 7, 128));
        check_t_next0_fits_inplace(b, y_base, y_ref, &q_reg[..b_len], &q0, ti, step0_ok, c0, h, &p_ck, p_reg);
        b.free_n(&p_ck);
    }

    // An accepted digit satisfies tm1 + q0*tj < 2^ti, with tj >= 1.
    // Also d_prev < r_prev, so e_j = floor(d_prev/r_j) <= q0.
    // Predict and check the original full digit before narrowing either
    // division. The fused predictor zeros rejected digits as well.
    let active_bits = if use_fused { q0_bits.min(ti) } else { q0_bits };
    // 3. Execute Step 0 payload while y_base == t_{j-1} and q_reg[..b_len] == t_j!
    //    Defer l_pad allocation for B <= 2 until AFTER d_hi is freed inside step0_payload_advance_opt (+b_step Q)!
    {
        let q0_bits = active_bits;
        let mut dirty_d: Vec<QubitId> = Vec::with_capacity(tprev + ti + tprev + b_step + 3);
        dirty_d.extend_from_slice(y_base);
        dirty_d.extend_from_slice(q_reg);
        dirty_d.extend_from_slice(&p_reg[a_len..]);
        if let Some(lp) = l_pad_ext {
            dirty_d.extend_from_slice(lp);
        }
        let d_extra = if dirty_d.len() < q0_bits + 4 { b.alloc_n(q0_bits + 4 - dirty_d.len()) } else { vec![] };
        dirty_d.extend_from_slice(&d_extra);

        let lzt_max = q0_bits.min(b_len.saturating_sub(1)).min(30);
        let lp_res = if tie_mode == TieMode::ExactFromLowProbe { 6 * b_len + 38 } else if tie_mode == TieMode::Step0LowProbeOnly { 5 * b_len + 36 } else { 0 };
        let res_pl = if cap >= 720 {
            (q0_bits + lzt_max + 2).max(lzt_max + 9).max(lp_res + 4)
        } else if cap < 680 && (b.live as usize + q0_bits + lzt_max + 2) > cap {
            (lzt_max + 6).max(lp_res + 4)
        } else {
            (q0_bits + lzt_max + 2).max(lzt_max + 12).max(lp_res + 4)
        };
        // The zero-prefix comparison needs one fewer carry than the
        // bit length of its count, including during the quotient loan.
        let min_pool = if cap < 690 && lzt_max <= 15 { 3 } else { 4 };
        let (p_pl, borrow) = if cap < 680 {
            let max_borrow = q0_bits.saturating_sub(b_step + 1);
            let can_borrow = tprev >= 70
                && (single || use_fused || compact.is_some())
                && (b.live as usize + min_pool + q0_bits + lzt_max + 1).saturating_sub(cap) <= max_borrow;
            let res_pl_eff = if can_borrow {
                (q0_bits + lzt_max + 2).max(lzt_max + 12).max(lp_res + 4)
            } else {
                res_pl
            };
            let min_pool_eff = if !can_borrow && (b.live as usize + q0_bits + lzt_max + 1) > cap { 1usize } else { min_pool };
            let p_pl = b.alloc_n(extra_pool(b, cap, res_pl_eff, 192).max(min_pool_eff));
            let borrow = if can_borrow {
                (b.live as usize + q0_bits + lzt_max + 1).saturating_sub(cap).min(max_borrow)
            } else {
                0
            };
            (p_pl, borrow)
        } else {
            let p_pl = b.alloc_n(extra_pool(b, cap, res_pl, 288).max(min_pool));
            let need = (b.live as usize + q0_bits + lzt_max + 1).saturating_sub(cap);
            let borrow = if tprev >= 70 && (single || use_fused || compact.is_some()) {
                need.min(q0_bits.saturating_sub(b_step + 1))
            } else { 0 };
            (p_pl, borrow)
        };
        let l_pad_owned = step0_payload_inner(
            b, r_reg, y_base, &q_reg[..b_len], p_reg, l_pad_ext,
            tprev, ti, q0_bits, step0_ok, sign_lane, tie_mode, c0, h, &p_pl, &dirty_d, dirty_l, &q0[q0_bits - borrow..q0_bits],
        );
        b.free_n(&l_pad_owned);
        b.free_n(&p_pl);
        b.free_n(&d_extra);
    }

    // 4. Advance (y_reg, q_reg) -> (t_j, t_{j+1}) using temporary y_ovf (returns |0> after cswap_regs for tprev >= 1!)
    {
        let y_ovf_local = if y_ovf_ext.is_none() { b.alloc_n(b_step) } else { vec![] };
        let y_ovf_ref: &[QubitId] = y_ovf_ext.unwrap_or(&y_ovf_local);
        let mut y_full: Vec<QubitId> = Vec::with_capacity(ti);
        y_full.extend_from_slice(y_base);
        y_full.extend_from_slice(y_ovf_ref);
        let p_adv = b.alloc_n(extra_pool(b, cap, 0, 256).max(1));
        if use_fused {
            step0_division(b, &y_full, &q_reg[..b_len], &q0[..active_bits], step0_ok, c0, h, &p_adv, p_reg, &[], true);
        } else if cap >= 680 || (b.live as usize + q0_bits + 2) <= cap + p_adv.len() {
            div_rem_nr_inv(b, &y_full, &q_reg[..b_len], &q0, Some(step0_ok), c0, h, &p_adv, p_reg);
        } else {
            div_rem_inv(b, &y_full, &q_reg[..b_len], &q0, Some(step0_ok), c0, h, &p_adv, p_reg);
        }
        cswap_regs(b, step0_ok, &y_full, q_reg);
        b.free_n(&p_adv);
        b.free_n(&y_ovf_local);
    }

    // 5. Erase q0 on inactive shots (!step0_ok) ONLY if non-fused path was taken!
    if !single && compact.is_none() && !use_fused {
        b.x(step0_ok);
        if use_exact {
            step0_exact_q0(b, r_reg, y_base, &q_reg[..b_len], &q0, Some(step0_ok), true, exact_top, c0, h, p_reg);
        } else {
            let p_q0 = b.alloc_n(extra_pool(b, cap, nr_res + 2 * (w + g0), 128));
            step0_predict_q0(b, r_reg, y_base, &q_reg[..b_len], w, &q0, Some(step0_ok), true, c0, h, &p_q0, p_reg);
            b.free_n(&p_q0);
        }
        b.x(step0_ok);
    }
    b.free_n(&q0);
}

/// Common-point version of the column trial. With Y=t_j, Q=t_{j+1}
/// and R=r_j, the identity R*Q + r_{j+1}*Y = p supplies the second
/// remainder at the same scale as R*Y and D*Y. As in short_predict,
/// keep at least 28 guard bits beyond twice the column width at Q715 and above. The two bounded
/// Euclidean rows only need the top 28 (or B+24) bits of Y and Q.
fn common_trial(
    b: &mut B, r: &[QubitId], y: &[QubitId], q: &[QubitId], d: Option<&[QubitId]>,
    tprev: usize, width: usize, steps: usize, n: usize, active: QubitId,
    a: &[QubitId], c: &[QubitId], cp: &[QubitId], parity: QubitId,
    c0: QubitId, h: QubitId, dirty: &[QubitId],
) -> (Vec<QubitId>, Vec<QubitId>) {
    let pa = b.alloc_n(if d.is_some() { width } else { 0 });
    let pb = b.alloc_n(pa.len());
    let u = b.alloc_n(n);
    let v = b.alloc_n(n);
    let dw = b.alloc_n(if d.is_some() { n } else { 0 });
    let pool_fwd = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, n + 8));
    let small = &y[..tprev.max(1)];
    b.begin();
    if tprev == 0 {
        for i in 0..n { b.cx(r[256 - n + i], u[i]); }
    } else {
        top_prod_min_rows(b, &u, r, small, 256 - n, false, c0, h, &pool_fwd, dirty);
    }
    top_prod_min_rows(b, &v, r, q, 256 - n, false, c0, h, &pool_fwd, dirty);
    for &bit in &v { b.x(bit); }
    if let Some(data) = d {
        if tprev == 0 {
            for i in 0..n { b.cx(data[256 - n + i], dw[i]); }
        } else {
            top_prod_min_rows(b, &dw, data, small, 256 - n, false, c0, h, &pool_fwd, r);
        }
    }
    let staged = b.stage_words && staged_v4() && d.is_none() && b.products.ordinary;
    let products = if staged {
        b.end_fresh_word(&[&u[..], &v].concat())
    } else { b.end_carry_pair() };
    b.play(&products, false);
    b.free_n(&pool_fwd);
    let th_guard = env_usize("LEHMER_TH_GUARD", if lehmer_w9_3reg() { 19 } else { 24 });
    let cut = q.len().saturating_sub((th_guard + width).max(th_guard + 4));
    if !b.count_only && std::env::var_os("LEHMER_PROF").is_some() {
        eprintln!("S2C common B={width} n={n} payload={} tprev={tprev}", d.is_some());
    }
    let mut retired = false;
    if !staged || !super::lehmer_inv::predict_trial_multithresh(
        b, &u, &v, &y[cut..], &q[cut..], active, a, c, cp, parity, c0, h,
        &[], dirty, None, true, true, 0, Some(&mut retired),
    ) {
        predict_trial_common(b, &u, &v, &y[cut..], &q[cut..], active, steps, a, c, cp, parity,
                             c0, h, &[], dirty, d.map(|_| (&dw[..], &pa[..], &pb[..])), true);
    }
    let pool_rev = b.alloc_n(pool_fwd.len());
    assert_eq!(pool_rev, pool_fwd);
    if retired { b.close_after_trial(&products, &[]); } else { b.play(&products, true); }
    b.free_n(&pool_rev);
    b.free_n(&dw);
    b.free_n(&v);
    b.free_n(&u);
    (pa, pb)
}

/// Variant of `common_trial` reusing an already-computed `u_shared = top_prod_min_rows(r, y[..tprev], 256 - u_shared.len())`.
fn common_trial_with_u(
    b: &mut B, r: &[QubitId], y: &[QubitId], q: &[QubitId], u_shared: &[QubitId],
    width: usize, steps: usize, active: QubitId,
    a: &[QubitId], c: &[QubitId], cp: &[QubitId], parity: QubitId,
    c0: QubitId, h: QubitId, dirty: &[QubitId],
) -> (bool, bool) {
    let n = u_shared.len();
    let v = b.alloc_n(n);
    let pool_fwd = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, n + 8));
    b.begin();
    // V is a small difference p - R*Q. Near a crossing, accumulated
    // signed-row truncations can move its last quotient past an integer.
    // Resolve four extra fractional bits in the short common windows.
    // Recompute only those bits to return the guard bank before the
    // trial. Every row has the same low bits modulo 16 at either width.
    if tail_band() && b.stage_words && n <= 48 && q.len() >= 32 && pool_fwd.len() >= 8 {
        let (guard, work) = pool_fwd.split_at(4);
        let shift = 256 - n - guard.len();
        top_prod_min_rows(b, &[guard, &v].concat(), r, q, shift, false, c0, h, work, dirty);
        b.begin();
        top_prod_min_rows(b, guard, r, q, shift, false, c0, h, work, dirty);
        let low = b.end();
        b.play(&low, true);
    } else {
        top_prod_min_rows(b, &v, r, q, 256 - n, false, c0, h, &pool_fwd, dirty);
    }
    for &bit in &v { b.x(bit); }
    let staged = b.stage_words && staged_v4();
    let products = if staged {
        b.end_fresh_word(&v)
    } else { b.end_carry_pair() };
    b.play(&products, false);
    b.free_n(&pool_fwd);
    let th_guard = env_usize("LEHMER_TH_GUARD", if lehmer_w9_3reg() { 19 } else { 24 });
    let cut = q.len().saturating_sub((th_guard + width).max(th_guard + 4));
    let mut retired = false;
    let transpose = staged && cp.is_empty() && super::lehmer_inv::try_packed_trial(
        b, u_shared, &v, &y[cut..], &q[cut..], active, a, c, parity, c0, h, dirty, false,
    );
    if transpose {
        retired = true;
    } else if !staged || !super::lehmer_inv::predict_trial_multithresh(
        b, u_shared, &v, &y[cut..], &q[cut..], active, a, c, cp, parity, c0, h,
        &[], dirty, None, true, true, 0, Some(&mut retired),
    ) {
        predict_trial_common(b, u_shared, &v, &y[cut..], &q[cut..], active, steps, a, c, cp, parity,
                             c0, h, &[], dirty, None, true);
    }
    let pool_rev = b.alloc_n(pool_fwd.len());
    assert_eq!(pool_rev, pool_fwd);
    if retired { b.close_after_trial(&products, &[]); } else { b.play(&products, true); }
    b.free_n(&pool_rev);
    b.free_n(&v);
    (retired, transpose)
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
    cp: &[QubitId],
    m_par_col: QubitId,   // |0> -> m_par_col
    c0: QubitId,
    h: QubitId,
    pool: &[QubitId],
) -> (Vec<QubitId>, Vec<QubitId>) {
    let a_len = r_reg.len();
    let b_len = tprev.max(1);
    let guard = 2usize;
    let lzt_hi = if lehmer_q_cap() >= 728 { 21usize } else { 19usize };
    let lzt_max = (if tprev < 64 { 22usize } else if tprev < 92 { 20usize } else { lzt_hi }).min(b_len.saturating_sub(1));
    let sr = a_len.min(w + 28);
    let st = b_len.min(w + 26);
    let r_top = &r_reg[a_len - sr..];
    let d_top = &d_base[a_len - sr..];
    let tj_top = if tprev == 0 { &y_ovf_ext.unwrap()[0..1] } else { &y_base[b_len - st..b_len] };

    // Disjoint dirty slice for do_uv_pl (all p_reg outside d_top: >= 200 wires!)
    let mut dirty_pl: Vec<QubitId> = Vec::with_capacity(p_reg.len() - sr);
    dirty_pl.extend_from_slice(&p_reg[0..a_len - sr]);
    dirty_pl.extend_from_slice(&p_reg[a_len..]);

    // Both routes normalize U, V and dw once. In the split route,
    // holding dw in pass 1 still fits pass 2's budget: the extra high
    // trial bit fits in the space for e_hist (nonempty for B >= 2).
    let history = super::lehmer_inv::history_width(b_step, m_lim);
    let pass2 = 3 * w + 2 * guard + 7 * b_step + m_lim + history;
    // Fuse the two passes whenever the live registers, including the
    // payload digit history and one divider control, fit the cap. The
    // private quotient tape consumes only additional headroom.
    let cap = lehmer_q_cap();
    let y_need = if y_ovf_ext.is_none() { b_step } else { 0 };
    let common_pad = env_usize("LEHMER_COMMON_PAD", if lehmer_w9_3reg() { 25 } else { 28 });
    let n = (2 * b_step + common_pad).max(w + guard + 4);
    let required = 3 * n + 10 * b_step + y_need + m_lim + history + 2;
    if lehmer_local_tape_enabled() && b.live as usize + required <= cap {
        let pad = b.alloc_n(y_need);
        let y = [y_base, y_ovf_ext.unwrap_or(&pad)].concat();
        let out = common_trial(b, r_reg, &y, q_reg, Some(d_base), tprev, b_step, m_lim, n,
                               step0_ok, a_col, c_col, cp, m_par_col, c0, h, p_reg);
        b.free_n(&pad);
        return out;
    }
    let joint = 3 * w + 2 * guard + 10 * b_step + y_need + m_lim + history + 1;
    let prep = 3 * w + 2 * guard + 2 * b_step + 11 + lzt_max.saturating_sub(w + guard);
    let available = cap.saturating_sub(b.live as usize);
    let inline = joint + usize::from(pool.is_empty()) <= available;
    // If the two working registers for cp are the only obstacle, use
    // v18's small determinant recovery after releasing the products.
    let trial = if inline { joint } else { joint - 2 * b_step };
    let fused = lehmer_local_tape_enabled() &&
        prep.max(trial + usize::from(pool.is_empty())) <= available;
    let reserve = if fused { trial + b_step + 3 } else { pass2 + (w + b_step + 2).max(11) };
    let spare = extra_pool(b, cap, reserve, guard + lzt_max);
    let low_v = b.alloc_n(if spare == guard + lzt_max { spare } else { 0 });
    if !b.count_only && std::env::var_os("LEHMER_PROF").is_some() {
        eprintln!("S2B payload tprev={tprev} B={b_step} fused={fused} inline={} keep={}", !fused || inline, !low_v.is_empty());
    }
    let v_reg = b.alloc_n(w);
    let u_ext = b.alloc_n(w + guard);
    let dw = b.alloc_n(w + guard);
    let prepare = |b: &mut B, inverse: bool| {
        prepare_prediction_inputs(b, r_top, tj_top, q_reg, b_len, lzt_max, step0_ok,
                                  &u_ext, &v_reg, &low_v, Some((d_top, &dw[..])),
                                  inverse, c0, h, pool, &dirty_pl);
    };
    prepare(b, false);
    let u_reg = &u_ext[guard..];

    if fused {
        let a_pl = b.alloc_n(b_step);
        let b_pl = b.alloc_n(b_step);
        let y_pad = b.alloc_n(y_need);
        let y = [y_base, y_ovf_ext.unwrap_or(&y_pad)].concat();
        let ck = ti.saturating_sub((24 + b_step).max(28));
        predict_trial(b, u_reg, &v_reg, &y[ck..ti], &q_reg[ck..ti], step0_ok,
                      m_lim, a_col, c_col, if inline { cp } else { &[] }, m_par_col, c0, h, pool, p_reg,
                      Some((&dw[guard..], &a_pl, &b_pl)), true);
        b.free_n(&y_pad);
        prepare(b, true);
        b.free_n(&dw);
        b.free_n(&u_ext);
        b.free_n(&v_reg);
        b.free_n(&low_v);
        if !inline {
            b.cx(step0_ok, m_par_col);
            super::lehmer_inv::uncompute_ac_from_bd(b, &[], cp, a_col, c_col, m_par_col,
                                                    step0_ok, m_lim, c0, h, pool, p_reg);
            b.cx(step0_ok, m_par_col);
        }
        return (a_pl, b_pl);
    }

    // Pass 1 shares its trial and reverse replay with the inverse columns.
    {
        let y_pad = if y_ovf_ext.is_none() { b.alloc_n(b_step) } else { vec![] };
        let mut y = y_base.to_vec();
        y.extend_from_slice(y_ovf_ext.unwrap_or(&y_pad));
        let ck_sh = ti.saturating_sub((24 + b_step).max(28));
        predict_denominators(b, u_reg, &v_reg, &y[ck_sh..ti], &q_reg[ck_sh..ti],
                             step0_ok, m_lim, a_col, c_col, cp, m_par_col, c0, h, pool, p_reg);
        b.free_n(&y_pad);
    }

    // === PASS 2: Compute (a_pl_col, b_pl_col) guided by (a_col, c_col) — ZERO th/g_undo/u_ge_v, direct dw_ext! ===
    let a_pl_col = b.alloc_n(b_step);
    let b_pl_col = b.alloc_n(b_step);
    {
        let dw_reg = &dw[guard..];

        let b_p = b.alloc_n(b_step);
        let d_p = b.alloc_n(b_step);
        let a_pl = b.alloc_n(b_step);
        let b_pl = b.alloc_n(b_step);
        let ok = b.alloc_n(m_lim);
        let q_tmp = b.alloc_n(b_step);
        let e_hist: Vec<Vec<QubitId>> = (0..m_lim)
            .map(|s| if s < 2 { vec![] } else { b.alloc_n(fib_e_bits(b_step, s)) })
            .collect();

        let p2_extra = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, 256).max(1));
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

            // The accepted prefix alternates operands. A stopped
            // suffix cannot observe a later remainder. Subsequent
            // acceptance flags and e digits remain clean until used.
            let (num, den) = if s % 2 == 0 { (u_reg, &v_reg[..]) } else { (&v_reg[..], u_reg) };
            let nd = fib_drop(s);
            let eq_len = if num.len() == den.len() && num.len() > nd + 2 { num.len() - nd } else { num.len() };
            let num_s = &num[..eq_len];
            let den_s = &den[..eq_len.min(den.len())];
            let mut work = pool.to_vec();
            work.extend_from_slice(&ok[s + 1..]);
            for reg in &e_hist[s + 1..] { work.extend_from_slice(reg); }
            let divide = |b: &mut B, x: &[QubitId], q: &[QubitId]| {
                if work.len() >= q.len() + 2 {
                    div_rem_nr(b, x, den_s, q, Some(ok[s]), c0, h, &work, p_reg);
                } else {
                    div_rem_fixed(b, x, den_s, q, Some(ok[s]), c0, h, &work, p_reg);
                }
            };
            let eb = fib_e_bits(b_step, s);
            let unit = s >= 2 && eb == 1;
            let q = if unit {
                if s + 1 < m_lim {
                    add_unsigned(b, num_s, den_s, true, c0, h, &work, p_reg);
                }
                &ok[s..=s]
            } else {
                divide(b, num_s, &q_tmp[..eb]);
                &q_tmp[..eb]
            };
            // b_pl is still zero for the first two digits. A disabled
            // divider writes zero, so later e additions need no control.
            let e = if s < 2 { &b_pl[..eb] } else { &e_hist[s] };
            let dw_s = &dw_reg[..eq_len.min(dw_reg.len())];
            if s + 1 == m_lim && eb == 1 {
                ge_probe_pool(b, dw_s, den_s, e[0], Some(ok[s]), c0, &work, p_reg);
            } else {
                divide(b, dw_s, e);
            }
            if s > 0 { short_mac(b, &b_pl, &a_pl, q, false, c0, h, &work, p_reg); }
            if s >= 2 { add_unsigned(b, &b_pl, e, false, c0, h, &work, p_reg); }
            if unit {
                if s + 1 < m_lim {
                    short_mac(b, &b_p, &d_p, q, false, c0, h, &work, p_reg);
                    cswap_regs(b, ok[s], &b_p, &d_p);
                }
            } else if s + 1 < m_lim {
                advance_denominators(b, s, ok[s], &b_p, &d_p, q, c0, h, &work, p_reg);
            }
            cswap_regs(b, ok[s], &a_pl, &b_pl);
        }

        let part2 = b.end_carry_pair();
        b.play(&part2, false);
        for i in 0..b_step {
            b.cx(a_pl[i], a_pl_col[i]);
            b.cx(b_pl[i], b_pl_col[i]);
        }
        b.play(&part2, true);

        b.free_n(&p2_extra);
        for eh in e_hist.iter().rev() { b.free_n(eh); }
        b.free_n(&q_tmp);
        b.free_n(&ok);
        b.free_n(&b_pl);
        b.free_n(&a_pl);
        b.free_n(&d_p);
        b.free_n(&b_p);
    }
    prepare(b, true);
    b.free_n(&dw);
    b.free_n(&u_ext);
    b.free_n(&v_reg);
    b.free_n(&low_v);
    (a_pl_col, b_pl_col)
}

/// Prepare (-1)^neg L - previous + current - tie modulo the extended
/// width. Complementing L on negative inputs leaves one missing unit.
/// Feed that unit into the addition and !tie into the subtraction.
/// After the first rejection the trial state is private until inverse
/// replay, so neither of these wide additions needs a control.
fn prepare_reverse_payload(
    b: &mut B, l: &[QubitId], previous: &[QubitId], current: &[QubitId],
    neg: QubitId, tie_mode: TieMode, k_odd: Option<QubitId>, tmp: QubitId,
    c0: QubitId, h: QubitId, pool: &[QubitId], dirty: &[QubitId],
) {
    let (body, tail) = l.split_at(current.len());
    let (anc, andc) = pool.split_at(tail.len().saturating_sub(1).min(pool.len()));
    for &q in l { b.cx(neg, q); }
    add_signed_tail(b, c0, neg, body, current, tail, h, anc, dirty, andc);
    let (carry, invert) = match tie_mode {
        TieMode::ExactFromParity => (neg, false),
        TieMode::ExactFromLowProbe => (k_odd.unwrap(), true),
        TieMode::ExactFromLane(ep) => (ep, true),
        TieMode::Step0LowProbeOnly | TieMode::Zero => (tmp, true),
    };
    if invert { b.x(carry); }
    b.x(c0);
    add_signed_tail(b, c0, carry, body, previous, tail, h, anc, dirty, andc);
    b.x(c0);
    if invert { b.x(carry); }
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
    cp: &[QubitId],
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
    let win_on = std::env::var("LEHMER_S5_WIN").map(|v| v != "0").unwrap_or(true);
    let s5_shift = if win_on
        && tprev > 0
        && tie_mode != TieMode::ExactFromLowProbe
        && !matches!(tie_mode, TieMode::ExactFromLane(_))
    {
        let s5_guard = env_usize("LEHMER_S5_GUARD", if lehmer_w9_3reg() { 16 } else { 26 });
        tprev.saturating_sub(b_step + s5_guard)
    } else {
        0
    };
    let q_hi = &q_reg[s5_shift..];
    let y_hi = &y_reg[s5_shift..];
    let l_hi = &l_work[s5_shift..];
    let ti_hi = ti - s5_shift;
    let tprev_cut_hi = tprev_cut - s5_shift;
    let mut l_ext: Vec<QubitId> = Vec::with_capacity(ti_hi + 3);
    l_ext.extend_from_slice(l_hi);
    l_ext.push(l_sign);

    // Hoist k_odd_q probe BEFORE allocating ra..rd/e_hist to save 24+ Q!
    let k_odd_q = if tie_mode == TieMode::ExactFromLowProbe { Some(b.alloc()) } else { None };
    if let Some(kq) = k_odd_q {
        let p_lp = b.alloc_n(extra_pool(b, lehmer_q_cap(), 6 * q_reg.len() + 38, 128).max(1));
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
    let e_hist: Vec<Vec<QubitId>> = (0..m_lim)
        .map(|s| if s < 2 { vec![] } else { b.alloc_n(fib_e_bits(b_step, s)) })
        .collect();
    let q_ge = b.alloc();
    let g_tmp = b.alloc();
    let digits = ReverseDigits::new(b, b_step, m_lim, b_step + 2);
    let s5_extra = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, 256).max(b_step + 2));
    let mut s5_pool = pool.to_vec();
    s5_pool.extend_from_slice(&s5_extra);
    // Borrow the sign history only from existing surplus. Otherwise
    // the ordinary correction uses the entire clean pool.
    let sign_count = m_lim.saturating_sub(1);
    let threshold = sign_count + (ti_hi + 4).max(b_step + 2);
    let (signs, pool) = s5_pool.split_at(if s5_pool.len() >= threshold { sign_count } else { 0 });

    // Capture the block activity before alternating the register views.
    nz_probe_pool(b, &q_reg[tprev_cut..], q_ge, None, pool, dirty_l);
    b.begin();
    // Convert (l_hi, l_sign) to two's complement l_ext ONCE (with pool!)
    neg_with_pool(b, l_hi, l_sign, pool, dirty_l);
    // s_cur_neg = 1 ^ sign_lane -> 0 iff k = jp - 1 has s_cur == +1, 1 iff -1!
    b.cx(sign_lane, s_cur_neg);
    b.x(s_cur_neg);
    // Init R = [[1, 0], [0, 1]]: ra = 1, rb = 0, rc = 0, rd = 1
    b.x(ra[0]);
    b.x(rd[0]);

    for s in 0..m_lim {
        let eb = fib_e_bits(b_step, s);
        let mut work = pool.to_vec();
        digits.lend_future(s, &mut work);
        work.extend_from_slice(&ok[s+1..]);
        work.extend_from_slice(signs.get(s+1..).unwrap_or_default());
        for reg in &e_hist[s+1..] { work.extend_from_slice(reg); }
        let pool = &work[..];
        let q_s = digits.slot(b, s, eb, &ok, &rb, &rd);
        let (u, v) = if s % 2 == 0 { (q_hi, y_hi) } else { (y_hi, q_hi) };
        let len_uv = ti_hi.saturating_sub(fib_drop(s)).max(tprev_cut_hi + 1).min(ti_hi);
        let len_v = ti_hi.saturating_sub(fib_drop(s + 1)).max(tprev_cut_hi + 1).min(ti_hi);
        let u_s = &u[..len_uv];
        let v_s = &v[..len_v];
        reverse_digit(b, u_s, &v[..len_uv], tprev_cut_hi, &ok, s, q_s, c0, h, pool, dirty_l);
        let e = match s {
            0 => &a_rec[..eb],
            1 => &b_rec[..eb],
            _ => &e_hist[s][..],
        };
        let win_tie_mode = if s5_shift == 0 { tie_mode } else { TieMode::Zero };
        if s > 0 && s + 1 == m_lim && eb == 1 {
            // q=1, so t_{k-1}+t_k is the original u. The one-bit
            // quotient is [Z >= u], and neither remainder survives.
            add_unsigned(b, &l_ext, u_s, true, c0, h, pool, dirty_l);
            b.x(l_sign);
            b.ccx(ok[s], l_sign, e[0]);
            b.x(l_sign);
        } else {
            // W = Z - t_{k-1}, with Z = s_k L_k + t_k - tie_k.
            if s == 0 {
                prepare_reverse_payload(b, &l_ext, u_s, v_s, s_cur_neg, win_tie_mode, k_odd_q,
                                        g_tmp, c0, h, pool, dirty_l);
            } else {
                add_unsigned(b, &l_ext, u_s, true, c0, h, pool, dirty_l);
            }
            let no_tie = matches!(win_tie_mode, TieMode::Zero | TieMode::Step0LowProbeOnly);
            if let Some(&saved) = signs.get(s) {
                super::lehmer_inv::reverse_payload_digit(
                    b, &l_ext, v_s, e, ok[s], no_tie, saved, g_tmp, c0, h, pool, dirty_l,
                );
            } else {
                b.x(l_sign);
                b.and_c(ok[s], l_sign, g_tmp);
                step0_division(b, &l_ext[..l_ext.len() - 1], v_s, e, g_tmp, c0, h, pool, dirty_l, &[], false);
                b.and_u(ok[s], l_sign, g_tmp);
                b.x(l_sign);
                if s + 1 < m_lim {
                    for &bit in &l_ext { b.x(bit); }
                    if no_tie { b.x(g_tmp); }
                    add_unsigned(b, &l_ext, v_s, false, g_tmp, h, pool, dirty_l);
                    if no_tie { b.x(g_tmp); }
                }
            }
        }

        // The first two e digits already occupy their zero outputs.
        if s > 0 { short_mac(b, &a_rec, &ra, e, false, c0, h, pool, dirty_l); }
        if s > 1 { short_mac(b, &b_rec, &rc, e, false, c0, h, pool, dirty_l); }

        digits.update(b, s, &ok, q_s, &rb, &ra, &rd, &rc, c0, h, pool, dirty_l);
        b.cx(ok[s], m_par_s5);
    }
    let s5_rec = b.end_carry_pair();
    b.play(&s5_rec, false);

    // Erase (a_col = rc, c_col = ra, m_par_col = 1 ^ m_par_s5) gated on q_ge = [q_reg >= Tprev],
    // AND erase (a_pl_col = a_rec, b_pl_col = b_rec)!
    for i in 0..b_step {
        b.ccx(q_ge, rc[i], a_col[i]);
        b.ccx(q_ge, ra[i], c_col[i]);
        b.cx(rb[i], cp[i]);
        b.cx(a_rec[i], a_pl_col[i]);
        b.cx(b_rec[i], b_pl_col[i]);
    }
    b.cx(q_ge, m_par_col);
    b.ccx(q_ge, m_par_s5, m_par_col);

    // Play s5_rec backwards -> restores (q_reg, y_reg, l_work, l_sign) and zeroes ALL Stage 5 scratch!
    b.play(&s5_rec, true);
    nz_probe_pool(b, &q_reg[tprev_cut..], q_ge, None, pool, dirty_l);

    b.free_n(&s5_extra);
    b.free(g_tmp);
    b.free(q_ge);
    for eh in e_hist.iter().rev() { b.free_n(eh); }
    digits.free(b);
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

/// B=1 accepts one more step if y+q fits and the existing top-product
/// predicate accepts r*(y+2q). Only the flag write needs the two controls:
/// reversing the preparation restores y even on a rejected step.
fn b1_step_flag(
    b: &mut B, r: &[QubitId], y: &[QubitId], q: &[QubitId], step0_ok: QubitId,
    flag: QubitId, c0: QubitId, h: QubitId, dirty: &[QubitId],
) {
    b1_step_flag_ex(b, r, y, q, step0_ok, flag, None, c0, h, dirty);
}

fn b1_step_flag_ex(
    b: &mut B, r: &[QubitId], y: &[QubitId], q: &[QubitId], step0_ok: QubitId,
    flag: QubitId, z2_borrow: Option<QubitId>, c0: QubitId, h: QubitId, dirty: &[QubitId],
) {
    let cap = lehmer_q_cap();
    let no_ovf = y.len() + 1 == q.len();
    let w_floor = if cap <= 653 { 5usize } else if cap >= 680 { 27usize } else if cap >= 675 { 20usize } else if cap >= 670 { 16usize } else if cap >= 665 { 12usize } else { 7usize };
    let w = extra_pool(b, cap, if no_ovf { 1 } else { 2 }, if no_ovf { 15 } else { 28 }).max(w_floor);
    let ovf_opt = if no_ovf { None } else { Some(b.alloc()) };
    let fits = b.alloc();
    let acc = b.alloc_n(w);
    let pool = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, 128));
    let mut y_ext = y.to_vec();
    if let Some(ovf) = ovf_opt { y_ext.push(ovf); }
    let mut carries = pool.clone();
    carries.extend_from_slice(&acc);

    let dirty_clean: Vec<QubitId> = if let Some(zb) = z2_borrow {
        dirty.iter().copied().filter(|&q| q != zb).collect()
    } else {
        dirty.to_vec()
    };
    let dirty = &dirty_clean[..];

    if (652..=653).contains(&cap) && no_ovf && step0_ok == q[y.len()] && w < 8 {
        // fits implies the omitted high bit of q is 1. Lend that wire
        // to the comparison and add the missing r * 2^(n+1) explicitly.
        let n = y.len();
        for &bit in y { b.x(bit); }
        ge_probe(b, y, &q[..n], fits, Some(step0_ok), c0, dirty);
        for &bit in y { b.x(bit); }
        b.cx(fits, flag);
        b.x(step0_ok);
        let work = [&acc[..], &[c0, step0_ok]].concat();
        let (guard, rest) = dirty.split_at(12);
        zoom_ge(b, &[fits], flag, &work, 0, rest, |b, acc, prec| {
            let full = [guard, acc].concat();
            let shift = 257 - prec - guard.len();
            super::lehmer_inv::top_prod_acc_zero_anc(b, &full, r, y, shift, rest);
            super::lehmer_inv::top_prod_acc_zero_anc(b, &full, r, &q[..n], shift-1, rest);
            add_zero_c0(b, &full, &r[shift-1-n..], false, rest);
        });
        b.x(step0_ok);
        for &bit in y { b.x(bit); }
        ge_probe(b, y, &q[..n], fits, Some(step0_ok), c0, dirty);
        for &bit in y { b.x(bit); }
        b.free_n(&pool);
        b.free_n(&acc);
        b.free(fits);
        return;
    }

    if no_ovf || ((cap < 670 && w < 16) || (cap < 680 && low_lambda_mode() && w < 17)) && dirty.len() >= w + 24 {
        // Wave 6/7/9 ultra-low-Q dirty-guarded 2/3-Pass Zoom-In for b1_step_flag (14..24 bits exact down to Q=655!)
        let use_3pass_b1 = cap < 665 && w <= 11 && w >= 7;
        let borrow_z2 = use_3pass_b1 && z2_borrow.is_some();
        let w_sub = if use_3pass_b1 && !borrow_z2 { w - 2 } else { w - 1 };
        let acc_s = &acc[..w_sub];
        let zoom = acc[w - 1];
        let g_b1 = if use_3pass_b1 { 12usize } else { 8usize };
        let d_guard = &dirty[..g_b1];
        let mcx_d = &dirty[g_b1..];
        let mut buf = Vec::with_capacity(g_b1 + w_sub);
        buf.extend_from_slice(d_guard);
        buf.extend_from_slice(acc_s);
        let top = w_sub - 1;
        let prec_fine = (if cap <= 656 && use_3pass_b1 && !borrow_z2 && w <= 8 { 2 * top - 2 } else { 2 * top - 3 })
            .min(if cap < 680 && low_lambda_mode() { 24 } else { 20 });

        let y_prep = if no_ovf {
            // Exact Zero-y_tmp + Zero-ovf (-2 Q!): fits = step0_ok & [y + q < 2^{tprev+1}]
            // = (step0_ok & !q[tprev]) ^ (step0_ok & q[tprev] & [~y >= q[..tprev]])!
            let tprev = y.len();
            b.begin();
            if step0_ok == q[tprev] {
                for &bit in y { b.x(bit); }
                ge_probe(b, y, &q[..tprev], fits, Some(step0_ok), c0, dirty);
                for &bit in y { b.x(bit); }
            } else {
                b.x(q[tprev]);
                b.ccx(step0_ok, q[tprev], fits);
                b.x(q[tprev]);
                b.and_c(step0_ok, q[tprev], acc[0]);
                for &bit in y { b.x(bit); }
                ge_probe(b, y, &q[..tprev], fits, Some(acc[0]), c0, dirty);
                for &bit in y { b.x(bit); }
                b.and_u(step0_ok, q[tprev], acc[0]);
            }
            b.end()
        } else {
            let ovf = ovf_opt.unwrap();
            b.begin();
            add_unsigned(b, &y_ext, q, false, c0, h, &carries, dirty);
            b.x(ovf);
            b.and_c(step0_ok, ovf, fits);
            b.x(ovf);
            add_unsigned(b, &y_ext, q, false, c0, h, &carries, dirty);
            b.end()
        };

        let p_coarse = {
            let sh = 258 - w_sub - g_b1;
            b.begin();
            if no_ovf {
                super::lehmer_inv::top_prod_acc_signed_general(b, &buf, r, y, sh, false, c0, h, &pool, mcx_d);
                super::lehmer_inv::top_prod_acc_signed_general(b, &buf, r, q, sh - 1, false, c0, h, &pool, mcx_d);
            } else {
                super::lehmer_inv::top_prod_acc_signed_general(b, &buf, r, &y_ext, sh, false, c0, h, &pool, mcx_d);
            }
            b.end()
        };

        let p_fine = {
            let sh = 257 - prec_fine - g_b1;
            b.begin();
            if no_ovf {
                super::lehmer_inv::top_prod_acc_signed_general(b, &buf, r, y, sh, false, c0, h, &pool, mcx_d);
                super::lehmer_inv::top_prod_acc_signed_general(b, &buf, r, q, sh - 1, false, c0, h, &pool, mcx_d);
            } else {
                super::lehmer_inv::top_prod_acc_signed_general(b, &buf, r, &y_ext, sh, false, c0, h, &pool, mcx_d);
            }
            b.end()
        };

        let toggle_zone = |b: &mut B| {
            // acc_s in {2^top - 2, 2^top - 1} => acc_s[top] == 0 and acc_s[1..top] all 1s
            b.x(acc_s[top]);
            mcx_dirty(b, &acc_s[1..=top], zoom, mcx_d);
            b.x(acc_s[top]);
            // acc_s in {2^top, 2^top + 1} => acc_s[top] == 1 and acc_s[1..top] all 0s
            for &q in &acc_s[1..top] { b.x(q); }
            mcx_dirty(b, &acc_s[1..=top], zoom, mcx_d);
            for &q in &acc_s[1..top] { b.x(q); }
        };

        b.play(&y_prep, false);
        b.play(&p_coarse, false);
        toggle_zone(b);
        b.x(acc_s[top]);
        b.x(zoom);
        mcx_dirty(b, &[fits, acc_s[top], zoom], flag, mcx_d);
        b.x(zoom);
        b.x(acc_s[top]);
        b.play(&p_coarse, true);

        if use_3pass_b1 {
            let z2 = if borrow_z2 { z2_borrow.unwrap() } else { acc[w - 2] };
            let use_4pass_b1 = cap <= 656 && !borrow_z2 && w <= 8;
            let prec3 = (prec_fine + top - 1).min(20);
            let sh3 = 257 - prec3 - g_b1;
            b.begin();
            if no_ovf {
                super::lehmer_inv::top_prod_acc_signed_general(b, &buf, r, y, sh3, false, c0, h, &pool, mcx_d);
                super::lehmer_inv::top_prod_acc_signed_general(b, &buf, r, q, sh3 - 1, false, c0, h, &pool, mcx_d);
            } else {
                super::lehmer_inv::top_prod_acc_signed_general(b, &buf, r, &y_ext, sh3, false, c0, h, &pool, mcx_d);
            }
            let p_fine3 = b.end();
            let toggle_z2 = |b: &mut B| {
                // acc_s == 2^{w_sub} - 1 (all 1s); gate on fits when z2 borrows p_reg[a_len] (|0> iff step0_ok==1)!
                let mut c = Vec::with_capacity(w_sub + 2);
                if borrow_z2 { c.push(fits); }
                c.push(zoom);
                c.extend_from_slice(acc_s);
                mcx_dirty(b, &c, z2, mcx_d);
                // acc_s == 0 (all 0s)
                for &q in acc_s { b.x(q); }
                mcx_dirty(b, &c, z2, mcx_d);
                for &q in acc_s { b.x(q); }
            };
            b.play(&p_fine, false);
            toggle_z2(b);
            b.x(z2);
            mcx_dirty(b, &[fits, zoom, acc_s[top], z2], flag, mcx_d);
            b.x(z2);
            b.play(&p_fine, true);

            if use_4pass_b1 {
                let prec4 = (prec3 + top - 1).min(20);
                let sh4 = 257 - prec4 - g_b1;
                b.begin();
                if no_ovf {
                    super::lehmer_inv::top_prod_acc_signed_general(b, &buf, r, y, sh4, false, c0, h, &pool, mcx_d);
                    super::lehmer_inv::top_prod_acc_signed_general(b, &buf, r, q, sh4 - 1, false, c0, h, &pool, mcx_d);
                } else {
                    super::lehmer_inv::top_prod_acc_signed_general(b, &buf, r, &y_ext, sh4, false, c0, h, &pool, mcx_d);
                }
                let p_fine4 = b.end();
                let toggle_z3 = |b: &mut B| {
                    let mut c = Vec::with_capacity(w_sub + 1);
                    c.push(z2);
                    c.extend_from_slice(acc_s);
                    mcx_dirty(b, &c, zoom, mcx_d);
                    for &q in acc_s { b.x(q); }
                    mcx_dirty(b, &c, zoom, mcx_d);
                    for &q in acc_s { b.x(q); }
                };
                // Free zoom (z1) to serve as z3 pebble at full acc_s width!
                b.play(&p_coarse, false);
                toggle_zone(b);
                b.play(&p_coarse, true);

                b.play(&p_fine3, false);
                toggle_z3(b);
                b.x(zoom);
                mcx_dirty(b, &[fits, z2, acc_s[top], zoom], flag, mcx_d);
                b.x(zoom);
                b.play(&p_fine3, true);

                b.play(&p_fine4, false);
                mcx_dirty(b, &[fits, zoom, acc_s[top]], flag, mcx_d);
                b.play(&p_fine4, true);

                b.play(&p_fine3, false);
                toggle_z3(b);
                b.play(&p_fine3, true);

                b.play(&p_coarse, false);
                toggle_zone(b);
                b.play(&p_coarse, true);
            } else {
                b.play(&p_fine3, false);
                mcx_dirty(b, &[fits, z2, acc_s[top]], flag, mcx_d);
                b.play(&p_fine3, true);
            }

            b.play(&p_fine, false);
            toggle_z2(b);
            b.play(&p_fine, true);
        } else {
            b.play(&p_fine, false);
            // When zoom == 1: [r * y_ext < 2^257] iff acc_s[top] == 1!
            mcx_dirty(b, &[fits, zoom, acc_s[top]], flag, mcx_d);
            b.play(&p_fine, true);
        }

        b.play(&p_coarse, false);
        toggle_zone(b);
        b.play(&p_coarse, true);
        b.play(&y_prep, true);
    } else {
        let ovf = ovf_opt.unwrap();
        let use_dg_b1 = cap < 680 && low_lambda_mode() && dirty.len() >= w + 24;
        b.begin();
        add_unsigned(b, &y_ext, q, false, c0, h, &carries, dirty);
        b.x(ovf);
        b.and_c(step0_ok, ovf, fits);
        b.x(ovf);
        add_unsigned(b, &y_ext, q, false, c0, h, &carries, dirty);
        let prep = if use_dg_b1 {
            let g_b1 = 8usize;
            let mut buf = Vec::with_capacity(g_b1 + w);
            buf.extend_from_slice(&dirty[..g_b1]);
            buf.extend_from_slice(&acc);
            super::lehmer_inv::top_prod_acc_signed_general(b, &buf, r, &y_ext, 258 - w - g_b1, false, c0, h, &pool, &dirty[g_b1..]);
            b.end()
        } else {
            top_prod_acc_signed(b, &acc, r, &y_ext, 258 - w, false, c0, h, &pool, dirty);
            b.end_carry_pair()
        };
        b.play(&prep, false);
        b.x(acc[w - 1]);
        b.ccx(fits, acc[w - 1], flag);
        b.x(acc[w - 1]);
        b.play(&prep, true);
    }

    b.free_n(&pool);
    b.free_n(&acc);
    b.free(fits);
    if let Some(ovf) = ovf_opt { b.free(ovf); }
}

/// Before the map, update q alone. The map needs the original y as divisor.
/// Afterwards recover the old q in y via ~y + q_new + 1 when enabled.
fn b1_finish_cofactors(
    b: &mut B, y: &[QubitId], q_new: &[QubitId], enabled: QubitId,
    c0: QubitId, h: QubitId, pool: &[QubitId], dirty: &[QubitId],
) {
    for &bit in y { b.cx(enabled, bit); }
    // With equal widths cadd_fast's majority ladder accepts a carry-in
    // and restores it. No tail increment or separate negation is needed.
    b.x(c0);
    cadd_fast(b, enabled, y, q_new, y.len(), c0, h, pool, dirty);
    b.x(c0);
}

/// Prepare W = signed(L) - q + 2*y - tie. The central addition and probe
/// are both disabled if m_p=0, so this preparation can be unconditional.
fn b1_prepare_l(
    b: &mut B, l: &[QubitId], y: &[QubitId], q: &[QubitId], sign: QubitId,
    mode: TieMode, tmp: QubitId, c0: QubitId, h: QubitId,
    pool: &[QubitId], dirty: &[QubitId],
) {
    let (&negative, magnitude) = l.split_last().unwrap();
    for &bit in magnitude { b.cx(negative, bit); }
    super::frogdrop::inc_mixed(b, negative, magnitude, pool, dirty);
    // Complement for negation now and fold the missing +sign into 2*y.
    for &bit in l { b.cx(sign, bit); }
    // ~q + !tie = -q - tie, with sign extension through the tail.
    let no_tie = match mode {
        TieMode::ExactFromParity => sign,
        TieMode::ExactFromLane(ep) => ep,
        _ => { b.x(c0); c0 }
    };
    let (body, tail) = l.split_at(q.len());
    let (anc, andc) = pool.split_at(tail.len().saturating_sub(1).min(pool.len()));
    b.x(tmp);
    add_signed_tail(b, tmp, no_tie, body, q, tail, h, anc, dirty, andc);
    b.x(tmp);
    if no_tie == c0 { b.x(c0); }

    let mut twice_y = vec![c0];
    twice_y.extend_from_slice(y);
    let (body, tail) = l.split_at(twice_y.len());
    let (anc, andc) = pool.split_at(tail.len().saturating_sub(1).min(pool.len()));
    add_signed_tail(b, tmp, sign, body, &twice_y, tail, h, anc, dirty, andc);
}

#[cfg(test)]
thread_local! {
    static B2_TEST_PATH: std::cell::Cell<Option<bool>> = const { std::cell::Cell::new(None) };
}

fn use_b2(tprev: usize) -> bool {
    #[cfg(test)]
    if let Some(fast) = B2_TEST_PATH.with(|path| path.get()) { return fast; }
    // On the narrow low-lambda schedules the generic B=2 predictor
    // fails on short columns at t=55, 60 and 62. Start the dedicated
    // two-bit predictor at the first of those columns.
    tprev >= 64 || (tprev >= 55 && (670..=675).contains(&lehmer_q_cap()) && low_lambda_mode())
}

/// The complementary coefficient of y is zero for no continuation,
/// two for paths 12 and 111, and one otherwise. Delay its allocation
/// until both products have been released.
fn b2_complement(
    b: &mut B, a: &[QubitId], c: &[QubitId], parity: QubitId, dirty: &[QubitId],
) -> Vec<QubitId> {
    let cp = b.alloc_n(2);
    mcx_dirty(b, &[a[0], parity, c[0]], cp[1], dirty);
    b.cx(a[1], cp[1]);
    b.ccx(a[1], parity, cp[1]);
    b.cx(a[0], cp[0]);
    b.cx(a[1], cp[0]);
    b.cx(cp[1], cp[0]);
    cp
}

/// The accepted digits themselves suffice for the B=2 denominator trial.
/// Use two overflow bits for all three trial cofactors. After a rejection
/// their values are irrelevant because subsequent enables include ok1/ok2.
fn b2_trial(
    b: &mut B, u: &[QubitId], v: &[QubitId], y: &[QubitId], q: &[QubitId],
    step0_ok: QubitId, a: &[QubitId], c: &[QubitId], parity: QubitId,
    c0: QubitId, h: QubitId, dirty: &[QubitId],
) {
    let first = b.alloc_n(2);
    let second = b.alloc_n(2);
    let high = b.alloc_n(2);
    let ok1 = b.alloc();
    let ok2 = b.alloc();
    let pool = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, 64));
    let advance = |b: &mut B, dst: &[QubitId], src: &[QubitId], digit: &[QubitId]| {
        let acc = [dst, &high].concat();
        for (k, &bit) in digit.iter().enumerate() {
            cadd_fast(b, bit, &acc[k..], src, acc.len(), c0, h, &pool, dirty);
        }
        for &bit in &high { b.x(bit); }
    };
    b.begin();
    div_rem_fixed(b, u, v, &first, None, c0, h, &pool, dirty);
    advance(b, y, q, &first);
    // A saturated first quotient leaves u >= v. Reject it and zero.
    ge_probe_pool(b, u, v, h, None, c0, &pool, dirty);
    b.x(h);
    nz_probe(b, &first, c0, None, dirty);
    trial_mcx(b, &[step0_ok, c0, h, high[0], high[1]], ok1, &pool, dirty);
    nz_probe(b, &first, c0, None, dirty);
    b.x(h);
    ge_probe_pool(b, u, v, h, None, c0, &pool, dirty);
    for &bit in &high { b.x(bit); }

    // Once q >= 2^tprev and y >= 2^tprev, a second digit >= 3
    // necessarily overflows. Restoring division saturates at exactly 3.
    div_rem_fixed(b, v, u, &second, None, c0, h, &pool, dirty);
    advance(b, q, y, &second);
    trial_mcx(b, &[ok1, high[0], high[1]], ok2, &pool, dirty);
    for &bit in &high { b.x(bit); }

    // The only possible third step is 111. Its last digit is one
    // exactly when floor(u/2) < v. Test y+q for the final overflow.
    let acc = [y, &high].concat();
    add_unsigned(b, &acc, q, false, c0, h, &pool, dirty);
    for &bit in &high { b.x(bit); }
    ge_probe_pool(b, &u[1..], v, h, None, c0, &pool, dirty);
    b.x(h);
    trial_mcx(b, &[ok2, h, high[0], high[1]], c0, &pool, dirty);
    let rec = b.end_carry_pair();
    b.play(&rec, false);
    b.cx(step0_ok, c[0]);
    b.cx(step0_ok, parity);
    b.cx(ok1, a[0]);
    b.cx(ok1, c[0]);
    for i in 0..2 { b.ccx(ok1, first[i], c[i]); }
    b.cx(ok1, parity);
    // 11 -> (1,2), 12 -> (1,3), 21 -> (2,3).
    for &bit in &[a[0], a[1], c[1]] { b.ccx(ok2, first[1], bit); }
    b.cx(ok2, c[1]);
    b.cx(ok2, c[0]);
    b.ccx(ok2, second[1], c[0]);
    b.cx(ok2, parity);
    for &bit in &[a[0], a[1], c[0], parity] { b.cx(c0, bit); }
    b.play(&rec, true);
    b.free_n(&pool);
    b.free(ok2);
    b.free(ok1);
    b.free_n(&high);
    b.free_n(&second);
    b.free_n(&first);
}

/// Use a common binary point for r*y, 1-r*q and d*y. After Step 0,
/// 2^tprev <= q < 4*2^tprev, r*q < p, d < r and y < 2^tprev.
/// The products fit below bit 256. At Q715 and above both trial
/// divisions retain at least 32 fractional bits.
fn b2_predict(
    b: &mut B, r: &[QubitId], y: &[QubitId], q: &[QubitId],
    step0_ok: QubitId, a: &[QubitId], c: &[QubitId], parity: QubitId,
    c0: QubitId, h: QubitId, dirty: &[QubitId],
) -> Vec<QubitId> {
    let n_req = env_usize("LEHMER_B2_N", 32);
    let n_fit = lehmer_q_cap().saturating_sub(b.live as usize + 12) / 2;
    let b2_strict = env_usize("LEHMER_B2_STRICT", 0) != 0;
    let n = if b2_strict && lehmer_q_cap() >= 715 { n_req.min(n_fit).max(32) } else { n_req.min(n_fit.max(28)) };
    let v = b.alloc_n(n);
    let u = b.alloc_n(n);
    let prepare = |b: &mut B, dst: &[QubitId], src: &[QubitId], inv: bool| {
        let pool = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, 64));
        b.begin();
        top_prod_min_rows(b, dst, src, r, 256 - n, false, c0, h, &pool, dirty);
        if dst == v { for &bit in dst { b.x(bit); } }
        let rec = b.end();
        b.play(&rec, inv);
        b.free_n(&pool);
    };
    let y_base = &y[..y.len() - 2];
    prepare(b, &v, q, false);
    prepare(b, &u, y_base, false);
    let cut = q.len().saturating_sub(28);
    b2_trial(b, &u, &v, &y[cut..], &q[cut..], step0_ok, a, c, parity, c0, h, dirty);
    prepare(b, &u, y_base, true);
    b.free_n(&u);
    v
}

fn b2_clear_v(
    b: &mut B, v: &[QubitId], r: &[QubitId], q: &[QubitId],
    c0: QubitId, h: QubitId, dirty: &[QubitId],
) {
    let pool = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, 64));
    b.begin();
    top_prod_min_rows(b, v, q, r, 256 - v.len(), false, c0, h, &pool, dirty);
    for &bit in v { b.x(bit); }
    let rec = b.end();
    b.play(&rec, true);
    b.free_n(&pool);
    b.free_n(v);
}

/// A B=2 column has just seven nonempty continuation paths. When
/// U=R*Y and V=p-R*Q cannot both be retained at full precision, walk
/// the ordered breakpoints of U/V with one signed accumulator instead.
/// The top four bits cover [-5,4] in units of 2^256. The other 32 bits
/// retain the same binary point as the two-word predictor.
fn b2_thresholds(
    b: &mut B, r: &[QubitId], y: &[QubitId], q: &[QubitId], active: QubitId,
    a: &[QubitId], c: &[QubitId], parity: QubitId, c0: QubitId, h: QubitId,
    dirty: &[QubitId], payload: bool,
) -> (Vec<QubitId>, Vec<QubitId>) {
    use super::lehmer_inv::top_prod_acc_signed_general;
    let ap = b.alloc_n(if payload { 2 } else { 0 });
    let bp = b.alloc_n(ap.len());
    let acc = b.alloc_n(36);
    let sign = acc[35];
    let fits = b.alloc_n(4);
    let pool = b.alloc_n(extra_pool(b, lehmer_q_cap(), 6, 64));
    let addr = [a, c, &[parity]].concat();
    // Test the four possible final cofactors: Y+Q, Y+2Q, Y+3Q,
    // and 2Y+3Q. The comparison only needs the high prefix.
    let skip = q.len().saturating_sub(40);
    let yy = [&y[skip..], &acc[..3]].concat();
    let qq = [&q[skip..], &acc[3..6]].concat();
    let mut work = pool.clone();
    work.extend_from_slice(&acc[6..]);
    b.begin();
    let add = |b: &mut B, dst: &[QubitId], src: &[QubitId], sub| {
        add_unsigned(b, dst, src, sub, c0, h, &work, dirty);
    };
    let fit = |b: &mut B, value: &[QubitId], i: usize| {
        b.cx(active, fits[i]);
        nz_probe(b, &value[value.len()-3..], fits[i], Some(active), dirty);
    };
    add(b, &yy, &qq, false);
    fit(b, &yy, 0);
    add(b, &qq, &yy, false);
    fit(b, &qq, 1);
    add(b, &yy, &qq, false);
    fit(b, &yy, 3);
    add(b, &yy, &qq, true);
    add(b, &qq, &yy, true);
    add(b, &yy, &qq, false);
    add(b, &yy, &qq, false);
    fit(b, &yy, 2);
    for _ in 0..3 { add(b, &yy, &qq, true); }
    let cofactor_tests = b.end_carry_pair();
    b.play(&cofactor_tests, false);

    // Each move adds du*U - dv*V. The scale factors are signed powers
    // of two. Reverse the moves after reading the individual signs.
    let move_by = |b: &mut B, du: i32, dv: i32| {
        b.begin();
        for (factor, src) in [(du, y), (dv, q)] {
            if factor == 0 { continue; }
            let mag = factor.unsigned_abs();
            debug_assert!(mag.is_power_of_two());
            top_prod_acc_signed_general(b, &acc, src, r, 224 - mag.trailing_zeros() as usize,
                                        factor < 0, c0, h, &pool, dirty);
        }
        if dv != 0 {
            add_const_u64(b, &acc[32..], dv.unsigned_abs() as u64, None, dv > 0, dirty);
        }
        let rec = b.end();
        b.play(&rec, false);
        rec
    };
    // Path codes pack (a,c,parity) in little-endian order. A rational
    // boundary toggles the difference of the paths on its two sides.
    const EMPTY: usize = 20;
    const P1: usize = 5;
    const P2: usize = 9;
    const P3: usize = 13;
    const P11: usize = 25;
    const P12: usize = 29;
    const P21: usize = 30;
    const P111: usize = 14;
    let change = |b: &mut B, mask: usize, fit: usize| {
        b.x(sign);
        for (k, &bit) in addr.iter().enumerate() {
            if mask >> k & 1 != 0 { b.ccx(sign, fits[fit], bit); }
        }
        b.x(sign);
    };
    b.cx(active, c[0]);
    b.cx(active, parity);
    // For the boundary k/j, j*U >= k*V iff R*(j*Y+k*Q) >= k*p.
    // Walk adjacent fractions by adding one cofactor to the other.
    // Each product starts at zero, so its unused high bits can carry
    // scratch during the signed rows. The largest cofactor is 3Y+5Q,
    // below 2^(ti+3). On an enabled path R*Y and R*Q are both below p.
    let high = b.alloc_n(6);
    let left = [&y[skip..], &high[..3]].concat();
    let right = [&q[skip..], &high[3..]].concat();
    let test = |b: &mut B, src: &[QubitId], k: u64, changes: &[(usize,usize)]| {
        b.begin();
        top_prod_acc_signed(b, &acc, src, r, 224 - skip, false, c0, h, &pool, dirty);
        add_const_u64(b, &acc[32..], k, None, true, dirty);
        let prod = b.end_carry_pair();
        b.play(&prod, false);
        for &(mask, fit) in changes { change(b, mask, fit); }
        b.play(&prod, true);
    };
    let advance = |b: &mut B, x: &[QubitId], z: &[QubitId], reverse| {
        add_unsigned(b, x, z, reverse, c0, h, &work, dirty);
    };
    advance(b, &left, &right, false); // Y+Q
    test(b, &left, 1, &[(EMPTY ^ P1, 0)]);
    advance(b, &right, &left, false); // Y+2Q
    test(b, &right, 2, &[(EMPTY ^ P1, 0), (P1 ^ P11 ^ EMPTY ^ P2, 1)]);
    advance(b, &left, &right, false); // 2Y+3Q
    test(b, &left, 3, &[(P1 ^ P12, 3), (P1 ^ P11, 1), (P11 ^ P111, 3)]);
    advance(b, &left, &right, false); // 3Y+5Q
    test(b, &left, 5, &[(P11 ^ P111, 3)]);
    advance(b, &left, &right, true);
    advance(b, &left, &right, true);
    advance(b, &right, &left, false); // 2Y+3Q
    advance(b, &right, &left, false); // 3Y+4Q
    test(b, &right, 4, &[(P1 ^ P12, 3)]);
    for _ in 0..3 { advance(b, &right, &left, true); }
    advance(b, &left, &right, false); // Y+2Q
    advance(b, &right, &left, false); // Y+3Q
    test(b, &right, 3, &[(EMPTY ^ P2, 1), (P2 ^ P21 ^ EMPTY ^ P3, 2)]);
    advance(b, &right, &left, false); // 2Y+5Q
    test(b, &right, 5, &[(P2 ^ P21, 2)]);
    for _ in 0..2 { advance(b, &right, &left, true); }
    advance(b, &left, &right, false);
    advance(b, &left, &right, false); // Y+4Q
    test(b, &left, 4, &[(EMPTY ^ P3, 2)]);
    for _ in 0..4 { advance(b, &left, &right, true); }
    b.free_n(&high);
    b.play(&cofactor_tests, true);

    if payload {
        // Starting at D=d*Y, cross the successive payload thresholds
        // e1*V + e2*(U-q1*V) + e3*(2V-U) for the selected path.
        let emit = |b: &mut B, path: usize, mask: usize| {
            let mut lits: Vec<_> = addr.iter().enumerate()
                .map(|(k, &wire)| (wire, path >> k & 1 == 0)).collect();
            lits.push((sign, true));
            for (i, &bit) in ap.iter().chain(&bp).enumerate() {
                if mask >> i & 1 != 0 {
                    super::mask::mc_xor(b, &lits, bit, &pool, dirty);
                }
            }
        };
        let scratch = [r, &dirty[r.len()..]].concat();
        b.begin();
        top_prod_acc_signed(b, &acc, y, &dirty[..r.len()], 224, false, c0, h, &pool, &scratch);
        let data = b.end_carry_pair();
        b.play(&data, false);
        let mut moves = vec![move_by(b, 0, 1)]; // V
        for p in [P1,P2,P3] { emit(b, p, 1); }
        for p in [P11,P12,P21] { emit(b, p, 4); }
        emit(b, P111, 3);
        moves.push(move_by(b, 0, 1)); // 2V
        for p in [P2,P3] { emit(b, p, 3); }
        emit(b, P21, 12);
        moves.push(move_by(b, 0, 1)); // 3V
        emit(b, P3, 1);
        moves.push(move_by(b, 1, 0)); // 3V-U
        emit(b, P111, 1);
        moves.push(move_by(b, 0, -1)); // 2V-U
        emit(b, P111, 1);
        moves.push(move_by(b, -2, -4)); // U-2V
        emit(b, P21, 1);
        moves.push(move_by(b, 0, 1)); // U-V
        for p in [P11,P12] { emit(b, p, 1); }
        emit(b, P21, 3);
        emit(b, P111, 4);
        moves.push(move_by(b, -1, -1)); // 2U-2V
        emit(b, P12, 3);
        for rec in moves.iter().rev() { b.play(rec, true); }
        b.play(&data, true);
    }
    b.free_n(&pool);
    b.free_n(&fits);
    b.free_n(&acc);
    (ap,bp)
}

/// Keep just V after the denominator trial. Fold U into V as a signed
/// product to obtain U - q1*V, then reconstruct V - (U - V) only for
/// 111. This replaces the third full product and the replay matrix.
fn h_col_pl_b2(
    b: &mut B, r: &[QubitId], y_base: &[QubitId], q: &[QubitId],
    d: &[QubitId], p: &[QubitId], step0_ok: QubitId,
    a: &[QubitId], c: &[QubitId], parity: QubitId, c0: QubitId, h: QubitId,
) -> (Vec<QubitId>, Vec<QubitId>) {
    use super::lehmer_inv::top_prod_acc_signed_general;
    let pad = b.alloc_n(2);
    let y = [y_base, &pad].concat();
    let b2_need = if env_usize("LEHMER_B2_STRICT", 0) != 0 && lehmer_q_cap() >= 715 { 72 } else { 64 };
    if b.live as usize + b2_need > lehmer_q_cap() {
        let result = b2_thresholds(b, r, &y, q, step0_ok, a, c, parity, c0, h, p, true);
        b.free_n(&pad);
        return result;
    }
    let v = b2_predict(b, r, &y, q, step0_ok, a, c, parity, c0, h, p);
    b.free_n(&pad);
    let n = v.len();
    let dw = b.alloc_n(n);
    let ap = b.alloc_n(2);
    let bp = b.alloc_n(2);
    let work = b.alloc_n(5);
    let flag = b.alloc();
    let pool = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, 64));
    let dirty = p;
    let d_dirty = [&p[r.len()..], r].concat();
    let (x, rest) = work.split_at(2);
    let (z, last) = rest.split_at(2);
    let twice = |b: &mut B| b.ccx(a[1], parity, flag); // 21
    let has2 = |b: &mut B| { b.ccx(a[0], parity, flag); b.cx(a[1], flag); };
    let has3 = |b: &mut B| { b.cx(a[1], flag); twice(b); };
    let div_pool = [last, &pool].concat();
    b.begin();
    top_prod_min_rows(b, &dw, y_base, d, 256 - n, false, c0, h, &pool, &d_dirty);
    nz_probe(b, a, flag, None, dirty);
    div_rem_fixed(b, &dw, &v, x, Some(flag), c0, h, &div_pool, dirty);
    nz_probe(b, a, flag, None, dirty);
    // A second accepted digit after 2 implies 2*V <= U < 1.
    twice(b);
    for i in (1..n).rev() { cswap_bit(b, flag, v[i], v[i-1]); }
    twice(b);
    for &bit in &v { b.x(bit); }
    add_const_u64(b, &v, 1, None, false, dirty);
    top_prod_acc_signed_general(b, &v, y_base, r, 256 - n, false, c0, h, &pool, dirty);
    has2(b);
    div_rem_fixed(b, &dw, &v, z, Some(flag), c0, h, &div_pool, dirty);
    // (x,z) starts at (e1,e2). The second digit contributes q2*e1.
    trial_mcx(b, &[a[0], parity, c[0]], flag, &pool, dirty); // q2 = 1
    cadd_fast(b, flag, z, x, 2, c0, h, &pool, dirty);
    trial_mcx(b, &[a[0], parity, c[0]], flag, &pool, dirty);
    mcx_dirty(b, &[a[0], parity, c[0], x[0]], z[1], dirty); // q2 = 2
    cswap_regs(b, flag, x, z);
    has2(b);

    for &bit in &v { b.x(bit); }
    top_prod_acc_signed_general(b, &v, q, r, 256 - n, true, c0, h, &pool, dirty);
    has3(b);
    ge_probe_pool(b, &dw, &v, last[0], Some(flag), c0, &pool, dirty);
    cadd_fast(b, flag, z, x, 2, c0, h, &pool, dirty);
    b.ccx(last[0], z[0], z[1]);
    b.cx(last[0], z[0]);
    cswap_regs(b, flag, x, z);
    let rec = b.end_carry_pair();
    b.play(&rec, false);
    for i in 0..2 { b.cx(x[i], ap[i]); b.cx(z[i], bp[i]); }
    b.play(&rec, true);
    b.free_n(&pool);
    b.free(flag);
    b.free_n(&work);
    b.free_n(&dw);
    b2_clear_v(b, &v, r, q, c0, h, p);
    (ap, bp)
}

fn h_col_inv_b2(
    b: &mut B, r: &[QubitId], y: &[QubitId], q: &[QubitId], step0_ok: QubitId,
    a: &[QubitId], c: &[QubitId], parity: QubitId,
    c0: QubitId, h: QubitId, dirty: &[QubitId],
) -> Vec<QubitId> {
    let b2_need = if env_usize("LEHMER_B2_STRICT", 0) != 0 && lehmer_q_cap() >= 715 { 72 } else { 64 };
    if b.live as usize + b2_need > lehmer_q_cap() {
        b2_thresholds(b, r, y, q, step0_ok, a, c, parity, c0, h, dirty, false);
        return b2_complement(b, a, c, parity, dirty);
    }
    let v = b2_predict(b, r, y, q, step0_ok, a, c, parity, c0, h, dirty);
    b2_clear_v(b, &v, r, q, c0, h, dirty);
    b2_complement(b, a, c, parity, dirty)
}

/// For a short continuation the two denominators and the parity including
/// step zero identify every accepted digit. The two finite continued
/// fraction expansions of the same ratio have opposite parities.
struct ShortPath {
    digits: [usize; 6],
    cp: usize,
}

fn short_paths(width: usize) -> Vec<ShortPath> {
    fn extend(
        table: &mut [ShortPath], width: usize, a: usize, c: usize,
        ap: usize, cp: usize, mut digits: [usize; 6], depth: usize,
    ) {
        let key = a | (c << width) | (((depth + 1) & 1) << (2 * width));
        debug_assert_eq!(table[key].cp, 0);
        table[key] = ShortPath { digits, cp };
        for digit in 1..=((1 << width) - 1 - a) / c {
            digits[depth] = digit;
            extend(table, width, c, a + digit * c, cp, ap + digit * cp, digits, depth + 1);
        }
    }
    assert!((3..=4).contains(&width));
    let mut rows: Vec<_> = (0..1 << (2 * width + 1))
        .map(|_| ShortPath { digits: [0; 6], cp: 0 }).collect();
    extend(&mut rows, width, 0, 1, 1, 0, [0; 6], 0);
    rows
}

/// XOR one column of the path table. Only visit nonempty subtrees and
/// return every partial conjunction before touching the product scratch.
fn short_lookup(
    b: &mut B, addr: &[QubitId], values: &[usize], out: &[QubitId],
    gate: Option<QubitId>, scratch: &[QubitId],
) {
    let Some(&value) = values.iter().find(|&&v| v != usize::MAX) else { return; };
    if values.iter().all(|&v| v == value || v == usize::MAX) {
        for (i, &bit) in out.iter().enumerate() {
            if (value >> i) & 1 != 0 {
                if let Some(g) = gate { b.cx(g, bit); } else { b.x(bit); }
            }
        }
        return;
    }
    // Impossible addresses can agree with either branch. For example,
    // a and c are coprime on every active path.
    let (&bit, rest) = addr.split_last().unwrap();
    let (lo, hi) = values.split_at(values.len() / 2);
    if lo.iter().zip(hi).all(|(&x, &y)| x == y || x == usize::MAX || y == usize::MAX) {
        let merged: Vec<_> = lo.iter().zip(hi).map(|(&x, &y)| x.min(y)).collect();
        short_lookup(b, rest, &merged, out, gate, scratch);
        return;
    }
    for (negate, entries) in [(true, lo), (false, hi)] {
        if entries.iter().all(|&v| v == 0 || v == usize::MAX) { continue; }
        if negate { b.x(bit); }
        if let Some(g) = gate {
            if rest.is_empty() {
                for (i, &dst) in out.iter().enumerate() {
                    if entries[0] >> i & 1 != 0 { b.ccx(g, bit, dst); }
                }
            } else {
                b.and_c(g, bit, scratch[0]);
                short_lookup(b, rest, entries, out, Some(scratch[0]), &scratch[1..]);
                b.and_u(g, bit, scratch[0]);
            }
        } else {
            short_lookup(b, rest, entries, out, Some(bit), scratch);
        }
        if negate { b.x(bit); }
    }
}

/// For the larger payload blocks the normalized three-product path
/// still wins when there is space for it but not for the full replay.
/// Account for the extra parity wire through the t=20 waypoint.
fn compact_column(width: usize, tprev: usize, payload: bool) -> bool {
    if tprev == 0 { return false; }
    if width >= 7 { return !payload; }
    if !(3..=6).contains(&width) { return false; }
    if !payload || width <= 4 { return true; }
    let room = lehmer_q_cap().saturating_sub(tprev + usize::from(tprev + width <= 20));
    match width {
        5 => room < 690 || room >= 702,
        6 => room < 719 || room >= 750,
        _ => unreachable!(),
    }
}

/// Read the continuation from c/cp. Its two finite continued fractions
/// differ only at the end, where k can be written as k-1,1. With s
/// digits already consumed, parity includes step zero and selects the
/// longer expansion exactly when it equals (s+3) mod 2. Keep the zero
/// denominator frozen once the last digit has been read.
fn continuation_digits(
    b: &mut B, c: &[QubitId], cp: &[QubitId], parity: QubitId,
    tape: &[Vec<QubitId>], run: QubitId, split: QubitId,
    c0: QubitId, h: QubitId, pool: &[QubitId], dirty: &[QubitId],
) {
    // Both adder flags are idle before and after each digit. The same
    // bank serves the split test, the unit correction and the run probe.
    let work = [pool, &[c0, h]].concat();
    for (s, q) in tape.iter().enumerate() {
        let last = |b: &mut B| {
            if s % 2 == 1 { b.x(parity); }
            for &bit in &cp[1..] { b.x(bit); }
            trial_mcx(b, &[cp, &[parity]].concat(), split, &work, dirty);
            for &bit in &cp[1..] { b.x(bit); }
            if s % 2 == 1 { b.x(parity); }
        };
        if s + 1 < tape.len() {
            last(b);
            b.begin();
            super::frogdrop::inc_mixed(b, split, c, &work, dirty);
            let inc = b.end();
            b.play(&inc, true);
        }
        nz_probe_pool(b, cp, run, None, &work, dirty);
        div_rem_fixed(b, c, cp, q, Some(run), c0, h, pool, dirty);
        if s + 1 < tape.len() {
            super::frogdrop::inc_mixed(b, split, c, &work, dirty);
            last(b);
        }
        cswap_regs(b, run, c, cp);
        nz_probe_pool(b, q, run, None, &work, dirty);
    }
}

/// Keep two products at a common binary point. During the payload pass
/// the divisor for digit s is r[j+s+1]*t[j]. The Euclid determinant gives
/// r[j]*t[j+s+1] = integer*p + (-1)^(s+1)*r[j+s+1]*t[j].
/// Thus the fractional part of one product (complemented on even s)
/// reconstructs that divisor without a third live product.
///
/// Unnormalized `short_predict` precision gate (Centurion t1t 0e1befe, generalized to B=3..=6):
/// `256 - n` products lose ~B..2B bits of leading zeros vs normalized Lehmer, so require
/// `n >= 28 + 2*B` (34/36/38/40/42 for B=3..7) at every cap >= 715.
fn short_precision(live: usize, width: usize, payload: bool) -> (usize, bool) {
    let cap = lehmer_q_cap();
    // The six-bit payload can amplify the rounding error of the last
    // remainder. Preserve its four extra bits even at the lowest caps.
    // Centurion t1m 16-salt (144,384-shot) per-cap audit of short_precision:
    // - Q=719..=720: BASE=22, PAD=25 saves -781k @ 719 (lam 4.38 vs 4.44) & -835k @ 720 (lam 3.38)
    // - Q=704..=718 & 721..=764: BASE=22, PAD=26 saves -452k @ 704, -495k @ 718, -362k @ 764 (all FREE)
    // - Q>=765 and Q=690..=703: keep 28 untouched (Q=800 had +0.94+-0.63 marginal lambda).
    let base_default = if (704..=764).contains(&cap) { 22 } else { 28 };
    let base_val = env_usize("LEHMER_SHORT_BASE", base_default);
    let base_n = if cap >= 690 { base_val + 2 * width }
        else if cap < 680 && low_lambda_mode() { if payload && width == 6 { 38 } else { 26 + 2 * width } }
        else if payload && width == 6 { 38 } else { 22 + 2 * width };
    let pad_default = if (719..=720).contains(&cap) { 25 } else if (704..=764).contains(&cap) { 26 } else { 28 };
    let pad_req = env_usize("LEHMER_SHORT_PAD", pad_default);
    let target_n = pad_req + 2 * width;
    let n_req = match width {
        3 => env_usize("LEHMER_SHORT_N3", target_n),
        4 => env_usize("LEHMER_SHORT_N4", target_n),
        5 => env_usize("LEHMER_SHORT_N5", target_n),
        6 => env_usize("LEHMER_SHORT_N6", target_n),
        _ => target_n,
    };
    let default_min = if cap >= 690 { target_n } else { base_n };
    let n_min = match width {
        3 => env_usize("LEHMER_SHORT_MIN3", default_min),
        4 => env_usize("LEHMER_SHORT_MIN4", default_min),
        5 => env_usize("LEHMER_SHORT_MIN5", default_min),
        6 => env_usize("LEHMER_SHORT_MIN6", default_min),
        _ => default_min,
    };
    let steps = m_lim_for_b(width);
    let history = super::lehmer_inv::history_width(width, steps);
    let trial = 4 * width + steps + 2;
    let scratch = if !payload {
        // The inverse can defer the complementary row until U,V are free.
        trial
    } else if width >= 5 {
        // After decoding, c and cp serve as the two payload accumulators.
        (trial + 3 * width).max(5 * width + 2 * history + 2)
    } else {
        trial.max(5 * width + history + 2)
    };
    let fit = cap.saturating_sub(live + scratch) / 2;
    (n_req.min(fit).max(base_n), fit >= n_min.max(base_n))
}

fn short_predict_fits(live: usize, width: usize, payload: bool) -> bool {
    if env_usize("LEHMER_SHORT_OFF", 0) != 0 { return false; }
    short_precision(live + if payload { width } else { 0 }, width, payload).1
}

fn short_predict(
    b: &mut B, r: &[QubitId], y: &[QubitId], q: &[QubitId], payload: bool,
    step0_ok: QubitId, a: &[QubitId], c: &[QubitId], parity: QubitId,
    c0: QubitId, h: QubitId, dirty: &[QubitId],
) -> (Vec<QubitId>, Vec<QubitId>, Vec<QubitId>) {
    let width = a.len();
    let m = m_lim_for_b(width);
    // The caller has already checked the budget, including the y pad.
    // Direct unit tests may intentionally exercise an over-budget column.
    let n = short_precision(b.live as usize, width, payload).0;
    b.col_sig.1.extend([33, n as u64]);
    // Large tables grow as 4^B. Read their quotient digits by division
    // instead, using the complementary coefficient from the trial.
    let arithmetic = width >= 5;
    let table = if arithmetic { vec![] } else { short_paths(width) };
    let addr = [a, c, &[parity]].concat();
    let lookup = |which: Option<usize>| -> Vec<_> {
        table.iter().enumerate().map(|(key, row)| {
            if row.cp == 0 && key != 0 && key != (1 << width) + (1 << (2 * width)) {
                return usize::MAX;
            }
            which.map_or(row.cp, |s| row.digits[s])
        }).collect()
    };
    let th_guard = env_usize("LEHMER_TH_GUARD", if lehmer_w9_3reg() { 19 } else { 24 });
    let cut = q.len().saturating_sub((th_guard + width).max(th_guard + 4));
    let product = |b: &mut B, dst: &[QubitId], src: &[QubitId], neg: bool, pool: &[QubitId]| {
        top_prod_min_rows(b, dst, src, r, 256 - n, false, c0, h, pool, dirty);
        if neg { for &bit in dst { b.x(bit); } }
    };
    let prepare = |b: &mut B, dst: &[QubitId], src: &[QubitId], neg: bool, inv: bool, extra_p: &[QubitId]| {
        let pool = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, 128));
        let full = [pool.as_slice(), extra_p].concat();
        b.begin();
        product(b, dst, src, neg, &full);
        let rec = b.end();
        b.play(&rec, inv);
        b.free_n(&pool);
    };
    let clean_out = [a, c, &[parity]].concat();
    let v = b.alloc_n(n);
    prepare(b, &v, q, true, false, &clean_out);
    let u = b.alloc_n(n);
    let y_base = &y[..y.len() - width];
    prepare(b, &u, y_base, false, false, &clean_out);
    // Reserve output, trial, payload, and variable-width digit history.
    // Both products retain their original binary point in all three modes.
    let other: usize = (2..m).map(|s| fib_e_bits(width, s)).sum();
    let joint_peak = b.live as usize + n + 8 * width + 2 + m + other;
    // A tight arithmetic block is cheaper with the inline complementary
    // row and separate replay than with a scarce-carry joint division.
    let margin = if arithmetic { width + 2 } else { 0 };
    let joint = payload && joint_peak + margin <= lehmer_q_cap();
    let inline = arithmetic && if joint {
        joint_peak + 3 * width <= lehmer_q_cap()
    } else {
        payload || b.live as usize + 7 * width + m + 2 <= lehmer_q_cap()
    };
    let mut cp = b.alloc_n(if inline { width } else { 0 });
    if !joint {
        predict_trial_common(b, &u, &v, &y[cut..], &q[cut..], step0_ok, m,
                             a, c, &cp, parity, c0, h, &[], dirty, None, lehmer_local_tape_enabled());
    }
    let reserve = if arithmetic { 4 * width + 2 * other + 1 } else { 5 * width + other + 1 };
    let keep_u = joint || (payload && b.live as usize + reserve + n + width + 2 <= lehmer_q_cap());
    if !keep_u { prepare(b, &u, y_base, false, true, &[]); }
    let extra = b.alloc_n(if keep_u { n } else { 0 });
    let dw = if keep_u { &extra } else { &u };
    let ap = b.alloc_n(if payload { width } else { 0 });
    let bp = b.alloc_n(ap.len());
    if joint {
        let safe_dirty = [r, &dirty[r.len()..]].concat();
        let pool_dw = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, 128));
        b.begin();
        top_prod_min_rows(
            b, dw, y_base, &dirty[..r.len()], 256 - n, false, c0, h, &pool_dw, &safe_dirty,
        );
        let prod_dw = b.end_carry_pair();
        b.play(&prod_dw, false);
        b.free_n(&pool_dw);
        predict_trial_common(
            b, &u, &v, &y[cut..], &q[cut..], step0_ok, m, a, c, &cp, parity,
            c0, h, &[], dirty, Some((dw, &ap, &bp)), lehmer_local_tape_enabled(),
        );
        let pool_dw2 = b.alloc_n(pool_dw.len());
        assert_eq!(pool_dw2, pool_dw);
        b.play(&prod_dw, true);
        b.free_n(&pool_dw2);
    } else if payload {
        // For a nonempty continuation gcd(c,cp)=1. The decoder ends
        // at (1,0) even for the alternate expansion, and the empty
        // path already holds (step0_ok,0). Reuse the two cleared words
        // during payload playback and restore them with its inverse.
        let x = if arithmetic { c.to_vec() } else { b.alloc_n(width) };
        let z = if arithmetic { cp.clone() } else { b.alloc_n(width) };
        let digits = b.alloc_n(if arithmetic { 0 } else { width });
        let tape: Vec<_> = (0..if arithmetic { m } else { 0 })
            .map(|s| b.alloc_n(fib_e_bits(width, s))).collect();
        let run = b.alloc();
        let hist: Vec<_> = (2..m).map(|s| b.alloc_n(fib_e_bits(width, s))).collect();
        let pool = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, 128).max(1));

        let safe_dirty = [r, &dirty[r.len()..]].concat();
        // The high cofactor update keeps eight more low bits than the
        // product reads, to cover carries amplified by the short matrix.
        let skip = q.len().saturating_sub(n + width + 8);
        let (y_hi, q_hi) = (&y[skip..], &q[skip..]);
        b.begin();
        if arithmetic {
            let mut decode_pool = pool.clone();
            for reg in &hist[1..] { decode_pool.extend_from_slice(reg); }
            continuation_digits(b, c, &cp, parity, &tape, run, hist[0][0], c0, h, &decode_pool, dirty);
            b.cx(step0_ok, c[0]);
        }
        top_prod_min_rows(b, dw, y_base, &dirty[..r.len()], 256 - n, false, c0, h, &pool, &safe_dirty);
        for s in 0..m {
            let (dst, src) = if s % 2 == 0 { (y_hi, q_hi) } else { (q_hi, y_hi) };
            let eb = fib_e_bits(width, s);
            let digits = if arithmetic { &tape[s] } else { &digits };
            // Later digit slots and the adder flags are idle during lookup.
            let mut scratch = pool.clone();
            scratch.extend_from_slice(&[c0, h, run]);
            scratch.extend_from_slice(&digits[eb..]);
            for reg in hist.iter().skip((s + 1).saturating_sub(2)) {
                scratch.extend_from_slice(reg);
            }
            b.begin();
            if !arithmetic {
                let values = lookup(Some(s));
                short_lookup(b, &addr, &values, &digits[..eb], None, &scratch);
            }
            super::lehmer_inv::nz_probe_pool_fresh(b, &digits[..eb], run, None, &pool, dirty);
            let decode = b.end();
            b.play(&decode, false);
            let e = if s < 2 { &z[..eb] } else { &hist[s-2] };
            let mut work = pool.clone();
            work.extend_from_slice(&digits[eb..]);
            for reg in hist.iter().skip((s + 1).saturating_sub(2)) {
                work.extend_from_slice(reg);
            }
            let (numerator, divisor) = if keep_u && s % 2 != 0 { (&v, &u) } else { (&u, &v) };
            let sd = fib_drop(s);
            let eq_len = if dw.len() > sd + 2 { dw.len() - sd } else { dw.len() };
            if s + 1 == m && eb == 1 {
                super::lehmer_inv::ge_probe_pool_fresh(b, &dw[..eq_len], &divisor[..eq_len], e[0], Some(run), c0, &work, dirty);
            } else {
                super::lehmer_inv::fresh_division(b, &dw[..eq_len], &divisor[..eq_len], e, run, c0, h, &work, dirty);
            }
            if s != 0 {
                short_mac(b, &z, &x, &digits[..eb], false, c0, h, &work, dirty);
            }
            if s >= 2 { add_unsigned(b, &z, &hist[s-2], false, c0, h, &work, dirty); }
            cswap_regs(b, run, &x, &z);
            if keep_u && s + 1 < m {
                short_mac(b, &numerator[..eq_len], &divisor[..eq_len], &digits[..eb], true, c0, h, &work, dirty);
                b.play(&decode, true);
            } else if s + 1 < m {
                // For a live path, t' - t = prev + (digit - 1)*t.
                // Digit zero ends the path, so no later divisor is read.
                if eb > 1 {
                    add_const_u64(b, &digits[..eb], 1, None, true, dirty);
                    short_mac(b, dst, src, &digits[..eb], false, c0, h, &work, dirty);
                    add_const_u64(b, &digits[..eb], 1, None, false, dirty);
                }
                b.play(&decode, true);
                if !arithmetic { work.extend_from_slice(&digits[..eb]); }
                work.push(run);
                // For successive cofactors t,t', the two ideal divisors
                // sum to +/-r*(t'-t) modulo p. Complement the old word
                // and accumulate one signed difference product. This
                // retains the same binary point with one rounding per step.
                for &bit in &v { b.x(bit); }
                super::lehmer_inv::top_prod_acc_signed_general(
                    b, &v, dst, r, 256 - n - skip, s % 2 != 0, c0, h, &work, dirty,
                );
                add_unsigned(b, dst, src, false, c0, h, &work, dirty);
            }
        }
        let replay = b.end_carry_pair();
        b.play(&replay, false);
        for i in 0..width { b.cx(x[i], ap[i]); b.cx(z[i], bp[i]); }
        b.play(&replay, true);
        b.free_n(&pool);
        for reg in hist.iter().rev() { b.free_n(reg); }
        b.free(run);
        for q in tape.iter().rev() { b.free_n(q); }
        b.free_n(&digits);
        if !arithmetic {
            b.free_n(&z);
            b.free_n(&x);
        }
    }
    b.free_n(&extra);
    if keep_u { prepare(b, &u, y_base, false, true, &[]); }
    b.free_n(&u);
    prepare(b, &v, q, true, true, &[]);
    if !arithmetic {
        cp = b.alloc_n(width);
        let values = lookup(None);
        short_lookup(b, &addr, &values, &cp, None, &v);
    }
    b.free_n(&v);
    if arithmetic && !inline {
        cp = b.alloc_n(width);
        let cp_pool = b.alloc_n(extra_pool(b, lehmer_q_cap(), 8 * width + m + 7, 32));
        b.cx(step0_ok, parity);
        super::lehmer_inv::uncompute_ac_from_bd(
            b, &[], &cp, a, c, parity, step0_ok, m, c0, h, &cp_pool, dirty,
        );
        b.cx(step0_ok, parity);
        b.free_n(&cp_pool);
    }
    (ap, bp, cp)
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
    assert!(p_reg.len() == 258 || p_reg.len() == 259);
    let l_top = p_reg.len() - 2;
    let l_gap = p_reg.len() - 257; // 2 for 259-Q, 1 for 258-Q
    let (tprev, ti, b_step, w, q0_bits, m_lim, emax, tail) =
        (cs.tprev, cs.ti, cs.b_step, cs.w, cs.q0_bits, cs.m_lim, cs.emax, cs.tail);
    let a_len = 256 - tprev;
    let r_sl: Vec<QubitId> = ring[0..a_len].to_vec();
    let y_base: Vec<QubitId> = (0..tprev).map(|k| ring[255 - k]).collect();
    let q_sl: Vec<QubitId> = q_reg[0..ti].to_vec();
    let d_base: &[QubitId] = &p_reg[0..a_len];
    let l_sign = p_reg[p_reg.len() - 1];

    let mut c0 = b.alloc();
    let mut h = b.alloc();
    let mut step0_ok = b.alloc();

    // dirty_l: disjoint from l_work, l_sign, y_sl, q_sl, pool, c0, h (uses r_sl + d_base -> >= 256 wires!)
    let mut dirty_l: Vec<QubitId> = Vec::with_capacity(2 * a_len);
    dirty_l.extend_from_slice(&r_sl);
    dirty_l.extend_from_slice(d_base);

    let t0 = b.tof;
    // Allocate y_ovf BEFORE Step 1.0 at tprev == 0 (since t_1 = 1 lands in y_ovf[0]!);
    // for B > l_gap, only l_pad_lo (b_step - l_gap Q) can be non-zero after S1.0; l_pad_hi (l_gap Q) returns |0> -> free before S1.1!
    let mut y_ovf = if tprev == 0 { b.alloc_n(b_step) } else { vec![] };
    let l_pad_lo = if b_step > l_gap { b.alloc_n(b_step - l_gap) } else { vec![] };
    let mut l_pad: Vec<QubitId> = vec![];

    // --- Stage 1.0: Step 0 on (r, t) + Step 0 (k = j) on (d, L) ---
    // Centurion t1t 90,240-shot audit: cap early w0 <= w0_max (default 26) & lift late w0 -> w0_max whenever Q allows!
    let w0_max = lehmer_w0_max();
    let w0_floor = if tprev >= 126 { 20usize } else if tprev >= 123 { 21usize } else if tprev >= 121 { 22usize } else if tprev >= 118 { 23usize } else if tprev >= 111 { 24usize } else { w0_max };
    let extra_s0 = if b_step > l_gap { l_gap } else { 0usize };
    let w0 = (lehmer_q_cap().saturating_sub(b.live as usize + q0_bits + extra_s0 + 13) / 2).max(w0_floor).min(w0_max);
    {
        let l_pad_hi_s0 = if b_step > l_gap { b.alloc_n(l_gap) } else { vec![] };
        let mut l_pad_s0 = Vec::with_capacity(if b_step > l_gap { b_step } else { 0 });
        if b_step > l_gap {
            l_pad_s0.extend_from_slice(&l_pad_lo);
            l_pad_s0.extend_from_slice(&l_pad_hi_s0);
        }
        step0_predict_and_advance_pl_ex(
            b, &r_sl, &y_base,
            if tprev == 0 { Some(&y_ovf) } else { None },
            &q_sl, p_reg,
            if b_step > l_gap { Some(&l_pad_s0) } else { None },
            tprev, ti, w0, q0_bits, &mut step0_ok, sign_lane, tie_mode, &mut c0, &mut h, true, &dirty_l,
        );
        b.free_n(&l_pad_hi_s0);
    }
    let t1 = b.tof; let p1 = b.peak;

    // === ULTRA-LEAN B == 1 FAST PATH (ZERO Lehmer loop, ZERO Stage 5 reverse Euclid!) ===
    if b_step == 1 {
        assert!(tprev >= 1, "B=1 fast path requires tprev >= 1 (t_1 = 1 already has bit 0 set)");
        let cap = lehmer_q_cap();
        let ulow = cap < 680;
        let defer_y_ovf = cap < 661 || (cap == 661 && tprev >= 122);
        let tb1_0 = b.tof;
        // The top L bit is zero until the L update. At the width floor
        // the map's constant wire is already back at zero at that point.
        let loan = !ulow && cap < 685;
        if !loan && !ulow { l_pad = b.alloc_n(1); }
        let mut l_work: Vec<QubitId> = Vec::with_capacity(ti + l_gap);
        for k in 0..(tprev + l_gap) { l_work.push(p_reg[l_top - k]); }
        if !ulow { l_work.extend_from_slice(&l_pad); }
        if tprev >= 1 && !defer_y_ovf { y_ovf = b.alloc_n(1); }
        let mut y_sl: Vec<QubitId> = Vec::with_capacity(ti);
        y_sl.extend_from_slice(&y_base);
        if !defer_y_ovf { y_sl.extend_from_slice(&y_ovf); }
        let mut dirty_d: Vec<QubitId> = Vec::with_capacity(2 * ti + tprev + b_step + 3);
        dirty_d.extend_from_slice(&y_base);
        if !defer_y_ovf { dirty_d.extend_from_slice(&y_ovf); }
        dirty_d.extend_from_slice(&q_sl);
        dirty_d.extend_from_slice(&p_reg[a_len..]);
        if !ulow { dirty_d.extend_from_slice(&l_pad); }
        let free_step0_b1 = cap < 660;
        if free_step0_b1 {
            // In B == 1, q_sl[tprev] == step0_ok identically throughout b1_step_flag and e_bit (-1 Q free!)
            b.cx(q_sl[tprev], step0_ok);
            b.free(step0_ok);
        }
        let s0_b1 = if free_step0_b1 { q_sl[tprev] } else { step0_ok };
        let m_p = b.alloc();
        if defer_y_ovf {
            // Wave 7/8 (cap < 664): free h during b1_step_flag (-1 Q) & release y_ovf immediately after!
            // On 258-Q p_reg (l_gap == 1), do NOT borrow p_reg[a_len] (258-Q already freed +1 Q directly!).
            b.free(h);
            let z2_b = if l_gap >= 2 { Some(p_reg[a_len]) } else { None };
            if (b.live as usize + 14) > cap {
                b1_step_flag_ex(b, &r_sl, &y_base, &q_sl, s0_b1, m_p, z2_b, c0, c0, p_reg);
            } else {
                let y_tmp = b.alloc();
                let mut y_b1 = Vec::with_capacity(ti);
                y_b1.extend_from_slice(&y_base);
                y_b1.push(y_tmp);
                b1_step_flag_ex(b, &r_sl, &y_b1, &q_sl, s0_b1, m_p, z2_b, c0, c0, p_reg);
                b.free(y_tmp);
            }
            h = b.alloc();
        } else {
            b1_step_flag(b, &r_sl, &y_sl, &q_sl, s0_b1, m_p, c0, h, p_reg);
        }
        let tb1_mp = b.tof;

        // 2. Compute e_bit = m_p & [d_j * t_j + r_j * t_{j+1} >= p] (Corollary 1c: exact 1-bit payload criterion without r_{j+1}!)
        let toggle_ebit = |b: &mut B, e_bit: QubitId, h_ref: &mut QubitId| {
            if defer_y_ovf { b.free(*h_ref); }
            let h_e = if defer_y_ovf { c0 } else { *h_ref };
            let y_e: &[QubitId] = if defer_y_ovf { &y_base } else { &y_sl };
            let we_floor = if cap <= 653 { 4usize } else if !ulow { 27usize } else if cap >= 675 { 20usize } else if cap >= 670 { 16usize } else if cap >= 665 { 12usize } else if cap <= 655 { 6usize } else { 7usize };
            let w_e = extra_pool(b, cap, 1, 28).max(we_floor);
            let u_ext = b.alloc_n(w_e + 1); // u_ext[w_e] is overflow bit >= 2^{256}
            let p_e = b.alloc_n(extra_pool(b, cap, 0, 128));
            if (652..=653).contains(&cap) && defer_y_ovf && w_e < 8 {
                // m_p implies the high q bit is set. Unlike the two-pass
                // comparator, this keeps resolving ambiguous prefixes.
                let top = q_sl[tprev];
                b.x(top);
                let work = [&u_ext[..], &[c0, top]].concat();
                let (guard, rest) = p_reg[a_len..].split_at(12);
                zoom_ge(b, &[m_p], e_bit, &work, 0, rest, |b, acc, prec| {
                    let full = [guard, acc].concat();
                    let shift = 256 - prec - guard.len();
                    super::lehmer_inv::top_prod_acc_zero_anc(b, &full, y_e, d_base, shift, rest);
                    super::lehmer_inv::top_prod_acc_zero_anc(b, &full, &r_sl, &q_sl[..tprev], shift, rest);
                    add_zero_c0(b, &full, &r_sl[shift-tprev..], false, rest);
                });
                b.x(top);
            } else if ((cap < 670 && w_e < 16) || (cap < 680 && low_lambda_mode() && w_e < 17)) && p_reg.len() >= a_len + 28 {
                // Wave 6/7/9/11 ultra-low-Q dirty-guarded 2/3/4-Pass Zoom-In for e_bit (12..24 bits exact down to Q=655!)
                let use_3pass_e = cap < 665 && w_e <= 10 && w_e >= 6;
                let w = if use_3pass_e { w_e - 2 } else { w_e - 1 };
                let acc = &u_ext[..w + 1];
                let zoom = u_ext[w_e];
                let g_e = if use_3pass_e { 12usize } else { 8usize };
                let d_guard = &p_reg[a_len..a_len + g_e];
                let p_tail = &p_reg[a_len + g_e..];
                let mut dirty_e1: Vec<QubitId> = Vec::with_capacity(ti + p_tail.len() + 2);
                dirty_e1.extend_from_slice(&q_sl);
                dirty_e1.extend_from_slice(p_tail);
                let mut dirty_e2: Vec<QubitId> = Vec::with_capacity(a_len + p_tail.len() + 2);
                dirty_e2.extend_from_slice(d_base);
                dirty_e2.extend_from_slice(p_tail);
                let mut buf = Vec::with_capacity(g_e + w + 1);
                buf.extend_from_slice(d_guard);
                buf.extend_from_slice(acc);
                let prec_cap_e = if cap < 680 && low_lambda_mode() { 24usize } else { 22usize };
                let prec_fine = if use_3pass_e { (2 * w - 2).min(prec_cap_e) } else { (2 * w - 3).min(prec_cap_e) };

                b.begin();
                super::lehmer_inv::top_prod_acc_signed_general(b, &buf, y_e, d_base, 256 - w - g_e, false, c0, h_e, &p_e, &dirty_e1);
                super::lehmer_inv::top_prod_acc_signed_general(b, &buf, &r_sl, &q_sl, 256 - w - g_e, false, c0, h_e, &p_e, &dirty_e2);
                let e_coarse = b.end();

                b.begin();
                super::lehmer_inv::top_prod_acc_signed_general(b, &buf, y_e, d_base, 256 - prec_fine - g_e, false, c0, h_e, &p_e, &dirty_e1);
                super::lehmer_inv::top_prod_acc_signed_general(b, &buf, &r_sl, &q_sl, 256 - prec_fine - g_e, false, c0, h_e, &p_e, &dirty_e2);
                let e_fine = b.end();

                let toggle_zone = |b: &mut B| {
                    b.x(acc[w]);
                    mcx_dirty(b, &acc[1..=w], zoom, p_tail);
                    b.x(acc[w]);
                    for &q in &acc[1..w] { b.x(q); }
                    mcx_dirty(b, &acc[1..=w], zoom, p_tail);
                    for &q in &acc[1..w] { b.x(q); }
                };

                b.play(&e_coarse, false);
                toggle_zone(b);
                b.x(zoom);
                mcx_dirty(b, &[m_p, acc[w], zoom], e_bit, p_tail);
                b.x(zoom);
                b.play(&e_coarse, true);

                if use_3pass_e {
                    let z2 = u_ext[w_e - 1];
                    let use_4pass_e = (w == 4 || w == 5) && cap <= 656;
                    let prec3 = (prec_fine + w - 1).min(22);
                    b.begin();
                    super::lehmer_inv::top_prod_acc_signed_general(b, &buf, y_e, d_base, 256 - prec3 - g_e, false, c0, h_e, &p_e, &dirty_e1);
                    super::lehmer_inv::top_prod_acc_signed_general(b, &buf, &r_sl, &q_sl, 256 - prec3 - g_e, false, c0, h_e, &p_e, &dirty_e2);
                    let e_fine3 = b.end();
                    let toggle_z2 = |b: &mut B| {
                        let mut c = Vec::with_capacity(w + 2);
                        c.push(zoom);
                        c.extend_from_slice(acc);
                        mcx_dirty(b, &c, z2, p_tail);
                        for &q in acc { b.x(q); }
                        mcx_dirty(b, &c, z2, p_tail);
                        for &q in acc { b.x(q); }
                    };
                    b.play(&e_fine, false);
                    toggle_z2(b);
                    b.x(acc[w]);
                    b.x(z2);
                    mcx_dirty(b, &[m_p, zoom, acc[w], z2], e_bit, p_tail);
                    b.x(z2);
                    b.x(acc[w]);
                    b.play(&e_fine, true);

                    if use_4pass_e {
                        // Full-width pebble-reuse 4-pass zoom: uncompute zoom (z1) to reuse as z3 at full acc width!
                        // w=4 -> prec4=12 bits, w=5 -> prec4=16 bits!
                        let prec4 = (prec3 + w - 1).min(22);
                        b.begin();
                        super::lehmer_inv::top_prod_acc_signed_general(b, &buf, y_e, d_base, 256 - prec4 - g_e, false, c0, h_e, &p_e, &dirty_e1);
                        super::lehmer_inv::top_prod_acc_signed_general(b, &buf, &r_sl, &q_sl, 256 - prec4 - g_e, false, c0, h_e, &p_e, &dirty_e2);
                        let e_fine4 = b.end();
                        let toggle_z3 = |b: &mut B| {
                            let mut c = Vec::with_capacity(w + 2);
                            c.push(z2);
                            c.extend_from_slice(acc);
                            mcx_dirty(b, &c, zoom, p_tail);
                            for &q in acc { b.x(q); }
                            mcx_dirty(b, &c, zoom, p_tail);
                            for &q in acc { b.x(q); }
                        };
                        b.play(&e_coarse, false);
                        toggle_zone(b);
                        b.play(&e_coarse, true);

                        b.play(&e_fine3, false);
                        toggle_z3(b);
                        b.x(acc[w]);
                        b.x(zoom);
                        mcx_dirty(b, &[m_p, z2, acc[w], zoom], e_bit, p_tail);
                        b.x(zoom);
                        b.x(acc[w]);
                        b.play(&e_fine3, true);

                        b.play(&e_fine4, false);
                        b.x(acc[w]);
                        mcx_dirty(b, &[m_p, zoom, acc[w]], e_bit, p_tail);
                        b.x(acc[w]);
                        b.play(&e_fine4, true);

                        b.play(&e_fine3, false);
                        toggle_z3(b);
                        b.play(&e_fine3, true);

                        b.play(&e_coarse, false);
                        toggle_zone(b);
                        b.play(&e_coarse, true);
                    } else {
                        b.play(&e_fine3, false);
                        b.x(acc[w]);
                        mcx_dirty(b, &[m_p, z2, acc[w]], e_bit, p_tail);
                        b.x(acc[w]);
                        b.play(&e_fine3, true);
                    }

                    b.play(&e_fine, false);
                    toggle_z2(b);
                    b.play(&e_fine, true);
                } else {
                    b.play(&e_fine, false);
                    // When zoom == 1: [S >= 2^256] iff acc[w] == 0!
                    b.x(acc[w]);
                    mcx_dirty(b, &[m_p, zoom, acc[w]], e_bit, p_tail);
                    b.x(acc[w]);
                    b.play(&e_fine, true);
                }

                b.play(&e_coarse, false);
                toggle_zone(b);
                b.play(&e_coarse, true);
            } else if cap < 680 && low_lambda_mode() && p_reg.len() >= a_len + 28 {
                let g_e = 8usize;
                let d_guard = &p_reg[a_len..a_len + g_e];
                let p_tail = &p_reg[a_len + g_e..];
                let mut dirty_e1: Vec<QubitId> = Vec::with_capacity(ti + p_tail.len() + 2);
                dirty_e1.extend_from_slice(&q_sl);
                dirty_e1.extend_from_slice(p_tail);
                let mut dirty_e2: Vec<QubitId> = Vec::with_capacity(a_len + p_tail.len() + 2);
                dirty_e2.extend_from_slice(d_base);
                dirty_e2.extend_from_slice(p_tail);
                let mut buf = Vec::with_capacity(g_e + w_e + 1);
                buf.extend_from_slice(d_guard);
                buf.extend_from_slice(&u_ext);

                b.begin();
                super::lehmer_inv::top_prod_acc_signed_general(b, &buf, y_e, d_base, 256 - w_e - g_e, false, c0, h_e, &p_e, &dirty_e1);
                super::lehmer_inv::top_prod_acc_signed_general(b, &buf, &r_sl, &q_sl, 256 - w_e - g_e, false, c0, h_e, &p_e, &dirty_e2);
                let e_rec = b.end();

                b.play(&e_rec, false);
                b.ccx(m_p, u_ext[w_e], e_bit);
                b.play(&e_rec, true);
            } else {
                let mut dirty_e1: Vec<QubitId> = Vec::with_capacity(ti + tprev + 10);
                dirty_e1.extend_from_slice(&q_sl);
                dirty_e1.extend_from_slice(&p_reg[a_len..]);
                if !ulow { dirty_e1.extend_from_slice(&l_pad); }
                let mut dirty_e2: Vec<QubitId> = Vec::with_capacity(a_len + tprev + 10);
                dirty_e2.extend_from_slice(d_base);
                dirty_e2.extend_from_slice(&p_reg[a_len..]);
                if !ulow { dirty_e2.extend_from_slice(&l_pad); }

                b.begin();
                top_prod_acc_signed(b, &u_ext, y_e, d_base, 256 - w_e, false, c0, h_e, &p_e, &dirty_e1);
                super::lehmer_inv::top_prod_acc_signed_general(b, &u_ext, &r_sl, &q_sl, 256 - w_e, false, c0, h_e, &p_e, &dirty_e2);
                let e_rec = if h_e == c0 { b.end() } else { b.end_carry_pair() };

                b.play(&e_rec, false);
                b.ccx(m_p, u_ext[w_e], e_bit);
                b.play(&e_rec, true);
            }

            b.free_n(&p_e);
            b.free_n(&u_ext);
            if defer_y_ovf { *h_ref = b.alloc(); }
        };
        let e_bit = b.alloc();
        toggle_ebit(b, e_bit, &mut h);
        let tb1_e = b.tof;

        // Wave 9 Zero-step0_ok (-1 Q FREE in B=1 map_cp!): q_sl[tprev] == step0_ok identically through map_cp and after!
        let free_step0_map = defer_y_ovf && tprev >= 3;
        let step0_ok_owned = if free_step0_map {
            if !free_step0_b1 {
                b.cx(q_sl[tprev], step0_ok);
                b.free(step0_ok);
            }
            None
        } else if free_step0_b1 {
            let s0 = b.alloc();
            b.cx(q_sl[tprev], s0);
            Some(s0)
        } else {
            Some(step0_ok)
        };
        let act_s0 = step0_ok_owned.unwrap_or(q_sl[tprev]);

        // Surgical map_cp_zero_ez trigger (cap <= 658): ONLY fire when map_cp_bounded + free_step0_map + free_h_map
        // cannot fit the required z_pad (v2<=10 at t=122..123, v2<=7 at t=125..127 -> 0..4 cols instead of 14!)
        let pl_need_zpad = if tprev == 124 {
            14usize
        } else if tprev == 118 && cap <= 655 {
            13usize
        } else if tprev == 122 {
            if cap == 657 { 10usize } else { 11usize }
        } else if tprev == 123 {
            11usize
        } else if tprev == 125 && cap == 657 {
            9usize
        } else if tprev >= 126 && cap == 657 {
            8usize
        } else {
            10usize
        };
        let pl_ez_need = if pl_need_zpad <= 8 { 3usize } else { 4usize };
        let use_zero_ez_pl = free_step0_map && cap <= 658 && ((b.live as usize - 1 + pl_ez_need + pl_need_zpad) > cap || (cap <= 653 && tprev >= 117));
        let emax_min = if defer_y_ovf { 5usize } else if !ulow { 20usize } else if cap >= 665 { 8usize } else { 5usize };
        let (emax_sel, ez_w, free_h_map) = if use_zero_ez_pl {
            let need_emax = pl_need_zpad;
            let free_h_ze = (b.live as usize + 1 + need_emax) > cap;
            (emax.max(need_emax), 1usize, free_h_ze)
        } else if defer_y_ovf {
            let emax_head = cap.saturating_sub(b.live as usize);
            let free_h = true;
            let h_avail = emax_head + 1;
            let ezw = if emax.min(h_avail.saturating_sub(4)) >= 9 {
                4usize
            } else if emax.min(h_avail.saturating_sub(3)) <= 8 {
                3usize
            } else {
                4usize
            };
            (emax, ezw, free_h)
        } else if ulow {
            // Zero tmp during map_cp_bounded when ulow (tmp_map = c0, g_and = m_p -> +1 Q for z_pad at 0 T!)
            let head = cap.saturating_sub(b.live as usize);
            let e5 = emax.min(head.saturating_sub(5));
            if e5 > 15 {
                (e5, 5usize, false)
            } else {
                let e4 = emax.min(15).min(head.saturating_sub(4));
                if e4 >= 8 {
                    (e4, 4usize, false)
                } else {
                    (emax.min(7).min(head.saturating_sub(3)).max(emax_min.min(7)), 3usize, false)
                }
            }
        } else {
            (emax, 5usize, false)
        };
        let tmp_opt = if ulow { None } else { Some(b.alloc()) };
        // Wave 5 ultra-low-Q (cap < 680): ZERO `one` (c=&[]) and ZERO `g_and` (g_and=m_p -> -2 Q!)
        let g_and_opt = if ulow { None } else { Some(b.alloc()) };
        let one_opt = if ulow { None } else { Some(b.alloc()) };

        // Wave 11 Zero-e_bit Theorem (-1 Q EXACT inside B=1 map_cp_zero_ez for cap <= 654, tprev >= 124!):
        let zero_ebit_map = use_zero_ez_pl && defer_y_ovf && free_step0_map && cap <= 654 && tprev >= 124;

        // 3a. Pre-subtract e_bit * r_j from d_ext (before freeing h / e_bit for map_cp_bounded!)
        if zero_ebit_map {
            let p_pre = b.alloc_n(extra_pool(b, cap, 0, 128));
            csub_fast(b, e_bit, d_base, &r_sl, a_len, c0, h, &p_pre, &dirty_d);
            b.free_n(&p_pre);
            // Self-uncompute e_bit -> |0> and free it (-1 Q to z_pad!)
            toggle_ebit(b, e_bit, &mut h);
            b.free(e_bit);
            let p_pre2 = b.alloc_n(extra_pool(b, cap, 0, 128));
            cadd_fast(b, m_p, &q_sl, &y_base, ti, c0, h, &p_pre2, p_reg);
            b.free_n(&p_pre2);
            if free_h_map { b.free(h); }
        } else if free_h_map {
            let p_pre = b.alloc_n(extra_pool(b, cap, 0, 128));
            csub_fast(b, e_bit, d_base, &r_sl, a_len, c0, h, &p_pre, &dirty_d);
            cadd_fast(b, m_p, &q_sl, &y_base, ti, c0, h, &p_pre, p_reg);
            b.free_n(&p_pre);
            b.free(h);
        }

        let ez = b.alloc_n(ez_w);
        let emax_cap_w = if use_zero_ez_pl { 15usize } else { (1usize << ez_w) - 1 };
        // z_pad needs v2 + 1 bits for signed_product_rows, or exact v2 bits for zero-ez unsigned map_cp!
        let zpad_cap_w = if use_zero_ez_pl { 15usize } else if defer_y_ovf && ez_w == 3 { 8usize } else { emax_cap_w };
        let emax_alloc = if ulow && !defer_y_ovf {
            emax_sel
        } else {
            emax_sel.min(zpad_cap_w).min(cap.saturating_sub(b.live as usize).max(emax_min))
        };
        let borrow_p_z = l_gap >= 2 && defer_y_ovf && emax_alloc < emax_sel.min(emax_cap_w);
        let emax_eff = (emax_alloc + usize::from(borrow_p_z)).min(emax_cap_w);
        let z_pad = b.alloc_n(emax_alloc);
        // No later operation allocates another live wire before this pool is
        // released.  Spend the last cap slot on a reusable carry lane.
        let full_pool = b.alloc_n(extra_pool(b, cap, 0, 512));
        let mut z_ext = Vec::with_capacity(a_len + emax_eff);
        z_ext.extend_from_slice(&r_sl);
        z_ext.extend_from_slice(&z_pad);
        if borrow_p_z { z_ext.push(p_reg[a_len]); }
        let mut map_dirty: Vec<QubitId> = if borrow_p_z {
            p_reg.iter().copied().filter(|&q| q != p_reg[a_len]).collect()
        } else {
            p_reg.to_vec()
        };
        if map_dirty.len() < z_ext.len() + 2 && q_reg.len() > ti {
            map_dirty.extend_from_slice(&q_reg[ti..]);
        }
        // z_pad (emax_alloc Q) is |0> outside map_cp_bounded -> lend it to pool for d_ext and L updates!
        let mut pool_with_z = full_pool.clone();
        pool_with_z.extend_from_slice(&z_pad);

        if !free_h_map && !zero_ebit_map {
            // 3a. Pre-subtract e_bit * r_j from d_ext (Corollary 1b: d_j - e*r_{j+1} = d_j - e*r_j + e*r_{j+2}!)
            csub_fast(b, e_bit, d_base, &r_sl, a_len, c0, h, &pool_with_z, &dirty_d);
        }
        let tb1_pre = b.tof;

        // 3b. Keep y_sl = t_j through the map. Only q_sl advances before it.
        let y_map: &[QubitId] = if defer_y_ovf { &y_base } else { &y_sl };
        if !free_h_map && !zero_ebit_map {
            cadd_fast(b, m_p, &q_sl, y_map, ti, c0, h, &pool_with_z, p_reg);
        }
        if let Some(one) = one_opt { b.x(one); }
        b.x(m_p); // m_par = !m_p (1 if m==1 -> r_{j+1}, 0 if m==2 -> r_{j+2})!
        let map_pool = if ulow { full_pool.clone() } else { [&full_pool[..], &l_pad].concat() };
        let h_map = if free_h_map { c0 } else { h };
        let tmp_map = tmp_opt.unwrap_or(c0);
        if (652..=653).contains(&cap) && use_zero_ez_pl && emax_eff < 14 {
            map_cp_chart(b, &z_ext, &q_sl, y_map, Some((act_s0, m_p)),
                         (emax_eff+4).min(15), c0, ez[0], &map_dirty);
        } else if use_zero_ez_pl {
            map_cp_zero_ez(
                b, &z_ext, &q_sl, y_map,
                ZeroEzAct::Single { act: act_s0, m_par: m_p },
                emax_eff, tail, ez[0], c0, h_map, &map_pool, &map_dirty,
            );
        } else if let (Some(one), Some(g_and)) = (one_opt, g_and_opt) {
            map_cp_bounded(b, &z_ext, &q_sl, y_map, tprev, &[one], m_p, act_s0, emax_eff, tail, &ez, tmp_map, g_and, c0, h_map, &map_pool, &map_dirty);
        } else {
            // Since m_p == 1 => step0_ok == 1, (!m_par) => act, so passing g_and = m_p avoids allocating g_and (-1 Q)!
            map_cp_bounded(b, &z_ext, &q_sl, y_map, tprev, &[], m_p, act_s0, emax_eff, tail, &ez, tmp_map, m_p, c0, h_map, &map_pool, &map_dirty);
        }
        b.x(m_p);
        if let Some(one) = one_opt { b.x(one); }
        let (tmp, e_bit) = if defer_y_ovf {
            b.free_n(&full_pool);
            b.free_n(&z_pad);
            b.free_n(&ez);
            if free_h_map { h = b.alloc(); }
            let e_bit_loc = if zero_ebit_map {
                let eb = b.alloc();
                let p_eb = b.alloc_n(extra_pool(b, cap, 0, 128));
                // Exact post-map recovery: e_bit = m_p & [~d_tmp < r_{j+2}]!
                b.cx(m_p, eb);
                for &q in d_base { b.x(q); }
                ge_probe_pool(b, d_base, &r_sl, eb, Some(m_p), c0, &p_eb, &dirty_d);
                for &q in d_base { b.x(q); }
                b.free_n(&p_eb);
                eb
            } else {
                e_bit
            };
            let tmp_loc = tmp_opt.unwrap_or_else(|| b.alloc());
            y_ovf = b.alloc_n(1);
            y_sl.extend_from_slice(&y_ovf);
            let p_post = b.alloc_n(extra_pool(b, cap, 0, 128));
            b1_finish_cofactors(b, &y_sl, &q_sl, m_p, c0, h, &p_post, p_reg);
            cadd_fast(b, e_bit_loc, d_base, &r_sl, a_len, c0, h, &p_post, &dirty_d);
            b.free_n(&p_post);
            (tmp_loc, e_bit_loc)
        } else {
            b1_finish_cofactors(b, &y_sl, &q_sl, m_p, c0, h, &pool_with_z, p_reg);
            if loan { l_work.push(one_opt.unwrap()); }
            // 3c. Post-add e_bit * r_{j+2} modulo 2^a_len -> exact d_{j+1}.
            cadd_fast(b, e_bit, d_base, &r_sl, a_len, c0, h, &pool_with_z, &dirty_d);
            (tmp_opt.unwrap_or(c0), e_bit)
        };
        let tb1_map = tb1_pre;
        let tb1_post = b.tof;

        // Update sign_lane ^= step0_ok (so sign_lane holds parity for step k = j + 1!)
        b.cx(act_s0, sign_lane);
        if let TieMode::ExactFromLane(ep) = tie_mode { b.cx(act_s0, ep); }

        let tmp = if ulow {
            if !defer_y_ovf {
                b.free_n(&full_pool);
                b.free_n(&z_pad);
                b.free_n(&ez);
            }
            l_pad = b.alloc_n(1);
            l_work.extend_from_slice(&l_pad);
            if defer_y_ovf { tmp } else { b.alloc() }
        } else {
            tmp
        };

        // 4. Exact 1-bit L update & e_bit erasure (when m_p == 1: y_sl = t_{j+1}, q_sl = t_{j+2} = t_{j+1} + t_j,
        //    so -t_j + t_{j+1} = 2*y_sl - q_sl, and L += s_{j+1} * e_bit * y_sl!)
        {
            let g_s4_owned = if ulow { Some(b.alloc()) } else { None };
            let g_s4 = g_and_opt.or(g_s4_owned).unwrap();
            let p_s4_owned = if ulow { b.alloc_n(extra_pool(b, cap, 0, 256)) } else { vec![] };
            let p_s4: &[QubitId] = if ulow { &p_s4_owned } else { &pool_with_z };
            let lw = l_work.len();
            let mut l_ext: Vec<QubitId> = Vec::with_capacity(lw + 1);
            l_ext.extend_from_slice(&l_work);
            l_ext.push(l_sign);

            b.begin();
            b1_prepare_l(b, &l_ext, &y_sl, &q_sl, sign_lane, tie_mode, tmp, c0, h, p_s4, &dirty_l);
            let w1_prep = b.end();

            b.play(&w1_prep, false);
            cadd_fast(b, e_bit, &l_ext[..lw], &y_sl, lw, c0, h, p_s4, &dirty_l);
            // Uncompute e_bit = m_p & !l_ext[msb] & [l_ext[..lw] >= y_sl]!
            b.x(l_ext[lw]);
            b.and_c(m_p, l_ext[lw], g_s4);
            ge_probe_pool(b, &l_ext[..lw], &y_sl, e_bit, Some(g_s4), c0, p_s4, &dirty_l);
            b.and_u(m_p, l_ext[lw], g_s4);
            b.x(l_ext[lw]);
            b.play(&w1_prep, true);
            b.free_n(&p_s4_owned);
            if let Some(g) = g_s4_owned { b.free(g); }
        }
        let tb1_l = b.tof;

        // Final parity update
        b.cx(m_p, sign_lane);
        if let TieMode::ExactFromLane(ep) = tie_mode { b.cx(m_p, ep); }
        if let Some(ep) = extra_par {
            b.cx(act_s0, ep);
            b.cx(m_p, ep);
        }

        if !ulow {
            b.free_n(&full_pool);
            b.free_n(&z_pad);
            b.free(one_opt.unwrap());
            b.free(g_and_opt.unwrap());
            b.free(tmp);
            b.free_n(&ez);
        } else {
            b.free(tmp);
        }
        b.free(e_bit);

        // 5. ZERO-HISTORY UNCOMPUTE IN 2 CNOTs!
        b.cx(y_sl[tprev], m_p);
        b.free(m_p);
        if let Some(s0) = step0_ok_owned {
            b.cx(q_sl[tprev], s0);
            b.free(s0);
        }

        if std::env::var("LEHMER_PROF").is_ok() {
            eprintln!(
                "    [PL B=1 PROF tprev={}->{}] S1.0={} | mp={} e={} dpre={} map={} dpost={} L={} tail={} | TOTAL={}T(pk={})",
                tprev,
                ti,
                t1 - t0,
                tb1_mp - tb1_0,
                tb1_e - tb1_mp,
                tb1_pre - tb1_e,
                tb1_map - tb1_pre,
                tb1_post - tb1_map,
                tb1_l - tb1_post,
                b.tof - tb1_l,
                b.tof - t0,
                b.peak
            );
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
    let (a_pl_col, b_pl_col, cp) = if b_step == 2 && m_lim == 3 && use_b2(tprev) && env_usize("LEHMER_B2_OFF", 0) == 0 {
        let (ap, bp) = h_col_pl_b2(b, &r_sl, &y_base, &q_sl, d_base, p_reg, step0_ok,
                                  &a_col, &c_col, m_par_col, c0, h);
        (ap, bp, b2_complement(b, &a_col, &c_col, m_par_col, p_reg))
    } else if compact_column(b_step, tprev, true) && m_lim == m_lim_for_b(b_step)
        && short_predict_fits(b.live as usize, b_step, true)
    {
        let pad = b.alloc_n(b_step);
        let y = [&y_base[..], &pad].concat();
        let result = short_predict(b, &r_sl, &y, &q_sl, true, step0_ok, &a_col, &c_col,
                                   m_par_col, c0, h, p_reg);
        b.free_n(&pad);
        result
    } else {
        let cp = b.alloc_n(b_step);
        let (ap, bp) = substep11_predict_only_pl(
            b, &r_sl, &y_base, if tprev == 0 { Some(&y_ovf) } else { None },
            &q_sl, d_base, p_reg, tprev, ti, b_step, w, m_lim, step0_ok,
            &a_col, &c_col, &cp, m_par_col, c0, h, &[],
        );
        (ap, bp, cp)
    };
    let t2 = b.tof; let p2 = b.peak;

    // Allocate l_pad (for B <= l_gap) or l_pad_hi (for B > l_gap), AND y_ovf (for tprev >= 1) AFTER S1.1 Pass 2 peak!
    if b_step <= l_gap {
        l_pad = b.alloc_n(b_step);
    } else {
        let l_pad_hi = b.alloc_n(l_gap);
        l_pad.extend_from_slice(&l_pad_lo);
        l_pad.extend_from_slice(&l_pad_hi);
    }
    let mut l_work: Vec<QubitId> = Vec::with_capacity(ti + l_gap);
    for k in 0..(tprev + l_gap) { l_work.push(p_reg[l_top - k]); }
    l_work.extend_from_slice(&l_pad);
    if tprev >= 1 {
        y_ovf = b.alloc_n(b_step);
    }
    let mut y_sl: Vec<QubitId> = Vec::with_capacity(ti);
    y_sl.extend_from_slice(&y_base);
    y_sl.extend_from_slice(&y_ovf);
    // Keep y_ovf_idle (|0> until cofactor_numerator) and l_pad_hi (|0> until L update)
    // disjoint from dirty_d so they can be lent as clean carries in S2-4!
    let y_ovf_idle = &y_sl[tprev.max(1)..];
    let l_pad_hi = &l_pad[l_pad.len() - l_gap..];
    let mut dirty_d: Vec<QubitId> = Vec::with_capacity(2 * ti + tprev + b_step + 3);
    dirty_d.extend_from_slice(&y_sl[..tprev.max(1)]);
    dirty_d.extend_from_slice(&q_sl);
    dirty_d.extend_from_slice(&p_reg[a_len..]);
    dirty_d.extend_from_slice(&l_pad[..l_pad.len() - 2]);

    // --- Stage 2-4 (FUSED Step B1 -> S2A -> B2 -> S2B + Payload d, L updates!) ---
    {
        let d_extra = if dirty_d.len() < q0_bits + 4 { b.alloc_n(q0_bits + 4 - dirty_d.len()) } else { vec![] };
        let mut dirty_d_s2 = dirty_d.clone();
        dirty_d_s2.extend_from_slice(&d_extra);
        let dirty_d = &dirty_d_s2;

        let ez = b.alloc_n(5);
        let tmp = b.alloc();
        let g_and = b.alloc();
        let y_pad = b.alloc_n(b_step);
        let z_pad = b.alloc_n(emax);
        // c*d_j and the final c*d_jp fit in a_len+B. The intervening
        // subtraction and addition only need this same modulus.
        let d_pad = b.alloc_n(b_step);
        // Zero k_reg reserve: k_reg borrows directly from z_pad (guaranteed |0> outside map_cp_fast_g)!
        // The pad is also available to the cofactor and payload products.
        let full_pool = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, 512));
        let mut pool_with_z = full_pool.clone();
        pool_with_z.extend_from_slice(&z_pad);
        let mut y_ext = Vec::with_capacity(ti + b_step);
        y_ext.extend_from_slice(&y_sl);
        y_ext.extend_from_slice(&y_pad);
        let mut z_ext = Vec::with_capacity(a_len + emax);
        z_ext.extend_from_slice(&r_sl);
        z_ext.extend_from_slice(&z_pad);
        let mut d_ext = Vec::with_capacity(a_len + b_step);
        d_ext.extend_from_slice(d_base);
        d_ext.extend_from_slice(&d_pad);

        let mut map_dirty: Vec<QubitId> = p_reg.to_vec();
        if map_dirty.len() < z_ext.len() + 2 && q_reg.len() > ti {
            map_dirty.extend_from_slice(&q_reg[ti..]);
        }
        let mut d_mul_dirty: Vec<QubitId> = dirty_d.clone();
        d_mul_dirty.extend_from_slice(&r_sl);

        // q' = cp*y + c*q. The payload simultaneously becomes c*d.
        let q_pre_pool = [&pool_with_z[..], y_ovf_idle, l_pad_hi].concat();
        scale_cofactors(b, &q_sl, &c_col, step0_ok, false, &ez, tmp, g_and, c0, h,
                        &q_pre_pool, p_reg, Some((&d_ext, &y_pad, &d_mul_dirty)));
        let mac_pool = [&pool_with_z[..], &ez, &[tmp, g_and], &y_pad, y_ovf_idle, l_pad_hi].concat();
        short_mac(b, &q_sl, &y_sl[..tprev.max(1)], &cp, false, c0, h, &mac_pool, p_reg);
        b.cx(m_par_col, sign_lane);
        if let Some(ep) = extra_par { b.cx(m_par_col, ep); }
        if let TieMode::ExactFromLane(ep) = tie_mode { b.cx(m_par_col, ep); }

        // === THEOREM 1: SINGLE-map_cp PAYLOAD TRANSPORT ===
        // c_col * d_{jp} = c_col * d_j - A_col * r_j + (A_col * a_col - B_col * c_col) * r_{jp} (exact mod 2^{a_len + b_step}!)
        short_mac(b, &d_ext, &r_sl, &a_pl_col, true, c0, h, &mac_pool, dirty_d);

        // y_pad is still zero while the map uses the original t_j.
        // d_extra was borrowed as dirty scratch only. The last two
        // L pad bits are fresh until the update following the map.
        let map_pool = [&full_pool[..], &y_pad, &d_extra, l_pad_hi].concat();
        super::lehmer_inv::map_matrix_column(b, &z_ext, &q_sl, &y_sl, tprev, &c_col,
            m_par_col, step0_ok, emax, tail, &ez, tmp, g_and, c0, h, &map_pool, &map_dirty, true);

        // 3. Post-transform d_ext <- (d_ext + (A_col * a_col - B_col * c_col) * r_{jp}) / c_col = d_{jp}!
        //    z_pad is clean again. A short pad (e.g. B=8, emax=16) needs a pool suffix.
        {
            // With (a,c) <- (c,a+q*c), (A,B) <- (B+q*A+e,A),
            // K=A*a-B*c becomes e*c-K. Starting at zero, 0<=e<=q
            // inductively gives -a <= K <= c. One sign bit suffices.
            let kw = b_step;
            let k_need = kw + 1;
            let split = full_pool.len().checked_sub(k_need.saturating_sub(z_pad.len()))
                .expect("insufficient clean wires for the transport coefficient");
            let (available, borrowed) = full_pool.split_at(split);
            let mut k_reg = z_pad[..k_need.min(z_pad.len())].to_vec();
            k_reg.extend_from_slice(borrowed);
            let mut k_pool = available.to_vec();
            k_pool.extend_from_slice(&z_pad[k_need.min(z_pad.len())..]);
            k_pool.extend_from_slice(&y_pad);
            k_pool.extend_from_slice(&ez);
            k_pool.extend([tmp, g_and]);
            k_pool.extend_from_slice(y_ovf_idle);
            k_pool.extend_from_slice(l_pad_hi);
            let k_sgn = k_reg[kw];
            b.begin();
            short_mac(b, &k_reg, &a_pl_col, &a_col, false, c0, h, &k_pool, dirty_d);
            short_mac(b, &k_reg, &b_pl_col, &c_col, true, c0, h, &k_pool, dirty_d);
            neg_with_pool(b, &k_reg[..kw], k_sgn, &k_pool, &dirty_d);
            let k_rec = b.end_carry_pair();

            b.play(&k_rec, false);
            for &q in &d_ext { b.cx(k_sgn, q); }
            short_mac(b, &d_ext, &r_sl, &k_reg[..kw], false, c0, h, &k_pool, dirty_d);
            for &q in &d_ext { b.cx(k_sgn, q); }
            b.play(&k_rec, true);
        }

        let y_pool = [&pool_with_z[..], &ez, &[tmp, g_and], l_pad_hi, &d_extra].concat();
        super::lehmer_inv::cofactor_numerator_bounded(b, &y_ext, tprev.max(1), &q_sl, &a_col, m_par_col, step0_ok, c0, h, &y_pool, &map_dirty);
        let y_div_pool = [&pool_with_z[..], l_pad_hi].concat();
        scale_cofactors(b, &y_ext, &c_col, step0_ok, true, &ez, tmp, g_and, c0, h,
                        &y_div_pool, &map_dirty, Some((&d_ext, &y_pad, &d_mul_dirty)));

        // Update L_j -> L_{jp-1}: L += s_{jp-1} * A_col * t_{jp-1} - s_{jp-1} * B_col * t_{jp}
        // Recall sign_lane == (jp - 1) & 1 -> s_{jp-1} == -1 iff sign_lane == 0 (i.e. !sign_lane)!
        {
            let mut l_ext: Vec<QubitId> = Vec::with_capacity(ti + 3);
            l_ext.extend_from_slice(&l_work);
            l_ext.push(l_sign);
            let l_pool = [&pool_with_z[..], &y_pad, &d_pad, &ez, &[tmp, g_and], &d_extra].concat();

            // A and B vanish on disabled inputs. Convert signed magnitude
            // unconditionally. Complementing the accumulator on both
            // sides of the MACs reverses their sign without an increment.
            b.begin();
            neg_with_pool(b, &l_work, l_sign, &l_pool, &dirty_l);
            b.x(sign_lane);
            for &bit in &l_ext { b.cx(sign_lane, bit); }
            b.x(sign_lane);
            let l_prep = b.end();

            b.play(&l_prep, false);
            short_mac(b, &l_ext, &y_sl, &a_pl_col, false, c0, h, &l_pool, &dirty_l);
            short_mac(b, &l_ext, &q_sl, &b_pl_col, true, c0, h, &l_pool, &dirty_l);
            b.play(&l_prep, true);
        }

        // Release the map and payload scratch before Stage 5.

        b.free_n(&full_pool);
        b.free_n(&d_pad);
        b.free_n(&z_pad);
        b.free_n(&y_pad);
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

    // --- Stage 5: Exact reverse Euclid + L-only unwind erases (a_col, c_col, m_par_col, A_col, B_col) ---
    stage5_reverse_euclid_uncompute_pl(
        b, &q_sl, &y_sl, &l_work, l_sign, sign_lane,
        tprev, ti, b_step, m_lim, &a_col, &c_col, &cp, m_par_col, &a_pl_col, &b_pl_col,
        tie_mode, c0, h, &[], &dirty_l,
    );
    let t4 = b.tof; let p4 = b.peak;

    if std::env::var("LEHMER_PROF").is_ok() {
        eprintln!(
            "    [PL PROF tprev={}->{} B={}] S1.0={}T(pk={}) | S1.1={}T(pk={}) | S2-4={}T(pk={}) | S5={}T(pk={})",
            tprev, ti, b_step, t1 - t0, p1, t2 - t1, p2, t3 - t2, p3, t4 - t3, p4
        );
    }

    b.free_n(&cp);
    b.free(m_par_col);
    b.free_n(&b_pl_col);
    b.free_n(&a_pl_col);
    b.free_n(&c_col);
    b.free_n(&a_col);

    // Move y_ovf[0..b_step] into ring[255 - tprev .. 256 - ti] (now |0> because r_{jp} < 2^{256 - ti}!)
    for k in 0..b_step {
        b.swap(y_ovf[k], ring[255 - tprev - k]);
    }

    // Move l_pad[m] (`0 <= m < b_step - l_gap`) into p_reg[l_top - tprev - l_gap - m] controlled on `tprev + l_gap + m < bl(t_{jp})`!
    let n_move = b_step.saturating_sub(l_gap);
    if n_move > 0 {
        let lzt_max = 15usize.min(ti.saturating_sub(1));
        let lzt_new = b.alloc_n(4);
        let cmp = b.alloc();
        let ge_chain = b.alloc_n(if lehmer_q_cap() < 680 { 3 } else { 4 });

        b.begin();
        clz_probe(b, &q_sl, &lzt_new, lzt_max, cmp, &dirty_l);
        let clz_rec = b.end();
        b.play(&clz_rec, false);

        // tprev + l_gap + m < ti - lzt_new  <=>  lzt_new < b_step - l_gap - m  <=>  !(lzt_new >= b_step - l_gap - m)
        for m in 0..n_move {
            let thresh = (b_step - l_gap - m) as isize;
            ge_const(b, &lzt_new, thresh, cmp, &ge_chain);
            b.x(cmp); // cmp = [lzt_new < thresh]
            cswap_bit(b, cmp, l_pad[m], p_reg[l_top - tprev - l_gap - m]);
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

// The widest simultaneous fixed allocations in the 720-qubit
// switches fit below 710. Leave the remaining wires free for the caller.
fn switch_budget(cap: usize) -> usize {
    if cap <= 720 { cap.min(710) } else { cap }
}

/// Both midpoint branches need the last inverse map. If delta is zero,
/// the forward map below temporarily exposes t_{j+1} for quotient erasure.
/// If delta is one, leave r_{j-1} in y until after that erasure. Swapping
/// y and q puts t_j in y and r_{j-1} in q. The same inverse now returns
/// (p − t_j*r_{j-1})/r_j = t_{j-1}. Only the final permutation differs.
fn finish_midpoint(
    b: &mut B, r: &[QubitId], y: &[QubitId], q: &[QubitId], y_pad: Vec<QubitId>,
    delta: QubitId, emax: usize, tail: usize, c0: QubitId, h: QubitId,
    cap: usize, dirty: &[QubitId],
) {
    let bits = y_pad.len();
    let digit = b.alloc_n(bits);
    let dividend = [y, &y_pad].concat();
    b.x(delta);
    let work = b.alloc_n(extra_pool(b, cap, 0, 256).max(2));
    step0_division(b, &dividend, r, &digit, delta, c0, h, &work, dirty, &[], false);
    b.free_n(&work);
    cswap_regs(b, delta, r, q);

    // y_pad is clean |0> on BOTH branches right after div_rem_nr.
    // On orig_delta == 0 (delta == 1 here), (r, y, q) = (t_j, r_{j+1}, r_j) with
    // r_{j+1}*t_j + r_j*t_{j+1} = p, so digit = q_sw = floor((p - y*r)/(r*q)).
    // When w_er >= 26 fits after freeing y_pad, erase digit directly via step0_predict_q0
    // (deleting map_cp #2 + erase_midpoint_quotient completely!) and gate map_cp #3 on orig_delta == 1.
    let avail_after_ypad = cap.saturating_sub(b.live as usize - bits);
    let w_er = 32usize.min(avail_after_ypad.saturating_sub(14) / 2);
    if env_usize("LEHMER_SW_DIRECT_OFF", 0) == 0 && w_er >= 26 {
        b.free_n(&y_pad);
        let er_res = 2 * (w_er + if low_pareto() { 3 } else { 2 }) + 10;
        let er_pool = b.alloc_n(extra_pool(b, cap, er_res, 384));
        // The quotient is a function of r,y,q and the branch alone.
        // Pair its erasure with reconstruction on the return traversal.
        let paired = b.stage_words && staged_v4();
        if paired { b.begin(); }
        step0_predict_q0(b, r, y, q, w_er, &digit, Some(delta), true, c0, h, &er_pool, dirty);
        if paired {
            let erase = b.end();
            b.begin();
            b.play(&erase, true);
            let quotient = b.end_fresh_word(&digit);
            b.play(&quotient, true);
        }
        b.free_n(&er_pool);
        b.free_n(&digit);

        // Restore delta == orig_delta. On orig_delta == 0, (r, y, q) = (t_j, r_{j+1}, r_j) is already final.
        // On orig_delta == 1, map t_j (< 2^128) -> t_{j-1} (< 2^128) using 128+emax bits and swap into place.
        b.x(delta);
        cswap_regs(b, delta, y, q);

        let pad = b.alloc_n(emax);
        let ez = b.alloc_n(5);
        let tmp = b.alloc();
        let g = b.alloc();
        let one = b.alloc();
        let work = b.alloc_n(extra_pool(b, cap, 0, 512));
        let ext = [y, &pad].concat();
        b.x(one);
        b.begin();
        map_cp_fast_g(b, &ext, r, q, &[one], one, delta, emax, tail, &ez, tmp, g, c0, h, &work, dirty);
        let undo = b.end();
        b.play(&undo, true);
        b.x(one);
        cswap_regs(b, delta, r, y);

        b.free_n(&work);
        b.free(one);
        b.free(g);
        b.free(tmp);
        b.free_n(&ez);
        b.free_n(&pad);
        return;
    }

    let top = 25usize.min(cap.saturating_sub(b.live as usize + 8 - bits));
    let pad = b.alloc_n(top.saturating_sub(bits).max(2));
    let ez = b.alloc_n(5);
    let tmp = b.alloc();
    let g = b.alloc();
    let one = b.alloc();
    let work = b.alloc_n(extra_pool(b, cap, 0, 512));
    let ext = [&dividend[..], &pad].concat();
    b.x(one);
    map_cp_fast_g(b, &ext, r, q, &[one], one, delta, emax, tail, &ez, tmp, g, c0, h, &work, dirty);
    erase_midpoint_quotient(b, &dividend, r, &digit, delta, c0, h, &work, dirty, &pad);
    b.x(delta);
    cswap_regs(b, delta, y, q);

    // All digit bits are now clean. Use one as the always-on gate and
    // lend the remaining wires to the inverse product's carry chains.
    let carries = [&work[..], &digit[..]].concat();
    b.begin();
    super::lehmer_inv::map_cp_uncond_g(b, &ext, r, q, &[one], one, one, emax, tail, &ez, tmp, g, c0, h, &carries, dirty);
    let undo = b.end();
    b.play(&undo, true);
    b.x(one);
    cswap_regs(b, delta, r, y);

    b.free_n(&work);
    b.free(one);
    b.free(g);
    b.free(tmp);
    b.free_n(&ez);
    b.free_n(&pad);
    b.free_n(&digit);
    b.free_n(&y_pad);
}

#[inline]
fn switch_pl_params(cap: usize) -> (usize, usize) {
    if cap >= 680 {
        // `Schalterchlemmi` (cs-opus-3): sw_q0 is the midpoint quotient width. An input whose Euclid
        // quotient at the midpoint step exceeds it is corrupted at the first inverse column. Confirmed
        // on v28 by prediction (id 56102 needs 22 bits, the only one of 12 above 21; localized
        // independently to INV col 41). Measured switch-step exceedance per 9024, 40,000 inputs:
        // 22/21/20 -> 0.00, 19 -> 0.23, 18 -> 0.68, 16 -> 1.81, 15 -> 3.61, 13 -> 11.51, 10 -> 85.50.
        // Only STRICTLY ZERO-Q widenings are applied, each verified at its tier BOTTOM:
        //   cap >= 703: 21 -> 22 (free at 703/719/720/850)   cap >= 699: 19 -> 20 (free at 699, 700)
        //   cap == 695: 16 -> 18 (free at 695 ONLY -- +2 costs +4 Q at 691 and +3 Q at 692, so this
        //                         must stay a single-cap arm; caps 691 and 696 verify byte-identical)
        // Tiers at cap <= 690 are NOT widened: +1 costs +1..+2 Q there, a Pareto trade, not a free fix.
        // The 695 (18) vs 696 (17) non-monotonicity is measured, not an oversight: different caps pick
        // different DP schedules, so headroom is not monotone in the cap.
        let sw_q0 = if cap >= 703 { 22 } else if cap >= 701 { 20 } else if cap >= 699 { 20 } else if cap >= 697 { 18 } else if cap >= 696 { 17 } else if cap >= 695 { 18 } else if cap >= 691 { 16 } else if cap >= 689 { 15 } else if cap >= 687 { 14 } else if cap >= 685 { 13 } else { cap.saturating_sub(659) / 2 };
        (sw_q0, 20)
    } else if cap >= 675 {
        if low_lambda_mode() { (22, 22) } else { (16, 18) }
    } else if cap >= 670 {
        // Wave 11 LOW_LAMBDA: (18, 20) keeps c0 + tmp LIVE in SWITCH (and reallocates h before erase_qsw -> <2M T!)
        if low_lambda_mode() { (18, 20) } else { (16, 15) }
    } else if cap >= 663 {
        // Step 3.1 = 654 + q0 (ez_w=4, y_v2=2), Step 3.3 = 652 + emax -> 665:(11,13), 664:(10,12), 663:(9,11)
        let q0 = 16usize.min(cap.saturating_sub(654)).max(9);
        let emax = 15usize.min(cap.saturating_sub(652)).max(10);
        (q0, emax)
    } else if cap == 662 {
        (9, 10)
    } else if cap == 661 {
        (9, 10)
    } else if cap == 660 {
        (9, 10)
    } else if cap == 659 {
        (9, 10)
    } else if cap == 658 {
        (9, 11)
    } else if cap == 657 {
        (9, 10)
    } else if cap == 656 {
        (9, 10)
    } else if cap == 655 || cap == 654 {
        (9, 10)
    } else {
        (8, 9)
    }
}

#[inline]
fn switch_inv_params(cap: usize) -> (usize, usize) {
    if cap >= 680 {
        let sw_q0 = if cap >= 701 { 22 } else if cap >= 699 { 21 } else if cap >= 697 { 20 } else if cap >= 696 { 19 } else if cap >= 692 { 18 } else if cap >= 690 { 17 } else if cap >= 688 { 16 } else if cap >= 685 { 14 } else { cap.saturating_sub(656) / 2 };
        (sw_q0, 21)
    } else if cap >= 673 {
        if low_lambda_mode() && cap >= 675 { (22, 22) } else { (16, 18) }
    } else if cap >= 669 {
        if low_lambda_mode() && cap >= 670 { (19, 20) } else { (16, 15) }
    } else if cap >= 663 {
        (16usize.min(cap.saturating_sub(653)).max(10), 15usize.min(cap.saturating_sub(651)).max(10))
    } else if cap >= 660 {
        (10, cap.saturating_sub(650).max(10))
    } else if cap == 659 {
        (9, 10)
    } else if cap >= 656 {
        (9, 11)
    } else if cap >= 654 {
        (9, 10)
    } else {
        (8, 9)
    }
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
    switch_midpoint_pl_ex(b, ring, q_reg, p_reg, sign_lane, s_y_in, m_bit_out, None, q0_bits, emax, tail);
}

pub fn switch_midpoint_pl_ex(
    b: &mut B,
    ring: &[QubitId],  // len 256
    q_reg: &[QubitId], // len 128
    p_reg: &[QubitId], // len 259
    sign_lane: QubitId,
    s_y_in: Option<QubitId>,
    m_bit_out: Option<QubitId>,
    b_sw_ext: Option<QubitId>, // idle |0> qubit (e.g., m_bit_out) reused as b_sw -> -1 Q!
    q0_bits: usize,
    emax: usize,
    tail: usize,
) {
    assert_eq!(ring.len(), 256);
    assert_eq!(q_reg.len(), 128);
    assert!(p_reg.len() == 258 || p_reg.len() == 259);
    let l_top = p_reg.len() - 2;
    let l_gap = p_reg.len() - 257; // 2 for 259-Q, 1 for 258-Q
    let l_base_len = 128 + l_gap;  // 130 for 259-Q, 129 for 258-Q
    let r_sl: Vec<QubitId> = ring[0..128].to_vec();
    let y_sl: Vec<QubitId> = (0..128).map(|k| ring[255 - k]).collect();
    let q_sl: Vec<QubitId> = q_reg[0..128].to_vec();
    let l_sign = p_reg[p_reg.len() - 1];

    let mut c0 = b.alloc();
    let mut h = b.alloc();
    let b_sw_owned = b_sw_ext.is_none();
    let b_sw = b_sw_ext.unwrap_or_else(|| b.alloc());
    let cap = lehmer_q_cap();
    let budget = switch_budget(cap);
    let ulow = cap < 680;

    let mut dirty_d: Vec<QubitId> = Vec::with_capacity(256);
    dirty_d.extend_from_slice(&y_sl);
    dirty_d.extend_from_slice(&q_sl);

    let mut dirty_l: Vec<QubitId> = Vec::with_capacity(256);
    dirty_l.extend_from_slice(&r_sl);
    dirty_l.extend_from_slice(&p_reg[0..128]);

    // 1. Compute b_sw = delta = [p - y_sl * r_sl < q_sl << 128] WITHOUT modifying y_sl!
    //    For ulow (cap < 680), Step 4 runs BEFORE Step 3.5 so l_sw_pad is NOT live in Block 1 OR Block 4!
    let compact_gap = cap == 652 && l_gap == 1 && q0_bits == 8;
    let l_sw_pad_len = if compact_gap { q0_bits - 1 } else if ulow { q0_bits } else { q0_bits + 2 };
    let reorder_s4 = ulow;
    let free_h_ck = cap < 665;
    let use_dg_ck = cap < 665 || (ulow && low_lambda_mode());
    let guard_ck = if use_dg_ck { 1usize } else if ulow { 2usize } else { 3usize };
    let loan_delta = (652..=657).contains(&cap) && b_sw_ext.is_some() && l_gap == 1 && q0_bits >= 8;
    let w_ck_floor = if cap <= 653 { 6usize } else if !ulow { 16usize } else if cap <= 655 { 8usize } else if cap < 658 { 9usize } else if cap < 665 { 11usize } else if cap < 670 { 12usize } else { 16usize };
    let s4_pad_res = if reorder_s4 { 0usize } else { l_sw_pad_len };
    let w_ck_sw = if ulow {
        30usize.min(budget.saturating_sub(b.live as usize - usize::from(free_h_ck) + s4_pad_res + guard_ck)).max(w_ck_floor)
    } else {
        30usize.min(cap.saturating_sub(b.live as usize + (q0_bits + 2) + 3)).max(16)
    };
    {
        if free_h_ck { b.free(h); }
        let h_ck = if free_h_ck { c0 } else { h };
        let w_ck = w_ck_sw;
        let guard = guard_ck;
        let u_ck = b.alloc_n(w_ck + guard);
        let p_sw = b.alloc_n(extra_pool(b, budget, 0, if use_dg_ck { 64 } else { 128 }));
        if loan_delta {
            midpoint_delta(b, &y_sl, &r_sl, &q_sl, b_sw, &[&u_ck[..], &[c0]].concat(), p_reg);
        } else if use_dg_ck {
            let g_dg = 8usize;
            let mut buf = Vec::with_capacity(g_dg + u_ck.len());
            buf.extend_from_slice(&p_reg[..g_dg]);
            buf.extend_from_slice(&u_ck);
            let d_work = &p_reg[g_dg..];
            b.begin();
            for &q in &u_ck { b.x(q); }
            super::lehmer_inv::top_prod_acc_signed_general(b, &buf, &y_sl, &r_sl, 256 - w_ck - guard - g_dg, true, c0, h_ck, &p_sw, d_work);
            let u_rec = b.end();
            b.play(&u_rec, false);
            b.x(b_sw);
            ge_probe(b, &u_ck[guard..], &q_sl[128 - w_ck..128], b_sw, None, c0, d_work);
            b.play(&u_rec, true);
        } else {
            b.begin();
            top_prod_acc_signed(b, &u_ck, &y_sl, &r_sl, 256 - w_ck - guard, false, c0, h_ck, &p_sw, p_reg);
            for &q in &u_ck { b.x(q); }
            let u_rec = if h_ck == c0 { b.end() } else { b.end_carry_pair() };
            b.play(&u_rec, false);
            if cap >= 850 {
                // Start from a clean comparison bit. Its adjoint can
                // measure the bit after undoing the complement.
                super::lehmer_inv::ge_probe_pool_fresh(b, &u_ck[guard..],
                    &q_sl[128 - w_ck..128], b_sw, None, c0, &p_sw, p_reg);
            } else {
                ge_probe_pool(b, &u_ck[guard..], &q_sl[128 - w_ck..128], b_sw, None, c0, &p_sw, p_reg);
            }
            b.x(b_sw);
            b.play(&u_rec, true);
        }
        b.free_n(&p_sw);
        b.free_n(&u_ck);
        if free_h_ck { h = b.alloc(); }
    }

    // Output m_bit_out ^= (j - 1 + delta) & 1 = sign_lane ^ b_sw (when caller does not derive it via s_rel_lane)!
    if let Some(mb) = m_bit_out {
        b.cx(sign_lane, mb);
        b.cx(b_sw, mb);
    }

    // 2. If b_sw == 0 (delta == 0): execute single Step 0 payload k = j -> (d_j, L_j),
    //    allocating l_sw_pad AFTER d_hi is freed (or reusing e_j in place -> -q0_bits Q!),
    //    then TUCK l_sw_pad into p_reg[127 - m] and FREE!
    {
        b.x(b_sw); // b_sw == 1 now means delta == 0!
        let l_sw_pad = {
            let lzt_max = q0_bits.min(30);
            let res_s2 = if !ulow {
                (q0_bits + lzt_max + 2).max(lzt_max + 12).max(2 * q0_bits + 4)
            } else if (b.live as usize + q0_bits + l_sw_pad_len + 2) > budget {
                lzt_max + 6
            } else {
                (lzt_max + 12).max(q0_bits + l_sw_pad_len + 2)
            };
            let free_h_s2 = cap <= 656 || (ulow && low_lambda_mode());
            if free_h_s2 { b.free(h); }
            let h_s2 = if free_h_s2 { c0 } else { h };
            let p_sw = b.alloc_n(extra_pool(b, budget, res_s2, if ulow { 64 } else { 256 }).max(if cap < 660 { 0 } else if ulow { 1 } else { 2 }));
            let tm_s2 = if use_zero_refl(cap) { TieMode::Zero } else { TieMode::ExactFromParity };
            let l_sw_pad = step0_payload_advance_opt(
                b, &r_sl, &y_sl, &q_sl, p_reg, None,
                128, 128 + l_sw_pad_len + usize::from(compact_gap), q0_bits, b_sw, sign_lane, tm_s2, c0, h_s2, &p_sw, &dirty_d, &dirty_l,
            );
            b.free_n(&p_sw);
            (l_sw_pad, free_h_s2)
        };
        let (l_sw_pad, free_h_s2) = l_sw_pad;

        // The first m+2 high bits of r_j must vanish for bit m to fit.
        // Wave 7/11 (cap < 665 or ulow low_lambda): direct mcx_dirty on !r_sl[126-m..128] (ZERO lzr -> -4..5 Q!).
        // Wave 5 (665 <= cap < 680): clz_probe + ge_const_cubes_mcx uses only lzr_w + 1 Q (ZERO ge_chain / do_sw)!
        if (cap < 665 || (ulow && low_lambda_mode())) && q0_bits >= 8 {
            let cmp_opt = if cap <= 654 { None } else { Some(b.alloc()) };
            let cmp = cmp_opt.unwrap_or(c0);
            for m in 0..l_sw_pad_len {
                let hi = &r_sl[128 - l_gap - m..128];
                let mut ctrls = Vec::with_capacity(m + l_gap + 1);
                ctrls.push(b_sw);
                for &q in hi { b.x(q); ctrls.push(q); }
                mcx_dirty(b, &ctrls, cmp, &dirty_d);
                for &q in hi { b.x(q); }
                cswap_bit(b, cmp, l_sw_pad[m], p_reg[127 - m]);
                for &q in hi { b.x(q); }
                mcx_dirty(b, &ctrls, cmp, &dirty_d);
                for &q in hi { b.x(q); }
            }
            if let Some(c) = cmp_opt { b.free(c); }
        } else if ulow && q0_bits >= 8 {
            let lzr_max = (q0_bits + l_gap).min(30);
            let lzr_w = if lzr_max <= 15 { 4usize } else { 5usize };
            let lzr = b.alloc_n(lzr_w);
            let cmp = b.alloc();
            b.begin();
            clz_probe(b, &r_sl, &lzr, lzr_max, cmp, &dirty_d);
            let clz_rec = b.end();
            b.play(&clz_rec, false);
            for m in 0..q0_bits {
                ge_const_cubes_mcx(b, &lzr, m + l_gap, cmp, &[b_sw], &dirty_d);
                cswap_bit(b, cmp, l_sw_pad[m], p_reg[127 - m]);
                ge_const_cubes_mcx(b, &lzr, m + l_gap, cmp, &[b_sw], &dirty_d);
            }
            b.play(&clz_rec, true);
            b.free(cmp);
            b.free_n(&lzr);
        } else {
            let path = b.alloc_n(q0_bits + 1);
            let slots: Vec<_> = p_reg[128-q0_bits..128].iter().rev().copied().collect();
            swap_zero_prefix(b, b_sw, &r_sl, l_gap, &l_sw_pad[..q0_bits], &slots, &path);
            b.free_n(&path);
        }

        b.x(b_sw); // restore b_sw == delta!
        b.free_n(&l_sw_pad);
        if free_h_s2 { h = b.alloc(); }
    }

    // 3. Run standard midpoint SWITCH on (r_sl, y_sl, q_sl) + sign_lane ^= b_sw!
    // Wave 10/11 (cap <= 657, l_gap == 1): exact 257 -> 256+0 payload compressor frees p_reg[128] -> 643 Q floor (with Zero-refl_x)!
    let pack_p256 = cap <= 657 && l_gap == 1 && ulow && q0_bits >= 8;
    let lzt_pack_sw = if pack_p256 { budget.saturating_sub(b.live as usize + 1).min(q0_bits).max(6) } else { 0 };
    let p257_rev_lo: Vec<QubitId> = if pack_p256 { (0..128).map(|k| p_reg[256 - k]).collect() } else { vec![] };
    let dirty_pack_sw: Vec<QubitId> = if pack_p256 {
        let mut v = Vec::with_capacity(256);
        v.extend_from_slice(&r_sl);
        v.extend_from_slice(&y_sl);
        v
    } else {
        vec![]
    };
    let dirty_no_p128: Vec<QubitId> = if pack_p256 {
        p_reg.iter().copied().filter(|&q| q != p_reg[128]).collect()
    } else {
        p_reg.to_vec()
    };
    if pack_p256 {
        b.x(b_sw);
        cswap_regs(b, b_sw, &p_reg[..128], &p257_rev_lo);
        cswap_regs(b, b_sw, &r_sl, &q_sl);
        b.x(b_sw);
        pack_pl_256_core(b, &p_reg[..257], &q_sl, lzt_pack_sw, None, c0, h, None, &r_sl, &dirty_pack_sw);
        b.x(b_sw);
        cswap_regs(b, b_sw, &r_sl, &q_sl);
        b.x(b_sw);
    }
    // Packing leaves 643 live data/control wires. The ring and t
    // are unchanged, so erase delta and lend its wire as z's top bit.
    // The image of S3.1 exposes the same predicate as [r_prev < 2^128].
    if loan_delta {
        let extra = b.alloc_n(w_ck_sw + guard_ck - 1);
        midpoint_delta(b, &y_sl, &r_sl, &q_sl, b_sw, &[&extra[..], &[c0,h]].concat(), &dirty_no_p128);
        b.free_n(&extra);
    }
    let ez_w = if ulow && emax <= 7 { 3usize } else if ulow && emax <= 15 { 4usize } else { 5usize };
    let stream_sw = (652..=660).contains(&cap) && q0_bits >= 8 && b_sw_ext.is_some();
    let clz_slice_pl = cap < 653 && !stream_sw && q0_bits >= 8;
    {
        let y_pad_len = if stream_sw {
            (budget + usize::from(pack_p256) - (b.live as usize - 2) - 3).min(9)
        } else if clz_slice_pl { 6usize } else { q0_bits };
        let borrow_ypad_p128 = pack_p256 && !clz_slice_pl && y_pad_len >= 3;
        let free_h_s31 = cap <= 659 || (ulow && low_lambda_mode());
        let split_ypad = !borrow_ypad_p128 && !clz_slice_pl && !free_h_s31 && cap < 665 && y_pad_len >= 2 && (b.live as usize + y_pad_len + ez_w + 1) > budget;
        let mut y_pad_owned = b.alloc_n(if borrow_ypad_p128 || split_ypad { y_pad_len - 1 } else { y_pad_len });
        let mut y_pad = y_pad_owned.clone();
        if borrow_ypad_p128 { y_pad.push(p_reg[128]); }
        // 3.1 y_ext <- r_{j-1} = (p - t_{j-1} * r_j) / t_j (ZERO one_act via unconditional map_cp_fast -> -1 Q!)
        if ulow {
            if free_h_s31 { b.free(h); }
            let h_s31 = if free_h_s31 { c0 } else { h };
            let use_zero_ez_s31 = cap <= 658 || low_lambda_mode();
            let drop_tmp_s31 = cap < 665 || low_lambda_mode();
            let borrow_p128_s31 = false;
            let ez_len_s31 = if use_zero_ez_s31 { 1usize } else { ez_w };
            let y_v2_min = if cap < 665 { 0usize } else { 2usize };
            let y_v2_len = 28usize.saturating_sub(y_pad.len()).min(budget.saturating_sub(b.live as usize + ez_len_s31 + usize::from(!drop_tmp_s31))).max(y_v2_min);
            let ez = b.alloc_n(ez_len_s31);
            let tmp_opt = if drop_tmp_s31 { None } else { Some(b.alloc()) };
            let tmp_s31 = tmp_opt.unwrap_or(c0);
            let y_v2 = b.alloc_n(y_v2_len);
            let p_sw = b.alloc_n(extra_pool(b, budget, 0, 64));
            let mut y_ext = Vec::with_capacity(128 + y_pad.len() + y_v2_len + usize::from(borrow_p128_s31));
            y_ext.extend_from_slice(&y_sl);
            y_ext.extend_from_slice(&y_pad);
            y_ext.extend_from_slice(&y_v2);
            if borrow_p128_s31 { y_ext.push(p_reg[128]); }
            if loan_delta { y_ext.push(b_sw); }
            let dirty_s31: &[QubitId] = if borrow_ypad_p128 || borrow_p128_s31 { &dirty_no_p128 } else { p_reg };
            if (652..=653).contains(&cap) && use_zero_ez_s31 {
                map_cp_chart(b, &y_ext, &r_sl, &q_sl, None, 9, c0, ez[0], dirty_s31);
            } else if use_zero_ez_s31 {
                map_cp_zero_ez(b, &y_ext, &r_sl, &q_sl, ZeroEzAct::AlwaysPMinus, emax.min(y_ext.len()-128), tail, ez[0], c0, h_s31, &p_sw, dirty_s31);
            } else {
                map_cp_fast(b, &y_ext, &r_sl, &q_sl, &[], tmp_s31, emax, tail, &ez, tmp_s31, c0, h_s31, &p_sw, dirty_s31);
            }
            b.free_n(&p_sw);
            b.free_n(&y_v2);
            if let Some(t) = tmp_opt { b.free(t); }
            b.free_n(&ez);
            if free_h_s31 { h = b.alloc(); }
        } else {
            let y_v2_len = if cap >= 720 { emax } else { 28usize.saturating_sub(q0_bits).min(cap.saturating_sub(b.live as usize + 9)).max(2) };
            let ez = b.alloc_n(5);
            let tmp = b.alloc();
            let g_and = b.alloc();
            let one_c = b.alloc();
            let y_v2 = b.alloc_n(y_v2_len);
            let p_sw = b.alloc_n(extra_pool(b, budget, 0, 512));
            let mut y_ext = Vec::with_capacity(128 + q0_bits + y_v2_len);
            y_ext.extend_from_slice(&y_sl);
            y_ext.extend_from_slice(&y_pad);
            y_ext.extend_from_slice(&y_v2);
            b.x(one_c);
            super::lehmer_inv::map_cp_uncond_g(b, &y_ext, &r_sl, &q_sl, &[one_c], one_c, one_c, emax, tail, &ez, tmp, g_and, c0, h, &p_sw, p_reg);
            b.x(one_c);
            b.free_n(&p_sw);
            b.free_n(&y_v2);
            b.free(one_c);
            b.free(g_and);
            b.free(tmp);
            b.free_n(&ez);
        }
        if split_ypad {
            let extra_y = b.alloc();
            y_pad_owned.push(extra_y);
            y_pad.push(extra_y);
        }

        if loan_delta {
            for &v in &y_pad { b.x(v); }
            mcx_dirty(b, &y_pad, b_sw, &dirty_no_p128);
            for &v in &y_pad { b.x(v); }
        }
        b.cx(b_sw, sign_lane);

        if ulow && q0_bits >= 8 {
            // 3.2 (delta == 0): Wave 7 clz-sliced (cap <= 662) / untucked (663..=668) / Wave 5 tucked (669..679)
            let mut y_div = Vec::with_capacity(128 + y_pad.len());
            y_div.extend_from_slice(&y_sl);
            y_div.extend_from_slice(&y_pad);
            let dirty_s32: &[QubitId] = if borrow_ypad_p128 { &dirty_no_p128 } else { p_reg };
            b.x(b_sw);
            if stream_sw {
                b.free(h);
                b.free(c0);
                let space = b.alloc_n(extra_pool(b, budget, 0, 14));
                streamed_midpoint(b, &q_sl, &r_sl, &y_sl, &y_pad, b_sw, &space, dirty_s32);
                cswap_regs(b, b_sw, &r_sl, &q_sl);
                b.free_n(&space);
                b.free_n(&y_pad_owned);
                c0 = b.alloc();
                h = b.alloc();
            } else if clz_slice_pl {
                let max_a = 8usize;
                let eq_a = b.alloc();
                let p_sw = b.alloc_n(extra_pool(b, budget, 0, 64).max(1));
                for a in 0..=max_a {
                    let mut ctrls = Vec::with_capacity(a + 2);
                    ctrls.push(b_sw);
                    ctrls.push(r_sl[127 - a]);
                    for &q in &r_sl[128 - a..128] { b.x(q); ctrls.push(q); }
                    mcx_dirty(b, &ctrls, eq_a, dirty_s32);
                    for &q in &r_sl[128 - a..128] { b.x(q); }

                    div_rem_inplace_gated(b, &y_div, &r_sl[..128 - a], y_pad.len() + a, Some(eq_a), c0, h, &p_sw, dirty_s32);

                    for &q in &r_sl[128 - a..128] { b.x(q); }
                    mcx_dirty(b, &ctrls, eq_a, dirty_s32);
                    for &q in &r_sl[128 - a..128] { b.x(q); }
                }
                b.free_n(&p_sw);
                b.free(eq_a);
                cswap_regs(b, b_sw, &r_sl, &q_sl);
                b.free(h);
                b.free(c0);
                erase_qsw_clz_sliced(b, &r_sl, &q_sl, &y_sl, &y_pad, max_a, b_sw, budget, dirty_s32);
                c0 = b.alloc();
                h = b.alloc();
            } else {
                let free_h_s32 = cap <= 654;
                if free_h_s32 { b.free(h); }
                {
                    let h_s32 = if free_h_s32 { c0 } else { h };
                    let p_sw = b.alloc_n(extra_pool(b, budget, 0, 64).max(if free_h_s32 { 0 } else { 1 }));
                    div_rem_inplace_gated(b, &y_div, &r_sl, q0_bits, Some(b_sw), c0, h_s32, &p_sw, dirty_s32);
                    b.free_n(&p_sw);
                }
                cswap_regs(b, b_sw, &r_sl, &q_sl);
                let l_bits_def = if low_lambda_mode() && cap >= 670 && cap < 680 { 5usize } else if cap >= 668 { 4usize } else { 3usize };
                let l_bits = env_usize("LEHMER_SW_LBITS", l_bits_def);
                let free_h_tuck = free_h_s32 || cap <= 659 || (ulow && low_lambda_mode() && cap < 675);
                let free_c0_er = cap <= 658;
                let zero_tmp_tuck = cap <= 657;
                let staged_tuck = cap <= 654 && l_bits == 3;
                if free_h_tuck && !free_h_s32 { b.free(h); }
                if free_c0_er { b.free(c0); }
                let (l_t, clz_rec, tmp_opt) = if staged_tuck {
                    let (l_t, clz_rec) = tuck_qsw_from_ypad_nolr_staged(b, &r_sl, &q_sl, &y_sl, &y_pad, b_sw, dirty_s32);
                    (l_t, clz_rec, None)
                } else if zero_tmp_tuck {
                    let l_t = b.alloc_n(l_bits);
                    let clz_rec = tuck_qsw_from_ypad_nolr_zero_tmp(b, &r_sl, &q_sl, &y_sl, &y_pad, &l_t, b_sw, dirty_s32);
                    b.free_n(&y_pad_owned[2..]);
                    (l_t, clz_rec, None)
                } else {
                    let l_t = b.alloc_n(l_bits);
                    let tmp = b.alloc();
                    let clz_rec = tuck_qsw_from_ypad_nolr(b, &r_sl, &q_sl, &y_sl, &y_pad, &l_t, b_sw, tmp, dirty_s32);
                    b.free_n(&y_pad_owned[2..]);
                    (l_t, clz_rec, Some(tmp))
                };
                let free_h_er = (free_h_tuck && cap < 665) || (cap < 665 && budget.saturating_sub(b.live as usize) <= 8);
                if free_h_tuck && !free_h_er { h = b.alloc(); }
                if free_h_er && !free_h_tuck { b.free(h); }
                let h_er = if free_h_er { c0 } else { h };
                let borrow_z_r127 = staged_tuck;
                let borrow_z_p128 = pack_p256 && !staged_tuck;
                let head_er = budget.saturating_sub(b.live as usize) + usize::from(borrow_z_p128 || borrow_z_r127);
                let w_er_cap = if ulow && low_lambda_mode() { 14usize } else { 22usize };
                let w_er = if borrow_z_p128 || borrow_z_r127 {
                    w_er_cap.min(head_er.saturating_sub(1)).max(5)
                } else if head_er >= 12 || (head_er >= 8 && head_er <= 10) {
                    w_er_cap.min(head_er - 2)
                } else {
                    w_er_cap.min(head_er.saturating_sub(1)).max(5)
                };
                let p_sw = b.alloc_n(extra_pool(b, budget, w_er + 1 - usize::from(borrow_z_p128 || borrow_z_r127), 64));
                let dirty_er: &[QubitId] = if borrow_ypad_p128 || borrow_z_p128 { &dirty_no_p128 } else { p_reg };
                let zoom_ext = if borrow_z_r127 {
                    Some(r_sl[127])
                } else if borrow_z_p128 {
                    Some(p_reg[128])
                } else {
                    None
                };
                erase_qsw_tucked_and_untuck_nolr_zoom_ex(
                    b, &r_sl, &q_sl, &y_sl, &l_t, &y_pad[0..2], q0_bits, b_sw, w_er,
                    zoom_ext,
                    if free_c0_er { None } else { Some(c0) },
                    h_er, &p_sw, dirty_er, &clz_rec, tmp_opt,
                );
                b.free_n(&p_sw);
                if let Some(tmp) = tmp_opt { b.free(tmp); }
                b.free_n(&y_pad_owned[0..2]);
                if staged_tuck && borrow_ypad_p128 {
                    b.free_n(&l_t[1..]);
                } else {
                    b.free_n(&l_t);
                }
                if free_c0_er { c0 = b.alloc(); }
                if free_h_er { h = b.alloc(); }
            }
            b.x(b_sw);

            if pack_p256 {
                // Right after Step 3.2 (and BEFORE Step 3.3 modifies q_sl on b_sw==1!):
                // q_sl == r_j on b_sw==0 (Step 3.2 swapped r_sl<->q_sl), q_sl == t_j on b_sw==1!
                b.begin();
                pack_pl_256_core(b, &p_reg[..257], &q_sl, lzt_pack_sw, None, c0, h, None, &r_sl, &dirty_pack_sw);
                let unp_rec = b.end();
                b.play(&unp_rec, true);
                b.x(b_sw);
                cswap_regs(b, b_sw, &p_reg[..128], &p257_rev_lo);
                b.x(b_sw);
            }

            // 3.3 (delta == 1): inverse map_cp_fast_g on q_ext (r_j, r_{j-1}, t_j) -> (t_{j-1}, r_j, r_{j-1})!
            {
                let use_zero_ez_s33 = cap <= 658 || (ulow && low_lambda_mode());
                let drop_tmp_s33 = cap < 665 || (ulow && low_lambda_mode());
                let free_h_s33 = cap <= 660 || (ulow && low_lambda_mode());
                if free_h_s33 { b.free(h); }
                let h_s33 = if free_h_s33 { c0 } else { h };
                let ez = b.alloc_n(if use_zero_ez_s33 { 1usize } else { ez_w });
                let tmp_opt = if drop_tmp_s33 { None } else { Some(b.alloc()) };
                let tmp_s33 = tmp_opt.unwrap_or(c0);
                let g_s33 = tmp_opt.unwrap_or(b_sw);
                let q_v2_min = if cap < 665 { 6usize } else { 8usize };
                let borrow_p128 = cap <= 659 && l_gap == 1;
                let emax_s33 = if use_zero_ez_s33 { emax.max(10) } else { emax };
                let q_v2_alloc = emax_s33.saturating_sub(usize::from(borrow_p128))
                    .min(budget.saturating_sub(b.live as usize).max(q_v2_min));
                let q_v2_len = q_v2_alloc + usize::from(borrow_p128);
                let q_v2 = b.alloc_n(q_v2_alloc);
                let p_sw = b.alloc_n(extra_pool(b, budget, 0, 64));
                let mut q_ext = Vec::with_capacity(128 + q_v2_len);
                q_ext.extend_from_slice(&q_sl);
                q_ext.extend_from_slice(&q_v2);
                if borrow_p128 { q_ext.push(p_reg[128]); }
                let dirty_s33: Vec<QubitId> = if borrow_p128 {
                    p_reg.iter().copied().filter(|&q| q != p_reg[128]).collect()
                } else {
                    p_reg.to_vec()
                };
                b.begin();
                if use_zero_ez_s33 {
                    map_cp_zero_ez(b, &q_ext, &r_sl, &y_sl, ZeroEzAct::Single { act: b_sw, m_par: b_sw }, q_v2_len, tail, ez[0], c0, h_s33, &p_sw, &dirty_s33);
                } else {
                    map_cp_fast_g(b, &q_ext, &r_sl, &y_sl, &[], b_sw, b_sw, q_v2_len, tail, &ez, tmp_s33, g_s33, c0, h_s33, &p_sw, &dirty_s33);
                }
                let inv_rec = b.end();
                b.play(&inv_rec, true);
                cswap_regs(b, b_sw, &y_sl, &q_sl);
                cswap_regs(b, b_sw, &r_sl, &y_sl);
                b.free_n(&p_sw);
                b.free_n(&q_v2);
                if let Some(t) = tmp_opt { b.free(t); }
                b.free_n(&ez);
                if free_h_s33 { h = b.alloc(); }
            }
        } else {
            finish_midpoint(b, &r_sl, &y_sl, &q_sl, y_pad, b_sw, emax, tail,
                            c0, h, budget, p_reg);
        }
    }
    // 4 (reordered before 3.5 when cap < 680!): Uncompute b_sw FIRST (saves -q0_bits Q in Step 4!),
    // then Step 3.5 untucks l_sw_pad WITHOUT b_sw because when delta==1, r_{j-1} > 2^{127} => clz(q_sl)==0!
    let free_h_s46 = cap <= 654 && b_sw_ext.is_some() && reorder_s4 && ulow && q0_bits >= 8 && l_gap == 1;
    let l_sw_pad = if reorder_s4 {
        {
            if free_h_ck { b.free(h); }
            let h_ck = if free_h_ck { c0 } else { h };
            let w_ck = w_ck_sw;
            let guard = guard_ck;
            let u_ck = b.alloc_n(w_ck + guard);
            let p_sw = b.alloc_n(extra_pool(b, budget, 0, if use_dg_ck { 64 } else { 128 }));
            if loan_delta {
                midpoint_delta(b, &y_sl, &r_sl, &q_sl, b_sw, &[&u_ck[..], &[c0]].concat(), p_reg);
            } else if use_dg_ck {
                let g_dg = 8usize;
                let mut buf = Vec::with_capacity(g_dg + u_ck.len());
                buf.extend_from_slice(&p_reg[..g_dg]);
                buf.extend_from_slice(&u_ck);
                let d_work = &p_reg[g_dg..];
                b.begin();
                for &q in &u_ck { b.x(q); }
                super::lehmer_inv::top_prod_acc_signed_general(b, &buf, &y_sl, &r_sl, 256 - w_ck - guard - g_dg, true, c0, h_ck, &p_sw, d_work);
                let u_rec = b.end();
                b.play(&u_rec, false);
                b.x(b_sw);
                ge_probe(b, &u_ck[guard..], &q_sl[128 - w_ck..128], b_sw, None, c0, d_work);
                b.play(&u_rec, true);
            } else {
                b.begin();
                top_prod_acc_signed(b, &u_ck, &y_sl, &r_sl, 256 - w_ck - guard, false, c0, h_ck, &p_sw, p_reg);
                for &q in &u_ck { b.x(q); }
                let u_rec = if h_ck == c0 { b.end() } else { b.end_carry_pair() };
                b.play(&u_rec, false);
                b.x(b_sw);
                ge_probe_pool(b, &u_ck[guard..], &q_sl[128 - w_ck..128], b_sw, None, c0, &p_sw, p_reg);
                b.play(&u_rec, true);
            }
            b.free_n(&p_sw);
            b.free_n(&u_ck);
            if free_h_ck { h = b.alloc(); }
        }
        if b_sw_owned { b.free(b_sw); }
        if free_h_s46 { b.free(h); }

        let l_sw_pad = b.alloc_n(l_sw_pad_len);
        if (cap < 665 || (ulow && low_lambda_mode())) && q0_bits >= 8 {
            let cmp_opt = if cap <= 657 && b_sw_ext.is_some() { None } else { Some(b.alloc()) };
            let cmp = cmp_opt.unwrap_or_else(|| b_sw_ext.unwrap());
            for m in 0..l_sw_pad_len {
                let hi = &q_sl[128 - l_gap - m..128];
                for &q in hi { b.x(q); }
                mcx_dirty(b, hi, cmp, &dirty_l);
                for &q in hi { b.x(q); }
                cswap_bit(b, cmp, l_sw_pad[m], p_reg[127 - m]);
                for &q in hi { b.x(q); }
                mcx_dirty(b, hi, cmp, &dirty_l);
                for &q in hi { b.x(q); }
            }
            if let Some(c) = cmp_opt { b.free(c); }
        } else if q0_bits >= 8 {
            let lzr_max = (q0_bits + l_gap).min(30);
            let lzr_w = if lzr_max <= 15 { 4usize } else { 5usize };
            let lzr = b.alloc_n(lzr_w);
            let cmp = b.alloc();
            b.begin();
            clz_probe(b, &q_sl, &lzr, lzr_max, cmp, &dirty_l);
            let clz_rec = b.end();
            b.play(&clz_rec, false);
            for m in 0..q0_bits {
                ge_const_cubes_mcx(b, &lzr, m + l_gap, cmp, &[], &dirty_l);
                cswap_bit(b, cmp, l_sw_pad[m], p_reg[127 - m]);
                ge_const_cubes_mcx(b, &lzr, m + l_gap, cmp, &[], &dirty_l);
            }
            b.play(&clz_rec, true);
            b.free(cmp);
            b.free_n(&lzr);
        } else {
            let one_g = b.alloc();
            let path = b.alloc_n(q0_bits + 1);
            let slots: Vec<_> = p_reg[128 - q0_bits..128].iter().rev().copied().collect();
            b.x(one_g);
            swap_zero_prefix(b, one_g, &q_sl, l_gap, &l_sw_pad[..q0_bits], &slots, &path);
            b.x(one_g);
            b.free_n(&path);
            b.free(one_g);
        }
        l_sw_pad
    } else {
        let l_sw_pad = b.alloc_n(l_sw_pad_len);
        {
            b.x(b_sw); // b_sw == 1 means delta == 0!
            let path = b.alloc_n(q0_bits + 1);
            let slots: Vec<_> = p_reg[128-q0_bits..128].iter().rev().copied().collect();
            swap_zero_prefix(b, b_sw, &q_sl, 2, &l_sw_pad[..q0_bits], &slots, &path);
            b.free_n(&path);
            b.x(b_sw);
        }
        {
            let w_ck = w_ck_sw;
            let guard = 3usize;
            let u_ck = b.alloc_n(w_ck + guard);
            let p_sw = b.alloc_n(extra_pool(b, budget, 0, 128));
            b.begin();
            top_prod_acc_signed(b, &u_ck, &y_sl, &r_sl, 256 - w_ck - guard, false, c0, h, &p_sw, p_reg);
            for &q in &u_ck { b.x(q); }
            let u_rec = b.end_carry_pair();
            b.play(&u_rec, false);
            b.x(b_sw);
            if cap >= 850 {
                // The same predicate on the final triple erases delta.
                b.begin();
                super::lehmer_inv::ge_probe_pool_fresh(b, &u_ck[guard..],
                    &q_sl[128 - w_ck..128], b_sw, None, c0, &p_sw, p_reg);
                let cmp = b.end();
                b.play(&cmp, true);
            } else {
                ge_probe_pool(b, &u_ck[guard..], &q_sl[128 - w_ck..128], b_sw, None, c0, &p_sw, p_reg);
            }
            b.play(&u_rec, true);
            b.free_n(&p_sw);
            b.free_n(&u_ck);
        }
        if b_sw_owned { b.free(b_sw); }
        l_sw_pad
    };

    // 5. UNIFIED 1-LINE SWITCH_pl PAYLOAD SWAP!
    let l_sw_len = l_base_len + l_sw_pad_len;
    let mut l_sw: Vec<QubitId> = Vec::with_capacity(l_sw_len);
    for k in 0..l_base_len { l_sw.push(p_reg[l_top - k]); }
    l_sw.extend_from_slice(&l_sw_pad);
    let mut l_sw_ext: Vec<QubitId> = Vec::with_capacity(l_sw_len + 1);
    l_sw_ext.extend_from_slice(&l_sw);
    l_sw_ext.push(l_sign);

    // 5a. Compute d0_pos = s_mid * L_old + ry[ky] >= 0 in l_sw_ext (l_sign returns |0>!)
    let h_s5 = if free_h_s46 { b_sw_ext.unwrap() } else { h };
    {
        let p_sw = b.alloc_n(extra_pool(b, budget, 0, 256));
        neg_with_pool(b, &l_sw, l_sign, &p_sw, &dirty_l);
        for &bit in &l_sw_ext { b.cx(sign_lane, bit); }
        // The carry-in completes the conditional negation.
        b.cx(sign_lane, c0);
        add_unsigned(b, &l_sw_ext, &r_sl, false, c0, h_s5, &p_sw, &dirty_l);
        b.cx(sign_lane, c0);
        b.free_n(&p_sw);
    }

    // 5b-5d. Divide d0_pos by ry[ky] into e_plus1, swap d_old <-> d_sw, L_pos = d_old + e_plus1 * ty[ky]!
    {
        // The quotient fits above bit 127. Exchanging the low 128
        // remainder bits leaves it in place for the inverse division.
        // After Step 5a, l_sign is guaranteed |0> (and b_sw_ext is |0> after Step 4) -> borrow as free clean ancilla!
        let e_bits = q0_bits + usize::from(!compact_gap);
        let borrow_s5b = cap <= 657;
        let p_sw_owned = if borrow_s5b {
            b.alloc_n(extra_pool(b, budget, 0, 64))
        } else {
            b.alloc_n(extra_pool(b, budget, 0, if ulow { 64 } else { 256 }).max(2))
        };
        let mut p_sw = p_sw_owned.clone();
        if borrow_s5b {
            p_sw.push(l_sign);
            if !free_h_s46 {
                if let Some(bsw) = b_sw_ext { p_sw.push(bsw); }
            }
        }
        div_rem_nr_inplace(b, &l_sw, &r_sl, e_bits, c0, h_s5, &p_sw, &dirty_l);
        for k in 0..128 {
            b.swap(p_reg[k], l_sw[k]);
        }
        div_rem_nr_inplace_inv(b, &l_sw, &q_sl, e_bits, c0, h_s5, &p_sw, &dirty_l);
        b.free_n(&p_sw_owned);
    }

    // Carry L_pos directly into step 6. The two sign conversions of
    // L_pos - ty[ky] would be immediately undone there, and adding
    // ty[ky] back cancels the subtraction. Keep the sign lane update.
    if let Some(sy) = s_y_in { b.cx(sy, sign_lane); }

    // 6. UNWIND step k = ky (EXACT inverse of step0_payload_advance at tprev = 128)!
    {
        // Reinterpret the same 136 wires as 128 remainder + 8 quotient.
        let l_gap = if compact_gap { 0 } else { l_gap };
        let l_base_len = 128 + l_gap;
        let l_sw_pad = if compact_gap {
            [&p_reg[128..129], &l_sw_pad].concat()
        } else { l_sw_pad };
        let l_sw_pad_len = l_sw_pad.len();
        let use_inplace_s6a = ulow
            && l_sw_pad_len == q0_bits
            && q0_bits >= 2
            && (b.live as usize + q0_bits + 3) > budget;
        let drop_gtmp_s6a = use_inplace_s6a && (cap <= 656 || free_h_s46);
        let g_tmp_opt = if drop_gtmp_s6a || (cap <= 657 && b_sw_ext.is_some()) { None } else { Some(b.alloc()) };
        let g_tmp = g_tmp_opt.unwrap_or_else(|| if free_h_s46 { c0 } else { b_sw_ext.unwrap_or(c0) });
        let e_ky = if use_inplace_s6a {
            let p_sw = b.alloc_n(extra_pool(b, budget, 0, 64).max(if cap <= 657 { 0 } else { 1 }));
            if s_y_in.is_some() {
                let (body, top) = l_sw_ext.split_at(y_sl.len());
                let (anc, andc) = p_sw.split_at((top.len() - 1).min(p_sw.len()));
                b.x(c0);
                add_signed_tail(b, c0, sign_lane, body, &y_sl, top, h_s5, anc, &dirty_l, andc);
                b.x(c0);
            } else if drop_gtmp_s6a {
                add_unsigned(b, &l_sw_ext, &y_sl, true, c0, h_s5, &p_sw, &dirty_l);
            } else {
                let (body, top) = l_sw_ext.split_at(y_sl.len());
                let (anc, andc) = p_sw.split_at((top.len() - 1).min(p_sw.len()));
                b.x(g_tmp);
                b.x(c0);
                add_signed_tail(b, c0, g_tmp, body, &y_sl, top, h_s5, anc, &dirty_l, andc);
                b.x(c0);
                b.x(g_tmp);
            }

            b.x(l_sign);
            for _ in 0..l_gap {
                for i in (0..(q0_bits - 1)).rev() {
                    cswap_bit(b, l_sign, l_sw_pad[i], l_sw_pad[i + 1]);
                }
            }
            for j in (0..l_gap).rev() {
                cswap_bit(b, l_sign, p_reg[l_top - 128 - j], l_sw_pad[j]);
            }
            let mut l_div: Vec<QubitId> = Vec::with_capacity(128 + q0_bits);
            for k in 0..128 { l_div.push(p_reg[l_top - k]); }
            l_div.extend_from_slice(&l_sw_pad);
            if p_sw.is_empty() && (free_h_s46 || drop_gtmp_s6a) {
                div_rem_inplace_gated(b, &l_div, &q_sl, q0_bits, Some(l_sign), c0, c0, &[h_s5], &dirty_l);
            } else {
                let div_pool_s6a = if p_sw.is_empty() { vec![g_tmp] } else { p_sw.clone() };
                div_rem_inplace_gated(b, &l_div, &q_sl, q0_bits, Some(l_sign), c0, h_s5, &div_pool_s6a, &dirty_l);
            }
            b.x(l_sign);

            for &q in &l_sw_pad { b.cx(l_sign, q); }

            let l_sw_short: Vec<QubitId> = (0..l_base_len).map(|k| p_reg[l_top - k]).collect();
            let mut l_ext_short = l_sw_short.clone();
            l_ext_short.push(l_sign);
            b.begin();
            neg_with_pool(b, &l_sw_short, l_sign, &p_sw, &dirty_l);
            if s_y_in.is_some() {
                prepare_payload_w(b, &l_ext_short, sign_lane, &y_sl, &q_sl,
                                  Some((sign_lane, true)), if free_h_s46 || drop_gtmp_s6a { c0 } else { g_tmp }, c0, h_s5, &p_sw, &dirty_l);
            } else {
                add_unsigned(b, &l_ext_short, &y_sl, true, c0, h_s5, &p_sw, &dirty_l);
                add_unsigned(b, &l_ext_short, &q_sl, false, c0, h_s5, &p_sw, &dirty_l);
            }
            let w_prep_short = b.end();
            b.play(&w_prep_short, true);
            b.free_n(&p_sw);
            l_sw_pad
        } else {
            let e_ky = b.alloc_n(q0_bits);
            {
                let p_sw = b.alloc_n(extra_pool(b, budget, 0, 256).max(2));
                b.begin();
                neg_with_pool(b, &l_sw, l_sign, &p_sw, &dirty_l);
                if s_y_in.is_some() {
                    prepare_payload_w(b, &l_sw_ext, sign_lane, &y_sl, &q_sl,
                                      Some((sign_lane, true)), g_tmp, c0, h_s5, &p_sw, &dirty_l);
                } else {
                    add_unsigned(b, &l_sw_ext, &y_sl, true, c0, h_s5, &p_sw, &dirty_l);
                    add_unsigned(b, &l_sw_ext, &q_sl, false, c0, h_s5, &p_sw, &dirty_l);
                }
                let w_prep = b.end();

                // The forward input is L_pos, so only -t_prev - tie remains.
                // The inverse after division still restores signed magnitude.
                let (body, top) = l_sw_ext.split_at(y_sl.len());
                let (anc, andc) = p_sw.split_at((top.len() - 1).min(p_sw.len()));
                let carry = if s_y_in.is_some() { sign_lane } else { b.x(g_tmp); g_tmp };
                b.x(c0);
                add_signed_tail(b, c0, carry, body, &y_sl, top, h_s5, anc, &dirty_l, andc);
                b.x(c0);
                if s_y_in.is_none() { b.x(g_tmp); }
                b.x(l_sw_ext[l_sw_len]);
                div_rem_nr(b, &l_sw, &q_sl, &e_ky, Some(l_sw_ext[l_sw_len]), c0, h_s5, &p_sw, &dirty_l);
                b.x(l_sw_ext[l_sw_len]);
                b.play(&w_prep, true);
                b.free_n(&p_sw);
            }
            // l_sw_pad is already |0> after Step 6a unwind -> free BEFORE d_hi allocation (-23 Q FREE!)
            b.free_n(&l_sw_pad);
            e_ky
        };

        // 6b. Wave 5 (cap < 680): d_hi = e_ky directly + ge_const_cubes_mcx (ZERO top, ZERO ge_chain)!
        if ulow && q0_bits >= 8 {
            if let Some(gt) = g_tmp_opt { b.free(gt); }
            let d_hi = e_ky;
            let d_full = [&p_reg[..128], &d_hi].concat();
            let borrow_s6b = free_h_s46 || (cap <= 657 && b_sw_ext.is_some());
            let p_sw_owned = if borrow_s6b {
                b.alloc_n(extra_pool(b, budget, 0, 64))
            } else {
                b.alloc_n(extra_pool(b, budget, 0, 64).max(if cap <= 657 { 1 } else { 2 }))
            };
            let mut p_sw = p_sw_owned.clone();
            if free_h_s46 {
                // l_gap == 1: p_reg[128] is guaranteed |0> before the Step 6b swap!
                p_sw.push(p_reg[128]);
            } else if borrow_s6b {
                p_sw.push(b_sw_ext.unwrap());
            }
            if compact_gap {
                div_rem_inplace_gated_inv(b, &d_full, &r_sl, q0_bits, None, c0, c0, &[h_s5], &dirty_d);
            } else {
                div_rem_nr_inplace_inv(b, &d_full, &r_sl, q0_bits, c0, h_s5, &p_sw, &dirty_d);
            }
            b.free_n(&p_sw_owned);

            let lzt_max = (q0_bits - 1).min(30);
            if cap < 665 || (ulow && low_lambda_mode()) {
                let cmp_opt = if borrow_s6b { None } else { Some(b.alloc()) };
                let cmp = cmp_opt.unwrap_or_else(|| if free_h_s46 { h_s5 } else { b_sw_ext.unwrap() });
                if !compact_gap { b.swap(p_reg[128], d_hi[0]); }
                for m in 1..=lzt_max {
                    let hi = &q_sl[128 - m..128];
                    for &q in hi { b.x(q); }
                    mcx_dirty(b, hi, cmp, &dirty_l);
                    for &q in hi { b.x(q); }
                    cswap_bit(b, cmp, p_reg[128 + m], d_hi[m]);
                    for &q in hi { b.x(q); }
                    mcx_dirty(b, hi, cmp, &dirty_l);
                    for &q in hi { b.x(q); }
                }
                if let Some(c) = cmp_opt { b.free(c); }
            } else {
                let lzt_w = if lzt_max <= 7 { 3usize } else if lzt_max <= 15 { 4usize } else { 5usize };
                let lzt = b.alloc_n(lzt_w);
                let cmp = b.alloc();
                b.begin();
                clz_probe(b, &q_sl, &lzt, lzt_max, cmp, &dirty_l);
                let clz_rec = b.end();
                b.play(&clz_rec, false);
                b.swap(p_reg[128], d_hi[0]);
                for m in 1..=lzt_max {
                    ge_const_cubes_mcx(b, &lzt, m, cmp, &[], &dirty_l);
                    cswap_bit(b, cmp, p_reg[128 + m], d_hi[m]);
                    ge_const_cubes_mcx(b, &lzt, m, cmp, &[], &dirty_l);
                }
                b.play(&clz_rec, true);
                b.free(cmp);
                b.free_n(&lzt);
            }
            b.free_n(&d_hi[usize::from(compact_gap)..]);
            if free_h_s46 { h = b.alloc(); }
        } else {
            // The inverse consumes the quotient in place. Its wires
            // become the high dividend, already aligned for the prefix swap.
            let lzt_max = q0_bits;
            let top = b.alloc();
            let d_hi = [&e_ky[..], &[top]].concat();
            let d_full = [&p_reg[..128], &d_hi].concat();
            let p_sw = b.alloc_n(extra_pool(b, budget, 0, 256).max(2));
            div_rem_nr_inplace_inv(b, &d_full, &r_sl, q0_bits, c0, h, &p_sw, &dirty_d);
            b.free_n(&p_sw);

            let path = b.alloc_n(lzt_max);
            b.x(g_tmp);
            swap_zero_prefix(b, g_tmp, &q_sl, 0, &p_reg[128..128 + d_hi.len()], &d_hi, &path);
            b.x(g_tmp);
            b.free_n(&path);
            b.free_n(&d_hi);
            if let Some(gt) = g_tmp_opt { b.free(gt); }
        }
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
    f_self_dual_pl_ex(b, ring, p_reg, sign_lane, m_bit_out, sched, false);
}

pub fn f_self_dual_pl_ex(
    b: &mut B,
    ring: &[QubitId],  // len 256
    p_reg: &[QubitId], // len 259
    sign_lane: QubitId,
    m_bit_out: QubitId,
    sched: &[ColSpec],
    zero_refl: bool,
) {
    let mut q_reg: Vec<QubitId> = Vec::with_capacity(128);
    let prev_allow = b.allow_rec_free;
    b.allow_rec_free = true;
    let cap = lehmer_q_cap();
    let tie_cut = pl_tie_cut(cap);
    let k_cut = sched.iter().take_while(|cs| cs.ti <= tie_cut).count();

    // 1. Forward half H_pl:
    //    - standard: exact parity tie-breaker via sign_lane
    //    - zero_refl (sign_lane initialized to refl_x -> -1 Q GLOBAL!): ExactFromLane(ep) up to tie_cut, then Zero!
    let mut exact_par_fwd = if zero_refl && k_cut > 0 { Some(b.alloc()) } else { None };
    for (idx, cs) in sched.iter().enumerate() {
        let grow = cs.ti - q_reg.len();
        q_reg.extend(b.alloc_n(grow));
        if idx == 0 { b.x(q_reg[0]); }
        let tm = if !zero_refl {
            TieMode::ExactFromParity
        } else if idx < k_cut {
            TieMode::ExactFromLane(exact_par_fwd.unwrap())
        } else {
            TieMode::Zero
        };
        h_col_pl_mode(b, ring, &q_reg, p_reg, cs, sign_lane, None, tm);
        if zero_refl && k_cut > 0 && idx + 1 == k_cut {
            let t_cut = cs.ti;
            let ep = exact_par_fwd.take().unwrap();
            let c0 = b.alloc();
            let h = b.alloc();
            let y_cut: Vec<QubitId> = (0..t_cut).map(|k| ring[255 - k]).collect();
            let p_lp = b.alloc_n(extra_pool(b, lehmer_q_cap(), 5 * t_cut + 38, 32).max(1));
            b.begin();
            low_euclid_parity_probe(b, &q_reg[..t_cut], &y_cut, ep, c0, h, &p_lp, p_reg);
            let lp_rec = b.end();
            b.play(&lp_rec, true);
            b.free_n(&p_lp);
            b.free(h);
            b.free(c0);
            b.free(ep);
        }
    }

    // 2. Midpoint SWITCH_pl (unknown s_y; m_bit_out stays |0> and is reused directly as b_sw when cap < 680 & s_rel_lane -> -1 Q!)
    let last = sched.last().unwrap();
    let (sw_q0, sw_emax) = switch_pl_params(cap);
    let b_sw_reuse = if cap < 680 { Some(m_bit_out) } else { None };
    switch_midpoint_pl_ex(b, ring, &q_reg, p_reg, sign_lane, None, None, b_sw_reuse, sw_q0, sw_emax, last.tail);

    // 3. Inverse half H_pl^{-1} using m_bit_out directly as relative sign `s_rel_lane` (0 -> (ky - 1) & 1)!
    //    Single-probe exact parity thread `exact_par` covers all columns with `cs.ti <= tie_cut` using ONE probe!
    let mut exact_par_opt: Option<QubitId> = None;
    for (idx, cs) in sched.iter().enumerate().rev() {
        if k_cut > 0 && idx + 1 == k_cut {
            let t_cut = cs.ti;
            let ep = b.alloc();
            let c0 = b.alloc();
            let h = b.alloc();
            let y_cut: Vec<QubitId> = (0..t_cut).map(|k| ring[255 - k]).collect();
            let p_lp = b.alloc_n(extra_pool(b, lehmer_q_cap(), 5 * t_cut + 38, 32).max(1));
            low_euclid_parity_probe(b, &q_reg[..t_cut], &y_cut, ep, c0, h, &p_lp, p_reg);
            b.free_n(&p_lp);
            b.free(h);
            b.free(c0);
            exact_par_opt = Some(ep);
        }
        let tm = if idx < k_cut { TieMode::ExactFromLane(exact_par_opt.unwrap()) } else { TieMode::Zero };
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
    if let Some(ep) = exact_par_opt {
        b.free(ep);
    }
    assert!(q_reg.is_empty());

    // 4. Convert m_bit_out from (ky - 1) & 1 to m_bit = ((ky - 1) ^ s_y) & 1 = (j_mid - 1 + delta) & 1 (^ refl_x when zero_refl)!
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
    f_self_dual_pl_inv_ex(b, ring, p_reg, sign_lane, m_bit_out, sched, false);
}

pub fn f_self_dual_pl_inv_ex(
    b: &mut B,
    ring: &[QubitId],  // len 256
    p_reg: &[QubitId], // len 259
    sign_lane: QubitId,
    m_bit_out: QubitId,
    sched: &[ColSpec],
    zero_refl: bool,
) {
    let prev_allow = b.allow_rec_free;
    b.allow_rec_free = true;

    // Reverse of step 4: convert m_bit_out from m_bit to (ky - 1) & 1 = m_bit ^ sign_lane!
    b.cx(sign_lane, m_bit_out);

    // Reverse of step 3: forward play of inverse-half columns (uncomputes m_bit_out -> |0>!)
    let cap = lehmer_q_cap();
    let tie_cut = pl_tie_cut(cap);
    let k_cut = sched.iter().take_while(|cs| cs.ti <= tie_cut).count();
    let mut exact_par_opt = if k_cut > 0 { Some(b.alloc()) } else { None };
    let mut q_reg: Vec<QubitId> = Vec::with_capacity(128);
    for (idx, cs) in sched.iter().enumerate() {
        let grow = cs.ti - q_reg.len();
        q_reg.extend(b.alloc_n(grow));
        if idx == 0 { b.x(q_reg[0]); }
        let tm = if idx < k_cut { TieMode::ExactFromLane(exact_par_opt.unwrap()) } else { TieMode::Zero };
        h_col_pl_mode(b, ring, &q_reg, p_reg, cs, m_bit_out, Some(sign_lane), tm);
        if k_cut > 0 && idx + 1 == k_cut {
            let t_cut = cs.ti;
            let ep = exact_par_opt.take().unwrap();
            let c0 = b.alloc();
            let h = b.alloc();
            let y_cut: Vec<QubitId> = (0..t_cut).map(|k| ring[255 - k]).collect();
            let p_lp = b.alloc_n(extra_pool(b, lehmer_q_cap(), 5 * t_cut + 38, 32).max(1));
            b.begin();
            low_euclid_parity_probe(b, &q_reg[..t_cut], &y_cut, ep, c0, h, &p_lp, p_reg);
            let lp_rec = b.end();
            b.play(&lp_rec, true);
            b.free_n(&p_lp);
            b.free(h);
            b.free(c0);
            b.free(ep);
        }
    }

    // Reverse of step 2: exact inverse of switch_midpoint_pl
    let last = sched.last().unwrap();
    let (sw_q0, sw_emax) = switch_pl_params(cap);
    let b_sw_reuse = if cap < 680 { Some(m_bit_out) } else { None };
    b.begin();
    switch_midpoint_pl_ex(b, ring, &q_reg, p_reg, sign_lane, None, None, b_sw_reuse, sw_q0, sw_emax, last.tail);
    let sw_rec = b.end();
    b.play(&sw_rec, true);

    // Reverse of step 1: exact inverse of forward-half H_pl columns
    let mut exact_par_rev: Option<QubitId> = None;
    for (idx, cs) in sched.iter().enumerate().rev() {
        if zero_refl && k_cut > 0 && idx + 1 == k_cut {
            let t_cut = cs.ti;
            let ep = b.alloc();
            let c0 = b.alloc();
            let h = b.alloc();
            let y_cut: Vec<QubitId> = (0..t_cut).map(|k| ring[255 - k]).collect();
            let p_lp = b.alloc_n(extra_pool(b, lehmer_q_cap(), 5 * t_cut + 38, 32).max(1));
            low_euclid_parity_probe(b, &q_reg[..t_cut], &y_cut, ep, c0, h, &p_lp, p_reg);
            b.free_n(&p_lp);
            b.free(h);
            b.free(c0);
            exact_par_rev = Some(ep);
        }
        let tm = if !zero_refl {
            TieMode::ExactFromParity
        } else if idx < k_cut {
            TieMode::ExactFromLane(exact_par_rev.unwrap())
        } else {
            TieMode::Zero
        };
        b.begin();
        h_col_pl_mode(b, ring, &q_reg, p_reg, cs, sign_lane, None, tm);
        let rec = b.end();
        b.play(&rec, true);
        if idx == 0 { b.x(q_reg[0]); }
        let grow = cs.ti - cs.tprev;
        let new_len = q_reg.len() - grow;
        let freed = q_reg.split_off(new_len);
        b.free_n(&freed);
    }
    if let Some(ep) = exact_par_rev {
        b.free(ep);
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
    h_col_checkpoint(b, ring, q_reg, cs, sign_lane, dirty, &[]);
}

/// Step0 precision of an inverse column entered with `live` wires, after
/// c0, h and the acceptance bit.
fn col_w0_tab(cap: usize, live: usize, cs: &ColSpec) -> usize {
    let tprev = cs.tprev;
    let w0_max = lehmer_w0_max();
    let w0_floor = if tprev >= 126 { 21usize } else if tprev >= 124 { 22usize } else if tprev >= 122 { 23usize } else if tprev >= 116 { 24usize } else { w0_max };
    let extra_s0 = if tprev == 0 { cs.b_step } else { 0usize };
    (cap.saturating_sub(live + cs.q0_bits + extra_s0 + 13) / 2).max(w0_floor).min(w0_max)
}

pub(super) fn mid_words() -> bool {
    use_mid_schedule(lehmer_q_cap())
}

// In the second half of a staged pair S5 creates the matrix. Reserve
// its two leading coefficients and parity across the product. On the
// return trip the same wires supply them, so neither trip needs the
// Step 1.1 predictor. A larger checkpoint can also keep cp or q0.
fn h_col_checkpoint(
    b: &mut B, ring: &[QubitId], q_reg: &[QubitId], cs: &ColSpec,
    sign_lane: QubitId, dirty: &[QubitId], saved: &[QubitId],
) {
    use super::lehmer_inv::{
        stage5_reverse_euclid_uncompute,
        substep11_predict_for_map,
    };
    let (tprev, ti, b_step, w, q0_bits, m_lim, emax, tail) =
        (cs.tprev, cs.ti, cs.b_step, cs.w, cs.q0_bits, cs.m_lim, cs.emax, cs.tail);
    let a_len = 256 - tprev;
    let r_sl: Vec<QubitId> = ring[0..a_len].to_vec();
    let y_base: Vec<QubitId> = (0..tprev).map(|k| ring[255 - k]).collect();
    let q_sl: Vec<QubitId> = q_reg[0..ti].to_vec();

    let mut c0 = b.alloc();
    let mut h = b.alloc();
    let keep_digit = saved.len() == 3 * b_step + 2 + q0_bits;
    let step0_ok = if keep_digit { saved[3 * b_step + 1] } else { b.alloc() };
    let t0 = b.tof;

    let w0_tab = col_w0_tab(lehmer_q_cap(), b.live as usize, cs);
    let shared_guard = shared_step0_guard();
    let g0 = shared_guard;
    // Check if we can fuse S1.0 + S1.1 by computing u = top_prod(r_sl, tj, 256 - n) ONCE and reusing it!
    let cap_h = lehmer_q_cap();
    let common_pad_h = env_usize("LEHMER_COMMON_PAD", if lehmer_w9_3reg() { 25 } else { 28 });
    let common_n_h = (2 * b_step + common_pad_h).max(w + 6);
    // Normalization may shift out the full crossing digit. Preserve W0
    // below it even at early restarts. Only the high common_n_h bits
    // are passed to the following trial, whose scaling is unchanged.
    let pad = if tail_band() { 26 } else { 21 };
    let u_shared_n_h = common_n_h.max(q0_bits + pad);
    let mt_need_h = multithresh_min_need(b_step);
    let mt_need_nocp_h = multithresh_min_need_nocp(b_step);
    let fuse_base_ok = env_usize("LEHMER_FUSE_U", 1) != 0
        && tprev >= 1
        && b_step >= 2
        && cap_h >= 720
        && lehmer_local_tape_enabled()
        && !(b_step == 2 && m_lim == 3 && use_b2(tprev) && env_usize("LEHMER_B2_OFF", 0) == 0)
        && (b_step >= 6 || low_pareto() && b_step >= 4 || !compact_column(b_step, tprev, false));
    // step0_predict_q0_from_u allocates q0 + (w0_tab + shared_guard) + 8, while a_col/c_col/m_par_col/y_ovf are lent as clean pool.
    let step0_need_h = q0_bits + (w0_tab + shared_guard) + 10;
    let force_defer_cp = b_step >= 6 && env_usize("LEHMER_FORCE_DEFER_CP", 0) != 0;
    let smart_defer_cp = b_step >= 6 && env_usize("LEHMER_SMART_DEFER_CP", 1) != 0;
    let direct_inline_need = multithresh_direct_ac_need(b_step, true);
    let fuse_inline_ok = !force_defer_cp && {
        let live_after_u = b.live as usize + 4 * b_step + 1 + u_shared_n_h;
        let s11_need = common_n_h + mt_need_h.max(3 * b_step + m_lim + 2);
        let healthy_direct = !smart_defer_cp
            || live_after_u + common_n_h + direct_inline_need + 4 <= cap_h;
        fuse_base_ok && live_after_u + step0_need_h <= cap_h && live_after_u + s11_need <= cap_h && healthy_direct
    };
    let fuse_defer_cp_ok = !fuse_inline_ok && (b_step >= 6 || low_pareto() && b_step >= 4) && {
        let live_after_u = b.live as usize + 3 * b_step + 1 + u_shared_n_h;
        // The packed path uses the two output coefficients during
        // cleanup. Other compact trials reserve both coefficients.
        let compact = b.stage_words && (low_pareto() || staged_v4() && (750..=795).contains(&cap_h));
        let trial = if compact && tail_band() && (5..=14).contains(&b_step) {
            super::lehmer_inv::packed_space(b_step)
        } else if compact { 3 * b_step + m_lim + 3 } else { mt_need_nocp_h + 4 };
        let s11_need = common_n_h + trial;
        fuse_base_ok && live_after_u + step0_need_h <= cap_h && live_after_u + s11_need <= cap_h
    };
    let fuse_u_s10_s11 = fuse_inline_ok || fuse_defer_cp_ok;
    b.col_sig = (Vec::new(), Vec::new());

    let (y_ovf, y_sl, a_col, c_col, m_par_col, cp) = if !saved.is_empty() {
        let y_ovf = b.alloc_n(b_step);
        let y_sl = [&y_base[..], &y_ovf].concat();
        let a_col = saved[..b_step].to_vec();
        let c_col = saved[b_step..2 * b_step].to_vec();
        let m_par_col = saved[2 * b_step];
        let q0 = if keep_digit {
            b.col_sig.0.push(0);
            saved[3 * b_step + 2..].to_vec()
        } else {
            assert!(tprev > 0 && w0_tab == 26);
            b.col_sig.0.extend([1, w0_tab as u64]);
            let q0 = b.alloc_n(q0_bits);
            let u_shared = b.alloc_n(u_shared_n_h);
            let pool = b.alloc_n(extra_pool(b, cap_h, 0, u_shared_n_h + 8));
            b.begin();
            top_prod_min_rows(b, &u_shared, &r_sl, &q_sl[..tprev], 256 - u_shared_n_h, false, c0, h, &pool, dirty);
            let u_rec = b.end_fresh_word(&u_shared);
            b.ledger(1);
            b.play(&u_rec, false);
            b.ledger(1);
            b.free_n(&pool);
            let work = b.alloc_n(extra_pool(b, cap_h, w0_tab + shared_guard + 8, 400));
            b.ledger(2);
            b.begin();
            step0_predict_q0_from_u(b, &r_sl, &y_base, &q_sl[tprev..], &q_sl[..tprev],
                &u_shared, ti, w0_tab, &q0, step0_ok, c0, h, &[&work[..], &y_ovf].concat(), dirty);
            let digit = b.end_fresh_word(&[&q0[..], &[step0_ok]].concat());
            b.play(&digit, false);
            b.ledger(2);
            b.free_n(&work);
            b.ledger(1);
            b.play(&u_rec, true);
            b.ledger(1);
            b.free_n(&u_shared);
            q0
        };
        let n = tprev.max(1);
        let bank = b.alloc_n(extra_pool(b, cap_h, 0, 256));
        b.ledger(3);
        step0_division(b, &y_sl, &q_sl[..n], &q0[..ti.min(q0_bits)], step0_ok, c0, h, &bank, dirty, &[], true);
        cswap_regs(b, step0_ok, &y_sl[..n], &q_sl[..n]);
        for k in n..ti { b.swap(y_sl[k], q_sl[k]); }
        b.ledger(3);
        b.free_n(&bank);
        if !keep_digit { b.free_n(&q0); }
        let cp = if !keep_digit {
            assert_eq!(saved.len(), 2 * b_step + 1);
            b.ledger(4);
            let cp = b.alloc_n(b_step);
            b.begin();
            b.cx(step0_ok, m_par_col);
            uncompute_ac_from_bd(b, &[], &cp, &a_col, &c_col, m_par_col, step0_ok, m_lim, c0, h, &[], dirty);
            b.cx(step0_ok, m_par_col);
            let producer = b.end_fresh_word(&cp);
            b.play(&producer, false);
            b.ledger(4);
            cp
        } else { saved[2 * b_step + 1..3 * b_step + 1].to_vec() };
        (y_ovf, y_sl, a_col, c_col, m_par_col, cp)
    } else if fuse_u_s10_s11 {
        let b_len = tprev;
        let defer_cp = fuse_defer_cp_ok;
        b.col_sig.0.extend([1, w0_tab as u64]);
        b.col_sig.1.extend([10, u64::from(defer_cp)]);
        let y_ovf = b.alloc_n(b_step);
        let mut y_sl: Vec<QubitId> = Vec::with_capacity(ti);
        y_sl.extend_from_slice(&y_base);
        y_sl.extend_from_slice(&y_ovf);
        let a_col = b.alloc_n(b_step);
        let c_col = b.alloc_n(b_step);
        let m_par_col = b.alloc();
        let cp_inline = if defer_cp { vec![] } else { b.alloc_n(b_step) };
        let u_shared = b.alloc_n(u_shared_n_h);

        let pool_u_n = extra_pool(b, cap_h, 0, u_shared_n_h + 8);
        let pool_u = b.alloc_n(pool_u_n);
        b.begin();
        top_prod_min_rows(b, &u_shared, &r_sl, &q_sl[..b_len], 256 - u_shared_n_h, false, c0, h, &pool_u, dirty);
        let u_rec = b.end_fresh_word(&u_shared);
        b.ledger(1);
        b.play(&u_rec, false);
        b.ledger(1);
        b.free_n(&pool_u);

        let q0 = b.alloc_n(q0_bits);
        let y_ref = &q_sl[b_len..];
        let fused_u_res = w0_tab + shared_guard + 8;
        let p_q0 = b.alloc_n(extra_pool(b, cap_h, fused_u_res, 400));
        // a_col, c_col, cp_inline, m_par_col, y_ovf are all |0> during Step 0 — lend them as free carry pool!
        let p_q0_lent = [&p_q0[..], &a_col, &c_col, &cp_inline, &[m_par_col], &y_ovf].concat();
        b.ledger(2);
        if b.stage_words { b.begin(); }
        step0_predict_q0_from_u(
            b, &r_sl, &y_base, y_ref, &q_sl[..b_len], &u_shared, ti, w0_tab, &q0, step0_ok, c0, h, &p_q0_lent, dirty,
        );
        if b.stage_words {
            let q0_word = b.end_fresh_word(&[&q0[..], &[step0_ok]].concat());
            b.play(&q0_word, false);
        }
        b.free_n(&p_q0);
        b.ledger(2);

        let p_adv = b.alloc_n(extra_pool(b, cap_h, 0, 256).max(1));
        let mut p_adv_lent = [&p_adv[..], &a_col, &c_col, &cp_inline, &[m_par_col]].concat();
        if b.stage_words && tail_band() {
            // Step 0 reads t_j below tprev. Its unused extension
            // stays zero until the matrix trial starts.
            p_adv_lent.extend_from_slice(&q_sl[b_len..]);
        }
        b.ledger(3);
        step0_division(b, &y_sl, &q_sl[..b_len], &q0[..ti.min(q0_bits)], step0_ok, c0, h, &p_adv_lent, dirty, &[], true);
        b.ledger(3);
        b.free_n(&p_adv);
        b.free_n(&q0);

        // Run S1.1 BEFORE cswap(step0_ok, y_sl, q_sl): q_sl holds t_j (matching u_shared!), y_sl holds t_{j+1}!
        b.ledger(4);
        let u_for_s11 = &u_shared[u_shared_n_h - common_n_h..];
        if b.stage_words { b.begin(); }
        let (retired, transpose) = common_trial_with_u(
            b, &r_sl, &q_sl, &y_sl, u_for_s11, b_step, m_lim,
            step0_ok, &a_col, &c_col, &cp_inline, m_par_col, c0, h, dirty,
        );

        if b.stage_words {
            let matrix = b.end_fresh_word(&[&a_col[..], &c_col, &cp_inline, &[m_par_col]].concat());
            b.play(&matrix, false);
        }
        let pool_u_rev = b.alloc_n(pool_u_n);
        assert_eq!(pool_u_rev, pool_u);
        if retired {
            b.close_after_trial(&u_rec, &u_shared[..u_shared_n_h - common_n_h]);
        } else {
            b.play(&u_rec, true);
        }
        b.free_n(&pool_u_rev);
        b.ledger(4);
        b.free_n(&u_shared);

        cswap_regs(b, step0_ok, &y_sl[..tprev], &q_sl[..tprev]);
        for k in tprev..ti { b.swap(y_sl[k], q_sl[k]); }
        b.ledger(4);
        let cp = if defer_cp {
            let cp = b.alloc_n(b_step);
            let pair_cp = b.stage_words && staged_v4();
            if pair_cp { b.begin(); }
            b.cx(step0_ok, m_par_col);
            uncompute_ac_from_bd(b, &[], &cp, &a_col, &c_col, m_par_col, step0_ok, m_lim, c0, h, &[], dirty);
            b.cx(step0_ok, m_par_col);
            if pair_cp {
                let cp_rec = b.end_fresh_word(&cp);
                b.play(&cp_rec, false);
            }
            cp
        } else {
            cp_inline
        };
        if transpose {
            for (&x, &y) in a_col.iter().zip(&cp) { b.swap(x, y); }
        }
        b.ledger(4);
        (y_ovf, y_sl, a_col, c_col, m_par_col, cp)
    } else {
    b.ledger(2);
    let mut y_ovf = if tprev == 0 { b.alloc_n(b_step) } else { vec![] };
    {
        let b_len = tprev.max(1);
        let cap = lehmer_q_cap();
        let use_zero_q0_inv = if cap < 680 && b_step == 1 && tprev >= 1 {
            let live0 = b.live as usize;
            let w0_fit0 = cap.saturating_sub(live0 + q0_bits + 13) / 2;
            let exact_base0 = live0 + q0_bits + a_len.saturating_sub(tprev) + 8;
            let exact_top0 = cap.saturating_sub(exact_base0).min(25);
            let fused0_fits = w0_fit0 >= if low_lambda_mode() { 20 } else { 18 };
            let use_exact0 = tprev >= 118 && !fused0_fits && exact_top0 >= 18 && exact_top0 >= q0_bits + 2;
            let single_w_min = single_w_min_for_cap(tprev);
            let single_overrides_compact0 = tprev >= 95 && live0 + 48 > cap && !(cap < 680 && low_lambda_mode());
            let compact0_fits = !single_overrides_compact0 && compact_width(live0 + q0_bits, tprev, b_step, q0_bits, w0_tab).is_some();
            let single_fits0 = tprev >= 95 && !use_exact0 && (live0 + q0_bits + 3 + single_w_min) <= cap;
            !fused0_fits && !compact0_fits && !use_exact0 && !single_fits0
        } else {
            false
        };
        if use_zero_q0_inv && stream_digits(cap, tprev, b.live as usize) {
            b.col_sig.0.push(2);
            let extra = b.alloc_n(cap - b.live as usize);
            let work = [&[c0, h][..], &extra].concat();
            let cut = tprev.saturating_sub(52);
            let k = if tprev < 118 { 16 } else if cap >= 655 { 11 } else { 13 };
            streamed_step0(b, &r_sl, &y_base[cut..], &q_sl[cut..], step0_ok, false, k, &work, dirty);
            streamed_step0(b, &r_sl, &y_base, &q_sl, step0_ok, true, k, &work, dirty);
            let y_full = [&y_base[..], &[c0]].concat();
            cswap_regs(b, step0_ok, &y_full, &q_sl);
            b.free_n(&extra);
        } else if use_zero_q0_inv {
            b.col_sig.0.extend([3, (cap - b.live as usize) as u64]);
            let head_raw = cap.saturating_sub(b.live as usize);
            let free_h_z0 = cap < 663 && head_raw <= 13;
            if free_h_z0 { b.free(h); }
            let live0 = b.live as usize;
            let head_z0_base = cap.saturating_sub(live0);
            let use_zero_lzt = free_h_z0 && cap <= 658 && (head_z0_base <= 11 || (head_z0_base <= 12 && tprev == 127));
            let free_c0_z0 = free_h_z0 && use_zero_lzt && cap <= 654 && head_z0_base <= 10;
            if free_c0_z0 { b.free(c0); }
            let h_z0 = if free_h_z0 { c0 } else { h };
            let head_z0 = head_z0_base + usize::from(free_c0_z0);
            let lzt_w = if use_zero_lzt { 1usize } else if low_lambda_mode() && head_z0 >= 18 { 5usize } else if head_z0 >= 12 { 4usize } else { 3usize };
            let w_raw = head_z0.saturating_sub(if use_zero_lzt { 4 } else { 4 + lzt_w });
            let use_zoom = use_zero_lzt || w_raw < (if low_lambda_mode() { 22 } else if cap <= 658 { 15 } else { 13 }) || (tprev == 117 && w_raw < 21);
            let use_zero_yhi = !use_zero_lzt && use_zoom && head_z0 <= 15;
            let use_zero_q0msb = use_zero_yhi && free_h_z0;
            let w_cap_def = if low_lambda_mode() { if use_zoom { 12usize } else { 24usize } } else if cap >= 673 { 21usize } else if cap <= 658 && head_z0 >= 28 { 19usize } else { 17usize };
            // At tprev == 117, >= 21 bits clears Shot 15; when zooming, w_acc = 12 gives 23 bits + frees carry pool p_z0!
            let w_cap = if tprev == 117 {
                if use_zoom { 12usize } else { 24usize }
            } else {
                env_usize("LEHMER_Z0_WCAP", w_cap_def)
            };
            let z0_fixed = if use_zero_lzt {
                5usize
            } else if use_zero_q0msb {
                3 + lzt_w
            } else if use_zero_yhi {
                4 + lzt_w
            } else if use_zoom {
                5 + lzt_w
            } else {
                4 + lzt_w
            };
            let w_acc = if use_zoom {
                w_cap.min(head_z0.saturating_sub(z0_fixed)).max(4)
            } else {
                w_cap.min(w_raw).max(8)
            };
            let lzt_cap_def = if low_lambda_mode() { if lzt_w >= 5 { if tprev >= 118 { 18usize } else { 17usize } } else { 15usize } } else if cap >= 673 { 15usize } else if cap >= 669 { 14usize } else { 12usize };
            let lzt_cap = if use_zero_lzt {
                if tprev <= 117 { 14usize } else { env_usize("LEHMER_Z0_LZT", lzt_cap_def) }
            } else {
                let cap_early = if lzt_w >= 5 { 21usize } else { 15usize };
                ((1usize << lzt_w) - 1).min(if tprev <= 117 { cap_early } else { env_usize("LEHMER_Z0_LZT", lzt_cap_def) })
            };
            let base_erase_slots = (w_acc + 1 - usize::from(use_zero_yhi)) + usize::from(use_zoom);
            let max_lzt_2pass = if base_erase_slots >= 4 {
                (2 * (base_erase_slots - 2)).max(base_erase_slots)
            } else {
                base_erase_slots
            };
            let lzt_max = if use_zero_lzt || free_h_z0 {
                lzt_cap.min(tprev.saturating_sub(1))
            } else {
                lzt_cap.min(max_lzt_2pass).min(tprev.saturating_sub(1))
            };

            let y_ovf_z0 = b.alloc();
            let mut y_full: Vec<QubitId> = Vec::with_capacity(ti);
            y_full.extend_from_slice(&y_base);
            y_full.push(y_ovf_z0);
            if use_zero_lzt {
                let eq_l = b.alloc();
                let y_hi = b.alloc();
                let zoom = b.alloc();
                let acc = b.alloc_n(w_acc + 1);
                let prec_p1 = if w_acc <= 5 && w_acc >= 4 {
                    (4 * w_acc - 6).min(22)
                } else if w_acc <= 8 && w_acc >= 4 {
                    (3 * w_acc - 4).min(22).max(2 * w_acc - 2)
                } else {
                    (2 * w_acc - 1).min(28)
                };
                let cut = tprev.saturating_sub(prec_p1 + lzt_max + 14);
                let c0_opt = if free_c0_z0 { None } else { Some(c0) };
                step0_zero_q0_bezout_zero_lzt_p1(
                    b, &r_sl, &y_full[cut..], &q_sl[cut..], lzt_max, eq_l, step0_ok,
                    w_acc, cut, y_hi, &acc, zoom, c0_opt, dirty,
                );
                step0_zero_q0_bezout_zero_lzt_p3(
                    b, &r_sl, &y_full, &q_sl, lzt_max, eq_l, step0_ok,
                    w_acc, y_hi, &acc, zoom, c0_opt, dirty,
                );
                b.free_n(&acc);
                b.free(zoom);
                b.free(y_hi);
                b.free(eq_l);
            } else {
                let lzt = b.alloc_n(lzt_w);
                let q0_msb_opt = if use_zero_q0msb { None } else { Some(b.alloc()) };
                let y_hi_opt = if use_zero_yhi { None } else { Some(b.alloc()) };
                let zoom = if use_zoom { Some(b.alloc()) } else { None };
                let acc = b.alloc_n(w_acc + 1);
                let p_z0 = b.alloc_n(extra_pool(b, cap, 0, 64));
                let clz_tmp = y_hi_opt.unwrap_or(acc[0]);

                b.begin();
                clz_probe(b, &q_sl[..tprev], &lzt, lzt_max, clz_tmp, dirty);
                let clz_rec = b.end();
                b.play(&clz_rec, false);

                if !use_zoom && !free_h_z0 {
                    let y_hi = y_hi_opt.unwrap();
                    let q0_msb = q0_msb_opt.unwrap();
                    // 2-call INV Zero-q0: only 2 fwd calls instead of 3 (-33% top_prod_acc!)
                    step0_zero_q0_bezout_fwd(
                        b, &r_sl, &y_full, &q_sl, &lzt, lzt_max, Some(q0_msb), None,
                        w_acc, 0, Some(y_hi), &acc, None, c0, h_z0, &p_z0, dirty,
                    );
                    step0_zero_q0_bezout_test_ok(
                        b, &r_sl, &y_full, &q_sl, &lzt, lzt_max, step0_ok,
                        w_acc, 0, Some(y_hi), &acc, None, c0, h_z0, &p_z0, dirty,
                    );
                    b.x(step0_ok);
                    b.begin();
                    step0_zero_q0_bezout_fwd(
                        b, &r_sl, &y_full, &q_sl, &lzt, lzt_max, Some(q0_msb), Some(step0_ok),
                        w_acc, 0, Some(y_hi), &acc, None, c0, h_z0, &p_z0, dirty,
                    );
                    let reject_rec = b.end();
                    b.play(&reject_rec, true);
                    b.x(step0_ok);

                    step0_zero_q0_bezout_erase_only(
                        b, &y_full, &q_sl, &lzt, lzt_max, q0_msb, step0_ok,
                        y_hi, &acc, c0, h_z0, &p_z0, dirty,
                    );
                } else {
                    let prec_p1 = if use_zoom {
                        if w_acc <= 8 && w_acc >= 4 { (3 * w_acc - 4).min(22).max(2 * w_acc - 2) } else { (2 * w_acc - 1).min(28) }
                    } else {
                        w_acc
                    };
                    let cut = tprev.saturating_sub(prec_p1 + lzt_max + 14);
                    b.begin();
                    step0_zero_q0_bezout_fwd(
                        b, &r_sl, &y_full[cut..], &q_sl[cut..], &lzt, lzt_max, q0_msb_opt, None,
                        w_acc, cut, y_hi_opt, &acc, zoom, c0, h_z0, &p_z0, dirty,
                    );
                    let bs_rec = b.end();
                    b.play(&bs_rec, false);
                    step0_zero_q0_bezout_test_ok(
                        b, &r_sl, &y_full[cut..], &q_sl[cut..], &lzt, lzt_max, step0_ok,
                        w_acc, cut, y_hi_opt, &acc, zoom, c0, h_z0, &p_z0, dirty,
                    );
                    b.play(&bs_rec, true);

                    step0_zero_q0_bezout_advance_and_erase(
                        b, &r_sl, &y_full, &q_sl, &lzt, lzt_max, q0_msb_opt, step0_ok,
                        w_acc, y_hi_opt, &acc, zoom, c0, h_z0, &p_z0, dirty,
                    );
                }

                b.play(&clz_rec, true);
                b.free_n(&p_z0);
                b.free_n(&acc);
                if let Some(z) = zoom { b.free(z); }
                if let Some(yh) = y_hi_opt { b.free(yh); }
                if let Some(qm) = q0_msb_opt { b.free(qm); }
                b.free_n(&lzt);
            }
            cswap_regs(b, step0_ok, &y_full, &q_sl);
            b.free(y_ovf_z0);
            if free_c0_z0 { c0 = b.alloc(); }
            if free_h_z0 { h = b.alloc(); }
        } else {
            let q0 = b.alloc_n(q0_bits);
            let y_ref = if tprev == 0 { &y_ovf[..] } else { &q_sl[b_len..] };
            let compact = compact_width(b.live as usize, tprev, b_step, q0_bits, w0_tab);
            let w0_fit = cap.saturating_sub(b.live as usize + 13) / 2;
            let exact_base = b.live as usize + a_len.saturating_sub(tprev) + 8;
            let exact_top = cap.saturating_sub(exact_base).min(25);
            let exact_min_top = if cap < 700 { 18usize } else { 20usize };
            let w0_floor = if cap < 700 { 12usize } else { 16usize };
            let use_exact = cap < 720
                && tprev >= 118
                && w0_fit < 18
                && exact_top >= exact_min_top
                && exact_top >= q0_bits + 2;
            let w0 = if cap < 720 && !use_exact {
                w0_tab.min(w0_fit).max(w0_floor)
            } else {
                w0_tab
            };
            let fused_res = 2 * (w0 + g0) + 9;
            let use_fused = !use_exact && (cap >= 720 || ((b.live as usize + fused_res) <= cap && !(cap < 680 && low_lambda_mode() && w0 < 20)));
            let nr_res = if (b.live as usize + 12 + 2 * (w0 + g0)) <= cap { 12usize } else { 9usize };
            let c_floor = env_usize("LEHMER_COMPACT_FLOOR", 22);
            let narrow_compact = compact.map_or(w0_fit < c_floor, |cw| cw < c_floor);
            let single_t_min = if cap < 680 { 95usize } else { 110usize };
            let single_force_ll = cap < 680 && low_lambda_mode() && b_step == 1 && tprev >= 95
                && !use_exact && !use_fused && compact.is_none()
                && cap.saturating_sub(b.live as usize + 3) >= 17;
            let single = single_force_ll || (b_step == 1 && (
                (cap < single_cap_threshold() && tprev >= single_t_min
                    && b.live as usize - q0_bits + 2 * 16 + 16 > cap && !use_exact
                    && !(cap < 680 && low_lambda_mode() && compact.is_some()))
                || (cap >= 690 && cap < 720 && tprev >= 110 && narrow_compact && b.live as usize + 20 <= cap)
            ));
            let prefer_exact = cap >= 690 && cap < 720 && use_exact && narrow_compact;
            // Run Step0 at full width even when keeping U through
            // the trial would crowd out its quotient history. Releasing
            // U before the advance leaves the entire bank for division.
            let separate_u = staged_v4() && (750..=850).contains(&cap)
                && tprev != 0 && (b_step >= 6 || (cap < 765 && b_step >= 4)) && w0 == 26
                && b.live as usize + u_shared_n_h + w0 + shared_guard + 8 <= cap;
            b.col_sig.0.extend(if separate_u {
                [1, w0 as u64]
            } else if single {
                [4, 0]
            } else if let Some(width) = compact.filter(|_| !prefer_exact) {
                [5, width as u64]
            } else if use_fused {
                [6, w0 as u64]
            } else if use_exact {
                [7, exact_top as u64]
            } else {
                [8, w0 as u64]
            });
            if separate_u {
                let u = b.alloc_n(u_shared_n_h);
                let pool = b.alloc_n(extra_pool(b, cap, 0, u_shared_n_h + 8));
                b.begin();
                top_prod_min_rows(b, &u, &r_sl, &q_sl[..b_len], 256 - u.len(), false, c0, h, &pool, dirty);
                let product = b.end_fresh_word(&u);
                b.play(&product, false);
                b.free_n(&pool);
                let work = b.alloc_n(extra_pool(b, cap, w0 + shared_guard + 8, 400));
                b.begin();
                step0_predict_q0_from_u(b, &r_sl, &y_base, y_ref, &q_sl[..b_len],
                    &u, ti, w0, &q0, step0_ok, c0, h, &work, dirty);
                let digit = b.end_fresh_word(&[&q0[..], &[step0_ok]].concat());
                b.play(&digit, false);
                b.free_n(&work);
                b.play(&product, true);
                b.free_n(&u);
            } else if single {
                step0_single(b, &r_sl, &y_base, y_ref, &q_sl[..b_len], &q0, step0_ok, c0, h, dirty);
            } else if let Some(width) = compact.filter(|_| !prefer_exact) {
                step0_compact(b, &r_sl, &y_base, y_ref, &q_sl[..b_len], width, &q0, step0_ok, c0, h, dirty);
            } else if use_fused {
                let p_q0 = b.alloc_n(extra_pool(b, cap, fused_res, 128));
                step0_predict_q0_fused(
                    b, &r_sl, &y_base, y_ref, &q_sl[..b_len], ti, w0, &q0, step0_ok, c0, h, &p_q0, dirty,
                );
                b.free_n(&p_q0);
            } else {
                if use_exact {
                    step0_exact_q0(b, &r_sl, &y_base, &q_sl[..b_len], &q0, None, false, exact_top, c0, h, dirty);
                } else {
                    let p_q0 = b.alloc_n(extra_pool(b, cap, nr_res + 2 * (w0 + g0), 128));
                    step0_predict_q0(b, &r_sl, &y_base, &q_sl[..b_len], w0, &q0, None, false, c0, h, &p_q0, dirty);
                    b.free_n(&p_q0);
                }
                let p_ck = b.alloc_n(extra_pool(b, cap, 7, 128));
                check_t_next0_fits_inplace(b, &y_base, y_ref, &q_sl[..b_len], &q0, ti, step0_ok, c0, h, &p_ck, dirty);
                b.free_n(&p_ck);
            }
            if tprev >= 1 {
                let y_loc = b.alloc_n(b_step);
                let mut y_full: Vec<QubitId> = Vec::with_capacity(ti);
                y_full.extend_from_slice(&y_base);
                y_full.extend_from_slice(&y_loc);
                let p_adv = b.alloc_n(extra_pool(b, cap, 0, 256).max(1));
                if use_fused {
                    step0_division(b, &y_full, &q_sl[..b_len], &q0[..ti.min(q0_bits)], step0_ok, c0, h, &p_adv, dirty, &[], true);
                } else if cap >= 680 || (b.live as usize + q0_bits + 2) <= cap + p_adv.len() {
                    div_rem_nr_inv(b, &y_full, &q_sl[..b_len], &q0, Some(step0_ok), c0, h, &p_adv, dirty);
                } else {
                    div_rem_inv(b, &y_full, &q_sl[..b_len], &q0, Some(step0_ok), c0, h, &p_adv, dirty);
                }
                cswap_regs(b, step0_ok, &y_full[..tprev], &q_sl[..tprev]);
                for k in tprev..ti { b.swap(y_full[k], q_sl[k]); }
                b.free_n(&p_adv);
                b.free_n(&y_loc);
            } else {
                let mut y_full: Vec<QubitId> = Vec::with_capacity(ti);
                y_full.extend_from_slice(&y_base);
                y_full.extend_from_slice(&y_ovf);
                let p_adv = b.alloc_n(extra_pool(b, cap, 0, 256).max(1));
                if use_fused {
                    step0_division(b, &y_full, &q_sl[..b_len], &q0[..ti.min(q0_bits)], step0_ok, c0, h, &p_adv, dirty, &[], true);
                } else if cap >= 680 || (b.live as usize + q0_bits + 2) <= cap + p_adv.len() {
                    div_rem_nr_inv(b, &y_full, &q_sl[..b_len], &q0, Some(step0_ok), c0, h, &p_adv, dirty);
                } else {
                    div_rem_inv(b, &y_full, &q_sl[..b_len], &q0, Some(step0_ok), c0, h, &p_adv, dirty);
                }
                cswap_regs(b, step0_ok, &y_full[..b_len], &q_sl[..b_len]);
                for k in b_len..ti { b.swap(y_full[k], q_sl[k]); }
                b.free_n(&p_adv);
            }
            if !single && compact.is_none() && !use_fused {
                b.x(step0_ok);
                if use_exact {
                    step0_exact_q0(b, &r_sl, &y_base, &q_sl[..b_len], &q0, Some(step0_ok), true, exact_top, c0, h, dirty);
                } else {
                    let p_q0 = b.alloc_n(extra_pool(b, cap, nr_res + 2 * (w0 + g0), 128));
                    step0_predict_q0(b, &r_sl, &y_base, &q_sl[..b_len], w0, &q0, Some(step0_ok), true, c0, h, &p_q0, dirty);
                    b.free_n(&p_q0);
                }
                b.x(step0_ok);
            }
            b.free_n(&q0);
        }
    }
    let cap_inv = lehmer_q_cap();
    let defer_y_ovf_inv = b_step == 1 && cap_inv <= 658 && tprev >= 1;
    if tprev >= 1 && !defer_y_ovf_inv { y_ovf = b.alloc_n(b_step); }
    let mut y_sl: Vec<QubitId> = Vec::with_capacity(ti);
    b.ledger(2);
    y_sl.extend_from_slice(&y_base);
    if !defer_y_ovf_inv { y_sl.extend_from_slice(&y_ovf); }

    // === ULTRA-LEAN B == 1 FAST PATH FOR NO-PAYLOAD h_col_256 (1 single map_cp, ZERO Lehmer, ZERO Stage 5!) ===
    if b_step == 1 {
        assert!(tprev >= 1, "B=1 fast path requires tprev >= 1 (t_1 = 1 already has bit 0 set)");
        let tb1_s10 = b.tof;
        let free_step0_inv = defer_y_ovf_inv;
        if free_step0_inv {
            b.cx(q_sl[tprev], step0_ok);
            b.free(step0_ok);
        }
        let s0_inv = if free_step0_inv { q_sl[tprev] } else { step0_ok };
        let m_p = b.alloc();
        if defer_y_ovf_inv && (b.live as usize + 14) > cap_inv {
            b.free(h);
            b1_step_flag_ex(b, &r_sl, &y_base, &q_sl, s0_inv, m_p, None, c0, c0, dirty);
            h = b.alloc();
        } else if defer_y_ovf_inv {
            b1_step_flag_ex(b, &r_sl, &y_base, &q_sl, s0_inv, m_p, None, c0, h, dirty);
        } else if lehmer_q_cap() < 660 && (b.live as usize + 10) > lehmer_q_cap() {
            b.free(h);
            b1_step_flag(b, &r_sl, &y_sl, &q_sl, s0_inv, m_p, c0, c0, dirty);
            h = b.alloc();
        } else {
            b1_step_flag(b, &r_sl, &y_sl, &q_sl, s0_inv, m_p, c0, h, dirty);
        }

        let tb1_mp = b.tof;

        // Advance q_sl before the map and finish y_sl afterwards.
        {
            let cap = lehmer_q_cap();
            let ulow = cap < 680;
            let y_map: &[QubitId] = if defer_y_ovf_inv { &y_base } else { &y_sl };
            let emax_min = if cap >= 665 { 8usize } else { 5usize };
            let inv_need_zpad = if tprev == 124 {
                if cap == 657 { 12usize } else { 14usize }
            } else if tprev == 122 || tprev == 123 {
                11usize
            } else if tprev >= 126 && cap == 657 {
                9usize
            } else {
                10usize
            };
            let inv_ez_need = if inv_need_zpad <= 8 { 3usize } else { 4usize };
            let use_zero_ez_inv = cap <= 658 && ((b.live as usize - 1 + inv_ez_need + inv_need_zpad) > cap || (cap <= 653 && tprev >= 117));
            let free_h_map = if use_zero_ez_inv {
                (b.live as usize + 1 + emax.max(inv_need_zpad)) > cap
            } else {
                cap < 665 && (b.live as usize + 16) > cap
            };
            let (emax_sel, ez_w) = if use_zero_ez_inv {
                (emax.max(inv_need_zpad), 1usize)
            } else if free_h_map {
                let emax_head = cap.saturating_sub(b.live as usize);
                let emax_est = emax.min(emax_head.saturating_sub(2));
                let ezw = if emax_est <= 7 { 3usize } else if emax_est <= 15 { 4usize } else { 5usize };
                (emax, ezw)
            } else if ulow {
                let head = cap.saturating_sub(b.live as usize);
                let e5 = emax.min(head.saturating_sub(5));
                if e5 > 15 {
                    (e5, 5usize)
                } else {
                    let e4 = emax.min(15).min(head.saturating_sub(4));
                    if e4 >= 8 {
                        (e4, 4usize)
                    } else {
                        (emax.min(7).min(head.saturating_sub(3)).max(emax_min.min(7)), 3usize)
                    }
                }
            } else {
                (emax, 5usize)
            };
            if free_h_map {
                let p_pre = b.alloc_n(extra_pool(b, cap, 0, 128));
                cadd_fast(b, m_p, &q_sl, y_map, ti, c0, h, &p_pre, dirty);
                b.free_n(&p_pre);
                b.free(h);
            }
            let ez = b.alloc_n(ez_w);
            let tmp_opt = if ulow { None } else { Some(b.alloc()) };
            let g_and_opt = if ulow { None } else { Some(b.alloc()) };
            let one_opt = if ulow { None } else { Some(b.alloc()) };
            let emax_cap_w = if use_zero_ez_inv { 15usize } else { (1usize << ez_w) - 1 };
            let emax = if ulow && !free_h_map {
                emax_sel
            } else if ulow {
                emax_sel.min(emax_cap_w).min(cap.saturating_sub(b.live as usize).max(emax_min))
            } else {
                emax
            };
            let z_pad = b.alloc_n(emax);
            let full_pool = b.alloc_n(extra_pool(b, cap, 0, 512));
            let mut z_ext = Vec::with_capacity(a_len + emax);
            z_ext.extend_from_slice(&r_sl);
            z_ext.extend_from_slice(&z_pad);
            let mut map_dirty: Vec<QubitId> = dirty.to_vec();
            if map_dirty.len() < z_ext.len() + 2 && q_reg.len() > ti {
                map_dirty.extend_from_slice(&q_reg[ti..]);
            }

            if !free_h_map {
                cadd_fast(b, m_p, &q_sl, y_map, ti, c0, h, &full_pool, dirty);
            }
            if let Some(one) = one_opt { b.x(one); }
            b.x(m_p); // m_par = !m_p (1 if m==1, 0 if m==2)!
            let h_map = if free_h_map { c0 } else { h };
            let tmp_map = tmp_opt.unwrap_or(c0);
            if (652..=653).contains(&cap) && use_zero_ez_inv && emax < 14 {
                map_cp_chart(b, &z_ext, &q_sl, y_map, Some((s0_inv, m_p)),
                             (emax+4).min(15), c0, ez[0], &map_dirty);
            } else if use_zero_ez_inv {
                map_cp_zero_ez(b, &z_ext, &q_sl, y_map, ZeroEzAct::Single { act: s0_inv, m_par: m_p }, emax, tail, ez[0], c0, h_map, &full_pool, &map_dirty);
            } else if let (Some(one), Some(g_and)) = (one_opt, g_and_opt) {
                map_cp_bounded(b, &z_ext, &q_sl, y_map, tprev.max(1), &[one], m_p, s0_inv, emax, tail, &ez, tmp_map, g_and, c0, h_map, &full_pool, &map_dirty);
            } else {
                map_cp_bounded(b, &z_ext, &q_sl, y_map, tprev.max(1), &[], m_p, s0_inv, emax, tail, &ez, tmp_map, m_p, c0, h_map, &full_pool, &map_dirty);
            }
            b.x(m_p);
            if let Some(one) = one_opt { b.x(one); }
            if free_h_map || defer_y_ovf_inv {
                b.free_n(&full_pool);
                b.free_n(&z_pad);
                if let Some(one) = one_opt { b.free(one); }
                if let Some(g_and) = g_and_opt { b.free(g_and); }
                if let Some(t) = tmp_opt { b.free(t); }
                b.free_n(&ez);
                if free_h_map { h = b.alloc(); }
                if defer_y_ovf_inv {
                    y_ovf = b.alloc_n(1);
                    y_sl.extend_from_slice(&y_ovf);
                }
                let p_post = b.alloc_n(extra_pool(b, cap, 0, 128));
                b1_finish_cofactors(b, &y_sl, &q_sl, m_p, c0, h, &p_post, dirty);
                b.free_n(&p_post);
            } else {
                b1_finish_cofactors(b, &y_sl, &q_sl, m_p, c0, h, &full_pool, dirty);
                b.free_n(&full_pool);
                b.free_n(&z_pad);
                if let Some(one) = one_opt { b.free(one); }
                if let Some(g_and) = g_and_opt { b.free(g_and); }
                if let Some(t) = tmp_opt { b.free(t); }
                b.free_n(&ez);
            }
        }
        let tb1_map = b.tof;

        b.cx(s0_inv, sign_lane);
        b.cx(m_p, sign_lane);
        b.cx(y_sl[tprev], m_p);
        if !free_step0_inv {
            b.cx(q_sl[tprev], step0_ok);
        }
        b.free(m_p);
        if !free_step0_inv {
            b.free(step0_ok);
        }
        b.swap(y_ovf[0], ring[255 - tprev]);
        b.free_n(&y_ovf);
        b.free(h);
        b.free(c0);
        if std::env::var("LEHMER_PROF").is_ok() {
            eprintln!(
                "    [INV B=1 PROF tprev={}->{}] S1.0={} | mp={} map={} tail={} | TOTAL={}T(pk={})",
                tprev,
                ti,
                tb1_s10 - t0,
                tb1_mp - tb1_s10,
                tb1_map - tb1_mp,
                b.tof - tb1_map,
                b.tof - t0,
                b.peak
            );
        }
        return;
    }

    let a_col = b.alloc_n(b_step);
    let c_col = b.alloc_n(b_step);
    let m_par_col = b.alloc();
    b.ledger(4);
    let common_pad = env_usize("LEHMER_COMMON_PAD", if lehmer_w9_3reg() { 25 } else { 28 });
    let common_n = (2 * b_step + common_pad).max(w + 6);
    let common_fits = lehmer_local_tape_enabled()
        && b.live as usize + 2 * common_n + 7 * b_step + m_lim + 2 <= lehmer_q_cap();
    if b.stage_words { b.begin(); }
    let cp = if b_step == 2 && m_lim == 3 && use_b2(tprev) && env_usize("LEHMER_B2_OFF", 0) == 0 {
        b.col_sig.1.push(20);
        h_col_inv_b2(b, &r_sl, &y_sl, &q_sl, step0_ok, &a_col, &c_col, m_par_col, c0, h, dirty)
    } else if compact_column(b_step, tprev, false) && m_lim == m_lim_for_b(b_step)
        && !(b_step >= 6 && common_fits)
        && !(b.stage_words && b_step >= 4 && (low_pareto() || staged_v4() && (750..=780).contains(&cap_inv)))
        && short_predict_fits(b.live as usize, b_step, false)
    {
        b.col_sig.1.push(21);
        short_predict(b, &r_sl, &y_sl, &q_sl, false, step0_ok, &a_col, &c_col,
                      m_par_col, c0, h, dirty).2
    } else {
        let n = common_n;
        let mt_need = multithresh_min_need(b_step);
        let mt_nocp = multithresh_min_need_nocp(b_step);
        let cap = lehmer_q_cap();
        let common_inline_ok = lehmer_local_tape_enabled()
            && b.live as usize + b_step + 2 * n + mt_need.min(6 * b_step + m_lim + 2) <= cap
            && !(b_step >= 8 && 2 * n > 2 * w + 6
                && b.live as usize + b_step + 2 * n + mt_need > cap
                && b.live as usize + b_step + 2 * w + 2 + mt_need <= cap);
        let common_defer_cp_ok = !common_inline_ok && b_step >= 6
            && lehmer_local_tape_enabled()
            && b.live as usize + 2 * n + mt_nocp + 4 <= cap;
        if common_inline_ok {
            b.col_sig.1.push(22);
            let cp = b.alloc_n(b_step);
            common_trial(b, &r_sl, &y_sl, &q_sl, None, tprev, b_step, m_lim, n,
                         step0_ok, &a_col, &c_col, &cp, m_par_col, c0, h, dirty);
            cp
        } else if common_defer_cp_ok {
            b.col_sig.1.push(23);
            common_trial(b, &r_sl, &y_sl, &q_sl, None, tprev, b_step, m_lim, n,
                         step0_ok, &a_col, &c_col, &[], m_par_col, c0, h, dirty);
            let cp = b.alloc_n(b_step);
            b.cx(step0_ok, m_par_col);
            uncompute_ac_from_bd(b, &[], &cp, &a_col, &c_col, m_par_col, step0_ok, m_lim, c0, h, &[], dirty);
            b.cx(step0_ok, m_par_col);
            cp
        } else {
            let g_s11 = 2usize;
            let slim = staged_v4() && (750..=850).contains(&cap) && (b_step >= 6 || (cap < 765 && b_step >= 4));
            let cp = b.alloc_n(b_step);
            let lzt_hi = if lehmer_q_cap() >= 728 { 21usize } else { 19usize };
            let lzt_m = (if tprev < 64 { 22usize } else if tprev < 92 { 20usize } else { lzt_hi }).min(tprev.max(1).saturating_sub(1));
            let res_p1 = 2 * w + g_s11 + 6 * b_step + m_lim + 1;
            let res_uv = 2 * w + lzt_m + g_s11 + 11;
            let hist = super::lehmer_inv::history_width(b_step, m_lim);
            let with_hist = res_p1 + hist.saturating_sub(b_step);
            let reserve = if lehmer_local_tape_enabled()
                && b.live as usize + with_hist + b_step + 3 <= lehmer_q_cap()
            { with_hist } else { res_p1 };
            let p_s11 = b.alloc_n(if slim { 0 } else { extra_pool(b, cap, reserve.max(res_uv), 256).max(1) });
            b.col_sig.1.extend([24, (reserve == with_hist) as u64]);
            substep11_predict_for_map(
                b, &r_sl, &y_sl, &q_sl, tprev, ti, b_step, w, m_lim,
                step0_ok, &a_col, &c_col, &cp, m_par_col, c0, h, &p_s11, dirty,
            );
            b.free_n(&p_s11);
            cp
        }
    };
    if b.stage_words {
        let matrix = b.end_fresh_word(&[&a_col[..], &c_col, &cp, &[m_par_col]].concat());
        b.play(&matrix, false);
    }
    b.ledger(4);
    (y_ovf, y_sl, a_col, c_col, m_par_col, cp)
    };
    b.cx(m_par_col, sign_lane);

    {
        let ez = b.alloc_n(5);
        let tmp = b.alloc();
        let g_and = b.alloc();
        let y_pad = b.alloc_n(b_step);
        let z_pad = b.alloc_n(emax);
        let full_pool = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, 512));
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

        let y_ovf_idle = &y_sl[tprev.max(1)..];
        let mut pool_with_z = full_pool.clone();
        pool_with_z.extend_from_slice(&z_pad);
        let q_pre_pool = [&pool_with_z[..], &y_pad, y_ovf_idle].concat();
        b.ledger(5);
        scale_cofactors(b, &q_sl, &c_col, step0_ok, false, &ez, tmp, g_and, c0, h,
                        &q_pre_pool, &map_dirty, None);
        b.ledger(5);
        let mac_pool = [&pool_with_z[..], &ez, &[tmp, g_and], &y_pad, y_ovf_idle].concat();
        b.ledger(6);
        short_mac(b, &q_sl, &y_sl[..tprev.max(1)], &cp, false, c0, h, &mac_pool, &map_dirty);
        b.ledger(6);
        // y_pad is still zero while the map uses the original t_j.
        let map_pool = [&full_pool[..], &y_pad].concat();
        b.ledger(7);
        super::lehmer_inv::map_matrix_column(b, &z_ext, &q_sl, &y_sl, tprev, &c_col,
            m_par_col, step0_ok, emax, tail, &ez, tmp, g_and, c0, h, &map_pool, &map_dirty, false);
        b.ledger(7);
        let y_pool = [&pool_with_z[..], &ez, &[tmp, g_and]].concat();
        b.ledger(8);
        super::lehmer_inv::cofactor_numerator_bounded(b, &y_ext, tprev.max(1), &q_sl, &a_col, m_par_col, step0_ok, c0, h,
                           &y_pool, &map_dirty);
        b.ledger(8);
        b.ledger(9);
        scale_cofactors(b, &y_ext, &c_col, step0_ok, true, &ez, tmp, g_and, c0, h,
                        &pool_with_z, &map_dirty, None);
        b.ledger(9);

        b.free_n(&full_pool);
        b.free_n(&z_pad);
        b.free_n(&y_pad);
        b.free(g_and);
        b.free(tmp);
        b.free_n(&ez);
    }

    {
        let p_nz = b.alloc_n(extra_pool(b, lehmer_q_cap(), 0, b_step));
        b.begin();
        super::lehmer_inv::nz_probe_pool_fresh(b, &c_col, step0_ok, None, &p_nz, dirty);
        let st0_rec = b.end();
        b.play(&st0_rec, true);
        b.free_n(&p_nz);
    }
    b.ledger(10);
    if !keep_digit { b.free(step0_ok); }
    // The new remainder fits 256-ti bits. Install the high denominator
    // before recording its matrix eraser, returning the private extension
    // to the Stage 5 bank. The swap must survive whole-word erasure.
    let lend = b.stage_words && tail_band() && saved.is_empty();
    let mut y_s5 = y_sl.clone();
    if lend {
        for k in 0..b_step {
            let q = ring[255 - tprev - k];
            b.swap(y_ovf[k], q);
            y_s5[tprev + k] = q;
        }
        b.free_n(&y_ovf);
    }
    if b.stage_words { b.begin(); }
    // The updated remainder fits 256-ti bits. Its former high wires
    // stay zero until the denominator extension moves into them.
    let loan = if b.stage_words && mid_words() { &r_sl[256 - ti..] } else { &[][..] };
    b.free_n(loan);
    stage5_reverse_euclid_uncompute(b, &q_sl, &y_s5, tprev, b_step, m_lim, &a_col, &c_col, &cp, m_par_col, c0, h, &[], dirty);
    if !loan.is_empty() { assert_eq!(b.alloc_n(loan.len()), loan); }

    if b.stage_words {
        // S5 is an erasure. Store the opposite orientation so that
        // its adjoint is the fresh producer of the entire matrix.
        let erase = b.end();
        b.begin();
        b.play(&erase, true);
        let matrix = b.end_fresh_word(&[&a_col[..], &c_col, &cp, &[m_par_col]].concat());
        b.play(&matrix, true);
    }
    if !keep_digit { b.free_n(&cp); }
    if saved.is_empty() {
        b.free(m_par_col);
        b.free_n(&c_col);
        b.free_n(&a_col);
    }
    b.ledger(10);
    if !lend {
        for k in 0..b_step { b.swap(y_ovf[k], ring[255 - tprev - k]); }
        b.free_n(&y_ovf);
    }
    b.free(h);
    b.free(c0);
}

/// Zero-ring-overhead midpoint SWITCH. When requested, copy the midpoint parity to m_bit_out.
pub fn switch_midpoint_256(
    b: &mut B,
    ring: &[QubitId],  // exact len 256
    q_reg: &[QubitId], // exact len 128
    q0_bits: usize,
    emax: usize,
    tail: usize,
    sign_lane: QubitId,
    m_bit_out: impl Into<Option<QubitId>>,
    dirty: &[QubitId],
) {
    let r_sl: Vec<QubitId> = ring[0..128].to_vec();
    let y_sl: Vec<QubitId> = (0..128).map(|k| ring[255 - k]).collect();
    let q_sl: Vec<QubitId> = q_reg[0..128].to_vec();

    let mut c0 = b.alloc();
    let mut h = b.alloc();
    let cap = lehmer_q_cap();
    let budget = switch_budget(cap);
    let ulow = cap < 680;
    let b_sw = {
        let defer_bsw = cap < 665;
        let b_sw_pre = if defer_bsw { None } else { Some(b.alloc()) };
        let ez_w = if cap < 665 && emax <= 7 { 3usize } else if ulow && emax <= 15 { 4usize } else { 5usize };
        let stream_sw = (652..=660).contains(&cap) && q0_bits >= 8;
        let clz_slice_inv = cap < 653 && !stream_sw && q0_bits >= 8;
        let y_pad_len = if stream_sw {
            (budget - (b.live as usize - 2) - 4).min(9)
        } else if clz_slice_inv { 6usize } else { q0_bits };

        let y_pad = b.alloc_n(y_pad_len);
        if ulow {
            let free_h_s31 = cap <= 659 || low_lambda_mode();
            if free_h_s31 { b.free(h); }
            let h_s31 = if free_h_s31 { c0 } else { h };
            let use_zero_ez_s31 = cap <= 658 || low_lambda_mode();
            let drop_tmp_s31 = cap < 665 || low_lambda_mode();
            let ez_len_s31 = if use_zero_ez_s31 { 1usize } else { ez_w };
            let y_v2_min = if cap < 665 { 0usize } else { 2usize };
            let y_v2_len = 28usize.saturating_sub(y_pad_len).min(budget.saturating_sub(b.live as usize + ez_len_s31 + usize::from(!drop_tmp_s31))).max(y_v2_min);
            let ez = b.alloc_n(ez_len_s31);
            let tmp_opt = if drop_tmp_s31 { None } else { Some(b.alloc()) };
            let tmp_s31 = tmp_opt.unwrap_or(c0);
            let y_v2 = b.alloc_n(y_v2_len);
            let p_sw = b.alloc_n(extra_pool(b, budget, 0, 64));
            let mut y_ext = Vec::with_capacity(128 + y_pad_len + y_v2_len);
            y_ext.extend_from_slice(&y_sl);
            y_ext.extend_from_slice(&y_pad);
            y_ext.extend_from_slice(&y_v2);

            if (652..=653).contains(&cap) && use_zero_ez_s31 {
                map_cp_chart(b, &y_ext, &r_sl, &q_sl, None, 9, c0, ez[0], dirty);
            } else if use_zero_ez_s31 {
                map_cp_zero_ez(b, &y_ext, &r_sl, &q_sl, ZeroEzAct::AlwaysPMinus, emax.min(y_pad_len + y_v2_len), tail, ez[0], c0, h_s31, &p_sw, dirty);
            } else {
                map_cp_fast(b, &y_ext, &r_sl, &q_sl, &[], tmp_s31, emax, tail, &ez, tmp_s31, c0, h_s31, &p_sw, dirty);
            }
            b.free_n(&p_sw);
            b.free_n(&y_v2);
            if let Some(t) = tmp_opt { b.free(t); }
            b.free_n(&ez);
            if free_h_s31 { h = b.alloc(); }
        } else {
            let y_v2_len = if cap >= 720 { emax } else { 28usize.saturating_sub(q0_bits).min(cap.saturating_sub(b.live as usize + 9)).max(2) };
            let ez = b.alloc_n(5);
            let tmp = b.alloc();
            let g_and = b.alloc();
            let one_c = b.alloc();
            let y_v2 = b.alloc_n(y_v2_len);
            let p_sw = b.alloc_n(extra_pool(b, budget, 0, 512));
            let mut y_ext = Vec::with_capacity(128 + q0_bits + y_v2_len);
            y_ext.extend_from_slice(&y_sl);
            y_ext.extend_from_slice(&y_pad);
            y_ext.extend_from_slice(&y_v2);

            b.x(one_c);
            super::lehmer_inv::map_cp_uncond_g(b, &y_ext, &r_sl, &q_sl, &[one_c], one_c, one_c, emax, tail, &ez, tmp, g_and, c0, h, &p_sw, dirty);
            b.x(one_c);
            b.free_n(&p_sw);
            b.free_n(&y_v2);
            b.free(one_c);
            b.free(g_and);
            b.free(tmp);
            b.free_n(&ez);
        }

        let b_sw = b_sw_pre.unwrap_or_else(|| b.alloc());

        {
            let p_sw_nz = b.alloc_n(extra_pool(b, budget, 0, y_pad.len()));
            if p_sw_nz.len() >= y_pad.len().saturating_sub(1) {
                b.x(b_sw);
                super::lehmer_inv::nz_probe_pool(b, &y_pad, b_sw, None, &p_sw_nz, dirty);
            } else {
                let mut ctrls = Vec::with_capacity(q0_bits);
                for &q in &y_pad { b.x(q); ctrls.push(q); }
                mcx_dirty(b, &ctrls, b_sw, dirty);
                for &q in &y_pad { b.x(q); }
            }
            b.free_n(&p_sw_nz);
        }
        b.cx(b_sw, sign_lane);
        if let Some(m) = m_bit_out.into() { b.cx(sign_lane, m); }

        if ulow && q0_bits >= 8 {
            let mut y_div = Vec::with_capacity(128 + y_pad.len());
            y_div.extend_from_slice(&y_sl);
            y_div.extend_from_slice(&y_pad);
            b.x(b_sw);
            if stream_sw {
                b.free(h);
                b.free(c0);
                let space = b.alloc_n(extra_pool(b, budget, 0, 14));
                streamed_midpoint(b, &q_sl, &r_sl, &y_sl, &y_pad, b_sw, &space, dirty);
                cswap_regs(b, b_sw, &r_sl, &q_sl);
                b.free_n(&space);
                b.free_n(&y_pad);
                c0 = b.alloc();
                h = b.alloc();
            } else if clz_slice_inv {
                let max_a = 8usize;
                let eq_a = b.alloc();
                let p_sw = b.alloc_n(extra_pool(b, budget, 0, 64).max(1));
                for a in 0..=max_a {
                    let mut ctrls = Vec::with_capacity(a + 2);
                    ctrls.push(b_sw);
                    ctrls.push(r_sl[127 - a]);
                    for &q in &r_sl[128 - a..128] { b.x(q); ctrls.push(q); }
                    mcx_dirty(b, &ctrls, eq_a, dirty);
                    for &q in &r_sl[128 - a..128] { b.x(q); }

                    div_rem_inplace_gated(b, &y_div, &r_sl[..128 - a], y_pad.len() + a, Some(eq_a), c0, h, &p_sw, dirty);

                    for &q in &r_sl[128 - a..128] { b.x(q); }
                    mcx_dirty(b, &ctrls, eq_a, dirty);
                    for &q in &r_sl[128 - a..128] { b.x(q); }
                }
                b.free_n(&p_sw);
                b.free(eq_a);
                cswap_regs(b, b_sw, &r_sl, &q_sl);
                b.free(h);
                b.free(c0);
                erase_qsw_clz_sliced(b, &r_sl, &q_sl, &y_sl, &y_pad, max_a, b_sw, budget, dirty);
                c0 = b.alloc();
                h = b.alloc();
            } else {
                let free_h_s32 = cap <= 654;
                if free_h_s32 { b.free(h); }
                {
                    let h_s32 = if free_h_s32 { c0 } else { h };
                    let p_sw = b.alloc_n(extra_pool(b, budget, 0, 64).max(if free_h_s32 { 0 } else { 1 }));
                    div_rem_inplace_gated(b, &y_div, &r_sl, q0_bits, Some(b_sw), c0, h_s32, &p_sw, dirty);
                    b.free_n(&p_sw);
                }
                cswap_regs(b, b_sw, &r_sl, &q_sl);
                let l_bits_def = if low_lambda_mode() && cap >= 670 && cap < 680 { 5usize } else if cap >= 667 { 4usize } else { 3usize };
                let l_bits = env_usize("LEHMER_SW_LBITS", l_bits_def);
                let free_h_tuck = free_h_s32 || cap <= 659 || (ulow && low_lambda_mode() && cap < 675);
                let free_c0_er = cap <= 658;
                let zero_tmp_tuck = cap <= 657;
                let staged_tuck = cap <= 654 && l_bits == 3;
                if free_h_tuck && !free_h_s32 { b.free(h); }
                if free_c0_er { b.free(c0); }
                let (l_t, clz_rec, tmp_opt) = if staged_tuck {
                    let (l_t, clz_rec) = tuck_qsw_from_ypad_nolr_staged(b, &r_sl, &q_sl, &y_sl, &y_pad, b_sw, dirty);
                    (l_t, clz_rec, None)
                } else if zero_tmp_tuck {
                    let l_t = b.alloc_n(l_bits);
                    let clz_rec = tuck_qsw_from_ypad_nolr_zero_tmp(b, &r_sl, &q_sl, &y_sl, &y_pad, &l_t, b_sw, dirty);
                    b.free_n(&y_pad[2..]);
                    (l_t, clz_rec, None)
                } else {
                    let l_t = b.alloc_n(l_bits);
                    let tmp = b.alloc();
                    let clz_rec = tuck_qsw_from_ypad_nolr(b, &r_sl, &q_sl, &y_sl, &y_pad, &l_t, b_sw, tmp, dirty);
                    b.free_n(&y_pad[2..]);
                    (l_t, clz_rec, Some(tmp))
                };
                let free_h_er = (free_h_tuck && cap < 665) || (cap < 665 && budget.saturating_sub(b.live as usize) <= 8);
                if free_h_tuck && !free_h_er { h = b.alloc(); }
                if free_h_er && !free_h_tuck { b.free(h); }
                let h_er = if free_h_er { c0 } else { h };
                let borrow_z_r127 = staged_tuck;
                let head_er = budget.saturating_sub(b.live as usize) + usize::from(borrow_z_r127);
                let w_er_cap = if ulow && low_lambda_mode() { 14usize } else { 22usize };
                let w_er = if borrow_z_r127 {
                    w_er_cap.min(head_er.saturating_sub(1)).max(5)
                } else if head_er >= 13 || (head_er >= 9 && head_er <= 11) {
                    w_er_cap.min(head_er - 2)
                } else {
                    w_er_cap.min(head_er.saturating_sub(1)).max(5)
                };
                let p_sw = b.alloc_n(extra_pool(b, budget, w_er + 1 - usize::from(borrow_z_r127), 64));
                erase_qsw_tucked_and_untuck_nolr_zoom_ex(
                    b, &r_sl, &q_sl, &y_sl, &l_t, &y_pad[0..2], q0_bits, b_sw, w_er,
                    if borrow_z_r127 { Some(r_sl[127]) } else { None },
                    if free_c0_er { None } else { Some(c0) },
                    h_er, &p_sw, dirty, &clz_rec, tmp_opt,
                );
                b.free_n(&p_sw);
                if let Some(tmp) = tmp_opt { b.free(tmp); }
                b.free_n(&y_pad[0..2]);
                b.free_n(&l_t);
                if free_c0_er { c0 = b.alloc(); }
                if free_h_er { h = b.alloc(); }
            }
            b.x(b_sw);

            // 3.3 (delta == 1)
            {
                let use_zero_ez_s33 = cap <= 658 || (ulow && low_lambda_mode());
                let drop_tmp_s33 = cap < 665 || (ulow && low_lambda_mode());
                let free_h_s33 = cap <= 659 || (ulow && low_lambda_mode());
                if free_h_s33 { b.free(h); }
                let h_s33 = if free_h_s33 { c0 } else { h };
                let ez = b.alloc_n(if use_zero_ez_s33 { 1usize } else { ez_w });
                let tmp_opt = if drop_tmp_s33 { None } else { Some(b.alloc()) };
                let tmp_s33 = tmp_opt.unwrap_or(c0);
                let g_s33 = tmp_opt.unwrap_or(b_sw);
                let q_v2_min = if cap < 665 { 6usize } else { 8usize };
                let emax_s33 = if use_zero_ez_s33 { emax.max(10) } else { emax };
                let q_v2_len = emax_s33.min(budget.saturating_sub(b.live as usize).max(q_v2_min));
                let q_v2 = b.alloc_n(q_v2_len);
                let p_sw = b.alloc_n(extra_pool(b, budget, 0, 64));
                let mut q_ext = Vec::with_capacity(128 + q_v2_len);
                q_ext.extend_from_slice(&q_sl);
                q_ext.extend_from_slice(&q_v2);
                b.begin();
                if use_zero_ez_s33 {
                    map_cp_zero_ez(b, &q_ext, &r_sl, &y_sl, ZeroEzAct::Single { act: b_sw, m_par: b_sw }, q_v2_len, tail, ez[0], c0, h_s33, &p_sw, dirty);
                } else {
                    map_cp_fast_g(b, &q_ext, &r_sl, &y_sl, &[], b_sw, b_sw, q_v2_len, tail, &ez, tmp_s33, g_s33, c0, h_s33, &p_sw, dirty);
                }
                let inv_rec = b.end();
                b.play(&inv_rec, true);
                cswap_regs(b, b_sw, &y_sl, &q_sl);
                cswap_regs(b, b_sw, &r_sl, &y_sl);
                b.free_n(&p_sw);
                b.free_n(&q_v2);
                if let Some(t) = tmp_opt { b.free(t); }
                b.free_n(&ez);
                if free_h_s33 { h = b.alloc(); }
            }
        } else {
            finish_midpoint(b, &r_sl, &y_sl, &q_sl, y_pad, b_sw, emax, tail,
                            c0, h, budget, dirty);
        }

        b_sw
    };

    {
        // The final triple independently determines delta. Measure it
        // here and apply the phase to its reconstruction on the dual.
        let paired = b.stage_words && staged_v4();
        if paired { b.begin(); }
        let free_h_ck = cap < 665;
        let use_dg_ck = cap < 665 || (ulow && low_lambda_mode());
        if free_h_ck { b.free(h); }
        let h_ck = if free_h_ck { c0 } else { h };
        let guard = if use_dg_ck { 1usize } else if ulow { 2usize } else { 3usize };
        let w_ck = if !ulow { 30usize } else { 30usize.min(budget.saturating_sub(b.live as usize + guard)).max(if cap == 652 { 7 } else if cap <= 654 { 8 } else if cap <= 655 { 9 } else if cap < 658 { 10 } else if cap < 665 { 11 } else if cap < 670 { 12 } else { 16 }) };
        let u_ck = b.alloc_n(w_ck + guard);
        let p_sw = b.alloc_n(extra_pool(b, budget, 0, if use_dg_ck { 64 } else { 128 }));
        if (652..=653).contains(&cap) {
            midpoint_delta(b, &y_sl, &r_sl, &q_sl, b_sw, &[&u_ck[..], &[c0]].concat(), dirty);
        } else if use_dg_ck {
            let g_dg = 8usize;
            let mut buf = Vec::with_capacity(g_dg + u_ck.len());
            buf.extend_from_slice(&dirty[..g_dg]);
            buf.extend_from_slice(&u_ck);
            let d_work = &dirty[g_dg..];
            b.begin();
            for &q in &u_ck { b.x(q); }
            super::lehmer_inv::top_prod_acc_signed_general(b, &buf, &y_sl, &r_sl, 256 - w_ck - guard - g_dg, true, c0, h_ck, &p_sw, d_work);
            let u_rec = b.end();
            b.play(&u_rec, false);
            b.x(b_sw);
            ge_probe(b, &u_ck[guard..], &q_sl[128 - w_ck..128], b_sw, None, c0, d_work);
            b.play(&u_rec, true);
        } else {
            b.begin();
            top_prod_acc_signed(b, &u_ck, &y_sl, &r_sl, 256 - w_ck - guard, false, c0, h_ck, &p_sw, dirty);
            for &q in &u_ck { b.x(q); }
            let u_rec = if h_ck == c0 { b.end() } else { b.end_carry_pair() };
            b.play(&u_rec, false);
            b.x(b_sw);
            b.begin();
            super::lehmer_inv::ge_probe_pool_fresh(b, &u_ck[guard..], &q_sl[128 - w_ck..128], b_sw, None, c0, &p_sw, dirty);
            let sw_ge = b.end();
            b.play(&sw_ge, true);
            b.play(&u_rec, true);
        }
        b.free_n(&p_sw);
        b.free_n(&u_ck);
        if paired {
            let erase = b.end();
            b.begin();
            b.play(&erase, true);
            let delta = b.end_fresh_word(&[b_sw]);
            b.play(&delta, true);
        }
        if free_h_ck { h = b.alloc(); }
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

/// Exact Fibonacci upper bound `m_lim(B)`: largest `m` with `F_{m+1} <= 2^B - 1`.
#[inline]
pub fn m_lim_for_b(b_step: usize) -> usize {
    match b_step {
        1 => 1,
        2 => 3,
        3 => 4,
        4 => 6,
        5 => 7,
        6 => 9,
        7 => 10,
        8 => 12,
        9 => 13,
        10 => 15,
        11 => 16,
        12 => 17,
        13 => 19,
        14 => 20,
        15 => 22,
        16 => 23,
        17..=24 => {
            let (mut prev, mut cur, mut limit) = (0usize,1usize,0usize);
            while cur < 1usize << b_step {
                (prev,cur) = (cur,prev+cur);
                limit += 1;
            }
            limit - 1
        },
        _ => panic!("unsupported b_step={b_step}"),
    }
}

/// Expected single payload column cost in half-Toffolis under `cap`.
fn eval_pl_col_cost(cap: usize, cs: &ColSpec) -> (usize, u64) {
    set_lehmer_q_cap(cap);
    let mut b = B::new();
    b.count_only = true;
    b.peep = false;
    b.allow_rec_free = true;
    let ring = b.alloc_n(256);
    let p_len = if cap < 680 { 258usize } else { 259usize };
    let p_reg = b.alloc_n(p_len);
    let zero_refl = use_zero_refl(cap);
    let _refl_x = if zero_refl { None } else { Some(b.alloc()) };
    let sign_lane = b.alloc();
    let m_bit = b.alloc();
    let q_reg = b.alloc_n(cs.ti);
    assert_eq!(b.live as usize, 259 - usize::from(zero_refl) + p_len + cs.ti);

    let t0 = b.tof;
    if zero_refl {
        if cs.ti <= pl_tie_cut(cap) {
            let ep = b.alloc();
            h_col_pl_mode(&mut b, &ring, &q_reg, &p_reg, cs, sign_lane, None, TieMode::ExactFromLane(ep));
            b.free(ep);
        } else {
            h_col_pl_mode(&mut b, &ring, &q_reg, &p_reg, cs, sign_lane, None, TieMode::Zero);
        }
    } else {
        h_col_pl_mode(&mut b, &ring, &q_reg, &p_reg, cs, sign_lane, None, TieMode::ExactFromParity);
    }
    b.flush_dependency();
    if cs.ti <= pl_tie_cut(cap) {
        let ep = b.alloc();
        h_col_pl_mode(&mut b, &ring, &q_reg, &p_reg, cs, m_bit, Some(sign_lane), TieMode::ExactFromLane(ep));
        b.free(ep);
    } else {
        h_col_pl_mode(&mut b, &ring, &q_reg, &p_reg, cs, m_bit, Some(sign_lane), TieMode::Zero);
    }
    b.flush_dependency();
    // Each block comparison runs under its own unbiased measurement.
    // Keep b.tof as the emitted count and price the expected execution here.
    (b.peak as usize, 2 * (b.tof - t0) - b.map_conditional_tof)
}

/// Expected cost of both no-payload passes in half-Toffolis under `cap` (with optional `extra_live` e.g. 256 for 3REG `lam`).
fn eval_inv_col_cost_with_extra(cap: usize, extra_live: usize, cs: &ColSpec) -> (usize, u64) {
    set_lehmer_q_cap(cap);
    let mut b = B::new();
    b.count_only = true;
    b.peep = false;
    b.allow_rec_free = true;
    let ring = b.alloc_n(256);
    let y_dirty = b.alloc_n(256);
    let _extra = b.alloc_n(extra_live);
    let narrow = staged_v4() && (750..=780).contains(&cap) && extra_live == 0;
    let zero_refl = use_zero_refl(cap) || narrow;
    let _refl_x = if zero_refl { None } else { Some(b.alloc()) };
    let sign_lane = b.alloc();
    let _m_bit = (!narrow).then(|| b.alloc());
    let q_reg = b.alloc_n(cs.ti);
    assert_eq!(b.live as usize, 515 + extra_live - usize::from(zero_refl) - usize::from(narrow) + cs.ti);

    if staged_v4() && extra_live == 0 && (750..=850).contains(&cap)
        && (cs.b_step >= 6 || (750..=780).contains(&cap)) {
        // Price the staged replay including erasure of private trial words.
        b.stage_words = true;
        b.begin();
        b.begin();
        h_col_256(&mut b, &ring, &q_reg, cs, sign_lane, &y_dirty);
        let column = b.end();
        if b.peak as usize > cap { return (b.peak as usize, u64::MAX); }
        b.play(&column, false);
        b.play(&column, true);
        b.stage_words = false;
        let pair = b.play_product_pair(false, &y_dirty);
        b.undo_staged_pair(pair);
        return (b.peak as usize, 2 * b.tof - b.map_conditional_tof);
    }
    let t0 = b.tof;
    h_col_256(&mut b, &ring, &q_reg, cs, sign_lane, &y_dirty);
    b.flush_dependency();
    (b.peak as usize, 2 * (2 * (b.tof - t0) - b.map_conditional_tof))
}

fn eval_inv_col_cost(cap: usize, cs: &ColSpec) -> (usize, u64) {
    eval_inv_col_cost_with_extra(cap, 0, cs)
}

/// Candidate safe `(w, q0_bits)` specs for `(tprev, b_step)` split into (safe_tier, rescue_tier).
fn candidate_col_specs_tiered(cap: usize, tprev: usize, b_step: usize, is_pl: bool) -> (Vec<ColSpec>, Vec<ColSpec>) {
    let ti = tprev + b_step;
    let m_lim = m_lim_for_b(b_step);
    let w0_max = lehmer_w0_max();
    let mut safe = Vec::new();
    let mut rescue = Vec::new();
    if b_step == 1 {
        let z_refl = usize::from(use_zero_refl(cap));
        let live_base = if is_pl { 521 - z_refl + ti } else { 518 - z_refl + ti };
        let q0_safe_min = if cap >= 720 {
            18usize
        } else if cap >= 680 {
            if tprev < 105 {
                21usize
            } else if tprev < 114 {
                20usize
            } else if tprev < 120 {
                19usize
            } else {
                18usize
            }
        } else if low_lambda_mode() {
            if tprev < 105 {
                21usize
            } else if tprev < 118 {
                if cap >= 674 { 20usize } else if cap >= 670 { 19usize } else { 16usize }
            } else {
                if cap >= 674 { 19usize } else if cap >= 670 { 18usize } else { 15usize }
            }
        } else if cap <= 658 {
            if tprev < 105 {
                21usize
            } else if tprev < 110 {
                16usize
            } else if tprev < 114 {
                14usize
            } else if tprev < 118 {
                15usize
            } else {
                // Wave 11: Zero-refl_x + borrow_q_lpad (p2_base=519) avoids CLZ-sliced Phase 2 at Q=655..657!
                // Q <= 654 keeps CLZ-sliced Phase 2 for full q0=11!
                if cap <= 654 {
                    11usize
                } else {
                    let p2_base = if cap <= 656 { 519 } else if cap == 657 { 520 } else { 522 };
                    cap.saturating_sub(p2_base + tprev).clamp(7, 11)
                }
            }
        } else {
            if tprev < 105 {
                21usize
            } else if tprev < 110 {
                16usize
            } else if tprev < 114 {
                if cap >= 673 { 15usize } else { 14usize }
            } else if tprev < 118 {
                15usize
            } else {
                // Match balanced.max(11) ceiling below so safe tier is NEVER emptied on late B=1 cols!
                11usize
            }
        };
        let q0_cands: &[usize] = if lehmer_w9_3reg() {
            &[22, 21, 20, 19, 18]
        } else if cap >= 728 {
            &[23, 22, 21, 20, 19, 18]
        } else if cap <= 658 {
            &[22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7]
        } else if cap < 685 {
            // Keep the wider candidates first. Only the last few single-bit
            // columns need a smaller quotient alongside the high product.
            &[22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9]
        } else {
            &[22, 21, 20, 19, 18, 17, 16, 15, 14]
        };
        let map_tail = if cap >= 720 { env_usize("LEHMER_MAP_TAIL", 31) } else { 31 };
        let mut prev_q0 = usize::MAX;
        for &raw_q0 in q0_cands {
            let q0_bits = raw_q0.min(ti + 1);
            if q0_bits == prev_q0 { continue; }
            prev_q0 = q0_bits;
            // Preserve cs-v30-mega's balanced single-product cap for 680 <= cap < 685,
            // and allow balanced step0_single at tprev >= 118 for cap < 680 (crushing the 16M cliff!).
            if (cap >= 680 && cap < 685 && tprev >= 110) || (cap < 680 && tprev >= 118 && !low_lambda_mode()) {
                let balanced = cap.saturating_sub(live_base + 3 + 8) / 2;
                if q0_bits > balanced.max(11) { continue; }
            }
            let cs = ColSpec { tprev, ti, b_step, w: 16, q0_bits, m_lim, emax: 22, tail: map_tail };
            // Lagrange-optimal (q0, w0) balance: never let high q0 starve w0 below (q0+2).min(w0_max)!
            let w0_est = cap.saturating_sub(live_base + q0_bits + 13) / 2;
            let w0_eff = if cap >= 690 && cap < 720 && tprev >= 70 {
                let c_est = cap.saturating_sub(live_base + 16) / 2;
                let s_est = if tprev >= 110 { cap.saturating_sub(live_base + q0_bits + 3).min(28) } else { 0 };
                w0_est.max(c_est).max(s_est)
            } else {
                w0_est
            };
            let balanced = cap < 690 || w0_eff >= (q0_bits + 2).min(w0_max);
            if q0_bits >= q0_safe_min.min(ti + 1) && balanced {
                safe.push(cs);
            } else {
                rescue.push(cs);
            }
        }
        if cap < 680 && tprev >= 105 {
            let emax_list: &[usize] = if cap < 660 {
                &[20, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5]
            } else if cap < 665 {
                &[20, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6]
            } else {
                &[20, 18, 17, 16, 15, 14, 13, 12]
            };
            for &emax in emax_list {
                for q0_bits in [18usize, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7] {
                    rescue.push(ColSpec { tprev, ti, b_step, w: 16, q0_bits, m_lim, emax, tail: 31 });
                }
            }
        }
    } else {
        let w_list: Vec<usize> = if cap >= 690 {
            match b_step {
                2 => vec![23, 22, 21],
                3 => vec![25, 24, 23],
                4 => vec![27, 26],
                5 => vec![28, 27],
                6 => vec![30, 29],
                7 => vec![32, 31],
                b => vec![2 * b + 18, 2 * b + 17],
            }
        } else if cap >= 680 {
            match b_step {
                2 => vec![22, 21, 20],
                3 => vec![25, 24, 23],
                4 => vec![27, 26, 25],
                5 => vec![28, 27, 26],
                6 => vec![29, 28, 27],
                7 => vec![30, 29, 28],
                b => vec![2 * b + 18, 2 * b + 17, 2 * b + 16],
            }
        } else {
            // Strict Lehmer guard w >= (2*B + 17).max(21) for cap < 680!
            match b_step {
                2 => vec![22, 21],
                3 => vec![25, 24, 23],
                4 => vec![27, 26, 25],
                5 => vec![28, 27],
                6 => vec![30, 29],
                7 => vec![32, 31],
                b => vec![2 * b + 18, 2 * b + 17],
            }
        };
        let q0_safe_list: &[usize] = if lehmer_w9_3reg() {
            &[22]
        } else if cap >= 728 {
            &[23, 22]
        } else if cap >= 720 {
            &[22]
        } else if cap >= 690 && b_step == 2 {
            &[22, 21, 20, 19, 18]
        } else if tprev < 96 {
            &[22, 21]
        } else if tprev < 108 {
            &[22, 21, 20]
        } else {
            &[21, 20, 19, 18]
        };
        let map_tail = if cap >= 720 { env_usize("LEHMER_MAP_TAIL", 31) } else { 31 };
        let live_base_b = if is_pl { 521 + ti } else { 518 + ti };
        let mut prev_q0 = usize::MAX;
        for &raw_q0 in q0_safe_list {
            let q0_bits = raw_q0.min(ti + 1);
            if q0_bits == prev_q0 { continue; }
            prev_q0 = q0_bits;
            if cap < 680 && low_lambda_mode() && tprev >= 90
                && (live_base_b + q0_bits + 2 * 20 + 13) > cap
                && compact_width(live_base_b + q0_bits, tprev, b_step, q0_bits, 20).is_none()
            {
                continue;
            }
            for &w in &w_list {
                safe.push(ColSpec { tprev, ti, b_step, w, q0_bits, m_lim, emax: 22, tail: map_tail });
            }
        }
        if cap < 720 && tprev >= 100 && !(cap < 680 && low_lambda_mode()) {
            for &q0_bits in &[17usize, 16] {
                for &w in &w_list {
                    rescue.push(ColSpec { tprev, ti, b_step, w, q0_bits, m_lim, emax: 22, tail: 31 });
                }
            }
        }
    }
    (safe, rescue)
}

/// Exact 1D shortest-path DP for payload schedule `pl_sched` under peak cap `cap`
/// (hits waypoint `t = 20` cleanly so all `t < 2^{20}` uses `ExactFromLane`!).
pub fn pl_sched_for_cap(cap: usize) -> Vec<ColSpec> {
    let max_b: usize = if cap >= 820 { 14 } else if cap >= 780 { 12 } else if cap >= 760 { 9 } else if cap >= 735 { 8 } else if cap >= 705 { 7 } else { 6 };
    let solve_segment = |lo: usize, hi: usize| -> Vec<ColSpec> {
        let n = hi - lo;
        let mut dp = vec![u64::MAX; n + 1];
        let mut prev: Vec<Option<(usize, ColSpec)>> = vec![None; n + 1];
        dp[0] = 0;
        for i in 0..n {
            if dp[i] == u64::MAX { continue; }
            let tprev = lo + i;
            let min_b = if tprev == 0 { 2usize } else { 1usize };
            let step_max = if (690..704).contains(&cap) && tprev >= 114 { 1 } else { max_b };
            for b_step in min_b..=step_max.min(hi - tprev) {
                let (safe, rescue) = candidate_col_specs_tiered(cap, tprev, b_step, true);
                let mut min_pk = usize::MAX;
                let mut best: Option<(u64, ColSpec)> = None;
                let mut last_fit_q0: Option<usize> = None;
                for cs in safe {
                    if last_fit_q0 == Some(cs.q0_bits) { continue; }
                    let (pk, cost) = eval_pl_col_cost(cap, &cs);
                    if pk < min_pk { min_pk = pk; }
                    if pk <= cap {
                        last_fit_q0 = Some(cs.q0_bits);
                        if best.as_ref().map_or(true, |(bc, _)| cost < *bc) {
                            best = Some((cost, cs));
                        }
                        if cap >= 690 { break; }
                    }
                    if pk > cap + 16 && best.is_none() { break; }
                }
                if best.is_none() {
                    for cs in rescue {
                        let (pk, cost) = eval_pl_col_cost(cap, &cs);
                        if pk < min_pk { min_pk = pk; }
                        if pk <= cap {
                            best = Some((cost, cs));
                            break;
                        }
                        if b_step >= 2 && pk > cap + 16 { break; }
                    }
                }
                if let Some((cost, cs)) = best {
                    let nc = dp[i].saturating_add(cost);
                    if nc < dp[i + b_step] {
                        dp[i + b_step] = nc;
                        prev[i + b_step] = Some((i, cs));
                    }
                } else if b_step >= 2 && min_pk > cap + 10 {
                    break;
                }
            }
        }
        assert!(dp[n] < u64::MAX, "pl_sched_for_cap({cap}) infeasible on {lo}..{hi}");
        let mut seg = Vec::new();
        let mut cur = n;
        while cur > 0 {
            let (p, cs) = prev[cur].unwrap();
            seg.push(cs);
            cur = p;
        }
        seg.reverse();
        seg
    };
    let tie_cut = pl_tie_cut(cap);
    let mut sched = solve_segment(0, tie_cut);
    sched.extend(solve_segment(tie_cut, 128));
    sched
}

// Widths priced on the paired tape, including the midpoint and both
// products. The unpaired estimator charges for the dual predictor even
// when it will be omitted. Keep explicit width limits and other caps on
// that estimator. All precision fields come from the first safe tier.
fn paired_widths(cap: usize) -> &'static [usize] {
    match cap {
        880 => &[8, 9, 13, 13, 13, 12, 12, 12, 12, 12, 6, 6],
        890 => &[8, 9, 13, 13, 13, 12, 12, 6, 6, 6, 6, 6, 6, 6, 6],
        900 => &[7, 9, 13, 13, 13, 13, 12, 6, 7, 7, 7, 7, 7, 7],
        960 => &[10, 13, 15, 15, 15, 15, 9, 9, 9, 9, 9],
        1000 => &[9, 12, 13, 14, 16, 8, 8, 8, 8, 8, 8, 8, 8],
        1040 => &[9, 12, 13, 14, 16, 10, 10, 11, 11, 11, 11],
        1080 => &[7, 15, 16, 16, 9, 10, 11, 11, 11, 11, 11],
        1480 => &[16, 14, 14, 14, 14, 14, 14, 14, 14],
        _ => &[],
    }
}

fn paired_specs(cap: usize, widths: &[usize]) -> Vec<ColSpec> {
    let mut t = 0;
    let mut sched = Vec::with_capacity(widths.len());
    for &width in widths {
        let cs = candidate_col_specs_tiered(cap, t, width, false).0[0];
        t = cs.ti;
        sched.push(cs);
    }
    assert!(widths.is_empty() || t == 128);
    sched
}

// The staged return traversal replays the actual recorded gates. The
// two Euclidean walks need only meet at the same 128-bit threshold.
// Price them separately, including retained coefficients and the scratch
// needed by the product or phase repair between the two traversals.
fn mid_widths(cap: usize) -> &'static [usize] {
    match cap {
        800 => &[7, 9, 12, 12, 11, 11, 10, 9, 9, 8, 8, 8, 7, 7],
        820 => &[7, 9, 12, 12, 12, 12, 10, 10, 10, 9, 9, 8, 8],
        850 => &[6, 9, 12, 12, 12, 12, 12, 12, 11, 11, 10, 9],
        875 => &[9, 12, 11, 12, 12, 12, 12, 13, 12, 12, 11],
        _ => &[],
    }
}

// Negative widths keep (a,c,parity) from S5. On the adjoint, the
// saved matrix replaces the Step 1.1 predictor at that boundary.
fn mid_descent(cap: usize, repair: bool) -> &'static [i8] {
    match (cap, repair) {
        (800, false) => &[9, 12, -12, 12, 11, 10, 10, 8, 9, 9, 8, 9, 9],
        (800, true) => &[9, 12, 12, 12, 11, 10, 10, 8, 9, 9, 8, 9, 9],
        (820, false) => &[9, 10, -17, 12, 12, 11, 11, 9, 10, 10, 9, 8],
        (820, true) => &[11, 12, -12, 12, 12, 12, 11, 9, 10, 10, 9, 8],
        (850, false) => &[8, 10, -16, -16, 12, 12, 12, 11, 11, 10, 10],
        (850, true) => &[9, 13, 12, 12, 13, 12, 12, 12, 11, 12, 10],
        (875, false) => &[9, 9, -14, -16, -17, 13, 13, 13, 12, 12],
        (875, true) => &[7, 9, 12, -12, 13, 13, 13, 13, 12, 12, 12],
        _ => &[],
    }
}

fn use_mid_schedule(cap: usize) -> bool {
    !mid_widths(cap).is_empty() && staged_v4() && lehmer_local_tape_enabled()
        && std::env::var_os("LEHMER_INV_MAX_B").is_none()
        && std::env::var("LEHMER_CHECKPOINT").as_deref() != Ok("0")
        && std::env::var_os("LEHMER_CKPT_P").is_none()
        && std::env::var_os("LEHMER_CKPT_R").is_none()
}

fn mid_pair(
    b: &mut B, ring: &[QubitId], sign: QubitId, m: QubitId,
    sched: &[ColSpec], dirty: &[QubitId], repair: bool,
) -> Vec<QubitId> {
    let cap = lehmer_q_cap();
    let mut q = Vec::with_capacity(128);
    for cs in sched {
        q.extend(b.alloc_n(cs.b_step));
        if cs.tprev == 0 { b.x(q[0]); }
        h_col_256(b, ring, &q, cs, sign, dirty);
    }
    let (q0, e) = switch_inv_params(cap);
    b.ledger(11);
    switch_midpoint_256(b, ring, &q, q0, e, sched.last().unwrap().tail, sign, m, dirty);
    b.ledger(11);

    let marks = mid_descent(cap, repair);
    let widths: Vec<_> = marks.iter().map(|w| w.unsigned_abs() as usize).collect();
    let dual = paired_specs(cap, &widths);
    let mut saved = Vec::new();
    for (cs, &mark) in dual.iter().zip(marks).rev() {
        let extra = b.alloc_n(if mark < 0 { 2 * cs.b_step + 1 } else { 0 });
        b.begin();
        h_col_checkpoint(b, ring, &q, cs, sign, dirty, &extra);
        let rec = b.end();
        b.play(&rec, true);
        saved.extend(extra);
        if cs.tprev == 0 { b.x(q[0]); }
        b.free_n(&q.split_off(cs.tprev));
    }
    let reserve = match (repair, cap) {
        (true, 850 | 875) => 79, // compact Karatsuba
        (true, _) => 24,
        (false, _) => 4,
    };
    assert!(771 + saved.len() + reserve <= cap);
    saved
}

#[cfg(test)]
#[test]
fn mid_column_boundaries_and_workspace() {
    for cap in 760..=900 {
        let enabled = matches!(cap, 800 | 820 | 850 | 875);
        let up = mid_widths(cap);
        assert_eq!(!up.is_empty(), enabled);
        if enabled { assert_eq!(up.iter().sum::<usize>(), 128); }
        for repair in [false, true] {
            let down = mid_descent(cap, repair);
            assert_eq!(!down.is_empty(), enabled);
            if !enabled { continue; }
            assert!(down[0] > 0); // a checkpoint needs tprev > 0
            let mut total = 0;
            let mut saved = 0;
            for &mark in down {
                let width = mark.unsigned_abs() as usize;
                assert!((6..=22).contains(&width));
                total += width;
                if mark < 0 { saved += 2 * width + 1; }
            }
            assert_eq!(total, 128);
            let work = cap - 771 - saved;
            assert!(work >= if !repair { 4 } else if cap >= 850 { 79 } else { 24 });
        }
    }
}

pub fn inv_sched_for_cap(cap: usize) -> Vec<ColSpec> {
    // Widths selected by column search under the normal precision
    // settings. Keep the cost planner for other caps and overrides.
    if low_pareto() && cap == lehmer_outer_q_cap() && lehmer_local_tape_enabled()
        && ["LEHMER_INV_MAX_B", "LEHMER_COMMON_PAD", "LEHMER_TH_GUARD", "LEHMER_S5_GUARD",
            "LEHMER_CKPT_P", "LEHMER_CKPT_R", "LEHMER_S11_MT", "LEHMER_S5_MT",
            "LEHMER_FORCE_DEFER_CP", "LEHMER_SMART_DEFER_CP", "LEHMER_FUSE_U"]
            .iter().all(|key| std::env::var_os(key).is_none())
    {
        let widths: &[usize] = match cap {
            750 => &[7, 9, 9, 9, 12, 12, 11, 12, 11, 10, 9, 9, 8],
            751 => &[6, 9, 9, 9, 12, 12, 12, 12, 11, 10, 9, 9, 8],
            752 => &[6, 6, 9, 9, 9, 10, 11, 10, 11, 11, 10, 9, 9, 8],
            753 => &[6, 8, 9, 9, 13, 12, 12, 12, 11, 10, 9, 9, 8],
            754 => &[6, 8, 9, 9, 13, 12, 12, 12, 11, 10, 9, 9, 8],
            755 => &[9, 9, 9, 9, 9, 12, 12, 12, 11, 10, 9, 9, 8],
            756 => &[6, 9, 10, 9, 11, 12, 12, 11, 11, 10, 10, 9, 8],
            757 => &[8, 9, 9, 9, 11, 12, 12, 11, 10, 10, 10, 9, 8],
            758 => &[6, 9, 9, 9, 11, 12, 12, 11, 10, 11, 10, 9, 9],
            759 => &[9, 9, 9, 9, 9, 12, 11, 11, 10, 11, 10, 9, 9],
            760 => &[6, 9, 9, 10, 9, 12, 12, 12, 10, 11, 10, 9, 9],
            761 => &[6, 8, 10, 10, 9, 12, 12, 11, 11, 11, 10, 9, 9],
            762 => &[6, 9, 10, 10, 9, 12, 11, 11, 11, 11, 10, 9, 9],
            763 => &[6, 8, 9, 9, 9, 13, 12, 12, 11, 11, 10, 9, 9],
            764 => &[6, 5, 10, 10, 9, 13, 12, 12, 11, 11, 10, 10, 9],
            765 => &[6, 7, 8, 8, 12, 13, 12, 12, 11, 10, 10, 10, 9],
            766 => &[6, 5, 9, 9, 12, 11, 12, 12, 11, 11, 11, 10, 9],
            767 => &[6, 5, 9, 9, 12, 9, 12, 12, 12, 12, 11, 10, 9],
            768 => &[6, 5, 9, 10, 12, 9, 12, 11, 12, 12, 11, 10, 9],
            769 => &[6, 5, 9, 10, 10, 9, 13, 12, 12, 12, 11, 10, 9],
            770 => &[9, 9, 9, 10, 12, 13, 12, 12, 12, 11, 10, 9],
            // Keep the second boundary at 18. A long crossing
            // digit on the reciprocal walk failed at 17 at Q772.
            771 | 772 => &[9, 9, 9, 10, 12, 13, 12, 12, 12, 11, 10, 9],
            // Keep the nine-bit terminal until the preceding
            // normalized trial can retain 40 bits plus six guards.
            773 => &[8, 9, 11, 10, 12, 13, 12, 12, 11, 11, 10, 9],
            774 => &[8, 9, 11, 10, 12, 13, 12, 12, 11, 11, 10, 9],
            775 => &[8, 9, 11, 10, 10, 13, 12, 12, 11, 11, 11, 10],
            776 => &[8, 9, 11, 10, 12, 9, 12, 12, 12, 12, 11, 10],
            777 => &[6, 9, 9, 11, 10, 14, 12, 12, 12, 12, 11, 10],
            778 => &[6, 8, 11, 11, 10, 12, 13, 12, 12, 12, 11, 10],
            779 => &[6, 8, 11, 11, 10, 12, 13, 12, 12, 12, 11, 10],
            780 => &[6, 9, 11, 11, 10, 12, 13, 12, 11, 12, 11, 10],
            800 => &[9, 9, 12, 11, 11, 10, 10, 9, 11, 10, 9, 8, 9],
            820 => &[8, 11, 11, 12, 12, 11, 11, 10, 12, 11, 10, 9],
            _ => &[],
        };
        if !widths.is_empty() {
            set_lehmer_q_cap(cap);
            return paired_specs(cap, widths);
        }
    }
    if use_mid_schedule(cap) {
        set_lehmer_q_cap(cap);
        return paired_specs(cap, mid_widths(cap));
    }
    let widths = paired_widths(cap);
    if !widths.is_empty() && staged_v4() && lehmer_local_tape_enabled()
        && std::env::var_os("LEHMER_INV_MAX_B").is_none()
        && std::env::var("LEHMER_CHECKPOINT").as_deref() != Ok("0")
        && std::env::var_os("LEHMER_CKPT_P").is_none()
        && std::env::var_os("LEHMER_CKPT_R").is_none()
    {
        set_lehmer_q_cap(cap);
        return paired_specs(cap, widths);
    }
    inv_sched_for_cap_with_extra(cap, 0)
}

/// Exact 1D shortest-path DP for no-payload schedule with `extra_live` persistent qubits (e.g. 256 for 3REG `T2/T3`),
/// keeping candidate precision specs identical to `cap - extra_live` while evaluating under exact runtime `cap`.
pub fn inv_sched_for_cap_with_extra(cap: usize, extra_live: usize) -> Vec<ColSpec> {
    let eff_cap = cap - extra_live;
    let max_b: usize = if eff_cap >= 820 { 14 } else if eff_cap >= 780 { 12 } else if eff_cap >= 740 { 10 } else if eff_cap >= 705 { 8 } else { 6 };
    // Explore wider inverse columns only where the local tape fits.
    let max_b = if eff_cap >= 1040 { 24 } else if eff_cap >= 850 { 15 } else { max_b };
    let mid = staged_v4() && (750..=850).contains(&eff_cap) && extra_live == 0;
    let max_b = if mid { max_b.max(14) } else { max_b };
    let max_b = env_usize("LEHMER_INV_MAX_B", max_b).clamp(2, 24);
    let mut dp = vec![u64::MAX; 129];
    let mut prev: Vec<Option<(usize, ColSpec)>> = vec![None; 129];
    dp[0] = 0;
    for tprev in 0..128 {
        if dp[tprev] == u64::MAX { continue; }
        // The six-step trial no longer fits the last columns below 765.
        let min_b = if mid && eff_cap < 765 && tprev >= 105 {
            4
        } else if mid && max_b >= 7 {
            6
        } else if tprev == 0 { 2usize } else { 1usize };
        let step_max = if (690..704).contains(&eff_cap) && tprev >= 114 { 1 } else { max_b };
        for b_step in min_b..=step_max.min(128 - tprev) {
            set_lehmer_q_cap(eff_cap);
            let (mut safe, rescue) = candidate_col_specs_tiered(eff_cap, tprev, b_step, false);
            // Try only the widest guard and quotient for each new step.
            if mid { safe.truncate(1); }
            let mut min_pk = usize::MAX;
            let mut best: Option<(u64, ColSpec)> = None;
            let mut last_fit_q0: Option<usize> = None;
            for cs in safe {
                if last_fit_q0 == Some(cs.q0_bits) { continue; }
                let (pk, cost) = eval_inv_col_cost_with_extra(cap, extra_live, &cs);
                if pk < min_pk { min_pk = pk; }
                if pk <= cap {
                    last_fit_q0 = Some(cs.q0_bits);
                    if best.as_ref().map_or(true, |(bc, _)| cost < *bc) {
                        best = Some((cost, cs));
                    }
                    if eff_cap >= 690 { break; }
                }
                if pk > cap + 16 && best.is_none() { break; }
            }
            if best.is_none() {
                for cs in rescue {
                    let (pk, cost) = eval_inv_col_cost_with_extra(cap, extra_live, &cs);
                    if pk < min_pk { min_pk = pk; }
                    if pk <= cap {
                        best = Some((cost, cs));
                        break;
                    }
                    if b_step >= 2 && pk > cap + 16 { break; }
                }
            }
            if let Some((cost, cs)) = best {
                let nc = dp[tprev].saturating_add(cost);
                if nc < dp[tprev + b_step] {
                    dp[tprev + b_step] = nc;
                    prev[tprev + b_step] = Some((tprev, cs));
                }
            } else if b_step >= 2 && min_pk > cap + 10 && !(mid && eff_cap < 765 && b_step < 6) {
                break;
            }
        }
    }
    set_lehmer_q_cap(cap);
    assert!(dp[128] < u64::MAX, "inv_sched_for_cap({cap}, extra={extra_live}) infeasible");
    let mut sched = Vec::new();
    let mut cur = 128usize;
    while cur > 0 {
        let (p, cs) = prev[cur].unwrap();
        sched.push(cs);
        cur = p;
    }
    sched.reverse();
    sched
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
    f_self_dual_checkpoint(b, ring, sign_lane, Some(m_bit_out), sched, dirty, invert, &[]);
}

fn erase_previous_remainder(
    b: &mut B,
    ring: &[QubitId],
    q: &[QubitId],
    prev: &[QubitId],
    tail: usize,
    dirty: &[QubitId],
) {
    let cap = lehmer_q_cap();
    // P is redundant given the other three words. On return,
    // restore P = (p - R*Y)/Q from a fresh zero word.
    let t = q.len();
    let y: Vec<_> = ring.iter().rev().take(t).copied().collect();
    // When the full dividend fits, compute p - R*Y in 256 bits
    // and divide by Q exactly. The high crossing bits are zero before
    // division. The quotient occupies prev, freeing all t pad wires.
    if cap - b.live as usize >= 2 * t + 2 {
        b.ledger(7);
        let pad = b.alloc_n(t);
        let product = [prev, &pad].concat();
        let (c0, h) = (b.alloc(), b.alloc());
        let bank = b.alloc_n(cap - b.live as usize);
        b.begin();
        xor_field_prime(b, &product[..256]);
        short_mac(b, &product[..256], &ring[..256 - t], &y, true, c0, h,
            &[&product[256..], &bank].concat(), dirty);
        super::lehmer_inv::divide_exact_in_place(b, &product, q, None, c0, h, &bank, dirty);
        let produce = b.end_fresh_word(prev);
        b.play(&produce, true);
        b.free_n(&bank);
        b.free(h);
        b.free(c0);
        b.free_n(&pad);
        b.ledger(7);
        return;
    }
    // With less space keep the original 22-bit valuation limit
    // and carry tail. Only the low len(P)+22 bits are needed before
    // removing the power of two.
    let pad = b.alloc_n(22);
    let z = [&prev[..], &pad].concat();
    let f = b.alloc_n(9);
    let (c0, h, tmp, one) = (f[0], f[1], f[2], f[3]);
    let ez = &f[4..];
    let pool = b.alloc_n(cap - b.live as usize);
    b.ledger(7);
    b.begin();
    b.x(one);
    v2_probe_pool(b, &q[..23], ez, 22, None, tmp, &pool, dirty);
    barrel_rot(b, &q, ez, true);
    barrel_rot(b, &z, ez, false);
    super::lehmer_inv::mul_odd_signed(b, &z, &q, tail, one, c0, h, &pool, dirty);
    barrel_rot(b, &q, ez, false);
    v2_probe_pool(b, &q[..23], ez, 22, None, tmp, &pool, dirty);
    short_mac(b, &z, &ring[..256 - t], &y, false, c0, h, &pool, dirty);
    let loan = [dirty, &pool].concat();
    add_const_u64(b, &z, super::modp_frogdrop::C, None, false, &loan);
    if z.len() > 256 {
        add_const_u64(b, &z[256..], 1, None, true, &loan);
    }
    b.x(one);
    let erase = b.end();
    b.begin();
    b.play(&erase, true);
    let produce = b.end_fresh_word(&prev);
    b.play(&produce, true);
    b.ledger(7);
    b.free_n(&pool);
    b.free_n(&f);
    b.free_n(&pad);
}

fn forward_widths(cap: usize) -> &'static [usize] {
    match cap {
        1480 => &[6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 8],
        900 | 960 | 1000 | 1040 | 1080 => &[8, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6],
        880 | 890 => &[7, 7, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6],
        _ => unreachable!("missing four-register forward schedule for Q={cap}"),
    }
}

// Each forward witness holds a, c, parity and cp until the paired
// traversal comes back from the product or phase repair.
fn retained_matrices(cap: usize) -> usize {
    if cap == 1480 { 4 } else { 0 }
}

fn four_schedule(cap: usize, sched: &[ColSpec]) -> bool {
    let widths = paired_widths(cap);
    !widths.is_empty()
        && sched.iter().map(|cs| cs.b_step).eq(widths.iter().copied())
        && std::env::var_os("LEHMER_CKPT_P").is_none()
        && std::env::var_os("LEHMER_CKPT_R").is_none()
}

fn xor_field_prime(b: &mut B, prev: &[QubitId]) {
    for (i, &bit) in prev.iter().enumerate() {
        if i >= 64 || (0u64.wrapping_sub(super::modp_frogdrop::C) >> i) & 1 != 0 {
            b.x(bit);
        }
    }
}

// The fourth register holds the previous remainder. It starts and ends
// at p and shrinks with the remainder pair as the denominator pair grows.
fn four_pair(
    b: &mut B,
    ring: &[QubitId],
    sign: QubitId,
    m: QubitId,
    sched: &[ColSpec],
    dirty: &[QubitId],
    keep: &[usize],
) -> Vec<QubitId> {
    let cap = lehmer_q_cap();
    let mut q = Vec::new();
    let mut prev = b.alloc_n(256);
    xor_field_prime(b, &prev);
    let mut saved = Vec::new();
    // R < 2^(256-t). The same crossing quotient limit used
    // by Step 0 bounds P = digit*R + S < 2^crossing R.
    let crossing = sched.iter().map(|cs| cs.q0_bits).max().unwrap();
    let plen = |t: usize| (256 - t + crossing).min(256);
    // Each half terminates at the same 128-bit threshold. Before
    // SWITCH the division tape dominates, while on the dual descent
    // most matrices come from checkpoints. Price widths separately.
    let widths = forward_widths(cap);
    let retain = retained_matrices(cap);
    let fwd = paired_specs(cap, widths);
    // Keep the next crossing when it misses this threshold. At t the
    // low words are R,Q. After a successful column we store P,Y as
    // usual. After a miss we carry S=P mod R and T=Y+(P/R)Q,
    // or a partial division for one column on a guaranteed miss.
    // Q's newest bits tell which case occurred. P needs at most the
    // previous step width of extension on a hit, since Q >= 2^tprev.
    // On a miss S fits beside R and the remaining high bits hold T.
    // At 880 and 890 qubits the first two seven-bit columns need
    // the original compact P. Start carrying misses after both.
    let start = if cap < 900 { 2 } else { 1 };
    // The final column must always finish the division before SWITCH.
    let can_split = |i: usize| {
        i >= start && i + 1 < fwd.len() && fwd[i - 1].b_step == 6 && fwd[i].b_step == 6
    };
    for (i, cs) in fwd.iter().enumerate() {
        q.extend(b.alloc_n(cs.b_step));
        if i == 0 {
            b.x(q[0]);
        }
        let capture = (i + retain >= fwd.len()).then_some(&mut saved);
        let prior = (i >= start).then(|| Crossing {
            last: if i == start { 0 } else { fwd[i - 1].b_step },
            split_here: can_split(i),
            split_before: can_split(i - 1),
        });
        four_column(b, ring, &prev, &q, cs, sign, dirty, &[], capture, prior);
        let need = if i + 1 >= start { 256 - cs.ti + crossing } else { plen(cs.ti) };
        prev.extend(b.alloc_n(need.saturating_sub(prev.len())));
        b.free_n(&prev.split_off(need));
    }

    // P*Q + R*Y = p. At the midpoint the dual has (P,R,Q,Y)
    // = (Q,Y,P,R) if P fits. Otherwise perform one Euclidean
    // division on P,R, transfer its quotient to Y,Q, and exchange.
    b.ledger(11);
    let r = &ring[..128];
    let y: Vec<_> = ring.iter().rev().take(128).copied().collect();
    let f = b.alloc_n(3);
    let (delta, c0, h) = (f[0], f[1], f[2]);
    let digit = b.alloc_n(crossing);
    let pool = b.alloc_n(cap - b.live as usize);
    nz_probe_pool(b, &prev[128..], delta, None, &pool, dirty);
    b.x(delta);
    b.cx(delta, sign);
    b.cx(sign, m);
    b.x(delta);
    // A miss has T >= M=2^128, hence R < M. With Q,Y < M/2
    // the identity P*Q + R*Y = p forces P >= M. Its exchange is
    // already advanced. Only an overflow in P itself needs division.
    let last = fwd.last().unwrap().b_step;
    let (&advance, bank) = pool.split_first().unwrap();
    nz_probe_pool(b, &prev[128..128 + last], advance, None, bank, dirty);
    super::lehmer_inv::fresh_division_fit(b, &prev, r, &digit, advance, c0, h, bank, dirty);
    prev[128..].rotate_left(last);
    // With delta now indicating overflow, delta=0 means (P,R,Q,Y)
    // must become (Q,Y,P,R). For delta=1 put Y+digit*Q into P
    // and move the reduced P to Y.
    cswap_regs(b, delta, &prev[..128], &y);
    step0_division(b, &prev, &q, &digit, advance, c0, h, bank, dirty, &[], true);
    b.cx(delta, advance);
    b.x(advance);
    nz_probe_pool(b, &q[128 - last..], advance, None, bank, dirty);
    b.x(delta);
    cswap_regs(b, delta, &prev[..128], &q);
    cswap_regs(b, delta, r, &y);
    b.x(delta);
    cswap_regs(b, delta, r, &q);
    nz_probe_pool(b, &prev[128..], delta, None, &pool, dirty);
    b.free_n(&pool);
    b.free_n(&digit);
    b.free_n(&f);
    b.ledger(11);

    // A compact checkpoint accumulates on the dual descent. Release
    // P when it would crowd out the remaining column workspaces.
    let cutoff = match cap {
        1480 => 0,
        1080 => 54,
        1040 => 64,
        1000 => 64,
        960 => 83,
        890 | 900 => 80,
        880 => 116,
        _ => unreachable!(),
    };
    assert!(sched.iter().any(|cs| cs.tprev == cutoff));
    for (i, cs) in sched.iter().enumerate().rev() {
        if cs.tprev < cutoff {
            if !prev.is_empty() {
                erase_previous_remainder(b, ring, &q, &prev, cs.tail, dirty);
                b.free_n(&prev);
                prev.clear();
            }
            let extra = b.alloc_n(keep[i]);
            b.begin();
            h_col_checkpoint(b, ring, &q, cs, sign, dirty, &extra);
            let rec = b.end();
            b.play(&rec, true);
            saved.extend(extra);
            if i == 0 {
                b.x(q[0]);
            }
            b.free_n(&q.split_off(cs.tprev));
            continue;
        }
        prev.extend(b.alloc_n(plen(cs.tprev) - prev.len()));
        let extra = b.alloc_n(keep[i].min(3 * cs.b_step + 2));
        b.begin();
        four_column(b, ring, &prev, &q, cs, sign, dirty, &extra, None, None);
        let rec = b.end();
        b.play(&rec, true);
        saved.extend(extra);
        if i == 0 {
            b.x(q[0]);
        }
        b.free_n(&q.split_off(cs.tprev));
    }
    xor_field_prime(b, &prev);
    b.free_n(&prev);
    saved
}

#[derive(Clone, Copy)]
struct Crossing {
    // Zero denotes the ordinary P,Y returned by the opening column.
    last: usize,
    split_here: bool,
    split_before: bool,
}

fn four_column(
    b: &mut B,
    ring: &[QubitId],
    prev: &[QubitId],
    q: &[QubitId],
    cs: &ColSpec,
    sign: QubitId,
    dirty: &[QubitId],
    saved: &[QubitId],
    retain: Option<&mut Vec<QubitId>>,
    prior: Option<Crossing>,
) {
    use super::lehmer_inv::{predict_trial_multithresh, stage5_reverse_euclid_uncompute};
    let cap = lehmer_q_cap();
    let (t, w) = (cs.tprev, cs.b_step);
    let n = 256 - t;
    let r = &ring[..n];
    let y_pad = b.alloc_n(w);
    let y = [
        &ring.iter().rev().take(t).copied().collect::<Vec<_>>()[..],
        &y_pad,
    ]
    .concat();
    let f = b.alloc_n(2);
    let (c0, h) = (f[0], f[1]);
    let full = saved.len() == 3 * w + 2;
    let act = if full { saved[3 * w + 1] } else { b.alloc() };
    let d = t.max(1);
    b.ledger(2);
    let first = t == 0;
    if prior.is_some() {
        assert!(saved.is_empty() && !first);
    } else if first && saved.is_empty() {
        // floor(p/R) < 2^w iff R > floor(p/2^w).
        let pool = b.alloc_n(cap - b.live as usize);
        b.begin();
        super::lehmer_inv::ge_probe_pool_fresh(b, &prev[w..], r, act, None, c0, &pool, dirty);
        b.x(act);
        let accept = b.end_fresh_word(&[act]);
        b.play(&accept, false);
        b.free_n(&pool);
    } else if saved.is_empty() {
        // Predict the fit on direct high slices. Retain 26 guard
        // bits even when the divisor is small and the digit is large.
        let m = cs.q0_bits;
        let cut = n.saturating_sub(lehmer_w0_max() + w + m + 3);
        let inplace = cap - (b.live as usize) < prev.len() - cut + m + 24;
        let num = b.alloc_n(if inplace { 0 } else { prev.len() - cut });
        let digit = b.alloc_n(m);
        let overflow = b.alloc();
        let pool = b.alloc_n(extra_pool(b, cap, 0, 256));
        b.begin();
        for (&a, &v) in prev[cut..].iter().zip(&num) {
            b.cx(a, v);
        }
        // Only the saturating quotient feeds the fit test. Its signed
        // residual is private until the division is undone or measured.
        super::lehmer_inv::private_trial_division(
            b, if inplace { &prev[cut..] } else { &num }, &r[cut..], &digit,
            false, c0, h, &pool, dirty,
        );
        let div = if inplace {
            b.end()
        } else {
            b.end_fresh_word(&[&num[..], &digit].concat())
        };
        b.begin();
        b.play(&div, false);
        // Y <= Q, also after a common low cut. The leading digit
        // test therefore bounds Y + digit*Q by twice the threshold.
        super::lehmer_inv::check_t_next0_fits_inplace_buf(
            b, &y[..d], &y[d..], &q[..d], &digit, cs.ti, act, &[overflow],
            c0, h, &pool, dirty,
        );
        b.play(&div, true);
        let accept = b.end_fresh_word(&[act]);
        b.play(&accept, false);
        b.free_n(&pool);
        b.free(overflow);
        b.free_n(&digit);
        b.free_n(&num);
    } else if !full {
        let pool = b.alloc_n(w);
        nz_probe_pool(b, &saved[w..2 * w], act, None, &pool, dirty);
        b.free_n(&pool);
    }
    b.ledger(2);
    b.ledger(3);
    // The first column has Q=1, Y=0. Copy its exact digit directly
    // to Y. Rebuild the division with the current pool on erasure,
    // since the trial matrix now occupies some of the original bank.
    let division = |b: &mut B, digit: &[QubitId], erase: bool| {
        let pool = b.alloc_n(cap - b.live as usize);
        b.begin();
        xor_field_prime(b, prev);
        super::lehmer_inv::fresh_division_fit(b, prev, r, digit, act, c0, h, &pool, dirty);
        let producer = b.end_fresh_word(&[prev, digit].concat());
        b.play(&producer, erase);
        b.free_n(&pool);
    };
    let opening = if first {
        xor_field_prime(b, prev);
        let digit = b.alloc_n(cs.q0_bits);
        division(b, &digit, false);
        for (&src, &dst) in digit.iter().zip(&y) { b.cx(src, dst); }
        Some(digit)
    } else if let Some(Crossing { last, split_here, split_before }) = prior {
        // Advance once per crossing, even if it will span several
        // thresholds. The last ordinary column returned P,Y on
        // both branches, so its successor always advances.
        let digit = b.alloc_n(prev.len() - n);
        let advance = b.alloc();
        let split = b.alloc();
        let finish = b.alloc();
        let pool = b.alloc_n(cap - b.live as usize);
        // Q in [2^(t-12), 2^(t-6)) identifies a miss immediately
        // following an ordinary advance. The high R bit distinguishes
        // a deferred digit from a completed miss. Q and R are unchanged
        // until the map, so the flags can be reversed exactly.
        b.begin();
        if last == 0 {
            b.x(advance);
        } else {
            nz_probe_pool(b, &q[t - last..t], advance, None, &pool, dirty);
        }
        if split_here {
            assert!(w == 6 && (last == 0 || last == 6) && digit.len() <= 23);
            b.cx(advance, split);
            nz_probe_pool(b, &r[n - w - 1..], split, Some(advance), &pool, dirty);
        }
        if split_before {
            assert_eq!(last, 6);
            let (&enabled, bank) = pool.split_first().unwrap();
            b.x(advance);
            b.x(r[n - 1]);
            b.and_c(advance, r[n - 1], enabled);
            nz_probe_pool(b, &q[t - 2 * last..t - last], finish, Some(enabled), bank, dirty);
            b.and_u(advance, r[n - 1], enabled);
            b.x(r[n - 1]);
            b.x(advance);
            b.cx(finish, advance);
        }
        let tag = b.end();
        b.play(&tag, false);
        // On a new six-bit crossing, P*Q <= p and Q >= 2^(t-6).
        // For R >= 2^(n-7) the digit therefore fits in 13 bits.
        // Otherwise R*T + S*Q = p with S < R forces T >= 2^(t+6).
        // Defer the low ten bits in this guaranteed miss. The partial
        // remainder P mod (R << 10) fits in n+3 bits. At the next
        // boundary it occupies the low n+10 bits (n has fallen by six),
        // with the upper digit stored immediately above it.
        let k = 10;
        let m = if split_here { 13 } else { digit.len() };
        // Move only the saved bits that overlap the dividend.
        let (overlap, bank) = pool.split_at(if split_before { m - k } else { 0 });
        if split_before {
            cswap_regs(b, finish, &prev[n + k..n + m], overlap);
        }
        let (pad, bank) = bank.split_at(if split_here { k } else { 0 });
        // Shifting the divisor lets us undo each swap using a local
        // AND witness, since R is preserved. With a smaller bank shift
        // the dividend down instead and restore its low bits afterwards.
        let shift_r = split_here && cap == 1480;
        let count = if shift_r { bank.len().saturating_sub(n + 24).min(n) } else { 0 };
        let (taps, bank) = bank.split_at(count);
        let word = if shift_r { [r, pad].concat() } else { [&prev[..n + m], pad].concat() };
        b.begin();
        if shift_r {
            for j in (0..n).rev() {
                let (x, y) = (word[j], word[j + k]);
                if let Some(&delta) = taps.get(j) {
                    b.cx(x, y);
                    b.and_c(split, y, delta);
                    b.cx(delta, x);
                    b.cx(x, y);
                } else {
                    b.cswap(split, x, y);
                }
            }
        } else if split_here {
            for j in 0..n + m {
                b.cswap(split, word[j], word[j + k]);
            }
        }
        let slide = b.end();
        b.play(&slide, false);
        let divisor = if shift_r { &word[..n + 3] } else { r };
        super::lehmer_inv::fresh_division_fit(
            b, &prev[..n + m], divisor, &digit[..m], advance, c0, h, bank, dirty,
        );
        b.play(&slide, true);
        if split_before {
            cswap_regs(b, finish, &digit[k..m], overlap);
            cswap_regs(b, finish, &digit[m..], &prev[n + m..]);
        }
        let (held, bank) = pool.split_at(if split_here { digit.len() - w } else { 0 });
        if split_here {
            cswap_regs(b, split, &prev[n..n + 3], &held[..3]);
            cswap_regs(b, split, &digit[..digit.len() - k], &held[k - w..]);
            b.cx(split, advance);
        }
        let high = [&prev[n + last..], &prev[n..n + last]].concat();
        let next = [&y[..t], &high].concat();
        step0_division(b, &next, &q[..t], &digit, advance, c0, h, bank, dirty, &[], true);
        nz_probe_pool(b, &high[w..], act, None, bank, dirty);
        b.x(act);
        for (&bit, &dst) in high.iter().zip(&y_pad) { b.swap(bit, dst); }
        // Pack T >> ti below the w cleared slots for the next column.
        let shift = (last + w) % high.len();
        let reverse = |b: &mut B, bits: &[QubitId]| {
            for i in 0..bits.len() / 2 { b.swap(bits[i], bits[bits.len() - 1 - i]); }
        };
        reverse(b, &prev[n..n + shift]);
        reverse(b, &prev[n + shift..]);
        reverse(b, &prev[n..]);
        if split_here {
            cswap_regs(b, split, &prev[n..prev.len() - w], held);
            b.cx(split, act);
            b.cx(split, advance);
        }
        b.play(&tag, true);
        b.free_n(&pool);
        b.free(finish);
        b.free(split);
        b.free(advance);
        b.free_n(&digit);
        None
    } else {
        let digit = b.alloc_n(cs.q0_bits);
        let pool = b.alloc_n(cap - b.live as usize);
        if prev.len() <= r.len() + digit.len() && pool.len() >= prev.len() - r.len() + 10 {
            super::lehmer_inv::fresh_division_fit(b, prev, r, &digit, act, c0, h, &pool, dirty);
        } else {
            step0_division(b, prev, r, &digit, act, c0, h, &pool, dirty, &[], false);
        }
        step0_division(
            b,
            &y,
            &q[..d],
            &digit[..cs.ti.min(digit.len())],
            act,
            c0,
            h,
            &pool,
            dirty,
            &[],
            true,
        );
        b.free_n(&pool);
        b.free_n(&digit);
        None
    };
    b.ledger(3);

    b.ledger(4);
    let (a, c, par) = if saved.is_empty() {
        (b.alloc_n(w), b.alloc_n(w), b.alloc())
    } else {
        (saved[..w].to_vec(), saved[w..2 * w].to_vec(), saved[2 * w])
    };
    let cp = if full {
        saved[2 * w + 1..3 * w + 1].to_vec()
    } else {
        b.alloc_n(w)
    };
    if saved.is_empty() {
        let bits = (2 * w + env_usize("LEHMER_COMMON_PAD", if lehmer_w9_3reg() { 25 } else { 28 }))
            .max(cs.w + 6);
        let cut = cs.ti.saturating_sub(
            w + env_usize("LEHMER_TH_GUARD", if lehmer_w9_3reg() { 19 } else { 24 }),
        );
        // R and S have the same scale. When the tape is tight,
        // run the trial on their actual high slices and restore them.
        let private = cap - b.live as usize >= 2 * bits + multithresh_direct_ac_need(w, true) + 4;
        let u = b.alloc_n(if private { bits } else { 0 });
        let v = b.alloc_n(u.len());
        let top_r = &r[n - bits..];
        let top_s = &prev[n - bits..n];
        b.begin();
        for (&s, &z) in top_r.iter().zip(&u).chain(top_s.iter().zip(&v)) {
            b.cx(s, z);
        }
        let copy = b.end_fresh_word(&[&u[..], &v].concat());
        b.play(&copy, false);
        b.begin();
        let mut retired = false;
        let (ru, rv) = if private {
            (&u[..], &v[..])
        } else {
            (top_r, top_s)
        };
        assert!(
            predict_trial_multithresh(
                b,
                ru,
                rv,
                &q[cut..],
                &y[cut..],
                act,
                &a,
                &c,
                &cp,
                par,
                c0,
                h,
                &[],
                dirty,
                None,
                true,
                true,
                0,
                if private { Some(&mut retired) } else { None }
            ),
            "four trial"
        );
        let mat = b.end_fresh_word(&[&a[..], &c, &cp, &[par]].concat());
        b.play(&mat, false);
        if retired {
            b.close_after_trial(&copy, &[]);
        } else {
            b.play(&copy, true);
        }
        b.free_n(&v);
        b.free_n(&u);
    } else if !full {
        b.begin();
        b.cx(act, par);
        uncompute_ac_from_bd(b, &[], &cp, &a, &c, par, act, cs.m_lim, c0, h, &[], dirty);
        b.cx(act, par);
        let prod = b.end_fresh_word(&cp);
        b.play(&prod, false);
    }
    b.cx(par, sign);
    b.ledger(4);
    // P = S after the first division. With k further steps the
    // coefficients satisfy
    //    R' = (-1)^k (c*S - cp*R),   R = c*P' + a*R'
    //    Q' = c*Y + cp*Q,            c*Y' = a*Q' + (-1)^k Q.
    // On inactive lanes all coefficients and both flags are zero.
    // The pivot c can be even. Use the exact non-restoring divider
    // backwards for multiplication, with a clean upper limb for c*S.
    // On disabled lanes it substitutes one and the swaps are skipped.
    if let Some(digit) = opening {
        b.ledger(3);
        division(b, &digit, true);
        b.free_n(&digit);
        b.ledger(3);
    }
    let pool = b.alloc_n(cap - b.live as usize);
    let (pad, bank) = pool.split_at(w);
    let scale = |b: &mut B, z: &[QubitId], div: bool| {
        b.begin();
        super::lehmer_inv::divide_exact_in_place(b, z, &c, Some(act), c0, h, bank, dirty);
        let rec = b.end();
        b.play(&rec, !div);
    };
    cswap_regs(b, act, q, &y);
    b.cx(act, par);
    if !first {
        let s = &prev[..n];
        b.ledger(17);
        cswap_regs(b, act, r, s);
        let wide_r = [r, pad].concat();
        scale(b, &wide_r, false);
        super::lehmer_inv::signed_accumulate(b, &wide_r, s, &cp, par, true, c0, h, bank, dirty);
        b.ledger(17);
        b.ledger(18);
        short_mac(b, s, r, &a, true, c0, h, &pool, dirty);
        scale(b, &[s, pad].concat(), true);
        b.ledger(18);
    }
    b.ledger(5);
    scale(b, &[q, pad].concat(), false);
    if first {
        // Q was one on active lanes. On inactive lanes cp is zero.
        super::lehmer_inv::add_unsigned(b, q, &cp, false, c0, h, &pool, dirty);
    } else {
        short_mac(b, q, &y, &cp, false, c0, h, &pool, dirty);
    }
    let wide_y = [&y[..], pad].concat();
    super::lehmer_inv::signed_accumulate(b, &wide_y, q, &a, par, false, c0, h, bank, dirty);
    scale(b, &wide_y, true);
    b.cx(act, par);
    b.ledger(5);
    if first {
        super::lehmer_inv::first_remainders(b, r, prev, q, &y, &c, &a, par, act, c0, h, &pool, dirty);
    }
    b.free_n(&pool);
    let clear_act = |b: &mut B, bits: &[QubitId]| {
        let pool = b.alloc_n(w);
        b.begin();
        super::lehmer_inv::nz_probe_pool_fresh(b, bits, act, None, &pool, dirty);
        let nz = b.end();
        b.play(&nz, true);
        b.free_n(&pool);
    };
    if prior.is_none() {
        clear_act(b, &c);
        if !full { b.free(act); }
    }
    b.ledger(10);
    if let Some(witness) = retain {
        witness.extend(a);
        witness.extend(c);
        witness.push(par);
        witness.extend(cp);
    } else {
        // On a miss S5 needs both inputs below 2^t. Keep act
        // through the call and clear it from the new high Q bits.
        let mask = |b: &mut B| {
            if prior.is_some() {
                b.x(act);
                cswap_regs(b, act, &y_pad, &prev[prev.len() - w..]);
                b.x(act);
            }
        };
        mask(b);
        b.begin();
        stage5_reverse_euclid_uncompute(
            b,
            q,
            &y,
            t,
            w,
            cs.m_lim,
            &a,
            &c,
            &cp,
            par,
            c0,
            h,
            &[],
            dirty,
        );
        let erase = b.end();
        b.begin();
        b.play(&erase, true);
        let mat = b.end_fresh_word(&[&a[..], &c, &cp, &[par]].concat());
        b.play(&mat, true);
        mask(b);
        if !full {
            b.free_n(&cp);
        }
        if saved.is_empty() {
            b.free(par);
            b.free_n(&a);
            b.free_n(&c);
        }
    }
    b.ledger(10);
    if prior.is_some() {
        clear_act(b, &q[t..]);
        b.free(act);
    }
    for k in 0..w {
        b.swap(y_pad[k], ring[255 - t - k]);
    }
    b.free_n(&y_pad);
    b.free_n(&f);
}

fn f_self_dual_checkpoint(
    b: &mut B, ring: &[QubitId], sign_lane: QubitId, m_bit_out: Option<QubitId>,
    sched: &[ColSpec], dirty: &[QubitId], invert: bool, keep: &[usize],
) -> Vec<QubitId> {
    let mut saved = Vec::new();
    let mut q_reg: Vec<QubitId> = Vec::with_capacity(128);
    let mut col_recs: Vec<(usize, Vec<super::builder::G>, (Vec<u64>, Vec<u64>))> = Vec::with_capacity(sched.len());
    let prev_allow = b.allow_rec_free;
    b.allow_rec_free = true;

    if b.stage_words && staged_v4() && !invert && four_schedule(lehmer_q_cap(), sched)
        && std::env::var("LEHMER_CHECKPOINT").as_deref() != Ok("0")
    {
        assert_eq!(keep.len(), sched.len(), "missing four-register checkpoint plan");
        let result = four_pair(b, ring, sign_lane, m_bit_out.unwrap(), sched, dirty, keep);
        b.allow_rec_free = prev_allow;
        return result;
    }

    for (idx, cs) in sched.iter().enumerate() {
        #[cfg(test)]
        if b.ledger_sink.is_some() {
            eprintln!("INV_COL {} {} {} {} {} {} {}", cs.tprev, cs.b_step, cs.w,
                cs.q0_bits, cs.m_lim, cs.emax, cs.tail);
        }
        let grow = cs.ti - q_reg.len();
        q_reg.extend(b.alloc_n(grow));
        if idx == 0 { b.x(q_reg[0]); }
        b.begin();
        h_col_256(b, ring, &q_reg, cs, sign_lane, dirty);
        let rec = b.end();
        b.play(&rec, false);
        col_recs.push((grow, rec, std::mem::take(&mut b.col_sig)));
    }

    let last = sched.last().unwrap();
    let cap = lehmer_q_cap();
    let (sw_q0, sw_emax) = switch_inv_params(cap);
    if !invert {
        b.ledger(11);
        switch_midpoint_256(b, ring, &q_reg, sw_q0, sw_emax, last.tail, sign_lane, m_bit_out, dirty);
        b.ledger(11);
    } else {
        b.begin();
        switch_midpoint_256(b, ring, &q_reg, sw_q0, sw_emax, last.tail, sign_lane, m_bit_out, dirty);
        let sw_rec = b.end();
        b.play(&sw_rec, true);
    }

    for (idx, (grow, rec, sig)) in col_recs.into_iter().enumerate().rev() {
        // Once a checkpoint is live, older columns must be laid out
        // again, even when their own coefficients are not retained.
        if !saved.is_empty() || keep.get(idx).copied().unwrap_or(0) != 0 {
            let extra = b.alloc_n(keep[idx]);
            b.begin();
            h_col_checkpoint(b, ring, &q_reg, &sched[idx], sign_lane, dirty, &extra);
            // The regenerated column must invert the recorded one on every
            // input, not just on sampled shots. A retained matrix comes
            // exactly from S5, and a retained digit needs no predictor.
            // Every other approximation must make the same choice.
            let regen = std::mem::take(&mut b.col_sig);
            if regen.0 != [0] {
                assert_eq!(regen.0, sig.0, "column {idx}: regenerated Step0 predictor differs");
            }
            if extra.is_empty() {
                assert_eq!(regen.1, sig.1, "column {idx}: regenerated trial differs");
            }
            #[cfg(test)]
            if b.ledger_sink.is_some() {
                eprintln!("INV_REGEN {idx} keep={} sig={:?} regen={:?}", extra.len(), sig, regen);
            }
            let column = b.end();
            b.play(&column, true);
            saved.extend(extra);
        } else {
            b.play(&rec, true);
        }
        if idx == 0 { b.x(q_reg[0]); }
        let new_len = q_reg.len() - grow;
        let freed = q_reg.split_off(new_len);
        b.free_n(&freed);
    }
    assert!(q_reg.is_empty());
    b.allow_rec_free = prev_allow;
    saved
}

// The storage survives the product, with 771 live wires before its
// workspace. Allow the consuming product down to four controls, and
// keep at least 24 wires for paired repair or 67 for phase-only repair.
// Each retained column skips its dual Step 1.1 trial on the return trip.
// `base_live` is the live count when the inversion starts.
fn checkpoints(sched: &[ColSpec], repair: bool, base_live: usize) -> Vec<usize> {
    if !staged_v4() || std::env::var("LEHMER_CHECKPOINT").as_deref() == Ok("0") {
        return Vec::new();
    }
    let cap = lehmer_q_cap();
    let floor = if repair {
        if (795..838).contains(&cap) { 24 } else { 67 }
    } else if (795..=850).contains(&cap) { 4 } else { 24 };
    // Below 771 + floor no checkpoint fits, and the budget subtraction
    // would saturate to zero while the final assert still fired.
    if 771 + floor > cap { return Vec::new(); }
    if cap == 1480 && four_schedule(cap, sched) {
        // All dual matrices fit, including cp and act. Column zero
        // already has P, so it needs no separate leading digit.
        let plan: Vec<_> = sched.iter().map(|cs| 3 * cs.b_step + 2).collect();
        let forward: usize = forward_widths(cap).iter().rev().take(retained_matrices(cap))
            .map(|w| 3 * w + 1).sum();
        let work = cap - 771 - forward - plan.iter().sum::<usize>();
        assert!(work >= floor);
        if std::env::var_os("LEHMER_PRINT_CKPT").is_some() {
            eprintln!("CKPT_PLAN repair={repair} forward={forward} plan={plan:?} work={work}");
        }
        return plan;
    }
    if cap == 1080 && four_schedule(cap, sched) {
        // Leave 57 wires for the product and 126 for repair.
        return sched.iter().enumerate().map(|(i, cs)| {
            if i > 0 && (!repair || i <= 7) { 2 * cs.b_step + 1 } else { 0 }
        }).collect();
    }
    // Experimental override: one code per column, 0 none, 1 compact
    // (a, c, parity), 2 full (also cp, q0 and the acceptance bit).
    let plan = if let Ok(spec) = std::env::var(if repair { "LEHMER_CKPT_R" } else { "LEHMER_CKPT_P" }) {
        let mut plan = vec![0; sched.len()];
        for (i, code) in spec.split(',').filter(|s| !s.is_empty()).enumerate() {
            let cs = &sched[i];
            plan[i] = match code.trim() {
                "0" => 0,
                "1" => 2 * cs.b_step + 1,
                "2" => 3 * cs.b_step + 2 + cs.q0_bits,
                other => panic!("bad checkpoint code {other}"),
            };
        }
        plan
    } else {
        plan_checkpoints(sched, cap.saturating_sub(771 + floor), base_live)
    };
    if std::env::var_os("LEHMER_PRINT_CKPT").is_some() {
        eprintln!("CKPT_PLAN repair={repair} plan={plan:?} work={}", cap - 771 - plan.iter().sum::<usize>());
    }
    assert!(771 + plan.iter().sum::<usize>() + floor <= cap);
    plan
}

// Fill the budget with one run of compact checkpoints. Measured EC64
// savings are about 740 T per retained wire on columns of 12 to 16 bits,
// less on narrower ones. Each column below the run is regenerated with
// less scratch, which costs a few thousand T. Retain the digits as well
// only when every column fits that way. Reject any run under which a
// regenerated column would choose a different approximation.
fn plan_checkpoints(sched: &[ColSpec], budget: usize, base_live: usize) -> Vec<usize> {
    let n = sched.len();
    let cap = lehmer_q_cap();
    let compact = |i: usize| 2 * sched[i].b_step + 1;
    let full = |i: usize| 3 * sched[i].b_step + 2 + sched[i].q0_bits;
    let value = |i: usize| compact(i) * if sched[i].b_step >= 11 { 10 } else { 7 };
    let mut runs = Vec::new();
    for lo in 1..n {
        let (mut hi, mut used, mut val) = (lo, 0, 0);
        while hi < n && used + compact(hi) <= budget {
            used += compact(hi);
            val += value(hi);
            hi += 1;
        }
        if hi > lo {
            runs.push((val as isize - 40 * (lo as isize - 1), used, lo, hi));
        }
    }
    runs.sort_by(|x, y| y.0.cmp(&x.0).then(y.1.cmp(&x.1)).then(x.2.cmp(&y.2)));
    let mut forward = Vec::new();
    for &(_, _, lo, hi) in &runs {
        let mut plan = vec![0; n];
        for i in lo..hi { plan[i] = compact(i); }
        if lo == 1 && hi == n && (0..n).map(full).sum::<usize>() <= budget {
            plan = (0..n).map(full).collect();
        }
        if forward.is_empty() {
            // A dry run that does not fit means the model of the live set
            // disagrees with the traversal. Plan nothing rather than guess.
            let Some(sigs) = sched.iter().map(|cs| dry_col_sig(cap, base_live, cs, 0, 0))
                .collect::<Option<Vec<_>>>() else { return Vec::new() };
            forward = sigs;
        }
        if regen_matches(cap, base_live, sched, &plan, &forward) {
            return plan;
        }
    }
    Vec::new()
}

// Apply the checks of `f_self_dual_checkpoint` to a plan before any gate
// is emitted, using count-only builds at the same live counts.
fn regen_matches(cap: usize, base_live: usize, sched: &[ColSpec], plan: &[usize],
                 forward: &[(Vec<u64>, Vec<u64>)]) -> bool {
    let mut prior = 0;
    for idx in (0..sched.len()).rev() {
        if prior == 0 && plan[idx] == 0 { continue; }
        let Some(regen) = dry_col_sig(cap, base_live, &sched[idx], prior, plan[idx]) else { return false };
        if regen.0 != [0] && regen.0 != forward[idx].0 { return false; }
        if plan[idx] == 0 && regen.1 != forward[idx].1 { return false; }
        prior += plan[idx];
    }
    true
}

// Approximation signature of a column built with `prior` checkpoint wires
// of later columns and `extra` of its own. None if it would not fit.
fn dry_col_sig(cap: usize, base_live: usize, cs: &ColSpec, prior: usize, extra: usize)
    -> Option<(Vec<u64>, Vec<u64>)> {
    let mut b = B::new();
    b.count_only = true;
    b.peep = false;
    b.allow_rec_free = true;
    let ring = b.alloc_n(256);
    let dirty = b.alloc_n(256);
    let _rest = b.alloc_n(base_live - 513);
    let sign_lane = b.alloc();
    let q_reg = b.alloc_n(cs.ti);
    let _prior = b.alloc_n(prior);
    let saved = b.alloc_n(extra);
    // A compact checkpoint reuses the fused predictor at full precision.
    if extra != 0 && extra != 3 * cs.b_step + 2 + cs.q0_bits
        && (cs.tprev == 0 || col_w0_tab(cap, b.live as usize + 3, cs) != 26) {
        return None;
    }
    // Replay signatures include the private split trial and the
    // choice of shared Step 0. Price with the actual staged layout.
    if low_pareto() { b.stage_words = true; }
    h_col_checkpoint(&mut b, &ring, &q_reg, cs, sign_lane, &dirty, &saved);
    b.flush_dependency();
    (b.peak as usize <= cap).then_some(b.col_sig)
}

/// Complete 256-bit secp256k1 Quantum Affine EC Point Addition `(x, y) += (ox, oy)` using
/// Self-Dual Bounded-Overshoot Lehmer 3-of-4 Euclid + Macro-Block Payload!
/// Four traversals: `T1 = F_pl`, `T2 = F^{-1}`, `sq_horner`, `T3 = F`, `T4 = T1^{-1}`!
pub fn point_add_lehmer(b: &mut B, sched: &[ColSpec]) -> (Vec<QubitId>, Vec<QubitId>) {
    point_add_lehmer_pair(b, sched, &inv_sched_q715())
}

/// LEHMER_3REG=staged uses a temporary third register only during products.
/// The compact inverse releases all flags before the 256-wire product.
/// The previous block fold still starts at 24 work wires (Q795).
pub fn staged_products(cap: usize) -> bool {
    let staged = std::env::var("LEHMER_3REG").as_deref().unwrap_or("staged") == "staged";
    assert!(!staged || cap >= 795 || (cap >= 750 && staged_v4()), "sub-795 products require staged V4 and Q >= 750");
    staged
}

/// Opt in separately from the V3 word-pairing recipe. In particular,
/// the folded row planner must not affect other point-add dispatches.
pub(super) fn staged_v4() -> bool {
    static ON: OnceLock<bool> = OnceLock::new();
    *ON.get_or_init(|| env_usize("LEHMER_STAGED_V4", 1) != 0
        && env_usize("LEHMER_STAGED_WORDS", 1) != 0
        && std::env::var("LEHMER_3REG").as_deref().unwrap_or("staged") == "staged")
}

pub(super) fn tail_band() -> bool {
    (750..=780).contains(&lehmer_outer_q_cap()) && (750..=780).contains(&lehmer_q_cap()) && staged_v4()
}

pub(super) fn low_pareto() -> bool {
    (750..830).contains(&lehmer_outer_q_cap()) && (750..830).contains(&lehmer_q_cap()) && staged_v4()
}

pub(super) fn shared_step0_guard() -> usize {
    if low_pareto() || staged_v4() && (750..=780).contains(&lehmer_q_cap()) { 3 } else { 2 }
}

// The first d digits are consumed reversibly into the product itself.
// The prefix is not measured on the nonzero denominator domain.
// Consequently only low 256-d mask bits enter the dual diagonal.
fn tight_staged_product(
    b: &mut B, x: &[QubitId], y: &[QubitId], repair: Option<&[crate::circuit::BitId]>,
) -> Vec<crate::circuit::BitId> {
    let available = lehmer_q_cap() - b.live as usize;
    assert!((238..260).contains(&available));
    // The direct seed enumerates all missing prefixes. With two or
    // more missing consumer bits, the packed rational pair is cheaper.
    if available < 257 {
        let pool = b.alloc_n(available);
        let result = super::pointadd_frogdrop::ratio_product(b, x, y, &pool, repair);
        b.free_n(&pool);
        return result;
    }
    let measured = (available - 2).min(256);
    let n = if repair.is_some() && available >= 255 { available - 4 } else { measured };
    let low = b.alloc_n(n);
    let z = [&low[..], &y[n..]].concat();
    let work = b.alloc_n(available - n);
    let masks = if let Some(m) = repair {
        assert_eq!(256, m.len());
        b.begin();
        let words = b.stage_words;
        b.stage_words = true;
        super::pointadd_frogdrop::tight_product(b, &z, x, &y[..n], &work, None);
        b.stage_words = words;
        let pair = b.play_staged_pair(false);
        super::pointadd_frogdrop::product_phase_bits(b, x, &z, n, measured, m, &work);
        b.undo_staged_pair(pair);
        Vec::new()
    } else {
        let m = b.fresh_bits(256);
        super::pointadd_frogdrop::tight_product(b, &z, x, &y[..n], &work, Some(&m[..n]));
        for (&src, &dst) in low.iter().zip(y) { b.swap(src, dst); }
        if n < 256 {
            // Outside the division domain, x=0 leaves D in the high
            // bits of the reversible seed. Move it to the measured
            // register as well so standalone multiplication gives zero.
            // For every nonzero x these extra HMR targets are zero.
            let d = 256 - n;
            let flag = work[0];
            b.begin();
            nz_probe_pool(b, x, flag, None, &low[d..], y);
            b.x(flag);
            let is_zero = b.end();
            b.play(&is_zero, false);
            cswap_regs(b, flag, &low[..d], &y[n..]);
            b.play(&is_zero, true);
            for (&q, &bit) in low[..d].iter().zip(&m[n..]) { b.hmr_to(q, bit); }
        }
        m
    };
    b.free_n(&work);
    b.free_n(&low);
    masks
}

/// As in the original Frogdrop division, the measured operand is redundant.
/// In a branch with X measurement mask m, the phase (-1)^(m . old_y)
/// is cancelled by the same mask on a reconstruction after the inversion.
/// Never measure an inversion scratch register or a sign bit.
pub(super) fn replace_by_product(b: &mut B, x: &[QubitId], y: &[QubitId]) -> Vec<crate::circuit::BitId> {
    if staged_v4() && (750..772).contains(&lehmer_q_cap()) {
        return tight_staged_product(b, x, y, None);
    }
    let z = b.alloc_n(256);
    let work = lehmer_q_cap() - b.live as usize;
    let masks = b.fresh_bits(256);
    if env_usize("LEHMER_STAGED_CONSUME", 1) != 0 {
        super::pointadd_frogdrop::staged_product_consume(b, &z, y, x, work, &masks);
    } else {
        super::pointadd_frogdrop::staged_product(b, &z, y, x, work, false, false);
        for (&dst, &mask) in y.iter().zip(&masks) { b.hmr_to(dst, mask); }
    }
    for (&src, &dst) in z.iter().zip(y) { b.swap(src, dst); }
    b.free_n(&z);
    masks
}

/// Compute the measured string again, apply its phase, and erase the copy.
/// The last reconstruction must undo both signs before applying the mask.
pub(super) fn repair_product(
    b: &mut B, x: &[QubitId], y: &[QubitId], masks: &[crate::circuit::BitId],
    signs: Option<(QubitId, QubitId)>,
) {
    use super::pointadd_frogdrop::staged_product;
    if staged_v4() && (750..772).contains(&lehmer_q_cap()) {
        assert!(signs.is_none());
        tight_staged_product(b, x, y, Some(masks));
        return;
    }
    let available = lehmer_q_cap() - b.live as usize - 256;
    if staged_v4() && available >= 67 {
        return super::product_phase::repair(b, x, y, masks, signs, available);
    }
    let z = b.alloc_n(256);
    let work = lehmer_q_cap() - b.live as usize;
    let fix = |b: &mut B| {
        if let Some((r, s)) = signs {
            b.cx(r, s);
            super::modp_frogdrop::ctrl_neg_nm(b, &z, Some(s), x);
            b.cx(r, s);
        }
    };
    // These products are used only for a diagonal phase. Keep each
    // block carry measurement until the matching inverse open, where
    // the carry is reconstructed on identical inputs.
    let paired = env_usize("LEHMER_STAGED_PAIR", 1) != 0;
    let prev = b.allow_rec_free;
    let keep_borrow = paired && staged_v4() && (750..=795).contains(&lehmer_q_cap());
    let borrow = b.alloc_n(usize::from(keep_borrow));
    if paired { b.allow_rec_free = true; b.begin(); }
    if keep_borrow {
        super::pointadd_frogdrop::mul_mod_p_signed_ex(
            b, &z, y, x, true, false, false, work-1, &borrow, &[], true, true, None, None,
        );
    } else {
        staged_product(b, &z, y, x, work, false, paired);
    }
    let rec = if paired {
        b.allow_rec_free = prev;
        Some(b.play_staged_pair(false))
    } else { None };
    fix(b);
    for (&q, &mask) in z.iter().zip(masks) { b.z_if(q, mask); }
    fix(b);
    if let Some(pair) = rec {
        b.undo_staged_pair(pair);
    } else {
        staged_product(b, &z, y, x, work, true, false);
    }
    b.free_n(&borrow);
    b.free_n(&z);
}

pub fn use_3reg_mode(cap: usize) -> bool {
    match std::env::var("LEHMER_3REG").ok().as_deref() {
        Some("1") => cap >= 984,
        _ => false,
    }
}

/// High-Q 3-Register `4 × INV + 4 × SignedHornerModMul` secp256k1 Point Addition (`Q >= 992`):
/// Replaces BOTH expensive payload traversals (`T1, T4`) with no-payload `INV` traversals
/// (`T1, T4` at `cap`, `T2, T3` at `cap - 256`) + 4 × `~102k T` signed-binary Horner modular multiplies!
/// Saves ~2M+ Toffolis at `Q = 976..1040` with LOWER classical mismatch rate (zero payload `d_ext`/`L_ext` approximation)!
pub fn point_add_lehmer_3reg(
    b: &mut B,
    inv_hi_sched: &[ColSpec],
    inv_lo_sched: &[ColSpec],
) -> (Vec<QubitId>, Vec<QubitId>) {
    use super::modp_frogdrop::ctrl_neg_nm;
    use super::pointadd_frogdrop::{modadd_cl, mod_add_p_fast, mul_mod_p_signed, sq_mod_p_signed, sq_mod_p_signed_zero};
    use crate::circuit::BitId;

    let cap = lehmer_q_cap();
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

    // 3. T1 = F_inv(xr) @ full cap -> x = y_inv = (-1)^{sign_lane ^ refl_x} * dx^{-1} (mod p)
    let t0 = b.tof;
    f_self_dual_inv_256(b, &x, sign_lane, m_bit, inv_hi_sched, &y, false);
    let t1 = b.tof;

    // 4. Allocate lam (256 Q) and compute lam = dy * y_inv, then fix sign -> lam = +lambda!
    let lam = b.alloc_n(256);
    let mul_scratch = cap.saturating_sub(b.live as usize).min(512);
    mul_mod_p_signed(b, &lam, &y, &x, true, false, false, mul_scratch, &[]);
    b.cx(refl_x, sign_lane);
    ctrl_neg_nm(b, &lam, Some(sign_lane), &x);
    b.cx(refl_x, sign_lane);
    let tm1 = b.tof;

    // 5. T2 = F_inv^{-1}(y_inv) @ (cap - 256) -> restores x = xr, zeroes sign_lane & m_bit!
    let mut dirty_lo = y.clone();
    dirty_lo.extend_from_slice(&lam);
    f_self_dual_inv_256(b, &x, sign_lane, m_bit, inv_lo_sched, &dirty_lo, true);
    let t2 = b.tof;

    // Unreflect xr -> dx; release idle |0> flags during Step 6..8 (+3 free clean wires!)
    ctrl_neg_nm(b, &x, Some(refl_x), &y);
    b.cx(x[255], refl_x);
    b.free(m_bit);
    b.free(sign_lane);
    b.free(refl_x);

    // 6-8. Algebraic fusion at Q >= 1180: replace M2 (lam*dx) + SQ + M3 (lam*dx') with
    //      s = lam^2 - 3*ox -> x = s - dx = dx' -> y = -dy + lam*s = lam*dx' -> uncompute s!
    //      Replaces 2*83k + 52k = 218k with 2*48.3k + 86k = ~183k (-20k..-33k T pure algebraic!).
    let use_alg_sq = cap >= 1180
        && std::env::var("LEHMER_ALG_SQ").map(|v| v != "0").unwrap_or(true);
    let mul_scratch_mid = cap.saturating_sub(b.live as usize).min(512);
    let (tm2, tm3) = if use_alg_sq {
        let s = b.alloc_n(256);
        let alg_scratch = cap.saturating_sub(b.live as usize).min(512);
        sq_mod_p_signed_zero(b, &s, &lam, false, alg_scratch, &x);
        for _ in 0..3 {
            cl_op(b, &s, &ox, true, &lam);
        }
        ctrl_neg_nm(b, &x, None, &lam);
        mod_add_p_fast(b, &x, &s, alg_scratch, &lam);
        ctrl_neg_nm(b, &y, None, &x);
        mul_mod_p_signed(b, &y, &lam, &s, false, false, false, alg_scratch, &x);
        for _ in 0..3 {
            cl_op(b, &s, &ox, false, &lam);
        }
        sq_mod_p_signed_zero(b, &s, &lam, true, alg_scratch, &x);
        b.free_n(&s);
        (t2, b.tof)
    } else {
        // 6. Erase y = dy -> |0> via exact inverse of lam * dx!
        mul_mod_p_signed(b, &y, &lam, &x, true, false, true, mul_scratch_mid, &[]);
        let tm2 = b.tof;

        // 7. x <- dx' = lam^2 - dx - 3*ox (uses triangular signed-binary squaring!)
        sq_mod_p_signed(b, &x, &lam, true, mul_scratch_mid, &[]);
        for _ in 0..3 {
            cl_op(b, &x, &ox, true, &lam);
        }

        // 8. y (|0>) <- lam * dx' (mod p)
        mul_mod_p_signed(b, &y, &lam, &x, true, false, false, mul_scratch_mid, &[]);
        (tm2, b.tof)
    };

    // 9. Reflect dx' -> xr' in (0, p/2]
    let refl_x = b.alloc();
    let sign_lane = b.alloc();
    let m_bit = b.alloc();
    b.cx(x[255], refl_x);
    ctrl_neg_nm(b, &x, Some(refl_x), &y);

    // 10. T3 = F_inv(xr') @ (cap - 256) -> x = y_inv' = (-1)^{sign_lane' ^ refl_x'} * (dx')^{-1}
    f_self_dual_inv_256(b, &x, sign_lane, m_bit, inv_lo_sched, &dirty_lo, false);
    let t3 = b.tof;

    // 11. Pre-sign lam -> (-1)^{sign_lane' ^ refl_x'} * lam = y * y_inv', then erase lam -> |0>!
    b.cx(refl_x, sign_lane);
    ctrl_neg_nm(b, &lam, Some(sign_lane), &x);
    b.cx(refl_x, sign_lane);
    mul_mod_p_signed(b, &lam, &y, &x, true, false, true, mul_scratch, &[]);
    b.free_n(&lam);
    let tm4 = b.tof;

    // 12. T4 = F_inv^{-1}(y_inv') @ full cap -> restores x = xr', zeroes sign_lane & m_bit!
    f_self_dual_inv_256(b, &x, sign_lane, m_bit, inv_hi_sched, &y, true);
    let t4 = b.tof;

    if std::env::var("LEHMER_PROF").is_ok() || std::env::var("LEHMER_3REG_PROF").is_ok() {
        let hi_b: Vec<_> = inv_hi_sched.iter().map(|c| c.b_step).collect();
        let lo_b: Vec<_> = inv_lo_sched.iter().map(|c| c.b_step).collect();
        eprintln!(
            "=== 3REG BREAKDOWN (cap={}): T1={} | M1={} | T2={} | M2={} | SQ+M3={} | T3={} | M4={} | T4={} | peak={} | hi={:?} lo={:?} ===",
            cap, t1 - t0, tm1 - t1, t2 - tm1, tm2 - t2, tm3 - tm2, t3 - tm3, tm4 - t3, t4 - tm4, b.peak, hi_b, lo_b
        );
    }

    // 13. Unreflect xr' -> dx', then y3 = -(lam * dx') - oy, x3 = dx' + ox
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
    (x, y)
}

fn staged_checkpoint_pair(
    b: &mut B, x: &[QubitId], sign: QubitId, m: QubitId,
    sched: &[ColSpec], y: &[QubitId], repair: bool,
) -> Vec<QubitId> {
    let cap = lehmer_q_cap();
    if b.stage_words && use_mid_schedule(cap)
        && sched.iter().map(|cs| cs.b_step).eq(mid_widths(cap).iter().copied())
    {
        let prev = b.allow_rec_free;
        b.allow_rec_free = true;
        let saved = mid_pair(b, x, sign, m, sched, y, repair);
        b.allow_rec_free = prev;
        return saved;
    }
    let keep = if b.stage_words { checkpoints(sched, repair, b.live as usize) } else { vec![] };
    f_self_dual_checkpoint(b, x, sign, Some(m), sched, y, false, &keep)
}

/// The no-payload columns only XOR the parity lane. Start it with the
/// input reflection, omit the unused midpoint copy, and finish with the
/// reflection of the true inverse. Both positive representatives are
/// in (0,p/2], so a comparison against (p+1)/2 clears the lane exactly.
/// Keep this conversion inside the tape so the adjoint restores it.
fn narrow_inverse_pair(
    b: &mut B, x: &[QubitId], y: &[QubitId], sched: &[ColSpec],
    masks: Option<&[crate::circuit::BitId]>,
) -> Vec<crate::circuit::BitId> {
    let sign = b.alloc();
    use super::pointadd_frogdrop::inverse_reflection;
    let prev = b.allow_rec_free;
    b.allow_rec_free = true;
    let stage = if masks.is_some() { 103 } else { 101 };
    b.ledger(stage);
    b.begin();
    inverse_reflection(b, x, sign, true);
    inverse_reflection(b, x, sign, false);
    b.stage_words = true;
    f_self_dual_checkpoint(b, x, sign, None, sched, y, false, &[]);
    b.stage_words = false;
    inverse_reflection(b, x, sign, false);
    inverse_reflection(b, x, sign, true);
    b.allow_rec_free = prev;
    let pair = b.play_product_pair(false, if masks.is_some() { &[] } else { y });
    b.ledger(stage);
    b.free(sign);
    let result = if let Some(m) = masks {
        b.ledger(16);
        repair_product(b, x, y, m, None);
        b.ledger(16);
        vec![]
    } else {
        b.ledger(12);
        let m = replace_by_product(b, x, y);
        b.ledger(12);
        m
    };
    assert_eq!(b.alloc(), sign);
    b.ledger(stage + 1);
    b.undo_staged_pair(pair);
    b.ledger(stage + 1);
    b.free(sign);
    result
}

// Stop on the same denominator boundary on both sides of the
// midpoint. Here x consists of r and the preceding cofactor, while
// u and sign identify the field element (-1)^sign r/u. Crossing
// the midpoint exchanges the represented element and its inverse.
fn ratio_pair(b: &mut B, x: &[QubitId], y: &[QubitId], sched: &[ColSpec], divide: bool) {
    use super::pointadd_frogdrop::inverse_reflection; use super::split_payload::prefix_product_fast as prefix_product;
    let cap = lehmer_q_cap();
    let h = checkpoint(cap, sched).unwrap();
    let cut = sched
        .iter()
        .position(|cs| cs.tprev == h)
        .expect("prefix product requires the cap-specific inverse schedule");
    let sign = b.alloc();
    let saved = (b.allow_rec_free, b.stage_words);
    b.allow_rec_free = true;
    b.stage_words = true;
    let mut q = vec![];
    b.begin();
    inverse_reflection(b, x, sign, true);
    inverse_reflection(b, x, sign, false);
    for cs in &sched[..cut] {
        q.extend(b.alloc_n(cs.b_step));
        if cs.tprev == 0 {
            b.x(q[0]);
        }
        h_col_256(b, x, &q, cs, sign, y);
    }
    let prefix = b.play_product_pair(false, y);

    b.begin();
    let mut cols = vec![];
    for cs in &sched[cut..] {
        q.extend(b.alloc_n(cs.b_step));
        b.begin();
        h_col_256(b, x, &q, cs, sign, y);
        let rec = b.end();
        b.play(&rec, false);
        cols.push((cs.tprev, rec));
    }
    let (q0, e) = switch_inv_params(cap);
    b.ledger(11);
    switch_midpoint_256(b, x, &q, q0, e, sched.last().unwrap().tail, sign, None, y);
    b.ledger(11);
    for (t, rec) in cols.into_iter().rev() {
        b.play(&rec, true);
        b.free_n(&q.split_off(t));
    }
    let core = b.end();
    b.stage_words = false;
    let mut masks = vec![];
    for i in 0..2 {
        let pair = if divide == (i == 0) {
            b.begin();
            b.play(&core, false);
            Some(b.play_product_pair(false, if i == 0 { y } else { &[] }))
        } else {
            None
        };
        let extra = b.alloc_n(cap - b.live as usize);
        let pool = [&[sign][..], &q, &extra].concat();
        let stage = if divide { 12 + i } else { 15 + i };
        b.ledger(stage);
        let m = prefix_product(b, x, y, h, &pool, (i == 1).then_some(&masks[..]));
        b.ledger(stage);
        if i == 0 {
            masks = m;
        }
        b.free_n(&extra);
        if let Some(p) = pair {
            b.undo_staged_pair(p);
        }
    }
    b.undo_staged_pair(prefix);
    b.free_n(&q);
    b.free(sign);
    (b.allow_rec_free, b.stage_words) = saved;
}

// Price the same column widths on the two paths. Only cut at an
// actual boundary, with enough room for the short seed and four
// product controls. Custom schedules without a cut use the full pair.
fn prefix_boundary(cap: usize, sched: &[ColSpec]) -> Option<usize> {
    if !tail_band() { return None; }
    // Keep the two short columns together near the crossover.
    // At h=11 the extra paired carry wires outweigh the longer lift.
    let floor = if (764..=769).contains(&cap) { 11 } else { 5 };
    let min = 773usize.saturating_sub(cap).max(floor);
    sched.iter().map(|cs| cs.tprev).find(|&h| (min..=32).contains(&h))
}

fn checkpoint(cap: usize, sched: &[ColSpec]) -> Option<usize> {
    let use_prefix = cap <= 780;
    if use_prefix { prefix_boundary(cap, sched) } else { None }
}

#[cfg(test)]
pub(crate) fn ratio_boundary(cap: usize) -> usize {
    set_lehmer_outer_q_cap(cap);
    set_lehmer_q_cap(cap);
    let schedule = inv_sched_for_cap(cap);
    prefix_boundary(cap, &schedule).unwrap()
}

pub fn point_add_lehmer_pair(
    b: &mut B,
    pl_sched: &[ColSpec],
    inv_sched: &[ColSpec],
) -> (Vec<QubitId>, Vec<QubitId>) {
    let cap = lehmer_q_cap();
    if use_3reg_mode(cap) {
        let inv_lo = inv_sched_for_cap_with_extra(cap, 256);
        // Zeilenvorzug (row precedence): order LO Euclid columns narrow-b_step-first.
        // t1h on W12 (0affc6b), pinned FIX_N=12800: at Q=1160 clears id 10628 for +3,348 T
        // with peak=1160 (lambda 1.41 -> 0.70, [125]-only, phase_bad=0). Gated to 1160 only;
        // re-verify on W13 tree via t1h.
        let inv_lo = if std::env::var("LEHMER_LO_REORDER")
            .map(|v| v != "0").unwrap_or(lehmer_outer_q_cap() == 1160)
        {
            let mut v = inv_lo.clone();
            v.sort_by_key(|c| c.b_step);
            let mut cur = 0usize;
            for c in v.iter_mut() {
                c.tprev = cur;
                cur += c.b_step;
                c.ti = cur;
            }
            assert_eq!(cur, 128, "Zeilenvorzug must still cover 128 Euclid steps");
            v
        } else { inv_lo };
        set_lehmer_q_cap(cap);
        return point_add_lehmer_3reg(b, inv_sched, &inv_lo);
    }
    use super::modp_frogdrop::ctrl_neg_nm;
    use super::pointadd_frogdrop::{modadd_cl, sq_horner_signed};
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

    if staged_v4() && (750..=780).contains(&cap) {
        if checkpoint(cap, inv_sched).is_some() {
            ratio_pair(b, &x, &y, inv_sched, true);
        } else {
            let dy = narrow_inverse_pair(b, &x, &y, inv_sched, None);
            b.ledger(13);
            repair_product(b, &x, &y, &dy, None);
            b.ledger(13);
        }
        super::outer_q668::outer_square_sub(b,&x,&y,cap);
        for _ in 0..3 { cl_op(b, &x, &ox, true, &y); }
        if checkpoint(cap, inv_sched).is_some() {
            ratio_pair(b, &x, &y, inv_sched, false);
        } else {
            b.ledger(15);
            let lam = replace_by_product(b, &x, &y);
            b.ledger(15);
            narrow_inverse_pair(b, &x, &y, inv_sched, Some(&lam));
        }
        ctrl_neg_nm(b, &y, None, &x);
        cl_op(b, &x, &ox, false, &y);
        cl_op(b, &y, &oy, true, &x);
        b.x_barrier(QubitId(super::NONCE as u64));
        b.x_barrier(QubitId(super::NONCE as u64));
        return (x, y);
    }

    // Wave 11 Zero-refl_x Theorem (cap <= 657 or cap < 680 LOW_LAMBDA=1 -> -1 Q GLOBAL across T1..T4!):
    // Fold refl_x directly into sign_lane (XORed with s_y & m_bit automatically by T1..T4!), using ExactFromLane(ep)
    // only on early columns t <= tie_cut (where >100 Q are free) and TieMode::Zero for t > tie_cut!
    let staged = staged_products(cap);
    let zero_refl = use_zero_refl(cap);
    let refl_x_opt = if zero_refl { None } else { Some(b.alloc()) };
    let sign_lane = b.alloc();
    let m_bit = b.alloc();
    let refl_w = refl_x_opt.unwrap_or(sign_lane);

    // 2. Reflect dx -> xr in (0, p/2]
    b.cx(x[255], refl_w);
    ctrl_neg_nm(b, &x, Some(refl_w), &y);

    // 3. T1 = F_pl(xr, dy) -> (inv_xr, (-1)^{m_bit + refl_x} * lambda, s_y [^ refl_x], m_bit [^ refl_x])
    let p_pad_len = if lehmer_q_cap() < 680 { 2usize } else { 3usize };
    let t0 = b.tof;
    let mut dy_masks = Vec::new();
    let words = staged && env_usize("LEHMER_STAGED_WORDS", 1) != 0;
    let mut first_pair = None;
    let mut first_saved = vec![];
    if staged {
        if words { b.ledger(101); b.begin(); b.stage_words = true; }
        first_saved = staged_checkpoint_pair(b, &x, sign_lane, m_bit, inv_sched, &y, false);
        if words {
            b.stage_words = false;
            // Only the payload changes across this interval. Every outer
            // carry is computed from the ring, denominators and clean
            // bank. Comparators may borrow y, but restore it and their
            // predicates do not depend on its value.
            first_pair = Some(b.play_product_pair(!staged_v4(), &y));
            b.ledger(101);
        }
        // y = dy * signed_inv(dx). Keep the sign flags until T2.
        b.ledger(12);
        dy_masks = replace_by_product(b, &x, &y);
        b.ledger(12);
    } else {
        let p_pad = b.alloc_n(p_pad_len);
        let mut p_reg = y.clone();
        p_reg.extend_from_slice(&p_pad);
        f_self_dual_pl_ex(b, &x, &p_reg, sign_lane, m_bit, pl_sched, zero_refl);
        b.free_n(&p_pad);
    }
    let t1 = b.tof;

    // 4. Fix lambda sign -> y[0..256] = +lambda
    if staged {
        let r = refl_x_opt.unwrap();
        b.cx(r, sign_lane);
        ctrl_neg_nm(b, &y, Some(sign_lane), &x);
        b.cx(r, sign_lane);
    } else if let Some(refl_x) = refl_x_opt {
        b.cx(refl_x, m_bit);
        ctrl_neg_nm(b, &y, Some(m_bit), &x);
        b.cx(refl_x, m_bit);
    } else {
        ctrl_neg_nm(b, &y, Some(m_bit), &x);
    }

    // 5. T2 = F^{-1}(inv_xr) -> restores xr, uncomputes sign_lane (-> refl_x when zero_refl) and m_bit (-> 0)!
    if let Some(pair) = first_pair {
        b.ledger(102);
        b.undo_staged_pair(pair);
        b.ledger(102);
        b.free_n(&first_saved);
    } else {
        f_self_dual_inv_256(b, &x, sign_lane, m_bit, inv_sched, &y, true);
    }
    let t2 = b.tof;

    // Unreflect xr -> dx
    ctrl_neg_nm(b, &x, Some(refl_w), &y);
    b.cx(x[255], refl_w);

    // All three flags are clean between the two inversion pairs.
    let lend_flags = staged && staged_v4() && (765..=850).contains(&cap);
    if lend_flags { b.free_n(&[refl_w, sign_lane, m_bit]); }
    if staged {
        // x = dx, y = lambda. Reconstruct dy = lambda * dx.
        b.ledger(13);
        repair_product(b, &x, &y, &dy_masks, None);
        b.ledger(13);
    }

    // 6. x <- dx' = lambda^2 - dx - 3*ox
    {
        let d_sq = b.alloc();
        b.ledger(14);
        sq_horner_signed(b, &x, &y, d_sq);
        b.ledger(14);
        b.free(d_sq);
    }
    for _ in 0..3 {
        cl_op(b, &x, &ox, true, &y);
    }

    // Save lambda's X mask and leave y = lambda * dx' during T3.
    b.ledger(15);
    let lam_masks = if staged { replace_by_product(b, &x, &y) } else { Vec::new() };
    b.ledger(15);

    if lend_flags { assert_eq!(b.alloc_n(3), [refl_w, sign_lane, m_bit]); }

    // 7. Reflect dx' -> xr' in (0, p/2]
    b.cx(x[255], refl_w);
    ctrl_neg_nm(b, &x, Some(refl_w), &y);

    // 8. T3 = F(xr') -> (inv_xr', s_y' [^ refl_x'], m_bit' [^ refl_x'])
    let t2b = b.tof;
    // T3 and T4 enclose only phase repair. In particular their dirty y
    // wires have identical values, unlike the T1 and T2 boundary.
    let pair_inv = staged && env_usize("LEHMER_STAGED_INV_PAIR", 1) != 0;
    if pair_inv { b.ledger(103); b.begin(); b.stage_words = words; }
    let second_saved = staged_checkpoint_pair(b, &x, sign_lane, m_bit, inv_sched, &y, true);
    let inv_rec = if pair_inv {
        b.stage_words = false;
        let pair = b.play_staged_pair(false);
        b.ledger(103);
        Some(pair)
    } else { None };
    let t3 = b.tof;

    // 9. Repair lambda from signed_inv(dx') * y or pre-sign the PL payload.
    if staged {
        b.ledger(16);
        repair_product(b, &x, &y, &lam_masks, Some((refl_x_opt.unwrap(), sign_lane)));
        b.ledger(16);
    } else if let Some(refl_x) = refl_x_opt {
        b.cx(refl_x, m_bit);
        ctrl_neg_nm(b, &y, Some(m_bit), &x);
        b.cx(refl_x, m_bit);
    } else {
        ctrl_neg_nm(b, &y, Some(m_bit), &x);
    }

    // 10. T4 = T1^{-1}(inv_xr', ...) -> (xr', lambda * dx', |0> [or refl_x'], |0>)!
    if let Some(pair) = inv_rec {
        b.ledger(104);
        b.undo_staged_pair(pair);
        b.ledger(104);
        b.free_n(&second_saved);
    } else if staged {
        f_self_dual_inv_256(b, &x, sign_lane, m_bit, inv_sched, &y, true);
    } else {
        let p_pad = b.alloc_n(p_pad_len);
        let mut p_reg = y.clone();
        p_reg.extend_from_slice(&p_pad);
        f_self_dual_pl_inv_ex(b, &x, &p_reg, sign_lane, m_bit, pl_sched, zero_refl);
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
    ctrl_neg_nm(b, &x, Some(refl_w), &y);
    b.cx(x[255], refl_w);

    b.free(m_bit);
    b.free(sign_lane);
    if let Some(refl_x) = refl_x_opt { b.free(refl_x); }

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
    mod lowq_panel { include!("lowq_panel.rs"); }
    use super::*;
    use super::super::frogdrop_sched::{p, N};
    use super::super::lehmer_inv::tapered_schedule_24;
    use super::super::tests_frogdrop::{run, Rng};

    fn put_n(w: &mut [u64], qs: &[QubitId], shot: usize, v: &N) {
        for (i, &q) in qs.iter().enumerate() {
            if v.bit(i) { w[q.0 as usize] |= 1 << shot } else { w[q.0 as usize] &= !(1 << shot) }
        }
    }
    fn get_n(w: &[u64], qs: &[QubitId], shot: usize) -> N {
        let mut v = N::ZERO;
        for (i, &q) in qs.iter().enumerate() {
            if (w[q.0 as usize] >> shot) & 1 == 1 { v |= N::from(1u64) << i; }
        }
        v
    }

    #[test]
    fn tight_product_boundary_and_phase() {
        if !staged_v4() { return; }
        let prior = (lehmer_outer_q_cap(), lehmer_q_cap());
        use sha3::digest::{ExtendableOutput, Update};
        let one = N::from(1);
        let corners = [N::ZERO, one, p()-one, one<<32, one<<60, one<<127, one<<228, one<<255];
        let mask = N::from_str_radix("9e26dc1cefa00d5541795544565c3c8342a5094b3ee885269b28bd2fb3c5c72d", 16).unwrap();
        for cap in (750..=780).chain([800, 900]) {
            set_lehmer_outer_q_cap(cap);
            set_lehmer_q_cap(cap);
            let n = if cap < 769 { cap - 516 } else { (cap - 514).min(256) };
            let low = (one << n) - one;
            for repair in [false, true] {
                let mut b = B::new();
                let x = b.alloc_n(256);
                let y = b.alloc_n(256);
                let m = if repair {
                    let m = b.fresh_bits(256);
                    repair_product(&mut b, &x, &y, &m, None);
                    m
                } else {
                    replace_by_product(&mut b, &x, &y)
                };
                b.flush_dependency();
                assert!(b.width() as usize <= cap && b.peak as usize <= cap);
                if cap <= 780 {
                    assert_eq!(b.width() as usize, cap);
                    assert_eq!(b.peak as usize, cap);
                }
                assert_eq!(b.live, 512);
                let mut h = sha3::Shake256::default();
                h.update(b"two-control staged product");
                let mut rng = h.finalize_xof();
                let mut sim = crate::sim::Simulator::new(cap, b.bits_end() as usize, &mut rng);
                if repair {
                    for (i, bit) in m.iter().enumerate() {
                        if mask.bit(i) { sim.bits[bit.0 as usize] = u64::MAX; }
                    }
                }
                for shot in 0..64 {
                    put_n(&mut sim.qubits, &x, shot, &corners[shot/8]);
                    put_n(&mut sim.qubits, &y, shot, &corners[shot%8]);
                }
                sim.apply_iter(b.ops.iter());
                let mut phase = 0u64;
                for shot in 0..64 {
                    let (a, d) = (corners[shot/8], corners[shot%8]);
                    let mut z = N::ZERO;
                    for i in (0..256).rev() {
                        z = (z + z + if d.bit(i) { a } else { N::ZERO }) % p();
                    }
                    if repair {
                        phase |= u64::from((z & mask & low).count_ones() & 1 != 0) << shot;
                    } else {
                        for (i, bit) in m.iter().enumerate() {
                            if (i < n || a == N::ZERO) && d.bit(i) { phase ^= sim.bits[bit.0 as usize] & (1 << shot); }
                        }
                    }
                    let want = if repair { d } else { z };
                    assert_eq!(get_n(&sim.qubits, &x, shot), a);
                    assert_eq!(get_n(&sim.qubits, &y, shot), want, "cap={cap} shot={shot} repair={repair}");
                }
                assert!(sim.qubits[512..].iter().all(|&w| w == 0));
                assert_eq!(sim.phase, phase, "cap={cap} repair={repair}");
                eprintln!("width={cap} repair={repair} corners=64 phase_ok=true anc=0 emitted={}", b.tof);
            }
        }
        set_lehmer_outer_q_cap(prior.0);
        set_lehmer_q_cap(prior.1);
    }

    #[test]
    fn staged_product_boundary_and_phase() {
        use super::super::pointadd_frogdrop::staged_product;
        use sha3::digest::{ExtendableOutput, Update};
        let hx = |s| N::from_str_radix(s, 16).unwrap();
        let one = N::from(1u64);
        let y3 = hx("f0dd0e717692128c6f6661bb56471526a25ff6d322da7046463800a154560954");
        let mask = hx("9e26dc1cefa00d5541795544565c3c8342a5094b3ee885269b28bd2fb3c5c72d");
        let corners = [N::ZERO, one, p() - one, one << 32, one << 60, one << 127, one << 228, one << 255];
        let mut cases = Vec::new();
        for x in corners { for y in corners { cases.push((x, y)); } }
        // Regression for the very first truncated overflow comparison
        // with the unshifted seed. x is the addend, y the digit source.
        cases[3] = (p() - one, y3);
        let expected: Vec<N> = cases.iter().map(|&(x, y)| {
            let mut z = N::ZERO;
            for i in (0..256).rev() {
                z = (z + z + if y.bit(i) { x } else { N::ZERO }) % p();
            }
            z
        }).collect();
        assert_eq!(expected[3], hx("0f22f18e896ded7390999e44a9b8ead95da0092cdd258fb9b9c7ff5daba9f2db"));
        let mut parity = 0u64;
        for (shot, &z) in expected.iter().enumerate() {
            if (z & mask).count_ones() & 1 != 0 { parity |= 1u64 << shot; }
        }
        assert_eq!(parity & 8, 8);

        for (work, signs) in (4..=27).chain([29, 66, 67, 79, 129])
            .map(|w| (w, if w <= 6 || (25..=27).contains(&w) { 0 } else { 3 }))
            .chain((7..=12).map(|w| (w, 0))) {
            // The first phase repair borrows the three sign wires.
            let cap = 768 + signs + work;
            set_lehmer_outer_q_cap(cap);
            set_lehmer_q_cap(cap);
            for phase in [false, true] {
                let mut b = B::new();
                let x = b.alloc_n(256);
                let y = b.alloc_n(256);
                let _signs = b.alloc_n(signs);
                let masks = b.fresh_bits(256);
                let z = if phase {
                    repair_product(&mut b, &x, &y, &masks, None);
                    Vec::new()
                } else {
                    let z = b.alloc_n(256);
                    staged_product(&mut b, &z, &y, &x, work, false, false);
                    z
                };
                b.flush_dependency();
                assert!(b.peak as usize <= cap);
                let mut h = sha3::Shake256::default();
                h.update(b"staged signed Horner boundary test");
                let mut rng = h.finalize_xof();
                let mut sim = crate::sim::Simulator::new(cap, b.bits_end() as usize, &mut rng);
                for (i, m) in masks.iter().enumerate() {
                    if mask.bit(i) { sim.bits[m.0 as usize] = u64::MAX; }
                }
                for (shot, (xv, yv)) in cases.iter().enumerate() {
                    put_n(&mut sim.qubits, &x, shot, xv);
                    put_n(&mut sim.qubits, &y, shot, yv);
                }
                sim.apply_iter(b.ops.iter());
                assert_eq!(sim.phase, if phase { parity } else { 0 }, "phase at work={work}, repair={phase}");
                for (shot, &(xv, yv)) in cases.iter().enumerate() {
                    assert_eq!(get_n(&sim.qubits, &x, shot), xv);
                    assert_eq!(get_n(&sim.qubits, &y, shot), yv);
                    if !phase {
                        assert_eq!(get_n(&sim.qubits, &z, shot), expected[shot], "work={work} shot={shot}");
                    }
                }
                assert!(sim.qubits[512..512 + signs].iter().all(|&w| w == 0));
                assert!(sim.qubits[512 + signs + z.len()..].iter().all(|&w| w == 0), "scratch at work={work}");
                eprintln!("boundary work={work} repair={phase} 64/64 phase={:#x} anc=0", sim.phase);
            }
        }
    }

    #[test]
    fn lehmer_wave4_payload_high_limb() {
        for m in 2..=5 {
            for clean in [2, 10] {
                let mut b = B::new();
                let lo = b.alloc_n(3);
                let hi = b.alloc_n(m + 1);
                let divisor = b.alloc_n(3);
                let q = b.alloc_n(m);
                let gate = b.alloc();
                let c0 = b.alloc();
                let h = b.alloc();
                let pool = b.alloc_n(clean);
                let dirty = b.alloc_n(15);
                step0_division(&mut b, &lo, &divisor, &q, gate, c0, h, &pool, &dirty, &hi, false);
                b.flush_dependency();
                let mut cases = vec![];
                for d in 0..=7usize {
                    for x in 0..8 { cases.push((x, d, 0, x, 0)); }
                    for x in 0..(d << m) { cases.push((x, d, 1, x % d, x / d)); }
                }
                for batch in cases.chunks(64) {
                    let mut input = vec![0u64; b.width() as usize];
                    for bit in &dirty { input[bit.0 as usize] = 0x531a02df9f4cb12d; }
                    let mut expected = input.clone();
                    for shot in 0..64 {
                        let (x, d, on, rem, digit) = batch[shot % batch.len()];
                        for state in [&mut input, &mut expected] {
                            put_n(state, &divisor, shot, &N::from(d));
                            put_n(state, &[gate], shot, &N::from(on));
                        }
                        put_n(&mut input, &lo, shot, &N::from(x & 7));
                        put_n(&mut input, &hi, shot, &N::from(x >> 3));
                        put_n(&mut expected, &lo, shot, &N::from(rem));
                        put_n(&mut expected, &q, shot, &N::from(digit));
                    }
                    let sim = run(&b.ops, input.len(), &|w| w.copy_from_slice(&input));
                    assert_eq!(sim.phase, 0);
                    assert_eq!(sim.q, expected);
                }
            }
        }
    }

    #[test]
    fn lehmer_single_product_boundary() {
        let cap = lehmer_q_cap();
        set_lehmer_q_cap(685);
        let mut b = B::new();
        b.allow_rec_free = true;
        let r = b.alloc_n(129);
        let tm = b.alloc_n(127);
        let tj = b.alloc_n(127);
        let hi = b.alloc();
        let dirty = b.alloc_n(259);
        let _outer = b.alloc_n(3);
        let ok = b.alloc();
        let c0 = b.alloc();
        let h = b.alloc();
        let q = b.alloc_n(14);
        step0_single(&mut b, &r, &tm, &[hi], &tj, &q, ok, c0, h, &dirty);
        b.flush_dependency();
        assert!(b.peak <= 685);
        let mut input = vec![0u64; b.width() as usize];
        for bit in &dirty { input[bit.0 as usize] = 0x3199bd12bdf313f6u64.rotate_left(bit.0 as u32); }
        let mut want = input.clone();
        let mut rng = Rng::new(62026);
        let mut seen = [0; 2];
        for shot in 0..64 {
            let (rs, ts) = euclid_walk(rng.below(255), p());
            let j = ts.iter().position(|x| x.bit_len() > 127).unwrap() - 1;
            for state in [&mut input, &mut want] {
                put_n(state, &r, shot, &rs[j]);
                put_n(state, &tm, shot, &ts[j-1]);
                put_n(state, &tj, shot, &ts[j]);
            }
            let active = ts[j+1].bit_len() == 128;
            seen[active as usize] += 1;
            if active {
                put_n(&mut want, &q, shot, &(rs[j-1] / rs[j]));
                put_n(&mut want, &[ok], shot, &N::from(1));
            }
        }
        assert!(seen[0] > 0 && seen[1] > 0);
        let sim = run(&b.ops, input.len(), &|w| w.copy_from_slice(&input));
        assert_eq!(sim.phase, 0);
        for (i, &v) in want.iter().enumerate() { assert_eq!(sim.q[i], v, "wire {i}"); }
        set_lehmer_q_cap(cap);
    }

    #[test]
    fn lehmer_wave4_midpoint_branches() {
        let pp = p();
        let lim = N::from(1u64) << 128;
        for pl in [false, true] {
            let mut rng = Rng::new(20261214);
            let mut b = B::new();
            b.allow_rec_free = true;
            let ring = b.alloc_n(256);
            let payload = b.alloc_n(if pl { 259 } else { 256 });
            let f = b.alloc_n(3);
            let q = b.alloc_n(128);
            let entry = b.live;
            if pl {
                switch_midpoint_pl(&mut b, &ring, &q, &payload, f[1], Some(f[0]), Some(f[2]), 21, 20, 31);
            } else {
                switch_midpoint_256(&mut b, &ring, &q, 22, 21, 31, f[1], f[2], &payload);
            }
            b.flush_dependency();
            assert_eq!(b.live, entry);
            if lehmer_q_cap() == 720 { assert!(b.peak <= 710); }
            let mut input = vec![0u64; b.width() as usize];
            if !pl {
                for wire in &payload {
                    input[wire.0 as usize] = 0x179a375e82b4c659u64.rotate_left(wire.0 as u32);
                }
            }
            let mut expected = input.clone();
            let prev: Vec<_> = ring[128..].iter().rev().copied().collect();
            let mut seen = [0; 2];
            for shot in 0..64 {
                let (r, t) = euclid_walk(rng.below(255), pp);
                let j = t.iter().position(|&v| v >= lim).unwrap() - 1;
                let delta = usize::from(r[j-1] < lim);
                seen[delta] += 1;
                let sign = (j-1) & 1;
                let mid = sign ^ delta;
                let nn = r.len() - 1;
                let sy = (nn-2) & 1;
                let y = t[nn-1];
                let (ry, ty) = euclid_walk(y, pp);
                let ky = ty.iter().position(|&v| v >= lim).unwrap() - 1;
                for (bits, old, new) in [
                    (&ring[..128], r[j], ry[ky]),
                    (&prev[..], t[j-1], ty[ky-1]),
                    (&q[..], t[j], ty[ky]),
                    (&f[1..2], N::from(sign), N::from(if pl { (ky-1) & 1 } else { mid })),
                ] {
                    put_n(&mut input, bits, shot, &old);
                    put_n(&mut expected, bits, shot, &new);
                }
                put_n(&mut expected, &[f[2]], shot, &N::from(mid));
                if pl {
                    let dy = rng.below(255);
                    let (d, l, neg) = payload_to(dy, &r, &t, j);
                    put_pl(&mut input, &payload, shot, &d, &l, neg);
                    let mut val = dy.mul_mod(y, pp);
                    if sy != mid && !val.is_zero() { val = pp-val; }
                    let (d, l, neg) = payload_to(val, &ry, &ty, ky);
                    put_pl(&mut expected, &payload, shot, &d, &l, neg);
                    put_n(&mut input, &[f[0]], shot, &N::from(sy));
                    put_n(&mut expected, &[f[0]], shot, &N::from(sy));
                }
            }
            assert!(seen[0] > 0 && seen[1] > 0);
            let sim = run(&b.ops, input.len(), &|w| w.copy_from_slice(&input));
            assert_eq!(sim.phase, 0);
            for (wire, (&got, &want)) in sim.q.iter().zip(&expected).enumerate() {
                assert_eq!(got, want, "pl={pl} wire={wire} shot={}", (got ^ want).trailing_zeros());
            }
        }
    }

    #[test]
    fn lehmer_wave4_prefix_swaps() {
        for offset in [0, 2] {
            let mut b = B::new();
            let x = b.alloc_n(5);
            let a = b.alloc_n(4);
            let d = b.alloc_n(4);
            let gate = b.alloc();
            let path = b.alloc_n(5);
            swap_zero_prefix(&mut b, gate, &x, offset, &a, &d, &path);
            b.flush_dependency();
            for batch in 0..256usize {
                let mut input = vec![0; b.width() as usize];
                let mut expected = input.clone();
                for s in 0..64 {
                    let (v, g) = (s & 31, s >> 5);
                    let (p, q) = (batch & 15, batch >> 4);
                    let mut delta = 0;
                    for k in 0..4 {
                        if g == 1 && v >> (5 - offset - k) == 0 {
                            delta |= (p ^ q) & (1 << k);
                        }
                    }
                    for w in [&mut input, &mut expected] {
                        put_n(w, &x, s, &N::from(v));
                        put_n(w, &[gate], s, &N::from(g));
                    }
                    put_n(&mut input, &a, s, &N::from(p));
                    put_n(&mut input, &d, s, &N::from(q));
                    put_n(&mut expected, &a, s, &N::from(p ^ delta));
                    put_n(&mut expected, &d, s, &N::from(q ^ delta));
                }
                let sim = run(&b.ops, input.len(), &|w| w.copy_from_slice(&input));
                assert_eq!(sim.phase, 0);
                assert_eq!(sim.q, expected);
            }
        }
    }

    #[test]
    fn lehmer_wave4_payload_w() {
        for width in [0, 3] {
            for np in [0, 8] {
                let mut b = B::new();
                let l = b.alloc_n(6);
                let prev = b.alloc_n(width);
                let cur = b.alloc_n(3);
                let neg = b.alloc();
                let tie = b.alloc();
                let zero = b.alloc();
                let c0 = b.alloc();
                let h = b.alloc();
                let pool = b.alloc_n(np);
                let dirty = b.alloc_n(9);
                prepare_payload_w(&mut b, &l, neg, &prev, &cur, Some((tie, true)),
                                  zero, c0, h, &pool, &dirty);
                b.flush_dependency();
                for i in 0..(32usize << width) {
                    let mut input = vec![0; b.width() as usize];
                    for q in &dirty { input[q.0 as usize] = 0x6de137700faa4532; }
                    let mut expected = input.clone();
                    let (p, q, n, t) = (i >> 5, i & 7, (i >> 3) & 1, (i >> 4) & 1);
                    for shot in 0..64usize {
                        for w in [&mut input, &mut expected] {
                            put_n(w, &prev, shot, &N::from(p));
                            put_n(w, &cur, shot, &N::from(q));
                            put_n(w, &[neg], shot, &N::from(n));
                            put_n(w, &[tie], shot, &N::from(t));
                        }
                        let signed = if n == 0 { shot } else { 64 - shot };
                        put_n(&mut input, &l, shot, &N::from(shot));
                        put_n(&mut expected, &l, shot, &N::from((signed + 64 + q - p - (1-t)) & 63));
                    }
                    let sim = run(&b.ops, input.len(), &|w| w.copy_from_slice(&input));
                    assert_eq!(sim.phase, 0);
                    assert_eq!(sim.q, expected);
                }
            }
        }
    }

    #[test]
    fn lehmer_b1_cofactor_and_l_gate_test() {
        for np in [0, 2, 16] {
            for mode in 0..3 {
                let mut b = B::new();
                let y = b.alloc_n(3);
                let q = b.alloc_n(3);
                let l = b.alloc_n(6);
                let enabled = b.alloc();
                let sign = b.alloc();
                let ep = b.alloc();
                let c0 = b.alloc();
                let h = b.alloc();
                let tmp = b.alloc();
                let pool = b.alloc_n(np);
                let dirty = b.alloc_n(9);
                let tie = [TieMode::Zero, TieMode::ExactFromParity, TieMode::ExactFromLane(ep)][mode];
                cadd_fast(&mut b, enabled, &q, &y, 3, c0, h, &pool, &dirty);
                b1_finish_cofactors(&mut b, &y, &q, enabled, c0, h, &pool, &dirty);
                b1_prepare_l(&mut b, &l, &y, &q, sign, tie, tmp, c0, h, &pool, &dirty);
                b.flush_dependency();
                for batch in 0..512usize {
                    let mut input = vec![0u64; b.width() as usize];
                    for (i, id) in dirty.iter().enumerate() {
                        input[id.0 as usize] = 0xf521_62b7_12ad_495au64.rotate_left(i as u32);
                    }
                    for (k, id) in [enabled, sign, ep].iter().enumerate() {
                        if batch >> k & 1 != 0 { input[id.0 as usize] = u64::MAX; }
                    }
                    let mut expected = input.clone();
                    let mag = (batch >> 3) & 31;
                    let neg = batch >> 8 != 0;
                    let signed = if neg { 32 + ((32 - mag) & 31) } else { mag };
                    let oriented = if batch & 2 != 0 { 64 - signed } else { signed };
                    let adjust = match mode { 1 => batch & 2 == 0, 2 => batch & 4 == 0, _ => false };
                    for shot in 0..64 {
                        let (u, v) = (shot & 7, shot >> 3);
                        let (yy, qq) = if batch & 1 == 0 { (u, v) } else { (v, (u + v) & 7) };
                        let w = (oriented + 2*yy + 64 - qq - adjust as usize) & 63;
                        put_n(&mut input, &y, shot, &N::from(u));
                        put_n(&mut input, &q, shot, &N::from(v));
                        put_n(&mut input, &l, shot, &N::from(batch >> 3));
                        put_n(&mut expected, &y, shot, &N::from(yy));
                        put_n(&mut expected, &q, shot, &N::from(qq));
                        put_n(&mut expected, &l, shot, &N::from(w));
                    }
                    let sim = run(&b.ops, input.len(), &|w| w.copy_from_slice(&input));
                    assert_eq!(sim.phase, 0);
                    assert_eq!(sim.q, expected, "pool={np} mode={mode} batch={batch}");
                }
            }
        }
    }

    #[test]
    fn lehmer_trial_reverse_payload() {
        for pool_len in [0, 8] {
            let mut b = B::new();
            let l = b.alloc_n(6);
            let prev = b.alloc_n(3);
            let cur = b.alloc_n(3);
            let neg = b.alloc();
            let lane = b.alloc();
            let probe = b.alloc();
            let tmp = b.alloc();
            let c0 = b.alloc();
            let h = b.alloc();
            let pool = b.alloc_n(pool_len);
            let dirty = b.alloc_n(12);
            for mode in [TieMode::ExactFromParity, TieMode::ExactFromLowProbe,
                         TieMode::ExactFromLane(lane), TieMode::Zero, TieMode::Step0LowProbeOnly] {
                prepare_reverse_payload(&mut b, &l, &prev, &cur, neg, mode, Some(probe),
                                        tmp, c0, h, &pool, &dirty);
                b.flush_dependency();
                let ops = std::mem::take(&mut b.ops);
                for i in 0..64usize {
                    let mut input = vec![0; b.width() as usize];
                    let (p, t) = (i & 7, i >> 3);
                    for (j, &q) in dirty.iter().enumerate() {
                        input[q.0 as usize] = 0x8c85_3b68_9db3_dfb1u64.rotate_left(j as u32);
                    }
                    for shot in 0..64 {
                        put_n(&mut input, &prev, shot, &N::from(p));
                        put_n(&mut input, &cur, shot, &N::from(t));
                        put_n(&mut input, &l, shot, &N::from(shot));
                        put_n(&mut input, &[neg, lane, probe], shot, &N::from((shot ^ i) & 7));
                    }
                    let sim = run(&ops, input.len(), &|w| w.copy_from_slice(&input));
                    for shot in 0..64 {
                        let flags = shot ^ i;
                        let negative = flags & 1;
                        let tie = match mode {
                            TieMode::ExactFromParity => 1 - negative,
                            TieMode::ExactFromLowProbe => (flags >> 2) & 1,
                            TieMode::ExactFromLane(_) => (flags >> 1) & 1,
                            _ => 0,
                        };
                        let signed = if negative == 1 { 64 - shot } else { shot };
                        put_n(&mut input, &l, shot, &N::from((signed + 64 + t - p - tie) % 64));
                    }
                    assert_eq!(sim.phase, 0);
                    assert_eq!(sim.q, input, "{mode:?}, pool={pool_len}, p={p}, t={t}");
                }
            }
        }
    }

    // The last accepted quotient before 490870 is almost three.
    // Test the actual original boundary even if the planner moves it.
    #[test]
    fn staged_crossing_1762() {
        if !staged_v4() { return; }
        let prior = (lehmer_outer_q_cap(), lehmer_q_cap());
        set_lehmer_outer_q_cap(780);
        set_lehmer_q_cap(780);
        let x = N::from_str_radix("aeebcd5c2153869a063bbc8307538d45772b886c445b574af0e5aa9e4b82abaa", 16).unwrap();
        let ox = N::from_str_radix("ef54650d605c62d29892d713f82e3e1acd7ebf9969517c24d0f5817a8d6e5589", 16).unwrap();
        let (r, t) = euclid_walk(ox - x, p());
        let at = |w| t.iter().position(|a| a.bit_len() > w).unwrap() - 1;
        let (j, l) = (at(37), at(47));
        assert_eq!(r[l-2] / r[l-1], N::from(2));
        assert_eq!(r[l] / r[l+1], N::from(490870));
        let cs = candidate_col_specs_tiered(780, 37, 10, false).0[0];
        let mut b = B::new();
        b.stage_words = true;
        b.allow_rec_free = true;
        let ring = b.alloc_n(256);
        let dirty = b.alloc_n(256);
        let sign = b.alloc();
        let q = b.alloc_n(47);
        b.begin();
        h_col_256(&mut b, &ring, &q, &cs, sign, &dirty);
        let column = b.end();
        b.play(&column, false);
        b.flush_dependency();
        let encode = |bits: &mut Vec<u64>, w: usize, i: usize| {
            let y: Vec<_> = ring.iter().rev().take(w).copied().collect();
            for lane in 0..64 {
                put_n(bits, &ring[..256-w], lane, &r[i]);
                put_n(bits, &q, lane, &t[i]);
                put_n(bits, &y, lane, &t[i-1]);
                bits[sign.0 as usize] = if (i-j)%2 == 1 { u64::MAX } else { 0 };
            }
        };
        let sim = run(&b.ops, b.width() as usize, &|bits| encode(bits, 37, j));
        let mut want = vec![0; sim.q.len()];
        encode(&mut want, 47, l);
        assert_eq!(get_n(&sim.q, &q, 0), t[l]);
        assert_eq!(sim.q, want);
        assert_eq!(sim.phase, 0);
        set_lehmer_outer_q_cap(prior.0);
        set_lehmer_q_cap(prior.1);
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

    /// Every reduced ratio c/cp below 2^B, including both finite
    /// continued fraction expansions, plus no continuation and inactive.
    /// Choose the ratio U/V in the interior of each path and independently
    /// walk the scaled integers U, V and D to derive the expected outputs.
    #[test]
    fn lehmer_short_paths() {
        check_short_paths(false);
    }

    #[test]
    fn lehmer_short_paths_with_empty_continuation() {
        check_short_paths(true);
    }

    fn check_short_paths(include_empty: bool) {
        let old_cap = lehmer_q_cap();
        let mut rng = Rng::new(55023);
        // Exercise both replays, the fused division, and inverse columns
        // with both inline and delayed complementary coefficients.
        // Retain the original payload samples alongside the additional
        // empty path. The latter exposes the six-bit precision boundary.
        for (width, t, cap, payload) in [
            (3usize, 109usize, 720usize, true), (4, 88, 720, true),
            (5, 40, 720, true), (6, 44, 764, true),
            (3, 56, 800, true), (4, 56, 800, true),
            (5, 56, 800, true), (6, 56, 820, true),
            (3, 98, 720, false), (4, 87, 720, false),
            (5, 48, 720, false), (6, 40, 720, false),
            (5, 79, 720, false), (6, 64, 720, false),
            (5, 55, 720, true), (6, 22, 720, true),
            (5, 16, 720, true), (6, 28, 764, true),
            (5, 22, 736, true), (6, 21, 764, true),
            (3, 56, 720, true), (4, 48, 720, true),
            (7, 32, 720, false), (7, 54, 720, false),
        ] {
            set_lehmer_q_cap(cap);
            let mut paths = vec![vec![]];
            for num in 1..1usize<<width {
                for den in 1..=num {
                    let (mut x, mut y) = (num, den);
                    let mut digits = vec![];
                    while y != 0 {
                        digits.push(x / y);
                        (x,y) = (y,x % y);
                    }
                    if x != 1 { continue; }
                    paths.push(digits.clone());
                    if *digits.last().unwrap() >= 2 {
                        *digits.last_mut().unwrap() -= 1;
                        digits.push(1);
                        paths.push(digits);
                    }
                }
            }
            assert_eq!(paths.len(), [36, 144, 616, 2456, 9916][width - 3]);
            let mut b = B::new();
            b.allow_rec_free = true;
            let r = b.alloc_n(256-t);
            let y = b.alloc_n(t+width);
            let q = b.alloc_n(t+width);
            let d = b.alloc_n(259);
            let ok = b.alloc();
            let c0 = b.alloc();
            let h = b.alloc();
            let a = b.alloc_n(width);
            let c = b.alloc_n(width);
            let parity = b.alloc();
            let (ap,bp,cp) = short_predict(&mut b, &r, &y, &q, payload, ok, &a, &c, parity, c0, h, &d);
            b.flush_dependency();
            let bound = N::from(1) << t;
            let cases = paths.len() + 1 + usize::from(include_empty);
            for batch in 0..(cases * 4).div_ceil(64) {
                let mut input = vec![0; b.width() as usize];
                let mut want = input.clone();
                for shot in 0..64 {
                    // The two terminal fixtures exercise different zero
                    // tapes. Only the enabled one must clear c from one.
                    let i = (64*batch + shot) % cases;
                    let enabled = i + 1 < cases;
                    let digits = if include_empty && i >= paths.len() {
                        &[][..]
                    } else {
                        paths[i % paths.len()].as_slice()
                    };
                    let (mut num, mut den) = (if width < 5 { 19usize } else { (1 << width) + 3 }, 1usize);
                    for &k in digits.iter().rev() { (num,den) = (num*k + den, num); }
                    let ty = bound >> (width + 2).max(6);
                    let tq = bound + ty;
                    let rr = p()*N::from(num) / (tq*N::from(num) + ty*N::from(den));
                    let dd = rng.below(256-t) % rr;
                    let garbage = rng.below(t+3);
                    for w in [&mut input, &mut want] {
                        put_n(w, &r, shot, &rr);
                        put_n(w, &y, shot, &ty);
                        put_n(w, &q, shot, &tq);
                        put_n(w, &d[..r.len()], shot, &dd);
                        put_n(w, &d[r.len()..], shot, &garbage);
                        put_n(w, &[ok], shot, &N::from(enabled as usize));
                    }
                    if !enabled { continue; }
                    let (mut u,mut v,mut dw) = (rr*ty, p()-rr*tq, dd*ty);
                    let (mut prev,mut cur,mut left,mut right) = (0,1,1,0);
                    let (mut aa,mut bb) = (0,0);
                    for &k in digits {
                        assert_eq!(u/v, N::from(k));
                        let e = (dw/v).as_limbs()[0] as usize;
                        (u,v,dw) = (v,u%v,dw%v);
                        (prev,cur) = (cur,prev+k*cur);
                        (left,right) = (right,left+k*right);
                        (aa,bb) = (bb+k*aa+e,aa);
                    }
                    assert!(u/v >= N::from(1usize << width));
                    for (reg, val) in [(&a,prev),(&c,cur),(&cp,right),(&ap,aa),(&bp,bb)] {
                        put_n(&mut want,reg,shot,&N::from(val));
                    }
                    put_n(&mut want,&[parity],shot,&N::from((digits.len()+1)&1));
                }
                let sim = run(&b.ops, input.len(), &|w| w.copy_from_slice(&input));
                assert_eq!(sim.phase,0);
                for (bit, &v) in want.iter().enumerate() {
                    assert_eq!(sim.q[bit],v,"B={width} batch={batch} wire={bit}");
                }
            }
            eprintln!("B={width} t={t} cap={cap} payload={payload} checked {cases} paths");
        }
        set_lehmer_q_cap(old_cap);
    }

    /// Cross all capped leading-zero counts, including wrapped sums,
    /// saturated shifts and rejected quotients, against the fused divider.
    #[test]
    fn lehmer_b2_compact_q0() {
        let old_cap = lehmer_q_cap();
        for (cap, step, width) in [(705, 1, 20), (720, 2, 24)] {
            set_lehmer_q_cap(cap);
            let mut b = B::new();
            b.allow_rec_free = true;
            let r = b.alloc_n(130);
            let tm1 = b.alloc_n(126);
            let tj = b.alloc_n(126);
            let ovf = b.alloc_n(step);
            let dirty = b.alloc_n(262);
            let c0 = b.alloc();
            let h = b.alloc();
            let ok = b.alloc();
            let q = b.alloc_n(23);
            let live = b.live as usize;
            step0_compact(&mut b, &r, &tm1, &ovf, &tj, width, &q, ok, c0, h, &dirty);
            b.flush_dependency();
            assert!(b.peak as usize <= cap);
            let fast = std::mem::take(&mut b.ops);
            let pool = b.alloc_n(48);
            step0_predict_q0_fused(&mut b, &r, &tm1, &ovf, &tj, 126 + step, width, &q,
                                   ok, c0, h, &pool, &dirty);
            b.free_n(&pool);
            b.flush_dependency();
            assert_eq!(b.live as usize, live);
            let mut rng = Rng::new(8134);
            for batch in 0..12 {
                let mut input = vec![0; b.width() as usize];
                for shot in 0..64 {
                    let pair = (64 * batch + shot) % (27 * 27);
                    let rt = 129 - pair / 27;
                    let tt = 125 - pair % 27;
                    let rv = rng.below(rt) | (N::from(1) << rt);
                    let tv = rng.below(tt) | (N::from(1) << tt);
                    put_n(&mut input, &r, shot, &rv);
                    put_n(&mut input, &tj, shot, &tv);
                    put_n(&mut input, &tm1, shot, &(rng.below(126) % tv));
                    put_n(&mut input, &dirty, shot, &rng.below(262));
                }
                let replay = |ops: &[_]| run(ops, input.len(), &|w| w.copy_from_slice(&input));
                let fast_out = replay(&fast);
                let original = replay(&b.ops);
                assert_eq!((fast_out.phase, original.phase), (0, 0));
                assert_eq!(fast_out.q, original.q, "width={width} batch={batch}");
                assert!(fast_out.q[live..].iter().all(|&v| v == 0));
            }
        }
        set_lehmer_q_cap(old_cap);
    }

    /// Hit every continued-fraction path and both input parities. The
    /// two low-probe modes only support t <= 20, so also force the same
    /// B=2 circuit there. Reference runs use the general column builders.
    #[test]
    fn lehmer_b2_differential() {
        let pp = p();
        let mut rng = Rng::new(41723);
        let old_cap = lehmer_q_cap();
        for tprev in [12usize, 126] {
            let cs = candidate_col_specs_tiered(720, tprev, 2, true).0[0].clone();
            let mut seen = [[false; 2]; 9];
            let mut cases = Vec::new();
            for _ in 0..100_000 {
                let mut x = rng.below(256);
                if x >= pp || x.is_zero() { continue; }
                if x > pp >> 1 { x = pp - x; }
                let dy = rng.below(256) % pp;
                let (r, t) = euclid_walk(x, pp);
                let j = t.iter().position(|v| v.bit_len() > tprev).unwrap() - 1;
                let end = t.iter().position(|v| v.bit_len() > cs.ti).unwrap() - 1;
                let path = if j == end { 0 } else {
                    let mut code = 0;
                    for k in j+1..end {
                        code = 10 * code + (r[k-1] / r[k]).as_limbs()[0] as usize;
                    }
                    match code {
                        0 => 1, 1 => 2, 2 => 3, 3 => 4, 11 => 5, 12 => 6,
                        21 => 7, 111 => 8, _ => panic!("unexpected continuation {code}"),
                    }
                };
                let parity = (j - 1) & 1;
                if cases.len() >= 46 && seen[path][parity] { continue; }
                seen[path][parity] = true;
                cases.push((r[j], t[j-1], t[j], payload_to(dy, &r, &t, j), parity,
                            r[end], t[end-1], t[end], payload_to(dy, &r, &t, end), (end-1) & 1));
                if cases.len() >= 46 && seen.iter().flatten().all(|&v| v) { break; }
            }
            assert_eq!(seen, [[true; 2]; 9], "tprev={tprev}");
            // Fill all 64 shots with valid boundary states.
            while cases.len() < 64 { cases.push(cases[cases.len() % 32]); }
            for mode in 0..if tprev <= 18 { 6 } else { 4 } {
                let inverse = mode == 0;
                let mut reference = None;
                for fast in [false, true] {
                    set_lehmer_q_cap(720);
                    B2_TEST_PATH.with(|path| path.set(Some(fast)));
                    let mut b = B::new();
                    b.allow_rec_free = true;
                    let ring = b.alloc_n(256);
                    let q = b.alloc_n(cs.ti);
                    let passenger = b.alloc_n(if inverse { 256 } else { 259 });
                    let sign = b.alloc();
                    let extra = b.alloc();
                    let lane = b.alloc();
                    let live = b.live as usize;
                    if inverse {
                        h_col_256(&mut b, &ring, &q, &cs, sign, &passenger);
                    } else {
                        let tie = match mode {
                            1 => TieMode::ExactFromParity, 2 => TieMode::Zero,
                            3 => TieMode::ExactFromLane(lane), 4 => TieMode::ExactFromLowProbe,
                            _ => TieMode::Step0LowProbeOnly,
                        };
                        h_col_pl_mode(&mut b, &ring, &q, &passenger, &cs, sign, Some(extra), tie);
                    }
                    B2_TEST_PATH.with(|path| path.set(None));
                    b.flush_dependency();
                    assert_eq!(b.live as usize, live);
                    if fast && tprev == 126 { assert!(b.peak <= 720); }
                    let mut input = vec![0; b.width() as usize];
                    let mut want = vec![0; live];
                    let y: Vec<_> = ring.iter().rev().copied().take(cs.ti).collect();
                    for (shot, &(r, tm, tj, (d,l,neg), s, rr, ym, qt, (dd,ll,nn), ss)) in cases.iter().enumerate() {
                        put_n(&mut input, &ring[..256-tprev], shot, &r);
                        put_n(&mut input, &y[..tprev], shot, &tm);
                        put_n(&mut input, &q, shot, &tj);
                        put_n(&mut input, &[sign, lane], shot, &N::from(3*s));
                        put_n(&mut want, &ring[..256-cs.ti], shot, &rr);
                        put_n(&mut want, &y, shot, &ym);
                        put_n(&mut want, &q, shot, &qt);
                        put_n(&mut want, &[sign], shot, &N::from(ss));
                        put_n(&mut want, &[lane], shot, &N::from(if mode == 3 { ss } else { s }));
                        if inverse {
                            let garbage = d ^ l;
                            put_n(&mut input, &passenger, shot, &garbage);
                            put_n(&mut want, &passenger, shot, &garbage);
                        } else {
                            put_n(&mut want, &[extra], shot, &N::from(s ^ ss));
                            put_pl(&mut input, &passenger, shot, &d, &l, neg);
                            put_pl(&mut want, &passenger, shot, &dd, &ll, nn);
                        }
                    }
                    let sim = run(&b.ops, input.len(), &|w| w.copy_from_slice(&input));
                    assert_eq!(sim.phase, 0, "phase t={tprev} mode={mode} fast={fast}");
                    assert!(sim.q[live..].iter().all(|&v| v == 0), "scratch t={tprev} mode={mode} fast={fast}");
                    for (i, &v) in want.iter().enumerate() {
                        assert_eq!(sim.q[i], v, "wire {i}, t={tprev} mode={mode} fast={fast}");
                    }
                    let outputs = &sim.q[..live];
                    if let Some(ref expected) = reference { assert_eq!(outputs, expected); }
                    reference = Some(outputs.to_vec());
                }
            }
            eprintln!("B=2 tprev={tprev} all 9 paths x 2 parities, zero phase and scratch");
        }
        set_lehmer_q_cap(old_cap);
    }

    #[test]
    fn staged_pareto_columns() {
        if !low_pareto() { return; }
        let cap = lehmer_q_cap();
        let sched = inv_sched_for_cap(cap);
        for cs in sched {
            eprintln!("INV_COL check {cap} {} {}", cs.tprev, cs.b_step);
            check_columns(&[(cap, cs.tprev, cs.b_step)], false, true);
        }
    }

    #[test]
    fn lehmer_linear_wide_columns() {
        check_inverse_columns(&[(764,0,8), (850,20,8), (850,10,12),
                                 (1040,32,16), (1040,16,20), (1040,0,24)], false);
    }

    #[test]
    fn previous_remainder_exact_even_divisors() {
        // Choose Y=1 and R=p mod Q. These divisors have more than
        // 22 trailing zeros and exercise the entire high limb of P.
        let old = lehmer_q_cap();
        let cap = 1080;
        set_lehmer_q_cap(cap);
        for t in [64, 75] {
            for inverse in [false, true] {
                let mut b = B::new();
                b.stage_words = true;
                b.allow_rec_free = true;
                let ring = b.alloc_n(256);
                let dirty = b.alloc_n(256);
                let q = b.alloc_n(t);
                let prev = b.alloc_n(256 - t + 22);
                let _held = b.alloc_n(cap - b.live as usize - (2 * t + 2));
                let live = b.live;
                b.begin();
                erase_previous_remainder(&mut b, &ring, &q, &prev, 31, &dirty);
                let rec = b.end();
                b.play(&rec, inverse);
                b.flush_dependency();
                assert_eq!(b.live, live);
                assert_eq!(b.peak as usize, cap);
                let mut input = vec![0; cap];
                let mut want = input.clone();
                let mut rng = Rng::new(932);
                for shot in 0..64 {
                    let k = t - 1 - shot % 22;
                    let divisor = N::from(1u64) << k;
                    let passenger = rng.below(256);
                    for buf in [&mut input, &mut want] {
                        put_n(buf, &q, shot, &divisor);
                        put_n(buf, &ring[..256-t], shot, &(p() % divisor));
                        put_n(buf, &ring[255..], shot, &N::from(1u64));
                        put_n(buf, &dirty, shot, &passenger);
                    }
                    put_n(if inverse { &mut want } else { &mut input }, &prev, shot, &(p() >> k));
                }
                let sim = run(&b.ops, cap, &|w| w.copy_from_slice(&input));
                assert_eq!(sim.phase, 0);
                assert_eq!(sim.q, want);
            }
        }
        set_lehmer_q_cap(old);
    }

    #[test]
    fn lehmer_four_remainder_columns() {
        if !staged_v4() { return; }
        // Exercise both in-place and private trials, including P = p
        // on entry and the final column immediately before SWITCH.
        check_inverse_columns(&[(880,0,7), (890,0,7), (900,0,7), (960,0,11),
                                 (1000,0,8), (1040,0,10), (1080,0,11), (1480,0,8),
                                 (1000,32,6), (1000,12,6),
                                 (900,6,6), (900,12,6), (900,18,6), (1040,12,8),
                                 (1480,6,6), (1480,12,6), (1480,18,6), (1480,12,8),
                                 (880,14,6), (880,20,6), (890,14,6), (890,20,6),
                                 (900,14,6), (900,20,6), (1480,0,6), (900,0,8),
                                 (960,53,9), (1080,120,8), (1480,116,12)], true);
    }

    fn check_inverse_columns(cases: &[(usize, usize, usize)], four: bool) {
        check_columns(cases, four, false);
    }

    fn check_columns(cases: &[(usize, usize, usize)], four: bool, staged: bool) {
        let old = lehmer_q_cap();
        let outer = lehmer_outer_q_cap();
        let pp = p();
        let mut rng = Rng::new(262725);
        for &(cap,t,width) in cases {
            set_lehmer_q_cap(cap);
            if four { set_lehmer_outer_q_cap(cap); }
            let cs = candidate_col_specs_tiered(cap,t,width,false).0[0];
            let mut b = B::new();
            b.allow_rec_free = true;
            let ring = b.alloc_n(256);
            let dirty = b.alloc_n(256);
            let _lanes = b.alloc_n(if staged && cap <= 780 { 0 } else { 2 });
            let sign = b.alloc();
            let q = b.alloc_n(cs.ti);
            let carried = four && matches!(t, 6 | 12 | 14 | 18 | 20);
            // Include an unsplit control case at Q=1000 and the
            // transition from two ordinary seven-bit columns at Q<900.
            let opening = t == 6 || (cap < 900 && t == 14);
            let split = carried && cap != 1000 && !(cap < 900 && t == 14);
            let split_here = split && width == 6;
            let split_before = split && !matches!(t, 6 | 14) && !(cap < 900 && t == 20);
            let prev = if carried { b.alloc_n(256 - t + 23) }
                else if four { b.alloc_n((256 - t + cs.q0_bits).min(256)) } else { vec![] };
            let boundary = b.live;
            if four {
                b.stage_words = true;
                let prior = carried.then_some(Crossing {
                    last: if opening { 0 } else { 6 },
                    split_here,
                    split_before,
                });
                four_column(&mut b, &ring, &prev, &q, &cs, sign, &dirty, &[], None, prior);
            } else {
                b.stage_words = staged;
                h_col_256(&mut b, &ring, &q, &cs, sign, &dirty);
            }
            b.flush_dependency();
            assert_eq!(b.live,boundary);
            assert!(b.peak as usize <= cap);
            let mut input = vec![0; b.width() as usize];
            let mut want = input.clone();
            let y: Vec<_> = ring.iter().rev().take(cs.ti).copied().collect();
            for shot in 0..64 {
                let mut x = rng.below(256);
                if x > (pp>>1) { x=pp-x; }
                if four && t == 0 && shot < 4 {
                    // Exercise the exact gate on both sides of the
                    // first crossing, including an inactive column.
                    x = (pp >> width) + N::from(shot) - N::from(1u64);
                }
                if carried && shot < 32 {
                    // Force a missed crossing on entry, on exit, or
                    // across both boundaries with a large first digit.
                    let digit = if shot == 31 { (1u64 << 23) - 1 }
                        else { (1u64 << (12 + shot % 11)) + (shot as u64 + 3) };
                    x = pp / N::from(digit);
                    if matches!(t, 14 | 20) {
                        // Force first quotient 256 and second quotient digit.
                        // Compute floor(p * digit / (256 * digit + 1)) + 1
                        // without constructing a product wider than p.
                        let den = N::from(256 * digit + 1);
                        x = (pp / den) * N::from(digit)
                            + (pp % den) * N::from(digit) / den + N::from(1);
                    } else if t == 18 {
                        // Keep the second digit inside the crossing bound
                        // when the first digit already fits on entry.
                        x -= (x / N::from(digit)) * N::from(377) / N::from(997);
                    }
                }
                let (rs,ts) = euclid_walk(x,pp);
                let idx = |k| ts.iter().rposition(|&a| a < (N::from(1)<<k)).unwrap().max(1);
                let (j,jp)=(idx(t),idx(cs.ti));
                let pass = rng.below(256);
                for (buf,index,n) in [(&mut input,j,t),(&mut want,jp,cs.ti)] {
                    let deferred = if n == t { split_before } else { split_here };
                    let step = if n == t { 6 } else { width };
                    if deferred && ts[index] < N::from(1) << (n - 6)
                        && ts[index] >= N::from(1) << (n - 12)
                        && rs[index] < N::from(1) << (256 - n - 1) {
                        let hi = (rs[index - 1] / rs[index]) >> 10;
                        let partial = rs[index - 1] - ((hi * rs[index]) << 10);
                        put_n(buf, &prev[..256 - n + 10], shot, &partial);
                        put_n(buf, &prev[256 - n + 10..], shot, &hi);
                        put_n(buf, &y[..n], shot, &ts[index - 1]);
                    } else if carried && !(opening && n == t) && ts[index] < N::from(1) << (n - step) {
                        put_n(buf, &prev[..256 - n], shot, &rs[index + 1]);
                        put_n(buf, &prev[256 - n + step..], shot, &(ts[index + 1] >> n));
                        put_n(buf, &y[..n], shot, &ts[index + 1]);
                    } else {
                        if four { put_n(buf,&prev,shot,&rs[index-1]); }
                        put_n(buf,&y[..n],shot,&ts[index-1]);
                    }
                    put_n(buf,&ring[..256-n],shot,&rs[index]);
                    put_n(buf,&q,shot,&ts[index]);
                    put_n(buf,&dirty,shot,&pass);
                    put_n(buf,&[sign],shot,&N::from((index-1)&1));
                }
            }
            let sim=run(&b.ops,input.len(),&|w| w.copy_from_slice(&input));
            assert_eq!(sim.phase,0,"cap={cap} t={t} B={width}");
            for (bit,(&out,expected)) in sim.q.iter().zip(want).enumerate() {
                assert_eq!(out,expected,"cap={cap} t={t} B={width} bit={bit}");
            }
        }
        set_lehmer_q_cap(old);
        set_lehmer_outer_q_cap(outer);
    }

    #[test]
    fn lehmer_linear_column_costs() {
        let old = lehmer_q_cap();
        for (cap,t,width) in [(764usize,0,8),(850,20,8),(850,32,10),(850,10,12),
                               (1040,32,8),(1040,32,12),(1040,32,16),(1040,16,20),(1040,0,24)] {
            let cs = candidate_col_specs_tiered(cap,t,width,false).0[0];
            let (peak, pair) = eval_inv_col_cost(cap, &cs);
            eprintln!("inv cap={cap} t={t} B={width} peak={peak} pair emitted_tof={pair}");
        }
        set_lehmer_q_cap(old);
    }

    #[test]
    fn lehmer_h_col_pl_gate_test() {
        let pp = p();
        let mut rng = Rng::new(202699);

        let configs = [
            ("COL-0  (t=0->8, B=8)",    ColSpec { tprev: 0,   ti: 8,   b_step: 8, w: 26, q0_bits: 18, m_lim: 11, emax: 16, tail: 26 }),
            ("COL-8  (t=56->64, B=8)",  ColSpec { tprev: 56,  ti: 64,  b_step: 8, w: 26, q0_bits: 18, m_lim: 11, emax: 16, tail: 26 }),
            ("COL-14 (t=112->116, B=4)",ColSpec { tprev: 112, ti: 116, b_step: 4, w: 20, q0_bits: 16, m_lim: 6,  emax: 16, tail: 26 }),
            ("COL-16 (t=126->128, B=2)",ColSpec { tprev: 126, ti: 128, b_step: 2, w: 16, q0_bits: 15, m_lim: 3,  emax: 16, tail: 26 }),
            ("B1-MID (t=100->101, B=1)",ColSpec { tprev: 100, ti: 101, b_step: 1, w: 16, q0_bits: 22, m_lim: 1,  emax: 22, tail: 31 }),
            ("B1-END (t=127->128, B=1)",ColSpec { tprev: 127, ti: 128, b_step: 1, w: 16, q0_bits: 18, m_lim: 1,  emax: 22, tail: 31 }),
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
            b.allow_rec_free = true;
            let ring = b.alloc_n(256);
            let q_reg = b.alloc_n(cs.ti);
            let p_reg = b.alloc_n(259);
            let sign_lane = b.alloc();

            // These are the only live wires at either column boundary.
            let boundary = b.live as usize;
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
            assert_eq!(b.live as usize, boundary, "{label} leaked a register");
            for (wire, &word) in sim.q.iter().enumerate().skip(boundary) {
                assert_eq!(word, 0, "{label} dirty ancilla {wire}");
            }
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
        run_ec_gate_test(None);
    }

    #[test]
    fn lehmer_ec_dy_phase_regression() {
        if staged_v4() && !paired_widths(lehmer_q_cap()).is_empty() {
            run_ec_gate_test(Some(8195));
        }
    }

    /// Repeat the same point pair in all 64 lanes. Every HMR samples a
    /// fresh word, so each lane follows its own measurement trajectory.
    #[test]
    fn staged_dy_phase_regression() {
        if !staged_v4() || !(750..830).contains(&lehmer_q_cap()) { return; }
        run_ec_gate_test(Some(8195));
    }

    #[test]
    fn staged_shot_306_phase_regression() {
        if !staged_v4() || !(750..830).contains(&lehmer_q_cap()) { return; }
        run_ec_gate_test(Some(306));
    }

    #[test]
    #[ignore = "stream 1024 EC lanes plus two sets of 64 fixed inputs"]
    fn staged_tail_matrix() {
        assert!(staged_v4() && (750..=780).contains(&lehmer_q_cap()));
        run_ec_matrix(None, true);
    }

    #[test]
    fn staged_shot_3481_regression() {
        if !staged_v4() || !(750..=780).contains(&lehmer_q_cap()) { return; }
        run_ec_gate_test(Some(3481));
    }

    fn run_ec_gate_test(shot: Option<usize>) {
        run_ec_matrix(shot, false);
    }

    fn run_ec_matrix(shot: Option<usize>, matrix: bool) {
        let repeated = shot.is_some();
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

        let cap = lehmer_q_cap();
        set_lehmer_outer_q_cap(cap);
        set_lehmer_q_cap(cap);
        let auto_sched = !std::env::var("LEHMER_FIXED_SCHED").map(|v| v == "1").unwrap_or(false);
        let (pl_sched, inv_sched) = if auto_sched && (staged_products(cap) || use_3reg_mode(cap)) {
            (vec![], inv_sched_for_cap(cap))
        } else if auto_sched {
            (pl_sched_for_cap(cap), inv_sched_for_cap(cap))
        } else {
            (pl_sched_q715(), inv_sched_q715())
        };
        set_lehmer_q_cap(cap);
        let passes = if matrix && tail_band() { 19 } else if matrix { 18 } else { env_usize("LEHMER_PASSES", 1).max(1) };
        let stream_sim = std::env::var("LEHMER_STREAM_SIM").map(|v| v == "1").unwrap_or(false);
        if matrix || repeated || stream_sim {
            use crate::circuit::{BitId, QubitOrBit, NO_BIT, NO_QUBIT};
            use std::cell::RefCell;
            use std::rc::Rc;
            let regs0: Vec<QubitOrBit> = (0..256u64).map(|i| QubitOrBit::Qubit(QubitId(i))).collect();
            let regs1: Vec<QubitOrBit> = (256..512u64).map(|i| QubitOrBit::Qubit(QubitId(i))).collect();
            let regs2: Vec<QubitOrBit> = (0..256u64).map(|i| QubitOrBit::Bit(BitId(2001 + i))).collect();
            let regs3: Vec<QubitOrBit> = (0..256u64).map(|i| QubitOrBit::Bit(BitId(3001 + i))).collect();

            // A separate validation stream leaves the score and
            // every fixed regression seed untouched.
            let heldout = if !matrix && !repeated && tail_band() {
                std::env::var("EC_HELDOUT_SEED").ok().map(|s| s.parse::<u64>().unwrap())
            } else { None };
            if let Some(seed) = heldout { eprintln!("EC heldout seed {seed}"); }
            if shot == Some(3481) {
                eprintln!("shot 3481 seed {}", std::env::var("SHOT_3481_SEED").unwrap_or_else(|_| "fixed".into()));
            }
            let mut rng = Rng::new(heldout.unwrap_or(2026));
            let mut all_cases = Vec::with_capacity(passes);
            let mut sims = Vec::with_capacity(passes);
            let mut states = Vec::with_capacity(passes);
            let init_q = cap.max(800) + 64;
            let init_b = 131_072usize;
            for pass in 0..passes {
                let shot = match pass {
                    16 if matrix => Some(8195),
                    17 if matrix => Some(306),
                    18 if matrix => Some(4280),
                    _ => shot,
                };
                let repeated = shot.is_some();
                let mut cases = Vec::with_capacity(64);
                for _ in 0..64 {
                    if shot == Some(3481) {
                        let t = (hx("25fd1c9a819d22236e370da102373538a4de36c6857cb6632dcfe42122142a66"),
                                 hx("a122668a4561befbb97d375e65573c49793421272be3eb2133f85cc49ef571cf"));
                        let o = (hx("4ca1cf3854db62d98b55d20f072610de6e36747bbc743d8b5c67543f338eba44"),
                                 hx("b0087f2e894a7d72853a2e147cf78aa1a505015866b8c7d3d7f33ed66b4b0d4a"));
                        let e = (hx("35a2f857e56972aa170f0fbe483bd7d181860e8a5b180bb34c26121ca0c2775c"),
                                 hx("af5aca90d6d4faf30c05744fed9d33287d197ba38ec36cc52fc9a92ba95d757"));
                        assert_eq!(curve.add(t.0, t.1, o.0, o.1), e);
                        cases.push((t, o, e));
                        continue;
                    }
                    if shot == Some(4280) {
                        let t = (hx("246bc67678a2d041c3625dffe3d28295103dd205d5c9c9bbda5feb043778959e"),
                                 hx("84dbea7fce550d0e4b69b4e1895a255f2c6b1af56c01370122b19675f2b05c6a"));
                        let o = (hx("d968856e6cab99ffe31950eacc9426de44c375219dc02201d30a6bbcf85c24b6"),
                                 hx("659e3a5cb97d53c769bf6f81e442dc8650a38e13ad3afb9fc6bd13cb6f83acca"));
                        let e = (hx("a5b60447c45e9ac9ddc02f88565b3de6e973570133103974e52cc7758e412aaa"),
                                 hx("e4b7c55e4c0598e98702acd7e513e35e8b5c868d8d00d88317f5908c0278ee2a"));
                        assert_eq!(curve.add(t.0, t.1, o.0, o.1), e);
                        cases.push((t, o, e));
                        continue;
                    }
                    if shot == Some(306) {
                        let t = (hx("a35e6ea9aaf71ae26fecbb0e10c135ec11ee1098d390a8ddf8db2e333c9809cd"),
                                 hx("2161881705ed23bd59e3638c66f1d80d441c40b55497f1f8ba5c8a8a18b03421"));
                        let o = (hx("99b954cb5288abb18c138dd5a6bf89f246907b1da1085173a70705000feacc29"),
                                 hx("d40cda13ea5de14a5b01425293005f1341c9d7c26f0a928d09bb7597c96fd5c5"));
                        cases.push((t, o, curve.add(t.0, t.1, o.0, o.1)));
                        continue;
                    }
                    if repeated {
                        let t = (hx("21aafd03d637acf7f64f9ffd1425c462de8e8662c46a146fb75aa05d56a0d3bb"),
                                 hx("9dd338600a4ecf26d529bd7cbe8f62f78758ded6afb753b5cc09dec1676be32f"));
                        let o = (hx("d122ed0f66d7d18f8a7a784cb8321cc5a91c64e669f9b7d2c442d7636d54aea2"),
                                 hx("9e02f8edd5139628e8a68b08896e31a9ed83e48abc098df183810b14b1fbc669"));
                        cases.push((t, o, curve.add(t.0, t.1, o.0, o.1)));
                        continue;
                    }
                    let k1 = to_u(&(rng.below(250) + N::from(1u64)));
                    let k2 = to_u(&(rng.below(250) + N::from(1u64)));
                    let t = curve.mul(curve.gx, curve.gy, k1);
                    let o = curve.mul(curve.gx, curve.gy, k2);
                    let e = curve.add(t.0, t.1, o.0, o.1);
                    cases.push((t, o, e));
                }
                let mut h = sha3::Shake256::default();
                if repeated {
                    if matrix && tail_band() { h.update(b"iron-v61-q750-sub49g-"); }
                    else if matrix { h.update(b"iron-v59-q750-sub5g-"); }
                    else { h.update(b"iron-v56-"); }
                    if shot == Some(3481) {
                        h.update(b"shot-3481-phase-regression");
                        if let Ok(salt) = std::env::var("SHOT_3481_SEED") {
                            h.update(salt.as_bytes());
                        }
                    } else if shot == Some(4280) {
                        h.update(b"shot-4280-phase-regression");
                    } else if shot == Some(306) {
                        h.update(b"shot-306-phase-regression");
                    } else {
                        h.update(b"dy-phase-regression");
                    }
                    h.update(&(cap as u64).to_le_bytes());
                } else {
                    if let Some(seed) = heldout {
                        h.update(b"iron-v66-heldout");
                        h.update(&seed.to_le_bytes());
                        h.update(&(cap as u64).to_le_bytes());
                    }
                    h.update(b"lehmer-ec-e2e");
                }
                if pass > 0 && !(matrix && repeated) {
                    h.update(&(pass as u64).to_le_bytes());
                }
                let xof: &'static mut _ = Box::leak(Box::new(h.finalize_xof()));
                let mut sim = crate::sim::Simulator::new(init_q, init_b, xof);
                for (k, (t, o, _)) in cases.iter().enumerate() {
                    sim.set_register(&regs0, t.0, k);
                    sim.set_register(&regs1, t.1, k);
                    sim.set_register(&regs2, o.0, k);
                    sim.set_register(&regs3, o.1, k);
                }
                all_cases.push(cases);
                sims.push(sim);
                states.push(crate::sim::SimExecState::new());
            }

            let shared = Rc::new(RefCell::new((sims, states, 0u64)));
            let shared_cb = Rc::clone(&shared);
            let mut b = B::new();
            let ledger = std::env::var_os("LEHMER_LEDGER").is_some();
            if ledger {
                let state = Rc::clone(&shared);
                let mut stack = vec![];
                let mut prev = 0;
                b.ledger_sink = Some(Box::new(move |id| {
                    let now = state.borrow().0[0].stats.toffoli_gates;
                    if now != prev {
                        let t = stack.first().copied().unwrap_or(0u32).saturating_sub(100);
                        let stage = stack.last().copied().filter(|&n| n < 100).unwrap_or(0);
                        eprintln!("INV_LEDGER {t} {stage} {}",now-prev);
                    }
                    prev = now;
                    if stack.last() == Some(&id) { stack.pop(); } else { stack.push(id); }
                }));
            }
            b.op_sink = Some(Box::new(move |op: &crate::circuit::Op| {
                let mut guard = shared_cb.borrow_mut();
                let (ref mut sims, ref mut states, ref mut n_ops) = *guard;
                *n_ops += 1;
                let max_q = [op.q_target, op.q_control1, op.q_control2]
                    .iter().filter(|&&q| q != NO_QUBIT).map(|q| q.0 as usize).max();
                let max_b = [op.c_target, op.c_condition]
                    .iter().filter(|&&c| c != NO_BIT).map(|c| c.0 as usize).max();
                for (sim, st) in sims.iter_mut().zip(states.iter_mut()) {
                    if let Some(mq) = max_q {
                        if mq >= sim.qubits.len() {
                            sim.qubits.resize(mq + 64, 0);
                            sim.num_qubits = sim.qubits.len();
                        }
                    }
                    if let Some(mb) = max_b {
                        if mb >= sim.bits.len() {
                            sim.bits.resize(mb + 65536, 0);
                            sim.num_bits = sim.bits.len();
                        }
                    }
                    sim.apply_chunk(st, std::iter::once(op));
                }
            }));

            let (xq, yq) = point_add_lehmer_pair(&mut b, &pl_sched, &inv_sched);
            b.flush_dependency();
            b.ledger(999);
            b.op_sink = None;
            assert!(xq.iter().enumerate().all(|(i, q)| q.0 == i as u64));
            assert!(yq.iter().enumerate().all(|(i, q)| q.0 == (256 + i) as u64));
            let nq = b.width() as usize;
            if repeated || matrix { assert_eq!((nq, b.peak as usize), (cap, cap)); }
            let guard = shared.borrow();
            let (ref sims, _, n_ops) = *guard;
            eprintln!(
                "=== FULL SECP256K1 EC POINT ADDITION (point_add_lehmer, STREAM_SIM) ===\n  width={} | peak={} | emitted_tof={} | ops={}",
                nq, b.peak, b.tof, n_ops
            );
            let regq: std::collections::BTreeSet<u64> = xq.iter().chain(yq.iter()).map(|q| q.0).collect();
            let mut total_bad = 0usize;
            let mut total_phase_err = 0usize;
            let mut total_anc_err = 0usize;
            let mut total_tof = 0u64;
            let mut total_clif = 0u64;
            for (pass, (sim, cases)) in sims.iter().zip(all_cases.iter()).enumerate() {
                let mut bad = 0usize;
                for (k, (_, _, e)) in cases.iter().enumerate() {
                    let gx = sim.get_register(&regs0, k);
                    let gy = sim.get_register(&regs1, k);
                    if gx != e.0 || gy != e.1 {
                        bad += 1;
                        if total_bad + bad <= 16 {
                            eprintln!("  pass {pass} shot {k} WRONG (x_ok={}, y_ok={})", gx == e.0, gy == e.1);
                        }
                    }
                }
                let anc: Vec<usize> = (0..nq).filter(|&q| !regq.contains(&(q as u64)) && sim.qubits[q] != 0).collect();
                if matrix {
                    assert_eq!((bad, sim.phase, anc.len()), (0, 0, 0), "pass {pass}");
                    if pass >= 16 {
                        let id = [8195, 306, 4280][pass - 16];
                        eprintln!("shot={id} bad={bad}/64 phase={:#x} anc={} avg_T={} avg_Clifford={}",
                            sim.phase, anc.len(), sim.stats.toffoli_gates / 64, sim.stats.clifford_gates / 64);
                        continue;
                    }
                }
                total_bad += bad;
                if sim.phase != 0 { total_phase_err += 1; }
                if !anc.is_empty() { total_anc_err += anc.len(); }
                total_tof += sim.stats.toffoli_gates;
                total_clif += sim.stats.clifford_gates;
                if matrix && matches!(pass, 0 | 3 | 15) {
                    let shots = 64 * (pass as u64 + 1);
                    eprintln!("EC{shots} bad={total_bad}/{shots} phase={total_phase_err:#x} anc={total_anc_err} avg_T={} avg_Clifford={}",
                        total_tof / shots, total_clif / shots);
                }
                if passes == 1 {
                    eprintln!(
                        "=== LEHMER EC POINT ADD 64-SHOT E2E: bad={}/64 | phase={:#x} | anc_garbage={} | avg_T={} | avg_Clifford={} ===",
                        bad, sim.phase, anc.len(), sim.stats.toffoli_gates / 64, sim.stats.clifford_gates / 64
                    );
                    if repeated || std::env::var("LEHMER_ALLOW_BAD").is_err() {
                        assert_eq!(sim.phase, 0, "phase garbage");
                        assert!(anc.is_empty(), "ancilla garbage: {:?}", &anc[..anc.len().min(10)]);
                        assert_eq!(bad, 0, "EC point add mismatches: {bad}/64");
                    }
                }
            }
            if !matrix && passes > 1 {
                let shots = (passes * 64) as u64;
                eprintln!(
                    "=== LEHMER EC POINT ADD {}-SHOT E2E (cap={}): bad={}/{} | phase_err={} | anc_err={} | avg_T={} | avg_Clifford={} ===",
                    shots, cap, total_bad, shots, total_phase_err, total_anc_err, total_tof / shots, total_clif / shots
                );
                if repeated || std::env::var("LEHMER_ALLOW_BAD").is_err() {
                    assert_eq!(total_phase_err, 0, "phase garbage on {total_phase_err} passes");
                    assert_eq!(total_anc_err, 0, "ancilla garbage total={total_anc_err}");
                    assert_eq!(total_bad, 0, "EC point add mismatches: {total_bad}/{shots}");
                }
            }
            return;
        }
        let mut b = B::new();
        if std::env::var("LEHMER_PROF").is_ok() {
            for (label, schedule) in [("PL", &pl_sched), ("INV", &inv_sched)] {
                let widths: Vec<_> = schedule.iter().map(|c| c.b_step).collect();
                eprintln!("{label} blocks {} {widths:?}", widths.len());
            }
        }
        let (xq, yq) = point_add_lehmer_pair(&mut b, &pl_sched, &inv_sched);
        b.flush_dependency();
        let nq = b.width() as usize;
        eprintln!(
            "=== FULL SECP256K1 EC POINT ADDITION (point_add_lehmer) ===\n  width={} | peak={} | emitted_tof={} | ops={}",
            nq, b.peak, b.tof, b.ops.len()
        );

        let passes = env_usize("LEHMER_PASSES", 1).max(1);
        let a = crate::circuit::analyze_ops(b.ops.iter());
        let regs = a.3;
        let regq: std::collections::BTreeSet<u64> = xq.iter().chain(yq.iter()).map(|q| q.0).collect();
        let mut rng = Rng::new(2026);
        let mut total_bad = 0usize;
        let mut total_phase_err = 0usize;
        let mut total_anc_err = 0usize;
        let mut total_tof = 0u64;
        let mut total_clif = 0u64;
        for pass in 0..passes {
            let mut cases = Vec::with_capacity(64);
            for _ in 0..64 {
                let k1 = to_u(&(rng.below(250) + N::from(1u64)));
                let k2 = to_u(&(rng.below(250) + N::from(1u64)));
                let t = curve.mul(curve.gx, curve.gy, k1);
                let o = curve.mul(curve.gx, curve.gy, k2);
                let e = curve.add(t.0, t.1, o.0, o.1);
                cases.push((t, o, e));
            }
            let mut h = sha3::Shake256::default();
            h.update(b"lehmer-ec-e2e");
            if pass > 0 {
                h.update(&(pass as u64).to_le_bytes());
            }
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
                    if total_bad + bad <= 5 {
                        eprintln!("  pass {pass} shot {k} WRONG (x_ok={}, y_ok={})", gx == e.0, gy == e.1);
                    }
                }
            }
            let anc: Vec<usize> = (0..nq).filter(|&q| !regq.contains(&(q as u64)) && sim.qubits[q] != 0).collect();
            total_bad += bad;
            if sim.phase != 0 { total_phase_err += 1; }
            if !anc.is_empty() { total_anc_err += anc.len(); }
            total_tof += sim.stats.toffoli_gates;
            total_clif += sim.stats.clifford_gates;
            if passes == 1 {
                eprintln!(
                    "=== LEHMER EC POINT ADD 64-SHOT E2E: bad={}/64 | phase={:#x} | anc_garbage={} | avg_T={} | avg_Clifford={} ===",
                    bad, sim.phase, anc.len(), sim.stats.toffoli_gates / 64, sim.stats.clifford_gates / 64
                );
                assert_eq!(sim.phase, 0, "phase garbage");
                assert!(anc.is_empty(), "ancilla garbage: {:?}", &anc[..anc.len().min(10)]);
                assert_eq!(bad, 0, "EC point add mismatches: {bad}/64");
            }
        }
        if passes > 1 {
            let shots = (passes * 64) as u64;
            eprintln!(
                "=== LEHMER EC POINT ADD {}-SHOT E2E (cap={}): bad={}/{} | phase_err={} | anc_err={} | avg_T={} | avg_Clifford={} ===",
                shots, cap, total_bad, shots, total_phase_err, total_anc_err, total_tof / shots, total_clif / shots
            );
            assert_eq!(total_phase_err, 0, "phase garbage on {total_phase_err} passes");
            assert_eq!(total_anc_err, 0, "ancilla garbage total={total_anc_err}");
            assert!(
                std::env::var("LEHMER_ALLOW_BAD").is_ok() || total_bad == 0,
                "EC point add mismatches: {total_bad}/{shots}"
            );
        }
    }

    #[test]
    fn lehmer_shot_autopsy() {
        use crate::circuit::{QubitOrBit, NO_BIT, NO_QUBIT};
        use crate::weierstrass_elliptic_curve::WeierstrassEllipticCurve;
        use sha3::digest::{ExtendableOutput, Update};
        use std::cell::RefCell;
        use std::rc::Rc;

        type U = ruint::aliases::U256;
        let to_u = |v: &N| -> U { U::from_limbs(v.as_limbs()[0..4].try_into().unwrap()) };
        let from_u = |u: U| -> N {
            let mut n = N::ZERO;
            for (i, &w) in u.as_limbs().iter().enumerate() { n |= N::from(w) << (64 * i); }
            n
        };
        let hx = |h: &str| U::from_str_radix(h, 16).unwrap();
        let curve = WeierstrassEllipticCurve {
            modulus: hx("FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F"),
            a: U::ZERO, b: U::from(7u64),
            gx: hx("79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798"),
            gy: hx("483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8"),
            order: hx("FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141"),
        };

        let cap = env_usize("LEHMER_Q_CAP", 660);
        set_lehmer_q_cap(cap);
        let pl_sched = pl_sched_for_cap(cap);
        let inv_sched = inv_sched_for_cap(cap);
        eprintln!("=== AUTOPSY cap={cap} ===");
        eprint!("PL(>=115): ");
        for c in &pl_sched {
            if c.tprev >= 115 { eprint!("{}-{}[B={} q0={} em={}] ", c.tprev, c.ti, c.b_step, c.q0_bits, c.emax); }
        }
        eprintln!();
        eprint!("INV(>=115): ");
        for c in &inv_sched {
            if c.tprev >= 115 { eprint!("{}-{}[B={} q0={} em={}] ", c.tprev, c.ti, c.b_step, c.q0_bits, c.emax); }
        }
        eprintln!();

        let pp = p();
        let half = pp >> 1;
        let autopsy_pass = env_usize("LEHMER_AUTOPSY_PASS", 0);
        let mut rng = Rng::new(2026);
        for _ in 0..(autopsy_pass * 64) {
            let _ = rng.below(250);
            let _ = rng.below(250);
        }
        struct Case {
            xr: N, dy_r: N, inv_xr: N, lam_t1: N, lam: N, sy1: u64, mb1: u64, refl1: u64,
            xrp: N, dyp_r: N, inv_xrp: N, lam_t4: N, sy4: u64, mb4: u64, refl4: u64,
        }
        let mut cases = Vec::with_capacity(64);
        for _ in 0..64 {
            let k1 = to_u(&(rng.below(250) + N::from(1u64)));
            let k2 = to_u(&(rng.below(250) + N::from(1u64)));
            let t = curve.mul(curve.gx, curve.gy, k1);
            let o = curve.mul(curve.gx, curve.gy, k2);
            let e = curve.add(t.0, t.1, o.0, o.1);
            let x1 = from_u(t.0); let y1 = from_u(t.1);
            let x2 = from_u(o.0); let y2 = from_u(o.1);
            let x3 = from_u(e.0);
            let dx = if x1 >= x2 { x1 - x2 } else { pp - (x2 - x1) };
            let dy = if y1 >= y2 { y1 - y2 } else { pp - (y2 - y1) };
            let (xr, refl1) = if dx > half { (pp - dx, 1u64) } else { (dx, 0u64) };
            let dy_r = dy; // match point_add_lehmer_pair: T1 receives +dy (NOT negated!)
            let (r1, tt1) = euclid_walk(xr, pp);
            let nn1 = r1.len() - 1;
            let inv_xr = tt1[nn1 - 1];
            let sy1 = ((nn1 - 2) & 1) as u64;
            let mut j1 = 0; while j1 < tt1.len() && tt1[j1] < (N::from(1u64) << 128) { j1 += 1; }
            let d1 = if r1[j1 - 1] >= (N::from(1u64) << 128) { 1 } else { 0 };
            let mb1 = (((j1 - 1) - 1 + d1) & 1) as u64;
            let mut lam_t1 = dy_r.mul_mod(inv_xr, pp);
            if ((sy1 ^ mb1) == 1) && !lam_t1.is_zero() { lam_t1 = pp - lam_t1; }
            let lam = dy.mul_mod(dx.inv_mod(pp).unwrap(), pp);

            let dxp = if x3 >= x2 { x3 - x2 } else { pp - (x2 - x3) };
            let (xrp, refl4) = if dxp > half { (pp - dxp, 1u64) } else { (dxp, 0u64) };
            let (r4, tt4) = euclid_walk(xrp, pp);
            let nn4 = r4.len() - 1;
            let inv_xrp = tt4[nn4 - 1];
            let sy4 = ((nn4 - 2) & 1) as u64;
            let mut j4 = 0; while j4 < tt4.len() && tt4[j4] < (N::from(1u64) << 128) { j4 += 1; }
            let d4 = if r4[j4 - 1] >= (N::from(1u64) << 128) { 1 } else { 0 };
            let mb4 = (((j4 - 1) - 1 + d4) & 1) as u64;
            let mut lam_t4 = lam;
            if ((mb4 ^ refl4) == 1) && !lam_t4.is_zero() { lam_t4 = pp - lam_t4; }
            let dyp_r = lam.mul_mod(dxp, pp);
            cases.push(Case { xr, dy_r, inv_xr, lam_t1, lam, sy1, mb1, refl1, xrp, dyp_r, inv_xrp, lam_t4, sy4, mb4, refl4 });
        }

        let run_stage = |label: &str, mode: usize| {
            let mut h = sha3::Shake256::default();
            h.update(b"lehmer-autopsy");
            let xof: &'static mut _ = Box::leak(Box::new(h.finalize_xof()));
            let mut sim = crate::sim::Simulator::new(cap.max(800) + 64, 131_072, xof);
            let p_len = if cap < 680 { 258usize } else { 259usize };
            let r_q: Vec<QubitOrBit> = (0..256u64).map(|i| QubitOrBit::Qubit(QubitId(i))).collect();
            let p_q: Vec<QubitOrBit> = (256..512u64).map(|i| QubitOrBit::Qubit(QubitId(i))).collect();
            for (k, c) in cases.iter().enumerate() {
                match mode {
                    0 => { sim.set_register(&r_q, to_u(&c.xr), k); sim.set_register(&p_q, to_u(&c.dy_r), k); }
                    1 => { sim.set_register(&r_q, to_u(&c.inv_xr), k); }
                    2 => { sim.set_register(&r_q, to_u(&c.xrp), k); }
                    _ => { sim.set_register(&r_q, to_u(&c.inv_xrp), k); sim.set_register(&p_q, to_u(&c.lam_t4), k); }
                }
            }
            let shared = Rc::new(RefCell::new((sim, crate::sim::SimExecState::new())));
            let cb = shared.clone();
            let mut b = B::new();
            b.op_sink = Some(Box::new(move |op| {
                let mut g = cb.borrow_mut();
                let (ref mut sim, ref mut st) = *g;
                let max_q = [op.q_target, op.q_control1, op.q_control2].iter().filter(|&&q| q != NO_QUBIT).map(|q| q.0 as usize).max();
                let max_b = [op.c_target, op.c_condition].iter().filter(|&&c| c != NO_BIT).map(|c| c.0 as usize).max();
                if let Some(mq) = max_q { if mq >= sim.qubits.len() { sim.qubits.resize(mq + 64, 0); sim.num_qubits = sim.qubits.len(); } }
                if let Some(mb) = max_b { if mb >= sim.bits.len() { sim.bits.resize(mb + 65536, 0); sim.num_bits = sim.bits.len(); } }
                sim.apply_chunk(st, std::iter::once(op));
            }));
            let ring = b.alloc_n(256);
            let y_reg = b.alloc_n(256);
            let p_pad = if mode == 0 || mode == 3 { b.alloc_n(p_len - 256) } else { vec![] };
            let mut p_reg = y_reg.clone();
            p_reg.extend_from_slice(&p_pad);
            let sign_lane = b.alloc();
            let m_bit = b.alloc();
            let _refl = b.alloc();
            {
                let mut g = shared.borrow_mut();
                for (k, c) in cases.iter().enumerate() {
                    match mode {
                        1 => { g.0.qubits[sign_lane.0 as usize] |= c.sy1 << k; g.0.qubits[m_bit.0 as usize] |= c.mb1 << k; }
                        3 => { g.0.qubits[sign_lane.0 as usize] |= c.sy4 << k; g.0.qubits[m_bit.0 as usize] |= c.mb4 << k; }
                        _ => {}
                    }
                }
            }
            match mode {
                0 => f_self_dual_pl(&mut b, &ring, &p_reg, sign_lane, m_bit, &pl_sched),
                1 => f_self_dual_inv_256(&mut b, &ring, sign_lane, m_bit, &inv_sched, &y_reg, true),
                2 => f_self_dual_inv_256(&mut b, &ring, sign_lane, m_bit, &inv_sched, &y_reg, false),
                _ => f_self_dual_pl_inv(&mut b, &ring, &p_reg, sign_lane, m_bit, &pl_sched),
            }
            b.flush_dependency();
            b.op_sink = None;
            let nq = b.width() as usize;
            let g = shared.borrow();
            let sim = &g.0;
            let sy_q = sign_lane.0 as usize;
            let mb_q = m_bit.0 as usize;
            let mut bad_shots = Vec::new();
            for (k, c) in cases.iter().enumerate() {
                let gr = from_u(sim.get_register(&r_q, k));
                let gp = from_u(sim.get_register(&p_q, k));
                let gsy = (sim.qubits[sy_q] >> k) & 1;
                let gmb = (sim.qubits[mb_q] >> k) & 1;
                let ok = match mode {
                    0 => gr == c.inv_xr && gp == c.lam_t1 && gsy == c.sy1 && gmb == c.mb1,
                    1 => gr == c.xr && gsy == 0 && gmb == 0,
                    2 => gr == c.inv_xrp && gsy == c.sy4 && gmb == c.mb4,
                    _ => gr == c.xrp && gp == c.dyp_r && gsy == 0 && gmb == 0,
                };
                if !ok { bad_shots.push((k, gr == match mode { 0 => c.inv_xr, 1 => c.xr, 2 => c.inv_xrp, _ => c.xrp }, gp == match mode { 0 => c.lam_t1, 3 => c.dyp_r, _ => N::ZERO }, gsy, gmb)); }
            }
            let anc: Vec<usize> = (_refl.0 as usize + 1..nq).filter(|&q| sim.qubits[q] != 0).collect();
            let ppad: Vec<usize> = p_pad.iter().map(|q| q.0 as usize).filter(|&q| sim.qubits[q] != 0).collect();
            eprintln!("  [{label}] peak={} bad={}/64 phase={:#x} ppad={:?} anc={} bad_shots={:?}", b.peak, bad_shots.len(), sim.phase, ppad, anc.len(), bad_shots);
        };
        if std::env::var("LEHMER_AUTOPSY_EC").is_ok() {
            use super::super::modp_frogdrop::ctrl_neg_nm;
            use super::super::pointadd_frogdrop::{modadd_cl, sq_horner_signed};
            use crate::circuit::BitId;
            let cl_op = |b: &mut B, z: &[QubitId], c: &[BitId], sub: bool, dirty: &[QubitId]| {
                let t = b.alloc_n(128);
                let f = b.alloc_n(3);
                modadd_cl(b, z, c, sub, &t, f[0], f[1], f[2], dirty);
                b.free_n(&f);
                b.free_n(&t);
            };
            let mut h = sha3::Shake256::default();
            h.update(b"lehmer-ec-e2e");
            if autopsy_pass > 0 {
                h.update(&(autopsy_pass as u64).to_le_bytes());
            }
            let xof: &'static mut _ = Box::leak(Box::new(h.finalize_xof()));
            let mut sim = crate::sim::Simulator::new(cap.max(800) + 64, 131_072, xof);
            let regs0: Vec<QubitOrBit> = (0..256u64).map(|i| QubitOrBit::Qubit(QubitId(i))).collect();
            let regs1: Vec<QubitOrBit> = (256..512u64).map(|i| QubitOrBit::Qubit(QubitId(i))).collect();
            let regs2: Vec<QubitOrBit> = (0..256u64).map(|i| QubitOrBit::Bit(BitId(2001 + i))).collect();
            let regs3: Vec<QubitOrBit> = (256..512u64).map(|i| QubitOrBit::Bit(BitId(3001 + i - 256))).collect();
            let mut rng2 = Rng::new(2026);
            for _ in 0..(autopsy_pass * 64) {
                let _ = rng2.below(250);
                let _ = rng2.below(250);
            }
            let mut lams = Vec::with_capacity(64);
            let mut dxps = Vec::with_capacity(64);
            let mut exp_xy = Vec::with_capacity(64);
            for k in 0..64 {
                let k1 = to_u(&(rng2.below(250) + N::from(1u64)));
                let k2 = to_u(&(rng2.below(250) + N::from(1u64)));
                let t = curve.mul(curve.gx, curve.gy, k1);
                let o = curve.mul(curve.gx, curve.gy, k2);
                let e = curve.add(t.0, t.1, o.0, o.1);
                sim.set_register(&regs0, t.0, k);
                sim.set_register(&regs1, t.1, k);
                sim.set_register(&regs2, o.0, k);
                sim.set_register(&regs3, o.1, k);
                let x1 = from_u(t.0); let y1 = from_u(t.1); let x2 = from_u(o.0); let y2 = from_u(o.1); let x3 = from_u(e.0);
                let dx = if x1 >= x2 { x1 - x2 } else { pp - (x2 - x1) };
                let dy = if y1 >= y2 { y1 - y2 } else { pp - (y2 - y1) };
                let lam = dy.mul_mod(dx.inv_mod(pp).unwrap(), pp);
                let dxp = if x3 >= x2 { x3 - x2 } else { pp - (x2 - x3) };
                lams.push(lam); dxps.push(dxp); exp_xy.push(e);
            }
            let shared = Rc::new(RefCell::new((sim, crate::sim::SimExecState::new())));
            let cb = shared.clone();
            let mut b = B::new();
            b.op_sink = Some(Box::new(move |op| {
                let mut g = cb.borrow_mut();
                let (ref mut sim, ref mut st) = *g;
                let max_q = [op.q_target, op.q_control1, op.q_control2].iter().filter(|&&q| q != NO_QUBIT).map(|q| q.0 as usize).max();
                let max_b = [op.c_target, op.c_condition].iter().filter(|&&c| c != NO_BIT).map(|c| c.0 as usize).max();
                if let Some(mq) = max_q { if mq >= sim.qubits.len() { sim.qubits.resize(mq + 64, 0); sim.num_qubits = sim.qubits.len(); } }
                if let Some(mb) = max_b { if mb >= sim.bits.len() { sim.bits.resize(mb + 65536, 0); sim.num_bits = sim.bits.len(); } }
                sim.apply_chunk(st, std::iter::once(op));
            }));
            let x = b.alloc_n(256); let y = b.alloc_n(256);
            let ox: Vec<BitId> = (0..256).map(|i| BitId(2001 + i as u64)).collect();
            let oy: Vec<BitId> = (0..256).map(|i| BitId(3001 + i as u64)).collect();
            let p_pad_len = if cap < 680 { 2usize } else { 3usize };
            cl_op(&mut b, &x, &ox, true, &y);
            cl_op(&mut b, &y, &oy, true, &x);
            let zero_refl = use_zero_refl(cap);
            let refl_x_opt = if zero_refl { None } else { Some(b.alloc()) };
            let sign_lane = b.alloc(); let m_bit = b.alloc();
            let refl_w = refl_x_opt.unwrap_or(sign_lane);
            b.cx(x[255], refl_w);
            ctrl_neg_nm(&mut b, &x, Some(refl_w), &y);
            { let p_pad = b.alloc_n(p_pad_len); let mut p_reg = y.clone(); p_reg.extend_from_slice(&p_pad); f_self_dual_pl_ex(&mut b, &x, &p_reg, sign_lane, m_bit, &pl_sched, zero_refl); b.free_n(&p_pad); }
            if let Some(refl_x) = refl_x_opt {
                ctrl_neg_nm(&mut b, &y, Some(m_bit), &x);
                ctrl_neg_nm(&mut b, &y, Some(refl_x), &x);
            } else {
                ctrl_neg_nm(&mut b, &y, Some(m_bit), &x);
            }
            b.flush_dependency();
            {
                let g = shared.borrow(); let sim = &g.0;
                let mut bad1 = Vec::new();
                for k in 0..64 {
                    let gx = from_u(sim.get_register(&regs0, k)); let gy = from_u(sim.get_register(&regs1, k));
                    if gx != cases[k].inv_xr || gy != lams[k] { bad1.push((k, gx == cases[k].inv_xr, gy == lams[k])); }
                }
                eprintln!("  [EC AFTER T1] phase={:#x} bad1={:?}", sim.phase, bad1);
            }
            f_self_dual_inv_256(&mut b, &x, sign_lane, m_bit, &inv_sched, &y, true);
            ctrl_neg_nm(&mut b, &x, Some(refl_w), &y);
            b.cx(x[255], refl_w);
            b.flush_dependency();
            {
                let g = shared.borrow(); let sim = &g.0;
                let r_bits = refl_x_opt.map_or(0, |r| sim.qubits[r.0 as usize]);
                eprintln!("  [EC AFTER T2] phase={:#x} sy={:#x} mb={:#x} refl={:#x}", sim.phase, sim.qubits[sign_lane.0 as usize], sim.qubits[m_bit.0 as usize], r_bits);
            }
            { let d_sq = b.alloc(); sq_horner_signed(&mut b, &x, &y, d_sq); b.free(d_sq); }
            for _ in 0..3 { cl_op(&mut b, &x, &ox, true, &y); }
            b.cx(x[255], refl_w);
            ctrl_neg_nm(&mut b, &x, Some(refl_w), &y);
            f_self_dual_inv_256(&mut b, &x, sign_lane, m_bit, &inv_sched, &y, false);
            b.flush_dependency();
            {
                let g = shared.borrow(); let sim = &g.0;
                let mut bad3 = Vec::new();
                for k in 0..64 {
                    let gx = from_u(sim.get_register(&regs0, k));
                    if gx != cases[k].inv_xrp { bad3.push(k); }
                }
                eprintln!("  [EC AFTER T3] phase={:#x} bad3={:?}", sim.phase, bad3);
            }
            if let Some(refl_x) = refl_x_opt {
                ctrl_neg_nm(&mut b, &y, Some(m_bit), &x);
                ctrl_neg_nm(&mut b, &y, Some(refl_x), &x);
            } else {
                ctrl_neg_nm(&mut b, &y, Some(m_bit), &x);
            }
            { let p_pad = b.alloc_n(p_pad_len); let mut p_reg = y.clone(); p_reg.extend_from_slice(&p_pad); f_self_dual_pl_inv_ex(&mut b, &x, &p_reg, sign_lane, m_bit, &pl_sched, zero_refl); b.free_n(&p_pad); }
            b.flush_dependency();
            {
                let g = shared.borrow(); let sim = &g.0;
                let mut bad4 = Vec::new();
                for k in 0..64 {
                    let gx = from_u(sim.get_register(&regs0, k)); let gy = from_u(sim.get_register(&regs1, k));
                    if gx != cases[k].xrp || gy != cases[k].dyp_r { bad4.push((k, gx == cases[k].xrp, gy == cases[k].dyp_r)); }
                }
                eprintln!("  [EC AFTER T4] phase={:#x} bad4={:?}", sim.phase, bad4);
            }
            let _ = (dxps, exp_xy);
            return;
        }
        if std::env::var("LEHMER_AUTOPSY_COLS").is_ok() {
            let target = env_usize("LEHMER_AUTOPSY_SHOT", 5);
            let mode = env_usize("LEHMER_AUTOPSY_MODE", 0);
            let p_len = if cap < 680 { 258usize } else { 259usize };
            let mut h = sha3::Shake256::default();
            h.update(b"lehmer-autopsy-cols");
            let xof: &'static mut _ = Box::leak(Box::new(h.finalize_xof()));
            let mut sim = crate::sim::Simulator::new(cap.max(800) + 64, 131_072, xof);
            let r_q: Vec<QubitOrBit> = (0..256u64).map(|i| QubitOrBit::Qubit(QubitId(i))).collect();
            let p_q: Vec<QubitOrBit> = (256..512u64).map(|i| QubitOrBit::Qubit(QubitId(i))).collect();
            let c = &cases[target];
            if mode == 0 {
                sim.set_register(&r_q, to_u(&c.xr), target);
                sim.set_register(&p_q, to_u(&c.dy_r), target);
            } else if mode == 4 {
                sim.set_register(&r_q, to_u(&c.xrp), target);
                sim.set_register(&p_q, to_u(&c.dyp_r), target);
            } else if mode == 2 {
                sim.set_register(&r_q, to_u(&c.xrp), target);
                sim.set_register(&p_q, to_u(&c.lam), target);
            } else {
                sim.set_register(&r_q, to_u(&c.inv_xr), target);
                sim.set_register(&p_q, to_u(&c.lam_t1), target);
            }
            let shared = Rc::new(RefCell::new((sim, crate::sim::SimExecState::new())));
            let cb = shared.clone();
            let mut b = B::new();
            b.op_sink = Some(Box::new(move |op| {
                let mut g = cb.borrow_mut();
                let (ref mut sim, ref mut st) = *g;
                let max_q = [op.q_target, op.q_control1, op.q_control2].iter().filter(|&&q| q != NO_QUBIT).map(|q| q.0 as usize).max();
                let max_b = [op.c_target, op.c_condition].iter().filter(|&&c| c != NO_BIT).map(|c| c.0 as usize).max();
                if let Some(mq) = max_q { if mq >= sim.qubits.len() { sim.qubits.resize(mq + 64, 0); sim.num_qubits = sim.qubits.len(); } }
                if let Some(mb) = max_b { if mb >= sim.bits.len() { sim.bits.resize(mb + 65536, 0); sim.num_bits = sim.bits.len(); } }
                sim.apply_chunk(st, std::iter::once(op));
            }));
            let ring = b.alloc_n(256);
            let y_reg = b.alloc_n(256);
            let p_pad = if mode == 0 || mode == 4 { b.alloc_n(p_len - 256) } else { vec![] };
            let mut p_reg = y_reg.clone();
            p_reg.extend_from_slice(&p_pad);
            let zero_refl = use_zero_refl(cap);
            let sign_lane = b.alloc();
            let m_bit = b.alloc();
            let _refl = if zero_refl { None } else { Some(b.alloc()) };
            if mode == 1 {
                let mut g = shared.borrow_mut();
                let rf = if zero_refl { c.refl1 } else { 0 };
                g.0.qubits[sign_lane.0 as usize] |= (c.sy1 ^ rf) << target;
                g.0.qubits[m_bit.0 as usize] |= (c.mb1 ^ rf) << target;
            } else if zero_refl && mode == 0 {
                let mut g = shared.borrow_mut();
                g.0.qubits[sign_lane.0 as usize] |= c.refl1 << target;
            } else if zero_refl && (mode == 2 || mode == 4) {
                let mut g = shared.borrow_mut();
                g.0.qubits[sign_lane.0 as usize] |= c.refl4 << target;
            }
            b.allow_rec_free = true;
            let (ew_r, ew_t) = euclid_walk(if mode == 0 { c.xr } else if mode == 4 || mode == 2 { c.xrp } else { c.inv_xr }, pp);
            let check_col = |tag: &str, t_cur: usize, q_reg: &[QubitId], b: &mut B, check_euclid: bool| {
                b.flush_dependency();
                let g = shared.borrow();
                let sim = &g.0;
                let ph = (sim.phase >> target) & 1;
                let mut ok_str = String::new();
                if check_euclid && t_cur > 0 {
                    let mut jj = 0;
                    let lim = N::from(1u64) << t_cur;
                    while jj + 1 < ew_t.len() && ew_t[jj + 1] < lim { jj += 1; }
                    let mut got_r = N::ZERO;
                    for k in 0..(256 - t_cur) { if ((sim.qubits[ring[k].0 as usize] >> target) & 1) == 1 { got_r |= N::from(1u64) << k; } }
                    let mut got_y = N::ZERO;
                    for k in 0..t_cur { if ((sim.qubits[ring[255 - k].0 as usize] >> target) & 1) == 1 { got_y |= N::from(1u64) << k; } }
                    let mut got_q = N::ZERO;
                    for k in 0..t_cur { if ((sim.qubits[q_reg[k].0 as usize] >> target) & 1) == 1 { got_q |= N::from(1u64) << k; } }
                    let r_ok = got_r == ew_r[jj];
                    let y_ok = got_y == ew_t[jj - 1];
                    let q_ok = got_q == ew_t[jj];
                    if !r_ok || !y_ok || !q_ok || ph != 0 {
                        ok_str = format!(" *** MISMATCH r_ok={r_ok} y_ok={y_ok} q_ok={q_ok} ph={ph} (jj={jj}) ***");
                    }
                } else if ph != 0 {
                    ok_str = format!(" *** PHASE={ph} ***");
                }
                if !ok_str.is_empty() || t_cur >= 118 || tag.contains("SW") {
                    eprintln!("  [{tag}] t={t_cur} peak={} ph={ph}{ok_str}", b.peak);
                }
            };
            if mode == 0 || mode == 4 {
                let tie_cut = pl_tie_cut(cap);
                let k_cut = pl_sched.iter().take_while(|cs| cs.ti <= tie_cut).count();
                let mut ep_fwd = if zero_refl && k_cut > 0 { Some(b.alloc()) } else { None };
                let mut q_reg: Vec<QubitId> = Vec::with_capacity(128);
                for (idx, cs) in pl_sched.iter().enumerate() {
                    let grow = cs.ti - q_reg.len();
                    q_reg.extend(b.alloc_n(grow));
                    if idx == 0 { b.x(q_reg[0]); }
                    let tm = if !zero_refl {
                        TieMode::ExactFromParity
                    } else if idx < k_cut {
                        TieMode::ExactFromLane(ep_fwd.unwrap())
                    } else {
                        TieMode::Zero
                    };
                    h_col_pl_mode(&mut b, &ring, &q_reg, &p_reg, cs, sign_lane, None, tm);
                    if zero_refl && k_cut > 0 && idx + 1 == k_cut {
                        let t_cut = cs.ti;
                        let ep = ep_fwd.take().unwrap();
                        let c0 = b.alloc(); let h = b.alloc();
                        let y_cut: Vec<QubitId> = (0..t_cut).map(|k| ring[255 - k]).collect();
                        let p_lp = b.alloc_n(extra_pool(&b, cap, 5 * t_cut + 38, 32).max(1));
                        b.begin(); low_euclid_parity_probe(&mut b, &q_reg[..t_cut], &y_cut, ep, c0, h, &p_lp, &p_reg); let lp_rec = b.end();
                        b.play(&lp_rec, true);
                        b.free_n(&p_lp); b.free(h); b.free(c0); b.free(ep);
                    }
                    check_col(&format!("FWD {}-{}", cs.tprev, cs.ti), cs.ti, &q_reg, &mut b, true);
                }
                let last = pl_sched.last().unwrap();
                let (sw_q0, sw_emax) = switch_pl_params(cap);
                {
                    let mut jm = 0; while jm + 1 < ew_t.len() && ew_t[jm + 1] < (N::from(1u64) << 128) { jm += 1; }
                    let rjm1 = ew_r[jm - 1]; let rj = ew_r[jm]; let tj = ew_t[jm]; let tjm1 = ew_t[jm - 1];
                    let delta = rjm1 >= (N::from(1u64) << 128);
                    let qsw = rjm1 / rj;
                    let clz_t = 128usize.saturating_sub(tj.bit_len());
                    let clz_r = 128usize.saturating_sub(rj.bit_len());
                    let v2_rjm1 = rjm1.trailing_zeros();
                    eprintln!("  [MIDPOINT shot={target}] delta={delta} clz_t={clz_t} clz_r={clz_r} qsw_bl={} v2(r_jm1)={v2_rjm1} v2(t_jm1)={} sw_q0={sw_q0} sw_emax={sw_emax}", qsw.bit_len(), tjm1.trailing_zeros());
                }
                let b_sw_reuse = if cap < 680 { Some(m_bit) } else { None };
                switch_midpoint_pl_ex(&mut b, &ring, &q_reg, &p_reg, sign_lane, None, None, b_sw_reuse, sw_q0, sw_emax, last.tail);
                check_col("AFTER_SWITCH", 128, &q_reg, &mut b, false);
                let (ew_r2, ew_t2) = euclid_walk(if mode == 4 { c.inv_xrp } else { c.inv_xr }, pp);
                let check_inv_col = |tag: &str, t_cur: usize, q_reg: &[QubitId], b: &mut B| {
                    b.flush_dependency();
                    let g = shared.borrow();
                    let sim = &g.0;
                    let ph = (sim.phase >> target) & 1;
                    let mut ok_str = String::new();
                    if t_cur > 0 {
                        let mut jj = 0;
                        let lim = N::from(1u64) << t_cur;
                        while jj + 1 < ew_t2.len() && ew_t2[jj + 1] < lim { jj += 1; }
                        let mut got_r = N::ZERO;
                        for k in 0..(256 - t_cur) { if ((sim.qubits[ring[k].0 as usize] >> target) & 1) == 1 { got_r |= N::from(1u64) << k; } }
                        let mut got_y = N::ZERO;
                        for k in 0..t_cur { if ((sim.qubits[ring[255 - k].0 as usize] >> target) & 1) == 1 { got_y |= N::from(1u64) << k; } }
                        let mut got_q = N::ZERO;
                        for k in 0..t_cur { if ((sim.qubits[q_reg[k].0 as usize] >> target) & 1) == 1 { got_q |= N::from(1u64) << k; } }
                        let r_ok = got_r == ew_r2[jj];
                        let y_ok = got_y == ew_t2[jj - 1];
                        let q_ok = got_q == ew_t2[jj];
                        if !r_ok || !y_ok || !q_ok || ph != 0 {
                            ok_str = format!(" *** INV_MISMATCH r_ok={r_ok} y_ok={y_ok} q_ok={q_ok} ph={ph} (jj={jj}) ***");
                        }
                    }
                    let anc_nz: Vec<usize> = (515..sim.qubits.len()).filter(|&q| !q_reg.iter().any(|qr| qr.0 as usize == q) && ((sim.qubits[q] >> target) & 1) != 0).collect();
                    if !ok_str.is_empty() || !anc_nz.is_empty() || t_cur >= 118 {
                        eprintln!("  [{tag}] t={t_cur} peak={} ph={ph} anc_nz={anc_nz:?}{ok_str}", b.peak);
                    }
                };
                check_inv_col("BEFORE_INV", 128, &q_reg, &mut b);
                {
                    let lim127 = N::from(1u64) << 127;
                    let lim128 = N::from(1u64) << 128;
                    let mut j127 = 0; while j127 + 1 < ew_t2.len() && ew_t2[j127 + 1] < lim127 { j127 += 1; }
                    let mut j128 = 0; while j128 + 1 < ew_t2.len() && ew_t2[j128 + 1] < lim128 { j128 += 1; }
                    let q0_127 = if j128 > j127 { ew_r2[j127 - 1] / ew_r2[j127] } else { N::ZERO };
                    eprintln!("  [INV127 shot={target}] j127={j127} j128={j128} steps={} q0_bl={} v2(r_j128)={} v2(t_j128)={} v2(r_j127)={}", j128 - j127, q0_127.bit_len(), ew_r2[j128].trailing_zeros(), ew_t2[j128].trailing_zeros(), ew_r2[j127].trailing_zeros());
                }
                let tie_cut = pl_tie_cut(cap);
                let k_cut = pl_sched.iter().take_while(|cs| cs.ti <= tie_cut).count();
                let mut exact_par_opt: Option<QubitId> = None;
                for (idx, cs) in pl_sched.iter().enumerate().rev() {
                    if k_cut > 0 && idx + 1 == k_cut {
                        let t_cut = cs.ti;
                        let ep = b.alloc(); let c0 = b.alloc(); let h = b.alloc();
                        let y_cut: Vec<QubitId> = (0..t_cut).map(|k| ring[255 - k]).collect();
                        let p_lp = b.alloc_n(extra_pool(&b, cap, 5 * t_cut + 38, 32).max(1));
                        low_euclid_parity_probe(&mut b, &q_reg[..t_cut], &y_cut, ep, c0, h, &p_lp, &p_reg);
                        b.free_n(&p_lp); b.free(h); b.free(c0);
                        exact_par_opt = Some(ep);
                    }
                    let tm = if idx < k_cut { TieMode::ExactFromLane(exact_par_opt.unwrap()) } else { TieMode::Zero };
                    b.begin();
                    h_col_pl_mode(&mut b, &ring, &q_reg, &p_reg, cs, m_bit, Some(sign_lane), tm);
                    let rec = b.end();
                    b.play(&rec, true);
                    if idx == 0 { b.x(q_reg[0]); }
                    let grow = cs.ti - cs.tprev;
                    let new_len = q_reg.len() - grow;
                    let freed = q_reg.split_off(new_len);
                    b.free_n(&freed);
                    check_inv_col(&format!("INV {}-{}", cs.ti, cs.tprev), cs.tprev, &q_reg, &mut b);
                }
                if let Some(ep) = exact_par_opt { b.free(ep); }
                b.cx(sign_lane, m_bit);
            } else {
                let mut q_reg: Vec<QubitId> = Vec::with_capacity(128);
                for (idx, cs) in inv_sched.iter().enumerate() {
                    let grow = cs.ti - q_reg.len();
                    q_reg.extend(b.alloc_n(grow));
                    if idx == 0 { b.x(q_reg[0]); }
                    h_col_256(&mut b, &ring, &q_reg, cs, sign_lane, &y_reg);
                    check_col(&format!("T2_FWD {}-{}", cs.tprev, cs.ti), cs.ti, &q_reg, &mut b, true);
                }
                let last = inv_sched.last().unwrap();
                let (sw_q0, sw_emax) = switch_inv_params(cap);
                b.begin();
                switch_midpoint_256(&mut b, &ring, &q_reg, sw_q0, sw_emax, last.tail, sign_lane, m_bit, &y_reg);
                let sw_rec = b.end();
                b.play(&sw_rec, mode != 2);
                check_col("T2_AFTER_SWITCH", 128, &q_reg, &mut b, false);
                let (ew_r2, ew_t2) = euclid_walk(if mode == 2 { c.inv_xrp } else { c.xr }, pp);
                let check_t2_inv = |tag: &str, t_cur: usize, q_reg: &[QubitId], b: &mut B| {
                    b.flush_dependency();
                    let g = shared.borrow();
                    let sim = &g.0;
                    let ph = (sim.phase >> target) & 1;
                    let mut ok_str = String::new();
                    if t_cur > 0 {
                        let mut jj = 0;
                        let lim = N::from(1u64) << t_cur;
                        while jj + 1 < ew_t2.len() && ew_t2[jj + 1] < lim { jj += 1; }
                        let mut got_r = N::ZERO;
                        for k in 0..(256 - t_cur) { if ((sim.qubits[ring[k].0 as usize] >> target) & 1) == 1 { got_r |= N::from(1u64) << k; } }
                        let mut got_y = N::ZERO;
                        for k in 0..t_cur { if ((sim.qubits[ring[255 - k].0 as usize] >> target) & 1) == 1 { got_y |= N::from(1u64) << k; } }
                        let mut got_q = N::ZERO;
                        for k in 0..t_cur { if ((sim.qubits[q_reg[k].0 as usize] >> target) & 1) == 1 { got_q |= N::from(1u64) << k; } }
                        let r_ok = got_r == ew_r2[jj];
                        let y_ok = got_y == ew_t2[jj - 1];
                        let q_ok = got_q == ew_t2[jj];
                        if !r_ok || !y_ok || !q_ok || ph != 0 {
                            ok_str = format!(" *** T2_INV_MISMATCH r_ok={r_ok} y_ok={y_ok} q_ok={q_ok} ph={ph} (jj={jj}) ***");
                        }
                    }
                    let anc_nz: Vec<usize> = (515..sim.qubits.len()).filter(|&q| !q_reg.iter().any(|qr| qr.0 as usize == q) && ((sim.qubits[q] >> target) & 1) != 0).collect();
                    if !ok_str.is_empty() || !anc_nz.is_empty() || t_cur >= 118 {
                        eprintln!("  [{tag}] t={t_cur} peak={} ph={ph} anc_nz={anc_nz:?}{ok_str}", b.peak);
                    }
                };
                check_t2_inv("T2_BEFORE_INV", 128, &q_reg, &mut b);
                for (idx, cs) in inv_sched.iter().enumerate().rev() {
                    b.begin();
                    h_col_256(&mut b, &ring, &q_reg, cs, sign_lane, &y_reg);
                    let rec = b.end();
                    b.play(&rec, true);
                    if idx == 0 { b.x(q_reg[0]); }
                    let grow = cs.ti - cs.tprev;
                    let new_len = q_reg.len() - grow;
                    let freed = q_reg.split_off(new_len);
                    b.free_n(&freed);
                    check_t2_inv(&format!("T2_INV {}-{}", cs.ti, cs.tprev), cs.tprev, &q_reg, &mut b);
                }
            }
            b.flush_dependency();
            b.op_sink = None;
            return;
        }
        run_stage("T1_PL", 0);
        run_stage("T2_INV", 1);
        run_stage("T3_INV", 2);
        run_stage("T4_PL_INV", 3);
    }

    /// Independent INV census. Each column is recorded with its actual
    /// resident denominator and stage_words setting. The return traversal
    /// reuses the same allocation, in reverse order.
    #[test]
    #[ignore]
    fn staged_inv_census() {
        assert!(staged_v4());
        for cap in std::env::var("SWEEP_CAPS").unwrap_or_else(|_| "795,780,775,764,740,720".into())
            .split(',').map(|s| s.parse::<usize>().unwrap()) {
            set_lehmer_outer_q_cap(cap);
            set_lehmer_q_cap(cap);
            let sched = inv_sched_for_cap(cap);
            let mut b = B::new();
            b.count_only = true;
            let x = b.alloc_n(256);
            let y = b.alloc_n(256);
            let sign = b.alloc();
            let mid = if (750..=780).contains(&cap) { None } else {
                b.alloc();
                Some(b.alloc())
            };
            let base = b.live;
            b.stage_words = true;
            b.allow_rec_free = true;
            let mut q = Vec::new();
            let mut cols = Vec::new();
            b.begin();
            for cs in &sched {
                let grow = cs.ti - q.len();
                q.extend(b.alloc_n(grow));
                if cols.is_empty() { b.x(q[0]); }
                b.peak = b.live;
                b.begin();
                h_col_256(&mut b, &x, &q, cs, sign, &y);
                let rec = b.end();
                assert_eq!(b.live as usize, base as usize + cs.ti);
                assert!(b.peak <= cap as u64);
                eprintln!("INV_COL cap={cap} ti={} step={} live={} peak={} tape={}", cs.ti, cs.b_step, b.live, b.peak, rec.len());
                b.play(&rec, false);
                cols.push((grow, rec));
            }
            b.peak = b.live;
            let (q0, e) = switch_inv_params(cap);
            switch_midpoint_256(&mut b, &x, &q, q0, e, sched.last().unwrap().tail, sign, mid, &y);
            eprintln!("INV_COL MID cap={cap} live={} peak={}", b.live, b.peak);
            for (grow, rec) in cols.into_iter().rev() {
                b.play(&rec, true);
                if grow == q.len() { b.x(q[0]); }
                b.free_n(&q.split_off(q.len() - grow));
            }
            b.stage_words = false;
            let pair = b.play_staged_pair(false);
            let fwd = b.tof;
            b.undo_staged_pair(pair);
            b.flush_dependency();
            assert_eq!(b.live, base);
            assert_eq!(b.width(), cap as u64);
            eprintln!("INV_COL TOTAL cap={cap} cols={} forward={fwd} reverse={} four_expected={}",
                sched.len(), b.tof - fwd, 2*b.tof - b.map_conditional_tof);
        }
    }

    /// Manual sweep, one independent DP per cap. Parallelize schedule search
    /// only. Serialize emission so only one full inversion tape is resident.
    #[test]
    #[ignore]
    fn staged_product_sweep() {
        let caps = std::env::var("SWEEP_CAPS")
            .unwrap_or_else(|_| "800,820,838,840,850,860,880,900,950,960,1000,1040".into());
        let caps: Vec<usize> = caps.split(',').map(|s| s.trim().parse().unwrap()).collect();
        let emit = std::sync::Mutex::new(());
        let jobs = env_usize("SWEEP_JOBS", 4).clamp(1, 12);
        std::thread::scope(|scope| {
            for worker in 0..jobs {
                let lock = &emit;
                let caps = &caps;
                scope.spawn(move || {
                    for &cap in caps.iter().skip(worker).step_by(jobs) {
                        set_lehmer_outer_q_cap(cap);
                        set_lehmer_q_cap(cap);
                        assert!(staged_products(cap), "set LEHMER_3REG=staged");
                        assert_eq!(lehmer_w0_max(), 26);
                        let inv = inv_sched_for_cap(cap);
                        let _guard = lock.lock().unwrap();
                        let mut b = B::new();
                        b.count_only = true;
                        point_add_lehmer_pair(&mut b, &[], &inv);
                        b.flush_dependency();
                        assert!(b.width() <= cap as u64 && b.peak as usize <= cap);
                        assert_eq!(b.live, 512);
                        let est = b.tof as f64 - 0.5 * b.map_conditional_tof as f64;
                        let blocks: Vec<_> = inv.iter().map(|c| c.b_step).collect();
                        eprintln!("STAGED cap={cap} peak={} emitted={} conditional={} est={est} qt={:.0} blocks={blocks:?}",
                            b.peak, b.tof, b.map_conditional_tof, est * b.width() as f64);
                    }
                });
            }
        });
    }

    #[test]
    fn dp_pareto_sweep_above720() {
        let caps: Vec<usize> = std::env::var("SWEEP_CAPS")
            .ok()
            .map(|s| s.split(',').filter_map(|x| x.trim().parse().ok()).collect())
            .unwrap_or_else(|| vec![720, 722, 724, 728, 735, 742, 750, 758, 764, 770, 780, 800]);
        eprintln!("| Cap | PeakQ | PL_cols | INV_cols | Total_T (pre-post) | PL_Bs | INV_Bs |");
        eprintln!("|---:|---:|---:|---:|---:|:---|:---|");
        for cap in caps {
            set_lehmer_q_cap(cap);
            let pl = if use_3reg_mode(cap) { Vec::new() } else { pl_sched_for_cap(cap) };
            let inv = inv_sched_for_cap(cap);
            set_lehmer_q_cap(cap);
            let mut b = B::new();
            b.count_only = true;
            let _ = point_add_lehmer_pair(&mut b, &pl, &inv);
            b.flush_dependency();
            let pl_bs: String = pl.iter().map(|c| c.b_step.to_string()).collect::<Vec<_>>().join(",");
            let inv_bs: String = inv.iter().map(|c| c.b_step.to_string()).collect::<Vec<_>>().join(",");
            eprintln!(
                "| {} | {} | {} | {} | {} | {} | {} |",
                cap, b.peak, pl.len(), inv.len(), b.tof, pl_bs, inv_bs
            );
        }
    }

    #[test]
    fn dp_opt_q720() {
        let m_lim_for = |b: usize| -> usize {
            match b { 1 => 1, 2 => 3, 3 => 4, 4 => 6, 5 => 7, 6 => 9, 7 => 10, _ => 12 }
        };
        let w_cands = |b: usize| -> &'static [usize] {
            match b {
                1 => &[16],
                2 => &[22, 21, 20],
                3 => &[25, 24, 23],
                4 => &[27, 26, 25],
                5 => &[28, 27, 26],
                6 => &[29, 28, 27],
                7 => &[30, 29, 28],
                _ => &[30],
            }
        };
        let q0_pl = |t: usize| -> usize {
            if t < 110 { 22 } else if t < 114 { 21 } else if t < 118 { 20 } else if t < 123 { 19 } else { 18 }
        };
        let q0_inv = |t: usize| -> usize {
            if t < 108 { 22 } else if t < 114 { 21 } else if t < 118 { 20 } else { 19 }
        };

        // 1. DP for PL (strict peak <= 720, including +1 Q for exact_par when ti <= 20!)
        let mut dp_pl = vec![u64::MAX / 4; 129];
        let mut par_pl: Vec<Option<ColSpec>> = vec![None; 129];
        dp_pl[0] = 0;
        for t in 0..128 {
            if dp_pl[t] >= u64::MAX / 8 { continue; }
            for b_step in 1..=7 {
                let ti = t + b_step;
                if ti > 128 { continue; }
                let q0 = q0_pl(t);
                let m_lim = m_lim_for(b_step);
                for &w in w_cands(b_step) {
                    let cs = ColSpec { tprev: t, ti, b_step, w, q0_bits: q0, m_lim, emax: 22, tail: 31 };
                    let mut b = B::new();
                    b.allow_rec_free = true;
                    let ring = b.alloc_n(256);
                    let p_reg = b.alloc_n(259);
                    let q_reg = b.alloc_n(ti);
                    let _refl = b.alloc();
                    let sl = b.alloc();
                    let _mb = b.alloc();
                    // Account for +1 Q exact_par when ti <= 20!
                    let _ep = if ti <= 20 { Some(b.alloc()) } else { None };
                    b.peak = b.live;
                    let t0 = b.tof;
                    h_col_pl_mode(&mut b, &ring, &q_reg, &p_reg, &cs, sl, None, TieMode::ExactFromParity);
                    let cost = b.tof - t0;
                    if b.peak <= 720 {
                        // Prefer smallest cost (break ties by higher w since we iterate high w -> low w? Actually try all fitting w!)
                        if dp_pl[t] + cost < dp_pl[ti] {
                            dp_pl[ti] = dp_pl[t] + cost;
                            par_pl[ti] = Some(cs);
                        }
                    }
                }
            }
        }
        let mut sched_pl = Vec::new();
        let mut cur = 128;
        while cur > 0 {
            let cs = par_pl[cur].unwrap();
            sched_pl.push(cs);
            cur = cs.tprev;
        }
        sched_pl.reverse();
        eprintln!("=== OPT PL SCHED ({} cols, 1-half fwd = {} T, 2-half est = {} T) ===", sched_pl.len(), dp_pl[128], 2 * dp_pl[128]);
        for cs in &sched_pl {
            eprintln!("  PL  t={:3}->{:3} B={} w={:2} q0={:2} m={}", cs.tprev, cs.ti, cs.b_step, cs.w, cs.q0_bits, cs.m_lim);
        }

        // 2. DP for INV (strict peak <= 720)
        let mut dp_inv = vec![u64::MAX / 4; 129];
        let mut par_inv: Vec<Option<ColSpec>> = vec![None; 129];
        dp_inv[0] = 0;
        for t in 0..128 {
            if dp_inv[t] >= u64::MAX / 8 { continue; }
            for b_step in 1..=7 {
                let ti = t + b_step;
                if ti > 128 { continue; }
                let q0 = q0_inv(t);
                let m_lim = m_lim_for(b_step);
                for &w in w_cands(b_step) {
                    let cs = ColSpec { tprev: t, ti, b_step, w, q0_bits: q0, m_lim, emax: 22, tail: 31 };
                    let mut b = B::new();
                    b.allow_rec_free = true;
                    let ring = b.alloc_n(256);
                    let y_dirty = b.alloc_n(256);
                    let q_reg = b.alloc_n(ti);
                    let _refl = b.alloc();
                    let sl = b.alloc();
                    let _mb = b.alloc();
                    b.peak = b.live;
                    let t0 = b.tof;
                    h_col_256(&mut b, &ring, &q_reg, &cs, sl, &y_dirty);
                    let cost = b.tof - t0;
                    if b.peak <= 720 {
                        if dp_inv[t] + cost < dp_inv[ti] {
                            dp_inv[ti] = dp_inv[t] + cost;
                            par_inv[ti] = Some(cs);
                        }
                    }
                }
            }
        }
        let mut sched_inv = Vec::new();
        let mut cur = 128;
        while cur > 0 {
            let cs = par_inv[cur].unwrap();
            sched_inv.push(cs);
            cur = cs.tprev;
        }
        sched_inv.reverse();
        eprintln!("=== OPT INV SCHED ({} cols, 1-half = {} T, 2-half = {} T) ===", sched_inv.len(), dp_inv[128], 2 * dp_inv[128]);
        for cs in &sched_inv {
            eprintln!("  INV t={:3}->{:3} B={} w={:2} q0={:2} m={}", cs.tprev, cs.ti, cs.b_step, cs.w, cs.q0_bits, cs.m_lim);
        }
        let total_est = 4 * dp_pl[128] + 4 * dp_inv[128] + 2 * 303_000 + 2 * 237_000 + 2 * 160_000 + 80_000;
        eprintln!("=== EST TOTAL 4-TRAVERSAL PRE-POSTPASS = {} T ===", total_est);
    }

    #[test]
    fn test_pack_pl_256_roundtrip() {
        use sha3::digest::{ExtendableOutput, Update};
        let pp = p();
        let half = pp >> 1;
        let mut rng = Rng::new(7777);
        let mut cases = Vec::with_capacity(64);
        for _ in 0..64 {
            let x = (rng.below(255) % half) + N::from(1u64);
            let dy = rng.below(256) % pp;
            let (r, t) = euclid_walk(x, pp);
            let mut jm = 0;
            while jm + 1 < t.len() && t[jm + 1] < (N::from(1u64) << 128) { jm += 1; }
            let mut d = dy;
            let mut l_val: i128 = 0;
            let mut l_mag = N::ZERO;
            let mut l_neg = false;
            for k in 1..jm {
                let q = d / r[k];
                d %= r[k];
                let step_neg = ((k - 1) & 1) == 1;
                let term = q * t[k];
                if step_neg == l_neg {
                    l_mag += term;
                } else if l_mag >= term {
                    l_mag -= term;
                } else {
                    l_mag = term - l_mag;
                    l_neg = step_neg;
                }
                if l_mag.is_zero() { l_neg = false; }
                let _ = &mut l_val;
            }
            // Only keep cases with clz(t[jm]) <= 9 (matching lzt_max = 9)
            cases.push((r[jm], t[jm], t[jm - 1], d, l_mag));
        }
        let mut b = B::new();
        b.allow_rec_free = true;
        let p257 = b.alloc_n(257);
        let div_q = b.alloc_n(128);
        let r_d = b.alloc_n(128);
        let y_d = b.alloc_n(128);
        let c0 = b.alloc();
        let h = b.alloc();
        let mut dirty_m = Vec::with_capacity(256);
        dirty_m.extend_from_slice(&r_d);
        dirty_m.extend_from_slice(&y_d);
        b.begin();
        pack_pl_256_core(&mut b, &p257, &div_q, 9, None, c0, h, None, &r_d, &dirty_m);
        let pack_rec = b.end();
        b.play(&pack_rec, false);
        let mid_ops = b.ops.len();
        b.play(&pack_rec, true);
        b.flush_dependency();
        let nq = b.width() as usize;
        let mut sh = sha3::Shake256::default();
        sh.update(b"pack-pl-256-test");
        let mut xof = sh.finalize_xof();
        let mut sim = crate::sim::Simulator::new(nq, (b.bits_end() as usize).max(4096), &mut xof);
        for (k, (rj, tj, tjm1, d, l_mag)) in cases.iter().enumerate() {
            for bit in 0..128 {
                if tj.bit(bit) { sim.qubits[div_q[bit].0 as usize] |= 1u64 << k; }
                if rj.bit(bit) { sim.qubits[r_d[bit].0 as usize] |= 1u64 << k; }
                if tjm1.bit(bit) { sim.qubits[y_d[bit].0 as usize] |= 1u64 << k; }
            }
            for bit in 0..257 {
                let d_bit = d.bit(bit);
                let l_bit = if bit <= 256 { l_mag.bit(256 - bit) } else { false };
                assert!(!(d_bit && l_bit), "input overlap shot {k} bit {bit}");
                if d_bit || l_bit { sim.qubits[p257[bit].0 as usize] |= 1u64 << k; }
            }
        }
        sim.apply_iter(b.ops[..mid_ops].iter());
        let p128_mid = sim.qubits[p257[128].0 as usize];
        // Check every shot with clz(tj) <= 9 has p257[128] == 0!
        for (k, (_, tj, _, _, _)) in cases.iter().enumerate() {
            let clz = 128usize.saturating_sub(tj.bit_len());
            if clz <= 9 {
                assert_eq!((p128_mid >> k) & 1, 0, "p257[128] != 0 after pack on shot {k} (clz={clz})");
            }
        }
        sim.apply_iter(b.ops[mid_ops..].iter());
        assert_eq!(sim.phase, 0, "pack/unpack phase garbage: {:#x}", sim.phase);
        for (k, (_, tj, _, d, l_mag)) in cases.iter().enumerate() {
            let clz = 128usize.saturating_sub(tj.bit_len());
            if clz <= 9 {
                for bit in 0..257 {
                    let want = u64::from(d.bit(bit) || l_mag.bit(256 - bit));
                    let got = (sim.qubits[p257[bit].0 as usize] >> k) & 1;
                    assert_eq!(got, want, "roundtrip mismatch shot {k} bit {bit}");
                }
            }
        }
        eprintln!("=== test_pack_pl_256_roundtrip PASSED: 64/64 exact | p257[128]=0 | phase=0x0 | peak={} | pack_T={} ===", b.peak, b.tof / 2);
    }

    #[test]
    fn test_clz_slice_s0_and_pack_clz() {
        use sha3::digest::{ExtendableOutput, Update};
        let pp = p();
        let half = pp >> 1;
        let mut rng = Rng::new(8888);
        let tprev = 127usize;
        let ti = 128usize;
        let a_len = 256 - tprev;
        let mut cases = Vec::with_capacity(64);
        while cases.len() < 64 {
            let x = (rng.below(255) % half) + N::from(1u64);
            let dy = rng.below(256) % pp;
            let (r, t) = euclid_walk(x, pp);
            let mut j = 0;
            while j + 1 < t.len() && t[j + 1] < (N::from(1u64) << tprev) { j += 1; }
            if j == 0 || j + 1 >= t.len() { continue; }
            let ok = t[j + 1] < (N::from(1u64) << ti);
            let clz = tprev.saturating_sub(t[j].bit_len());
            if clz > 10 { continue; }
            let mut d = dy;
            let mut l_mag = N::ZERO;
            let mut l_neg = false;
            for k in 1..j {
                let q = d / r[k];
                d %= r[k];
                let step_neg = ((k - 1) & 1) == 1;
                let term = q * t[k];
                if step_neg == l_neg { l_mag += term; }
                else if l_mag >= term { l_mag -= term; }
                else { l_mag = term - l_mag; l_neg = step_neg; }
                if l_mag.is_zero() { l_neg = false; }
            }
            let (d_out, l_mag_out, l_neg_out) = if ok {
                let q = d / r[j];
                let dn = d % r[j];
                let step_neg = ((j - 1) & 1) == 1;
                let term = q * t[j];
                let (mut lm, mut ln) = (l_mag, l_neg);
                if step_neg == ln { lm += term; }
                else if lm >= term { lm -= term; }
                else { lm = term - lm; ln = step_neg; }
                if lm.is_zero() { ln = false; }
                (dn, lm, ln)
            } else {
                (d, l_mag, l_neg)
            };
            cases.push((r[j], t[j - 1], t[j], d, l_mag, l_neg, ((j - 1) & 1) == 1, ok, d_out, l_mag_out, l_neg_out));
        }

        set_lehmer_q_cap(654);
        let mut b = B::new();
        b.allow_rec_free = true;
        let r_reg = b.alloc_n(a_len);
        let y_base = b.alloc_n(tprev);
        let q_reg = b.alloc_n(ti);
        let p_reg = b.alloc_n(258);
        let sign_lane = b.alloc();
        let step0_ok = b.alloc();
        let c0 = b.alloc();
        let h = b.alloc();
        let _pad = b.alloc_n(646usize.saturating_sub(b.live as usize));
        // 1. Test CLZ-sliced pack_pl_256_core roundtrip (peak <= 654, lzt_max = 11!)
        let mut dirty_pk = Vec::with_capacity(256);
        dirty_pk.extend_from_slice(&r_reg);
        dirty_pk.extend_from_slice(&y_base);
        b.begin();
        pack_pl_256_core(&mut b, &p_reg[..257], &q_reg[..tprev], 11, None, c0, h, Some(q_reg[tprev]), &r_reg, &dirty_pk);
        let pk_rec = b.end();
        b.play(&pk_rec, false);
        b.flush_dependency();
        let mid_pk = b.ops.len();
        b.play(&pk_rec, true);
        b.flush_dependency();
        let after_pk = b.ops.len();
        // 2. Test 2-qubit CLZ-sliced step0_payload_advance_opt (q0_bits = 11, peak <= 654!)
        let mut dirty_l = Vec::with_capacity(258);
        dirty_l.extend_from_slice(&r_reg);
        dirty_l.extend_from_slice(&p_reg[..a_len]);
        let mut dirty_d = Vec::with_capacity(256);
        dirty_d.extend_from_slice(&y_base);
        dirty_d.extend_from_slice(&q_reg[..tprev]);
        let _lp = step0_payload_advance_opt(
            &mut b, &r_reg, &y_base, &q_reg[..tprev], &p_reg, Some(&q_reg[tprev..tprev + 1]),
            tprev, ti, 11, step0_ok, sign_lane, TieMode::ExactFromParity, c0, h, &[], &dirty_d, &dirty_l,
        );
        b.flush_dependency();
        assert!(b.peak as usize <= 654, "peak {} > 654", b.peak);
        let nq = b.width() as usize;
        let mut sh = sha3::Shake256::default();
        sh.update(b"clz-s0-test");
        let mut xof = sh.finalize_xof();
        let mut sim = crate::sim::Simulator::new(nq, (b.bits_end() as usize).max(4096), &mut xof);
        for (k, (rj, tm1, tj, d, lm, ln, sl, ok, _, _, _)) in cases.iter().enumerate() {
            for bit in 0..a_len { if rj.bit(bit) { sim.qubits[r_reg[bit].0 as usize] |= 1u64 << k; } }
            for bit in 0..tprev {
                if tm1.bit(bit) { sim.qubits[y_base[bit].0 as usize] |= 1u64 << k; }
                if tj.bit(bit) { sim.qubits[q_reg[bit].0 as usize] |= 1u64 << k; }
            }
            for bit in 0..257 {
                if d.bit(bit) || lm.bit(256 - bit) { sim.qubits[p_reg[bit].0 as usize] |= 1u64 << k; }
            }
            if *ln { sim.qubits[p_reg[257].0 as usize] |= 1u64 << k; }
            if *sl { sim.qubits[sign_lane.0 as usize] |= 1u64 << k; }
            if *ok { sim.qubits[step0_ok.0 as usize] |= 1u64 << k; }
        }
        sim.apply_iter(b.ops[..mid_pk].iter());
        let p_mid = sim.qubits[p_reg[a_len].0 as usize];
        if p_mid != 0 {
            for k in 0..8 {
                let (rj, _tm1, tj, d, lm, ..) = &cases[k];
                let clz = tprev.saturating_sub(tj.bit_len());
                let m_val = *lm + *d * *tj;
                let got_p = (p_mid >> k) & 1;
                let got_p1 = (sim.qubits[p_reg[a_len + clz].0 as usize] >> k) & 1;
                eprintln!("  shot {k}: clz={clz} tj_bl={} d_bl={} lm_bl={} M_bl={} rj_bl={} p[a_len]={got_p} p[a_len+clz]={got_p1}",
                    tj.bit_len(), d.bit_len(), lm.bit_len(), m_val.bit_len(), rj.bit_len());
            }
        }
        assert_eq!(p_mid, 0, "CLZ pack failed to zero p_reg[a_len]: {:#x}", p_mid);
        sim.apply_iter(b.ops[mid_pk..after_pk].iter());
        assert_eq!(sim.phase, 0, "CLZ pack roundtrip phase garbage: {:#x}", sim.phase);
        sim.apply_iter(b.ops[after_pk..].iter());
        assert_eq!(sim.phase, 0, "CLZ step0_s0 phase garbage: {:#x}", sim.phase);
        assert_eq!(sim.qubits[q_reg[tprev].0 as usize], 0, "l_pad0 (q_reg[127]) left dirty: {:#x}", sim.qubits[q_reg[tprev].0 as usize]);
        for (k, (_, _, _, _, _, _, _, ok, d_out, lm_out, ln_out)) in cases.iter().enumerate() {
            for bit in 0..257 {
                let want = u64::from(d_out.bit(bit) || lm_out.bit(256 - bit));
                let got = (sim.qubits[p_reg[bit].0 as usize] >> k) & 1;
                assert_eq!(got, want, "CLZ step0_s0 mismatch shot {k} (ok={ok}) bit {bit}");
            }
            assert_eq!((sim.qubits[p_reg[257].0 as usize] >> k) & 1, u64::from(*ln_out), "l_sign mismatch shot {k}");
        }
        eprintln!("=== test_clz_slice_s0_and_pack_clz PASSED: 64/64 exact | peak={} | phase=0x0 | total_T={} ===", b.peak, b.tof);
    }
    #[test]
    fn residue_chart_on_euclid_walks() {
        let mut b = B::new();
        b.peep = false;
        let x = b.alloc_n(128);
        let y = b.alloc_n(128);
        let z = b.alloc_n(136);
        let dirty = b.alloc_n(255);
        let act = b.alloc();
        let flag = b.alloc();
        let row = b.alloc();
        let mut rng = Rng::new(690656);
        let mut input = vec![0u64; b.width() as usize];
        for v in &dirty { input[v.0 as usize] = rng.next(); }
        let mut want = input.clone();
        for s in 0..64 {
            // p = r[j]*t[j-1] + t[j]*r[j-1]. Exercise each prefix
            // class, including cases that need the lent high bits.
            let (r,t,j) = loop {
                let (r,t) = euclid_walk(rng.below(255),p());
                let j = t.iter().position(|x| x.bit_len() > 128).unwrap()-1;
                let ex = r[j].trailing_zeros();
                let ey = t[j].trailing_zeros();
                let case = if ex >= 4 { 1 } else if ey >= 4 { 2 } else { 0 };
                let width = if case == 0 { 136 } else { 140 };
                if case == s % 3 && ex <= 9 && ey <= 9 && r[j-1].bit_len() <= 136
                    && r[j-1].bit_len()+ey <= width && t[j-1].bit_len()+ex <= width {
                    break (r,t,j);
                }
            };
            let take = s%4 != 0;
            for w in [&mut input,&mut want] {
                put_n(w,&x,s,&r[j]);
                put_n(w,&y,s,&t[j]);
                if take { w[act.0 as usize] |= 1u64 << s; }
            }
            put_n(&mut input,&z,s,&t[j-1]);
            put_n(&mut want,&z,s,if take { &r[j-1] } else { &t[j-1] });
        }
        map_cp_chart(&mut b,&z,&x,&y,Some((act,act)),9,flag,row,&dirty);
        b.flush_dependency();
        let sim=run(&b.ops,input.len(),&|w|w.copy_from_slice(&input));
        assert_eq!(sim.phase,0);
        for (i,(&got,&expected)) in sim.q.iter().zip(&want).enumerate() {
            assert_eq!(got,expected,"wire {i} shots {:x}",got^expected);
        }
    }

    #[test]
    fn streamed_cofactor_trial() {
        for nw in [7usize,8,9,10,12,16] {
            let mut b = B::new();
            b.peep=false;
            let r=b.alloc_n(129);
            let y=b.alloc_n(127);
            let q=b.alloc_n(128);
            let dirty=b.alloc_n(258);
            let ok=b.alloc();
            let work=b.alloc_n(nw);
            let mut input=vec![0u64;b.width() as usize];
            for v in &dirty { input[v.0 as usize]=0x619df835aaf72f19u64.rotate_left(v.0 as u32); }
            let mut want=input.clone();
            let mut rng=Rng::new(62026);
            for s in 0..64 {
                let (rs,ts)=euclid_walk(rng.below(255),p());
                let j=ts.iter().position(|x|x.bit_len()>127).unwrap()-1;
                let take=ts[j+1].bit_len()==128;
                for w in [&mut input,&mut want] {
                    put_n(w,&r,s,&rs[j]);
                    put_n(w,&q,s,&ts[j]);
                    put_n(w,&y,s,&ts[j-1]);
                }
                if take {
                    put_n(&mut want,&y,s,&ts[j+1]);
                    put_n(&mut want,&[ok,work[0]],s,&N::from(3));
                }
            }
            streamed_step0(&mut b,&r,&y[75..],&q[75..],ok,false,13,&work,&dirty);
            let p1=b.tof;
            streamed_step0(&mut b,&r,&y,&q,ok,true,13,&work,&dirty);
            b.flush_dependency();
            let sim=run(&b.ops,input.len(),&|w|w.copy_from_slice(&input));
            let mut bad=0;
            for (i,(&a,&e)) in sim.q.iter().zip(&want).enumerate(){
                if a!=e && bad==0 {eprintln!("mismatch wire={i} shots={:016x}",a^e);}
                bad |= a^e;
            }
            eprintln!("work={nw} p1={p1} p3={} bad={bad:x} ok_diff={:x} phase={:x}",b.tof-p1,sim.q[ok.0 as usize]^want[ok.0 as usize],sim.phase);
            assert_eq!(sim.phase,0);
            assert_eq!(bad,0);
        }
    }

    #[test]
    fn streamed_midpoint_trial() {
        for np in [6usize, 7, 8, 9] {
            let mut b = B::new();
            b.peep = false;
            let t = b.alloc_n(128);
            let r = b.alloc_n(128);
            let y = b.alloc_n(128);
            let pad = b.alloc_n(np);
            let ext = [&y[..], &pad].concat();
            let enabled = b.alloc();
            let space = b.alloc_n(if np == 9 { 6 } else { 3 });
            let dirty = b.alloc_n(255);
            let mut input = vec![0u64; b.width() as usize];
            for v in &dirty { input[v.0 as usize] = 0x319df835aaf72f19u64.rotate_left(v.0 as u32); }
            let mut want = input.clone();
            let mut rng = Rng::new(992026);
            for s in 0..64 {
                // This kernel receives a dividend of at most 128+np bits.
                let (rs, ts, j) = loop {
                    let (rs, ts) = euclid_walk(rng.below(255), p());
                    let j = ts.iter().position(|x| x.bit_len() > 128).unwrap() - 1;
                    if ts[j].bit_len() > 128 - np && rs[j-1].bit_len() <= 128 + np
                        && (rs[j-1] / rs[j]).bit_len() <= 9 + 128 - ts[j].bit_len() {
                        break (rs, ts, j);
                    }
                };
                let take = rs[j-1].bit_len() > 128;
                for w in [&mut input, &mut want] {
                    put_n(w, &t, s, &ts[j]);
                    put_n(w, &r, s, &rs[j]);
                    if take { w[enabled.0 as usize] |= 1u64 << s; }
                }
                put_n(&mut input, &ext, s, &rs[j-1]);
                put_n(&mut want, &ext, s, &rs[if take { j+1 } else { j-1 }]);
            }
            streamed_midpoint(&mut b, &t, &r, &y, &pad, enabled, &space, &dirty);
            b.flush_dependency();
            let sim = run(&b.ops, input.len(), &|w| w.copy_from_slice(&input));
            let bad = sim.q.iter().zip(&want).fold(0u64, |acc, (a,e)| acc | (a ^ e));
            eprintln!("midpoint pad={np} T={} bad={bad:x} phase={:x}", b.tof, sim.phase);
            assert_eq!((bad, sim.phase), (0,0));
        }
    }

    #[test]
    #[ignore]
    fn lowq_peak_probe() {
        for cap in 652..=env_usize("PROBE_MAX", 660) {
            set_lehmer_q_cap(cap);
            set_lehmer_outer_q_cap(cap);
            let mut b = B::new();
            b.peep=false;
            b.count_only=true;
            b.allow_rec_free=true;
            let r=b.alloc_n(256);
            let pl=b.alloc_n(258);
            let sig=b.alloc();
            let mb=b.alloc();
            if !use_zero_refl(cap){b.alloc();}
            let q=b.alloc_n(128);
            let (sw,em)=switch_pl_params(cap);
            switch_midpoint_pl_ex(&mut b,&r,&q,&pl,sig,None,None,Some(mb),sw,em,31);
            eprintln!("SW PL {cap} {} {}",b.peak,b.tof);
            assert!(b.peak as usize <= cap);
            b.free_n(&pl[256..]);
            b.peak=b.live;
            let t=b.tof;
            let (sw,em)=switch_inv_params(cap);
            switch_midpoint_256(&mut b,&r,&q,sw,em,31,sig,mb,&pl[..256]);
            eprintln!("SW INV {cap} {} {}",b.peak,b.tof-t);
            assert!(b.peak as usize <= cap);
            for tp in 119..128 {
                for pl in [true,false] {
                    let (safe,rescue)=candidate_col_specs_tiered(cap,tp,1,pl);
                    let cs=safe.iter().chain(&rescue).find(|c|c.q0_bits<=11).unwrap();
                    let (pk,t)=if pl {eval_pl_col_cost(cap,cs)} else {eval_inv_col_cost(cap,cs)};
                    eprintln!("COL {cap} pl={pl} {tp} q0={} pk={pk} T={}",cs.q0_bits,t/4);
                    assert!(pk <= cap, "column {tp}, pl={pl}, peak={pk}, cap={cap}");
                }
            }
        }
    }
}

// A cap under 771 + the repair floor admits no checkpoint at all. The
// planner must decline it rather than assert on the empty plan, which
// broke every staged V4 build below Q838.
#[cfg(test)]
#[test]
fn checkpoints_decline_narrow_caps() {
    let old = (lehmer_q_cap(), lehmer_outer_q_cap());
    for cap in [780, 795, 837] {
        set_lehmer_q_cap(cap);
        set_lehmer_outer_q_cap(cap);
        // The staged recipe plans its inverse columns with no extra live
        // wires, exactly as the gate test does.
        let sched = inv_sched_for_cap(cap);
        for repair in [false, true] {
            let floor = if repair {
                if (795..838).contains(&cap) { 24 } else { 67 }
            } else if (795..=850).contains(&cap) { 4 } else { 24 };
            let plan = checkpoints(&sched, repair, 771);
            assert!(plan.iter().sum::<usize>() == 0 || 771 + plan.iter().sum::<usize>() + floor <= cap,
                    "cap {cap} repair {repair} plan {plan:?}");
        }
    }
    set_lehmer_q_cap(old.0);
    set_lehmer_outer_q_cap(old.1);
}
