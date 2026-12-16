//! Lever 4 (`L4` + `L4b` + `RC2-679`): Tapered `emax(tprev)` + `B == 1` Post-Step-0 Cleanup + Hoisted Tie-Probe + `682 Q` / `679 Q` Schedules.
//!
//! Mandatory Attribution:
//! - Built on solver **`dvvord`** public rows `1f9783a7` (`720 x 82,164,684` T: self-dual bounded-overshoot
//!   3-of-4 Lehmer inversion + macro-block payload + midpoint switch architecture) and `26a81281`
//!   (`685 x 171,162,448` T: `m_bit_out`-as-`c0` switch reuse & `B = 1` search techniques).
//! - Built on collaborating-fleet **`exact-v5`** (`dea835b`), **`exact-v6`** (`a6b0442`:
//!   `top_prod_acc_signed_zero_out`, `ge_probe_pool`, direct `t_j`-preserving `B=1` advance without `ytj_rec`,
//!   `mul_odd_radix4`, `v2_probe_pool`/`clz_probe_pool`/`mcx_pool`/`nz_probe_pool`), **`sub685-super-v6`** (`8086299`), and collaborating-fleet
//!   **`sub720-structural.patch`** (`LEHMER_PEAK_AUDIT` / `local_peak`, `B=1` adaptive width ideas).
//! - Coordinated with Lever L1/L2 (`L1` zero-alloc `div_rem_inplace` + chunked switches, `L2`
//!   in-place `q_sl` `bsw_inplace_probe`, `L2b` `m_bit_out`-as-`c0` switch) and Lever L3 (`L3`/`L3b`/`L3c`
//!   Streaming `BSearch` + `26a81281` `q_buf`-recycled `B = 1` search stack at `PL t>=71`, `INV t>=72..73`).
//!
//! Exact Wire Budget at Tightest Column `tprev = 127 -> ti = 128` (`NO_POOL`, `cap = 682` / `cap = 679`):
//! - **`b1_post_step0_pl` (`base = 646 Q`, `a_len = 129`, `ti = 128`):**
//!   1. `step0_ok` freed immediately after Stage 1.0 via `cx(q_sl[tprev], step0_ok)` (`-1 Q` in `m_p` & `e_bit`).
//!   2. `l_pad(1)` deferred until Step 4 (after `z_pad/ez/tmp/d_sgn` freed -> `-1 Q` across `m_p`, `e_bit`, `map_cp`).
//!   3. `y_ovf(1)` freed after `m_p` and re-allocated before `map_cp` (during `e_bit`, `y_sl = t_j < 2^{tprev}` on
//!      `m_p == 1`, so `y_base` (`tprev` bits) is exact -> `-1 Q` in `e_bit`!).
//!   4. `m_p` uses ungated `add_uncontrolled_tail` + `and_c(q_sl[tprev], !sum_ovf, sum_fits)` + adaptive
//!      `w_mp = (cap - live).clamp(w_min, 40)`: `live = 652` -> **`w_mp = 30` at `682 Q`** (`27` at `679 Q`, `40` at `720 Q`).
//!   5. `e_bit` uses adaptive `w_e = (cap - live - 1).clamp(w_min, 40)`: `live = 650` -> **`w_e = 31` (`u_ext=32`)
//!      at `682 Q`** (`28` at `679 Q`, `40` at `720 Q`).
//!   6. `map_cp` keeps `step0_ok` live (since `barrel_rot` rotates `q_sl`), `l_pad` still deferred: `live = 660` +
//!      `z_pad(emax_eff)` -> **`emax = 22` at `682 Q`** (`0` `col_em` fails in `131,072` adds!), tapering up to
//!      **`emax = 26`** for `tprev <= 123` (`emax = 19` at `679 Q`).
//!   7. Step 4 (`L` update & `e_bit` erasure) runs at `live = 654 Q` (+ adaptive clean pool up to `cap`).
//! - **`b1_post_step0_256` (`base = 643 Q`):**
//!   - `m_p`: `live = 649` -> `w_mp = 33` at `682 Q` (`30` at `679 Q`).
//!   - `map_cp`: `live = 655` -> **`emax = 26` ALL THE WAY TO `tprev = 127` (`681 Q <= 682 Q`)**!

#![allow(dead_code)]

use super::arith::cswap_regs;
use super::builder::B;
use super::lehmer_inv::{
    add_const_1_pool, add_uncontrolled_tail, cadd_fast, check_t_next0_fits_inplace, csub_fast,
    div_rem_nr_inv_zero_q, ge_probe_pool, map_cp_fast_g, mcx_pool, neg_mod2k_pool,
    step0_predict_q0, top_prod_acc_signed_zero_out, ColSpec,
};
use super::lehmer_pl::{
    env_usize_min, extra_pool, lehmer_peak_audit, lehmer_q_cap, low_euclid_parity_probe,
    step0_payload_advance, TieMode,
};
use crate::circuit::QubitId;

// For m_p compare r*(2*t_next+t) against 2p. The signed high
// product at 257-w can straddle the threshold by a few retained units.
// On short windows refine twice. A second or third window sees the
// boundary at zero modulo its accumulator, hence the inverted polarity.
pub(crate) fn refine_product(b: &mut B, r: &[QubitId], y: &[QubitId], fits: QubitId,
    target: QubitId, bit: usize, work: &[QubitId], c0: QubitId, h: QubitId, dirty: &[QubitId]) -> usize {
    let w = work.len() - 3;
    let step = w - 6;
    let (first, second, acc) = (work[0], work[1], &work[2..]);
    let product = |b: &mut B, offset: usize| {
        b.begin();
        top_prod_acc_signed_zero_out(b, acc, r, y, bit - w - offset, false, c0, h, &[], dirty);
        b.end()
    };
    // In the shortest windows use a 16-unit first comparison
    // band and take one extra shift bit before the middle pass.
    let tight = w <= 12;
    let shift = step + usize::from(tight);
    let bound = if tight { 4 } else { 5 };
    let coarse = product(b, 0);
    let middle = product(b, shift);
    let fine = product(b, shift + step);
    b.begin();
    b.play(&coarse, false);
    for &q in &acc[bound..w] { b.cx(acc[w], q); }
    {
        let mut probes = vec![c0];
        if h != c0 { probes.push(h); }
        probes.extend_from_slice(&[]);
        mcx_pool(b, &acc[bound..w], first, &probes, dirty);
    }
    for &q in &acc[bound..w] { b.cx(acc[w], q); }
    let probe1 = b.end();
    b.play(&probe1, false);
    b.x(first);
    b.x(acc[w]);
    mcx_pool(b, &[fits, first, acc[w]], target, &[], dirty);
    b.x(acc[w]);
    b.x(first);
    b.play(&coarse, true);
    b.begin();
    b.play(&middle, false);
    let mut controls = vec![first];
    controls.extend_from_slice(&acc[5..w]);
    for &q in &acc[5..w] { b.cx(acc[w], q); b.x(q); }
    {
        let mut probes = vec![c0];
        if h != c0 { probes.push(h); }
        probes.extend_from_slice(&[]);
        mcx_pool(b, &controls, second, &probes, dirty);
    }
    for &q in &acc[5..w] { b.x(q); b.cx(acc[w], q); }
    let probe2 = b.end();
    b.play(&probe2, false);
    b.x(second);
    mcx_pool(b, &[fits, first, second, acc[w]], target, &[], dirty);
    b.x(second);
    b.play(&middle, true);
    b.play(&fine, false);
    mcx_pool(b, &[fits, second, acc[w]], target, &[], dirty);
    b.play(&fine, true);
    b.play(&middle, false);
    b.play(&probe2, true);
    b.play(&coarse, false);
    b.play(&probe1, true);
    w + shift + step
}

/// Per-column tapered `emax(tprev)` for payload columns (`T1` / `T4`).
/// - For `tprev < 17`, caps at `22` so `z_ext.len() = (256 - tprev) + emax` stays modest while early columns
///   have ample clean pool under `cap`.
/// - For `b_step == 1`, `map_cp` live before `z_pad` is `533 + tprev` (`660` at `tprev = 127`), so
///   `cap - (533 + tprev)` gives `emax = 26` for `tprev <= 123` and `25, 24, 23, 22` at `124..=127` for `cap = 682`
///   (and `26..19` for `cap = 679`).
/// - Optional `LEHMER_EMAX_CAP` environment override clamps the upper bound (min `18`).
#[inline]
pub fn tapered_emax_pl(tprev: usize, b_step: usize, cap: usize) -> usize {
    let hi = env_usize_min("LEHMER_EMAX_CAP", 15).unwrap_or(20).min(31);
    if tprev < 17 {
        return 20usize.min(hi);
    }
    if b_step == 1 {
        // Under p_reg=258 + L5-B (deferred y_ovf, act=q_sl[tprev], tmp==g_and):
        // map_cp live before z_pad is 528 + tprev (ez=5) or 527 + tprev (ez=4 for emax<=15)!
        let rem5 = cap.saturating_sub(528 + tprev);
        let em = if rem5 >= 16 {
            rem5
        } else {
            cap.saturating_sub(527 + tprev).min(15)
        };
        em.clamp(15, hi)
    } else {
        // B >= 2 Stage 2-4 map_cp live before z_pad <= 533 + (tprev + b_step) + 5 * b_step
        cap.saturating_sub(533 + tprev + 6 * b_step).clamp(18, hi)
    }
}

/// Per-column tapered `emax(tprev)` for no-payload columns (`T2` / `T3`).
#[inline]
pub fn tapered_emax_inv(tprev: usize, b_step: usize, cap: usize) -> usize {
    let hi = env_usize_min("LEHMER_EMAX_CAP", 15).unwrap_or(20).min(31);
    if tprev < 17 {
        return 20usize.min(hi);
    }
    if b_step == 1 {
        // Under L5-B (deferred y_ovf, act=q_sl[tprev], tmp==g_and): live before z_pad is 525 + tprev!
        let rem5 = cap.saturating_sub(525 + tprev);
        let em = if rem5 >= 16 {
            rem5
        } else {
            cap.saturating_sub(524 + tprev).min(15)
        };
        em.clamp(15, hi)
    } else {
        cap.saturating_sub(528 + tprev + 6 * b_step).clamp(18, hi)
    }
}

/// L4 Post-Step-0 `B == 1` fast path for `h_col_pl_mode` (`tprev >= 1`, `b_step == 1`).
///
/// Entry: Stage 1.0 (`step0_predict_and_advance_pl`) has already completed; `c0`, `h`, `step0_ok` are live
/// (`step0_ok == q_sl[tprev]`), `y_ovf` and `l_pad` are NOT allocated yet.
/// Exit: column `h_col_pl_mode` complete; `y_ovf` swapped into `ring[255 - tprev]`; `step0_ok`, `h`, `c0`
/// and all scratch wires freed cleanly back to `|0>`.
#[allow(clippy::too_many_arguments)]
pub fn b1_post_step0_pl(
    b: &mut B,
    ring: &[QubitId],
    q_reg: &[QubitId],
    p_reg: &[QubitId],
    r_sl: &[QubitId],
    y_base: &[QubitId],
    q_sl: &[QubitId],
    d_base: &[QubitId],
    cs: &ColSpec,
    sign_lane: QubitId,
    extra_par: Option<QubitId>,
    tie_mode: TieMode,
    c0: QubitId,
    h: QubitId,
    step0_ok_in: QubitId,
    dirty_l: &[QubitId],
) {
    let (tprev, ti, b_step, emax, tail) = (cs.tprev, cs.ti, cs.b_step, cs.emax, cs.tail);
    assert!(b_step == 1 && tprev >= 1 && ti == tprev + 1, "b1_post_step0_pl requires b_step==1, tprev>=1");
    let a_len = 256 - tprev;
    let l_sign = p_reg[257];
    let cap = lehmer_q_cap();
    let audit = lehmer_peak_audit();

    // Free step0_ok permanently via invariant `step0_ok == q_sl[tprev]` (L5-B1: never re-allocated!).
    b.cx(q_sl[tprev], step0_ok_in);
    b.free(step0_ok_in);

    let m_p = b.alloc();
    // Fresh zero on forward entry. During reverse playback, put a
    // residual step-count discrepancy into the live remainder before
    // this wire can be reused as a measurement-based carry.
    b.cx(m_p, r_sl[0]);

    // 1. Compute m_p = q_sl[tprev] & [y_base + q_sl < 2^{ti}] & [bit 257 of r_sl * (2*q_sl + y_base) == 0].
    //    Below 30 free wires use two or three signed product windows.
    let (pk_mp, w_mp_used);
    {
        if audit { b.reset_local_peak(); }
        let y_ovf_tmp = b.alloc();
        let sum_ovf = b.alloc();
        let sum_fits = b.alloc();
        // The payload and inverse must evaluate exactly the same
        // signed rows. INV has two more wires than PL at this point.
        let room = cap.saturating_sub(b.live as usize);
        let avail_mp = if (664..=673).contains(&cap) {
            room.min(cap.saturating_sub(524 + tprev))
        } else { room };
        let forced_w = env_usize_min("LEHMER_B1_ACC_W", 16);
        let use_zoom_mp = forced_w.is_none() && avail_mp < 30 && avail_mp >= 13;
        let mut y_ext = Vec::with_capacity(ti + 1);
        y_ext.extend_from_slice(y_base);
        y_ext.push(y_ovf_tmp);
        y_ext.push(sum_ovf);

        if use_zoom_mp && (13..18).contains(&avail_mp) {
            b.begin();
            add_uncontrolled_tail(b, false, &y_ext[..ti], q_sl, &y_ext[ti..], c0, h, &[], p_reg);
            b.x(sum_ovf);
            b.and_c(q_sl[tprev], sum_ovf, sum_fits);
            b.x(sum_ovf);
            add_uncontrolled_tail(b, false, &y_ext[..ti], q_sl, &y_ext[ti..], c0, h, &[], p_reg);
            let add = b.end();
            b.play(&add, false);
            let mut work = b.alloc_n(avail_mp);
            let lend = cap <= 665;
            if lend { work.push(h); }
            let aux = if lend { c0 } else { h };
            w_mp_used = refine_product(b, r_sl, &y_ext, sum_fits, m_p, 257, &work, c0, aux, p_reg);
            if lend { work.pop(); }
            b.free_n(&work);
            b.play(&add, true);
            pk_mp = if audit { b.reset_local_peak() } else { 0 };
        } else if use_zoom_mp {
            let near = b.alloc();
            let w_acc = (avail_mp - 2).clamp(11, 18); // near(1) + acc(w_acc+1) <= avail_mp!
            let zoom_sh = w_acc.saturating_sub(7).clamp(4, 11);
            w_mp_used = w_acc + zoom_sh;
            let acc = b.alloc_n(w_acc + 1);
            let p_b1 = b.alloc_n(extra_pool(b, cap, 0, 256));

            b.begin();
            let mut carry = p_b1.clone();
            carry.extend_from_slice(&acc);
            add_uncontrolled_tail(b, false, &y_ext[..ti], q_sl, &y_ext[ti..], c0, h, &carry, p_reg);
            b.x(sum_ovf);
            b.and_c(q_sl[tprev], sum_ovf, sum_fits);
            b.x(sum_ovf);
            add_uncontrolled_tail(b, false, &y_ext[..ti], q_sl, &y_ext[ti..], c0, h, &carry, p_reg);
            let add_rec = b.end();

            b.begin();
            top_prod_acc_signed_zero_out(b, &acc, r_sl, &y_ext, 257 - w_acc, false, c0, h, &p_b1, p_reg);
            let p_rec = b.end();

            b.begin();
            top_prod_acc_signed_zero_out(b, &acc, r_sl, &y_ext, 257 - (w_acc + zoom_sh), false, c0, h, &p_b1, p_reg);
            let p_rec2 = b.end();

            let flip_near = |b: &mut B| {
                for &q in &acc[5..w_acc] { b.cx(acc[w_acc], q); }
                {
                    let mut probes = vec![c0];
                    if h != c0 { probes.push(h); }
                    probes.extend_from_slice(&p_b1);
                    mcx_pool(b, &acc[5..w_acc], near, &probes, p_reg);
                }
                for &q in &acc[5..w_acc] { b.cx(acc[w_acc], q); }
            };

            b.play(&add_rec, false);
            b.play(&p_rec, false);
            flip_near(b);
            b.x(near);
            b.x(acc[w_acc]);
            mcx_pool(b, &[sum_fits, near, acc[w_acc]], m_p, &p_b1, p_reg);
            b.x(acc[w_acc]);
            b.x(near);
            b.play(&p_rec, true);

            b.play(&p_rec2, false);
            mcx_pool(b, &[sum_fits, near, acc[w_acc]], m_p, &p_b1, p_reg);
            b.play(&p_rec2, true);

            b.play(&p_rec, false);
            flip_near(b);
            b.play(&p_rec, true);
            b.play(&add_rec, true);

            pk_mp = if audit { b.reset_local_peak() } else { 0 };
            b.free_n(&p_b1);
            b.free_n(&acc);
            b.free(near);
        } else {
            let w_mp_min = if cap >= 680 { 28usize } else { 25usize };
            let w_mp = forced_w.unwrap_or_else(|| avail_mp.clamp(w_mp_min, 30));
            w_mp_used = w_mp;
            let acc = b.alloc_n(w_mp);
            let p_b1 = b.alloc_n(extra_pool(b, cap, 0, 256));

            b.begin();
            let mut carry = p_b1.clone();
            carry.extend_from_slice(&acc);
            add_uncontrolled_tail(b, false, &y_ext[..ti], q_sl, &y_ext[ti..], c0, h, &carry, p_reg);
            b.x(sum_ovf);
            b.and_c(q_sl[tprev], sum_ovf, sum_fits);
            b.x(sum_ovf);
            add_uncontrolled_tail(b, false, &y_ext[..ti], q_sl, &y_ext[ti..], c0, h, &carry, p_reg);
            top_prod_acc_signed_zero_out(b, &acc, r_sl, &y_ext, 258 - w_mp, false, c0, h, &p_b1, p_reg);
            let b1_rec = b.end();

            b.play(&b1_rec, false);
            b.x(acc[w_mp - 1]);
            b.ccx(sum_fits, acc[w_mp - 1], m_p);
            b.x(acc[w_mp - 1]);
            b.play(&b1_rec, true);

            pk_mp = if audit { b.reset_local_peak() } else { 0 };
            b.free_n(&p_b1);
            b.free_n(&acc);
        }
        b.free(sum_fits);
        b.free(sum_ovf);
        b.free(y_ovf_tmp);
    }

    // 2. Compute e_bit = m_p & [d_j * t_j + r_j * t_{j+1} >= p] (Corollary 1c).
    //    L5-F: when headroom < 26 Q, uses 2-pass zoom with +-64 near window (acc[6..=w_e], 2-term error <= 40 < 64)
    //    and zoom_sh = (w_e - 8).clamp(6, 10) (>= 2.0x wrap margin -> 24..28-bit precision, 0 misses!).
    let e_bit = b.alloc();
    let (pk_ebit, w_e_used);
    {
        if audit { b.reset_local_peak(); }
        let avail_e = cap.saturating_sub(b.live as usize);
        let forced_we = env_usize_min("LEHMER_B1_WE", 16);
        let use_zoom_e = forced_we.is_none() && avail_e < 26 && avail_e >= 14;

        // dirty_e1: disjoint from u_ext, y_base, d_base = p_reg[0..a_len] (zero l_pad needed!).
        let mut dirty_e1: Vec<QubitId> = Vec::with_capacity(ti + tprev + 8);
        dirty_e1.extend_from_slice(q_sl);
        dirty_e1.extend_from_slice(&p_reg[a_len..]);
        if dirty_e1.len() < 38 {
            dirty_e1.extend_from_slice(r_sl);
        }
        let dirty_e2: &[QubitId] = p_reg;

        if use_zoom_e {
            let near = b.alloc();
            let w_e = (avail_e - 2).clamp(12, 18); // near(1) + u_ext(w_e+1) <= avail_e!
            let zoom_sh = w_e.saturating_sub(8).clamp(4, 10);
            w_e_used = w_e + zoom_sh;
            let u_ext = b.alloc_n(w_e + 1);
            let p_e = b.alloc_n(extra_pool(b, cap, 0, 256));

            b.begin();
            super::lehmer_inv::joint_top(b,&u_ext,y_base,d_base,r_sl,q_sl,256 - w_e,c0,h,&p_e,&dirty_e1,dirty_e2);
            let e_rec = b.end();

            b.begin();
            super::lehmer_inv::joint_top(b,&u_ext,y_base,d_base,r_sl,q_sl,256 - (w_e + zoom_sh),c0,h,&p_e,&dirty_e1,dirty_e2);
            let e_rec2 = b.end();

            let flip_near = |b: &mut B| {
                for &q in &u_ext[6..w_e] { b.cx(u_ext[w_e],q); }
                let mut probes = vec![c0,h];
                probes.extend_from_slice(&p_e);
                mcx_pool(b, &u_ext[6..w_e], near, &probes, dirty_e2);
                for &q in &u_ext[6..w_e] { b.cx(u_ext[w_e],q); }
            };

            b.play(&e_rec, false);
            flip_near(b);
            b.x(near);
            mcx_pool(b, &[m_p, near, u_ext[w_e]], e_bit, &p_e, dirty_e2);
            b.x(near);
            b.play(&e_rec, true);

            b.play(&e_rec2, false);
            b.x(u_ext[w_e]);
            mcx_pool(b, &[m_p, near, u_ext[w_e]], e_bit, &p_e, dirty_e2);
            b.x(u_ext[w_e]);
            b.play(&e_rec2, true);

            b.play(&e_rec, false);
            flip_near(b);
            b.play(&e_rec, true);

            pk_ebit = if audit { b.reset_local_peak() } else { 0 };
            b.free_n(&p_e);
            b.free_n(&u_ext);
            b.free(near);
        } else {
            let w_e_min = if cap >= 680 { 28usize } else { 25usize };
            let w_e = forced_we.unwrap_or_else(|| avail_e.saturating_sub(1).clamp(w_e_min, 30));
            w_e_used = w_e;
            let u_ext = b.alloc_n(w_e + 1);
            let p_e = b.alloc_n(extra_pool(b, cap, 0, 256));

            b.begin();
            super::lehmer_inv::joint_top(b,&u_ext,y_base,d_base,r_sl,q_sl,256 - w_e,c0,h,&p_e,&dirty_e1,dirty_e2);
            let e_rec = b.end();

            b.play(&e_rec, false);
            b.ccx(m_p, u_ext[w_e], e_bit);
            b.play(&e_rec, true);

            pk_ebit = if audit { b.reset_local_peak() } else { 0 };
            b.free_n(&p_e);
            b.free_n(&u_ext);
        }
    }

    // 3. L5-B1 + L5-B2 (-3 Q exact in map_cp!):
    //    - Defer y_ovf until AFTER map_cp_fast_g (y_base len tprev < q_sl len ti is natively supported!).
    //    - Pass act = q_sl[tprev] directly (invariant under cadd_fast(m_p, q_sl, y_base) since m_p=1 => 2^{tprev} <= sum < 2^{ti},
    //      un-rotated before Steps 2-3, and strictly disjoint from cswap(&q_sl[..tprev], y_base)!).
    //    - Share tmp == g_and (v2_probe_pool exits with tmp=|0>, 100% disjoint from mul_odd/cp_minus/div_odd!).
    // On the tight PL tail h is the marker. The literal cp-minus
    // uses c0 as its AND target only between the two odd products.
    let compact = ((664..=667).contains(&cap) && tprev >= 125)
        || (cap <= 665 && tprev == 124);
    let g_and = if compact { c0 } else { b.alloc() };
    let (pk_map, emax_eff);
    {
        if audit { b.reset_local_peak(); }
        let rem5 = cap.saturating_sub(b.live as usize + 5);
        let marker = tprev >= 121 && rem5 < 18;
        let ez_w = if compact { 0 } else if marker { 1 } else if emax <= 15 || rem5 < 16 { 4usize } else { 5usize };
        let ez = b.alloc_n(ez_w);
        let max_ez = (1usize << ez_w) - 1;
        emax_eff = if marker { 18.min(cap.saturating_sub(b.live as usize)) } else { emax.min(cap.saturating_sub(b.live as usize)).min(max_ez).max(1) };
        let z_pad = b.alloc_n(emax_eff);
        let full_pool = b.alloc_n(extra_pool(b, cap, 0, 256));
        let mut z_ext = Vec::with_capacity(a_len + emax_eff);
        z_ext.extend_from_slice(r_sl);
        z_ext.extend_from_slice(&z_pad);
        // dirty_d: disjoint from d_base = p_reg[0..a_len] and r_sl (zero y_ovf/l_pad needed!).
        let mut dirty_d: Vec<QubitId> = Vec::with_capacity(2 * ti + tprev + 4);
        dirty_d.extend_from_slice(y_base);
        dirty_d.extend_from_slice(q_sl);
        dirty_d.extend_from_slice(&p_reg[a_len..]);
        let mut map_dirty: Vec<QubitId> = p_reg.to_vec();
        if map_dirty.len() < z_ext.len() + 2 && q_reg.len() > ti {
            map_dirty.extend_from_slice(&q_reg[ti..]);
        }

        // Lend the count bits before and after the map.
        // 3b. Direct t_j-preserving B=1 advance: q_sl <- t_{j+2} (y_base stays t_j!), map_cp_fast_g with act=q_sl[tprev]!
        let mut advance = full_pool.clone();
        advance.extend_from_slice(&ez);
        csub_fast(b, e_bit, d_base, r_sl, a_len, c0, h, &advance, &dirty_d);
        cadd_fast(b, m_p, q_sl, y_base, ti, c0, h, &advance, p_reg);
        b.x(m_p); // m_par = !m_p (1 if m==1 -> r_{j+1}, 0 if m==2 -> r_{j+2}); c=&[] is literal 1!
        if marker {
            let extra = cap <= 665 && tprev >= 126;
            let delimiter = if extra { c0 } else if compact { h } else { ez[0] };
            if extra { z_ext.push(h); }
            super::lehmer_inv::marker_map(b, &z_ext, q_sl, y_base, Some(q_sl[tprev]),
                m_p, emax_eff + usize::from(extra), delimiter, g_and, c0, h, &full_pool, &map_dirty);
        } else {
            map_cp_fast_g(b, &z_ext, q_sl, y_base, &[], m_p, q_sl[tprev], emax_eff, tail, &ez, g_and, g_and, c0, h, &full_pool, &map_dirty);
        }
        b.x(m_p);

        // 3c. Post-add e_bit * r_{j+2} to d_base mod 2^{a_len} -> exact d_{j+1} in [0, r_{j+1}) < 2^{a_len}!
        cadd_fast(b, e_bit, d_base, r_sl, a_len, c0, h, &advance, &dirty_d);

        pk_map = if audit { b.reset_local_peak() } else { 0 };
        b.free_n(&full_pool);
        b.free_n(&z_pad);
        b.free_n(&ez);
    }

    let g_and = if compact { b.alloc() } else { g_and };
    // Now allocate y_ovf AFTER z_pad/ez freed, and finish y_sl <- t_{j+1} = q_sl - y_sl when m_p == 1!
    let y_ovf = b.alloc();
    let mut y_sl: Vec<QubitId> = Vec::with_capacity(ti);
    y_sl.extend_from_slice(y_base);
    y_sl.push(y_ovf);
    {
        let p_y = b.alloc_n(extra_pool(b, cap, 0, 256));
        // On m_p, q - y = q + !y + 1. Otherwise the adder is disabled.
        for &v in &y_sl { b.cx(m_p,v); }
        b.x(c0);
        cadd_fast(b, m_p, &y_sl, q_sl, ti, c0, h, &p_y, p_reg);
        b.x(c0);
        b.free_n(&p_y);
    }

    // Update sign_lane ^= step0_ok (using q_sl[tprev] == step0_ok directly!)
    b.cx(q_sl[tprev], sign_lane);
    if let TieMode::ExternalParity(kp) = tie_mode { b.cx(q_sl[tprev], kp); }

    // 4. Exact 1-bit L update & e_bit erasure (`l_pad(2)` under p_reg=258 allocated HERE ~20 Q below peak!)
    let pk_s4;
    {
        if audit { b.reset_local_peak(); }
        let l_pad = b.alloc_n(2);
        let p_l4 = b.alloc_n(extra_pool(b, cap, 0, 256));
        let mut l_work: Vec<QubitId> = Vec::with_capacity(ti + 2);
        for k in 0..(tprev + 1) { l_work.push(p_reg[256 - k]); }
        l_work.extend_from_slice(&l_pad);
        let mut l_ext: Vec<QubitId> = Vec::with_capacity(ti + 3);
        l_ext.extend_from_slice(&l_work);
        l_ext.push(l_sign);

        b.begin();
        // Ungated w1_prep (exact identity when m_p == 0 since e_bit == 0 & g_and == 0!)
        neg_mod2k_pool(b, &l_work, Some(l_sign), &p_l4, dirty_l);
        if matches!(tie_mode, TieMode::ExactFromParity) {
            // Conditional complement contributes -sign_lane. The
            // two incoming carries add -1 + 2*sign_lane relative
            // to ordinary -q + 2*y. Net offset is -(!sign_lane).
            for &v in &l_ext { b.cx(sign_lane,v); }
            b.x(c0);
            add_uncontrolled_tail(b,true,&l_ext[..ti],q_sl,&l_ext[ti..],c0,h,&p_l4,dirty_l);
            b.x(c0);
            b.cx(sign_lane,c0);
            add_uncontrolled_tail(b,false,&l_ext[1..1+ti],&y_sl,&l_ext[1+ti..],c0,h,&p_l4,dirty_l);
            b.cx(sign_lane,c0);
        } else {
            neg_mod2k_pool(b, &l_ext, Some(sign_lane), &p_l4, dirty_l);

            // l_ext += 2 * y_sl - q_sl (= -t_j + t_{j+1} when m_p == 1)
            add_uncontrolled_tail(b, true, &l_ext[..ti], q_sl, &l_ext[ti..], c0, h, &p_l4, dirty_l);
            add_uncontrolled_tail(b, false, &l_ext[1..1 + ti], &y_sl, &l_ext[1 + ti..], c0, h, &p_l4, dirty_l);
            if let TieMode::ExternalParity(kp) = tie_mode {
                b.x(kp);
                add_const_1_pool(b, &l_ext, Some(kp), true, &p_l4, dirty_l);
                b.x(kp);
            }
        }
        let w1_prep = b.end();

        b.play(&w1_prep, false);
        cadd_fast(b, e_bit, &l_ext[..ti + 2], &y_sl, ti + 2, c0, h, &p_l4, dirty_l);
        // Uncompute e_bit = m_p & !l_ext[msb] & [l_ext[..ti+2] >= y_sl]!
        b.x(l_ext[ti + 2]);
        b.and_c(m_p, l_ext[ti + 2], g_and);
        ge_probe_pool(b, &l_ext[..ti + 2], &y_sl, e_bit, Some(g_and), c0, &p_l4, dirty_l);
        b.and_u(m_p, l_ext[ti + 2], g_and);
        b.x(l_ext[ti + 2]);
        b.play(&w1_prep, true);

        pk_s4 = if audit { b.reset_local_peak() } else { 0 };
        b.free_n(&p_l4);
        b.free_n(&l_pad);
    }

    // Final parity update
    b.cx(m_p, sign_lane);
    if let TieMode::ExternalParity(kp) = tie_mode { b.cx(m_p, kp); }
    if let Some(ep) = extra_par {
        b.cx(q_sl[tprev], ep);
        b.cx(m_p, ep);
    }

    b.free(g_and);
    b.free(e_bit);

    // 5. ZERO-HISTORY UNCOMPUTE IN 1 CNOT (`step0_ok` was already freed at entry!)
    b.cx(y_sl[tprev], m_p);
    b.free(m_p);

    b.swap(y_ovf, ring[255 - tprev]);
    b.free(y_ovf);
    b.free(h);
    b.free(c0);

    if audit && tprev >= 120 {
        eprintln!(
            "  [AUDIT B1_PL_L4 t={}->{} wmp={} we={} emax={}] mp={} ebit={} map={} s4={}",
            tprev, ti, w_mp_used, w_e_used, emax_eff, pk_mp, pk_ebit, pk_map, pk_s4
        );
    }
}

/// L4 Post-Step-0 `B == 1` fast path for no-payload `h_col_256` (`T2`/`T3`, `tprev >= 1`, `b_step == 1`).
///
/// Entry: Stage 1.0 has already completed; `c0`, `h`, `step0_ok` are live (`step0_ok == q_sl[tprev]`),
/// `y_ovf` is NOT allocated yet.
/// Exit: column `h_col_256` complete; `y_ovf` swapped into `ring[255 - tprev]`; `step0_ok`, `h`, `c0`
/// and all scratch wires freed cleanly back to `|0>`.
#[allow(clippy::too_many_arguments)]
pub fn b1_post_step0_256(
    b: &mut B,
    ring: &[QubitId],
    q_reg: &[QubitId],
    r_sl: &[QubitId],
    y_base: &[QubitId],
    q_sl: &[QubitId],
    cs: &ColSpec,
    sign_lane: QubitId,
    c0: QubitId,
    h: QubitId,
    step0_ok_in: QubitId,
    dirty: &[QubitId],
) {
    let (tprev, ti, b_step, emax, tail) = (cs.tprev, cs.ti, cs.b_step, cs.emax, cs.tail);
    assert!(b_step == 1 && tprev >= 1 && ti == tprev + 1, "b1_post_step0_256 requires b_step==1, tprev>=1");
    let a_len = 256 - tprev;
    let cap = lehmer_q_cap();
    let audit = lehmer_peak_audit();

    // Free step0_ok during m_p via `step0_ok == q_sl[tprev]` (-1 Q in m_p!).
    b.cx(q_sl[tprev], step0_ok_in);
    b.free(step0_ok_in);

    let m_p = b.alloc();
    // Fresh zero on forward entry. During reverse playback, put a
    // residual step-count discrepancy into the live remainder before
    // this wire can be reused as a measurement-based carry.
    b.cx(m_p, r_sl[0]);

    // 1. Use the same signed comparison as the payload column.
    let (pk_mp, w_mp_used);
    {
        if audit { b.reset_local_peak(); }
        let y_ovf_tmp = b.alloc();
        let sum_ovf = b.alloc();
        let sum_fits = b.alloc();
        // The payload and inverse must evaluate exactly the same
        // signed rows. INV has two more wires than PL at this point.
        let room = cap.saturating_sub(b.live as usize);
        let avail_mp = if (664..=673).contains(&cap) {
            room.min(cap.saturating_sub(524 + tprev))
        } else { room };
        let forced_w = env_usize_min("LEHMER_B1_ACC_W", 16);
        let use_zoom_mp = forced_w.is_none() && avail_mp < 30 && avail_mp >= 13;
        let mut y_ext = Vec::with_capacity(ti + 1);
        y_ext.extend_from_slice(y_base);
        y_ext.push(y_ovf_tmp);
        y_ext.push(sum_ovf);

        if use_zoom_mp && (13..18).contains(&avail_mp) {
            b.begin();
            add_uncontrolled_tail(b, false, &y_ext[..ti], q_sl, &y_ext[ti..], c0, h, &[], dirty);
            b.x(sum_ovf);
            b.and_c(q_sl[tprev], sum_ovf, sum_fits);
            b.x(sum_ovf);
            add_uncontrolled_tail(b, false, &y_ext[..ti], q_sl, &y_ext[ti..], c0, h, &[], dirty);
            let add = b.end();
            b.play(&add, false);
            let mut work = b.alloc_n(avail_mp);
            let lend = cap <= 665;
            if lend { work.push(h); }
            let aux = if lend { c0 } else { h };
            w_mp_used = refine_product(b, r_sl, &y_ext, sum_fits, m_p, 257, &work, c0, aux, dirty);
            if lend { work.pop(); }
            b.free_n(&work);
            b.play(&add, true);
            pk_mp = if audit { b.reset_local_peak() } else { 0 };
        } else if use_zoom_mp {
            let near = b.alloc();
            let w_acc = (avail_mp - 2).clamp(11, 18);
            let zoom_sh = w_acc.saturating_sub(7).clamp(4, 11);
            w_mp_used = w_acc + zoom_sh;
            let acc = b.alloc_n(w_acc + 1);
            let p_b1 = b.alloc_n(extra_pool(b, cap, 0, 256));

            b.begin();
            let mut carry = p_b1.clone();
            carry.extend_from_slice(&acc);
            add_uncontrolled_tail(b, false, &y_ext[..ti], q_sl, &y_ext[ti..], c0, h, &carry, dirty);
            b.x(sum_ovf);
            b.and_c(q_sl[tprev], sum_ovf, sum_fits);
            b.x(sum_ovf);
            add_uncontrolled_tail(b, false, &y_ext[..ti], q_sl, &y_ext[ti..], c0, h, &carry, dirty);
            let add_rec = b.end();

            b.begin();
            top_prod_acc_signed_zero_out(b, &acc, r_sl, &y_ext, 257 - w_acc, false, c0, h, &p_b1, dirty);
            let p_rec = b.end();

            b.begin();
            top_prod_acc_signed_zero_out(b, &acc, r_sl, &y_ext, 257 - (w_acc + zoom_sh), false, c0, h, &p_b1, dirty);
            let p_rec2 = b.end();

            let flip_near = |b: &mut B| {
                for &q in &acc[5..w_acc] { b.cx(acc[w_acc], q); }
                {
                    let mut probes = vec![c0];
                    if h != c0 { probes.push(h); }
                    probes.extend_from_slice(&p_b1);
                    mcx_pool(b, &acc[5..w_acc], near, &probes, dirty);
                }
                for &q in &acc[5..w_acc] { b.cx(acc[w_acc], q); }
            };

            b.play(&add_rec, false);
            b.play(&p_rec, false);
            flip_near(b);
            b.x(near);
            b.x(acc[w_acc]);
            mcx_pool(b, &[sum_fits, near, acc[w_acc]], m_p, &p_b1, dirty);
            b.x(acc[w_acc]);
            b.x(near);
            b.play(&p_rec, true);

            b.play(&p_rec2, false);
            mcx_pool(b, &[sum_fits, near, acc[w_acc]], m_p, &p_b1, dirty);
            b.play(&p_rec2, true);

            b.play(&p_rec, false);
            flip_near(b);
            b.play(&p_rec, true);
            b.play(&add_rec, true);

            pk_mp = if audit { b.reset_local_peak() } else { 0 };
            b.free_n(&p_b1);
            b.free_n(&acc);
            b.free(near);
        } else {
            let w_mp_min = if cap >= 680 { 28usize } else { 25usize };
            let w_mp = forced_w.unwrap_or_else(|| avail_mp.clamp(w_mp_min, 30));
            w_mp_used = w_mp;
            let acc = b.alloc_n(w_mp);
            let p_b1 = b.alloc_n(extra_pool(b, cap, 0, 256));

            b.begin();
            let mut carry = p_b1.clone();
            carry.extend_from_slice(&acc);
            add_uncontrolled_tail(b, false, &y_ext[..ti], q_sl, &y_ext[ti..], c0, h, &carry, dirty);
            b.x(sum_ovf);
            b.and_c(q_sl[tprev], sum_ovf, sum_fits);
            b.x(sum_ovf);
            add_uncontrolled_tail(b, false, &y_ext[..ti], q_sl, &y_ext[ti..], c0, h, &carry, dirty);
            top_prod_acc_signed_zero_out(b, &acc, r_sl, &y_ext, 258 - w_mp, false, c0, h, &p_b1, dirty);
            let b1_rec = b.end();

            b.play(&b1_rec, false);
            b.x(acc[w_mp - 1]);
            b.ccx(sum_fits, acc[w_mp - 1], m_p);
            b.x(acc[w_mp - 1]);
            b.play(&b1_rec, true);

            pk_mp = if audit { b.reset_local_peak() } else { 0 };
            b.free_n(&p_b1);
            b.free_n(&acc);
        }
        b.free(sum_fits);
        b.free(sum_ovf);
        b.free(y_ovf_tmp);
    }

    // 2. L5-B1 + L5-B2 (-3 Q exact in INV map_cp!): defer y_ovf, pass act=q_sl[tprev], share tmp==g_and!
    let (pk_map, emax_eff);
    {
        if audit { b.reset_local_peak(); }
        let g_and = b.alloc();
        let rem5 = cap.saturating_sub(b.live as usize + 5);
        let marker = tprev >= 122 && rem5 < 18;
        let ez_w = if marker { 1 } else if emax <= 15 || rem5 < 16 { 4usize } else { 5usize };
        let ez = b.alloc_n(ez_w);
        let max_ez = (1usize << ez_w) - 1;
        emax_eff = if marker { 18.min(cap.saturating_sub(b.live as usize)) } else { emax.min(cap.saturating_sub(b.live as usize)).min(max_ez).max(1) };
        let z_pad = b.alloc_n(emax_eff);
        let full_pool = b.alloc_n(extra_pool(b, cap, 0, 256));
        let mut z_ext = Vec::with_capacity(a_len + emax_eff);
        z_ext.extend_from_slice(r_sl);
        z_ext.extend_from_slice(&z_pad);
        let mut map_dirty: Vec<QubitId> = dirty.to_vec();
        if map_dirty.len() < z_ext.len() + 2 && q_reg.len() > ti {
            map_dirty.extend_from_slice(&q_reg[ti..]);
        }

        // Direct t_j-preserving B=1 advance: q_sl <- t_{j+2} (y_base stays t_j!), map_cp with act=q_sl[tprev]!
        let mut advance = full_pool.clone();
        advance.extend_from_slice(&ez);
        cadd_fast(b, m_p, q_sl, y_base, ti, c0, h, &advance, dirty);
        b.x(m_p); // m_par = !m_p (1 if m==1, 0 if m==2); c=&[] is literal 1!
        if marker {
            super::lehmer_inv::marker_map(b,&z_ext,q_sl,y_base,Some(q_sl[tprev]),m_p,emax_eff,ez[0],g_and,c0,h,&full_pool,&map_dirty);
        } else {
            map_cp_fast_g(b, &z_ext, q_sl, y_base, &[], m_p, q_sl[tprev], emax_eff, tail, &ez, g_and, g_and, c0, h, &full_pool, &map_dirty);
        }
        b.x(m_p);

        pk_map = if audit { b.reset_local_peak() } else { 0 };
        b.free_n(&full_pool);
        b.free_n(&z_pad);
        b.free_n(&ez);
        b.free(g_and);
    }

    let y_ovf = b.alloc();
    let mut y_sl: Vec<QubitId> = Vec::with_capacity(ti);
    y_sl.extend_from_slice(y_base);
    y_sl.push(y_ovf);
    {
        let p_y = b.alloc_n(extra_pool(b, cap, 0, 256));
        // On m_p, q - y = q + !y + 1. Otherwise the adder is disabled.
        for &v in &y_sl { b.cx(m_p,v); }
        b.x(c0);
        cadd_fast(b, m_p, &y_sl, q_sl, ti, c0, h, &p_y, dirty);
        b.x(c0);
        b.free_n(&p_y);
    }

    b.cx(q_sl[tprev], sign_lane);
    b.cx(m_p, sign_lane);
    b.cx(y_sl[tprev], m_p);
    b.free(m_p);
    b.swap(y_ovf, ring[255 - tprev]);
    b.free(y_ovf);
    b.free(h);
    b.free(c0);

    if audit && tprev >= 120 {
        eprintln!(
            "  [AUDIT B1_256_L4 t={}->{} wmp={} emax={}] mp={} map={}",
            tprev, ti, w_mp_used, emax_eff, pk_mp, pk_map
        );
    }
}

// Join only adjacent unit steps. Keep the original crossing boundaries
// in the bands where the two predictors gave different mask results.
// The two families have different scratch budgets and valuation limits.
fn pair_columns(cols: Vec<ColSpec>, cap: usize, payload: bool) -> Vec<ColSpec> {
    if !(665..=673).contains(&cap) {
        return cols;
    }
    let last = cap - if payload { 579 } else { 577 };
    let mut out = Vec::with_capacity(cols.len());
    let mut iter = cols.into_iter().peekable();
    while let Some(mut c) = iter.next() {
        let t = c.tprev;
        let eligible = if payload {
            (52..=56).contains(&t) || ((57..=61).contains(&t) && c.q0_bits >= 21)
                || (62..=70).contains(&t) || t >= 74
        } else {
            t == 56 || (62..=66).contains(&t) || t >= 74
        };
        if eligible && t <= last && c.b_step == 1 && iter.peek().is_some_and(|next| next.b_step == 1) {
            let next = iter.next().unwrap();
            assert_eq!(next.tprev, c.ti);
            c.ti = next.ti;
            c.b_step = 2;
            c.m_lim = 3;
            c.w = 26;
            c.emax = c.emax.max(next.emax);
            c.q0_bits = c.q0_bits.max(next.q0_bits);
        }
        out.push(c);
    }
    widen_columns(out, cap, payload)
}

// Each run replaces a whole interval of the paired schedule. Gaps
// retain the exact earlier predictors, including sensitive crossings.
// The entries depend only on the register budget and column family.
fn widen_columns(cols: Vec<ColSpec>, cap: usize, payload: bool) -> Vec<ColSpec> {
    let runs: &[(usize, &[usize])] = match (payload, cap) {
        (true, 673) => &[(32, &[5, 4, 4, 4, 3, 4]), (58, &[3, 3]), (66, &[3, 3])],
        (true, 672) => &[(34, &[4]), (40, &[4, 4]), (50, &[3, 3]), (58, &[3, 3]), (66, &[3, 3])],
        (true, 671) => &[(33, &[4, 4, 4, 3]), (50, &[3, 3]), (58, &[3, 3]), (66, &[3, 3])],
        (true, 670) => &[(32, &[4, 4, 4, 4]), (50, &[3, 3]), (58, &[3, 3]), (66, &[3, 3])],
        (true, 669) => &[(32, &[4, 4, 4, 4]), (50, &[3, 3]), (58, &[3, 3, 3, 3])],
        (true, 668) => &[(32, &[4, 4, 4, 4]), (50, &[3, 3]), (59, &[3]), (64, &[3, 3])],
        (true, 667) => &[(33, &[4, 3, 4, 4]), (50, &[3, 3]), (62, &[3, 3])],
        (true, 666) => &[(32, &[4, 4, 4, 4]), (50, &[3, 3]), (58, &[3]), (62, &[3, 3])],
        (true, 665) => &[(32, &[4, 4, 4, 3, 3, 3, 3]), (60, &[3, 3])],
        (false, 673) => &[(33, &[5]), (43, &[5, 3, 4, 4]), (62, &[3, 3]), (73, &[4, 4, 3, 3, 3])],
        (false, 672) => &[(41, &[5, 5, 4, 5]), (62, &[3, 3]), (76, &[3, 3, 3, 3])],
        (false, 671) => &[(32, &[5]), (42, &[5, 4, 4, 5]), (61, &[3, 4]), (76, &[3, 3, 3, 3])],
        (false, 669..=670) => &[(32, &[5]), (42, &[5, 4, 4, 5]), (62, &[3, 3, 4]), (74, &[3, 3, 3, 3])],
        (false, 668) => &[(32, &[5]), (42, &[5, 4, 4, 5]), (62, &[3, 3, 4]), (78, &[3, 3])],
        (false, 667) => &[(40, &[4, 4, 4, 4, 4]), (61, &[3, 4, 4]), (78, &[3, 3])],
        (false, 666) => &[(40, &[4, 3]), (50, &[5, 5]), (61, &[3, 4, 4]), (76, &[3, 3])],
        (false, 665) => &[(32, &[5]), (41, &[4, 3]), (50, &[5, 5]), (61, &[3, 4, 4]), (76, &[3, 3])],
        _ => return cols,
    };
    let mut out = Vec::with_capacity(cols.len());
    let mut src = cols.into_iter().peekable();
    for &(start, steps) in runs {
        while src.peek().is_some_and(|c| c.tprev < start) {
            out.push(src.next().unwrap());
        }
        assert_eq!(src.peek().map(|c| c.tprev), Some(start));
        let mut t = start;
        for &step in steps {
            let limit = match step { 3 => 4, 4 => 6, 5 => 7, _ => unreachable!() };
            out.push(ColSpec {
                tprev: t, ti: t + step, b_step: step, w: 26 + step,
                q0_bits: 22, m_lim: limit, emax: 20, tail: 31,
            });
            t += step;
        }
        while src.peek().is_some_and(|c| c.tprev < t) {
            src.next();
        }
        assert_eq!(src.peek().map(|c| c.tprev), Some(t));
    }
    out.extend(src);
    // Pair adjacent unit columns while the two-bit workspace fits.
    // Leave the payload fault-injection boundaries as unit columns.
    let mut inputs = out.into_iter().peekable();
    let mut plan = Vec::new();
    while let Some(mut c) = inputs.next() {
        let t = c.tprev;
        let last = cap - if payload { 570 } else { 566 };
        if t >= 86 && t <= last && c.b_step == 1 && inputs.peek().is_some_and(|d| d.b_step == 1)
            && !(payload && [95, 96, 106, 107].contains(&t)) {
            let d = inputs.next().unwrap();
            c.b_step = 2;
            c.w = 25;
            c.m_lim = 3;
            c.ti = d.ti;
            c.q0_bits = c.q0_bits.max(d.q0_bits);
            c.emax = c.emax.max(d.emax);
        }
        plan.push(c);
    }
    plan
}

/// Adaptive Payload Schedule (`T1`/`T4`) cleanly parameterized across `Q = 682, 679, 675, 673, 672, 670, 669`!
/// Computes exact `B = 4/3/2` S1.1 2-pass cutoffs under `p_reg = 258` (`l_pad = b_step - 1` across S1.1) so EVERY
/// column stays strictly `<= cap` with maximal `B >= 2` coverage.
pub fn pl_sched_for_cap(cap: usize) -> Vec<ColSpec> {
    // Q664 is exploratory. Q665 and above passed the directed cohorts.
    // Round 6 runs (count, step, width, quotient, limit, valuation ceiling).
    if (664..=673).contains(&cap) {
        let runs: &[(usize, usize, usize, usize, usize, usize)] = match cap {
            673 => &[
                (2, 4, 25, 22, 6, 18), (3, 3, 25, 22, 4, 18), (3, 3, 24, 22, 4, 18),
                (3, 3, 23, 22, 4, 18), (5, 2, 24, 21, 3, 18), (2, 2, 23, 21, 3, 18),
                (1, 1, 16, 21, 1, 18), (1, 2, 23, 21, 3, 18), (2, 2, 22, 21, 3, 19),
                (3, 2, 21, 20, 3, 18), (6, 1, 16, 20, 1, 18), (6, 1, 16, 21, 1, 18),
                (3, 1, 16, 21, 1, 19), (3, 1, 16, 21, 1, 18), (8, 1, 16, 21, 1, 20),
                (1, 1, 16, 20, 1, 18), (3, 1, 16, 20, 1, 19), (7, 1, 16, 20, 1, 18),
                (1, 1, 16, 19, 1, 18), (4, 1, 16, 20, 1, 20), (17, 1, 16, 20, 1, 18),
                (7, 1, 16, 19, 1, 18),
            ],
            672 => &[
                (1, 3, 25, 22, 4, 18), (1, 4, 25, 22, 6, 18), (4, 3, 25, 22, 4, 18),
                (3, 3, 24, 22, 4, 18), (2, 3, 23, 22, 4, 19), (5, 2, 24, 21, 3, 18),
                (4, 2, 23, 21, 3, 18), (2, 2, 22, 21, 3, 19), (3, 2, 21, 20, 3, 18),
                (6, 1, 16, 20, 1, 18), (6, 1, 16, 21, 1, 18), (3, 1, 16, 21, 1, 19),
                (3, 1, 16, 21, 1, 18), (8, 1, 16, 21, 1, 20), (1, 1, 16, 20, 1, 18),
                (3, 1, 16, 20, 1, 19), (7, 1, 16, 20, 1, 18), (1, 1, 16, 19, 1, 18),
                (4, 1, 16, 20, 1, 20), (17, 1, 16, 20, 1, 18), (6, 1, 16, 19, 1, 18),
                (1, 1, 16, 19, 1, 17),
            ],
            671 => &[
                (6, 3, 25, 22, 4, 18), (3, 3, 24, 22, 4, 18), (2, 3, 23, 22, 4, 19),
                (6, 2, 24, 21, 3, 18), (1, 2, 23, 21, 3, 18), (1, 1, 16, 21, 1, 18),
                (2, 2, 22, 21, 3, 18), (2, 2, 21, 21, 3, 19), (3, 2, 21, 20, 3, 18),
                (6, 1, 16, 20, 1, 18), (6, 1, 16, 21, 1, 18), (3, 1, 16, 21, 1, 19),
                (3, 1, 16, 21, 1, 18), (8, 1, 16, 21, 1, 20), (1, 1, 16, 20, 1, 18),
                (3, 1, 16, 20, 1, 19), (7, 1, 16, 20, 1, 18), (1, 1, 16, 19, 1, 18),
                (4, 1, 16, 20, 1, 20), (17, 1, 16, 20, 1, 18), (5, 1, 16, 19, 1, 18),
                (1, 1, 16, 19, 1, 17), (1, 1, 16, 19, 1, 16),
            ],
            670 => &[
                (6, 3, 25, 22, 4, 18), (1, 3, 24, 22, 4, 18), (1, 2, 24, 22, 3, 18),
                (1, 3, 24, 22, 4, 18), (2, 3, 23, 22, 4, 18), (4, 2, 24, 21, 3, 18),
                (4, 2, 23, 21, 3, 18), (2, 2, 22, 21, 3, 18), (2, 2, 21, 21, 3, 19),
                (1, 2, 21, 20, 3, 18), (1, 1, 16, 20, 1, 18), (1, 2, 21, 20, 3, 18),
                (7, 1, 16, 20, 1, 18), (6, 1, 16, 21, 1, 18), (3, 1, 16, 21, 1, 19),
                (3, 1, 16, 21, 1, 18), (8, 1, 16, 21, 1, 20), (1, 1, 16, 20, 1, 18),
                (3, 1, 16, 20, 1, 19), (7, 1, 16, 20, 1, 18), (1, 1, 16, 19, 1, 18),
                (4, 1, 16, 20, 1, 20), (17, 1, 16, 20, 1, 18), (4, 1, 16, 19, 1, 18),
                (1, 1, 16, 19, 1, 17), (1, 1, 16, 19, 1, 16), (1, 1, 16, 19, 1, 15),
            ],
            669 => &[
                (6, 3, 25, 22, 4, 18), (3, 3, 24, 22, 4, 18), (1, 3, 23, 22, 4, 19),
                (1, 2, 24, 21, 3, 19), (4, 2, 24, 21, 3, 18), (4, 2, 23, 21, 3, 18),
                (2, 2, 22, 21, 3, 18), (2, 2, 21, 21, 3, 19), (2, 2, 21, 20, 3, 18),
                (8, 1, 16, 20, 1, 18), (6, 1, 16, 21, 1, 18), (3, 1, 16, 21, 1, 19),
                (3, 1, 16, 21, 1, 18), (8, 1, 16, 21, 1, 20), (1, 1, 16, 20, 1, 18),
                (3, 1, 16, 20, 1, 19), (7, 1, 16, 20, 1, 18), (1, 1, 16, 19, 1, 18),
                (4, 1, 16, 20, 1, 20), (17, 1, 16, 20, 1, 18), (3, 1, 16, 19, 1, 18),
                (1, 1, 16, 19, 1, 17), (1, 1, 16, 19, 1, 16), (2, 1, 16, 19, 1, 15),
            ],
            668 => &[
                (6, 3, 25, 22, 4, 18), (3, 3, 24, 22, 4, 18), (1, 3, 23, 22, 4, 19),
                (1, 2, 24, 21, 3, 19), (4, 2, 24, 21, 3, 18), (4, 2, 23, 21, 3, 18),
                (2, 2, 22, 21, 3, 18), (2, 2, 21, 21, 3, 19), (1, 1, 16, 20, 1, 18),
                (1, 2, 21, 20, 3, 18), (9, 1, 16, 20, 1, 18), (6, 1, 16, 21, 1, 18),
                (3, 1, 16, 21, 1, 19), (3, 1, 16, 21, 1, 18), (8, 1, 16, 21, 1, 20),
                (1, 1, 16, 20, 1, 18), (3, 1, 16, 20, 1, 19), (7, 1, 16, 20, 1, 18),
                (1, 1, 16, 19, 1, 18), (4, 1, 16, 20, 1, 20), (11, 1, 16, 20, 1, 18),
                (1, 1, 16, 21, 1, 18), (5, 1, 16, 20, 1, 18), (2, 1, 16, 19, 1, 18),
                (1, 1, 16, 19, 1, 17), (1, 1, 16, 19, 1, 16), (3, 1, 16, 19, 1, 15),
            ],
            667 => &[
                (6, 3, 25, 22, 4, 18), (2, 3, 24, 22, 4, 18), (1, 2, 24, 21, 3, 18),
                (1, 3, 23, 22, 4, 18), (2, 2, 24, 21, 3, 19), (6, 2, 24, 21, 3, 18),
                (1, 2, 23, 21, 3, 18), (1, 1, 16, 21, 1, 18), (2, 2, 22, 21, 3, 18),
                (2, 2, 21, 21, 3, 19), (1, 2, 21, 20, 3, 18), (10, 1, 16, 20, 1, 18),
                (6, 1, 16, 21, 1, 18), (3, 1, 16, 21, 1, 19), (3, 1, 16, 21, 1, 18),
                (8, 1, 16, 21, 1, 20), (1, 1, 16, 20, 1, 18), (3, 1, 16, 20, 1, 19),
                (7, 1, 16, 20, 1, 18), (1, 1, 16, 19, 1, 18), (4, 1, 16, 20, 1, 20),
                (10, 1, 16, 20, 1, 18), (1, 1, 16, 21, 1, 18), (6, 1, 16, 20, 1, 18),
                (1, 1, 16, 19, 1, 18), (1, 1, 16, 19, 1, 17), (1, 1, 16, 19, 1, 16),
                (3, 1, 16, 19, 1, 15), (1, 1, 16, 18, 1, 15),
            ],
            665 => &[
                (6, 3, 25, 22, 4, 20), (2, 3, 24, 22, 4, 20), (8, 2, 24, 21, 3, 20),
                (4, 2, 23, 21, 3, 20), (2, 2, 22, 21, 3, 20), (2, 2, 21, 21, 3, 20),
                (62, 1, 16, 21, 1, 20), (1, 1, 16, 21, 1, 19), (1, 1, 16, 21, 1, 18),
                (1, 1, 16, 21, 1, 17), (1, 1, 16, 19, 1, 16), (3, 1, 16, 19, 1, 15),
                (1, 1, 16, 18, 1, 15), (1, 1, 16, 17, 1, 15), (1, 1, 16, 16, 1, 15),
            ],
            664 => &[
                (6, 3, 25, 22, 4, 20), (1, 3, 24, 22, 4, 20), (3, 1, 16, 21, 1, 20),
                (8, 2, 24, 21, 3, 20), (4, 2, 23, 21, 3, 20), (2, 2, 22, 21, 3, 20),
                (1, 2, 21, 21, 3, 20), (63, 1, 16, 21, 1, 20), (1, 1, 16, 21, 1, 19),
                (1, 1, 16, 21, 1, 18), (1, 1, 16, 21, 1, 17), (1, 1, 16, 21, 1, 16),
                (3, 1, 16, 19, 1, 15), (1, 1, 16, 18, 1, 15), (1, 1, 16, 17, 1, 15),
                (1, 1, 16, 16, 1, 15), (1, 1, 16, 15, 1, 15),
            ],
            666 => &[
                (6, 3, 25, 22, 4, 18), (2, 3, 24, 22, 4, 18), (2, 2, 24, 21, 3, 18),
                (2, 2, 24, 21, 3, 19), (4, 2, 24, 21, 3, 18), (4, 2, 23, 21, 3, 18),
                (2, 2, 22, 21, 3, 18), (2, 2, 21, 21, 3, 19), (12, 1, 16, 20, 1, 18),
                (6, 1, 16, 21, 1, 18), (3, 1, 16, 21, 1, 19), (3, 1, 16, 21, 1, 18),
                (8, 1, 16, 21, 1, 20), (1, 1, 16, 20, 1, 18), (3, 1, 16, 20, 1, 19),
                (7, 1, 16, 20, 1, 18), (1, 1, 16, 19, 1, 18), (4, 1, 16, 20, 1, 20),
                (9, 1, 16, 20, 1, 18), (1, 1, 16, 21, 1, 18), (7, 1, 16, 20, 1, 18),
                (1, 1, 16, 19, 1, 17), (1, 1, 16, 19, 1, 16), (3, 1, 16, 19, 1, 15),
                (1, 1, 16, 18, 1, 15), (1, 1, 16, 17, 1, 15),
            ],
            _ => unreachable!(),
        };
        let mut cur = 0;
        let mut v = Vec::new();
        for &(count, b_step, w, q0_bits, m_lim, ceiling) in runs {
            for _ in 0..count {
                let emax = tapered_emax_pl(cur, b_step, cap).min(ceiling);
                // The payload must also store the quotient at the
                // active end of a crossing, not only search for it.
                let q0_bits = match (cap, cur) {
                    (665..=673, 119) => q0_bits.max(21),
                    (665..=666, 127) => q0_bits.max(18),
                    _ => q0_bits,
                };
                v.push(ColSpec { tprev: cur, ti: cur + b_step, b_step, w, q0_bits, m_lim, emax, tail: 31 });
                cur += b_step;
            }
        }
        assert_eq!(cur, 128);
        return pair_columns(v, cap, true);
    }
    let mut v = Vec::new();
    let mut cur = 0usize;
    if cap <= 674 {
        // 673/672 Q (also safely bounds 674 Q): B=4 (0..8), B=3 (8..32), B=2 (32..62), B=1 (62..128)
        // (For cap <= 671: shifts B=4 0..4, B=3 4..28, B=2 28..58, B=1 58..128)
        let n_b4 = if cap <= 671 { 1usize } else { 2usize };
        let n_b3 = if cap <= 671 { 8usize } else { 8usize };
        let n_b2 = if cap <= 670 { 14usize } else if cap <= 672 { 14usize } else { 15usize };
        for _ in 0..n_b4 {
            let w = 25;
            let emax = tapered_emax_pl(cur, 4, cap);
            v.push(ColSpec { tprev: cur, ti: cur + 4, b_step: 4, w, q0_bits: 22, m_lim: 6, emax, tail: 31 });
            cur += 4;
        }
        for i in 0..n_b3 {
            let w = if i < 3 { 25 } else if i < 6 { 24 } else { 23 };
            let emax = tapered_emax_pl(cur, 3, cap);
            v.push(ColSpec { tprev: cur, ti: cur + 3, b_step: 3, w, q0_bits: 22, m_lim: 4, emax, tail: 31 });
            cur += 3;
        }
        for i in 0..n_b2 {
            let w = if i < 6 { 24 } else if i < 10 { 23 } else if i < 12 { 22 } else { 21 };
            let q0 = if cur >= 54 { 21 } else { 22 };
            let emax = tapered_emax_pl(cur, 2, cap);
            v.push(ColSpec { tprev: cur, ti: cur + 2, b_step: 2, w, q0_bits: q0, m_lim: 3, emax, tail: 31 });
            cur += 2;
        }
    } else if cap <= 676 {
        // 675/676 Q: B=4 (0..8), B=3 (8..35), B=2 (35..65), B=1 (65..128)
        for _ in 0..2 {
            let w = 25;
            let emax = tapered_emax_pl(cur, 4, cap);
            v.push(ColSpec { tprev: cur, ti: cur + 4, b_step: 4, w, q0_bits: 22, m_lim: 6, emax, tail: 31 });
            cur += 4;
        }
        for i in 0..9 {
            let w = if i < 4 { 25 } else if i < 7 { 24 } else { 23 };
            let emax = tapered_emax_pl(cur, 3, cap);
            v.push(ColSpec { tprev: cur, ti: cur + 3, b_step: 3, w, q0_bits: 22, m_lim: 4, emax, tail: 31 });
            cur += 3;
        }
        for i in 0..15 {
            let w = if i < 7 { 24 } else if i < 11 { 23 } else if i < 13 { 22 } else { 21 };
            let q0 = if cur >= 57 { 21 } else { 22 };
            let emax = tapered_emax_pl(cur, 2, cap);
            v.push(ColSpec { tprev: cur, ti: cur + 2, b_step: 2, w, q0_bits: q0, m_lim: 3, emax, tail: 31 });
            cur += 2;
        }
    } else if cap <= 680 {
        // 679/678 Q: B=4 (0..12), B=3 (12..39), B=2 (39..69), B=1 (69..128)
        for i in 0..3 {
            let w = if i < 2 { 26 } else { 25 };
            let emax = tapered_emax_pl(cur, 4, cap);
            v.push(ColSpec { tprev: cur, ti: cur + 4, b_step: 4, w, q0_bits: 22, m_lim: 6, emax, tail: 31 });
            cur += 4;
        }
        for i in 0..9 {
            let w = if i < 4 { 25 } else if i < 8 { 24 } else { 23 };
            let emax = tapered_emax_pl(cur, 3, cap);
            v.push(ColSpec { tprev: cur, ti: cur + 3, b_step: 3, w, q0_bits: 22, m_lim: 4, emax, tail: 31 });
            cur += 3;
        }
        for i in 0..15 {
            let w = if i < 7 { 24 } else if i < 11 { 23 } else if i < 13 { 22 } else { 21 };
            let q0 = if cur >= 60 { 21 } else { 22 };
            let emax = tapered_emax_pl(cur, 2, cap);
            v.push(ColSpec { tprev: cur, ti: cur + 2, b_step: 2, w, q0_bits: q0, m_lim: 3, emax, tail: 31 });
            cur += 2;
        }
    } else {
        // 682 Q: B=4 (0..16), B=3 (16..43), B=2 (43..73), B=1 (73..128)
        for i in 0..4 {
            let w = if i < 2 { 26 } else { 25 };
            let emax = tapered_emax_pl(cur, 4, cap);
            v.push(ColSpec { tprev: cur, ti: cur + 4, b_step: 4, w, q0_bits: 22, m_lim: 6, emax, tail: 31 });
            cur += 4;
        }
        for i in 0..9 {
            let w = if i < 4 { 25 } else if i < 8 { 24 } else { 23 };
            let emax = tapered_emax_pl(cur, 3, cap);
            v.push(ColSpec { tprev: cur, ti: cur + 3, b_step: 3, w, q0_bits: 22, m_lim: 4, emax, tail: 31 });
            cur += 3;
        }
        for i in 0..15 {
            let w = if i < 7 { 24 } else if i < 11 { 23 } else if i < 13 { 22 } else { 21 };
            let q0 = if cur >= 64 { 21 } else { 22 };
            let emax = tapered_emax_pl(cur, 2, cap);
            v.push(ColSpec { tprev: cur, ti: cur + 2, b_step: 2, w, q0_bits: q0, m_lim: 3, emax, tail: 31 });
            cur += 2;
        }
    }
    while cur < 128 {
        // Cap q0 on last cols so upd_l (652 + q0 with tuck_ej) stays strictly <= cap!
        let q0_top = cap.saturating_sub(652).clamp(17, 19);
        let q0 = if cur < 121 { 21 } else if cur < 125 { 20.min(cap.saturating_sub(652 - (127 - cur)).max(18)) } else { q0_top };
        let emax = tapered_emax_pl(cur, 1, cap);
        v.push(ColSpec { tprev: cur, ti: cur + 1, b_step: 1, w: 16, q0_bits: q0, m_lim: 1, emax, tail: 31 });
        cur += 1;
    }
    assert_eq!(cur, 128);
    v
}

/// Adaptive No-Payload Schedule (`T2`/`T3`) cleanly parameterized across `Q = 682..669`!
pub fn inv_sched_for_cap(cap: usize) -> Vec<ColSpec> {
    // Q664 is exploratory. Q665 and above passed the directed cohorts.
    // Round 6 runs (count, step, width, quotient, limit, valuation ceiling).
    if (664..=673).contains(&cap) {
        let runs: &[(usize, usize, usize, usize, usize, usize)] = match cap {
            673 => &[
                (2, 5, 28, 22, 7, 18), (3, 6, 29, 22, 9, 18), (4, 5, 28, 22, 7, 18),
                (1, 4, 26, 22, 6, 18), (1, 4, 25, 22, 6, 18), (1, 3, 25, 22, 4, 18),
                (1, 3, 24, 22, 4, 18), (1, 2, 24, 20, 3, 18), (2, 2, 23, 21, 3, 18),
                (2, 2, 22, 21, 3, 18), (2, 1, 16, 21, 1, 18), (3, 1, 16, 21, 1, 19),
                (3, 1, 16, 21, 1, 18), (8, 1, 16, 21, 1, 20), (1, 1, 16, 20, 1, 18),
                (3, 1, 16, 20, 1, 19), (7, 1, 16, 20, 1, 18), (1, 1, 16, 19, 1, 18),
                (4, 1, 16, 20, 1, 20), (6, 1, 16, 20, 1, 18), (2, 1, 16, 21, 1, 18),
                (1, 1, 16, 20, 1, 18), (1, 1, 16, 21, 1, 18), (5, 1, 16, 20, 1, 18),
                (2, 1, 16, 21, 1, 18), (7, 1, 16, 20, 1, 18),
            ],
            672 => &[
                (1, 5, 28, 22, 7, 18), (1, 6, 29, 22, 9, 18), (3, 5, 28, 22, 7, 18),
                (2, 5, 28, 22, 7, 19), (2, 5, 28, 22, 7, 18), (1, 4, 26, 22, 6, 18),
                (1, 4, 25, 22, 6, 19), (1, 3, 25, 22, 4, 19), (1, 3, 24, 22, 4, 18),
                (2, 2, 24, 20, 3, 18), (2, 2, 23, 20, 3, 18), (1, 2, 22, 21, 3, 18),
                (4, 1, 16, 21, 1, 18), (3, 1, 16, 21, 1, 19), (3, 1, 16, 21, 1, 18),
                (8, 1, 16, 21, 1, 20), (1, 1, 16, 20, 1, 18), (3, 1, 16, 20, 1, 19),
                (7, 1, 16, 20, 1, 18), (1, 1, 16, 19, 1, 18), (4, 1, 16, 20, 1, 20),
                (5, 1, 16, 20, 1, 18), (2, 1, 16, 21, 1, 18), (1, 1, 16, 20, 1, 18),
                (1, 1, 16, 21, 1, 18), (5, 1, 16, 20, 1, 18), (2, 1, 16, 21, 1, 18),
                (8, 1, 16, 20, 1, 18),
            ],
            671 => &[
                (1, 5, 28, 22, 7, 18), (1, 6, 29, 22, 9, 18), (1, 5, 28, 22, 7, 18),
                (1, 6, 29, 22, 9, 18), (4, 5, 28, 22, 7, 18), (1, 4, 27, 22, 6, 18),
                (1, 4, 26, 22, 6, 18), (1, 4, 25, 22, 6, 19), (1, 3, 25, 22, 4, 19),
                (1, 3, 24, 22, 4, 18), (1, 1, 16, 20, 1, 18), (1, 2, 24, 20, 3, 18),
                (1, 1, 16, 21, 1, 18), (2, 2, 23, 21, 3, 18), (1, 2, 22, 21, 3, 18),
                (4, 1, 16, 21, 1, 18), (3, 1, 16, 21, 1, 19), (3, 1, 16, 21, 1, 18),
                (8, 1, 16, 21, 1, 20), (1, 1, 16, 20, 1, 18), (3, 1, 16, 20, 1, 19),
                (7, 1, 16, 20, 1, 18), (1, 1, 16, 19, 1, 18), (4, 1, 16, 20, 1, 20),
                (4, 1, 16, 20, 1, 18), (2, 1, 16, 21, 1, 18), (1, 1, 16, 20, 1, 18),
                (1, 1, 16, 21, 1, 18), (5, 1, 16, 20, 1, 18), (2, 1, 16, 21, 1, 18),
                (9, 1, 16, 20, 1, 18),
            ],
            670 => &[
                (1, 5, 28, 22, 7, 18), (1, 6, 29, 22, 9, 18), (1, 5, 28, 22, 7, 18),
                (1, 6, 29, 22, 9, 18), (1, 5, 28, 22, 7, 19), (3, 5, 28, 22, 7, 18),
                (1, 4, 27, 22, 6, 18), (1, 4, 26, 22, 6, 18), (1, 3, 25, 22, 4, 18),
                (1, 3, 24, 22, 4, 18), (2, 2, 24, 20, 3, 18), (3, 2, 23, 20, 3, 18),
                (2, 1, 16, 20, 1, 18), (6, 1, 16, 21, 1, 18), (3, 1, 16, 21, 1, 19),
                (3, 1, 16, 21, 1, 18), (8, 1, 16, 21, 1, 20), (1, 1, 16, 20, 1, 18),
                (3, 1, 16, 20, 1, 19), (7, 1, 16, 20, 1, 18), (1, 1, 16, 19, 1, 18),
                (4, 1, 16, 20, 1, 20), (3, 1, 16, 20, 1, 18), (2, 1, 16, 21, 1, 18),
                (1, 1, 16, 20, 1, 18), (1, 1, 16, 21, 1, 18), (5, 1, 16, 20, 1, 18),
                (2, 1, 16, 21, 1, 18), (1, 1, 16, 20, 1, 18), (1, 1, 16, 21, 1, 18),
                (3, 1, 16, 20, 1, 18), (5, 1, 16, 21, 1, 18),
            ],
            669 => &[
                (1, 5, 28, 22, 7, 18), (1, 6, 29, 22, 9, 18), (1, 5, 28, 22, 7, 18),
                (1, 6, 29, 22, 9, 18), (4, 5, 28, 22, 7, 18), (1, 4, 27, 22, 6, 18),
                (1, 4, 26, 22, 6, 18), (1, 3, 25, 22, 4, 18), (1, 3, 24, 22, 4, 18),
                (2, 2, 24, 20, 3, 18), (1, 2, 23, 21, 3, 18), (1, 1, 16, 20, 1, 18),
                (1, 1, 16, 21, 1, 18), (1, 2, 23, 21, 3, 18), (2, 1, 16, 20, 1, 18),
                (6, 1, 16, 21, 1, 18), (3, 1, 16, 21, 1, 19), (3, 1, 16, 21, 1, 18),
                (8, 1, 16, 21, 1, 20), (1, 1, 16, 20, 1, 18), (3, 1, 16, 20, 1, 19),
                (7, 1, 16, 20, 1, 18), (1, 1, 16, 19, 1, 18), (4, 1, 16, 20, 1, 20),
                (2, 1, 16, 20, 1, 18), (2, 1, 16, 21, 1, 18), (1, 1, 16, 20, 1, 18),
                (1, 1, 16, 21, 1, 18), (5, 1, 16, 20, 1, 18), (2, 1, 16, 21, 1, 18),
                (1, 1, 16, 20, 1, 18), (1, 1, 16, 21, 1, 18), (4, 1, 16, 20, 1, 18),
                (4, 1, 16, 21, 1, 18), (1, 1, 16, 21, 1, 17),
            ],
            668 => &[
                (1, 5, 28, 22, 7, 18), (1, 6, 29, 22, 9, 18), (1, 5, 28, 22, 7, 18),
                (1, 6, 29, 22, 9, 19), (4, 5, 28, 22, 7, 18), (1, 4, 27, 22, 6, 18),
                (1, 4, 26, 22, 6, 18), (1, 3, 25, 22, 4, 18), (1, 3, 24, 22, 4, 18),
                (2, 2, 24, 20, 3, 18), (1, 2, 23, 20, 3, 18), (1, 1, 16, 21, 1, 18),
                (5, 1, 16, 20, 1, 18), (6, 1, 16, 21, 1, 18), (3, 1, 16, 21, 1, 19),
                (3, 1, 16, 21, 1, 18), (8, 1, 16, 21, 1, 20), (1, 1, 16, 20, 1, 18),
                (3, 1, 16, 20, 1, 19), (7, 1, 16, 20, 1, 18), (1, 1, 16, 19, 1, 18),
                (4, 1, 16, 20, 1, 20), (1, 1, 16, 20, 1, 18), (2, 1, 16, 21, 1, 18),
                (1, 1, 16, 20, 1, 18), (1, 1, 16, 21, 1, 18), (5, 1, 16, 20, 1, 18),
                (2, 1, 16, 21, 1, 18), (1, 1, 16, 20, 1, 18), (1, 1, 16, 21, 1, 18),
                (5, 1, 16, 20, 1, 18), (3, 1, 16, 21, 1, 18), (1, 1, 16, 21, 1, 17),
                (1, 1, 16, 21, 1, 16),
            ],
            667 => &[
                (5, 5, 28, 22, 7, 18), (2, 5, 28, 22, 7, 19), (1, 5, 28, 22, 7, 18),
                (1, 4, 27, 22, 6, 18), (3, 3, 25, 22, 4, 18), (1, 3, 24, 22, 4, 18),
                (1, 1, 16, 20, 1, 18), (1, 2, 24, 20, 3, 18), (1, 1, 16, 21, 1, 18),
                (1, 1, 16, 20, 1, 18), (1, 1, 16, 21, 1, 18), (6, 1, 16, 20, 1, 18),
                (6, 1, 16, 21, 1, 18), (3, 1, 16, 21, 1, 19), (3, 1, 16, 21, 1, 18),
                (8, 1, 16, 21, 1, 20), (1, 1, 16, 20, 1, 18), (3, 1, 16, 20, 1, 19),
                (7, 1, 16, 20, 1, 18), (1, 1, 16, 19, 1, 18), (4, 1, 16, 20, 1, 20),
                (2, 1, 16, 21, 1, 18), (1, 1, 16, 20, 1, 18), (1, 1, 16, 21, 1, 18),
                (5, 1, 16, 20, 1, 18), (2, 1, 16, 21, 1, 18), (1, 1, 16, 20, 1, 18),
                (1, 1, 16, 21, 1, 18), (6, 1, 16, 20, 1, 18), (2, 1, 16, 21, 1, 18),
                (1, 1, 16, 21, 1, 17), (1, 1, 16, 21, 1, 16), (1, 1, 16, 21, 1, 15),
            ],
            665 => &[
                (1, 5, 28, 22, 7, 20), (1, 6, 29, 22, 9, 20), (1, 5, 28, 22, 7, 20),
                (1, 6, 29, 22, 9, 20), (3, 5, 28, 22, 7, 20), (2, 4, 27, 22, 6, 20),
                (1, 3, 25, 22, 4, 20), (4, 2, 24, 21, 3, 20), (65, 1, 16, 21, 1, 20),
                (1, 1, 16, 21, 1, 19), (1, 1, 16, 21, 1, 18), (1, 1, 16, 21, 1, 17),
                (1, 1, 16, 21, 1, 16), (3, 1, 16, 21, 1, 15),
            ],
            664 => &[
                (1, 5, 28, 22, 7, 20), (1, 6, 29, 22, 9, 20), (1, 5, 28, 22, 7, 20),
                (1, 6, 29, 22, 9, 20), (3, 5, 28, 22, 7, 20), (1, 4, 27, 22, 6, 20),
                (4, 1, 16, 21, 1, 20), (1, 3, 25, 22, 4, 20), (4, 2, 24, 21, 3, 20),
                (64, 1, 16, 21, 1, 20), (1, 1, 16, 21, 1, 19), (1, 1, 16, 21, 1, 18),
                (1, 1, 16, 21, 1, 17), (1, 1, 16, 21, 1, 16), (4, 1, 16, 21, 1, 15),
            ],
            666 => &[
                (5, 5, 28, 22, 7, 18), (2, 5, 28, 22, 7, 19), (1, 5, 28, 22, 7, 18),
                (1, 4, 27, 22, 6, 18), (3, 3, 25, 22, 4, 18), (1, 2, 24, 21, 3, 18),
                (1, 1, 16, 21, 1, 18), (1, 2, 24, 20, 3, 18), (1, 1, 16, 21, 1, 18),
                (1, 1, 16, 20, 1, 18), (1, 1, 16, 21, 1, 18), (1, 1, 16, 20, 1, 18),
                (1, 1, 16, 21, 1, 18), (5, 1, 16, 20, 1, 18), (6, 1, 16, 21, 1, 18),
                (3, 1, 16, 21, 1, 19), (3, 1, 16, 21, 1, 18), (8, 1, 16, 21, 1, 20),
                (1, 1, 16, 20, 1, 18), (3, 1, 16, 20, 1, 19), (7, 1, 16, 20, 1, 18),
                (1, 1, 16, 19, 1, 18), (3, 1, 16, 20, 1, 20), (1, 1, 16, 21, 1, 20),
                (1, 1, 16, 21, 1, 18), (1, 1, 16, 20, 1, 18), (1, 1, 16, 21, 1, 18),
                (5, 1, 16, 20, 1, 18), (2, 1, 16, 21, 1, 18), (1, 1, 16, 20, 1, 18),
                (1, 1, 16, 21, 1, 18), (7, 1, 16, 20, 1, 18), (1, 1, 16, 21, 1, 18),
                (1, 1, 16, 21, 1, 17), (1, 1, 16, 21, 1, 16), (2, 1, 16, 21, 1, 15),
            ],
            _ => unreachable!(),
        };
        let mut cur = 0;
        let mut v = Vec::new();
        for &(count, b_step, w, q0_bits, m_lim, ceiling) in runs {
            for _ in 0..count {
                let emax = tapered_emax_inv(cur, b_step, cap).min(ceiling);
                // INV must retain the 21-bit quotient throughout a 100 -> 120 crossing.
                let q0_bits = if cap >= 665 && (100..120).contains(&cur) {
                    q0_bits.max(21)
                } else { q0_bits };
                v.push(ColSpec { tprev: cur, ti: cur + b_step, b_step, w, q0_bits, m_lim, emax, tail: 31 });
                cur += b_step;
            }
        }
        assert_eq!(cur, 128);
        return pair_columns(v, cap, false);
    }
    let mut v = Vec::new();
    let mut cur = 0usize;
    let n_b6 = if cap <= 674 { 3usize } else { 4usize };
    for _ in 0..n_b6 {
        let emax = tapered_emax_inv(cur, 6, cap);
        v.push(ColSpec { tprev: cur, ti: cur + 6, b_step: 6, w: 29, q0_bits: 22, m_lim: 9, emax, tail: 31 });
        cur += 6;
    }
    let n_b5 = if cap <= 674 { 4usize } else { 4usize };
    for _ in 0..n_b5 {
        let emax = tapered_emax_inv(cur, 5, cap);
        v.push(ColSpec { tprev: cur, ti: cur + 5, b_step: 5, w: 28, q0_bits: 22, m_lim: 7, emax, tail: 31 });
        cur += 5;
    }
    if cap <= 674 {
        // 673/672 Q: B=6 (0..18), B=5 (18..38), B=4 (38..54), B=3 (54..60), B=2 (60..70), B=1 (70..128)
        let n_b4 = if cap <= 670 { 3usize } else { 4usize };
        let n_b3 = 2usize;
        let n_b2 = if cap <= 671 { 4usize } else { 5usize };
        for i in 0..n_b4 {
            let w = if i < 2 { 27 } else if i == 2 { 26 } else { 25 };
            let emax = tapered_emax_inv(cur, 4, cap);
            v.push(ColSpec { tprev: cur, ti: cur + 4, b_step: 4, w, q0_bits: 22, m_lim: 6, emax, tail: 31 });
            cur += 4;
        }
        for i in 0..n_b3 {
            let w = if i == 0 { 25 } else { 24 };
            let emax = tapered_emax_inv(cur, 3, cap);
            v.push(ColSpec { tprev: cur, ti: cur + 3, b_step: 3, w, q0_bits: 22, m_lim: 4, emax, tail: 31 });
            cur += 3;
        }
        for i in 0..n_b2 {
            let w = if i < 2 { 24 } else if i < 4 { 23 } else { 22 };
            let emax = tapered_emax_inv(cur, 2, cap);
            v.push(ColSpec { tprev: cur, ti: cur + 2, b_step: 2, w, q0_bits: 21, m_lim: 3, emax, tail: 31 });
            cur += 2;
        }
    } else if cap <= 676 {
        // 675/676 Q: B=6 (0..24), B=5 (24..44), B=4 (44..56), B=3 (56..62), B=2 (62..72), B=1 (72..128)
        for i in 0..3 {
            let w = if i < 2 { 27 } else { 26 };
            let emax = tapered_emax_inv(cur, 4, cap);
            v.push(ColSpec { tprev: cur, ti: cur + 4, b_step: 4, w, q0_bits: 22, m_lim: 6, emax, tail: 31 });
            cur += 4;
        }
        for i in 0..2 {
            let w = if i == 0 { 25 } else { 24 };
            let emax = tapered_emax_inv(cur, 3, cap);
            v.push(ColSpec { tprev: cur, ti: cur + 3, b_step: 3, w, q0_bits: 22, m_lim: 4, emax, tail: 31 });
            cur += 3;
        }
        for i in 0..5 {
            let w = if i < 2 { 24 } else if i < 4 { 23 } else { 22 };
            let emax = tapered_emax_inv(cur, 2, cap);
            v.push(ColSpec { tprev: cur, ti: cur + 2, b_step: 2, w, q0_bits: 21, m_lim: 3, emax, tail: 31 });
            cur += 2;
        }
    } else if cap <= 680 {
        // 679/678 Q: B=4 (44..60), B=3 (60..72), B=2 (72..76), B=1 (76..128) — keeps w0 >= 24 on ALL B=2 cols!
        for i in 0..4 {
            let w = if i < 2 { 27 } else if i == 2 { 26 } else { 25 };
            let emax = tapered_emax_inv(cur, 4, cap);
            v.push(ColSpec { tprev: cur, ti: cur + 4, b_step: 4, w, q0_bits: 22, m_lim: 6, emax, tail: 31 });
            cur += 4;
        }
        for i in 0..4 {
            let w = if i < 2 { 25 } else if i == 2 { 24 } else { 23 };
            let emax = tapered_emax_inv(cur, 3, cap);
            v.push(ColSpec { tprev: cur, ti: cur + 3, b_step: 3, w, q0_bits: 22, m_lim: 4, emax, tail: 31 });
            cur += 3;
        }
        for i in 0..2 {
            let w = if i == 0 { 23 } else { 22 };
            let emax = tapered_emax_inv(cur, 2, cap);
            v.push(ColSpec { tprev: cur, ti: cur + 2, b_step: 2, w, q0_bits: 21, m_lim: 3, emax, tail: 31 });
            cur += 2;
        }
    } else {
        // 682 Q: B=4 (44..64), B=3 (64..73), B=2 (73..79), B=1 (79..128) — keeps w0 >= 24 on ALL B=2 cols!
        for i in 0..5 {
            let w = if i < 3 { 27 } else if i == 3 { 26 } else { 25 };
            let emax = tapered_emax_inv(cur, 4, cap);
            v.push(ColSpec { tprev: cur, ti: cur + 4, b_step: 4, w, q0_bits: 22, m_lim: 6, emax, tail: 31 });
            cur += 4;
        }
        for i in 0..3 {
            let w = if i < 2 { 25 } else { 24 };
            let emax = tapered_emax_inv(cur, 3, cap);
            v.push(ColSpec { tprev: cur, ti: cur + 3, b_step: 3, w, q0_bits: 22, m_lim: 4, emax, tail: 31 });
            cur += 3;
        }
        for i in 0..3 {
            let w = if i < 2 { 23 } else { 22 };
            let emax = tapered_emax_inv(cur, 2, cap);
            v.push(ColSpec { tprev: cur, ti: cur + 2, b_step: 2, w, q0_bits: 21, m_lim: 3, emax, tail: 31 });
            cur += 2;
        }
    }
    while cur < 128 {
        let q0 = if cur < 122 { 21 } else { 20 };
        let emax = tapered_emax_inv(cur, 1, cap);
        v.push(ColSpec { tprev: cur, ti: cur + 1, b_step: 1, w: 16, q0_bits: q0, m_lim: 1, emax, tail: 31 });
        cur += 1;
    }
    assert_eq!(cur, 128);
    v
}

#[inline]
pub fn pl_sched_q682() -> Vec<ColSpec> {
    pl_sched_for_cap(lehmer_q_cap().min(682))
}

#[inline]
pub fn inv_sched_q682() -> Vec<ColSpec> {
    inv_sched_for_cap(lehmer_q_cap().min(682))
}

#[inline]
pub fn pl_sched_q679() -> Vec<ColSpec> {
    pl_sched_for_cap(lehmer_q_cap().min(679))
}

#[inline]
pub fn inv_sched_q679() -> Vec<ColSpec> {
    inv_sched_for_cap(lehmer_q_cap().min(679))
}

#[inline]
pub fn pl_sched_q675() -> Vec<ColSpec> {
    pl_sched_for_cap(lehmer_q_cap().min(675))
}

#[inline]
pub fn inv_sched_q675() -> Vec<ColSpec> {
    inv_sched_for_cap(lehmer_q_cap().min(675))
}

#[inline]
pub fn pl_sched_q673() -> Vec<ColSpec> {
    pl_sched_for_cap(lehmer_q_cap().min(673))
}

#[inline]
pub fn inv_sched_q673() -> Vec<ColSpec> {
    inv_sched_for_cap(lehmer_q_cap().min(673))
}

/// Lever 4b (`L4b`): Hoisted `TieMode::Step0ExternalAndUncompute(kp)` Step 0 for `H_pl^{-1}` (`tprev <= 20 < ti`).
///
/// Attribution: Built on solver `dvvord` (`1f9783a7`), collaborating-fleet `exact-v5` (`dea835b`) &
/// `sub720-structural.patch`, Lever L1+L2, and L3 (fixing the `700 Q` / `701 Q`
/// `H_pl^{-1}` tie-probe spike caught in the L1+L2+L3+L4 merged smoke).
///
/// Why the original `step0_predict_and_advance_pl` spiked to `701 Q` at `tprev = 20, ti = 23`:
///   `low_euclid_parity_probe(w = 20)` (`126 Q` scratch) ran inside `step0_payload_advance` while
///   `q0(23)`, `l_pad_local(2)`, and `p_pl(4)` were all live (`546 + 29 + 126 = 701 Q`).
///
/// Exact hoisted schedule (100% mathematically identical on every input, 0 accuracy change):
///   1. Predict `q0` -> compute `step0_ok` -> erase & FREE `q0` (`live -> 546 Q`).
///   2. Run `step0_payload_advance` with `TieMode::ExternalParity(kp)` (reads `kp`, updates `(d, L)`,
///      leaves `(y_base, q_reg[..b_len])` untouched) -> FREE `p_pl`, `d_extra`, `l_pad_local` (`live -> 546 Q`).
///   3. Uncompute `kp -> |0>` via `low_euclid_parity_probe` with ZERO `q0` / `l_pad_local` / `e_j` live:
///      at `tprev = 20, ti = 23`, `p_lp(1)` + `low_euclid_parity_probe(126)` -> peak **`673 Q` (EC_ADD) / `672 Q` (T1)**!
///   4. Re-allocate `q0`, predict gated by `Some(step0_ok)`, advance `(y_full, q_reg)` via
///      `div_rem_nr_inv_zero_q` (simultaneously erasing `q0 -> |0>`), `cswap_regs`, and FREE `q0`.
pub fn step0_external_and_uncompute_pl(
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
    kp: QubitId,
    c0: QubitId,
    h: QubitId,
    dirty_l: &[QubitId],
) {
    let cap = lehmer_q_cap();
    let audit = lehmer_peak_audit();
    let b_len = tprev.max(1);
    let b_step = ti - tprev;
    let a_len = 256 - tprev;
    let g0 = 2usize;
    let nr_res = 9usize;
    let y_ovf_step0: &[QubitId] = y_ovf_ext.unwrap_or(&q_reg[tprev..ti]);

    // Phase 1: Compute `step0_ok` and IMMEDIATELY uncompute & free `q0`!
    let pk_p1;
    {
        if audit { b.reset_local_peak(); }
        let q0 = b.alloc_n(q0_bits);
        {
            let p_q0 = b.alloc_n(extra_pool(b, cap, nr_res + 2 * (w + g0), 256));
            step0_predict_q0(b, r_reg, y_base, &q_reg[..b_len], w, &q0, None, false, c0, h, &p_q0, p_reg);
            b.free_n(&p_q0);
        }
        {
            let p_ck = b.alloc_n(extra_pool(b, cap, 5, 256));
            check_t_next0_fits_inplace(b, y_base, y_ovf_step0, &q_reg[..b_len], &q0, ti, step0_ok, c0, h, &p_ck, p_reg);
            b.free_n(&p_ck);
        }
        {
            let p_q0 = b.alloc_n(extra_pool(b, cap, nr_res + 2 * (w + g0), 256));
            step0_predict_q0(b, r_reg, y_base, &q_reg[..b_len], w, &q0, None, true, c0, h, &p_q0, p_reg);
            b.free_n(&p_q0);
        }
        pk_p1 = if audit { b.reset_local_peak() } else { 0 };
        b.free_n(&q0);
    }

    // Phase 2: Execute Step 0 payload using `TieMode::ExternalParity(kp)` (ZERO `q0` live; does NOT call low_euclid_parity_probe!).
    let pk_p2;
    {
        if audit { b.reset_local_peak(); }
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
        let res_pl = (q0_bits + lzt_max + 2).max(lzt_max + 9);
        let p_pl = b.alloc_n(extra_pool(b, cap, res_pl, 256).max(4));
        step0_payload_advance(
            b, r_reg, y_base, &q_reg[..b_len], p_reg, l_pad_ref,
            tprev, ti, q0_bits, step0_ok, sign_lane, TieMode::ExternalParity(kp),
            c0, h, &p_pl, &dirty_d, dirty_l,
        );
        pk_p2 = if audit { b.reset_local_peak() } else { 0 };
        b.free_n(&p_pl);
        b.free_n(&d_extra);
        b.free_n(&l_pad_local);
    }

    // Phase 3: Hoisted `low_euclid_parity_probe` to uncompute `kp -> |0>` with ZERO `q0`, ZERO `l_pad_local`, ZERO `e_j` live!
    let pk_p3;
    {
        if audit { b.reset_local_peak(); }
        let max_steps = if b_len <= 8 { 12usize } else if b_len <= 15 { 21usize } else if b_len <= 16 { 22usize } else { 24usize };
        let lp_base = 5 * b_len + max_steps + 2;
        // Reserve full `lp_base + (b_len + 2)` so extra_pool never exceeds `cap`; `.max(1)` provides `g_and = pool[0]` for `div_rem_fixed`.
        let p_lp = b.alloc_n(extra_pool(b, cap, lp_base + b_len + 2, 32).max(1));
        low_euclid_parity_probe(b, &q_reg[..b_len], y_base, kp, c0, h, &p_lp, dirty_l);
        pk_p3 = if audit { b.reset_local_peak() } else { 0 };
        b.free_n(&p_lp);
    }

    // Phase 4: Re-allocate `q0`, predict gated by `Some(step0_ok)`, advance `(y, q)` via `div_rem_nr_inv_zero_q` (erases `q0`), and free `q0`!
    let pk_p4;
    {
        if audit { b.reset_local_peak(); }
        let q0 = b.alloc_n(q0_bits);
        {
            let p_q0 = b.alloc_n(extra_pool(b, cap, nr_res + 2 * (w + g0), 256));
            step0_predict_q0(b, r_reg, y_base, &q_reg[..b_len], w, &q0, Some(step0_ok), false, c0, h, &p_q0, p_reg);
            b.free_n(&p_q0);
        }
        {
            let y_ovf_local = if y_ovf_ext.is_none() { b.alloc_n(b_step) } else { vec![] };
            let y_ovf_ref: &[QubitId] = y_ovf_ext.unwrap_or(&y_ovf_local);
            let mut y_full: Vec<QubitId> = Vec::with_capacity(ti);
            y_full.extend_from_slice(y_base);
            y_full.extend_from_slice(y_ovf_ref);
            let p_adv = b.alloc_n(extra_pool(b, cap, 0, 256).max(1));
            div_rem_nr_inv_zero_q(b, &y_full, &q_reg[..b_len], &q0, Some(step0_ok), c0, h, &p_adv, p_reg);
            cswap_regs(b, step0_ok, &y_full, q_reg);
            b.free_n(&p_adv);
            b.free_n(&y_ovf_local);
        }
        pk_p4 = if audit { b.reset_local_peak() } else { 0 };
        b.free_n(&q0);
    }

    if audit {
        eprintln!(
            "  [AUDIT L4b_EXT_UNCOMP t={}->{} q0={}] p1={} p2={} p3_lp={} p4={}",
            tprev, ti, q0_bits, pk_p1, pk_p2, pk_p3, pk_p4
        );
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use super::super::lehmer_inv::top_prod_acc_signed;
    use super::super::frogdrop_sched::{p, N};
    use super::super::lehmer_pl::{
        f_self_dual_pl, h_col_256, h_col_pl_mode, inv_sched_q715, pl_sched_q715,
        point_add_lehmer_pair, set_lehmer_no_pool, set_lehmer_q_cap,
    };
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

    fn get_pl(w: &[u64], p_reg: &[QubitId], shot: usize, a_len: usize, l_len: usize) -> (N, N, bool) {
        let d = get_n(w, &p_reg[0..a_len], shot);
        let mut l_abs = N::ZERO;
        for k in 0..l_len {
            if (w[p_reg[256 - k].0 as usize] >> shot) & 1 == 1 {
                l_abs |= N::from(1u64) << k;
            }
        }
        let l_neg = ((w[p_reg[257].0 as usize] >> shot) & 1) == 1;
        (d, l_abs, l_neg)
    }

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

    struct B1Case {
        // Post-Step-0 state at tprev = 127 -> ti = 128:
        r_in: N,
        y_in: N,       // < 2^127 (t_{j-1} if !s0, t_j if s0)
        q_in: N,       // < 2^128 (t_j if !s0, t_{j+1} >= 2^127 if s0)
        step0_ok: u64,
        sl_in: u64,
        // Two independent random payloads (dy0, dy1) for dual-dirty testing on p_reg!
        d_in: [N; 2],
        la_in: [N; 2],
        ln_in: [bool; 2],
        // Expected exit state:
        r_out: N,
        y_out: N,
        q_out: N,
        sl_out: u64,
        d_out: [N; 2],
        la_out: [N; 2],
        ln_out: [bool; 2],
        mp_exp: u64,
        ebit_exp: [u64; 2],
        max_v2: usize,
        dirty259: [N; 2],
    }

    fn sample_64_b1_cases(seed: u64) -> Vec<B1Case> {
        let pp = p();
        let mut rng = Rng::new(seed);
        let tprev = 127usize;
        let lim_prev = N::from(1u64) << tprev;
        let lim_ti = N::from(1u64) << (tprev + 1);
        let mut cases = Vec::with_capacity(64);
        let (mut n_inact, mut n_mp0, mut n_mp1_e0, mut n_mp1_e1, mut n_hiv2) = (0usize, 0, 0, 0, 0);

        while cases.len() < 64 {
            let mut xr = rng.below(256);
            if xr.is_zero() || xr >= pp { continue; }
            if xr > (pp >> 1) { xr = pp - xr; }
            let (r, t) = euclid_walk(xr, pp);
            let nn = r.len() - 1;
            let mut j = 1usize;
            while j + 1 < nn && t[j + 1] < lim_prev { j += 1; }
            if j + 2 >= nn { continue; }
            // Check Step 0 activity at boundary tprev = 127 -> ti = 128:
            // Active iff t_{j+1} < 2^{128} (since t_j < 2^{127} <= t_{j+1}!).
            let s0 = t[j + 1] < lim_ti;
            let (r_in, y_in, q_in, j_post_s0, sl_in) = if s0 {
                // After Step 0: (r_j, t_j, t_{j+1}), payload at step j+1 (after step j), sign_lane = (j-1)&1 before step0 flip!
                (r[j], t[j], t[j + 1], j + 1, ((j - 1) & 1) as u64)
            } else {
                // Inactive: Step 0 NO-OP -> (r_j, t_{j-1}, t_j), payload at step j, sign_lane = (j-1)&1
                (r[j], t[j - 1], t[j], j, ((j - 1) & 1) as u64)
            };
            let mp = s0 && t[j + 2] < lim_ti;
            let j_end = if !s0 { j } else if !mp { j + 1 } else { j + 2 };
            let r_out = r[j_end];
            let y_out = t[j_end - 1];
            let q_out = t[j_end];
            let sl_out = ((j_end - 1) & 1) as u64;

            // Check v2 of t_{j_end} and t_j (for map_cp) <= 18 so exact at emax >= 19!
            let tz = |x: &N| -> usize {
                let mut k = 0usize;
                while k < 128 && !x.bit(k) { k += 1; }
                k
            };
            let v2_max = if s0 { tz(&q_out).max(tz(&t[j])) } else { 0 };
            if v2_max > 18 { continue; }

            let dy0 = rng.below(256) % pp;
            let dy1 = rng.below(256) % pp;
            let (d0_in, la0_in, ln0_in) = payload_to(dy0, &r, &t, j_post_s0);
            let (d1_in, la1_in, ln1_in) = payload_to(dy1, &r, &t, j_post_s0);
            let (d0_out, la0_out, ln0_out) = payload_to(dy0, &r, &t, j_end);
            let (d1_out, la1_out, ln1_out) = payload_to(dy1, &r, &t, j_end);
            let e0 = if mp && d0_in >= r[j + 1] { 1u64 } else { 0u64 };
            let e1 = if mp && d1_in >= r[j + 1] { 1u64 } else { 0u64 };

            // Fill deficient buckets one at a time once cases.len() >= 40 so all 4 branches + high-v2 are guaranteed!
            if cases.len() >= 40 {
                let want = if n_inact < 12 {
                    !s0
                } else if n_mp0 < 12 {
                    s0 && !mp
                } else if n_mp1_e0 < 8 {
                    mp && e0 == 0
                } else if n_mp1_e1 < 8 {
                    mp && e0 == 1
                } else if n_hiv2 < 6 {
                    v2_max >= 4
                } else {
                    true
                };
                if !want { continue; }
            }
            if !s0 { n_inact += 1; } else if !mp { n_mp0 += 1; } else if e0 == 0 { n_mp1_e0 += 1; } else { n_mp1_e1 += 1; }
            if v2_max >= 4 { n_hiv2 += 1; }

            cases.push(B1Case {
                r_in, y_in, q_in,
                step0_ok: s0 as u64,
                sl_in,
                d_in: [d0_in, d1_in],
                la_in: [la0_in, la1_in],
                ln_in: [ln0_in, ln1_in],
                r_out, y_out, q_out, sl_out,
                d_out: [d0_out, d1_out],
                la_out: [la0_out, la1_out],
                ln_out: [ln0_out, ln1_out],
                mp_exp: mp as u64,
                ebit_exp: [e0, e1],
                max_v2: v2_max,
                dirty259: [rng.below(259), rng.below(259)],
            });
        }
        eprintln!(
            "Sampled 64 real secp256k1 B=1@127->128 cases: inact={n_inact} mp0={n_mp0} mp1_e0={n_mp1_e0} mp1_e1={n_mp1_e1} hiv2(>=4)={n_hiv2} max_v2={}",
            cases.iter().map(|c| c.max_v2).max().unwrap()
        );
        cases
    }

    /// Gate 1: Hard-Assert + Dual-Dirty-Passenger + 4-Mutant Cert for `b1_post_step0_pl`
    /// at tightest column `tprev = 127 -> ti = 128` (`base = 646 Q`, `NO_POOL`, BOTH `cap = 682` AND `cap = 679`!).
    #[test]
    fn l4_b1_pl_hard_assert_test() {
        let cases = sample_64_b1_cases(2026121414);
        let tprev = 127usize;
        let ti = 128usize;
        let a_len = 256 - tprev; // 129

        for &(cap, exp_emax) in &[(682usize, 20usize), (679usize, 20usize), (673usize, 18usize)] {
            set_lehmer_q_cap(cap);
            set_lehmer_no_pool(true);
            let cs = ColSpec {
                tprev, ti, b_step: 1, w: 16, q0_bits: 19, m_lim: 1,
                emax: tapered_emax_pl(tprev, 1, cap), tail: 31,
            };
            assert_eq!(cs.emax, exp_emax, "tapered_emax_pl(127, 1, {cap}) mismatch");

            let mut b = B::new();
            b.allow_rec_free = true;
            let ring = b.alloc_n(256);
            let p_reg = b.alloc_n(258);
            let q_reg = b.alloc_n(128);
            let refl_x = b.alloc();
            let sign_lane = b.alloc();
            let extra_par = b.alloc();
            assert_eq!(b.live, 645, "persistent base must be exact 645 Q");

            let r_sl: Vec<QubitId> = ring[0..a_len].to_vec();
            let y_base: Vec<QubitId> = (0..tprev).map(|k| ring[255 - k]).collect();
            let q_sl: Vec<QubitId> = q_reg[0..ti].to_vec();
            let d_base: &[QubitId] = &p_reg[0..a_len];
            let mut dirty_l = Vec::with_capacity(2 * a_len);
            dirty_l.extend_from_slice(&r_sl);
            dirty_l.extend_from_slice(d_base);

            let c0 = b.alloc();
            let h = b.alloc();
            let step0_ok = b.alloc();
            b.cx(q_sl[tprev], step0_ok); // exact post-Step-0 state

            let tof0 = b.tof;
            b1_post_step0_pl(
                &mut b, &ring, &q_reg, &p_reg, &r_sl, &y_base, &q_sl, d_base,
                &cs, sign_lane, Some(extra_par), TieMode::ExactFromParity,
                c0, h, step0_ok, &dirty_l,
            );
            b.flush_dependency();
            let tof_b1 = b.tof - tof0;
            assert_eq!(b.live, 645, "b1_post_step0_pl leaked qubits: live={}", b.live);
            assert!(
                b.peak as usize <= cap,
                "b1_post_step0_pl cap={cap} NO_POOL peak {} > {cap}!",
                b.peak
            );

            // Run TWO passes with independent random p_reg payloads (dy0, dy1) on the SAME 64 walks!
            let mut prev_walk: Option<Vec<(N, N, N, u64, u64)>> = None;
            for pass in 0..2usize {
                let sim = run(&b.ops, b.peak as usize, &|w| {
                    for (s, c) in cases.iter().enumerate() {
                        put_n(w, &ring[0..a_len], s, &c.r_in);
                        for k in 0..tprev {
                            if c.y_in.bit(k) { w[ring[255 - k].0 as usize] |= 1 << s; }
                        }
                        put_n(w, &q_reg, s, &c.q_in);
                        put_pl(w, &p_reg, s, &c.d_in[pass], &c.la_in[pass], c.ln_in[pass]);
                        if c.sl_in == 1 { w[sign_lane.0 as usize] |= 1 << s; }
                        if (s & 1) == 1 { w[refl_x.0 as usize] |= 1 << s; } // random passive flag
                    }
                });
                assert_eq!(sim.phase, 0, "b1_post_step0_pl cap={cap} pass={pass} PHASE={:#x}", sim.phase);
                for q in 645..(b.peak as usize) {
                    assert_eq!(sim.q[q], 0, "b1_post_step0_pl cap={cap} pass={pass} scratch q{q} leaked!");
                }
                let mut walk_out = Vec::with_capacity(64);
                for (s, c) in cases.iter().enumerate() {
                    let gr = get_n(&sim.q, &ring[0..256 - ti], s);
                    let mut gy = N::ZERO;
                    for k in 0..ti {
                        if (sim.q[ring[255 - k].0 as usize] >> s) & 1 == 1 { gy |= N::from(1u64) << k; }
                    }
                    let gq = get_n(&sim.q, &q_reg, s);
                    let gsl = (sim.q[sign_lane.0 as usize] >> s) & 1;
                    let gep = (sim.q[extra_par.0 as usize] >> s) & 1;
                    let grx = (sim.q[refl_x.0 as usize] >> s) & 1;
                    assert_eq!(grx, (s & 1) as u64, "passive refl_x corrupted shot {s}");
                    assert_eq!(gr, c.r_out, "cap={cap} pass={pass} r_out mismatch shot {s} (s0={} mp={})", c.step0_ok, c.mp_exp);
                    assert_eq!(gy, c.y_out, "cap={cap} pass={pass} y_out mismatch shot {s}");
                    assert_eq!(gq, c.q_out, "cap={cap} pass={pass} q_out mismatch shot {s}");
                    assert_eq!(gsl, c.sl_out, "cap={cap} pass={pass} sign_lane mismatch shot {s}");
                    assert_eq!(gep, c.step0_ok ^ c.mp_exp, "cap={cap} pass={pass} extra_par mismatch shot {s}");

                    // Exact p_reg = 258 layout at boundary (t_{j_end} = q_out):
                    //   d_{j_end-1} in p_reg[0 .. 257 - bl(q_out)),
                    //   |L_{j_end-1}| in p_reg[257 - bl(q_out) ..= 256] (reversed), sign in p_reg[257].
                    let q_bl = c.q_out.bit_len();
                    let d_len = 257 - q_bl;
                    let (gd, gla, gln) = get_pl(&sim.q, &p_reg, s, d_len, q_bl);
                    assert_eq!(gd, c.d_out[pass], "cap={cap} pass={pass} d_out mismatch shot {s} (s0={} mp={} q_bl={q_bl})", c.step0_ok, c.mp_exp);
                    assert_eq!(gla, c.la_out[pass], "cap={cap} pass={pass} l_abs mismatch shot {s}");
                    assert_eq!(gln, c.ln_out[pass], "cap={cap} pass={pass} l_neg mismatch shot {s}");
                    walk_out.push((gr, gy, gq, gsl, gep));
                }
                if let Some(ref prev) = prev_walk {
                    assert_eq!(&walk_out, prev, "cap={cap}: walk output depended on p_reg dirty payload!");
                }
                prev_walk = Some(walk_out);
            }
            eprintln!(
                "PASS l4_b1_pl (cap={cap}, emax={exp_emax}, NO_POOL): peak={}Q <= {cap}Q, 64/64 x2-dirty EXACT, 0 phase, 0 scratch leak, T={tof_b1}!",
                b.peak
            );
        }

        // --- 4 DELIBERATE MUTANTS CAUGHT ---
        set_lehmer_q_cap(682);
        set_lehmer_no_pool(true);

        // MUT1: truncated emax = 1 in b1_post_step0_pl -> MUST corrupt r_out on v_2 >= 2 shots!
        {
            let cs_m = ColSpec { tprev, ti, b_step: 1, w: 16, q0_bits: 20, m_lim: 1, emax: 1, tail: 31 };
            let mut bm = B::new();
            bm.allow_rec_free = true;
            let ring = bm.alloc_n(256);
            let p_reg = bm.alloc_n(258);
            let q_reg = bm.alloc_n(128);
            let _rf = bm.alloc();
            let sign_lane = bm.alloc();
            let extra_par = bm.alloc();
            let r_sl: Vec<QubitId> = ring[0..a_len].to_vec();
            let y_base: Vec<QubitId> = (0..tprev).map(|k| ring[255 - k]).collect();
            let q_sl: Vec<QubitId> = q_reg[0..ti].to_vec();
            let d_base = &p_reg[0..a_len];
            let mut dirty_l = Vec::with_capacity(2 * a_len);
            dirty_l.extend_from_slice(&r_sl);
            dirty_l.extend_from_slice(d_base);
            let c0 = bm.alloc();
            let h = bm.alloc();
            let s0 = bm.alloc();
            bm.cx(q_sl[tprev], s0);
            b1_post_step0_pl(&mut bm, &ring, &q_reg, &p_reg, &r_sl, &y_base, &q_sl, d_base, &cs_m, sign_lane, Some(extra_par), TieMode::ExactFromParity, c0, h, s0, &dirty_l);
            bm.flush_dependency();
            let sim_m = run(&bm.ops, bm.peak as usize, &|w| {
                for (s, c) in cases.iter().enumerate() {
                    put_n(w, &ring[0..a_len], s, &c.r_in);
                    for k in 0..tprev { if c.y_in.bit(k) { w[ring[255 - k].0 as usize] |= 1 << s; } }
                    put_n(w, &q_reg, s, &c.q_in);
                    put_pl(w, &p_reg, s, &c.d_in[0], &c.la_in[0], c.ln_in[0]);
                    if c.sl_in == 1 { w[sign_lane.0 as usize] |= 1 << s; }
                }
            });
            let mut caught = 0usize;
            for (s, c) in cases.iter().enumerate() {
                if get_n(&sim_m.q, &ring[0..256 - ti], s) != c.r_out { caught += 1; }
            }
            assert!(caught >= 5, "MUT1_EMAX1 must catch >= 5 v2>=2 shots, caught {caught}");
            eprintln!("PASS MUT1_EMAX1 CAUGHT: {caught}/64 r_out mismatches!");
        }

        // MUT2: wrong m_p top_prod_acc_signed shift (258 - 30 + 1 -> tests bit 258 instead of 257!) -> catches m_p == 0 shots!
        {
            let mut bm = B::new();
            let ring = bm.alloc_n(256);
            let p_reg = bm.alloc_n(258);
            let q_reg = bm.alloc_n(128);
            let c0 = bm.alloc();
            let h = bm.alloc();
            let m_p = bm.alloc();
            let y_ovf = bm.alloc();
            let sum_ovf = bm.alloc();
            let sum_fits = bm.alloc();
            let acc = bm.alloc_n(30);
            let r_sl: Vec<QubitId> = ring[0..a_len].to_vec();
            let y_base: Vec<QubitId> = (0..tprev).map(|k| ring[255 - k]).collect();
            let mut y_ext = Vec::with_capacity(ti + 1);
            y_ext.extend_from_slice(&y_base);
            y_ext.push(y_ovf);
            y_ext.push(sum_ovf);
            bm.begin();
            add_uncontrolled_tail(&mut bm, false, &y_ext[..ti], &q_reg, &y_ext[ti..], c0, h, &[], &p_reg);
            bm.x(sum_ovf);
            bm.and_c(q_reg[tprev], sum_ovf, sum_fits);
            bm.x(sum_ovf);
            cadd_fast(&mut bm, sum_fits, &y_ext, &q_reg, ti + 1, c0, h, &[], &p_reg);
            top_prod_acc_signed(&mut bm, &acc, &r_sl, &y_ext, 258 - 30 + 1, false, c0, h, &[], &p_reg); // BUG: +1 shift!
            let rec = bm.end();
            bm.play(&rec, false);
            bm.x(acc[29]);
            bm.ccx(sum_fits, acc[29], m_p);
            bm.x(acc[29]);
            bm.play(&rec, true);
            bm.flush_dependency();
            let sim_m = run(&bm.ops, bm.peak as usize, &|w| {
                for (s, c) in cases.iter().enumerate() {
                    put_n(w, &ring[0..a_len], s, &c.r_in);
                    for k in 0..tprev { if c.y_in.bit(k) { w[ring[255 - k].0 as usize] |= 1 << s; } }
                    put_n(w, &q_reg, s, &c.q_in);
                    put_pl(w, &p_reg, s, &c.d_in[0], &c.la_in[0], c.ln_in[0]);
                }
            });
            let mut caught = 0usize;
            for (s, c) in cases.iter().enumerate() {
                if ((sim_m.q[m_p.0 as usize] >> s) & 1) != c.mp_exp { caught += 1; }
            }
            assert!(caught >= 4, "MUT2_MP_SHIFT must catch >= 4 mismatches, caught {caught}");
            eprintln!("PASS MUT2_MP_SHIFT CAUGHT: {caught}/64 m_p mismatches!");
        }

        // MUT3: wrong e_bit top_prod_acc_signed shift (256 - 31 + 1 -> compares against 2^257!) -> catches all e_bit == 1 shots!
        {
            let mut bm = B::new();
            let ring = bm.alloc_n(256);
            let p_reg = bm.alloc_n(258);
            let q_reg = bm.alloc_n(128);
            let c0 = bm.alloc();
            let h = bm.alloc();
            let m_p = bm.alloc();
            let e_bit = bm.alloc();
            let u_ext = bm.alloc_n(32);
            let r_sl: Vec<QubitId> = ring[0..a_len].to_vec();
            let y_base: Vec<QubitId> = (0..tprev).map(|k| ring[255 - k]).collect();
            let mut dirty_e1 = Vec::new();
            dirty_e1.extend_from_slice(&q_reg);
            dirty_e1.extend_from_slice(&p_reg[a_len..]);
            bm.begin();
            top_prod_acc_signed(&mut bm, &u_ext, &y_base, &p_reg[0..a_len], 256 - 31 + 1, false, c0, h, &[], &dirty_e1); // BUG!
            top_prod_acc_signed(&mut bm, &u_ext, &r_sl, &q_reg, 256 - 31 + 1, false, c0, h, &[], &p_reg);
            let rec = bm.end();
            bm.play(&rec, false);
            bm.ccx(m_p, u_ext[31], e_bit);
            bm.play(&rec, true);
            bm.flush_dependency();
            let sim_m = run(&bm.ops, bm.peak as usize, &|w| {
                for (s, c) in cases.iter().enumerate() {
                    put_n(w, &ring[0..a_len], s, &c.r_in);
                    for k in 0..tprev { if c.y_in.bit(k) { w[ring[255 - k].0 as usize] |= 1 << s; } }
                    put_n(w, &q_reg, s, &c.q_in);
                    put_pl(w, &p_reg, s, &c.d_in[0], &c.la_in[0], c.ln_in[0]);
                    if c.mp_exp == 1 { w[m_p.0 as usize] |= 1 << s; }
                }
            });
            let mut caught = 0usize;
            for (s, c) in cases.iter().enumerate() {
                if ((sim_m.q[e_bit.0 as usize] >> s) & 1) != c.ebit_exp[0] { caught += 1; }
            }
            assert!(caught >= 8, "MUT3_EBIT_SHIFT must catch >= 8 e_bit==1 shots, caught {caught}");
            eprintln!("PASS MUT3_EBIT_SHIFT CAUGHT: {caught}/64 e_bit mismatches!");
        }

        // MUT4: wrong `step0_ok` polarity (omitting `b.cx(q_sl[tprev], step0_ok)` before `b1_post_step0_pl`!)
        //       -> proves `step0_ok` free + re-alloc invariant is strictly tested!
        {
            let cs_ok = ColSpec { tprev, ti, b_step: 1, w: 16, q0_bits: 20, m_lim: 1, emax: 22, tail: 31 };
            let mut bm = B::new();
            bm.allow_rec_free = true;
            let ring = bm.alloc_n(256);
            let p_reg = bm.alloc_n(258);
            let q_reg = bm.alloc_n(128);
            let _rf = bm.alloc();
            let sign_lane = bm.alloc();
            let extra_par = bm.alloc();
            let r_sl: Vec<QubitId> = ring[0..a_len].to_vec();
            let y_base: Vec<QubitId> = (0..tprev).map(|k| ring[255 - k]).collect();
            let q_sl: Vec<QubitId> = q_reg[0..ti].to_vec();
            let d_base = &p_reg[0..a_len];
            let mut dirty_l = Vec::with_capacity(2 * a_len);
            dirty_l.extend_from_slice(&r_sl);
            dirty_l.extend_from_slice(d_base);
            let c0 = bm.alloc();
            let h = bm.alloc();
            let s0 = bm.alloc();
            // BUG: leave s0 == 0 instead of s0 == q_sl[tprev] -> step0_ok free leaks non-zero qubit!
            b1_post_step0_pl(&mut bm, &ring, &q_reg, &p_reg, &r_sl, &y_base, &q_sl, d_base, &cs_ok, sign_lane, Some(extra_par), TieMode::ExactFromParity, c0, h, s0, &dirty_l);
            bm.flush_dependency();
            let sim_m = run(&bm.ops, bm.peak as usize, &|w| {
                for (s, c) in cases.iter().enumerate() {
                    put_n(w, &ring[0..a_len], s, &c.r_in);
                    for k in 0..tprev { if c.y_in.bit(k) { w[ring[255 - k].0 as usize] |= 1 << s; } }
                    put_n(w, &q_reg, s, &c.q_in);
                    put_pl(w, &p_reg, s, &c.d_in[0], &c.la_in[0], c.ln_in[0]);
                    if c.sl_in == 1 { w[sign_lane.0 as usize] |= 1 << s; }
                }
            });
            let leaked_q = (645..(bm.peak as usize)).filter(|&q| sim_m.q[q] != 0).count();
            assert!(leaked_q > 0 || sim_m.phase != 0, "MUT4_STEP0_INVARIANT must leak scratch or phase!");
            eprintln!("PASS MUT4_STEP0_INVARIANT CAUGHT: leaked_scratch_wires={leaked_q}, phase={:#x}!", sim_m.phase);
        }

        set_lehmer_no_pool(false);
        set_lehmer_q_cap(720);
    }

    /// Gate 2: Hard-Assert + Dual-Dirty-Passenger + Mutant Cert for `b1_post_step0_256` (`T2`/`T3`)
    /// at tightest column `tprev = 127 -> ti = 128` (`base = 643 Q`, `NO_POOL`, `cap = 682` & `cap = 679`).
    #[test]
    fn l4_b1_256_hard_assert_test() {
        let cases = sample_64_b1_cases(2026121415);
        let tprev = 127usize;
        let ti = 128usize;
        let a_len = 256 - tprev;

        for &(cap, exp_emax) in &[(682usize, 20usize), (679usize, 20usize), (673usize, 20usize)] {
            set_lehmer_q_cap(cap);
            set_lehmer_no_pool(true);
            let cs = ColSpec {
                tprev, ti, b_step: 1, w: 16, q0_bits: 22, m_lim: 1,
                emax: tapered_emax_inv(tprev, 1, cap), tail: 31,
            };
            assert_eq!(cs.emax, exp_emax, "tapered_emax_inv(127, 1, {cap}) mismatch");

            let mut b = B::new();
            b.allow_rec_free = true;
            let ring = b.alloc_n(256);
            let dirty_slice = b.alloc_n(258); // 256 + 2 passive flags -> exact 643 Q T2/T3 persistent base
            let q_reg = b.alloc_n(128);
            let sign_lane = b.alloc();
            assert_eq!(b.live, 643, "T2/T3 persistent base must be exact 643 Q");

            let r_sl: Vec<QubitId> = ring[0..a_len].to_vec();
            let y_base: Vec<QubitId> = (0..tprev).map(|k| ring[255 - k]).collect();
            let q_sl: Vec<QubitId> = q_reg[0..ti].to_vec();
            let c0 = b.alloc();
            let h = b.alloc();
            let step0_ok = b.alloc();
            b.cx(q_sl[tprev], step0_ok);

            let tof0 = b.tof;
            b1_post_step0_256(
                &mut b, &ring, &q_reg, &r_sl, &y_base, &q_sl,
                &cs, sign_lane, c0, h, step0_ok, &dirty_slice,
            );
            b.flush_dependency();
            let tof_b1 = b.tof - tof0;
            assert_eq!(b.live, 643, "b1_post_step0_256 leaked qubits: live={}", b.live);
            assert!(b.peak as usize <= cap, "b1_post_step0_256 cap={cap} peak {} > {cap}!", b.peak);

            let mut prev_out: Option<Vec<(N, N, N, u64)>> = None;
            for pass in 0..2usize {
                let sim = run(&b.ops, b.peak as usize, &|w| {
                    for (s, c) in cases.iter().enumerate() {
                        put_n(w, &ring[0..a_len], s, &c.r_in);
                        for k in 0..tprev {
                            if c.y_in.bit(k) { w[ring[255 - k].0 as usize] |= 1 << s; }
                        }
                        put_n(w, &q_reg, s, &c.q_in);
                        put_n(w, &dirty_slice, s, &c.dirty259[pass]);
                        if c.sl_in == 1 { w[sign_lane.0 as usize] |= 1 << s; }
                    }
                });
                assert_eq!(sim.phase, 0, "b1_post_step0_256 cap={cap} pass={pass} PHASE={:#x}", sim.phase);
                for q in 643..(b.peak as usize) {
                    assert_eq!(sim.q[q], 0, "b1_post_step0_256 cap={cap} pass={pass} scratch q{q} leaked!");
                }
                let mut cur = Vec::with_capacity(64);
                for (s, c) in cases.iter().enumerate() {
                    let gr = get_n(&sim.q, &ring[0..256 - ti], s);
                    let mut gy = N::ZERO;
                    for k in 0..ti {
                        if (sim.q[ring[255 - k].0 as usize] >> s) & 1 == 1 { gy |= N::from(1u64) << k; }
                    }
                    let gq = get_n(&sim.q, &q_reg, s);
                    let gsl = (sim.q[sign_lane.0 as usize] >> s) & 1;
                    let gd = get_n(&sim.q, &dirty_slice, s);
                    let exp_d = c.dirty259[pass] & ((N::from(1u64) << 258) - N::from(1u64));
                    assert_eq!(gd, exp_d, "b1_post_step0_256 dirty corrupted cap={cap} pass={pass} shot {s}");
                    assert_eq!(gr, c.r_out, "b1_post_step0_256 r_out mismatch shot {s}");
                    assert_eq!(gy, c.y_out, "b1_post_step0_256 y_out mismatch shot {s}");
                    assert_eq!(gq, c.q_out, "b1_post_step0_256 q_out mismatch shot {s}");
                    assert_eq!(gsl, c.sl_out, "b1_post_step0_256 sign_lane mismatch shot {s}");
                    cur.push((gr, gy, gq, gsl));
                }
                if let Some(ref prev) = prev_out {
                    assert_eq!(&cur, prev, "b1_post_step0_256 output depended on dirty content!");
                }
                prev_out = Some(cur);
            }
            eprintln!(
                "PASS l4_b1_256 (cap={cap}, emax={exp_emax}, NO_POOL): peak={}Q <= {cap}Q, 64/64 x2-dirty EXACT, 0 phase, 0 scratch leak, T={tof_b1}!",
                b.peak
            );
        }

        // Mutant caught: emax = 1 on b1_post_step0_256
        {
            set_lehmer_q_cap(682);
            set_lehmer_no_pool(true);
            let cs_m = ColSpec { tprev, ti, b_step: 1, w: 16, q0_bits: 22, m_lim: 1, emax: 1, tail: 31 };
            let mut bm = B::new();
            bm.allow_rec_free = true;
            let ring = bm.alloc_n(256);
            let dirty = bm.alloc_n(258);
            let q_reg = bm.alloc_n(128);
            let sign_lane = bm.alloc();
            let r_sl: Vec<QubitId> = ring[0..a_len].to_vec();
            let y_base: Vec<QubitId> = (0..tprev).map(|k| ring[255 - k]).collect();
            let q_sl: Vec<QubitId> = q_reg[0..ti].to_vec();
            let c0 = bm.alloc();
            let h = bm.alloc();
            let s0 = bm.alloc();
            bm.cx(q_sl[tprev], s0);
            b1_post_step0_256(&mut bm, &ring, &q_reg, &r_sl, &y_base, &q_sl, &cs_m, sign_lane, c0, h, s0, &dirty);
            bm.flush_dependency();
            let sim_m = run(&bm.ops, bm.peak as usize, &|w| {
                for (s, c) in cases.iter().enumerate() {
                    put_n(w, &ring[0..a_len], s, &c.r_in);
                    for k in 0..tprev { if c.y_in.bit(k) { w[ring[255 - k].0 as usize] |= 1 << s; } }
                    put_n(w, &q_reg, s, &c.q_in);
                    put_n(w, &dirty, s, &c.dirty259[0]);
                }
            });
            let mut caught = 0usize;
            for (s, c) in cases.iter().enumerate() {
                if get_n(&sim_m.q, &ring[0..256 - ti], s) != c.r_out { caught += 1; }
            }
            assert!(caught >= 5, "MUT_256_EMAX1 must catch >= 5 v2>=2 shots, caught {caught}");
            eprintln!("PASS MUT_256_EMAX1 CAUGHT: {caught}/64 r_out mismatches!");
        }

        set_lehmer_no_pool(false);
        set_lehmer_q_cap(720);
    }

    /// Gate 3: Full Column-by-Column Width Audit of `pl_sched_q682()` (ALL cols fwd + inv+kp + NO_POOL!)
    /// AND `inv_sched_q682()` (ALL cols + NO_POOL!) at `cap = 682`.
    #[test]
    fn l4_sched_q682_width_audit_test() {
        set_lehmer_q_cap(682);
        let pl_s = pl_sched_q682();
        let inv_s = inv_sched_q682();
        assert_eq!(pl_s.last().unwrap().ti, 128);
        assert_eq!(inv_s.last().unwrap().ti, 128);

        let (mut pl_max_fwd, mut pl_max_inv, mut pl_max_np) = (0u64, 0u64, 0u64);
        for cs in &pl_s {
            set_lehmer_no_pool(false);
            {
                let mut b = B::new();
                b.allow_rec_free = true;
                let ring = b.alloc_n(256);
                let p_reg = b.alloc_n(258);
                let _f0 = b.alloc();
                let sign_lane = b.alloc();
                let _f2 = b.alloc();
                let q_reg = b.alloc_n(cs.ti);
                let base_live = b.live;
                h_col_pl_mode(&mut b, &ring, &q_reg, &p_reg, cs, sign_lane, None, TieMode::ExactFromParity);
                assert_eq!(b.live, base_live, "PL col t={}->{} leaked qubits", cs.tprev, cs.ti);
                pl_max_fwd = pl_max_fwd.max(b.peak);
                assert!(
                    b.peak <= 682,
                    "PL fwd t={}->{} B={} w={} q0={} emax={} OVERSHOT 682 Q: peak={}!",
                    cs.tprev, cs.ti, cs.b_step, cs.w, cs.q0_bits, cs.emax, b.peak
                );
            }
            {
                let mut bi = B::new();
                bi.allow_rec_free = true;
                let ring = bi.alloc_n(256);
                let p_reg = bi.alloc_n(258);
                let _rx = bi.alloc();
                let sl = bi.alloc();
                let mb = bi.alloc();
                let kp_opt = if cs.tprev <= 20 { Some(bi.alloc()) } else { None };
                let q_reg = bi.alloc_n(cs.ti);
                let base_live = bi.live;
                let tm = if cs.ti <= 20 {
                    TieMode::ExternalParity(kp_opt.unwrap())
                } else if cs.tprev <= 20 {
                    TieMode::Step0ExternalAndUncompute(kp_opt.unwrap())
                } else {
                    TieMode::Zero
                };
                h_col_pl_mode(&mut bi, &ring, &q_reg, &p_reg, cs, mb, Some(sl), tm);
                assert_eq!(bi.live, base_live, "PL inv t={}->{} leaked qubits", cs.tprev, cs.ti);
                pl_max_inv = pl_max_inv.max(bi.peak);
                assert!(
                    bi.peak <= 682,
                    "PL inv t={}->{} B={} w={} q0={} emax={} OVERSHOT 682 Q: peak={}!",
                    cs.tprev, cs.ti, cs.b_step, cs.w, cs.q0_bits, cs.emax, bi.peak
                );
            }
            if cs.tprev >= 24 {
                set_lehmer_no_pool(true);
                let mut bn = B::new();
                bn.allow_rec_free = true;
                let ring = bn.alloc_n(256);
                let p_reg = bn.alloc_n(258);
                let _f0 = bn.alloc();
                let sign_lane = bn.alloc();
                let _f2 = bn.alloc();
                let q_reg = bn.alloc_n(cs.ti);
                let base_live = bn.live;
                h_col_pl_mode(&mut bn, &ring, &q_reg, &p_reg, cs, sign_lane, None, TieMode::ExactFromParity);
                assert_eq!(bn.live, base_live, "PL NO_POOL t={}->{} leaked qubits", cs.tprev, cs.ti);
                pl_max_np = pl_max_np.max(bn.peak);
                assert!(
                    bn.peak <= 682,
                    "PL NO_POOL t={}->{} B={} w={} q0={} emax={} OVERSHOT 682 Q: peak={}!",
                    cs.tprev, cs.ti, cs.b_step, cs.w, cs.q0_bits, cs.emax, bn.peak
                );
            }
        }
        eprintln!(
            "PASS PL_SCHED_Q682 AUDIT: {} cols total | fwd_max={}Q inv_kp_max={}Q no_pool(t>=24)_max={}Q <= 682Q!",
            pl_s.len(), pl_max_fwd, pl_max_inv, pl_max_np
        );

        let (mut inv_max, mut inv_max_np) = (0u64, 0u64);
        for cs in &inv_s {
            set_lehmer_no_pool(false);
            {
                let mut b = B::new();
                b.allow_rec_free = true;
                let ring = b.alloc_n(256);
                let dirty = b.alloc_n(258);
                let sign_lane = b.alloc();
                let q_reg = b.alloc_n(cs.ti);
                let base_live = b.live;
                h_col_256(&mut b, &ring, &q_reg, cs, sign_lane, &dirty);
                assert_eq!(b.live, base_live, "INV col t={}->{} leaked qubits", cs.tprev, cs.ti);
                inv_max = inv_max.max(b.peak);
                assert!(
                    b.peak <= 682,
                    "INV col t={}->{} B={} w={} q0={} emax={} OVERSHOT 682 Q: peak={}!",
                    cs.tprev, cs.ti, cs.b_step, cs.w, cs.q0_bits, cs.emax, b.peak
                );
            }
            if cs.tprev >= 25 {
                set_lehmer_no_pool(true);
                let mut bn = B::new();
                bn.allow_rec_free = true;
                let ring = bn.alloc_n(256);
                let dirty = bn.alloc_n(258);
                let sign_lane = bn.alloc();
                let q_reg = bn.alloc_n(cs.ti);
                let base_live = bn.live;
                h_col_256(&mut bn, &ring, &q_reg, cs, sign_lane, &dirty);
                assert_eq!(bn.live, base_live, "INV NO_POOL t={}->{} leaked qubits", cs.tprev, cs.ti);
                inv_max_np = inv_max_np.max(bn.peak);
                assert!(
                    bn.peak <= 682,
                    "INV NO_POOL t={}->{} B={} w={} q0={} emax={} OVERSHOT 682 Q: peak={}!",
                    cs.tprev, cs.ti, cs.b_step, cs.w, cs.q0_bits, cs.emax, bn.peak
                );
            }
        }
        eprintln!(
            "PASS INV_SCHED_Q682 AUDIT: {} cols total | max={}Q no_pool(t>=25)_max={}Q <= 682Q!",
            inv_s.len(), inv_max, inv_max_np
        );

        set_lehmer_no_pool(false);
        set_lehmer_q_cap(0);
    }

    /// Gate 4: End-to-End 256-Bit Quantum Gate Test (64/64 Real Secp256k1 EC Point Additions, ALL 4 Traversals T1..T4!)
    /// Tests BOTH:
    ///   (1) Stock `720 Q` (`pl_sched_q715` / `inv_sched_q715`) -> verifies zero regression with L4 B=1 fast path live!
    ///   (2) `682 Q` L4 schedules (`pl_sched_q682` / `inv_sched_q682`) -> verifies `64/64 PASS` (`bad=0`, `phase=0`,
    ///       `anc_garbage=0`) end-to-end across all 4 traversals `T1..T4` (ready for L3 Stage-1.0 drop-in)!
    #[test]
    fn l4_end_to_end_ec_point_add_gate_test() {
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

        let mut rng = Rng::new(2026121416);
        let mut cases = Vec::with_capacity(64);
        for _ in 0..64 {
            let k1 = to_u(&(rng.below(250) + N::from(1u64)));
            let k2 = to_u(&(rng.below(250) + N::from(1u64)));
            let t = curve.mul(curve.gx, curve.gy, k1);
            let o = curve.mul(curve.gx, curve.gy, k2);
            let e = curve.add(t.0, t.1, o.0, o.1);
            cases.push((t, o, e));
        }

        // First: T1 standalone check on pl_sched_q682 (streamed via LOWQ_EXACT_STREAM_PATH -> < 200 MiB RAM!)
        {
            set_lehmer_q_cap(682);
            set_lehmer_no_pool(false);
            let pp = p();
            let pl_s = pl_sched_q682();
            let tmp_path = std::env::temp_dir().join(format!("l4b_t1_682_{}.ops.bin", std::process::id()));
            let _ = std::fs::remove_file(&tmp_path);
            std::env::set_var("LOWQ_EXACT_STREAM_PATH", &tmp_path);
            let mut b = B::new();
            let ring = b.alloc_n(256);
            let p_reg = b.alloc_n(258);
            let sign_lane = b.alloc();
            let m_bit = b.alloc();
            f_self_dual_pl(&mut b, &ring, &p_reg, sign_lane, m_bit, &pl_s);
            let n_ops = b.finish_stream().expect("T1 stream active");
            std::env::remove_var("LOWQ_EXACT_STREAM_PATH");
            let nq = b.width() as usize;
            assert!(b.peak <= 682, "T1_Q682_SCHED peak {} > 682!", b.peak);
            assert!(nq <= 682, "T1_Q682_SCHED width {nq} > 682!");

            let mut rng2 = Rng::new(2026121417);
            let mut t1_cases = Vec::with_capacity(64);
            while t1_cases.len() < 64 {
                let mut xr = rng2.below(256);
                if xr.is_zero() || xr >= pp { continue; }
                if xr > (pp >> 1) { xr = pp - xr; }
                let dy = rng2.below(256) % pp;
                let (r, t) = euclid_walk(xr, pp);
                let nn = r.len() - 1;
                let y = t[nn - 1];
                let sy_neg = ((nn - 2) & 1) as u64;
                let mut lam = dy.mul_mod(y, pp);
                if sy_neg == 1 && !lam.is_zero() { lam = pp - lam; }
                t1_cases.push((xr, dy, y, sy_neg, lam));
            }

            let mut h = sha3::Shake256::default();
            h.update(b"T1_Q682_SCHED");
            let mut xof = h.finalize_xof();
            let mut sim = crate::sim::Simulator::new(nq, (b.bits_end() as usize).max(4004), &mut xof);
            for (s, (xr, dy, _, _, _)) in t1_cases.iter().enumerate() {
                put_n(&mut sim.qubits, &ring, s, xr);
                put_n(&mut sim.qubits, &p_reg[0..256], s, dy);
            }
            let mut rdr = crate::ops_io::OpsReader::open(&tmp_path).expect("open T1 stream");
            let mut chunk = Vec::with_capacity(1 << 18);
            while rdr.read_chunk(&mut chunk, 1 << 18, true).expect("read T1 chunk") > 0 {
                sim.apply_iter(chunk.iter());
            }
            let _ = std::fs::remove_file(&tmp_path);

            assert_eq!(sim.phase, 0, "T1_682 phase={:#x}", sim.phase);
            let mut mm = 0usize;
            for (s, (_, _, y, sy_neg, lam)) in t1_cases.iter().enumerate() {
                let gy = get_n(&sim.qubits, &ring, s);
                let glam = get_n(&sim.qubits, &p_reg[0..256], s);
                let p_hi = get_n(&sim.qubits, &p_reg[256..258], s);
                let gsy = (sim.qubits[sign_lane.0 as usize] >> s) & 1;
                let mb = (sim.qubits[m_bit.0 as usize] >> s) & 1;
                let exp_lam = if mb == 1 && !lam.is_zero() { pp - *lam } else { *lam };
                if gy != *y || gsy != *sy_neg || glam != exp_lam || !p_hi.is_zero() { mm += 1; }
            }
            let anc = (516..nq).filter(|&q| sim.qubits[q] != 0).count();
            eprintln!("PASS T1_Q682_SCHED 64/64: mm={mm} anc={anc} phase={:#x} width={nq} peak={} tof={} ops={n_ops}", sim.phase, b.peak, b.tof);
            assert_eq!(mm, 0);
            assert_eq!(anc, 0);
        }

        // Second: Full 4-traversal EC Point Addition on BOTH stock 720Q AND 682Q L1+L2+L3+L4+L4b!
        // Streamed via LOWQ_EXACT_STREAM_PATH + OpsReader so peak RSS stays < 200 MiB even at 1.85B ops!
        for (label, cap, use_682) in [("STOCK_720", 720usize, false), ("L4_SCHED_682", 682usize, true)] {
            set_lehmer_q_cap(cap);
            set_lehmer_no_pool(false);
            let (pl_s, inv_s) = if use_682 {
                (pl_sched_q682(), inv_sched_q682())
            } else {
                (pl_sched_q715(), inv_sched_q715())
            };
            let tmp_path = std::env::temp_dir().join(format!("l4b_{label}_{}.ops.bin", std::process::id()));
            let _ = std::fs::remove_file(&tmp_path);
            std::env::set_var("LOWQ_EXACT_STREAM_PATH", &tmp_path);
            let mut b = B::new();
            let (xq, yq) = point_add_lehmer_pair(&mut b, &pl_s, &inv_s);
            let n_ops = b.finish_stream().expect("EC stream active");
            std::env::remove_var("LOWQ_EXACT_STREAM_PATH");
            let nq = b.width() as usize;
            assert!(b.peak as usize <= cap, "{label} exceeded cap={cap}: peak={}!", b.peak);
            assert!(nq <= cap, "{label} width {nq} > {cap}!");

            // Streaming Pass 1: OpsAnalyzer across ALL emitted ops (hard-asserts op-level num_qubits <= cap!)
            let mut an = crate::circuit::OpsAnalyzer::new();
            let mut chunk = Vec::with_capacity(1 << 18);
            {
                let mut rdr = crate::ops_io::OpsReader::open(&tmp_path).expect("open stream pass1");
                while rdr.read_chunk(&mut chunk, 1 << 18, true).expect("read pass1") > 0 {
                    for op in &chunk { an.observe(op).expect("observe op"); }
                }
            }
            let (op_nq, op_nb, _op_nr, regs) = an.finish();
            assert!(op_nq as usize <= cap, "{label} op-level num_qubits {op_nq} > {cap}!");

            // Streaming Pass 2: Full 64-shot exact quantum simulation over ALL emitted ops!
            let mut h = sha3::Shake256::default();
            h.update(label.as_bytes());
            let mut xof = h.finalize_xof();
            let mut sim = crate::sim::Simulator::new(
                op_nq.max(nq as u64) as usize,
                (b.bits_end().max(op_nb) as usize).max(4004),
                &mut xof,
            );
            for (k, (t, o, _)) in cases.iter().enumerate() {
                sim.set_register(&regs[0], t.0, k);
                sim.set_register(&regs[1], t.1, k);
                sim.set_register(&regs[2], o.0, k);
                sim.set_register(&regs[3], o.1, k);
            }
            {
                let mut rdr = crate::ops_io::OpsReader::open(&tmp_path).expect("open stream pass2");
                while rdr.read_chunk(&mut chunk, 1 << 18, true).expect("read pass2") > 0 {
                    sim.apply_iter(chunk.iter());
                }
            }
            let _ = std::fs::remove_file(&tmp_path);

            let mut bad = 0usize;
            for (k, (_, _, e)) in cases.iter().enumerate() {
                if sim.get_register(&regs[0], k) != e.0 || sim.get_register(&regs[1], k) != e.1 {
                    bad += 1;
                }
            }
            let regq: std::collections::HashSet<u64> = xq.iter().chain(yq.iter()).map(|q| q.0).collect();
            let anc = (0..nq).filter(|&q| !regq.contains(&(q as u64)) && sim.qubits[q] != 0).count();
            eprintln!(
                "PASS {label} FULL EC POINT ADD 64/64: bad={bad}/64 phase={:#x} anc_garbage={anc} op_nq={op_nq} width={nq} peak={} emitted_T={} ops={n_ops}",
                sim.phase, b.peak, b.tof
            );
            assert_eq!(sim.phase, 0, "{label} phase garbage");
            assert_eq!(anc, 0, "{label} ancilla garbage");
            assert_eq!(bad, 0, "{label} EC point add mismatches: {bad}/64");
        }
        set_lehmer_q_cap(720);
    }

    /// Gate 5 (`L4b`): Hard-Assert + Dual-Dirty-Passenger + 2-Mutant Cert for hoisted
    /// `step0_external_and_uncompute_pl` at the exact `pl_sched_q682` tie boundary `tprev = 20 -> ti = 23`
    /// (`EC_ADD` base = `542 Q`, `NO_POOL`, `cap = 682` & `cap = 678` -> hard-asserts `peak <= 678 Q`!).
    #[test]
    fn l4b_step0_ext_uncompute_hard_assert_test() {
        let pp = p();
        let mut rng = Rng::new(2026121420);
        let tprev = 20usize;
        let ti = 23usize;
        let b_step = 3usize;
        let a_len = 256 - tprev; // 236
        let q0_bits = 23usize;
        let w = 28usize;
        let lim_prev = N::from(1u64) << tprev;
        let lim_ti = N::from(1u64) << ti;

        struct ExtCase {
            r_in: N,
            y_in: N,
            q_in: N,
            kp_in: u64,
            sl_in: u64,
            d_in: [N; 2],
            la_in: [N; 2],
            ln_in: [bool; 2],
            r_out: N,
            y_out: N,
            q_out: N,
            s0_exp: u64,
            d_out: [N; 2],
            la_out: [N; 2],
            ln_out: [bool; 2],
        }

        let mut cases = Vec::with_capacity(64);
        let (mut n_act, mut n_inact, mut n_odd, mut n_even) = (0usize, 0, 0, 0);
        while cases.len() < 64 {
            let mut xr = rng.below(256);
            if xr.is_zero() || xr >= pp { continue; }
            if xr > (pp >> 1) { xr = pp - xr; }
            let (r, t) = euclid_walk(xr, pp);
            let nn = r.len() - 1;
            let mut j = 1usize;
            while j + 1 < nn && t[j + 1] < lim_prev { j += 1; }
            if j + 2 >= nn { continue; }
            // Check q_j fits q0_bits = 23 and r_j > 0
            let qj = r[j - 1] / r[j];
            if qj.bit_len() > q0_bits { continue; }
            let s0 = t[j + 1] < lim_ti;
            let kp_in = ((j - 1) & 1) as u64;
            if cases.len() >= 40 {
                let want = if n_act < 24 { s0 }
                    else if n_inact < 16 { !s0 }
                    else if n_odd < 24 { kp_in == 1 }
                    else if n_even < 24 { kp_in == 0 }
                    else { true };
                if !want { continue; }
            }
            if s0 { n_act += 1; } else { n_inact += 1; }
            if kp_in == 1 { n_odd += 1; } else { n_even += 1; }

            let dy0 = rng.below(256) % pp;
            let dy1 = rng.below(256) % pp;
            let (d0_in, la0_in, mut ln0_in) = payload_to(dy0, &r, &t, j);
            let (d1_in, la1_in, mut ln1_in) = payload_to(dy1, &r, &t, j);
            let j_out = if s0 { j + 1 } else { j };
            let (d0_out, la0_out, mut ln0_out) = payload_to(dy0, &r, &t, j_out);
            let (d1_out, la1_out, mut ln1_out) = payload_to(dy1, &r, &t, j_out);
            // Random global sign s_y (exact H_pl^{-1} invariant: sign_lane = kp ^ s_y, L_rel = (-1)^{s_y} * L)!
            let sy = (cases.len() & 1) as u64;
            let sl_in = kp_in ^ sy;
            if sy == 1 {
                if !la0_in.is_zero() { ln0_in = !ln0_in; }
                if !la1_in.is_zero() { ln1_in = !ln1_in; }
                if !la0_out.is_zero() { ln0_out = !ln0_out; }
                if !la1_out.is_zero() { ln1_out = !ln1_out; }
            }
            cases.push(ExtCase {
                r_in: r[j],
                y_in: t[j - 1],
                q_in: t[j],
                kp_in,
                sl_in,
                d_in: [d0_in, d1_in],
                la_in: [la0_in, la1_in],
                ln_in: [ln0_in, ln1_in],
                r_out: r[j], // step0 does NOT change r_j
                y_out: t[j_out - 1],
                q_out: t[j_out],
                s0_exp: s0 as u64,
                d_out: [d0_out, d1_out],
                la_out: [la0_out, la1_out],
                ln_out: [ln0_out, ln1_out],
            });
        }
        eprintln!("Sampled 64 real secp256k1 Step0Ext@20->23 cases: act={n_act} inact={n_inact} kp1={n_odd} kp0={n_even}");

        for &(cap, no_pool) in &[(682usize, true), (678usize, true), (682usize, false)] {
            set_lehmer_q_cap(cap);
            set_lehmer_no_pool(no_pool);

            let mut b = B::new();
            b.allow_rec_free = true;
            // Exact EC_ADD persistent base at tprev = 20 -> ti = 23 under p_reg = 258:
            //   ring(256) + p_reg(258) + sign_lane(1) + m_bit(1) + refl_x(1) + k_par(1) + q_reg(23) = 541 Q!
            let ring = b.alloc_n(256);
            let p_reg = b.alloc_n(258);
            let sign_lane = b.alloc();
            let m_bit = b.alloc();
            let refl_x = b.alloc();
            let kp = b.alloc();
            let q_reg = b.alloc_n(ti);
            assert_eq!(b.live, 541, "EC_ADD base at ti=23 must be exact 541 Q");

            let r_sl: Vec<QubitId> = ring[0..a_len].to_vec();
            let y_base: Vec<QubitId> = (0..tprev).map(|k| ring[255 - k]).collect();
            let q_sl: Vec<QubitId> = q_reg[0..ti].to_vec();
            let d_base: &[QubitId] = &p_reg[0..a_len];
            let mut dirty_l = Vec::with_capacity(2 * a_len);
            dirty_l.extend_from_slice(&r_sl);
            dirty_l.extend_from_slice(d_base);

            let c0 = b.alloc();
            let h = b.alloc();
            let step0_ok = b.alloc();
            let l_pad = b.alloc_n(b_step - 1); // exact B=3 entry allocation under p_reg=258 -> live = 546 Q!
            assert_eq!(b.live, 546);

            let tof0 = b.tof;
            super::super::lehmer_pl::step0_predict_and_advance_pl(
                &mut b, &r_sl, &y_base, None, &q_sl, &p_reg, Some(&l_pad),
                tprev, ti, w, q0_bits, step0_ok, sign_lane,
                TieMode::Step0ExternalAndUncompute(kp), c0, h, &dirty_l,
            );
            b.flush_dependency();
            let tof_s0 = b.tof - tof0;
            assert_eq!(b.live, 546, "step0_external_and_uncompute_pl leaked qubits: live={}", b.live);
            if no_pool {
                assert!(
                    b.peak <= 678,
                    "L4b cap={cap} NO_POOL peak {} > 678 Q target!",
                    b.peak
                );
            }
            assert!(
                b.peak as usize <= cap,
                "L4b cap={cap} no_pool={no_pool} peak {} > {cap}!",
                b.peak
            );

            // Dual-dirty test across TWO independent random payloads (dy0, dy1) on p_reg!
            let mut prev_walk: Option<Vec<(N, N, N, u64)>> = None;
            for pass in 0..2usize {
                let sim = run(&b.ops, b.peak as usize, &|w_sim| {
                    for (s, c) in cases.iter().enumerate() {
                        put_n(w_sim, &ring[0..a_len], s, &c.r_in);
                        for k in 0..tprev {
                            if c.y_in.bit(k) { w_sim[ring[255 - k].0 as usize] |= 1 << s; }
                        }
                        put_n(w_sim, &q_reg[..tprev], s, &c.q_in);
                        put_pl(w_sim, &p_reg, s, &c.d_in[pass], &c.la_in[pass], c.ln_in[pass]);
                        if c.kp_in == 1 { w_sim[kp.0 as usize] |= 1 << s; }
                        if c.sl_in == 1 { w_sim[sign_lane.0 as usize] |= 1 << s; }
                        if (s & 1) == 1 { w_sim[refl_x.0 as usize] |= 1 << s; }
                        if ((s >> 1) & 1) == 1 { w_sim[m_bit.0 as usize] |= 1 << s; }
                    }
                });
                assert_eq!(sim.phase, 0, "L4b cap={cap} pass={pass} PHASE={:#x}", sim.phase);
                assert_eq!(sim.q[kp.0 as usize], 0, "L4b cap={cap} pass={pass} kp NOT uncomputed: {:#x}!", sim.q[kp.0 as usize]);
                assert_eq!(sim.q[c0.0 as usize], 0, "L4b c0 dirty!");
                assert_eq!(sim.q[h.0 as usize], 0, "L4b h dirty!");
                for q in 546..(b.peak as usize) {
                    assert_eq!(sim.q[q], 0, "L4b cap={cap} pass={pass} scratch q{q} leaked!");
                }
                let mut walk_out = Vec::with_capacity(64);
                for (s, c) in cases.iter().enumerate() {
                    let gr = get_n(&sim.q, &ring[0..a_len], s);
                    let mut gy = N::ZERO;
                    for k in 0..tprev {
                        if (sim.q[ring[255 - k].0 as usize] >> s) & 1 == 1 { gy |= N::from(1u64) << k; }
                    }
                    let gq = get_n(&sim.q, &q_reg, s);
                    let gs0 = (sim.q[step0_ok.0 as usize] >> s) & 1;
                    assert_eq!(gr, c.r_out, "L4b r_out mismatch shot {s}");
                    assert_eq!(gy, c.y_out, "L4b y_out mismatch shot {s}");
                    assert_eq!(gq, c.q_out, "L4b q_out mismatch shot {s}");
                    assert_eq!(gs0, c.s0_exp, "L4b step0_ok mismatch shot {s}");
                    assert_eq!((sim.q[refl_x.0 as usize] >> s) & 1, (s & 1) as u64, "refl_x corrupted");
                    assert_eq!((sim.q[m_bit.0 as usize] >> s) & 1, ((s >> 1) & 1) as u64, "m_bit corrupted");

                    // Check d_out and L_out:
                    //   When s0 == 0 (inactive), q_out = t_j < 2^{tprev}, so d lives in p_reg[0..257-q_bl) and |L| in q_bl bits.
                    //   When s0 == 1 (active), Step 0 may temporarily use up to tprev+2 bits in p_reg + l_pad[0] (2^{tprev+2} bit).
                    let q_bl = c.q_out.bit_len();
                    let d_len = 257 - q_bl;
                    let gd = get_n(&sim.q, &p_reg[0..d_len], s);
                    let mut gla = N::ZERO;
                    let l_bits = if c.s0_exp == 1 { tprev + 1 } else { q_bl };
                    for k in 0..l_bits {
                        if (sim.q[p_reg[256 - k].0 as usize] >> s) & 1 == 1 { gla |= N::from(1u64) << k; }
                    }
                    if c.s0_exp == 1 {
                        for m in 0..(b_step - 1) {
                            if (sim.q[l_pad[m].0 as usize] >> s) & 1 == 1 {
                                gla |= N::from(1u64) << (tprev + 1 + m);
                            }
                        }
                    } else {
                        for m in 0..(b_step - 1) {
                            assert_eq!((sim.q[l_pad[m].0 as usize] >> s) & 1, 0, "L4b inactive l_pad[{m}] dirty shot {s}");
                        }
                    }
                    let gln = ((sim.q[p_reg[257].0 as usize] >> s) & 1) == 1;
                    assert_eq!(gd, c.d_out[pass], "L4b d_out mismatch shot {s} (s0={})", c.s0_exp);
                    assert_eq!(gla, c.la_out[pass], "L4b l_abs mismatch shot {s} (s0={})", c.s0_exp);
                    assert_eq!(gln, c.ln_out[pass], "L4b l_neg mismatch shot {s} (s0={})", c.s0_exp);
                    walk_out.push((gr, gy, gq, gs0));
                }
                if let Some(ref prev) = prev_walk {
                    assert_eq!(&walk_out, prev, "L4b walk output depended on p_reg payload!");
                }
                prev_walk = Some(walk_out);
            }
            eprintln!(
                "PASS l4b_step0_ext_uncompute (cap={cap}, no_pool={no_pool}): peak={}Q <= {cap}Q (64/64 x2-dirty EXACT, kp==0, 0 phase, 0 scratch leak, T={tof_s0})!",
                b.peak
            );
        }

        // MUTANT 1: Flip `kp` before `step0_predict_and_advance_pl` -> MUST leave `kp != 0` on ALL 64/64 shots!
        {
            set_lehmer_q_cap(682);
            set_lehmer_no_pool(true);
            let mut bm = B::new();
            bm.allow_rec_free = true;
            let ring = bm.alloc_n(256);
            let p_reg = bm.alloc_n(258);
            let sign_lane = bm.alloc();
            let _mb = bm.alloc();
            let _rx = bm.alloc();
            let kp = bm.alloc();
            let q_reg = bm.alloc_n(ti);
            let r_sl: Vec<QubitId> = ring[0..a_len].to_vec();
            let y_base: Vec<QubitId> = (0..tprev).map(|k| ring[255 - k]).collect();
            let q_sl: Vec<QubitId> = q_reg[0..ti].to_vec();
            let d_base: &[QubitId] = &p_reg[0..a_len];
            let mut dirty_l = Vec::with_capacity(2 * a_len);
            dirty_l.extend_from_slice(&r_sl);
            dirty_l.extend_from_slice(d_base);
            let c0 = bm.alloc();
            let h = bm.alloc();
            let s0 = bm.alloc();
            let l_pad = bm.alloc_n(b_step - 1);
            bm.x(kp); // BUG: wrong incoming kp parity!
            super::super::lehmer_pl::step0_predict_and_advance_pl(
                &mut bm, &r_sl, &y_base, None, &q_sl, &p_reg, Some(&l_pad),
                tprev, ti, w, q0_bits, s0, sign_lane,
                TieMode::Step0ExternalAndUncompute(kp), c0, h, &dirty_l,
            );
            bm.flush_dependency();
            let sim_m = run(&bm.ops, bm.peak as usize, &|w_sim| {
                for (s, c) in cases.iter().enumerate() {
                    put_n(w_sim, &ring[0..a_len], s, &c.r_in);
                    for k in 0..tprev { if c.y_in.bit(k) { w_sim[ring[255 - k].0 as usize] |= 1 << s; } }
                    put_n(w_sim, &q_reg[..tprev], s, &c.q_in);
                    put_pl(w_sim, &p_reg, s, &c.d_in[0], &c.la_in[0], c.ln_in[0]);
                    if c.kp_in == 1 { w_sim[kp.0 as usize] |= 1 << s; }
                    if c.sl_in == 1 { w_sim[sign_lane.0 as usize] |= 1 << s; }
                }
            });
            let leaked_kp = sim_m.q[kp.0 as usize].count_ones();
            assert_eq!(leaked_kp, 64, "MUT_L4B_FLIP_KP must fail uncompute on all 64/64 shots, got {leaked_kp}");
            eprintln!("PASS MUT_L4B_FLIP_KP CAUGHT: kp uncompute failed on {leaked_kp}/64 shots!");
        }

        // MUTANT 2: Pass `ExternalParity(kp)` instead of `Step0ExternalAndUncompute(kp)` -> `kp` leaks on all odd-step shots!
        {
            set_lehmer_q_cap(682);
            set_lehmer_no_pool(true);
            let mut bm = B::new();
            bm.allow_rec_free = true;
            let ring = bm.alloc_n(256);
            let p_reg = bm.alloc_n(258);
            let sign_lane = bm.alloc();
            let _mb = bm.alloc();
            let _rx = bm.alloc();
            let kp = bm.alloc();
            let q_reg = bm.alloc_n(ti);
            let r_sl: Vec<QubitId> = ring[0..a_len].to_vec();
            let y_base: Vec<QubitId> = (0..tprev).map(|k| ring[255 - k]).collect();
            let q_sl: Vec<QubitId> = q_reg[0..ti].to_vec();
            let d_base: &[QubitId] = &p_reg[0..a_len];
            let mut dirty_l = Vec::with_capacity(2 * a_len);
            dirty_l.extend_from_slice(&r_sl);
            dirty_l.extend_from_slice(d_base);
            let c0 = bm.alloc();
            let h = bm.alloc();
            let s0 = bm.alloc();
            let l_pad = bm.alloc_n(b_step - 1);
            super::super::lehmer_pl::step0_predict_and_advance_pl(
                &mut bm, &r_sl, &y_base, None, &q_sl, &p_reg, Some(&l_pad),
                tprev, ti, w, q0_bits, s0, sign_lane,
                TieMode::ExternalParity(kp), c0, h, &dirty_l, // BUG: omits uncompute!
            );
            bm.flush_dependency();
            let sim_m = run(&bm.ops, bm.peak as usize, &|w_sim| {
                for (s, c) in cases.iter().enumerate() {
                    put_n(w_sim, &ring[0..a_len], s, &c.r_in);
                    for k in 0..tprev { if c.y_in.bit(k) { w_sim[ring[255 - k].0 as usize] |= 1 << s; } }
                    put_n(w_sim, &q_reg[..tprev], s, &c.q_in);
                    put_pl(w_sim, &p_reg, s, &c.d_in[0], &c.la_in[0], c.ln_in[0]);
                    if c.kp_in == 1 { w_sim[kp.0 as usize] |= 1 << s; }
                    if c.sl_in == 1 { w_sim[sign_lane.0 as usize] |= 1 << s; }
                }
            });
            let leaked_kp = sim_m.q[kp.0 as usize].count_ones();
            assert_eq!(leaked_kp as usize, n_odd, "MUT_L4B_NO_UNCOMPUTE must leak kp on all {n_odd} odd-step shots, got {leaked_kp}");
            eprintln!("PASS MUT_L4B_NO_UNCOMPUTE CAUGHT: kp leaked on {leaked_kp}/64 odd-step shots!");
        }

        set_lehmer_no_pool(false);
        set_lehmer_q_cap(720);
    }

    /// Gate 6 (`679 Q`): Hard-Assert Full Column-by-Column Width & Zero-Leak Audit + 3 Mutants
    /// for `pl_sched_q679()` (95 cols: BOTH forward `H_pl` AND inverse `H_pl^{-1}` with `kp` live for `tprev <= 20`,
    /// EC_ADD base `518 + ti`) and `inv_sched_q679()` (74 cols, EC_ADD base `515 + ti`) at `cap = 679`
    /// (verified under BOTH normal `cap = 679` AND `NO_POOL` on all `t >= 24` PL / `t >= 25` INV cols!).
    #[test]
    fn l4_sched_q679_width_audit_test() {
        set_lehmer_q_cap(679);
        let pl_s = pl_sched_q679();
        let inv_s = inv_sched_q679();
        assert_eq!(pl_s.last().unwrap().ti, 128);
        assert_eq!(inv_s.last().unwrap().ti, 128);

        let (mut pl_max_fwd, mut pl_max_inv, mut pl_max_np) = (0u64, 0u64, 0u64);
        for cs in &pl_s {
            // 1. Normal cap=679 forward H_pl
            set_lehmer_no_pool(false);
            {
                let mut b = B::new();
                b.allow_rec_free = true;
                let ring = b.alloc_n(256);
                let p_reg = b.alloc_n(258);
                let _rx = b.alloc();
                let sign_lane = b.alloc();
                let _mb = b.alloc();
                let q_reg = b.alloc_n(cs.ti);
                let base_live = b.live;
                h_col_pl_mode(&mut b, &ring, &q_reg, &p_reg, cs, sign_lane, None, TieMode::ExactFromParity);
                assert_eq!(b.live, base_live, "Q679 PL fwd t={}->{} leaked qubits", cs.tprev, cs.ti);
                pl_max_fwd = pl_max_fwd.max(b.peak);
                assert!(b.peak <= 679, "Q679 PL fwd t={}->{} B={} w={} q0={} emax={} OVERSHOT 679: peak={}!",
                    cs.tprev, cs.ti, cs.b_step, cs.w, cs.q0_bits, cs.emax, b.peak);
            }
            // 2. Normal cap=679 inverse H_pl^{-1} (with kp live for tprev <= 20)
            {
                let mut bi = B::new();
                bi.allow_rec_free = true;
                let ring = bi.alloc_n(256);
                let p_reg = bi.alloc_n(258);
                let _rx = bi.alloc();
                let sl = bi.alloc();
                let mb = bi.alloc();
                let kp_opt = if cs.tprev <= 20 { Some(bi.alloc()) } else { None };
                let q_reg = bi.alloc_n(cs.ti);
                let base_live = bi.live;
                let tm = if cs.ti <= 20 {
                    TieMode::ExternalParity(kp_opt.unwrap())
                } else if cs.tprev <= 20 {
                    TieMode::Step0ExternalAndUncompute(kp_opt.unwrap())
                } else {
                    TieMode::Zero
                };
                h_col_pl_mode(&mut bi, &ring, &q_reg, &p_reg, cs, mb, Some(sl), tm);
                assert_eq!(bi.live, base_live, "Q679 PL inv t={}->{} leaked qubits", cs.tprev, cs.ti);
                pl_max_inv = pl_max_inv.max(bi.peak);
                assert!(bi.peak <= 679, "Q679 PL inv t={}->{} B={} w={} q0={} emax={} OVERSHOT 679: peak={}!",
                    cs.tprev, cs.ti, cs.b_step, cs.w, cs.q0_bits, cs.emax, bi.peak);
            }
            // 3. NO_POOL check for all t >= 24 (avoids Catch E: (256-t) + emax(26) > 258 at t < 24!)
            if cs.tprev >= 24 {
                set_lehmer_no_pool(true);
                let mut bn = B::new();
                bn.allow_rec_free = true;
                let ring = bn.alloc_n(256);
                let p_reg = bn.alloc_n(258);
                let _rx = bn.alloc();
                let sign_lane = bn.alloc();
                let _mb = bn.alloc();
                let q_reg = bn.alloc_n(cs.ti);
                let base_live = bn.live;
                h_col_pl_mode(&mut bn, &ring, &q_reg, &p_reg, cs, sign_lane, None, TieMode::ExactFromParity);
                assert_eq!(bn.live, base_live, "Q679 PL NO_POOL t={}->{} leaked qubits", cs.tprev, cs.ti);
                pl_max_np = pl_max_np.max(bn.peak);
                assert!(bn.peak <= 679, "Q679 PL NO_POOL t={}->{} OVERSHOT 679: peak={}!", cs.tprev, cs.ti, bn.peak);
            }
        }
        eprintln!(
            "PASS PL_SCHED_Q679 AUDIT: {} cols | fwd_max={}Q inv_kp_max={}Q no_pool(t>=24)_max={}Q <= 679Q!",
            pl_s.len(), pl_max_fwd, pl_max_inv, pl_max_np
        );

        let (mut inv_max, mut inv_max_np) = (0u64, 0u64);
        for cs in &inv_s {
            set_lehmer_no_pool(false);
            {
                let mut b = B::new();
                b.allow_rec_free = true;
                let ring = b.alloc_n(256);
                let dirty = b.alloc_n(258);
                let sign_lane = b.alloc();
                let q_reg = b.alloc_n(cs.ti);
                let base_live = b.live;
                h_col_256(&mut b, &ring, &q_reg, cs, sign_lane, &dirty);
                assert_eq!(b.live, base_live, "Q679 INV t={}->{} leaked qubits", cs.tprev, cs.ti);
                inv_max = inv_max.max(b.peak);
                assert!(b.peak <= 679, "Q679 INV t={}->{} B={} w={} q0={} emax={} OVERSHOT 679: peak={}!",
                    cs.tprev, cs.ti, cs.b_step, cs.w, cs.q0_bits, cs.emax, b.peak);
            }
            // INV dirty slice has length 258 -> (256 - t) + emax(26) + 1 <= 258 requires t >= 25 under NO_POOL
            if cs.tprev >= 25 {
                set_lehmer_no_pool(true);
                let mut bn = B::new();
                bn.allow_rec_free = true;
                let ring = bn.alloc_n(256);
                let dirty = bn.alloc_n(258);
                let sign_lane = bn.alloc();
                let q_reg = bn.alloc_n(cs.ti);
                let base_live = bn.live;
                h_col_256(&mut bn, &ring, &q_reg, cs, sign_lane, &dirty);
                assert_eq!(bn.live, base_live, "Q679 INV NO_POOL t={}->{} leaked qubits", cs.tprev, cs.ti);
                inv_max_np = inv_max_np.max(bn.peak);
                assert!(bn.peak <= 679, "Q679 INV NO_POOL t={}->{} OVERSHOT 679: peak={}!", cs.tprev, cs.ti, bn.peak);
            }
        }
        eprintln!(
            "PASS INV_SCHED_Q679 AUDIT: {} cols | max={}Q no_pool(t>=25)_max={}Q <= 679Q!",
            inv_s.len(), inv_max, inv_max_np
        );

        // 3 DELIBERATE MUTANTS CAUGHT: over-budget INV cols at 60->64 (B=4), 70->73 (B=3), and B=2 80->82 MUST overshoot 679 Q!
        set_lehmer_no_pool(false);
        for &(tprev, ti, b_step, w, q0, m_lim) in &[
            (60usize, 64usize, 4usize, 26usize, 23usize, 6usize),
            (70, 73, 3, 24, 24, 4),
            (80, 82, 2, 22, 21, 3),
        ] {
            let cs_bad = ColSpec { tprev, ti, b_step, w, q0_bits: q0, m_lim, emax: 26, tail: 31 };
            let mut bm = B::new();
            bm.allow_rec_free = true;
            let ring = bm.alloc_n(256);
            let dirty = bm.alloc_n(258);
            let sign_lane = bm.alloc();
            let q_reg = bm.alloc_n(ti);
            h_col_256(&mut bm, &ring, &q_reg, &cs_bad, sign_lane, &dirty);
            assert!(bm.peak > 679, "MUT_Q679_INV t={}->{} B={} expected peak > 679, got {}", tprev, ti, b_step, bm.peak);
            eprintln!("PASS MUT_Q679_INV_B{b_step} (t={tprev}->{ti}) CAUGHT: old 682Q col hits {}Q > 679Q!", bm.peak);
        }

        set_lehmer_no_pool(false);
        set_lehmer_q_cap(0);
    }

    /// Gate 7 (`679 Q` FULL E2E): Streaming 64/64 Real Secp256k1 EC Point Addition at EXACT `Q <= 679`
    /// combining `RC1-682` (`L1 + L2 + L2b (m_bit_out c0) + L3c (26a81281 B=1 stack) + L4 + L4b`) + `Q679` schedules!
    /// Hard-asserts `op_nq <= 679`, `width <= 679`, `peak <= 679`, `bad = 0/64`, `phase = 0x0`, `anc_garbage = 0`!
    #[test]
    fn l4_end_to_end_ec_point_add_679_gate_test() {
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

        let mut rng = Rng::new(2026121501);
        let mut cases = Vec::with_capacity(64);
        for _ in 0..64 {
            let k1 = to_u(&(rng.below(250) + N::from(1u64)));
            let k2 = to_u(&(rng.below(250) + N::from(1u64)));
            let t = curve.mul(curve.gx, curve.gy, k1);
            let o = curve.mul(curve.gx, curve.gy, k2);
            let e = curve.add(t.0, t.1, o.0, o.1);
            cases.push((t, o, e));
        }

        // 1. Standalone T1_Q679_SCHED (64/64)
        set_lehmer_q_cap(679);
        set_lehmer_no_pool(false);
        {
            let pp = p();
            let pl_s = pl_sched_q679();
            let tmp_path = std::env::temp_dir().join(format!("l4_t1_679_{}.ops.bin", std::process::id()));
            let _ = std::fs::remove_file(&tmp_path);
            std::env::set_var("LOWQ_EXACT_STREAM_PATH", &tmp_path);
            let mut b = B::new();
            let ring = b.alloc_n(256);
            let p_reg = b.alloc_n(258);
            let sign_lane = b.alloc();
            let m_bit = b.alloc();
            f_self_dual_pl(&mut b, &ring, &p_reg, sign_lane, m_bit, &pl_s);
            let n_ops = b.finish_stream().expect("T1_679 stream active");
            std::env::remove_var("LOWQ_EXACT_STREAM_PATH");
            let nq = b.width() as usize;
            assert!(b.peak <= 679, "T1_Q679_SCHED peak {} > 679!", b.peak);
            assert!(nq <= 679, "T1_Q679_SCHED width {nq} > 679!");

            let mut rng2 = Rng::new(2026121502);
            let mut t1_cases = Vec::with_capacity(64);
            while t1_cases.len() < 64 {
                let mut xr = rng2.below(256);
                if xr.is_zero() || xr >= pp { continue; }
                if xr > (pp >> 1) { xr = pp - xr; }
                let dy = rng2.below(256) % pp;
                let (r, t) = euclid_walk(xr, pp);
                let nn = r.len() - 1;
                let y = t[nn - 1];
                let sy_neg = ((nn - 2) & 1) as u64;
                let mut lam = dy.mul_mod(y, pp);
                if sy_neg == 1 && !lam.is_zero() { lam = pp - lam; }
                t1_cases.push((xr, dy, y, sy_neg, lam));
            }
            let mut h = sha3::Shake256::default();
            h.update(b"T1_Q679_SCHED");
            let mut xof = h.finalize_xof();
            let mut sim = crate::sim::Simulator::new(nq, (b.bits_end() as usize).max(4004), &mut xof);
            for (s, (xr, dy, _, _, _)) in t1_cases.iter().enumerate() {
                put_n(&mut sim.qubits, &ring, s, xr);
                put_n(&mut sim.qubits, &p_reg[0..256], s, dy);
            }
            let mut rdr = crate::ops_io::OpsReader::open(&tmp_path).expect("open T1_679 stream");
            let mut chunk = Vec::with_capacity(1 << 18);
            while rdr.read_chunk(&mut chunk, 1 << 18, true).expect("read T1_679 chunk") > 0 {
                sim.apply_iter(chunk.iter());
            }
            let _ = std::fs::remove_file(&tmp_path);

            assert_eq!(sim.phase, 0, "T1_679 phase={:#x}", sim.phase);
            let mut mm = 0usize;
            for (s, (_, _, y, sy_neg, lam)) in t1_cases.iter().enumerate() {
                let gy = get_n(&sim.qubits, &ring, s);
                let glam = get_n(&sim.qubits, &p_reg[0..256], s);
                let p_hi = get_n(&sim.qubits, &p_reg[256..258], s);
                let gsy = (sim.qubits[sign_lane.0 as usize] >> s) & 1;
                let mb = (sim.qubits[m_bit.0 as usize] >> s) & 1;
                let exp_lam = if mb == 1 && !lam.is_zero() { pp - *lam } else { *lam };
                if gy != *y || gsy != *sy_neg || glam != exp_lam || !p_hi.is_zero() { mm += 1; }
            }
            let anc = (516..nq).filter(|&q| sim.qubits[q] != 0).count();
            eprintln!("PASS T1_Q679_SCHED 64/64: mm={mm} anc={anc} phase={:#x} width={nq} peak={} tof={} ops={n_ops}", sim.phase, b.peak, b.tof);
            assert_eq!(mm, 0);
            assert_eq!(anc, 0);
        }

        // 2. FULL 4-Traversal EC Point Addition at EXACT Q <= 679 (64/64)!
        {
            let (pl_s, inv_s) = (pl_sched_q679(), inv_sched_q679());
            let tmp_path = std::env::temp_dir().join(format!("l4_ec_679_{}.ops.bin", std::process::id()));
            let _ = std::fs::remove_file(&tmp_path);
            std::env::set_var("LOWQ_EXACT_STREAM_PATH", &tmp_path);
            let mut b = B::new();
            let (xq, yq) = point_add_lehmer_pair(&mut b, &pl_s, &inv_s);
            let n_ops = b.finish_stream().expect("EC_679 stream active");
            std::env::remove_var("LOWQ_EXACT_STREAM_PATH");
            let nq = b.width() as usize;
            assert!(b.peak <= 679, "L4_SCHED_679 exceeded 679 Q: peak={}!", b.peak);
            assert!(nq <= 679, "L4_SCHED_679 width {nq} > 679!");

            let mut an = crate::circuit::OpsAnalyzer::new();
            let mut chunk = Vec::with_capacity(1 << 18);
            {
                let mut rdr = crate::ops_io::OpsReader::open(&tmp_path).expect("open EC_679 pass1");
                while rdr.read_chunk(&mut chunk, 1 << 18, true).expect("read EC_679 pass1") > 0 {
                    for op in &chunk { an.observe(op).expect("observe op"); }
                }
            }
            let (op_nq, op_nb, _op_nr, regs) = an.finish();
            assert!(op_nq <= 679, "L4_SCHED_679 op-level num_qubits {op_nq} > 679!");

            let mut h = sha3::Shake256::default();
            h.update(b"L4_SCHED_679");
            let mut xof = h.finalize_xof();
            let mut sim = crate::sim::Simulator::new(
                op_nq.max(nq as u64) as usize,
                (b.bits_end().max(op_nb) as usize).max(4004),
                &mut xof,
            );
            for (k, (t, o, _)) in cases.iter().enumerate() {
                sim.set_register(&regs[0], t.0, k);
                sim.set_register(&regs[1], t.1, k);
                sim.set_register(&regs[2], o.0, k);
                sim.set_register(&regs[3], o.1, k);
            }
            {
                let mut rdr = crate::ops_io::OpsReader::open(&tmp_path).expect("open EC_679 pass2");
                while rdr.read_chunk(&mut chunk, 1 << 18, true).expect("read EC_679 pass2") > 0 {
                    sim.apply_iter(chunk.iter());
                }
            }
            let _ = std::fs::remove_file(&tmp_path);

            let mut bad = 0usize;
            for (k, (_, _, e)) in cases.iter().enumerate() {
                if sim.get_register(&regs[0], k) != e.0 || sim.get_register(&regs[1], k) != e.1 {
                    bad += 1;
                }
            }
            let regq: std::collections::HashSet<u64> = xq.iter().chain(yq.iter()).map(|q| q.0).collect();
            let anc = (0..nq).filter(|&q| !regq.contains(&(q as u64)) && sim.qubits[q] != 0).count();
            eprintln!(
                "PASS L4_SCHED_679 FULL EC POINT ADD 64/64: bad={bad}/64 phase={:#x} anc_garbage={anc} op_nq={op_nq} width={nq} peak={} emitted_T={} ops={n_ops}",
                sim.phase, b.peak, b.tof
            );
            assert_eq!(sim.phase, 0, "L4_SCHED_679 phase garbage");
            assert_eq!(anc, 0, "L4_SCHED_679 ancilla garbage");
            assert_eq!(bad, 0, "L4_SCHED_679 EC point add mismatches: {bad}/64");
        }
        set_lehmer_q_cap(0);
    }

    /// Gate 8 (`673 Q` & `675 Q` Width Audit): Hard-Assert Full Column-by-Column Width & Zero-Leak Audit + 3 Mutants
    /// for `pl_sched_q673()` / `inv_sched_q673()` (at `cap = 673`, BOTH normal & `NO_POOL`, plus `pl_sched_q675`/`inv_sched_q675` at `675`).
    #[test]
    fn l4_sched_q673_width_audit_test() {
        for &cap in &[673usize, 675usize] {
            set_lehmer_q_cap(cap);
            let pl_s = pl_sched_for_cap(cap);
            let inv_s = inv_sched_for_cap(cap);
            assert_eq!(pl_s.last().unwrap().ti, 128);
            assert_eq!(inv_s.last().unwrap().ti, 128);

            let (mut pl_max_fwd, mut pl_max_inv, mut pl_max_np) = (0u64, 0u64, 0u64);
            let mut overshoots: Vec<String> = Vec::new();
            for cs in &pl_s {
                set_lehmer_no_pool(false);
                {
                    let mut b = B::new();
                    b.allow_rec_free = true;
                    let ring = b.alloc_n(256);
                    let p_reg = b.alloc_n(258);
                    let _rx = b.alloc();
                    let sign_lane = b.alloc();
                    let _mb = b.alloc();
                    let q_reg = b.alloc_n(cs.ti);
                    let base_live = b.live;
                    h_col_pl_mode(&mut b, &ring, &q_reg, &p_reg, cs, sign_lane, None, TieMode::ExactFromParity);
                    assert_eq!(b.live, base_live, "Q{cap} PL fwd t={}->{} leaked qubits", cs.tprev, cs.ti);
                    pl_max_fwd = pl_max_fwd.max(b.peak);
                    if b.peak > cap as u64 {
                        overshoots.push(format!("Q{cap} PL fwd t={}->{} B={} w={} q0={} emax={} peak={}", cs.tprev, cs.ti, cs.b_step, cs.w, cs.q0_bits, cs.emax, b.peak));
                    }
                }
                {
                    let mut bi = B::new();
                    bi.allow_rec_free = true;
                    let ring = bi.alloc_n(256);
                    let p_reg = bi.alloc_n(258);
                    let _rx = bi.alloc();
                    let sl = bi.alloc();
                    let mb = bi.alloc();
                    let kp_opt = if cs.tprev <= 20 { Some(bi.alloc()) } else { None };
                    let q_reg = bi.alloc_n(cs.ti);
                    let base_live = bi.live;
                    let tm = if cs.ti <= 20 {
                        TieMode::ExternalParity(kp_opt.unwrap())
                    } else if cs.tprev <= 20 {
                        TieMode::Step0ExternalAndUncompute(kp_opt.unwrap())
                    } else {
                        TieMode::Zero
                    };
                    h_col_pl_mode(&mut bi, &ring, &q_reg, &p_reg, cs, mb, Some(sl), tm);
                    assert_eq!(bi.live, base_live, "Q{cap} PL inv t={}->{} leaked qubits", cs.tprev, cs.ti);
                    pl_max_inv = pl_max_inv.max(bi.peak);
                    if bi.peak > cap as u64 {
                        overshoots.push(format!("Q{cap} PL inv t={}->{} B={} w={} q0={} emax={} peak={}", cs.tprev, cs.ti, cs.b_step, cs.w, cs.q0_bits, cs.emax, bi.peak));
                    }
                }
                if cs.tprev >= 24 {
                    set_lehmer_no_pool(true);
                    let mut bn = B::new();
                    bn.allow_rec_free = true;
                    let ring = bn.alloc_n(256);
                    let p_reg = bn.alloc_n(258);
                    let _rx = bn.alloc();
                    let sign_lane = bn.alloc();
                    let _mb = bn.alloc();
                    let q_reg = bn.alloc_n(cs.ti);
                    let base_live = bn.live;
                    h_col_pl_mode(&mut bn, &ring, &q_reg, &p_reg, cs, sign_lane, None, TieMode::ExactFromParity);
                    assert_eq!(bn.live, base_live, "Q{cap} PL NO_POOL t={}->{} leaked qubits", cs.tprev, cs.ti);
                    pl_max_np = pl_max_np.max(bn.peak);
                    if bn.peak > cap as u64 {
                        overshoots.push(format!("Q{cap} PL NO_POOL t={}->{} B={} w={} q0={} emax={} peak={}", cs.tprev, cs.ti, cs.b_step, cs.w, cs.q0_bits, cs.emax, bn.peak));
                    }
                }
            }
            eprintln!(
                "PL_SCHED_Q{cap} AUDIT: {} cols | fwd_max={}Q inv_kp_max={}Q no_pool(t>=24)_max={}Q (cap={cap}Q)",
                pl_s.len(), pl_max_fwd, pl_max_inv, pl_max_np
            );

            let (mut inv_max, mut inv_max_np) = (0u64, 0u64);
            for cs in &inv_s {
                set_lehmer_no_pool(false);
                {
                    let mut b = B::new();
                    b.allow_rec_free = true;
                    let ring = b.alloc_n(256);
                    let dirty = b.alloc_n(258);
                    let sign_lane = b.alloc();
                    let q_reg = b.alloc_n(cs.ti);
                    let base_live = b.live;
                    h_col_256(&mut b, &ring, &q_reg, cs, sign_lane, &dirty);
                    assert_eq!(b.live, base_live, "Q{cap} INV t={}->{} leaked qubits", cs.tprev, cs.ti);
                    inv_max = inv_max.max(b.peak);
                    if b.peak > cap as u64 {
                        overshoots.push(format!("Q{cap} INV t={}->{} B={} w={} q0={} emax={} peak={}", cs.tprev, cs.ti, cs.b_step, cs.w, cs.q0_bits, cs.emax, b.peak));
                    }
                }
                if cs.tprev >= 25 {
                    set_lehmer_no_pool(true);
                    let mut bn = B::new();
                    bn.allow_rec_free = true;
                    let ring = bn.alloc_n(256);
                    let dirty = bn.alloc_n(258);
                    let sign_lane = bn.alloc();
                    let q_reg = bn.alloc_n(cs.ti);
                    let base_live = bn.live;
                    h_col_256(&mut bn, &ring, &q_reg, cs, sign_lane, &dirty);
                    assert_eq!(bn.live, base_live, "Q{cap} INV NO_POOL t={}->{} leaked qubits", cs.tprev, cs.ti);
                    inv_max_np = inv_max_np.max(bn.peak);
                    if bn.peak > cap as u64 {
                        overshoots.push(format!("Q{cap} INV NO_POOL t={}->{} B={} w={} q0={} emax={} peak={}", cs.tprev, cs.ti, cs.b_step, cs.w, cs.q0_bits, cs.emax, bn.peak));
                    }
                }
            }
            eprintln!(
                "INV_SCHED_Q{cap} AUDIT: {} cols | max={}Q no_pool(t>=25)_max={}Q (cap={cap}Q)",
                inv_s.len(), inv_max, inv_max_np
            );
            for msg in &overshoots {
                eprintln!("  OVERSHOOT: {msg}");
            }
            assert!(overshoots.is_empty(), "Q{cap} had {} overshooting cols!", overshoots.len());
        }

        // 3 DELIBERATE BOUNDARY MUTANTS CAUGHT at cap=673: over-budget INV cols MUST overshoot 673 Q!
        set_lehmer_q_cap(673);
        set_lehmer_no_pool(false);
        for &(tprev, ti, b_step, w, q0, m_lim) in &[
            (56usize, 60usize, 4usize, 26usize, 22usize, 6usize),
            (66, 69, 3, 24, 22, 4),
            (72, 74, 2, 22, 21, 3),
        ] {
            let cs_bad = ColSpec { tprev, ti, b_step, w, q0_bits: q0, m_lim, emax: 20, tail: 31 };
            let mut bm = B::new();
            bm.allow_rec_free = true;
            let ring = bm.alloc_n(256);
            let dirty = bm.alloc_n(258);
            let sign_lane = bm.alloc();
            let q_reg = bm.alloc_n(ti);
            h_col_256(&mut bm, &ring, &q_reg, &cs_bad, sign_lane, &dirty);
            assert!(bm.peak > 673, "MUT_Q673_INV t={}->{} B={} expected peak > 673, got {}", tprev, ti, b_step, bm.peak);
            eprintln!("PASS MUT_Q673_INV_B{b_step} (t={tprev}->{ti}) CAUGHT: over-budget col hits {}Q > 673Q!", bm.peak);
        }

        set_lehmer_no_pool(false);
        set_lehmer_q_cap(0);
    }

    /// Gate 9 (`673 Q` FULL E2E): Streaming 64/64 Real Secp256k1 EC Point Addition at EXACT `Q == 673`!
    /// Hard-asserts `op_nq <= 673`, `width <= 673`, `peak <= 673`, `bad = 0/64`, `phase = 0x0`, `anc_garbage = 0`!
    #[test]
    fn l5_end_to_end_ec_point_add_673_gate_test() {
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

        let mut rng = Rng::new(2026121567);
        let mut cases = Vec::with_capacity(64);
        for _ in 0..64 {
            let k1 = to_u(&(rng.below(250) + N::from(1u64)));
            let k2 = to_u(&(rng.below(250) + N::from(1u64)));
            let t = curve.mul(curve.gx, curve.gy, k1);
            let o = curve.mul(curve.gx, curve.gy, k2);
            let e = curve.add(t.0, t.1, o.0, o.1);
            cases.push((t, o, e));
        }

        set_lehmer_q_cap(673);
        set_lehmer_no_pool(false);
        {
            let (pl_s, inv_s) = (pl_sched_q673(), inv_sched_q673());
            let tmp_path = std::env::temp_dir().join(format!("l5_ec_673_{}.ops.bin", std::process::id()));
            let _ = std::fs::remove_file(&tmp_path);
            std::env::set_var("LOWQ_EXACT_STREAM_PATH", &tmp_path);
            let mut b = B::new();
            let (xq, yq) = point_add_lehmer_pair(&mut b, &pl_s, &inv_s);
            let n_ops = b.finish_stream().expect("EC_673 stream active");
            std::env::remove_var("LOWQ_EXACT_STREAM_PATH");
            let nq = b.width() as usize;
            assert!(b.peak <= 673, "L5_SCHED_673 exceeded 673 Q: peak={}!", b.peak);
            assert!(nq <= 673, "L5_SCHED_673 width {nq} > 673!");

            let mut an = crate::circuit::OpsAnalyzer::new();
            let mut chunk = Vec::with_capacity(1 << 18);
            {
                let mut rdr = crate::ops_io::OpsReader::open(&tmp_path).expect("open EC_673 pass1");
                while rdr.read_chunk(&mut chunk, 1 << 18, true).expect("read EC_673 pass1") > 0 {
                    for op in &chunk { an.observe(op).expect("observe op"); }
                }
            }
            let (op_nq, op_nb, _op_nr, regs) = an.finish();
            assert!(op_nq <= 673, "L5_SCHED_673 op-level num_qubits {op_nq} > 673!");

            let mut h = sha3::Shake256::default();
            h.update(b"L5_SCHED_673");
            let mut xof = h.finalize_xof();
            let mut sim = crate::sim::Simulator::new(
                op_nq.max(nq as u64) as usize,
                (b.bits_end().max(op_nb) as usize).max(4004),
                &mut xof,
            );
            for (k, (t, o, _)) in cases.iter().enumerate() {
                sim.set_register(&regs[0], t.0, k);
                sim.set_register(&regs[1], t.1, k);
                sim.set_register(&regs[2], o.0, k);
                sim.set_register(&regs[3], o.1, k);
            }
            {
                let mut rdr = crate::ops_io::OpsReader::open(&tmp_path).expect("open EC_673 pass2");
                while rdr.read_chunk(&mut chunk, 1 << 18, true).expect("read EC_673 pass2") > 0 {
                    sim.apply_iter(chunk.iter());
                }
            }
            let _ = std::fs::remove_file(&tmp_path);

            let mut bad = 0usize;
            for (k, (_, _, e)) in cases.iter().enumerate() {
                if sim.get_register(&regs[0], k) != e.0 || sim.get_register(&regs[1], k) != e.1 {
                    bad += 1;
                }
            }
            let regq: std::collections::HashSet<u64> = xq.iter().chain(yq.iter()).map(|q| q.0).collect();
            let anc = (0..nq).filter(|&q| !regq.contains(&(q as u64)) && sim.qubits[q] != 0).count();
            eprintln!(
                "PASS L5_SCHED_673 FULL EC POINT ADD 64/64: bad={bad}/64 phase={:#x} anc_garbage={anc} op_nq={op_nq} width={nq} peak={} emitted_T={} ops={n_ops}",
                sim.phase, b.peak, b.tof
            );
            assert_eq!(sim.phase, 0, "L5_SCHED_673 phase garbage");
            assert_eq!(anc, 0, "L5_SCHED_673 ancilla garbage");
            assert_eq!(bad, 0, "L5_SCHED_673 EC point add mismatches: {bad}/64");
        }
        set_lehmer_q_cap(0);
    }
}
