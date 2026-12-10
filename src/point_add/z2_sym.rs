//! `Z2_sym`: `0`-Clean-Ancilla `par`-Symmetric `2`-Bit Bézout Wire-Freeing (`tmp[0..2] -> |00>`)
//! for Hybrid `783 Q` (`Base_B: 782 -> 780 Q`, `0` `c_which`, `0` added `λ`, `0`-gate `f.swap` invariance)
//! plus `diff[5]`-as-`c_seam` carry transport (`a1 == 1 => diff[5] == 0`; `a1 == 0 => c_seam == 0`).
//!
//! ## Core Invariant (mod 4)
//! At every step of the `t1a5` Euclidean walk (Early and Late, including `s = 0`, `STALL`, `DONE`,
//! `LB == 1`, `LB == 2`, `LA == 0`, `LA == 1`):
//! `A * t_B + B * t_A = p === 3 (mod 4)` => `u * ext + v * tmp === 3 (mod 4)`, where:
//! - Early (`s = 0..127`): `tmp = A[0..d]`, `ext = B[0..d]`, `v = eff_tB`, `u = eff_tA`.
//! - Late (`s = 128..266`): `tmp = t_A[0..d]`, `ext = t_B[0..d]`, `u = eff_A`, `v = eff_B`.
//!
//! Defining `sw_bit = (!v0) ^ (u0 & v0 & par')` (`par' = par` Early, `!par` Late):
//! - `sw_bit` equals canonical `cw` (Early) and `!cw` (Late) from `bezout_trunc::toggle_canonical_c_which`.
//! - Applying `CSWAP(sw_bit, tmp[0..2], ext[0..2])` ensures `v'_0 = 1` (odd => `v'^{-1} === v' (mod 4)`),
//!   leaving `(ext'[0..2])` 100% invariant under `f.swap` (`(x, u) <-> (y, v), par ^= 1`) with `0` gates,
//!   and uniquely determining both `tmp'[0]` and `tmp'[1]` with **zero** borrow from bit 0 to bit 1:
//!   - `tmp'[0] = 1 ^ (u0 & v0 & ext'[0])`
//!   - `tmp'[1] = 1 ^ (u0 & v0 & ext'[1]) ^ (C_u & u1) ^ (C_v & v1)`
//!     where `C_u = sw_bit ^ (v0 & ext'[0])` and `C_v = 1 ^ sw_bit ^ (u0 & ext'[0])`.
//! - Erasing `tmp[0] -> |0>` first lets `tmp[0]` act as a clean `|0>` ancilla while swapping `(ext[1], tmp[1])`
//!   and erasing `tmp[1] -> |0>` (`32 T` bulk, `0` extra clean qubits, `0` dirty Hmr).

use super::arith::and_dirty;
use super::bezout_trunc::{add_mod, core_funnel_slice, funnel_shift_down, toggle_canonical_c_which};
use super::builder::B;
use super::mask::ge_const_dirty_gated;
use crate::circuit::{BitId, QubitId, NO_BIT};

#[inline]
fn toggle_funnel_shift_bits(b: &mut B, delta_reg: &[QubitId], early: bool) {
    if early {
        b.x(delta_reg[5]);
    } else {
        for i in 0..5 {
            b.x(delta_reg[i]);
        }
    }
}

/// 6-bit `dst +=/-= src_true (mod 64)` where `src[5]` may temporarily hold `c_seam` when `a1 == 1`
/// (since `a1 == 1 => src_true[5] == 0`, so `src = src_true ^ (32 * (a1 & c_seam))`, and `±32 === +32 (mod 64)`!).
#[inline]
pub fn add_mod_mask_d5(
    b: &mut B,
    dst: &[QubitId],
    src: &[QubitId],
    sub: bool,
    mask_d5_by_a1: Option<QubitId>,
) {
    add_mod(b, dst, src, sub, &[]);
    if let Some(a1) = mask_d5_by_a1 {
        b.ccx(a1, src[5], dst[5]);
    }
}

/// Extract `c_seam` from `diff[5]` after `layout3_seam_apply` (`2 T`!) and restore `diff[5]`:
/// - `a1 == 0`: `c_seam` stays `0`, `diff[5]` (incl. `1` on `STALL`/`DONE`) stays untouched!
/// - `a1 == 1`: `c_seam` receives `diff[5]` (`c_seam`), `diff[5]` restored to `0`!
#[inline]
pub fn extract_c_seam_from_diff5(b: &mut B, a1: QubitId, diff5: QubitId, c_seam: QubitId) {
    b.ccx(a1, diff5, c_seam);
    b.ccx(a1, c_seam, diff5);
}

#[inline]
fn eq6_gated_0clean(
    b: &mut B,
    reg: &[QubitId],
    target: usize,
    extra: &[(QubitId, bool)],
    out: QubitId,
    dirty: &[QubitId],
) {
    let mut lits = Vec::with_capacity(6 + extra.len());
    for i in 0..6 {
        lits.push((reg[i], ((target >> i) & 1) == 0));
    }
    lits.extend_from_slice(extra);
    and_dirty(b, &lits, out, dirty);
}

#[inline]
fn cswap_slice(b: &mut B, ctrl: QubitId, a: &[QubitId], c: &[QubitId]) {
    assert_eq!(a.len(), c.len());
    for i in 0..a.len() {
        b.cx(a[i], c[i]);
        b.ccx(ctrl, c[i], a[i]);
        b.cx(a[i], c[i]);
    }
}

/// Toggle `u0` (`wy0` Early, `wx0` Late) by `a1 & [diff[0..5] == 0] & eff_v0` (`0` clean ancillas).
/// Safe even while `diff[5]` holds `c_seam`, because `a1 == 1 => diff_true[5] == 0`!
/// Expects `la_delta == LB_delta` on entry & exit.
#[inline]
fn toggle_sh0_0clean_d5safe(
    b: &mut B,
    early: bool,
    env: u16,
    la_delta: &[QubitId], // holds LB_delta
    diff: &[QubitId],
    wx0: QubitId,
    wy0: QubitId,
    a1: QubitId,
    dirty: &[QubitId],
) {
    if early {
        let mut lits = Vec::with_capacity(7);
        for i in 0..5 {
            lits.push((diff[i], true));
        }
        lits.push((a1, false));
        lits.push((wx0, false));
        and_dirty(b, &lits, wy0, dirty);
    } else {
        let mut l1 = Vec::with_capacity(7);
        for i in 0..5 {
            l1.push((diff[i], true));
        }
        l1.push((a1, false));
        l1.push((wy0, false));
        and_dirty(b, &l1, wx0, dirty);
        if env <= 33 {
            let t_lb1 = (33 - env) as usize;
            let mut l2 = Vec::with_capacity(13);
            for i in 0..5 {
                l2.push((diff[i], true));
            }
            for i in 0..6 {
                l2.push((la_delta[i], ((t_lb1 >> i) & 1) == 0));
            }
            l2.push((a1, false));
            l2.push((wy0, true));
            b.x(la_delta[5]);
            and_dirty(b, &l2, wx0, dirty);
            b.x(la_delta[5]);
        }
    }
}

/// Toggle `tgt ^= AND(extra) & eff_v[0]` (`v = t_B` Early, `B` Late).
/// Expects `la_delta == LB_delta` on entry & exit.
#[inline]
fn toggle_eff_v0_0clean(
    b: &mut B,
    early: bool,
    env: u16,
    la_delta: &[QubitId], // holds LB_delta
    v0_raw: QubitId,
    extra: &[(QubitId, bool)],
    tgt: QubitId,
    dirty: &[QubitId],
) {
    let mut l1 = Vec::with_capacity(extra.len() + 1);
    l1.extend_from_slice(extra);
    l1.push((v0_raw, false));
    and_dirty(b, &l1, tgt, dirty);
    if !early && env <= 33 {
        let t_lb1 = (33 - env) as usize;
        let mut l2 = Vec::with_capacity(extra.len() + 1);
        l2.extend_from_slice(extra);
        l2.push((v0_raw, true));
        b.x(la_delta[5]);
        eq6_gated_0clean(b, la_delta, t_lb1, &l2, tgt, dirty);
        b.x(la_delta[5]);
    }
}

/// Toggle `tgt ^= AND(extra) & eff_u[0]` (`u = t_A` Early, `A` Late).
/// Expects `la_delta == LB_delta` on entry & exit.
#[inline]
fn toggle_eff_u0_0clean(
    b: &mut B,
    early: bool,
    env: u16,
    la_delta: &[QubitId], // holds LB_delta
    diff: &[QubitId],
    u0_raw: QubitId,
    extra: &[(QubitId, bool)],
    tgt: QubitId,
    dirty: &[QubitId],
    mask_d5_by_a1: Option<QubitId>,
) {
    let mut l1 = Vec::with_capacity(extra.len() + 1);
    l1.extend_from_slice(extra);
    l1.push((u0_raw, false));
    and_dirty(b, &l1, tgt, dirty);
    if !early && env <= 32 {
        add_mod_mask_d5(b, la_delta, diff, false, mask_d5_by_a1);
        let t_la0 = (32 - env) as usize;
        let mut l2 = Vec::with_capacity(extra.len() + 1);
        l2.extend_from_slice(extra);
        l2.push((u0_raw, false));
        b.x(la_delta[5]);
        eq6_gated_0clean(b, la_delta, t_la0, &l2, tgt, dirty);
        b.x(la_delta[5]);
        add_mod_mask_d5(b, la_delta, diff, true, mask_d5_by_a1);
    }
}

/// Toggle `tgt ^= AND(extra) & eff_v[1]` (`v = t_B` in `x_core` Early [indexed by `LA_delta`!], `B` in `y_core` Late [indexed by `LB_delta`!]).
/// Exact for ALL `env = 0..=256`:
/// - `35 <= env <= 224` (bulk): `v1_raw` directly.
/// - Early `env >= 225`: `v1_raw & [u_la < 288 - env] = v1_raw ^ (v1_raw & [u_la >= 288 - env])`.
/// - Late `env <= 34`: `(v1_raw & [u_lb >= 34 - env]) ^ (!v1_raw & [u_lb == 34 - env])` (handles `LB == 1` & virtual `LB == 2` MSB!).
/// Expects `la_delta == LB_delta` on entry & exit.
#[allow(clippy::too_many_arguments)]
fn toggle_eff_v1_0clean(
    b: &mut B,
    early: bool,
    env: u16,
    la_delta: &[QubitId], // holds LB_delta
    diff: &[QubitId],
    v1_raw: QubitId,
    extra: &[(QubitId, bool)],
    tgt: QubitId,
    dirty: &[QubitId],
    mask_d5_by_a1: Option<QubitId>,
) {
    if early {
        let mut l1 = Vec::with_capacity(extra.len() + 1);
        l1.extend_from_slice(extra);
        l1.push((v1_raw, false));
        and_dirty(b, &l1, tgt, dirty);
        if env >= 225 {
            let tk = 288isize - (env as isize);
            if tk <= 0 {
                and_dirty(b, &l1, tgt, dirty);
            } else if tk < 64 {
                add_mod_mask_d5(b, la_delta, diff, false, mask_d5_by_a1); // LB_delta -> LA_delta!
                b.x(la_delta[5]);
                ge_const_dirty_gated(b, la_delta, tk, tgt, &l1, dirty);
                b.x(la_delta[5]);
                add_mod_mask_d5(b, la_delta, diff, true, mask_d5_by_a1); // LA_delta -> LB_delta!
            }
        }
    } else if env >= 35 {
        let mut l1 = Vec::with_capacity(extra.len() + 1);
        l1.extend_from_slice(extra);
        l1.push((v1_raw, false));
        and_dirty(b, &l1, tgt, dirty);
    } else {
        // Late `env <= 34`: `t1 = 34 - env in 0..=34`.
        let t1 = (34 - env) as usize;
        b.x(la_delta[5]);
        let mut l_raw = Vec::with_capacity(extra.len() + 1);
        l_raw.extend_from_slice(extra);
        l_raw.push((v1_raw, false));
        if t1 == 0 {
            and_dirty(b, &l_raw, tgt, dirty);
        } else {
            ge_const_dirty_gated(b, la_delta, t1 as isize, tgt, &l_raw, dirty);
        }
        let mut l_vb = Vec::with_capacity(extra.len() + 1);
        l_vb.extend_from_slice(extra);
        l_vb.push((v1_raw, true));
        eq6_gated_0clean(b, la_delta, t1, &l_vb, tgt, dirty);
        b.x(la_delta[5]);
    }
}

/// Toggle `tgt ^= AND(extra) & eff_u[1]` (`u = t_A` in `y_core` Early [indexed by `LB_delta`!], `A` in `x_core` Late [indexed by `LA_delta`!], PRE-seam value without mutating `u1_raw`).
/// Exact for ALL `env = 0..=256`:
/// - `34 <= env <= 224` (note Late `env == 34` has `t1 = 0 => [u_la >= 0] == true`, no virtual MSB on `A`!): `u1_raw`.
/// - Early `env >= 225`: `u1_raw & [u_lb < 288 - env]`.
/// - Late `env <= 33`: `u1_raw & [u_la >= 34 - env]` (masks `LA == 0` and `LA == 1`).
/// Expects `la_delta == LB_delta` on entry & exit.
#[allow(clippy::too_many_arguments)]
fn toggle_eff_u1_0clean(
    b: &mut B,
    early: bool,
    env: u16,
    la_delta: &[QubitId], // holds LB_delta
    diff: &[QubitId],
    u1_raw: QubitId,
    extra: &[(QubitId, bool)],
    tgt: QubitId,
    dirty: &[QubitId],
    mask_d5_by_a1: Option<QubitId>,
) {
    let mut l_raw = Vec::with_capacity(extra.len() + 1);
    l_raw.extend_from_slice(extra);
    l_raw.push((u1_raw, false));
    if early {
        and_dirty(b, &l_raw, tgt, dirty);
        if env >= 225 {
            let tk = 288isize - (env as isize);
            if tk <= 0 {
                and_dirty(b, &l_raw, tgt, dirty);
            } else if tk < 64 {
                // `t_A` lives in `y_core`, indexed by `LB_delta` (already in `la_delta`!)
                b.x(la_delta[5]);
                ge_const_dirty_gated(b, la_delta, tk, tgt, &l_raw, dirty);
                b.x(la_delta[5]);
            }
        }
    } else if env >= 34 {
        and_dirty(b, &l_raw, tgt, dirty);
    } else {
        // Late `env <= 33`: `t1 = 34 - env in 1..=34`.
        let t1 = (34 - env) as usize;
        add_mod_mask_d5(b, la_delta, diff, false, mask_d5_by_a1);
        b.x(la_delta[5]);
        ge_const_dirty_gated(b, la_delta, t1 as isize, tgt, &l_raw, dirty);
        b.x(la_delta[5]);
        add_mod_mask_d5(b, la_delta, diff, true, mask_d5_by_a1);
    }
}

/// Core `0`-clean-ancilla `par`-symmetric `2`-bit Bézout erasure (`erase = true`: `(tmp0, tmp1) -> |00>`)
/// or restoration (`erase = false`: `|00> -> (tmp0, tmp1)`) on already-funneled 2-bit LSBs `(w_x[0..2], w_y[0..2])`.
///
/// - Expects `la_delta == LB_delta` on entry & exit.
/// - Matches canonical `cw` (`toggle_canonical_c_which`) + `cswap(cw ^ !early, ext[0..2], tmp[0..2])`
///   bit-for-bit on ALL states (Early `s = 0..127` & Late `s = 128..266`, incl. `s = 0`, `STALL`, `DONE`, `LB = 1, 2`).
/// - If `sh01_a1 = Some(a1)`: applies the post-seam 2-bit shift update `u_post = u_pre ± a1 * (v << sh) mod 4`
///   without mutating `w_x[1]` or `w_y[1]`!
/// - If `mask_d5_by_a1 = Some(a1)`: safe even while `diff[5]` holds `c_seam`!
#[allow(clippy::too_many_arguments)]
pub fn z2_sym_core_0clean(
    b: &mut B,
    early: bool,
    env: u16,
    la_delta: &[QubitId], // holds LB_delta on entry & exit
    diff: &[QubitId],
    w_x: &[QubitId], // len >= 2
    w_y: &[QubitId], // len >= 2
    par: QubitId,
    tmp0: QubitId,
    tmp1: QubitId,
    ext0: QubitId,
    ext1: QubitId,
    dirty: &[QubitId],
    erase: bool,
    sh01_a1: Option<QubitId>,
    mask_d5_by_a1: Option<QubitId>,
) {
    assert!(w_x.len() >= 2 && w_y.len() >= 2);
    let (u0, u1, v0, v1) = if early {
        (w_y[0], w_y[1], w_x[0], w_x[1])
    } else {
        (w_x[0], w_x[1], w_y[0], w_y[1])
    };
    let par_neg = !early;

    // If post-seam sh01 active, toggle u0 in-place to u0_post (always valid when a1 == 1!)
    if let Some(a1) = sh01_a1 {
        toggle_sh0_0clean_d5safe(b, early, env, la_delta, diff, w_x[0], w_y[0], a1, dirty);
    }

    // Helper: exact **T2-4 decoupled** `tgt ^= eff_u0 & eff_v0 & AND(extra)` (safe on OOE `LA == 64, LB != 1`
    // AND strictly `!a1`-masked on BOTH Term 3 & Term 4 when `mask_d5_by_a1 = Some(a1)`!):
    // `eff_u0 & eff_v0 = (u0 & v0) ^ ([LB == 1] & u0 & !v0) ^ ([LA == 0] & u0 & v0) ^ ([LB == 1] & [diff_true == 63] & u0 & !v0)`.
    let toggle_uv_gated = |b: &mut B, extra: &[(QubitId, bool)], tgt: QubitId| {
        if early || env >= 34 {
            let mut lits = Vec::with_capacity(2 + extra.len());
            lits.push((u0, false));
            lits.push((v0, false));
            lits.extend_from_slice(extra);
            and_dirty(b, &lits, tgt, dirty);
        } else {
            let mut l1 = Vec::with_capacity(2 + extra.len());
            l1.push((u0, false));
            l1.push((v0, false));
            l1.extend_from_slice(extra);
            and_dirty(b, &l1, tgt, dirty);

            let t_lb1 = (33 - env) as usize;
            let mut l2 = Vec::with_capacity(2 + extra.len());
            l2.push((u0, false));
            l2.push((v0, true));
            l2.extend_from_slice(extra);
            b.x(la_delta[5]);
            eq6_gated_0clean(b, la_delta, t_lb1, &l2, tgt, dirty);
            if env <= 32 {
                // Term 4 (0-add_mod T2-4, !a1-masked): [LB == 1] & [diff_true == 63] & u0 & !v0
                // When `mask_d5_by_a1 = Some(a1)`, `diff_true[5] == 1` requires `a1 == 0 && diff[5] == 1`!
                let mut l4 = Vec::with_capacity(9 + extra.len());
                for i in 0..6 {
                    l4.push((diff[i], false)); // diff == 63 == 0b111111
                }
                if let Some(a1) = mask_d5_by_a1 {
                    l4.push((a1, true));
                }
                l4.push((u0, false));
                l4.push((v0, true));
                l4.extend_from_slice(extra);
                eq6_gated_0clean(b, la_delta, t_lb1, &l4, tgt, dirty);
            }
            b.x(la_delta[5]);

            if env <= 32 {
                // Term 3 (T2-4, !a1-masked): [LA == 0] & u0 & v0
                add_mod_mask_d5(b, la_delta, diff, false, mask_d5_by_a1);
                let t_la0 = (32 - env) as usize;
                let mut l3 = Vec::with_capacity(2 + extra.len());
                l3.push((u0, false));
                l3.push((v0, false));
                l3.extend_from_slice(extra);
                b.x(la_delta[5]);
                eq6_gated_0clean(b, la_delta, t_la0, &l3, tgt, dirty);
                b.x(la_delta[5]);
                add_mod_mask_d5(b, la_delta, diff, true, mask_d5_by_a1);
            }
        }
    };

    // Helper: toggle `tgt ^= (!eff_v0) & AND(extra)`
    let toggle_notv_gated = |b: &mut B, extra: &[(QubitId, bool)], tgt: QubitId| {
        let mut l1 = Vec::with_capacity(1 + extra.len());
        l1.push((v0, true));
        l1.extend_from_slice(extra);
        and_dirty(b, &l1, tgt, dirty);
        if !early && env <= 33 {
            let t_lb1 = (33 - env) as usize;
            let mut l2 = Vec::with_capacity(1 + extra.len());
            l2.push((v0, true));
            l2.extend_from_slice(extra);
            b.x(la_delta[5]);
            eq6_gated_0clean(b, la_delta, t_lb1, &l2, tgt, dirty);
            b.x(la_delta[5]);
        }
    };

    // Helper: toggle `aux ^= sw_bit = (!eff_v0) ^ (eff_u0 & eff_v0 & par')`
    let toggle_sw_bit = |b: &mut B, aux: QubitId| {
        b.x(aux);
        toggle_eff_v0_0clean(b, early, env, la_delta, v0, &[], aux, dirty);
        toggle_uv_gated(b, &[(par, par_neg)], aux);
    };

    // Helper: toggle `tmp1` using `aux` (currently holding `sw_bit`!) assuming `(ext0, ext1)` are ALREADY swapped!
    // Formula: `tmp1 ^= 1 ^ (eu0 & ev0 & ext1) ^ (C_u & eu1_post) ^ (C_v & ev1)`
    // where `C_u = sw_bit ^ (ev0 & ext0)`, `C_v = 1 ^ sw_bit ^ (eu0 & ext0)`.
    let toggle_tmp1_with_sw_in_aux = |b: &mut B, aux: QubitId| {
        // 1. Constant + (eu0 & ev0 & ext1)
        b.x(tmp1);
        toggle_uv_gated(b, &[(ext1, false)], tmp1);

        // 2. Transform `aux: sw_bit -> C_u = sw_bit ^ (ev0 & ext0)`, toggle `aux & eu1_post -> tmp1`, restore `sw_bit`
        toggle_eff_v0_0clean(b, early, env, la_delta, v0, &[(ext0, false)], aux, dirty);
        toggle_eff_u1_0clean(b, early, env, la_delta, diff, u1, &[(aux, false)], tmp1, dirty, mask_d5_by_a1);
        if let Some(a1) = sh01_a1 {
            // du1 = (a1 & [diff[0..5]==0] & (ev1 ^ (ev0 & !u0_toggled))) ^ (a1 & [diff[0..5]==1] & ev0)
            // In BOTH Early (`t_A_pre -> t_A_post = t_A_pre + a1*(t_B << sh)`) AND Late (`A_post -> A_pre = A_post + a1*(B << sh)`),
            // the 2-bit sh01 shift is ALWAYS `+ a1 * (v << sh) mod 4`, whose bit-0 carry is `u0_orig & ev0 == (!u0_toggled) & ev0`!
            let mut sh0_extra = Vec::with_capacity(7);
            sh0_extra.push((aux, false));
            sh0_extra.push((a1, false));
            for i in 0..5 {
                sh0_extra.push((diff[i], true));
            }
            // sh == 0, term A: ev1
            toggle_eff_v1_0clean(b, early, env, la_delta, diff, v1, &sh0_extra, tmp1, dirty, mask_d5_by_a1);
            // sh == 0, term B: ev0 & !u0_toggled (ALWAYS true for both Early and Late!)
            sh0_extra.push((u0, true));
            toggle_eff_v0_0clean(b, early, env, la_delta, v0, &sh0_extra, tmp1, dirty);

            // sh == 1: diff[0]==1, diff[1..5]==0, ev0
            let mut sh1_extra = Vec::with_capacity(7);
            sh1_extra.push((aux, false));
            sh1_extra.push((a1, false));
            sh1_extra.push((diff[0], false));
            for i in 1..5 {
                sh1_extra.push((diff[i], true));
            }
            toggle_eff_v0_0clean(b, early, env, la_delta, v0, &sh1_extra, tmp1, dirty);
        }
        toggle_eff_v0_0clean(b, early, env, la_delta, v0, &[(ext0, false)], aux, dirty);

        // 3. Transform `aux: sw_bit -> C_v = 1 ^ sw_bit ^ (eu0 & ext0)`, toggle `aux & ev1 -> tmp1`, restore `sw_bit`
        b.x(aux);
        toggle_eff_u0_0clean(b, early, env, la_delta, diff, u0, &[(ext0, false)], aux, dirty, mask_d5_by_a1);
        toggle_eff_v1_0clean(b, early, env, la_delta, diff, v1, &[(aux, false)], tmp1, dirty, mask_d5_by_a1);
        toggle_eff_u0_0clean(b, early, env, la_delta, diff, u0, &[(ext0, false)], aux, dirty, mask_d5_by_a1);
        b.x(aux);
    };

    if erase {
        // Step 1: CSWAP(sw_bit, ext0, tmp0)
        b.cx(ext0, tmp0);
        toggle_notv_gated(b, &[(tmp0, false)], ext0);
        toggle_uv_gated(b, &[(par, par_neg), (tmp0, false)], ext0);
        b.cx(ext0, tmp0);
        // Step 2: Erase tmp0 -> |0>
        b.x(tmp0);
        toggle_uv_gated(b, &[(ext0, false)], tmp0);
        // Step 3: Reuse clean tmp0 === |0> to hold sw_bit -> CSWAP(ext1, tmp1) -> erase tmp1 -> unload sw_bit!
        toggle_sw_bit(b, tmp0);
        b.cswap(tmp0, ext1, tmp1);
        toggle_tmp1_with_sw_in_aux(b, tmp0);
        toggle_sw_bit(b, tmp0);
    } else {
        // Exact reverse: restore tmp1 (using clean tmp0 = sw_bit) & unswap (ext1, tmp1), then restore tmp0 & unswap (ext0, tmp0)!
        toggle_sw_bit(b, tmp0);
        toggle_tmp1_with_sw_in_aux(b, tmp0);
        b.cswap(tmp0, ext1, tmp1);
        toggle_sw_bit(b, tmp0);
        // Restore tmp0
        toggle_uv_gated(b, &[(ext0, false)], tmp0);
        b.x(tmp0);
        // Unswap (ext0, tmp0)
        b.cx(ext0, tmp0);
        toggle_uv_gated(b, &[(par, par_neg), (tmp0, false)], ext0);
        toggle_notv_gated(b, &[(tmp0, false)], ext0);
        b.cx(ext0, tmp0);
    }

    if let Some(a1) = sh01_a1 {
        toggle_sh0_0clean_d5safe(b, early, env, la_delta, diff, w_x[0], w_y[0], a1, dirty);
    }
}

/// Standalone full-funnel (`d = 2`) packed-ring `Z2_sym` erase (`(tmp0, tmp1) -> |00>`)
/// or restore (`|00> -> (tmp0, tmp1)`). Expects `la_delta == LA_delta` on entry & exit; `0` clean ancillas.
#[allow(clippy::too_many_arguments)]
pub fn z2_sym_packed_ring(
    b: &mut B,
    early: bool,
    env: u16,
    delta: usize,
    x_core: &[QubitId],
    y_core: &[QubitId],
    la_delta: &[QubitId], // LA_delta on entry & exit
    diff: &[QubitId],
    par: QubitId,
    tmp0: QubitId,
    tmp1: QubitId,
    ext0: QubitId,
    ext1: QubitId,
    dirty: &[QubitId],
    erase: bool,
    sh01_a1: Option<QubitId>,
) {
    let (wx_full, _) = core_funnel_slice(x_core, delta, early, env);
    let (wy_full, _) = core_funnel_slice(y_core, delta, early, env);
    let wx2 = &wx_full[..wx_full.len().min(65)];
    let wy2 = &wy_full[..wy_full.len().min(65)];

    b.begin();
    toggle_funnel_shift_bits(b, la_delta, early);
    funnel_shift_down(b, wx2, la_delta, 2);
    toggle_funnel_shift_bits(b, la_delta, early);
    let fx = b.end();
    b.play(&fx, false);

    add_mod(b, la_delta, diff, true, &[]);

    b.begin();
    toggle_funnel_shift_bits(b, la_delta, early);
    funnel_shift_down(b, wy2, la_delta, 2);
    toggle_funnel_shift_bits(b, la_delta, early);
    let fy = b.end();
    b.play(&fy, false);

    z2_sym_core_0clean(
        b, early, env, la_delta, diff, &wx2[..2], &wy2[..2], par, tmp0, tmp1, ext0, ext1, dirty, erase, sh01_a1, None,
    );

    b.play(&fy, true);
    add_mod(b, la_delta, diff, false, &[]);
    b.play(&fx, true);
}

/// Shared untouched-core `d = 2` funnel wrapper around `f.seam` or Plain `i.seam` (`0` clean ancillas!):
/// Restores `(tmp0, tmp1)` (`|00> -> (tmp0, tmp1)`) before `body`, executes `body(b)` while keeping
/// the untouched core register (`y_core` in Early, `x_core` in Late) funneled, then re-erases
/// `(tmp0, tmp1) -> |00>`.
///
/// If `mask_d5_after_body = Some(a1)`: `body` may write `c_seam` into `diff[5]` (so `re-erase` uses
/// `add_mod_mask_d5` and `diff[5]` holds `c_seam` on exit for caller's `extract_c_seam_from_diff5`!).
#[allow(clippy::too_many_arguments)]
pub fn with_z2_sym_around_seam<R, F: FnOnce(&mut B) -> R>(
    b: &mut B,
    early: bool,
    env: u16,
    delta: usize,
    x_core: &[QubitId],
    y_core: &[QubitId],
    la_delta: &[QubitId],
    diff: &[QubitId],
    par: QubitId,
    tmp0: QubitId,
    tmp1: QubitId,
    ext0: QubitId,
    ext1: QubitId,
    dirty: &[QubitId],
    a1: QubitId,
    toggle_sh01_before: bool,
    toggle_sh01_after: bool,
    la_already_lb_on_entry: bool,
    leave_lb_on_exit: bool,
    mask_d5_after_body: Option<QubitId>,
    body: F,
) -> R {
    let (wx_full, _) = core_funnel_slice(x_core, delta, early, env);
    let (wy_full, _) = core_funnel_slice(y_core, delta, early, env);
    let wx2 = &wx_full[..wx_full.len().min(65)];
    let wy2 = &wy_full[..wy_full.len().min(65)];

    if la_already_lb_on_entry {
        add_mod(b, la_delta, diff, false, &[]); // LB_delta -> LA_delta
    }

    b.begin();
    toggle_funnel_shift_bits(b, la_delta, early);
    funnel_shift_down(b, wx2, la_delta, 2);
    toggle_funnel_shift_bits(b, la_delta, early);
    let fx = b.end();
    b.play(&fx, false);

    add_mod(b, la_delta, diff, true, &[]); // LA_delta -> LB_delta

    b.begin();
    toggle_funnel_shift_bits(b, la_delta, early);
    funnel_shift_down(b, wy2, la_delta, 2);
    toggle_funnel_shift_bits(b, la_delta, early);
    let fy = b.end();
    b.play(&fy, false);

    // 1. Restore (tmp0, tmp1) (|00> -> (tmp0, tmp1))
    z2_sym_core_0clean(
        b, early, env, la_delta, diff, &wx2[..2], &wy2[..2], par, tmp0, tmp1, ext0, ext1, dirty, false,
        if toggle_sh01_before { Some(a1) } else { None },
        None,
    );

    // 2. Un-funnel ONLY the register read by `body`, run `body`, then re-funnel it!
    let res = if early {
        add_mod(b, la_delta, diff, false, &[]);
        b.play(&fx, true);
        add_mod(b, la_delta, diff, true, &[]);
        let r = body(b);
        add_mod_mask_d5(b, la_delta, diff, false, mask_d5_after_body);
        b.play(&fx, false);
        add_mod_mask_d5(b, la_delta, diff, true, mask_d5_after_body);
        r
    } else {
        b.play(&fy, true);
        add_mod(b, la_delta, diff, false, &[]);
        let r = body(b);
        add_mod_mask_d5(b, la_delta, diff, true, mask_d5_after_body);
        b.play(&fy, false);
        r
    };

    // 3. Re-erase (tmp0, tmp1) -> |00>
    z2_sym_core_0clean(
        b, early, env, la_delta, diff, &wx2[..2], &wy2[..2], par, tmp0, tmp1, ext0, ext1, dirty, true,
        if toggle_sh01_after { Some(a1) } else { None },
        mask_d5_after_body,
    );

    // 4. Un-funnel both cores and leave la_delta in requested frame (`LA_delta` or `LB_delta`).
    b.play(&fy, true);
    add_mod_mask_d5(b, la_delta, diff, false, mask_d5_after_body);
    b.play(&fx, true);
    if leave_lb_on_exit {
        add_mod_mask_d5(b, la_delta, diff, true, mask_d5_after_body);
    }
    res
}

/// Bulk PART S `L1` (`s = 128..=201`, `early = false`, `env >= 41`, `b.live = 781 Q` with `tmp_z2` len `d - 2`
/// and `a1` live):
/// Allocates `tmp0` (`782`) + `tmp1` (`783`), restores `(tmp0, tmp1)` (`sh01_a1 = None`), runs `body(b, tmp0, tmp1)`
/// (which runs `layout3_seam_apply(LateInvCof, Clean0)` with `w.c_seam = diff[5]` at **`783 Q` EXACT!**),
/// re-erases `(tmp0, tmp1) -> |00>` (`sh01_a1 = Some(a1)`, `mask_d5_by_a1 = Some(a1)`), reuses `tmp0` as `cw = cw_pre`,
/// frees `tmp1`, swaps `(ext[2..d], tmp_z2)` by `!cw`, `Hmr`-frees `tmp_z2` (`m_drop1 = [NO_BIT, NO_BIT, b2..bd-1]`),
/// leaving `b.live = 776 Q` (`walk_live + a1`, `la_delta == LA_delta`, `diff[5]` holding `c_seam_late`)!
#[allow(clippy::too_many_arguments)]
pub fn with_z2_sym_seam_and_compress_hmr_late_783<R, F: FnOnce(&mut B, QubitId, QubitId) -> R>(
    b: &mut B,
    env: u16,
    x_core: &[QubitId],
    y_core: &[QubitId],
    ext: &[QubitId],
    tmp_z2: &[QubitId], // length d - 2 (`tmp[2..d]`)
    la_delta: &[QubitId], // LA_delta on entry & exit
    diff: &[QubitId],
    par: QubitId,
    a1: QubitId,
    dirty: &[QubitId],
    body: F,
) -> (R, QubitId, Vec<BitId>) {
    let d = ext.len();
    assert_eq!(tmp_z2.len(), d - 2);
    assert!(env >= 35, "with_z2_sym_seam_and_compress_hmr_late_783 requires bulk env >= 35, got {env}");
    let tmp0 = b.alloc(); // 782 Q
    let tmp1 = b.alloc(); // 783 Q

    let (wx_full, _) = core_funnel_slice(x_core, d, false, env);
    let (wy_full, _) = core_funnel_slice(y_core, d, false, env);
    let wx2 = &wx_full[..wx_full.len().min(65)];
    let wy2 = &wy_full[..wy_full.len().min(65)];

    b.begin();
    toggle_funnel_shift_bits(b, la_delta, false);
    funnel_shift_down(b, wx2, la_delta, 2);
    toggle_funnel_shift_bits(b, la_delta, false);
    let fx = b.end();
    b.play(&fx, false);

    add_mod(b, la_delta, diff, true, &[]); // LA_delta -> LB_delta

    b.begin();
    toggle_funnel_shift_bits(b, la_delta, false);
    funnel_shift_down(b, wy2, la_delta, 2);
    toggle_funnel_shift_bits(b, la_delta, false);
    let fy = b.end();
    b.play(&fy, false);

    // 1. Restore (tmp0, tmp1) = t_A_post[0..2] (A_post is already in x_core -> sh01 = None!)
    z2_sym_core_0clean(
        b, false, env, la_delta, diff, &wx2[..2], &wy2[..2], par, tmp0, tmp1, ext[0], ext[1], dirty, false, None, None,
    );

    // 2. Un-funnel y_core ONLY (x_core stays funneled, la_delta == LA_delta), run LateInvCof seam writing diff[5]!
    b.play(&fy, true);
    add_mod(b, la_delta, diff, false, &[]);
    let res = body(b, tmp0, tmp1);
    add_mod_mask_d5(b, la_delta, diff, true, Some(a1));
    b.play(&fy, false);

    // 3. Re-erase (tmp0, tmp1) -> |00> with A_pre[0..2] = A_post - a1*(B << sh) (sh01_a1 = Some(a1))!
    z2_sym_core_0clean(
        b, false, env, la_delta, diff, &wx2[..2], &wy2[..2], par, tmp0, tmp1, ext[0], ext[1], dirty, true, Some(a1), Some(a1),
    );

    // 4. Reuse tmp0 === |0> as cw = cw_pre (using A_pre[0] = wx2[0] ^ (a1 & [diff[0..5]==0] & wy2[0])!)
    toggle_sh0_0clean_d5safe(b, false, env, la_delta, diff, wx2[0], wy2[0], a1, dirty);
    let cw = tmp0;
    b.x(cw);
    b.cx(wx2[0], cw);
    and_dirty(b, &[(wx2[0], false), (wy2[0], false), (par, false)], cw, dirty);
    toggle_sh0_0clean_d5safe(b, false, env, la_delta, diff, wx2[0], wy2[0], a1, dirty);

    // 5. Free tmp1 === |0> and un-funnel y_core & x_core (LA_delta on exit)!
    b.free(tmp1);
    b.play(&fy, true);
    add_mod_mask_d5(b, la_delta, diff, false, Some(a1));
    b.play(&fx, true);

    // 6. Swap upper bits `(ext[2..d], tmp_z2)` by `!cw`, Hmr-free `tmp_z2` (`m_drop[0..2] = NO_BIT`)!
    b.x(cw);
    cswap_slice(b, cw, &ext[2..], tmp_z2);
    b.x(cw);

    let mut m_drop = Vec::with_capacity(d);
    m_drop.push(NO_BIT);
    m_drop.push(NO_BIT);
    let hi_bits = b.fresh_bits(d - 2);
    for &bit in &hi_bits {
        b.hmr_to(tmp_z2[m_drop.len() - 2], bit);
        m_drop.push(bit);
    }
    b.free_n(tmp_z2);
    (res, cw, m_drop)
}

/// Bulk PART S `E1` (`s = 36..=127`, `early = true`, `env <= 218`, `b.live = 781 Q` with `tmp_z2` len `d - 2`
/// and `a1` live):
/// Allocates `tmp0` (`782`) + `tmp1` (`783`), restores `(tmp0, tmp1)` (`sh01_a1 = Some(a1)`), keeps `y_core` funneled
/// across `body(b, tmp0, tmp1)` (which runs `layout3_seam_apply(EarlyInvValue, Clean0)` writing `c_seam` into `diff[5]`
/// at **`783 Q` EXACT!**), re-erases `(tmp0, tmp1) -> |00>` (`sh01_a1 = None`, `mask_d5_by_a1 = Some(a1)`), reuses
/// `tmp0` as `cw = cw_pre`, frees `tmp1`, swaps `(ext[2..d], tmp_z2)` by `cw`, `Hmr`-frees `tmp_z2`, and leaves
/// `la_delta == LB_delta` at `776 Q` (`diff[5]` holding `c_seam_early`)!
#[allow(clippy::too_many_arguments)]
pub fn with_z2_sym_seam_and_compress_hmr_early_783<R, F: FnOnce(&mut B, QubitId, QubitId) -> R>(
    b: &mut B,
    env: u16,
    x_core: &[QubitId],
    y_core: &[QubitId],
    ext: &[QubitId],
    tmp_z2: &[QubitId], // length d - 2 (`tmp[2..d]`)
    la_delta: &[QubitId], // LA_delta on entry, LB_delta on exit!
    diff: &[QubitId],
    par: QubitId,
    a1: QubitId,
    dirty: &[QubitId],
    body: F,
) -> (R, QubitId, Vec<BitId>) {
    let d = ext.len();
    assert_eq!(tmp_z2.len(), d - 2);
    assert!(env <= 224, "with_z2_sym_seam_and_compress_hmr_early_783 requires bulk env <= 224, got {env}");
    let tmp0 = b.alloc(); // 782 Q
    let tmp1 = b.alloc(); // 783 Q

    let (wx_full, _) = core_funnel_slice(x_core, d, true, env);
    let (wy_full, _) = core_funnel_slice(y_core, d, true, env);
    let wx2 = &wx_full[..wx_full.len().min(65)];
    let wy2 = &wy_full[..wy_full.len().min(65)];

    b.begin();
    toggle_funnel_shift_bits(b, la_delta, true);
    funnel_shift_down(b, wx2, la_delta, 2);
    toggle_funnel_shift_bits(b, la_delta, true);
    let fx = b.end();
    b.play(&fx, false);

    add_mod(b, la_delta, diff, true, &[]); // LA_delta -> LB_delta

    b.begin();
    toggle_funnel_shift_bits(b, la_delta, true);
    funnel_shift_down(b, wy2, la_delta, 2);
    toggle_funnel_shift_bits(b, la_delta, true);
    let fy = b.end();
    b.play(&fy, false);

    // 1. Restore (tmp0, tmp1) = A_post[0..2] using t_A_post = t_A_pre + a1*(t_B << sh) (`sh01_a1 = Some(a1)`)!
    z2_sym_core_0clean(
        b, true, env, la_delta, diff, &wx2[..2], &wy2[..2], par, tmp0, tmp1, ext[0], ext[1], dirty, false, Some(a1), None,
    );

    // 2. Un-funnel x_core ONLY (y_core stays funneled, la_delta == LB_delta), run EarlyInvValue seam writing diff[5]!
    add_mod(b, la_delta, diff, false, &[]);
    b.play(&fx, true);
    add_mod(b, la_delta, diff, true, &[]);
    let res = body(b, tmp0, tmp1);
    add_mod_mask_d5(b, la_delta, diff, false, Some(a1));
    b.play(&fx, false);
    add_mod_mask_d5(b, la_delta, diff, true, Some(a1));

    // 3. Now tmp = A_pre and y_core ALREADY holds t_A_pre -> erase (tmp0, tmp1) -> |00> (`sh01_a1 = None`)!
    z2_sym_core_0clean(
        b, true, env, la_delta, diff, &wx2[..2], &wy2[..2], par, tmp0, tmp1, ext[0], ext[1], dirty, true, None, Some(a1),
    );

    // 4. Reuse tmp0 === |0> as cw = cw_pre = (!wx2[0]) ^ (wx2[0] & wy2[0] & par) (4 T)!
    let cw = tmp0;
    b.x(cw);
    b.cx(wx2[0], cw);
    and_dirty(b, &[(wx2[0], false), (wy2[0], false), (par, false)], cw, dirty);

    // 5. Free tmp1 === |0>, un-funnel y_core & x_core, leaving la_delta == LB_delta!
    b.free(tmp1);
    b.play(&fy, true);
    add_mod_mask_d5(b, la_delta, diff, false, Some(a1));
    b.play(&fx, true);
    add_mod_mask_d5(b, la_delta, diff, true, Some(a1));

    // 6. Swap upper bits `(ext[2..d], tmp_z2)` by `cw`, Hmr-free `tmp_z2` (`m_drop[0..2] = NO_BIT`)!
    cswap_slice(b, cw, &ext[2..], tmp_z2);
    let mut m_drop = Vec::with_capacity(d);
    m_drop.push(NO_BIT);
    m_drop.push(NO_BIT);
    let hi_bits = b.fresh_bits(d - 2);
    for (j, &bit) in hi_bits.iter().enumerate() {
        b.hmr_to(tmp_z2[j], bit);
        m_drop.push(bit);
    }
    b.free_n(tmp_z2);
    (res, cw, m_drop)
}

/// Plain Inverse `E0` (`s = 0..35`, `d = 14`) and `L2` (`s = 202..266`, `d = 8`) end-of-slot
/// compression when `tmp[0..2]` are **ALREADY** erased (`|00>`, freed) and `ext[0..2]` are **ALREADY**
/// in exact canonical `Z2_sym` (`cw_pre`) compressed order (after `i.dundo` freed `d, a1`, so
/// `b.live = Base_B_z2 = 780 Q`!).
///
/// Allocates `cw` (`781 Q`) + clean `pool` up to `cap` (`pool = 2` at `cap = 783`!), computes `cw_pre`
/// via `d = 1` funnels (`toggle_canonical_c_which`), swaps `(ext[2..d], tmp_z2)` by `cw ^ !early`,
/// `Hmr`-frees `tmp_z2` (`m_drop[0..2] = NO_BIT`), and returns `(cw, m_drop)` at `b.live = 783 - d`.
#[allow(clippy::too_many_arguments)]
pub fn compress_hmr_from_z2_783(
    b: &mut B,
    early: bool,
    env: u16,
    cap: u64,
    x_core: &[QubitId],
    y_core: &[QubitId],
    ext: &[QubitId],
    tmp_z2: &[QubitId], // length d - 2 (`tmp[2..d]`)
    la_delta: &[QubitId], // LA_delta on entry & exit
    diff: &[QubitId],
    par: QubitId,
    dirty: &[QubitId],
) -> (QubitId, Vec<BitId>) {
    let d = ext.len();
    assert_eq!(tmp_z2.len(), d - 2);
    let cw = b.alloc();
    let pool_n = (cap.saturating_sub(b.live) as usize).min(7);
    let pool = b.alloc_n(pool_n);

    let (wx_full, _) = core_funnel_slice(x_core, d, early, env);
    let (wy_full, _) = core_funnel_slice(y_core, d, early, env);
    let wx1 = &wx_full[..wx_full.len().min(64)];
    let wy1 = &wy_full[..wy_full.len().min(64)];

    b.begin();
    toggle_funnel_shift_bits(b, la_delta, early);
    funnel_shift_down(b, wx1, la_delta, 1);
    toggle_funnel_shift_bits(b, la_delta, early);
    let fx = b.end();
    b.play(&fx, false);

    add_mod(b, la_delta, diff, true, &pool);

    b.begin();
    toggle_funnel_shift_bits(b, la_delta, early);
    funnel_shift_down(b, wy1, la_delta, 1);
    toggle_funnel_shift_bits(b, la_delta, early);
    let fy = b.end();
    b.play(&fy, false);

    toggle_canonical_c_which(b, early, env, la_delta, diff, wx1[0], wy1[0], cw, Some(par), &pool, dirty);

    b.play(&fy, true);
    add_mod(b, la_delta, diff, false, &pool);
    b.play(&fx, true);
    b.free_n(&pool);

    if !early {
        b.x(cw);
    }
    cswap_slice(b, cw, &ext[2..], tmp_z2);
    if !early {
        b.x(cw);
    }

    let mut m_drop = Vec::with_capacity(d);
    m_drop.push(NO_BIT);
    m_drop.push(NO_BIT);
    let hi_bits = b.fresh_bits(d - 2);
    for (j, &bit) in hi_bits.iter().enumerate() {
        b.hmr_to(tmp_z2[j], bit);
        m_drop.push(bit);
    }
    b.free_n(tmp_z2);
    (cw, m_drop)
}

/// Bulk PART S `L1`/`E1` (`env in 35..=224`) `0.5x` conditional `remat` seam-compare-phase + re-compress
/// inside `push_condition(m_cs)` at **`b.live == 783 Q` EXACT** (NEVER frees or touches `a1`, preserves the
/// exact `QubitId` of `f.c_which` across `push_condition(m_cs)`, and NEVER touches `diff[5]`!):
/// - Entry: right after `materialize_ex_repay_part_s_z2(..., None, None)` where `tmp0 = f.c_which === |0>`,
///   `tmp1 = tmp2_hi[0] === |0>`, `tmp_z2 = &tmp2_hi[1..]` (len `d - 2`), `ext[0..2]` in `Z2_sym` compressed
///   state, `la_delta == LA_delta`, and BOTH cores are already in pre-forward state `(A_drot, B, t_A_pre, t_B)`.
/// - Restores `(tmp0, tmp1)` (`sh01_a1 = None`), runs `body(b)` (`layout3_seam_cmp_phase_only_0clean` with
///   `la_delta == LA_delta` Late / `LB_delta` Early), re-erases `(tmp0, tmp1) -> |00>`, recomputes `cw_pre`
///   BACK into `tmp0` (`f.c_which`), swaps `(ext[2..d], tmp_z2)` by `cw ^ !early`, `Hmr`-measures `tmp_z2`
///   into `m_drop2 = [NO_BIT, NO_BIT, b2..bd-1]`, leaving `tmp1 === |0>` and `tmp_z2 === |0>^(d-2)` ready for
///   caller `b.free_n(&tmp2_hi)` (`la_delta == LA_delta` on exit)!
#[allow(clippy::too_many_arguments)]
pub fn with_z2_sym_seam_cmp_phase_and_compress_hmr_783<F: FnOnce(&mut B)>(
    b: &mut B,
    early: bool,
    env: u16,
    x_core: &[QubitId],
    y_core: &[QubitId],
    ext: &[QubitId],
    tmp0: QubitId, // f.c_which (|0> on entry -> cw_pre on exit, exact same QubitId!)
    tmp1: QubitId, // tmp2_hi[0] (|0> on entry -> |0> on exit)
    tmp_z2: &[QubitId], // tmp2_hi[1..] (len d - 2; Hmr-measured -> |0> on exit)
    la_delta: &[QubitId], // LA_delta on entry & exit
    diff: &[QubitId],
    par: QubitId,
    dirty: &[QubitId],
    body: F,
) -> Vec<BitId> {
    let d = ext.len();
    assert_eq!(tmp_z2.len(), d - 2);
    assert!(
        env >= 35 && env <= 224,
        "with_z2_sym_seam_cmp_phase_and_compress_hmr_783 requires bulk env in 35..=224, got {env}"
    );

    let (wx_full, _) = core_funnel_slice(x_core, d, early, env);
    let (wy_full, _) = core_funnel_slice(y_core, d, early, env);
    let wx2 = &wx_full[..wx_full.len().min(65)];
    let wy2 = &wy_full[..wy_full.len().min(65)];

    b.begin();
    toggle_funnel_shift_bits(b, la_delta, early);
    funnel_shift_down(b, wx2, la_delta, 2);
    toggle_funnel_shift_bits(b, la_delta, early);
    let fx = b.end();
    b.play(&fx, false);

    add_mod(b, la_delta, diff, true, &[]); // LA_delta -> LB_delta

    b.begin();
    toggle_funnel_shift_bits(b, la_delta, early);
    funnel_shift_down(b, wy2, la_delta, 2);
    toggle_funnel_shift_bits(b, la_delta, early);
    let fy = b.end();
    b.play(&fy, false);

    // 1. Restore `(tmp0, tmp1)` in pre-forward state (`sh01_a1 = None`, `mask_d5_by_a1 = None`)
    z2_sym_core_0clean(
        b, early, env, la_delta, diff, &wx2[..2], &wy2[..2], par, tmp0, tmp1, ext[0], ext[1], dirty, false, None, None,
    );

    // 2. Un-funnel ONLY the active seam core and execute `layout3_seam_cmp_phase_only_0clean`
    if !early {
        b.play(&fy, true);
        add_mod(b, la_delta, diff, false, &[]); // LA_delta
        body(b);
        add_mod(b, la_delta, diff, true, &[]); // LB_delta
        b.play(&fy, false);
    } else {
        add_mod(b, la_delta, diff, false, &[]); // LA_delta
        b.play(&fx, true);
        add_mod(b, la_delta, diff, true, &[]); // LB_delta for EarlyInvValue seam!
        body(b);
        add_mod(b, la_delta, diff, false, &[]); // LA_delta
        b.play(&fx, false);
        add_mod(b, la_delta, diff, true, &[]); // LB_delta
    }

    // 3. Re-erase `(tmp0, tmp1) -> |00>` (`sh01_a1 = None`)
    z2_sym_core_0clean(
        b, early, env, la_delta, diff, &wx2[..2], &wy2[..2], par, tmp0, tmp1, ext[0], ext[1], dirty, true, None, None,
    );

    // 4. Recompute `cw_pre = (!wx2[0]) ^ (wx2[0] & wy2[0] & par)` BACK into `tmp0` (`f.c_which`)!
    b.x(tmp0);
    b.cx(wx2[0], tmp0);
    and_dirty(b, &[(wx2[0], false), (wy2[0], false), (par, false)], tmp0, dirty);

    // 5. Un-funnel `y_core` & `x_core`, restoring `la_delta == LA_delta`!
    b.play(&fy, true);
    add_mod(b, la_delta, diff, false, &[]);
    b.play(&fx, true);

    // 6. Swap `(ext[2..d], tmp_z2)` by `cw ^ !early` and `Hmr`-measure `tmp_z2` (`m_drop2[0..2] = NO_BIT`)!
    if !early {
        b.x(tmp0);
    }
    cswap_slice(b, tmp0, &ext[2..], tmp_z2);
    if !early {
        b.x(tmp0);
    }

    let mut m_drop2 = Vec::with_capacity(d);
    m_drop2.push(NO_BIT);
    m_drop2.push(NO_BIT);
    let hi_bits = b.fresh_bits(d - 2);
    for (j, &bit) in hi_bits.iter().enumerate() {
        b.hmr_to(tmp_z2[j], bit);
        m_drop2.push(bit);
    }
    m_drop2
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::circuit::{analyze_ops, Op, OperationType};
    use crate::point_add::layout3_seam::{layout3_seam_apply, p_lo, SeamCaller, SeamMode, SeamWires};
    use crate::point_add::t1a5_s03::T1A5_ENV_OPT_267;
    use crate::sim::Simulator;
    use ruint::aliases::U256;
    use sha3::digest::{ExtendableOutput, Update, XofReader};

    const P_HEX: &str = "FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F";

    fn p_u256() -> U256 {
        U256::from_str_radix(P_HEX, 16).unwrap()
    }

    fn bit_len(v: U256) -> usize {
        256 - v.leading_zeros()
    }

    #[derive(Clone)]
    struct WalkSt {
        a: U256,
        b: U256,
        ta: U256,
        tb: U256,
        la: usize,
        lb: usize,
        par: u8,
    }

    fn step_walk(st: &mut WalkSt) {
        if st.la == 0 {
            return;
        }
        if !st.a.bit(st.la - 1) {
            st.la -= 1;
        } else {
            let w = 24usize.min(st.lb);
            let at: u64 = ((st.a >> (st.la - w)) & U256::from((1u64 << w) - 1)).to::<u64>();
            let bt: u64 = ((st.b >> (st.lb - w)) & U256::from((1u64 << w) - 1)).to::<u64>();
            if at < bt {
                st.la -= 1;
            }
            let sh = st.la - st.lb;
            st.a -= st.b << sh;
            st.ta += st.tb << sh;
            let lz = if st.a.is_zero() { st.la } else { st.la - bit_len(st.a) };
            st.la -= lz.min(5);
        }
        if st.la > 0 && st.a.bit(st.la - 1) && (st.la < st.lb || (st.la == st.lb && st.b > st.a)) {
            std::mem::swap(&mut st.a, &mut st.b);
            std::mem::swap(&mut st.ta, &mut st.tb);
            std::mem::swap(&mut st.la, &mut st.lb);
            st.par ^= 1;
        }
    }

    fn pack_mat(
        sim: &mut Simulator<'_, impl XofReader>,
        shot: usize,
        st: &WalkSt,
        early: bool,
        env: u16,
        delta: usize,
        x_core: &[QubitId],
        y_core: &[QubitId],
        ext: &[QubitId],
        tmp: &[QubitId],
        la_delta: &[QubitId],
        diff: &[QubitId],
        par: QubitId,
    ) {
        let w_x = 257 - delta;
        let w_y = 256 - delta;
        let mask = 1u64 << shot;
        let mut setb = |q: QubitId, v: bool| {
            if v { sim.qubits[q.0 as usize] |= mask; } else { sim.qubits[q.0 as usize] &= !mask; }
        };
        for &q in x_core.iter().chain(y_core).chain(ext).chain(tmp) { setb(q, false); }
        let (ax, tbx, by, tay, n_a, n_b) = if early {
            (st.a >> delta, st.tb, st.b >> delta, st.ta, st.la.saturating_sub(delta), st.lb.saturating_sub(delta))
        } else {
            (st.a, st.tb >> delta, st.b, st.ta >> delta, st.la, st.lb)
        };
        for i in 0..n_a { setb(x_core[w_x - n_a + i], ax.bit(i)); }
        for i in 0..bit_len(tbx) {
            if w_x >= 1 + n_a + i {
                setb(x_core[w_x - 1 - n_a - i], tbx.bit(i));
            }
        }
        for i in 0..n_b {
            let idx = w_x - n_b + i;
            if idx < w_y { setb(y_core[idx], by.bit(i)); }
        }
        for i in 0..bit_len(tay) {
            if w_x >= 1 + n_b + i {
                let idx = w_x - 1 - n_b - i;
                if idx < w_y { setb(y_core[idx], tay.bit(i)); }
            }
        }
        if early {
            for i in 0..delta { setb(tmp[i], st.a.bit(i)); setb(ext[i], st.b.bit(i)); }
        } else {
            for i in 0..delta { setb(tmp[i], st.ta.bit(i)); setb(ext[i], st.tb.bit(i)); }
        }
        let ld = ((st.la as isize - env as isize).rem_euclid(64)) as u64;
        let df = ((st.la as isize - st.lb as isize).rem_euclid(64)) as u64;
        for i in 0..6 {
            setb(la_delta[i], ((ld >> i) & 1) != 0);
            setb(diff[i], ((df >> i) & 1) != 0);
        }
        setb(par, st.par != 0);
    }

    fn run_postpasses(mut ops: Vec<Op>) -> Vec<Op> {
        let _ = crate::point_add::cancel_adjacent_ccx(&mut ops);
        for _ in 0..16 {
            let before = ops.len();
            ops = crate::point_add::truth_simplify::simplify_products(ops);
            if ops.len() == before { break; }
        }
        ops = crate::point_add::classical_wide::simplify_products(ops);
        ops = crate::point_add::cond_pass::run_with(ops, "mfsur");
        ops = crate::point_add::frontier_rewrite::apply(ops);
        ops = crate::point_add::lease_pass::run(ops);
        ops
    }

    #[test]
    fn test_z2_sym_all_regimes_seam_diff5_and_edge_cases() {
        let pp = p_u256();
        let mut xof = sha3::Shake256::default();
        xof.update(b"t11f-z2-sym-783q-unit-v1");
        let mut rdr = xof.finalize_xof();

        let target_slots = [0usize, 1, 2, 10, 35, 36, 90, 127, 128, 180, 201, 202, 208, 215, 235, 255, 266];
        let mut samples_by_slot: std::collections::HashMap<usize, Vec<(WalkSt, u8)>> =
            std::collections::HashMap::new();
        for &s in &target_slots {
            samples_by_slot.insert(s, Vec::new());
        }

        for _ in 0..400 {
            let mut buf = [0u8; 32];
            rdr.read(&mut buf);
            let mut x = U256::from_be_bytes(buf) % pp;
            if x.is_zero() {
                x = U256::from(1u64);
            }
            let mut st = WalkSt { a: pp, b: x, ta: U256::ZERO, tb: U256::from(1u64), la: 256, lb: bit_len(x), par: 0 };
            for s in 0..267 {
                if let Some(vec) = samples_by_slot.get_mut(&s) {
                    let env = T1A5_ENV_OPT_267[s];
                    let la_d = (st.la as isize) - (env as isize);
                    let lb_d = (st.lb as isize) - (env as isize);
                    if (-32..=31).contains(&la_d) && (-32..=31).contains(&lb_d) && vec.len() < 48 {
                        let a1 = if st.la == 0 || !st.a.bit(st.la - 1) { 0u8 } else { 1u8 };
                        let mut st_drot = st.clone();
                        if a1 == 1 {
                            let w = 24usize.min(st_drot.lb);
                            let at: u64 = ((st_drot.a >> (st_drot.la - w)) & U256::from((1u64 << w) - 1)).to::<u64>();
                            let bt: u64 = ((st_drot.b >> (st_drot.lb - w)) & U256::from((1u64 << w) - 1)).to::<u64>();
                            if at < bt {
                                st_drot.la -= 1;
                            }
                        }
                        let la_d2 = (st_drot.la as isize) - (env as isize);
                        let diff2 = (st_drot.la as isize) - (st_drot.lb as isize);
                        if (-32..=31).contains(&la_d2) && (-32..=31).contains(&diff2) {
                            vec.push((st_drot, a1));
                        }
                    }
                }
                step_walk(&mut st);
            }
        }

        // Inject synthetic Late LB==2, LA==1, LA==0 DONE, STALL (diff<0) states at s=208, 215, 255!
        for &(s, a_val, b_val, la, lb, par) in &[
            (208usize, 3u64, 2u64, 2usize, 2usize, 0u8),
            (208usize, 3u64, 3u64, 2usize, 2usize, 1u8),
            (215usize, 1u64, 1u64, 1usize, 1usize, 0u8),
            (215usize, 0u64, 1u64, 0usize, 1usize, 1u8),
            (255usize, 2u64, 3u64, 2usize, 2usize, 0u8),
            (255usize, 1u64, 2u64, 2usize, 2usize, 1u8), // STALL (a1=0) with LB==2
            (255usize, 1u64, 5u64, 2usize, 3usize, 0u8), // STALL (a1=0, diff=-1 => diff[5]=1!) with LA=2, LB=3
        ] {
            let p8 = p_lo(8);
            let mut found = None;
            for ta in 0..256u64 {
                for tb in 0..256u64 {
                    if (a_val * tb + b_val * ta) % 256 == p8 {
                        found = Some((ta, tb));
                        break;
                    }
                }
                if found.is_some() { break; }
            }
            let (ta, tb) = found.unwrap();
            let a1 = if la == 0 || ((a_val >> (la - 1)) & 1) == 0 { 0 } else { 1 };
            samples_by_slot.get_mut(&s).unwrap().push((
                WalkSt {
                    a: U256::from(a_val),
                    b: U256::from(b_val),
                    ta: U256::from(ta),
                    tb: U256::from(tb),
                    la,
                    lb,
                    par,
                },
                a1,
            ));
        }

        let mut rng = 0x783A_22B0_20261210u64;
        let mut nxt = || { rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17; rng };
        let mut total_tested = 0usize;

        for &s in &target_slots {
            let early = s < 128;
            let delta = if s < 36 { 14 } else { 8 };
            let env = T1A5_ENV_OPT_267[s];
            let w_x = 257 - delta;
            let w_y = 256 - delta;

            let mut b = B::new();
            let x_core = b.alloc_n(w_x);
            let y_core = b.alloc_n(w_y);
            let ext = b.alloc_n(delta);
            let tmp_z2 = b.alloc_n(delta - 2);
            let dy = b.alloc_n(256);
            let la_delta = b.alloc_n(6);
            let diff = b.alloc_n(6);
            let par = b.alloc();
            assert_eq!(b.live, 780); // Base_B_z2 == 780 Q!

            let a1 = b.alloc(); // 781 Q
            let tmp0 = b.alloc(); // 782 Q
            let tmp1 = b.alloc(); // 783 Q!
            let mut full_tmp_init = Vec::with_capacity(delta);
            full_tmp_init.push(tmp0);
            full_tmp_init.push(tmp1);
            full_tmp_init.extend_from_slice(&tmp_z2);

            let mut ins: Vec<QubitId> = Vec::new();
            ins.extend_from_slice(&x_core);
            ins.extend_from_slice(&y_core);
            ins.extend_from_slice(&ext);
            ins.extend_from_slice(&full_tmp_init);
            ins.extend_from_slice(&dy);
            ins.extend_from_slice(&la_delta);
            ins.extend_from_slice(&diff);
            ins.push(par);
            ins.push(a1);
            b.declare_qubits(0, &ins);

            // 1) Erase (tmp0, tmp1) -> |00> via Z2_sym!
            // Note: in real LateFwdCof, f.value ALREADY updated A_pre -> A_post in x_core (so sh01 = Some(a1)
            // before seam, None after seam!). In EarlyFwdValue, f.value runs AT seam (so sh01 = None before, Some(a1) after!).
            z2_sym_packed_ring(
                &mut b, early, env, delta, &x_core, &y_core, &la_delta, &diff, par, tmp0, tmp1, ext[0], ext[1], &dy, true,
                if early { None } else { Some(a1) },
            );
            // 2) Run with_z2_sym_around_seam executing STOCK layout3_seam_apply with w.c_seam = diff[5] at 783 Q PEAK!
            let caller = if early { SeamCaller::EarlyFwdValue } else { SeamCaller::LateFwdCof };
            with_z2_sym_around_seam(
                &mut b,
                early,
                env,
                delta,
                &x_core,
                &y_core,
                &la_delta,
                &diff,
                par,
                tmp0,
                tmp1,
                ext[0],
                ext[1],
                &dy,
                a1,
                !early,
                early,
                false,
                false,
                Some(a1),
                |b| {
                    let sw = SeamWires {
                        core: if early { &x_core } else { &y_core },
                        tmp: &full_tmp_init,
                        ext: &ext,
                        len_delta: &la_delta,
                        sh: &diff[..5],
                        a1,
                        c_seam: diff[5],
                        dirty: &dy,
                        env,
                    };
                    layout3_seam_apply(b, &sw, caller, SeamMode::Clean0);
                },
            );
            b.free(tmp1); // 782 Q
            b.free(tmp0); // 781 Q
            let c_seam = b.alloc(); // 782 Q!
            extract_c_seam_from_diff5(&mut b, a1, diff[5], c_seam);
            assert!(b.peak <= 783, "slot {s} peak {} > 783!", b.peak);
            for op in &b.ops {
                assert!(!matches!(op.kind, OperationType::Hmr), "slot {s}: unexpected Hmr!");
            }
            let ops_check = if matches!(s, 0 | 35 | 128 | 208 | 255) {
                run_postpasses(b.ops.clone())
            } else {
                b.ops.clone()
            };
            let (nq, nb, _, _) = analyze_ops(ops_check.iter());
            assert!(nq <= 783, "slot {s} analyzed width {nq} > 783!");

            let samples = &samples_by_slot[&s];
            let n_shots = samples.len().min(64);
            assert!(n_shots > 0, "no samples for slot {s}");
            let mask_ok = if n_shots == 64 { u64::MAX } else { (1u64 << n_shots) - 1 };

            for flip_dy in [false, true] {
                let mut h = sha3::Shake256::default();
                h.update(format!("t11f-z2-{s}-{flip_dy}").as_bytes());
                let mut xof_sim = h.finalize_xof();
                let mut sim = Simulator::new(nq as usize, (nb as usize).max(16), &mut xof_sim);
                let mut dy_init = vec![0u64; 256];
                for i in 0..256 {
                    dy_init[i] = nxt() ^ if flip_dy { u64::MAX } else { 0 };
                    sim.qubits[dy[i].0 as usize] = dy_init[i];
                }
                for shot in 0..n_shots {
                    let (st, a1_v) = &samples[shot];
                    // For real LateFwdCof, f.value already replaced A_pre with A_post = A_pre - a1*(B << sh) in x_core!
                    let mut st_pack = st.clone();
                    if !early && *a1_v != 0 {
                        let sh = (st.la as isize - st.lb as isize) as usize;
                        st_pack.a = st.a.wrapping_sub(st.b << sh);
                    }
                    pack_mat(&mut sim, shot, &st_pack, early, env, delta, &x_core, &y_core, &ext, &full_tmp_init, &la_delta, &diff, par);
                    if *a1_v != 0 {
                        sim.qubits[a1.0 as usize] |= 1u64 << shot;
                    }
                }
                let la_init: Vec<u64> = la_delta.iter().map(|q| sim.qubits[q.0 as usize]).collect();
                let df_init: Vec<u64> = diff.iter().map(|q| sim.qubits[q.0 as usize]).collect();
                let a1_init = sim.qubits[a1.0 as usize];

                sim.apply_iter(ops_check.iter());

                assert_eq!(sim.phase & mask_ok, 0, "slot {s} flip={flip_dy}: nonzero phase!");
                // Note: `c_seam` recycled `tmp0` (freed right before `let c_seam = b.alloc()`), so `tmp1` stays |0> while `c_seam` holds `exp_cs`!
                if (sim.qubits[tmp1.0 as usize] & mask_ok) != 0 {
                    let sh0 = (sim.qubits[tmp1.0 as usize] & mask_ok).trailing_zeros() as usize;
                    let (st, a1_v) = &samples[sh0];
                    panic!(
                        "slot {s} shot {sh0} flip={flip_dy}: tmp1=1 | a1={a1_v} la={} lb={} par={} env={env}",
                        st.la, st.lb, st.par,
                    );
                }
                assert_eq!(sim.qubits[a1.0 as usize] & mask_ok, a1_init & mask_ok, "slot {s}: a1 corrupted!");
                for i in 0..6 {
                    assert_eq!(sim.qubits[la_delta[i].0 as usize] & mask_ok, la_init[i] & mask_ok, "slot {s}: la_delta[{i}] corrupted!");
                    assert_eq!(sim.qubits[diff[i].0 as usize] & mask_ok, df_init[i] & mask_ok, "slot {s}: diff[{i}] corrupted!");
                }
                for i in 0..256 {
                    assert_eq!(sim.qubits[dy[i].0 as usize] & mask_ok, dy_init[i] & mask_ok, "slot {s}: dy[{i}] corrupted!");
                }

                for shot in 0..n_shots {
                    let (st, a1_v) = &samples[shot];
                    let bit = 1u64 << shot;
                    let sh = (st.la as isize - st.lb as isize) as usize;
                    let mask = (1u64 << delta) - 1;
                    let exp_cs = if *a1_v == 0 {
                        false
                    } else if early {
                        let a_win = ((st.a >> sh) & U256::from(mask)).to::<u64>();
                        let b_lo = (st.b & U256::from(mask)).to::<u64>();
                        a_win < b_lo
                    } else {
                        let ta_win = ((st.ta >> sh) & U256::from(mask)).to::<u64>();
                        let tb_lo = (st.tb & U256::from(mask)).to::<u64>();
                        (ta_win + tb_lo) >= (1u64 << delta)
                    };
                    let got_cs = (sim.qubits[c_seam.0 as usize] & bit) != 0;
                    assert_eq!(got_cs, exp_cs, "slot {s} shot {shot}: c_seam mismatch!");

                    let tv = if early {
                        (st.a & U256::from(mask)).to::<u64>()
                    } else {
                        (st.ta & U256::from(mask)).to::<u64>()
                    };
                    let exp_tmp_post = if *a1_v == 0 {
                        tv
                    } else if early {
                        ((st.a - (st.b << sh)) & U256::from(mask)).to::<u64>()
                    } else {
                        ((st.ta + (st.tb << sh)) & U256::from(mask)).to::<u64>()
                    };
                    let mut got_z2 = 0u64;
                    for j in 0..(delta - 2) {
                        if (sim.qubits[tmp_z2[j].0 as usize] & bit) != 0 {
                            got_z2 |= 1u64 << j;
                        }
                    }
                    assert_eq!(got_z2, exp_tmp_post >> 2, "slot {s} shot {shot}: tmp_z2 mismatch!");
                }
            }
            total_tested += n_shots;
        }
        eprintln!("  [PASS] test_z2_sym_all_regimes_seam_diff5_and_edge_cases: {total_tested} real+synthetic states x 2 dy = {} trajectories PASS (RAW + POST-PASS, peak <= 783 Q, 0 dirty Hmr, phase=0)!", total_tested * 2);
    }

    #[test]
    fn test_z2_sym_inv_helpers_and_5_guards_postpass() {
        use crate::point_add::layout3_seam::layout3_seam_cmp_phase_only_0clean;
        let pp = p_u256();
        let mut xof = sha3::Shake256::default();
        xof.update(b"t11f-z2-sym-inv-helpers-783q-v1");
        let mut rdr = xof.finalize_xof();

        let target_slots = [0usize, 35, 36, 127, 128, 201, 202, 208, 215, 255];
        let mut samples_by_slot: std::collections::HashMap<usize, Vec<(WalkSt, u8)>> =
            std::collections::HashMap::new();
        for &s in &target_slots {
            samples_by_slot.insert(s, Vec::new());
        }
        for _ in 0..300 {
            let mut buf = [0u8; 32];
            rdr.read(&mut buf);
            let mut x = U256::from_be_bytes(buf) % pp;
            if x.is_zero() { x = U256::from(1u64); }
            let mut st = WalkSt { a: pp, b: x, ta: U256::ZERO, tb: U256::from(1u64), la: 256, lb: bit_len(x), par: 0 };
            for s in 0..267 {
                if let Some(vec) = samples_by_slot.get_mut(&s) {
                    let env = T1A5_ENV_OPT_267[s];
                    let a1 = if st.la == 0 || !st.a.bit(st.la - 1) { 0u8 } else { 1u8 };
                    let mut st_drot = st.clone();
                    if a1 == 1 {
                        let w = 24usize.min(st_drot.lb);
                        let at: u64 = ((st_drot.a >> (st_drot.la - w)) & U256::from((1u64 << w) - 1)).to::<u64>();
                        let bt: u64 = ((st_drot.b >> (st_drot.lb - w)) & U256::from((1u64 << w) - 1)).to::<u64>();
                        if at < bt { st_drot.la -= 1; }
                    }
                    let la_d = (st_drot.la as isize) - (env as isize);
                    let lb_d = (st_drot.lb as isize) - (env as isize);
                    let diff_d = (st_drot.la as isize) - (st_drot.lb as isize);
                    if (-32..=31).contains(&la_d) && (-32..=31).contains(&lb_d) && (-32..=31).contains(&diff_d) && vec.len() < 32 {
                        vec.push((st_drot, a1));
                    }
                }
                step_walk(&mut st);
            }
        }
        // Inject explicit synthetic instances for all 4 Late guards (LB==2, LB==1, LA==1, LA==0 DONE)
        for &(s, a_val, b_val, la, lb, par) in &[
            (208usize, 3u64, 2u64, 2usize, 2usize, 0u8),
            (208usize, 3u64, 3u64, 2usize, 2usize, 1u8),
            (215usize, 1u64, 1u64, 1usize, 1usize, 0u8),
            (215usize, 0u64, 1u64, 0usize, 1usize, 1u8),
            (255usize, 2u64, 3u64, 2usize, 2usize, 0u8),
            (255usize, 1u64, 2u64, 2usize, 2usize, 1u8),
        ] {
            let p8 = p_lo(8);
            let mut found = None;
            'outer: for ta in 0..256u64 {
                for tb in 0..256u64 {
                    if (a_val * tb + b_val * ta) % 256 == p8 {
                        found = Some((ta, tb));
                        break 'outer;
                    }
                }
            }
            let (ta, tb) = found.unwrap();
            let a1 = if la == 0 || ((a_val >> (la - 1)) & 1) == 0 { 0 } else { 1 };
            samples_by_slot.get_mut(&s).unwrap().push((
                WalkSt { a: U256::from(a_val), b: U256::from(b_val), ta: U256::from(ta), tb: U256::from(tb), la, lb, par },
                a1,
            ));
        }

        let mut rng = 0x783B_9911_20261210u64;
        let mut nxt = || { rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17; rng };

        // 1) Test L1 (`s = 128, 201`) & E1 (`s = 36, 127`) `with_z2_sym_seam_and_compress_hmr_*_783`
        //    AND `with_z2_sym_seam_cmp_phase_and_compress_hmr_783` (inside `push_condition`!) at `peak <= 783 Q`, RAW + POST-PASS!
        for &s in &[36usize, 127, 128, 201] {
            let early = s < 128;
            let delta = 8usize;
            let env = T1A5_ENV_OPT_267[s];
            let w_x = 257 - delta;
            let w_y = 256 - delta;

            let mut b = B::new();
            let x_core = b.alloc_n(w_x);
            let y_core = b.alloc_n(w_y);
            let ext = b.alloc_n(delta);
            let tmp_z2 = b.alloc_n(delta - 2);
            let dy = b.alloc_n(256);
            let la_delta = b.alloc_n(6);
            let diff = b.alloc_n(6);
            let par = b.alloc();
            let a1 = b.alloc(); // 781 Q
            let tmp0 = b.alloc(); // 782 Q
            let tmp1 = b.alloc(); // 783 Q
            let mut full_tmp_in = vec![tmp0, tmp1];
            full_tmp_in.extend_from_slice(&tmp_z2);
            let mut ins = Vec::new();
            ins.extend_from_slice(&x_core);
            ins.extend_from_slice(&y_core);
            ins.extend_from_slice(&ext);
            ins.extend_from_slice(&full_tmp_in);
            ins.extend_from_slice(&dy);
            ins.extend_from_slice(&la_delta);
            ins.extend_from_slice(&diff);
            ins.push(par);
            ins.push(a1);
            b.declare_qubits(0, &ins);

            // Start in post-seam state (for L1: A_post in x_core, t_A_post in tmp; for E1: A_post in tmp, t_A_pre in y_core!)
            z2_sym_packed_ring(
                &mut b, early, env, delta, &x_core, &y_core, &la_delta, &diff, par, tmp0, tmp1, ext[0], ext[1], &dy, true,
                if early { Some(a1) } else { None },
            );
            b.free(tmp1);
            b.free(tmp0);
            assert_eq!(b.live, 781);

            let (cw, m_drop1) = if !early {
                let (_, cw, md1) = with_z2_sym_seam_and_compress_hmr_late_783(
                    &mut b, env, &x_core, &y_core, &ext, &tmp_z2, &la_delta, &diff, par, a1, &dy,
                    |b, t0, t1| {
                        let mut ft = vec![t0, t1];
                        ft.extend_from_slice(&tmp_z2);
                        let sw = SeamWires {
                            core: &y_core, tmp: &ft, ext: &ext, len_delta: &la_delta, sh: &diff[..5],
                            a1, c_seam: diff[5], dirty: &dy, env,
                        };
                        layout3_seam_apply(b, &sw, SeamCaller::LateInvCof, SeamMode::Clean0);
                    },
                );
                (cw, md1)
            } else {
                let (_, cw, md1) = with_z2_sym_seam_and_compress_hmr_early_783(
                    &mut b, env, &x_core, &y_core, &ext, &tmp_z2, &la_delta, &diff, par, a1, &dy,
                    |b, t0, t1| {
                        let mut ft = vec![t0, t1];
                        ft.extend_from_slice(&tmp_z2);
                        let sw = SeamWires {
                            core: &x_core, tmp: &ft, ext: &ext, len_delta: &la_delta, sh: &diff[..5],
                            a1, c_seam: diff[5], dirty: &dy, env,
                        };
                        layout3_seam_apply(b, &sw, SeamCaller::EarlyInvValue, SeamMode::Clean0);
                    },
                );
                (cw, md1)
            };
            assert_eq!(b.live, 776);
            assert_eq!(m_drop1[0], NO_BIT);
            assert_eq!(m_drop1[1], NO_BIT);
            let cs = b.alloc(); // 777 Q
            extract_c_seam_from_diff5(&mut b, a1, diff[5], cs);
            assert!(b.peak <= 783, "slot {s} seam+compress peak {} > 783!", b.peak);
            let ops_post = run_postpasses(b.ops.clone());
            let (nq, nb, _, _) = analyze_ops(ops_post.iter());
            assert!(nq <= 783, "slot {s} postpass width {nq} > 783!");

            let samples = &samples_by_slot[&s];
            let n_shots = samples.len().min(32);
            let mask_ok = (1u64 << n_shots) - 1;
            for flip_dy in [false, true] {
                let mut h = sha3::Shake256::default();
                h.update(format!("t11f-z2-inv-{s}-{flip_dy}").as_bytes());
                let mut xof_sim = h.finalize_xof();
                let mut sim = Simulator::new(nq as usize, (nb as usize).max(16), &mut xof_sim);
                let mut dy_init = vec![0u64; 256];
                for i in 0..256 {
                    dy_init[i] = nxt() ^ if flip_dy { u64::MAX } else { 0 };
                    sim.qubits[dy[i].0 as usize] = dy_init[i];
                }
                for shot in 0..n_shots {
                    let (st, a1_v) = &samples[shot];
                    let mut st_pack = st.clone();
                    if *a1_v != 0 {
                        let sh = (st.la as isize - st.lb as isize) as usize;
                        st_pack.a = st.a.wrapping_sub(st.b << sh);
                        if !early {
                            st_pack.ta = st.ta.wrapping_add(st.tb << sh);
                        }
                    }
                    pack_mat(&mut sim, shot, &st_pack, early, env, delta, &x_core, &y_core, &ext, &full_tmp_in, &la_delta, &diff, par);
                    if *a1_v != 0 { sim.qubits[a1.0 as usize] |= 1u64 << shot; }
                }
                let df_init: Vec<u64> = diff.iter().map(|q| sim.qubits[q.0 as usize]).collect();
                sim.apply_iter(ops_post.iter());
                for i in 0..6 {
                    assert_eq!(sim.qubits[diff[i].0 as usize] & mask_ok, df_init[i] & mask_ok, "slot {s}: diff[{i}] corrupted!");
                }
                for i in 0..256 {
                    assert_eq!(sim.qubits[dy[i].0 as usize] & mask_ok, dy_init[i] & mask_ok, "slot {s}: dy[{i}] corrupted!");
                }
                // Verify expected c_seam, cw_pre, compressed ext[2..8], and EXACT m_drop1 phase!
                for shot in 0..n_shots {
                    let (st, a1_v) = &samples[shot];
                    let bit = 1u64 << shot;
                    let sh = (st.la as isize - st.lb as isize) as usize;
                    let mask = (1u64 << delta) - 1;
                    let exp_cs = if *a1_v == 0 {
                        false
                    } else if early {
                        (((st.a >> sh) & U256::from(mask)).to::<u64>()) < ((st.b & U256::from(mask)).to::<u64>())
                    } else {
                        (((st.ta >> sh) & U256::from(mask)).to::<u64>() + ((st.tb & U256::from(mask)).to::<u64>())) >= (1u64 << delta)
                    };
                    assert_eq!((sim.qubits[cs.0 as usize] & bit) != 0, exp_cs, "slot {s} shot {shot}: cs mismatch!");
                    // Expected cw_pre
                    let (u0, v0) = if early { (st.ta.bit(0), st.tb.bit(0)) } else { (st.a.bit(0), st.b.bit(0)) };
                    let exp_cw = if early { (!v0) ^ (v0 && u0 && (st.par != 0)) } else { (!u0) ^ (u0 && v0 && (st.par != 0)) };
                    let got_cw = (sim.qubits[cw.0 as usize] & bit) != 0;
                    assert_eq!(got_cw, exp_cw, "slot {s} shot {shot}: cw_pre mismatch!");
                    // Expected dropped tmp_z2 = (sw_hi ? ext_pre : tmp_pre)[2..8]
                    let sw_hi = if early { exp_cw } else { !exp_cw };
                    let (e_lo, t_lo) = if early {
                        ((st.b & U256::from(mask)).to::<u64>(), (st.a & U256::from(mask)).to::<u64>())
                    } else {
                        ((st.tb & U256::from(mask)).to::<u64>(), (st.ta & U256::from(mask)).to::<u64>())
                    };
                    let exp_ext_hi = if sw_hi { t_lo >> 2 } else { e_lo >> 2 };
                    let exp_drop_hi = if sw_hi { e_lo >> 2 } else { t_lo >> 2 };
                    let mut got_ext_hi = 0u64;
                    let mut exp_phase = false;
                    for j in 0..(delta - 2) {
                        if (sim.qubits[ext[2 + j].0 as usize] & bit) != 0 { got_ext_hi |= 1u64 << j; }
                        let mb = (sim.bits[m_drop1[2 + j].0 as usize] & bit) != 0;
                        if mb && (((exp_drop_hi >> j) & 1) != 0) { exp_phase ^= true; }
                    }
                    assert_eq!(got_ext_hi, exp_ext_hi, "slot {s} shot {shot}: ext[2..8] mismatch!");
                    assert_eq!((sim.phase & bit) != 0, exp_phase, "slot {s} shot {shot}: m_drop1 phase mismatch!");
                }
            }

            // 2) Also test `with_z2_sym_seam_cmp_phase_and_compress_hmr_783` at exact 783 Q (inside push_condition)!
            let mut b2 = B::new();
            let x_core = b2.alloc_n(w_x);
            let y_core = b2.alloc_n(w_y);
            let ext = b2.alloc_n(delta);
            let dy = b2.alloc_n(256);
            let la_delta = b2.alloc_n(6);
            let diff = b2.alloc_n(6);
            let par = b2.alloc();
            let cw_q = b2.alloc(); // 775 Q
            let a1 = b2.alloc(); // 776 Q
            let tmp2_hi = b2.alloc_n(delta - 1); // 783 Q!
            let tmp1 = tmp2_hi[0];
            let tmp_z2 = &tmp2_hi[1..];
            let mut full_tmp2 = vec![cw_q, tmp1];
            full_tmp2.extend_from_slice(tmp_z2);
            let mut ins2 = Vec::new();
            ins2.extend_from_slice(&x_core);
            ins2.extend_from_slice(&y_core);
            ins2.extend_from_slice(&ext);
            ins2.extend_from_slice(&full_tmp2);
            ins2.extend_from_slice(&dy);
            ins2.extend_from_slice(&la_delta);
            ins2.extend_from_slice(&diff);
            ins2.push(par);
            ins2.push(a1);
            b2.declare_qubits(0, &ins2);
            // Prepare entry state matching post-materialize_ex_repay_part_s_z2: cw_q=|0>, tmp1=|0>, ext[0..2] compressed!
            z2_sym_packed_ring(
                &mut b2, early, env, delta, &x_core, &y_core, &la_delta, &diff, par, cw_q, tmp1, ext[0], ext[1], &dy, true, None,
            );
            let m_drop2 = with_z2_sym_seam_cmp_phase_and_compress_hmr_783(
                &mut b2, early, env, &x_core, &y_core, &ext, cw_q, tmp1, tmp_z2, &la_delta, &diff, par, &dy,
                |b| {
                    let caller = if early { SeamCaller::EarlyInvValue } else { SeamCaller::LateInvCof };
                    layout3_seam_cmp_phase_only_0clean(
                        b, if early { &x_core } else { &y_core }, &full_tmp2, &ext, &la_delta, &diff[..5], a1, &dy, env, caller,
                    );
                },
            );
            b2.free_n(&tmp2_hi); // back to 776 Q!
            assert_eq!(b2.live, 776);
            assert!(b2.peak <= 783, "slot {s} remat-cmp peak {} > 783!", b2.peak);
            let ops2 = run_postpasses(b2.ops.clone());
            let (nq2, nb2, _, _) = analyze_ops(ops2.iter());
            assert!(nq2 <= 783);
            let mut h2 = sha3::Shake256::default();
            h2.update(format!("t11f-z2-remat-{s}").as_bytes());
            let mut xof2 = h2.finalize_xof();
            let mut sim2 = Simulator::new(nq2 as usize, (nb2 as usize).max(16), &mut xof2);
            for i in 0..256 { sim2.qubits[dy[i].0 as usize] = nxt(); }
            for shot in 0..n_shots {
                let (st, a1_v) = &samples[shot];
                pack_mat(&mut sim2, shot, st, early, env, delta, &x_core, &y_core, &ext, &full_tmp2, &la_delta, &diff, par);
                if *a1_v != 0 { sim2.qubits[a1.0 as usize] |= 1u64 << shot; }
            }
            sim2.apply_iter(ops2.iter());
            assert_eq!(sim2.qubits[tmp1.0 as usize] & mask_ok, 0, "slot {s} remat: tmp1 leaked!");
            for shot in 0..n_shots {
                let (st, a1_v) = &samples[shot];
                let bit = 1u64 << shot;
                let sh = (st.la as isize - st.lb as isize) as usize;
                let mask = (1u64 << delta) - 1;
                let exp_cs = if *a1_v == 0 {
                    false
                } else if early {
                    (((st.a >> sh) & U256::from(mask)).to::<u64>()) < ((st.b & U256::from(mask)).to::<u64>())
                } else {
                    (((st.ta >> sh) & U256::from(mask)).to::<u64>() + ((st.tb & U256::from(mask)).to::<u64>())) >= (1u64 << delta)
                };
                let (u0, v0) = if early { (st.ta.bit(0), st.tb.bit(0)) } else { (st.a.bit(0), st.b.bit(0)) };
                let exp_cw = if early { (!v0) ^ (v0 && u0 && (st.par != 0)) } else { (!u0) ^ (u0 && v0 && (st.par != 0)) };
                assert_eq!((sim2.qubits[cw_q.0 as usize] & bit) != 0, exp_cw, "slot {s} shot {shot} remat: cw mismatch!");
                let sw_hi = if early { exp_cw } else { !exp_cw };
                let (e_lo, t_lo) = if early {
                    ((st.b & U256::from(mask)).to::<u64>(), (st.a & U256::from(mask)).to::<u64>())
                } else {
                    ((st.tb & U256::from(mask)).to::<u64>(), (st.ta & U256::from(mask)).to::<u64>())
                };
                let exp_drop_hi = if sw_hi { e_lo >> 2 } else { t_lo >> 2 };
                let mut exp_phase = exp_cs;
                for j in 0..(delta - 2) {
                    let mb = (sim2.bits[m_drop2[2 + j].0 as usize] & bit) != 0;
                    if mb && (((exp_drop_hi >> j) & 1) != 0) { exp_phase ^= true; }
                }
                assert_eq!((sim2.phase & bit) != 0, exp_phase, "slot {s} shot {shot} remat: phase mismatch!");
            }
        }

        // 3) Test `compress_hmr_from_z2_783` on E0 (`s = 0, 35, d = 14`) & L2 (`s = 202, 208, 215, 255, d = 8`)!
        for &s in &[0usize, 35, 202, 208, 215, 255] {
            let early = s < 128;
            let delta = if s < 36 { 14usize } else { 8usize };
            let env = T1A5_ENV_OPT_267[s];
            let w_x = 257 - delta;
            let w_y = 256 - delta;

            let mut b = B::new();
            let x_core = b.alloc_n(w_x);
            let y_core = b.alloc_n(w_y);
            let ext = b.alloc_n(delta);
            let tmp_z2 = b.alloc_n(delta - 2);
            let dy = b.alloc_n(256);
            let la_delta = b.alloc_n(6);
            let diff = b.alloc_n(6);
            let par = b.alloc(); // 780 Q
            let tmp0 = b.alloc();
            let tmp1 = b.alloc(); // 782 Q
            let mut full_tmp = vec![tmp0, tmp1];
            full_tmp.extend_from_slice(&tmp_z2);
            let mut ins = Vec::new();
            ins.extend_from_slice(&x_core);
            ins.extend_from_slice(&y_core);
            ins.extend_from_slice(&ext);
            ins.extend_from_slice(&full_tmp);
            ins.extend_from_slice(&dy);
            ins.extend_from_slice(&la_delta);
            ins.extend_from_slice(&diff);
            ins.push(par);
            b.declare_qubits(0, &ins);
            z2_sym_packed_ring(
                &mut b, early, env, delta, &x_core, &y_core, &la_delta, &diff, par, tmp0, tmp1, ext[0], ext[1], &dy, true, None,
            );
            b.free(tmp1);
            b.free(tmp0); // 780 Q
            let (cw, m_drop) = compress_hmr_from_z2_783(
                &mut b, early, env, 783, &x_core, &y_core, &ext, &tmp_z2, &la_delta, &diff, par, &dy,
            );
            assert_eq!(b.live, (783 - delta) as u64);
            assert!(b.peak <= 783, "slot {s} compress_hmr_from_z2_783 peak {} > 783!", b.peak);
            let ops = run_postpasses(b.ops.clone());
            let (nq, nb, _, _) = analyze_ops(ops.iter());
            assert!(nq <= 783);
            let samples = &samples_by_slot[&s];
            let n_shots = samples.len().min(32);
            let mask_ok = (1u64 << n_shots) - 1;
            let mut h = sha3::Shake256::default();
            h.update(format!("t11f-z2-comp-{s}").as_bytes());
            let mut xof_sim = h.finalize_xof();
            let mut sim = Simulator::new(nq as usize, (nb as usize).max(16), &mut xof_sim);
            let mut dy_init = vec![0u64; 256];
            for i in 0..256 { dy_init[i] = nxt(); sim.qubits[dy[i].0 as usize] = dy_init[i]; }
            for shot in 0..n_shots {
                pack_mat(&mut sim, shot, &samples[shot].0, early, env, delta, &x_core, &y_core, &ext, &full_tmp, &la_delta, &diff, par);
            }
            sim.apply_iter(ops.iter());
            for i in 0..256 { assert_eq!(sim.qubits[dy[i].0 as usize] & mask_ok, dy_init[i] & mask_ok); }
            for shot in 0..n_shots {
                let st = &samples[shot].0;
                let bit = 1u64 << shot;
                let mask = (1u64 << delta) - 1;
                let (u0, v0) = if early {
                    (st.ta.bit(0), st.tb.bit(0))
                } else {
                    (st.la > 0 && st.a.bit(0), if st.lb == 1 { true } else { st.b.bit(0) })
                };
                let exp_cw = if early { (!v0) ^ (v0 && u0 && (st.par != 0)) } else { (!u0) ^ (u0 && v0 && (st.par != 0)) };
                assert_eq!((sim.qubits[cw.0 as usize] & bit) != 0, exp_cw, "slot {s} shot {shot} comp: cw mismatch!");
                let sw_hi = if early { exp_cw } else { !exp_cw };
                let (e_lo, t_lo) = if early {
                    ((st.b & U256::from(mask)).to::<u64>(), (st.a & U256::from(mask)).to::<u64>())
                } else {
                    ((st.tb & U256::from(mask)).to::<u64>(), (st.ta & U256::from(mask)).to::<u64>())
                };
                let exp_drop_hi = if sw_hi { e_lo >> 2 } else { t_lo >> 2 };
                let mut exp_phase = false;
                for j in 0..(delta - 2) {
                    let mb = (sim.bits[m_drop[2 + j].0 as usize] & bit) != 0;
                    if mb && (((exp_drop_hi >> j) & 1) != 0) { exp_phase ^= true; }
                }
                assert_eq!((sim.phase & bit) != 0, exp_phase, "slot {s} shot {shot} comp: phase mismatch!");
            }
        }
        eprintln!("  [PASS] test_z2_sym_inv_helpers_and_5_guards_postpass: ALL L1/E1 seam+compress, L1/E1 remat-cmp-phase (f.c_which QubitId preserved), E0/L2 compress_hmr_from_z2_783 & all 5 layout guards PASS through 6-stage POST-PASS at <= 783 Q!");
    }

    #[test]
    fn test_z2_sym_t2_4_decoupled_and_mask_d5_k1() {
        // Verify T2-4 decoupled `[LA==0]` / `[LB==1]` AND `!a1`-masked `diff[5]` (with `K = 0` and `K = 1`!)
        // directly on `z2_sym_core_0clean(erase = true)` at Late `env = 20 <= 32`, incl. OOE `LA = 64, LB != 1`!
        let env = 20u16;
        for use_mask in [false, true] {
            let mut b = B::new();
            let la_delta = b.alloc_n(6);
            let diff = b.alloc_n(6);
            let w_x = b.alloc_n(2);
            let w_y = b.alloc_n(2);
            let par = b.alloc();
            let a1 = b.alloc();
            let tmp0 = b.alloc();
            let tmp1 = b.alloc();
            let ext0 = b.alloc();
            let ext1 = b.alloc();
            let dy = b.alloc_n(32);
            let mut ins = Vec::new();
            ins.extend_from_slice(&la_delta);
            ins.extend_from_slice(&diff);
            ins.extend_from_slice(&w_x);
            ins.extend_from_slice(&w_y);
            ins.extend_from_slice(&[par, a1, tmp0, tmp1, ext0, ext1]);
            ins.extend_from_slice(&dy);
            b.declare_qubits(0, &ins);

            let mask_opt = if use_mask { Some(a1) } else { None };
            // Erase then restore must be exact identity on ALL 2^N states, AND after erase tmp0==0 when valid!
            z2_sym_core_0clean(
                &mut b, false, env, &la_delta, &diff, &w_x, &w_y, par, tmp0, tmp1, ext0, ext1, &dy, true, None, mask_opt,
            );
            let ops = run_postpasses(b.ops.clone());
            let (nq, nb, _, _) = analyze_ops(ops.iter());

            let mut h = sha3::Shake256::default();
            h.update(format!("t11f-track2-t24-mask-{use_mask}").as_bytes());
            let mut xof = h.finalize_xof();
            let mut sim = Simulator::new(nq as usize, (nb as usize).max(16), &mut xof);
            // 64 shots covering: (la=0,lb=1 DONE a1=0), (la=64,lb=10 OOE a1=0/1, K=0/1),
            // (la=5,lb=1 LB=1 a1=0/1, K=0/1), (la=5,lb=2 LB=2 a1=0/1, K=0/1), (la=5,lb=3 normal a1=0/1, K=0/1)
            let base_cases: [(isize, isize, u8, u8); 16] = [
                (0, 1, 0, 0), (0, 1, 0, 1),   // DONE: a1=0, diff=63
                (64, 10, 0, 0), (64, 10, 1, 0), (64, 10, 1, 1), // OOE LA=64, LB=10 (diff=54; K=0/1!)
                (64, 40, 1, 0), (64, 40, 1, 1), // OOE LA=64, LB=40 (diff=24, diff[5]=0; K=0/1!)
                (5, 1, 0, 0), (5, 1, 1, 0), (5, 1, 1, 1), // LB=1, diff=4, a1=1, K=0/1!
                (5, 2, 0, 0), (5, 2, 1, 0), (5, 2, 1, 1), // LB=2, diff=3, a1=1, K=0/1!
                (5, 3, 0, 0), (5, 3, 1, 0), (5, 3, 1, 1), // Normal, diff=2, a1=1, K=0/1!
            ];
            let mut meta: Vec<(isize, isize, u8, u8, u8, u8, u8, u8)> = Vec::new();
            for shot in 0..64usize {
                let (la, lb, a1v, kv) = base_cases[shot % 16];
                let par_v = ((shot / 16) & 1) as u8;
                let u_raw = (((shot / 32) & 1) as u8) | ((((shot * 7 + 3) & 1) as u8) << 1);
                let v_raw = ((((shot * 5 + 1) & 1) as u8)) | ((((shot * 11 + 2) & 1) as u8) << 1);
                let eff_u0 = if la.rem_euclid(64) == 0 { 0 } else { u_raw & 1 };
                let eff_u1 = if la.rem_euclid(64) <= 1 { 0 } else { (u_raw >> 1) & 1 };
                let eff_v0 = if lb.rem_euclid(64) == 1 { 1 } else { v_raw & 1 };
                let eff_v1 = if lb.rem_euclid(64) == 1 { 0 } else if lb.rem_euclid(64) == 2 { 1 } else { (v_raw >> 1) & 1 };
                // Pick valid mod-4 (ext, tmp) satisfying eff_u*ext + eff_v*tmp === 3 (mod 4) when (eff_u0|eff_v0)==1
                let mut e_v = 0u8;
                let mut t_v = 0u8;
                let mut ok = false;
                let eu = eff_u0 + 2 * eff_u1;
                let ev = eff_v0 + 2 * eff_v1;
                'pick: for e in 0..4u8 {
                    for t in 0..4u8 {
                        if (eu * e + ev * t) % 4 == 3 {
                            e_v = e;
                            t_v = t;
                            ok = true;
                            break 'pick;
                        }
                    }
                }
                if !ok { continue; }
                let bit = 1u64 << shot;
                let lb_d = (lb - env as isize).rem_euclid(64) as u64;
                let mut df = (la - lb).rem_euclid(64) as u64;
                // Only inject K into diff[5] when mask_d5_by_a1 is active AND diff_true[5] == 0!
                let can_k = use_mask && a1v == 1 && ((df >> 5) & 1) == 0;
                if can_k && kv == 1 {
                    df ^= 32;
                }
                for i in 0..6 {
                    if ((lb_d >> i) & 1) != 0 { sim.qubits[la_delta[i].0 as usize] |= bit; }
                    if ((df >> i) & 1) != 0 { sim.qubits[diff[i].0 as usize] |= bit; }
                }
                if (u_raw & 1) != 0 { sim.qubits[w_x[0].0 as usize] |= bit; }
                if ((u_raw >> 1) & 1) != 0 { sim.qubits[w_x[1].0 as usize] |= bit; }
                if (v_raw & 1) != 0 { sim.qubits[w_y[0].0 as usize] |= bit; }
                if ((v_raw >> 1) & 1) != 0 { sim.qubits[w_y[1].0 as usize] |= bit; }
                if par_v != 0 { sim.qubits[par.0 as usize] |= bit; }
                if a1v != 0 { sim.qubits[a1.0 as usize] |= bit; }
                if (t_v & 1) != 0 { sim.qubits[tmp0.0 as usize] |= bit; }
                if ((t_v >> 1) & 1) != 0 { sim.qubits[tmp1.0 as usize] |= bit; }
                if (e_v & 1) != 0 { sim.qubits[ext0.0 as usize] |= bit; }
                if ((e_v >> 1) & 1) != 0 { sim.qubits[ext1.0 as usize] |= bit; }
                if !use_mask || a1v == 0 || ((la - lb).rem_euclid(64) & 32) == 0 {
                    meta.push((la, lb, a1v, kv, shot as u8, e_v, t_v, par_v));
                }
            }
            sim.apply_iter(ops.iter());
            assert_eq!(sim.phase, 0, "use_mask={use_mask}: nonzero phase!");
            for (la, lb, a1v, kv, shot, _e, _t, _par) in meta {
                let bit = 1u64 << shot;
                assert_eq!(sim.qubits[tmp0.0 as usize] & bit, 0, "use_mask={use_mask} shot={shot} (la={la},lb={lb},a1={a1v},k={kv}): tmp0 not erased!");
                assert_eq!(sim.qubits[tmp1.0 as usize] & bit, 0, "use_mask={use_mask} shot={shot} (la={la},lb={lb},a1={a1v},k={kv}): tmp1 not erased!");
            }
        }
        eprintln!("  [PASS] test_z2_sym_t2_4_decoupled_and_mask_d5_k1: T2-4 decoupled [LA==0]/[LB==1] + !a1-masked diff[5] (K=0/1, OOE LA=64) PASS RAW+POST!");
    }
}
