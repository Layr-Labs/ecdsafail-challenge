//! `Z2_sym` + Fallback **`S2` (`tmp[0]`-less Seam)**: `0`-Clean-Ancilla `par`-Symmetric `2`-Bit Bézout
//! Wire-Freeing (`tmp[0..2] -> |00>`) for Hybrid `783 Q` (`Base_B: 782 -> 780 Q`, `0` `c_which`,
//! `0` added `λ`, `0`-gate `f.swap` invariance, **ZERO `diff[5]` reuse / aliasing — clean `c_seam` qubit!**).
//!
//! ## Core Invariant (mod 4)
//! At every step of the `t1a5` Euclidean walk (Early and Late, including `s = 0`, `STALL`, `DONE`,
//! `LB == 1`, `LB == 2`, `LA == 0`, `LA == 1`):
//! `A * t_B + B * t_A = p === 3 (mod 4)` => `u * ext + v * tmp === 3 (mod 4)`, where:
//! - Early (`s = 0..127`): `tmp = A[0..d]`, `ext = B[0..d]`, `v = eff_tB`, `u = eff_tA`.
//! - Late (`s = 128..266`): `tmp = t_A[0..d]`, `ext = t_B[0..d]`, `u = eff_A`, `v = eff_B`.
//!
//! ## Fallback `S2` (`tmp[0]`-less Seam, ZERO `diff[5]` Aliasing)
//! At `783 Q`, `Base_B_z2(780) + a1(1) = 781 Q` leaves exactly `2` clean wires: **`c_seam`** (`782 Q`)
//! and **`tmp1`** (`783 Q`). `tmp[0]` is NEVER allocated during `layout3_seam_apply_no_tmp0`:
//! - Before the seam, `c_seam === |0>` serves as temporary scratch to restore `(ext[1], tmp1)` while
//!   leaving `ext[0] === ext'_0` (compressed) and `c_seam === |0>`.
//! - Inside `layout3_seam_apply_no_tmp0`, `core` is funneled with `out_w = 32` (`win32[32-d..32] == w_buf`)
//!   and `v0` (at `win32[31 - sh]` for `sh >= d` or swapped into `fake_tmp[d - 1 - sh]` for `sh < d`)
//!   is aligned by a 31-CSWAP 5-bit funnel into `v0_wire`, while the passive core stays funneled at `u0_wire`.
//! - `ttk_ctrl_add_cout_0clean_no_tmp0` injects exact bit-0 carry/borrow `c_1` into `ext[1]` before/after
//!   the `(d - 1)`-bit carry ripple (using exact closed forms for `sh == 0` virtual `tmp[0]` and `sh >= 1`
//!   `w_buf[0]`, leaving `d_pad` untouched at `sh == 0`), writes exact `a1 & carry/borrow` into clean `c_seam`,
//!   and updates bit 0 (`w_buf[0]` for `sh >= 1`; `ext'[0] ^= a1 & [sh==0] & ((!ev0) ^ (ev0 & par'))` for `sh == 0`).
//! - After the seam, `z2_sym_erase_tmp1_0clean` erases `tmp1 -> |0>` using a borrowed dirty wire `g = dy[200]`
//!   (by linearity `(g^X)&Y ^ g&Y = X&Y`, restoring `g` bit-exact) without touching `c_seam` or `diff[5]`.
//!
//! ## All 5 Layout Guards + All 4 Extra Guards (`T2-1..T2-4` from `ATTACK-783-SKETCH-t11j.md`)
//! - **T2-1:** Every `Z2_sym` `d = 2` funnel slice uses `.min(65)` (`63 + 2`) for exact `sh_fun == 63` handling.
//! - **T2-2:** Late mid-step `sh == 0 / 1` applies virtual `B[0] = 1` (`LB == 1`) & virtual `B[1] = 1` (`LB == 2`).
//! - **T2-3:** Late `LA == 1` reads `u_0 = wx[0]` (never hardcoded `1`) and composes Guards `#3 & #5`.
//! - **T2-4:** `[LA == 0]` is decoupled from `[LB == 1]` in `toggle_uv_gated` / `toggle_u_notv_gated`
//!   (exact 4-term disjoint formula with `[LB == 1] & [diff == 63]`), safe even on OOE `LA == 64, LB != 1`.

use super::arith::and_dirty;
use super::bezout_trunc::{add_mod, core_funnel_slice, funnel_shift_down, toggle_canonical_c_which};
use super::builder::B;
use super::layout3_seam::{funnel_align, swap_lt_sh_0clean, trunc_shift_down, SeamCaller};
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

#[inline]
fn apply_flip_mask(b: &mut B, reg: &[QubitId], mask: u8) {
    for (i, &q) in reg.iter().enumerate() {
        if ((mask >> i) & 1) != 0 {
            b.x(q);
        }
    }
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
/// Expects `la_delta == LB_delta` on entry & exit.
#[inline]
fn toggle_sh0_0clean(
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

/// Toggle `tgt ^= AND(extra) & (!eff_v[0])`.
/// Expects `la_delta == LB_delta` on entry & exit.
#[inline]
fn toggle_not_eff_v0_0clean(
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
    l1.push((v0_raw, true));
    l1.extend_from_slice(extra);
    and_dirty(b, &l1, tgt, dirty);
    if !early && env <= 33 {
        let t_lb1 = (33 - env) as usize;
        let mut l2 = Vec::with_capacity(extra.len() + 1);
        l2.push((v0_raw, true));
        l2.extend_from_slice(extra);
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
) {
    let mut l1 = Vec::with_capacity(extra.len() + 1);
    l1.extend_from_slice(extra);
    l1.push((u0_raw, false));
    and_dirty(b, &l1, tgt, dirty);
    if !early && env <= 32 {
        add_mod(b, la_delta, diff, false, &[]);
        let t_la0 = (32 - env) as usize;
        let mut l2 = Vec::with_capacity(extra.len() + 1);
        l2.extend_from_slice(extra);
        l2.push((u0_raw, false));
        b.x(la_delta[5]);
        eq6_gated_0clean(b, la_delta, t_la0, &l2, tgt, dirty);
        b.x(la_delta[5]);
        add_mod(b, la_delta, diff, true, &[]);
    }
}

/// Exact **T2-4 decoupled** `tgt ^= eff_u0 & eff_v0 & AND(extra)`:
/// `eff_u0 & eff_v0 = (![LA == 0]) & u0 & (v0 | [LB == 1])`
/// `= (u0 & v0) ^ ([LB == 1] & u0 & !v0) ^ ([LA == 0] & u0 & v0) ^ ([LB == 1] & [diff == 63] & u0 & !v0)`.
/// Decouples `[LA == 0]` from `[LB == 1]` so OOE `LA == 64, LB != 1` never leaks!
/// Expects `la_delta == LB_delta` on entry & exit.
#[allow(clippy::too_many_arguments)]
#[inline]
fn toggle_uv_gated_0clean(
    b: &mut B,
    early: bool,
    env: u16,
    la_delta: &[QubitId], // holds LB_delta
    diff: &[QubitId],
    u0: QubitId,
    v0: QubitId,
    extra: &[(QubitId, bool)],
    tgt: QubitId,
    dirty: &[QubitId],
) {
    let mut l1 = Vec::with_capacity(2 + extra.len());
    l1.push((u0, false));
    l1.push((v0, false));
    l1.extend_from_slice(extra);
    and_dirty(b, &l1, tgt, dirty);

    if !early && env <= 33 {
        let t_lb1 = (33 - env) as usize;
        let mut l2 = Vec::with_capacity(2 + extra.len());
        l2.push((u0, false));
        l2.push((v0, true));
        l2.extend_from_slice(extra);
        b.x(la_delta[5]);
        eq6_gated_0clean(b, la_delta, t_lb1, &l2, tgt, dirty);
        if env <= 32 {
            // Term 4 (0-add_mod T2-4): [LB == 1] & [diff == 63] & u0 & !v0
            let mut l4 = Vec::with_capacity(8 + extra.len());
            for i in 0..6 {
                l4.push((diff[i], false)); // diff == 63 == 0b111111
            }
            l4.push((u0, false));
            l4.push((v0, true));
            l4.extend_from_slice(extra);
            eq6_gated_0clean(b, la_delta, t_lb1, &l4, tgt, dirty);
        }
        b.x(la_delta[5]);

        if env <= 32 {
            // Term 3 (T2-4): [LA == 0] & u0 & v0
            add_mod(b, la_delta, diff, false, &[]);
            let t_la0 = (32 - env) as usize;
            let mut l3 = Vec::with_capacity(2 + extra.len());
            l3.push((u0, false));
            l3.push((v0, false));
            l3.extend_from_slice(extra);
            b.x(la_delta[5]);
            eq6_gated_0clean(b, la_delta, t_la0, &l3, tgt, dirty);
            b.x(la_delta[5]);
            add_mod(b, la_delta, diff, true, &[]);
        }
    }
}

/// Exact **T2-4 decoupled** `tgt ^= eff_u0 & (!eff_v0) & AND(extra)`:
/// `eff_u0 & (!eff_v0) = (![LA == 0]) & (![LB == 1]) & u0 & (!v0)`
/// `= (u0 & !v0) ^ ([LB == 1] & u0 & !v0) ^ ([LA == 0] & u0 & !v0) ^ ([LB == 1] & [diff == 63] & u0 & !v0)`.
/// Expects `la_delta == LB_delta` on entry & exit.
#[allow(clippy::too_many_arguments)]
#[inline]
fn toggle_u_notv_gated_0clean(
    b: &mut B,
    early: bool,
    env: u16,
    la_delta: &[QubitId], // holds LB_delta
    diff: &[QubitId],
    u0: QubitId,
    v0: QubitId,
    extra: &[(QubitId, bool)],
    tgt: QubitId,
    dirty: &[QubitId],
) {
    let mut l1 = Vec::with_capacity(2 + extra.len());
    l1.push((u0, false));
    l1.push((v0, true));
    l1.extend_from_slice(extra);
    and_dirty(b, &l1, tgt, dirty);

    if !early && env <= 33 {
        let t_lb1 = (33 - env) as usize;
        b.x(la_delta[5]);
        eq6_gated_0clean(b, la_delta, t_lb1, &l1, tgt, dirty);
        if env <= 32 {
            let mut l4 = Vec::with_capacity(8 + extra.len());
            for i in 0..6 {
                l4.push((diff[i], false)); // diff == 63
            }
            l4.extend_from_slice(&l1);
            eq6_gated_0clean(b, la_delta, t_lb1, &l4, tgt, dirty);
        }
        b.x(la_delta[5]);

        if env <= 32 {
            add_mod(b, la_delta, diff, false, &[]);
            let t_la0 = (32 - env) as usize;
            b.x(la_delta[5]);
            eq6_gated_0clean(b, la_delta, t_la0, &l1, tgt, dirty);
            b.x(la_delta[5]);
            add_mod(b, la_delta, diff, true, &[]);
        }
    }
}

/// Exact `sh == 0` (`diff[0..5] == 0`) zero-`add_mod` specialization of `toggle_eff_u0_0clean`
/// when `extra` already enforces `diff[0..5] == 0` (so `LA_delta == LB_delta ^ (32 * diff[5])` exact on all `2^N` states!).
#[inline]
fn toggle_eff_u0_sh0_0clean(
    b: &mut B,
    early: bool,
    env: u16,
    la_delta: &[QubitId], // holds LB_delta
    diff: &[QubitId],
    u0_raw: QubitId,
    extra: &[(QubitId, bool)],
    tgt: QubitId,
    dirty: &[QubitId],
) {
    let mut l1 = Vec::with_capacity(extra.len() + 1);
    l1.extend_from_slice(extra);
    l1.push((u0_raw, false));
    and_dirty(b, &l1, tgt, dirty);
    if !early && env <= 32 {
        let t_la0 = (32 - env) as usize;
        b.cx(diff[5], la_delta[5]);
        b.x(la_delta[5]);
        eq6_gated_0clean(b, la_delta, t_la0, &l1, tgt, dirty);
        b.x(la_delta[5]);
        b.cx(diff[5], la_delta[5]);
    }
}

/// Exact `sh == 0` (`diff[0..5] == 0`) zero-`add_mod` specialization of `toggle_uv_gated_0clean`
/// (Term 4 `[diff == 63]` is identically 0 since `diff[0..5] == 0`, and `LA_delta == LB_delta ^ (32 * diff[5])`!).
#[allow(clippy::too_many_arguments)]
#[inline]
fn toggle_uv_gated_sh0_0clean(
    b: &mut B,
    early: bool,
    env: u16,
    la_delta: &[QubitId], // holds LB_delta
    diff: &[QubitId],
    u0: QubitId,
    v0: QubitId,
    extra: &[(QubitId, bool)],
    tgt: QubitId,
    dirty: &[QubitId],
) {
    let mut l1 = Vec::with_capacity(2 + extra.len());
    l1.push((u0, false));
    l1.push((v0, false));
    l1.extend_from_slice(extra);
    and_dirty(b, &l1, tgt, dirty);

    if !early && env <= 33 {
        let t_lb1 = (33 - env) as usize;
        let mut l2 = Vec::with_capacity(2 + extra.len());
        l2.push((u0, false));
        l2.push((v0, true));
        l2.extend_from_slice(extra);
        b.x(la_delta[5]);
        eq6_gated_0clean(b, la_delta, t_lb1, &l2, tgt, dirty);
        b.x(la_delta[5]);
        if env <= 32 {
            let t_la0 = (32 - env) as usize;
            b.cx(diff[5], la_delta[5]);
            b.x(la_delta[5]);
            eq6_gated_0clean(b, la_delta, t_la0, &l1, tgt, dirty);
            b.x(la_delta[5]);
            b.cx(diff[5], la_delta[5]);
        }
    }
}

/// Exact `sh == 0` (`diff[0..5] == 0`) zero-`add_mod` specialization of `toggle_u_notv_gated_0clean`.
#[allow(clippy::too_many_arguments)]
#[inline]
fn toggle_u_notv_gated_sh0_0clean(
    b: &mut B,
    early: bool,
    env: u16,
    la_delta: &[QubitId], // holds LB_delta
    diff: &[QubitId],
    u0: QubitId,
    v0: QubitId,
    extra: &[(QubitId, bool)],
    tgt: QubitId,
    dirty: &[QubitId],
) {
    let mut l1 = Vec::with_capacity(2 + extra.len());
    l1.push((u0, false));
    l1.push((v0, true));
    l1.extend_from_slice(extra);
    and_dirty(b, &l1, tgt, dirty);

    if !early && env <= 33 {
        let t_lb1 = (33 - env) as usize;
        b.x(la_delta[5]);
        eq6_gated_0clean(b, la_delta, t_lb1, &l1, tgt, dirty);
        b.x(la_delta[5]);
        if env <= 32 {
            let t_la0 = (32 - env) as usize;
            b.cx(diff[5], la_delta[5]);
            b.x(la_delta[5]);
            eq6_gated_0clean(b, la_delta, t_la0, &l1, tgt, dirty);
            b.x(la_delta[5]);
            b.cx(diff[5], la_delta[5]);
        }
    }
}

/// Toggle `tgt ^= AND(extra) & eff_v[1]` (`v = t_B` in `x_core` Early [indexed by `LA_delta`], `B` in `y_core` Late [indexed by `LB_delta`]).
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
                add_mod(b, la_delta, diff, false, &[]); // LB_delta -> LA_delta!
                b.x(la_delta[5]);
                ge_const_dirty_gated(b, la_delta, tk, tgt, &l1, dirty);
                b.x(la_delta[5]);
                add_mod(b, la_delta, diff, true, &[]); // LA_delta -> LB_delta!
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

/// Toggle `tgt ^= AND(extra) & eff_u[1]` (`u = t_A` in `y_core` Early [indexed by `LB_delta`], `A` in `x_core` Late [indexed by `LA_delta`]).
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
        add_mod(b, la_delta, diff, false, &[]);
        b.x(la_delta[5]);
        ge_const_dirty_gated(b, la_delta, t1 as isize, tgt, &l_raw, dirty);
        b.x(la_delta[5]);
        add_mod(b, la_delta, diff, true, &[]);
    }
}

/// Toggle `tgt ^= ctrl & eff_u1_post` (including `sh == 0` / `sh == 1` `+ a1 * (v << sh) mod 4` update with
/// virtual `B[0] = 1` / `B[1] = 1` guards `T2-2`!). Expects `u0` ALREADY toggled by `toggle_sh0_0clean` if `sh01_a1.is_some()`,
/// and `la_delta == LB_delta` on entry & exit.
#[allow(clippy::too_many_arguments)]
fn toggle_eu1_post_gated_0clean(
    b: &mut B,
    early: bool,
    env: u16,
    la_delta: &[QubitId], // holds LB_delta
    diff: &[QubitId],
    u0: QubitId,
    u1: QubitId,
    v0: QubitId,
    v1: QubitId,
    ctrl: QubitId,
    tgt: QubitId,
    dirty: &[QubitId],
    sh01_a1: Option<QubitId>,
) {
    toggle_eff_u1_0clean(b, early, env, la_delta, diff, u1, &[(ctrl, false)], tgt, dirty);
    if let Some(a1) = sh01_a1 {
        let mut sh0_extra = Vec::with_capacity(8);
        sh0_extra.push((ctrl, false));
        sh0_extra.push((a1, false));
        for i in 0..5 {
            sh0_extra.push((diff[i], true));
        }
        // sh == 0, term A: eff_v1 (includes virtual B[1] = 1 when LB == 2, Guard T2-2!)
        toggle_eff_v1_0clean(b, early, env, la_delta, diff, v1, &sh0_extra, tgt, dirty);
        // sh == 0, term B: eff_v0 & (!u0_toggled) (bit-0 carry for `+` shift in BOTH Early & Late!)
        sh0_extra.push((u0, true));
        toggle_eff_v0_0clean(b, early, env, la_delta, v0, &sh0_extra, tgt, dirty);

        // sh == 1: diff[0] == 1, diff[1..5] == 0, eff_v0 (includes virtual B[0] = 1 when LB == 1, Guard T2-2!)
        let mut sh1_extra = Vec::with_capacity(7);
        sh1_extra.push((ctrl, false));
        sh1_extra.push((a1, false));
        sh1_extra.push((diff[0], false));
        for i in 1..5 {
            sh1_extra.push((diff[i], true));
        }
        toggle_eff_v0_0clean(b, early, env, la_delta, v0, &sh1_extra, tgt, dirty);
    }
}

/// Core `0`-clean-ancilla `par`-symmetric `2`-bit Bézout erasure (`erase = true`: `(tmp0, tmp1) -> |00>`)
/// or restoration (`erase = false`: `|00> -> (tmp0, tmp1)`) on already-funneled 2-bit LSBs `(w_x[0..2], w_y[0..2])`.
/// Expects `la_delta == LB_delta` on entry & exit. ZERO `diff[5]` assumptions!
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
) {
    assert!(w_x.len() >= 2 && w_y.len() >= 2);
    let (u0, u1, v0, v1) = if early {
        (w_y[0], w_y[1], w_x[0], w_x[1])
    } else {
        (w_x[0], w_x[1], w_y[0], w_y[1])
    };
    let par_neg = !early;

    if let Some(a1) = sh01_a1 {
        toggle_sh0_0clean(b, early, env, la_delta, diff, w_x[0], w_y[0], a1, dirty);
    }

    let toggle_sw_bit = |b: &mut B, aux: QubitId| {
        b.x(aux);
        toggle_eff_v0_0clean(b, early, env, la_delta, v0, &[], aux, dirty);
        toggle_uv_gated_0clean(b, early, env, la_delta, diff, u0, v0, &[(par, par_neg)], aux, dirty);
    };

    let toggle_tmp1_with_sw_in_aux = |b: &mut B, aux: QubitId| {
        b.x(tmp1);
        toggle_uv_gated_0clean(b, early, env, la_delta, diff, u0, v0, &[(ext1, false)], tmp1, dirty);

        toggle_eff_v0_0clean(b, early, env, la_delta, v0, &[(ext0, false)], aux, dirty);
        toggle_eu1_post_gated_0clean(b, early, env, la_delta, diff, u0, u1, v0, v1, aux, tmp1, dirty, sh01_a1);
        toggle_eff_v0_0clean(b, early, env, la_delta, v0, &[(ext0, false)], aux, dirty);

        b.x(aux);
        toggle_eff_u0_0clean(b, early, env, la_delta, diff, u0, &[(ext0, false)], aux, dirty);
        toggle_eff_v1_0clean(b, early, env, la_delta, diff, v1, &[(aux, false)], tmp1, dirty);
        toggle_eff_u0_0clean(b, early, env, la_delta, diff, u0, &[(ext0, false)], aux, dirty);
        b.x(aux);
    };

    if erase {
        b.cx(ext0, tmp0);
        toggle_not_eff_v0_0clean(b, early, env, la_delta, v0, &[(tmp0, false)], ext0, dirty);
        toggle_uv_gated_0clean(b, early, env, la_delta, diff, u0, v0, &[(par, par_neg), (tmp0, false)], ext0, dirty);
        b.cx(ext0, tmp0);
        b.x(tmp0);
        toggle_uv_gated_0clean(b, early, env, la_delta, diff, u0, v0, &[(ext0, false)], tmp0, dirty);
        toggle_sw_bit(b, tmp0);
        b.cswap(tmp0, ext1, tmp1);
        toggle_tmp1_with_sw_in_aux(b, tmp0);
        toggle_sw_bit(b, tmp0);
    } else {
        toggle_sw_bit(b, tmp0);
        toggle_tmp1_with_sw_in_aux(b, tmp0);
        b.cswap(tmp0, ext1, tmp1);
        toggle_sw_bit(b, tmp0);
        toggle_uv_gated_0clean(b, early, env, la_delta, diff, u0, v0, &[(ext0, false)], tmp0, dirty);
        b.x(tmp0);
        b.cx(ext0, tmp0);
        toggle_uv_gated_0clean(b, early, env, la_delta, diff, u0, v0, &[(par, par_neg), (tmp0, false)], ext0, dirty);
        toggle_not_eff_v0_0clean(b, early, env, la_delta, v0, &[(tmp0, false)], ext0, dirty);
        b.cx(ext0, tmp0);
    }

    if let Some(a1) = sh01_a1 {
        toggle_sh0_0clean(b, early, env, la_delta, diff, w_x[0], w_y[0], a1, dirty);
    }
}

/// Restore ONLY `(ext1, tmp1)` (`|0> -> tmp1`, unswapping `(ext1, tmp1)`) using a clean `|0>` scratch qubit
/// `clean_aux` (namely `c_seam === |0>` before the seam runs!), leaving `clean_aux === |0>` and `ext0 === ext'_0`
/// compressed! Expects `la_delta == LB_delta` on entry & exit.
#[allow(clippy::too_many_arguments)]
fn z2_sym_restore_tmp1_with_clean_aux(
    b: &mut B,
    early: bool,
    env: u16,
    la_delta: &[QubitId], // holds LB_delta
    diff: &[QubitId],
    w_x: &[QubitId],
    w_y: &[QubitId],
    par: QubitId,
    clean_aux: QubitId, // |0> on entry & exit!
    tmp1: QubitId,      // |0> on entry -> materialized tmp[1] on exit!
    ext0: QubitId,      // compressed ext'_0 (read-only!)
    ext1: QubitId,      // compressed ext'_1 -> materialized ext[1] on exit!
    dirty: &[QubitId],
    sh01_a1: Option<QubitId>,
) {
    assert!(w_x.len() >= 2 && w_y.len() >= 2);
    let (u0, u1, v0, v1) = if early {
        (w_y[0], w_y[1], w_x[0], w_x[1])
    } else {
        (w_x[0], w_x[1], w_y[0], w_y[1])
    };
    let par_neg = !early;

    if let Some(a1) = sh01_a1 {
        toggle_sh0_0clean(b, early, env, la_delta, diff, w_x[0], w_y[0], a1, dirty);
    }

    let toggle_sw_bit = |b: &mut B, aux: QubitId| {
        b.x(aux);
        toggle_eff_v0_0clean(b, early, env, la_delta, v0, &[], aux, dirty);
        toggle_uv_gated_0clean(b, early, env, la_delta, diff, u0, v0, &[(par, par_neg)], aux, dirty);
    };

    toggle_sw_bit(b, clean_aux);
    // Restore tmp1 from (ext0, ext1) in compressed order
    b.x(tmp1);
    toggle_uv_gated_0clean(b, early, env, la_delta, diff, u0, v0, &[(ext1, false)], tmp1, dirty);
    toggle_eff_v0_0clean(b, early, env, la_delta, v0, &[(ext0, false)], clean_aux, dirty);
    toggle_eu1_post_gated_0clean(b, early, env, la_delta, diff, u0, u1, v0, v1, clean_aux, tmp1, dirty, sh01_a1);
    toggle_eff_v0_0clean(b, early, env, la_delta, v0, &[(ext0, false)], clean_aux, dirty);
    b.x(clean_aux);
    toggle_eff_u0_0clean(b, early, env, la_delta, diff, u0, &[(ext0, false)], clean_aux, dirty);
    toggle_eff_v1_0clean(b, early, env, la_delta, diff, v1, &[(clean_aux, false)], tmp1, dirty);
    toggle_eff_u0_0clean(b, early, env, la_delta, diff, u0, &[(ext0, false)], clean_aux, dirty);
    b.x(clean_aux);
    // Unswap (ext1, tmp1) -> materialized order, then uncompute clean_aux -> |0>!
    b.cswap(clean_aux, ext1, tmp1);
    toggle_sw_bit(b, clean_aux);

    if let Some(a1) = sh01_a1 {
        toggle_sh0_0clean(b, early, env, la_delta, diff, w_x[0], w_y[0], a1, dirty);
    }
}

/// Erase ONLY `tmp1 -> |0>` (swapping `(ext1, tmp1)` into `Z2_sym` canonical compressed `ext'_1`) with
/// **ZERO clean ancillas** (never touches `c_seam` or `ext0`!). Borrows one dirty wire `g = dirty[200]`
/// via exact linearity `((g ^ C) & Y) ^ (g & Y) = C & Y`, restoring `g` bit-exact!
/// Expects `la_delta == LB_delta` on entry & exit and `dirty.len() >= 201`.
#[allow(clippy::too_many_arguments)]
fn z2_sym_erase_tmp1_0clean(
    b: &mut B,
    early: bool,
    env: u16,
    la_delta: &[QubitId], // holds LB_delta
    diff: &[QubitId],
    w_x: &[QubitId],
    w_y: &[QubitId],
    par: QubitId,
    tmp1: QubitId, // materialized tmp[1] -> |0> on exit!
    ext0: QubitId, // ALREADY post-seam compressed ext'_0 (read-only!)
    ext1: QubitId, // materialized ext[1] -> compressed ext'_1 on exit!
    dirty: &[QubitId],
    sh01_a1: Option<QubitId>,
) {
    assert!(w_x.len() >= 2 && w_y.len() >= 2);
    assert!(dirty.len() >= 201, "z2_sym_erase_tmp1_0clean needs >= 201 dirty wires");
    let g = dirty[200];
    let d_sub = &dirty[..200];
    let (u0, u1, v0, v1) = if early {
        (w_y[0], w_y[1], w_x[0], w_x[1])
    } else {
        (w_x[0], w_x[1], w_y[0], w_y[1])
    };
    let par_neg = !early;

    if let Some(a1) = sh01_a1 {
        toggle_sh0_0clean(b, early, env, la_delta, diff, w_x[0], w_y[0], a1, d_sub);
    }

    // 1. 0-clean CSWAP(sw_bit, ext1, tmp1) -> ext1 is now compressed ext'_1!
    b.cx(ext1, tmp1);
    toggle_not_eff_v0_0clean(b, early, env, la_delta, v0, &[(tmp1, false)], ext1, d_sub);
    toggle_uv_gated_0clean(b, early, env, la_delta, diff, u0, v0, &[(par, par_neg), (tmp1, false)], ext1, d_sub);
    b.cx(ext1, tmp1);

    // 2. Erase tmp1 -> |0>: tmp1 ^= 1 ^ (eu0 & ev0 & ext1) ^ (C_u & eu1_post) ^ (C_v & ev1)
    b.x(tmp1);
    toggle_uv_gated_0clean(b, early, env, la_delta, diff, u0, v0, &[(ext1, false)], tmp1, d_sub);

    let toggle_sw_into_g = |b: &mut B| {
        b.x(g);
        toggle_eff_v0_0clean(b, early, env, la_delta, v0, &[], g, d_sub);
        toggle_uv_gated_0clean(b, early, env, la_delta, diff, u0, v0, &[(par, par_neg)], g, d_sub);
    };

    // Load g -> g_0 ^ sw_bit
    toggle_sw_into_g(b);
    // Transform g -> g_0 ^ C_u = g_0 ^ sw_bit ^ (ev0 & ext0), toggle g & eu1_post -> tmp1
    toggle_eff_v0_0clean(b, early, env, la_delta, v0, &[(ext0, false)], g, d_sub);
    toggle_eu1_post_gated_0clean(b, early, env, la_delta, diff, u0, u1, v0, v1, g, tmp1, d_sub, sh01_a1);
    toggle_eff_v0_0clean(b, early, env, la_delta, v0, &[(ext0, false)], g, d_sub);

    // Transform g -> g_0 ^ C_v = g_0 ^ 1 ^ sw_bit ^ (eu0 & ext0), toggle g & ev1 -> tmp1
    b.x(g);
    toggle_eff_u0_0clean(b, early, env, la_delta, diff, u0, &[(ext0, false)], g, d_sub);
    toggle_eff_v1_0clean(b, early, env, la_delta, diff, v1, &[(g, false)], tmp1, d_sub);
    toggle_eff_u0_0clean(b, early, env, la_delta, diff, u0, &[(ext0, false)], g, d_sub);
    b.x(g);

    // Restore g -> g_0 and cancel g_0 & eu1_post and g_0 & ev1!
    toggle_sw_into_g(b);
    toggle_eu1_post_gated_0clean(b, early, env, la_delta, diff, u0, u1, v0, v1, g, tmp1, d_sub, sh01_a1);
    toggle_eff_v1_0clean(b, early, env, la_delta, diff, v1, &[(g, false)], tmp1, d_sub);

    if let Some(a1) = sh01_a1 {
        toggle_sh0_0clean(b, early, env, la_delta, diff, w_x[0], w_y[0], a1, d_sub);
    }
}

// =============================================================================
// FALLBACK S2: `tmp[0]`-LESS `layout3_seam_apply_no_tmp0` (0 CLEAN ANCILLAS,
// CLEAN `c_seam`, ZERO `diff[5]` ALIASING, 100% EXACT ON ALL `2^N` STATES!)
// =============================================================================

/// Build the `(63 + 32) = 95`-wire extended seam funnel slice so that after `funnel_align(..., 32, false)`:
/// - `win32[32 - delta .. 32]` is identical to stock `w_buf[0 .. delta)`, and
/// - `win32[31 - sh]` (for `sh >= delta`) or `w_buf[delta - 1 - sh]` (for `0 <= sh < delta`) is `v0`
///   (`t_B[0]` Early / `B[0]` Late)!
fn build_seam_funnel_slice_32(
    core: &[QubitId],
    dirty_pad: &[QubitId], // len >= 96
    delta: usize,
    env: u16,
    early: bool,
) -> (Vec<QubitId>, u8) {
    let w_core = 257 - delta;
    let extra_lo = 32usize - delta;
    let slice_len = 63 + 32;
    let mut slice = Vec::with_capacity(slice_len);
    let mut pad_used = 0usize;
    if early {
        debug_assert_eq!(core.len(), w_core);
        let base = w_core as isize - 31 - env as isize - extra_lo as isize;
        for k in 0..slice_len {
            let phys = base + k as isize;
            if phys >= 0 && (phys as usize) < w_core {
                slice.push(core[phys as usize]);
            } else {
                assert!(pad_used < dirty_pad.len(), "need more dirty pad wires ({pad_used})");
                slice.push(dirty_pad[pad_used]);
                pad_used += 1;
            }
        }
        (slice, 0b011111)
    } else {
        debug_assert_eq!(core.len(), w_core - 1);
        let top = 288isize - env as isize + extra_lo as isize;
        for k in 0..slice_len {
            let phys = top - k as isize;
            if phys >= 0 && (phys as usize) < (w_core - 1) {
                slice.push(core[phys as usize]);
            } else {
                assert!(pad_used < dirty_pad.len(), "need more dirty pad wires ({pad_used})");
                slice.push(dirty_pad[pad_used]);
                pad_used += 1;
            }
        }
        (slice, 0b100000)
    }
}

/// Complete **Fallback S2 (`tmp[0]`-less)** 4-caller Layout-3 Seam (`0` extra clean ancillas, writes exact
/// `a1 & carry/borrow` directly into clean `c_seam`, NEVER allocates `tmp[0]`, NEVER touches `diff[5]`!):
/// - Entry:
///   - `tmp_hi` (len `delta - 1`): materialized `tmp[1..delta]`.
///   - `ext` (len `delta`): `ext[0]` = compressed `ext'_pre[0]`, `ext[1..delta]` = materialized `B[1..delta]` / `t_B[1..delta]`.
///   - `u0_wire`: already-funneled passive-core bit `0` (`wy2[0]` Early / `wx2[0]` Late).
///   - `len_delta`: `LB_delta` (Early) or `LA_delta` (Late) — preserved identically on exit.
///   - `diff`: full 6-bit `diff` (`diff[0..5]` = `sh`, `diff[5]` read-only for T2-4 `[diff == 63]`).
///   - `c_seam`: clean `|0>` -> receives exact `a1 & carry/borrow`.
/// - Exit:
///   - `core` & `tmp_hi` updated with exact `A[sh..sh+delta) ±= a1 * B[0..delta)` (bits `>= 1` and `sh >= 1` bit `0`),
///   - `ext[0]` updated in-place to exact post-seam compressed `ext'_post[0]` (`sh == 0` bit `0`),
///   - `c_seam` holds exact `a1 & carry/borrow`, `dirty` & `u0_wire` & `len_delta` & `diff` restored bit-exact!
#[allow(clippy::too_many_arguments)]
pub fn layout3_seam_apply_no_tmp0(
    b: &mut B,
    core: &[QubitId],
    tmp_hi: &[QubitId], // len == delta - 1
    ext: &[QubitId],    // len == delta; ext[0] == ext'_0 (compressed), ext[1..] materialized
    len_delta: &[QubitId], // LB_delta (Early) or LA_delta (Late)
    diff: &[QubitId],   // len == 6 (diff[5] NEVER written!)
    a1: QubitId,
    c_seam: QubitId,    // |0> on entry -> exact a1 & carry/borrow on exit!
    par: QubitId,
    u0_wire: QubitId,   // funneled passive core bit 0 (wy2[0] Early / wx2[0] Late)
    dirty: &[QubitId],  // len >= 200
    env: u16,
    caller: SeamCaller,
) {
    let delta = ext.len();
    assert_eq!(tmp_hi.len(), delta - 1);
    assert!(delta >= 2 && delta <= 31);
    assert!(dirty.len() >= 200, "layout3_seam_apply_no_tmp0 needs >= 200 dirty wires");
    let (early, is_sub, sh0_toggle_u0_for_pre) = match caller {
        SeamCaller::EarlyFwdValue => (true, true, false),
        SeamCaller::EarlyInvValue => (true, false, true),
        SeamCaller::LateFwdCof => (false, false, true),
        SeamCaller::LateInvCof => (false, true, false),
    };
    let par_neg = !early;
    let sh = &diff[..5];
    let dirty_pad = &dirty[..96];
    let d_pad = dirty[96];
    let s0 = dirty[97];
    let dirty_mcx = &dirty[98..];

    // 1. Extended 32-wide seam funnel on active `core` -> `win32[32-delta..32] == w_buf[0..delta)`
    let (win32, flip_mask) = build_seam_funnel_slice_32(core, dirty_pad, delta, env, early);
    apply_flip_mask(b, len_delta, flip_mask);
    funnel_align(b, &win32, len_delta, 32, false);
    apply_flip_mask(b, len_delta, flip_mask);
    let extra_lo = 32 - delta;
    let w_buf = &win32[extra_lo..32];

    // 2. Shift `fake_tmp = [d_pad, tmp_hi[0..delta-1]]` by `sh` and swap `i < delta - sh` with `w_buf`
    let mut fake_tmp = Vec::with_capacity(delta);
    fake_tmp.push(d_pad);
    fake_tmp.extend_from_slice(tmp_hi);
    trunc_shift_down(b, &fake_tmp, sh, false);
    swap_lt_sh_0clean(b, sh, &fake_tmp, w_buf, dirty_mcx);

    // 3. Align `v0` from `V_BANK[31 - sh]` into `v0_wire = v_bank_rev[0]` (`31` CSWAPs!)
    let mut v_bank_rev = Vec::with_capacity(32);
    for i in (0..delta).rev() {
        v_bank_rev.push(fake_tmp[i]);
    }
    for i in (0..extra_lo).rev() {
        v_bank_rev.push(win32[i]);
    }
    debug_assert_eq!(v_bank_rev.len(), 32);
    funnel_align(b, &v_bank_rev, sh, 1, false);
    let v0_wire = v_bank_rev[0];

    // 4. For Late edge (`!early && env <= 33`), temporarily shift `len_delta: LA_delta -> LB_delta`
    //    so all `eff_v0` / `eff_u0` / `T2-4` helpers share the exact `LB_delta` convention!
    let shifted_lb = !early && env <= 33;
    if shifted_lb {
        add_mod(b, len_delta, diff, true, &[]);
    }

    // If `u0_wire` holds post-seam `u0` (`LateFwdCof`, `EarlyInvValue`), temporarily toggle to `u0_pre`
    if sh0_toggle_u0_for_pre {
        if early {
            toggle_sh0_0clean(b, true, env, len_delta, diff, v0_wire, u0_wire, a1, dirty_mcx);
        } else {
            toggle_sh0_0clean(b, false, env, len_delta, diff, u0_wire, v0_wire, a1, dirty_mcx);
        }
    }

    // Helper: `tgt ^= ext_orig[0] & AND(extra)`, specialized for `sh0_exact == true` (zero `add_mod`!).
    let toggle_ext0_orig_gated = |b: &mut B, extra: &[(QubitId, bool)], tgt: QubitId, sh0_exact: bool| {
        toggle_not_eff_v0_0clean(b, early, env, len_delta, v0_wire, extra, tgt, dirty_mcx);
        let mut l_ev = Vec::with_capacity(extra.len() + 1);
        l_ev.extend_from_slice(extra);
        l_ev.push((ext[0], false));
        toggle_eff_v0_0clean(b, early, env, len_delta, v0_wire, &l_ev, tgt, dirty_mcx);
        let mut l_uv = Vec::with_capacity(extra.len() + 1);
        l_uv.extend_from_slice(extra);
        l_uv.push((par, par_neg));
        if sh0_exact {
            toggle_uv_gated_sh0_0clean(b, early, env, len_delta, diff, u0_wire, v0_wire, &l_uv, tgt, dirty_mcx);
        } else {
            toggle_uv_gated_0clean(b, early, env, len_delta, diff, u0_wire, v0_wire, &l_uv, tgt, dirty_mcx);
        }
    };

    let sh0_lits: [(QubitId, bool); 5] = [
        (sh[0], true),
        (sh[1], true),
        (sh[2], true),
        (sh[3], true),
        (sh[4], true),
    ];

    // Helper: `tgt ^= AND(sh0_guard) & ((w_buf[0] & ext_orig[0]) ^ c1_sh0)`.
    // When `sh0_exact == true`, `sh0_guard` guarantees `diff[0..5] == 0` -> zero `add_mod`, zero Term-4!
    let toggle_c1_sh0_part = |b: &mut B, sh0_guard: &[(QubitId, bool)], tgt: QubitId, sh0_exact: bool| {
        let mut l_w0 = Vec::with_capacity(sh0_guard.len() + 1);
        l_w0.extend_from_slice(sh0_guard);
        l_w0.push((w_buf[0], false));
        toggle_ext0_orig_gated(b, &l_w0, tgt, sh0_exact);
        if !is_sub {
            let mut l_add = Vec::with_capacity(sh0_guard.len() + 1);
            l_add.extend_from_slice(sh0_guard);
            l_add.push((ext[0], false));
            and_dirty(b, &l_add, tgt, dirty_mcx);
            if sh0_exact {
                toggle_uv_gated_sh0_0clean(b, early, env, len_delta, diff, u0_wire, v0_wire, &l_add, tgt, dirty_mcx);
            } else {
                toggle_uv_gated_0clean(b, early, env, len_delta, diff, u0_wire, v0_wire, &l_add, tgt, dirty_mcx);
            }
        } else {
            let mut l_ue = Vec::with_capacity(sh0_guard.len() + 1);
            l_ue.extend_from_slice(sh0_guard);
            l_ue.push((ext[0], false));
            let mut l_uvp = Vec::with_capacity(sh0_guard.len() + 1);
            l_uvp.extend_from_slice(sh0_guard);
            l_uvp.push((par, par_neg));
            if sh0_exact {
                toggle_eff_u0_sh0_0clean(b, early, env, len_delta, diff, u0_wire, &l_ue, tgt, dirty_mcx);
                toggle_u_notv_gated_sh0_0clean(b, early, env, len_delta, diff, u0_wire, v0_wire, sh0_guard, tgt, dirty_mcx);
                toggle_uv_gated_sh0_0clean(b, early, env, len_delta, diff, u0_wire, v0_wire, &l_uvp, tgt, dirty_mcx);
            } else {
                toggle_eff_u0_0clean(b, early, env, len_delta, diff, u0_wire, &l_ue, tgt, dirty_mcx);
                toggle_u_notv_gated_0clean(b, early, env, len_delta, diff, u0_wire, v0_wire, sh0_guard, tgt, dirty_mcx);
                toggle_uv_gated_0clean(b, early, env, len_delta, diff, u0_wire, v0_wire, &l_uvp, tgt, dirty_mcx);
            }
        }
    };

    let use_dirty_s0 = early || env >= 34;

    // 5. `ttk_ctrl_add_cout_0clean` with virtual bit 0 (identical to `layout3_seam.rs:450-484` on bits `1..delta`!)
    if is_sub {
        for &qb in w_buf {
            b.x(qb);
        }
    }
    for i in 1..delta {
        b.cx(ext[i], w_buf[i]);
    }
    for i in (2..delta).rev() {
        b.cx(ext[i - 1], ext[i]);
    }
    // GATE 1: `ext[1] ^= c_1` using clean `c_seam === |0>` (`sh0_exact = true` -> zero `add_mod`!)
    toggle_ext0_orig_gated(b, &[(w_buf[0], false)], ext[1], false);
    and_dirty(b, &sh0_lits, c_seam, dirty_mcx);
    toggle_c1_sh0_part(b, &[(c_seam, false)], ext[1], true);
    and_dirty(b, &sh0_lits, c_seam, dirty_mcx);
    for i in 1..(delta - 1) {
        b.ccx(w_buf[i], ext[i], ext[i + 1]);
    }
    // Carry-out term 1: `c_seam ^= a1 & w_buf[delta - 1] & ext[delta - 1]`
    and_dirty(b, &[(a1, false), (w_buf[delta - 1], false), (ext[delta - 1], false)], c_seam, dirty_mcx);
    for i in (2..delta).rev() {
        b.ccx(a1, ext[i], w_buf[i]);
        b.ccx(w_buf[i - 1], ext[i - 1], ext[i]);
    }
    b.ccx(a1, ext[1], w_buf[1]);
    // GATE 2: uncompute `c_1` from `ext[1]` (dirty `s0` on bulk; direct zero-`add_mod` `sh0_lits` on Late edge!)
    toggle_ext0_orig_gated(b, &[(w_buf[0], false)], ext[1], false);
    if use_dirty_s0 {
        and_dirty(b, &sh0_lits, s0, dirty_mcx);
        toggle_c1_sh0_part(b, &[(s0, false)], ext[1], false);
        and_dirty(b, &sh0_lits, s0, dirty_mcx);
        toggle_c1_sh0_part(b, &[(s0, false)], ext[1], false);
    } else {
        toggle_c1_sh0_part(b, &sh0_lits, ext[1], true);
    }
    for i in 2..delta {
        b.cx(ext[i - 1], ext[i]);
    }
    // Carry-out term 2: `c_seam ^= a1 & ext[delta - 1]`
    b.ccx(a1, ext[delta - 1], c_seam);
    for i in 1..delta {
        b.cx(ext[i], w_buf[i]);
    }

    // GATE 3: Update bit 0 (`sh >= 1` updates `w_buf[0]`; `sh == 0` updates compressed `ext[0]` in-place!).
    {
        let sh0_a1: [(QubitId, bool); 6] = [
            (a1, false),
            (sh[0], true),
            (sh[1], true),
            (sh[2], true),
            (sh[3], true),
            (sh[4], true),
        ];
        // Pass 1 (`sh >= 1`): `w_buf[0] ^= a1 & ![sh == 0] & ext_orig[0]` (no-op on `d_pad` when `sh == 0`!)
        toggle_ext0_orig_gated(b, &[(a1, false)], w_buf[0], false);
        if use_dirty_s0 {
            and_dirty(b, &sh0_a1, s0, dirty_mcx);
            toggle_ext0_orig_gated(b, &[(s0, false)], w_buf[0], false);
            and_dirty(b, &sh0_a1, s0, dirty_mcx);
            toggle_ext0_orig_gated(b, &[(s0, false)], w_buf[0], false);
        } else {
            toggle_ext0_orig_gated(b, &sh0_a1, w_buf[0], true);
        }
        // Pass 2 (`sh == 0`): `ext'[0] ^= a1 & [sh == 0] & ((!eff_v0) ^ (eff_v0 & par'))` (independent of `u0`!)
        toggle_not_eff_v0_0clean(b, early, env, len_delta, v0_wire, &sh0_a1, ext[0], dirty_mcx);
        let mut sh0_a1_par = Vec::with_capacity(7);
        sh0_a1_par.extend_from_slice(&sh0_a1);
        sh0_a1_par.push((par, par_neg));
        toggle_eff_v0_0clean(b, early, env, len_delta, v0_wire, &sh0_a1_par, ext[0], dirty_mcx);
    }

    if is_sub {
        for &qb in w_buf {
            b.x(qb);
        }
    }

    // Un-toggle `u0_wire` and `len_delta` symmetrically
    if sh0_toggle_u0_for_pre {
        if early {
            toggle_sh0_0clean(b, true, env, len_delta, diff, v0_wire, u0_wire, a1, dirty_mcx);
        } else {
            toggle_sh0_0clean(b, false, env, len_delta, diff, u0_wire, v0_wire, a1, dirty_mcx);
        }
    }
    if shifted_lb {
        add_mod(b, len_delta, diff, false, &[]);
    }

    // 6. Un-funnel `v_bank_rev`, un-swap `fake_tmp`, un-shift `fake_tmp`, un-funnel `win32`!
    funnel_align(b, &v_bank_rev, sh, 1, true);
    swap_lt_sh_0clean(b, sh, &fake_tmp, w_buf, dirty_mcx);
    trunc_shift_down(b, &fake_tmp, sh, true);
    apply_flip_mask(b, len_delta, flip_mask);
    funnel_align(b, &win32, len_delta, 32, true);
    apply_flip_mask(b, len_delta, flip_mask);
}

// =============================================================================
// PACKED-RING WRAPPERS (`Z2_sym` + FALLBACK `S2` AT `PEAK == 783 Q` EXACT!)
// =============================================================================

/// Standalone full-funnel (`d = 2`, `.min(65)` Guard T2-1) packed-ring `Z2_sym` erase (`(tmp0, tmp1) -> |00>`)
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
        b, early, env, la_delta, diff, &wx2[..2], &wy2[..2], par, tmp0, tmp1, ext0, ext1, dirty, erase, sh01_a1,
    );

    b.play(&fy, true);
    add_mod(b, la_delta, diff, false, &[]);
    b.play(&fx, true);
}

/// Shared untouched-core `d = 2` funnel wrapper around `0.5x` seam-compare-phase (`layout3_seam_cmp_phase_only_0clean`,
/// which allocates NO `c_seam`, so `(tmp0, tmp1)` fit `783 Q` exact!). ZERO `diff[5]` reuse!
#[allow(clippy::too_many_arguments)]
pub fn with_z2_sym_around_seam_cmp_phase<R, F: FnOnce(&mut B) -> R>(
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
    body: F,
) -> R {
    let (wx_full, _) = core_funnel_slice(x_core, delta, early, env);
    let (wy_full, _) = core_funnel_slice(y_core, delta, early, env);
    let wx2 = &wx_full[..wx_full.len().min(65)];
    let wy2 = &wy_full[..wy_full.len().min(65)];

    if la_already_lb_on_entry {
        add_mod(b, la_delta, diff, false, &[]);
    }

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
        b, early, env, la_delta, diff, &wx2[..2], &wy2[..2], par, tmp0, tmp1, ext0, ext1, dirty, false,
        if toggle_sh01_before { Some(a1) } else { None },
    );

    let res = if early {
        add_mod(b, la_delta, diff, false, &[]);
        b.play(&fx, true);
        add_mod(b, la_delta, diff, true, &[]);
        let r = body(b);
        add_mod(b, la_delta, diff, false, &[]);
        b.play(&fx, false);
        add_mod(b, la_delta, diff, true, &[]);
        r
    } else {
        b.play(&fy, true);
        add_mod(b, la_delta, diff, false, &[]);
        let r = body(b);
        add_mod(b, la_delta, diff, true, &[]);
        b.play(&fy, false);
        r
    };

    z2_sym_core_0clean(
        b, early, env, la_delta, diff, &wx2[..2], &wy2[..2], par, tmp0, tmp1, ext0, ext1, dirty, true,
        if toggle_sh01_after { Some(a1) } else { None },
    );

    b.play(&fy, true);
    add_mod(b, la_delta, diff, false, &[]);
    b.play(&fx, true);
    if leave_lb_on_exit {
        add_mod(b, la_delta, diff, true, &[]);
    }
    res
}

/// **Fallback S2 (`tmp[0]`-less)** shared-funnel seam wrapper for Forward `f.seam` (`EarlyFwdValue`, `LateFwdCof`)
/// and Plain Edge Inverse `i.seam` (`E0 EarlyInvValue`, `L2 LateInvCof`) at **`PEAK == 783 Q` EXACT**!
/// - Entry: `b.live == 781 Q` (`Base_B_z2(780) + a1(1)`), `tmp_z2` len `delta - 2`.
/// - Allocates clean `c_seam` (`782 Q`) and `tmp1` (`783 Q`), restores `(ext[1], tmp1)` using `c_seam === |0>`,
///   executes `layout3_seam_apply_no_tmp0` (writing exact `a1 & carry/borrow` directly into `c_seam`, NEVER
///   touching `diff[5]`!), re-erases `tmp1 -> |0>` via `z2_sym_erase_tmp1_0clean`, frees `tmp1` (`782 Q`),
///   and returns `c_seam`!
#[allow(clippy::too_many_arguments)]
pub fn with_z2_sym_s2_seam_783(
    b: &mut B,
    caller: SeamCaller,
    env: u16,
    x_core: &[QubitId],
    y_core: &[QubitId],
    ext: &[QubitId],
    tmp_z2: &[QubitId], // len == delta - 2
    la_delta: &[QubitId],
    diff: &[QubitId],
    par: QubitId,
    a1: QubitId,
    dirty: &[QubitId],
    la_already_lb_on_entry: bool,
    leave_lb_on_exit: bool,
) -> QubitId {
    let delta = ext.len();
    assert_eq!(tmp_z2.len(), delta - 2);
    let (early, toggle_sh01_before, toggle_sh01_after) = match caller {
        SeamCaller::EarlyFwdValue => (true, false, true),
        SeamCaller::EarlyInvValue => (true, true, false),
        SeamCaller::LateFwdCof => (false, true, false),
        SeamCaller::LateInvCof => (false, false, true),
    };

    let c_seam = b.alloc(); // 782 Q
    let tmp1 = b.alloc();   // 783 Q exact!

    let (wx_full, _) = core_funnel_slice(x_core, delta, early, env);
    let (wy_full, _) = core_funnel_slice(y_core, delta, early, env);
    let wx2 = &wx_full[..wx_full.len().min(65)];
    let wy2 = &wy_full[..wy_full.len().min(65)];

    if la_already_lb_on_entry {
        add_mod(b, la_delta, diff, false, &[]);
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

    // 1. Restore `(ext[1], tmp1)` using `c_seam === |0>` as scratch (`c_seam` stays `|0>`)!
    z2_sym_restore_tmp1_with_clean_aux(
        b, early, env, la_delta, diff, &wx2[..2], &wy2[..2], par, c_seam, tmp1, ext[0], ext[1], dirty,
        if toggle_sh01_before { Some(a1) } else { None },
    );

    // 2. Un-funnel ONLY the active seam core, run S2 `layout3_seam_apply_no_tmp0`, re-funnel!
    let mut tmp_hi = Vec::with_capacity(delta - 1);
    tmp_hi.push(tmp1);
    tmp_hi.extend_from_slice(tmp_z2);
    if early {
        add_mod(b, la_delta, diff, false, &[]);
        b.play(&fx, true);
        add_mod(b, la_delta, diff, true, &[]); // LB_delta for Early seam!
        layout3_seam_apply_no_tmp0(
            b, x_core, &tmp_hi, ext, la_delta, diff, a1, c_seam, par, wy2[0], dirty, env, caller,
        );
        add_mod(b, la_delta, diff, false, &[]);
        b.play(&fx, false);
        add_mod(b, la_delta, diff, true, &[]); // back to LB_delta
    } else {
        b.play(&fy, true);
        add_mod(b, la_delta, diff, false, &[]); // LA_delta for Late seam!
        layout3_seam_apply_no_tmp0(
            b, y_core, &tmp_hi, ext, la_delta, diff, a1, c_seam, par, wx2[0], dirty, env, caller,
        );
        add_mod(b, la_delta, diff, true, &[]); // back to LB_delta
        b.play(&fy, false);
    }

    // 3. Re-erase `tmp1 -> |0>` with 0 clean ancillas (never touches `c_seam` or `ext[0]`!)
    z2_sym_erase_tmp1_0clean(
        b, early, env, la_delta, diff, &wx2[..2], &wy2[..2], par, tmp1, ext[0], ext[1], dirty,
        if toggle_sh01_after { Some(a1) } else { None },
    );

    // 4. Un-funnel both cores, free `tmp1` (`782 Q`), leave `la_delta` in requested frame!
    b.play(&fy, true);
    add_mod(b, la_delta, diff, false, &[]);
    b.play(&fx, true);
    if leave_lb_on_exit {
        add_mod(b, la_delta, diff, true, &[]);
    }
    b.free(tmp1);
    c_seam
}

/// Bulk PART S `L1` (`s = 128..=201`, `early = false`, `env >= 41`, `b.live = 781 Q` with `tmp_z2` len `d - 2`
/// and `a1` live) using **Fallback S2 (`tmp[0]`-less seam, ZERO `diff[5]` reuse!)**:
/// Allocates clean `c_seam_late` (`782`) + `tmp1` (`783`), restores `(ext[1], tmp1)` via `c_seam_late === |0>`,
/// executes `layout3_seam_apply_no_tmp0(LateInvCof)` directly into `c_seam_late`, re-erases `tmp1 -> |0>` via
/// `z2_sym_erase_tmp1_0clean`, reuses `tmp1 === |0>` as `cw = cw_pre`, swaps `(ext[2..d], tmp_z2)` by `!cw`,
/// `Hmr`-frees `tmp_z2` (`m_drop1 = [NO_BIT, NO_BIT, b2..bd-1]`), and returns `(c_seam_late, cw, m_drop1)` at
/// **`b.live == 777 Q` (`walk_live + a1 + c_seam_late`, `room = 6 Q`!)** with `la_delta == LA_delta`!
#[allow(clippy::too_many_arguments)]
pub fn with_z2_sym_s2_seam_and_compress_hmr_late_783(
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
) -> (QubitId, QubitId, Vec<BitId>) {
    let d = ext.len();
    assert_eq!(tmp_z2.len(), d - 2);
    assert!(env >= 35, "with_z2_sym_s2_seam_and_compress_hmr_late_783 requires bulk env >= 35, got {env}");
    let c_seam = b.alloc(); // 782 Q
    let tmp1 = b.alloc();   // 783 Q exact!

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

    // 1. Restore `(ext[1], tmp1)` (`sh01_a1 = None`: `A_post` matches `t_A_post`) using `c_seam === |0>`!
    z2_sym_restore_tmp1_with_clean_aux(
        b, false, env, la_delta, diff, &wx2[..2], &wy2[..2], par, c_seam, tmp1, ext[0], ext[1], dirty, None,
    );

    // 2. Un-funnel `y_core` ONLY, run S2 `layout3_seam_apply_no_tmp0(LateInvCof)` directly into clean `c_seam`!
    let mut tmp_hi = Vec::with_capacity(d - 1);
    tmp_hi.push(tmp1);
    tmp_hi.extend_from_slice(tmp_z2);
    b.play(&fy, true);
    add_mod(b, la_delta, diff, false, &[]); // LA_delta
    layout3_seam_apply_no_tmp0(
        b, y_core, &tmp_hi, ext, la_delta, diff, a1, c_seam, par, wx2[0], dirty, env, SeamCaller::LateInvCof,
    );
    add_mod(b, la_delta, diff, true, &[]); // LB_delta
    b.play(&fy, false);

    // 3. Re-erase `tmp1 -> |0>` (`sh01_a1 = Some(a1)`) without touching `c_seam`!
    z2_sym_erase_tmp1_0clean(
        b, false, env, la_delta, diff, &wx2[..2], &wy2[..2], par, tmp1, ext[0], ext[1], dirty, Some(a1),
    );

    // 4. Reuse `tmp1 === |0>` as `cw = cw_pre` (using `A_pre[0] = wx2[0] ^ (a1 & [diff[0..5]==0] & wy2[0])`)!
    toggle_sh0_0clean(b, false, env, la_delta, diff, wx2[0], wy2[0], a1, dirty);
    let cw = tmp1;
    b.x(cw);
    b.cx(wx2[0], cw);
    and_dirty(b, &[(wx2[0], false), (wy2[0], false), (par, false)], cw, dirty);
    toggle_sh0_0clean(b, false, env, la_delta, diff, wx2[0], wy2[0], a1, dirty);

    // 5. Un-funnel `y_core` & `x_core` (`LA_delta` on exit)!
    b.play(&fy, true);
    add_mod(b, la_delta, diff, false, &[]);
    b.play(&fx, true);

    // 6. Swap upper bits `(ext[2..d], tmp_z2)` by `!cw`, `Hmr`-free `tmp_z2` (`m_drop[0..2] = NO_BIT`)!
    b.x(cw);
    cswap_slice(b, cw, &ext[2..], tmp_z2);
    b.x(cw);

    let mut m_drop = Vec::with_capacity(d);
    m_drop.push(NO_BIT);
    m_drop.push(NO_BIT);
    let hi_bits = b.fresh_bits(d - 2);
    for (j, &bit) in hi_bits.iter().enumerate() {
        b.hmr_to(tmp_z2[j], bit);
        m_drop.push(bit);
    }
    b.free_n(tmp_z2);
    (c_seam, cw, m_drop)
}

/// Bulk PART S `E1` (`s = 36..=127`, `early = true`, `env <= 218`, `b.live = 781 Q` with `tmp_z2` len `d - 2`
/// and `a1` live) using **Fallback S2 (`tmp[0]`-less seam, ZERO `diff[5]` reuse!)**:
/// Returns `(c_seam_early, cw, m_drop1)` at **`b.live == 777 Q` (`room = 6 Q`)** with `la_delta == LB_delta`!
#[allow(clippy::too_many_arguments)]
pub fn with_z2_sym_s2_seam_and_compress_hmr_early_783(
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
) -> (QubitId, QubitId, Vec<BitId>) {
    let d = ext.len();
    assert_eq!(tmp_z2.len(), d - 2);
    assert!(env <= 224, "with_z2_sym_s2_seam_and_compress_hmr_early_783 requires bulk env <= 224, got {env}");
    let c_seam = b.alloc(); // 782 Q
    let tmp1 = b.alloc();   // 783 Q exact!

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

    // 1. Restore `(ext[1], tmp1)` (`sh01_a1 = Some(a1)`) using `c_seam === |0>`!
    z2_sym_restore_tmp1_with_clean_aux(
        b, true, env, la_delta, diff, &wx2[..2], &wy2[..2], par, c_seam, tmp1, ext[0], ext[1], dirty, Some(a1),
    );

    // 2. Un-funnel `x_core` ONLY, run S2 `layout3_seam_apply_no_tmp0(EarlyInvValue)` directly into clean `c_seam`!
    let mut tmp_hi = Vec::with_capacity(d - 1);
    tmp_hi.push(tmp1);
    tmp_hi.extend_from_slice(tmp_z2);
    add_mod(b, la_delta, diff, false, &[]);
    b.play(&fx, true);
    add_mod(b, la_delta, diff, true, &[]); // LB_delta
    layout3_seam_apply_no_tmp0(
        b, x_core, &tmp_hi, ext, la_delta, diff, a1, c_seam, par, wy2[0], dirty, env, SeamCaller::EarlyInvValue,
    );
    add_mod(b, la_delta, diff, false, &[]);
    b.play(&fx, false);
    add_mod(b, la_delta, diff, true, &[]); // LB_delta

    // 3. Re-erase `tmp1 -> |0>` (`sh01_a1 = None`) without touching `c_seam`!
    z2_sym_erase_tmp1_0clean(
        b, true, env, la_delta, diff, &wx2[..2], &wy2[..2], par, tmp1, ext[0], ext[1], dirty, None,
    );

    // 4. Reuse `tmp1 === |0>` as `cw = cw_pre = (!wx2[0]) ^ (wx2[0] & wy2[0] & par)`!
    let cw = tmp1;
    b.x(cw);
    b.cx(wx2[0], cw);
    and_dirty(b, &[(wx2[0], false), (wy2[0], false), (par, false)], cw, dirty);

    // 5. Un-funnel `y_core` & `x_core`, leaving `la_delta == LB_delta`!
    b.play(&fy, true);
    add_mod(b, la_delta, diff, false, &[]);
    b.play(&fx, true);
    add_mod(b, la_delta, diff, true, &[]);

    // 6. Swap upper bits `(ext[2..d], tmp_z2)` by `cw`, `Hmr`-free `tmp_z2` (`m_drop[0..2] = NO_BIT`)!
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
    (c_seam, cw, m_drop)
}

/// Plain Inverse `E0` (`s = 0..35`, `d = 14`) and `L2` (`s = 202..266`, `d = 8`) end-of-slot
/// compression when `tmp[0..2]` are ALREADY erased (`|00>`, freed) and `ext[0..2]` are ALREADY
/// in exact canonical `Z2_sym` (`cw_pre`) compressed order (`b.live = Base_B_z2 = 780 Q`).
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
/// inside `push_condition(m_cs)` at **`b.live == 783 Q` EXACT** (NEVER frees `a1`, preserves exact `f.c_which`
/// `QubitId`, NEVER touches `diff[5]`!).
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

    add_mod(b, la_delta, diff, true, &[]);

    b.begin();
    toggle_funnel_shift_bits(b, la_delta, early);
    funnel_shift_down(b, wy2, la_delta, 2);
    toggle_funnel_shift_bits(b, la_delta, early);
    let fy = b.end();
    b.play(&fy, false);

    z2_sym_core_0clean(
        b, early, env, la_delta, diff, &wx2[..2], &wy2[..2], par, tmp0, tmp1, ext[0], ext[1], dirty, false, None,
    );

    if !early {
        b.play(&fy, true);
        add_mod(b, la_delta, diff, false, &[]);
        body(b);
        add_mod(b, la_delta, diff, true, &[]);
        b.play(&fy, false);
    } else {
        add_mod(b, la_delta, diff, false, &[]);
        b.play(&fx, true);
        add_mod(b, la_delta, diff, true, &[]);
        body(b);
        add_mod(b, la_delta, diff, false, &[]);
        b.play(&fx, false);
        add_mod(b, la_delta, diff, true, &[]);
    }

    z2_sym_core_0clean(
        b, early, env, la_delta, diff, &wx2[..2], &wy2[..2], par, tmp0, tmp1, ext[0], ext[1], dirty, true, None,
    );

    b.x(tmp0);
    b.cx(wx2[0], tmp0);
    and_dirty(b, &[(wx2[0], false), (wy2[0], false), (par, false)], tmp0, dirty);

    b.play(&fy, true);
    add_mod(b, la_delta, diff, false, &[]);
    b.play(&fx, true);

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
    use crate::point_add::layout3_seam::{layout3_seam_cmp_phase_only_0clean, p_lo};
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
    fn test_z2_sym_s2_all_regimes_guards_t2_1_to_4_and_diff5_immunity() {
        let pp = p_u256();
        let mut xof = sha3::Shake256::default();
        xof.update(b"t11f-z2-sym-s2-783q-unit-v2");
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
                    if (-32..=31).contains(&la_d) && (-32..=31).contains(&lb_d) && (-32..=31).contains(&diff_d) && vec.len() < 44 {
                        vec.push((st_drot, a1));
                    }
                }
                step_walk(&mut st);
            }
        }

        // Inject synthetic Late LB==2, LA==1 (incl. Guard #3&#5 composed), LA==0 DONE, STALL (diff<0),
        // sh_fun==63 (T2-1: Late LA = env - 32!), and sh==0 / sh==1 / sh>=delta edge cases!
        for &(s, a_val, b_val, la, lb, par) in &[
            (180usize, (1u64 << 25) | 3, (1u64 << 25) | 5, 26usize, 26usize, 0u8), // T2-1: env=58, LA=26=env-32 => sh_fun==63!
            (208usize, 3u64, 2u64, 2usize, 2usize, 0u8),  // LB==2, sh==0
            (208usize, 3u64, 3u64, 2usize, 2usize, 1u8),  // LB==2, sh==0, odd B
            (208usize, 3u64, 1u64, 2usize, 1usize, 0u8),  // T2-2: LB==1, sh==1!
            (208usize, 2u64, 1u64, 2usize, 1usize, 1u8),  // T2-2: LB==1, sh==1, even A!
            (215usize, 1u64, 1u64, 1usize, 1usize, 0u8),  // T2-3: LA==1, LB==1, s_fin!
            (215usize, 0u64, 1u64, 0usize, 1usize, 1u8),  // Guard #2: DONE!
            (255usize, 2u64, 3u64, 2usize, 2usize, 0u8),
            (255usize, 1u64, 2u64, 2usize, 2usize, 1u8),  // STALL w/ LB==2
            (255usize, 1u64, 5u64, 2usize, 3usize, 0u8),  // STALL w/ diff=-1 (diff[5]=1)
        ] {
            let p8 = p_lo(8);
            let mut found = None;
            'f: for ta in 0..256u64 {
                for tb in 0..256u64 {
                    if (a_val * tb + b_val * ta) % 256 == p8 {
                        found = Some((ta, tb));
                        break 'f;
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

        let mut rng = 0x783C_5200_20261210u64;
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
            let tmp0 = b.alloc();
            let tmp1 = b.alloc(); // 783 Q (init only; freed BEFORE S2 seam!)
            let mut full_tmp_init = vec![tmp0, tmp1];
            full_tmp_init.extend_from_slice(&tmp_z2);

            let mut ins = Vec::new();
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

            // 1) Erase (tmp0, tmp1) -> |00> and FREE BOTH (b.live = 781 Q)!
            z2_sym_packed_ring(
                &mut b, early, env, delta, &x_core, &y_core, &la_delta, &diff, par, tmp0, tmp1, ext[0], ext[1], &dy, true,
                if early { None } else { Some(a1) },
            );
            b.free(tmp1);
            b.free(tmp0);
            assert_eq!(b.live, 781);

            // 2) Run Fallback S2 `with_z2_sym_s2_seam_783` (clean c_seam, ZERO diff[5] touch, peak <= 783 Q!)
            let caller = if early { SeamCaller::EarlyFwdValue } else { SeamCaller::LateFwdCof };
            let c_seam = with_z2_sym_s2_seam_783(
                &mut b, caller, env, &x_core, &y_core, &ext, &tmp_z2, &la_delta, &diff, par, a1, &dy, false, false,
            );
            assert_eq!(b.live, 782);
            assert!(b.peak <= 783, "slot {s} S2 peak {} > 783!", b.peak);
            for op in &b.ops {
                assert!(!matches!(op.kind, OperationType::Hmr), "slot {s}: unexpected Hmr!");
            }
            // Restore (tmp0_chk, tmp1_chk) after S2 to verify BOTH `ext[0..2]` AND `tmp[0..2]` post-seam values!
            let ops_check = if matches!(s, 0 | 35 | 128 | 180 | 208 | 215 | 255) {
                run_postpasses(b.ops.clone())
            } else {
                b.ops.clone()
            };
            let (nq, nb, _, _) = analyze_ops(ops_check.iter());
            assert!(nq <= 783, "slot {s} analyzed width {nq} > 783!");

            let samples = &samples_by_slot[&s];
            let n_shots = samples.len().min(64);
            let mask_ok = if n_shots == 64 { u64::MAX } else { (1u64 << n_shots) - 1 };

            for flip_dy in [false, true] {
                let mut h = sha3::Shake256::default();
                h.update(format!("t11f-z2-s2-{s}-{flip_dy}").as_bytes());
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
                        (((st.a >> sh) & U256::from(mask)).to::<u64>()) < ((st.b & U256::from(mask)).to::<u64>())
                    } else {
                        (((st.ta >> sh) & U256::from(mask)).to::<u64>() + ((st.tb & U256::from(mask)).to::<u64>())) >= (1u64 << delta)
                    };
                    assert_eq!((sim.qubits[c_seam.0 as usize] & bit) != 0, exp_cs, "slot {s} shot {shot} (sh={sh}, a1={a1_v}, la={}, lb={}): S2 c_seam mismatch!", st.la, st.lb);

                    let tv = if early {
                        (st.a & U256::from(mask)).to::<u64>()
                    } else {
                        (st.ta & U256::from(mask)).to::<u64>()
                    };
                    let exp_tmp_post = if *a1_v == 0 {
                        tv
                    } else if early {
                        ((st.a.wrapping_sub(st.b << sh)) & U256::from(mask)).to::<u64>()
                    } else {
                        ((st.ta.wrapping_add(st.tb << sh)) & U256::from(mask)).to::<u64>()
                    };
                    let mut got_z2 = 0u64;
                    for j in 0..(delta - 2) {
                        if (sim.qubits[tmp_z2[j].0 as usize] & bit) != 0 {
                            got_z2 |= 1u64 << j;
                        }
                    }
                    assert_eq!(
                        got_z2,
                        exp_tmp_post >> 2,
                        "slot {s} shot {shot} (env={env}, sh={sh}, a1={a1_v}, la={}, lb={}, par={}, a={:#x}, b={:#x}, ta={:#x}, tb={:#x}): S2 tmp_z2 mismatch!",
                        st.la, st.lb, st.par, st.a, st.b, st.ta, st.tb
                    );

                    // Verify compressed ext'[0..2] matches exact post-seam Z2_sym canonical bits!
                    let (a_post, ta_post) = if *a1_v == 0 {
                        (st.a, st.ta)
                    } else {
                        (st.a.wrapping_sub(st.b << sh), st.ta.wrapping_add(st.tb << sh))
                    };
                    let (u0p, v0p, e0, e1, t0, t1) = if early {
                        (ta_post.bit(0), st.tb.bit(0), st.b.bit(0), st.b.bit(1), a_post.bit(0), a_post.bit(1))
                    } else {
                        (st.la > 0 && a_post.bit(0), if st.lb == 1 { true } else { st.b.bit(0) }, st.tb.bit(0), st.tb.bit(1), ta_post.bit(0), ta_post.bit(1))
                    };
                    let par_eff = if early { st.par != 0 } else { st.par == 0 };
                    let sw_p = (!v0p) ^ (u0p && v0p && par_eff);
                    let exp_ext0 = if sw_p { t0 } else { e0 };
                    let exp_ext1 = if sw_p { t1 } else { e1 };
                    assert_eq!((sim.qubits[ext[0].0 as usize] & bit) != 0, exp_ext0, "slot {s} shot {shot} (sh={sh}, a1={a1_v}, la={}, lb={}): S2 ext'[0] mismatch!", st.la, st.lb);
                    assert_eq!((sim.qubits[ext[1].0 as usize] & bit) != 0, exp_ext1, "slot {s} shot {shot} (sh={sh}, a1={a1_v}, la={}, lb={}): S2 ext'[1] mismatch!", st.la, st.lb);
                }
            }
            total_tested += n_shots;
        }

        // Explicit T2-4 OOE test: Late env=20, LA=64 (la_delta = 44 = -20 mod 64, aliasing LA==0!) with LB=10 != 1!
        {
            let env = 20u16;
            let mut b = B::new();
            let la_delta = b.alloc_n(6);
            let diff = b.alloc_n(6);
            let u0 = b.alloc();
            let v0 = b.alloc();
            let tgt = b.alloc();
            let dy = b.alloc_n(32);
            let mut ins = Vec::new();
            ins.extend_from_slice(&la_delta);
            ins.extend_from_slice(&diff);
            ins.push(u0); ins.push(v0); ins.push(tgt);
            ins.extend_from_slice(&dy);
            b.declare_qubits(0, &ins);
            toggle_uv_gated_0clean(&mut b, false, env, &la_delta, &diff, u0, v0, &[], tgt, &dy);
            let (nq, nb, _, _) = analyze_ops(b.ops.iter());
            let mut h = sha3::Shake256::default();
            h.update(b"t11f-t2-4-ooe-la64");
            let mut xof_sim = h.finalize_xof();
            let mut sim = Simulator::new(nq as usize, (nb as usize).max(8), &mut xof_sim);
            // Test all 4 combos of (la_is_0, lb_is_1) x 4 combos of (u0, v0) = 16 shots!
            let cases: [(isize, isize, bool, bool); 16] = [
                (0, 1, false, false), (0, 1, false, true), (0, 1, true, false), (0, 1, true, true),
                (64, 10, false, false), (64, 10, false, true), (64, 10, true, false), (64, 10, true, true), // OOE LA==64, LB!=1!
                (5, 1, false, false), (5, 1, false, true), (5, 1, true, false), (5, 1, true, true),
                (5, 3, false, false), (5, 3, false, true), (5, 3, true, false), (5, 3, true, true),
            ];
            for (shot, &(la, lb, u, v)) in cases.iter().enumerate() {
                let bit = 1u64 << shot;
                let lb_d = (lb - env as isize).rem_euclid(64) as u64;
                let df = (la - lb).rem_euclid(64) as u64;
                for i in 0..6 {
                    if ((lb_d >> i) & 1) != 0 { sim.qubits[la_delta[i].0 as usize] |= bit; }
                    if ((df >> i) & 1) != 0 { sim.qubits[diff[i].0 as usize] |= bit; }
                }
                if u { sim.qubits[u0.0 as usize] |= bit; }
                if v { sim.qubits[v0.0 as usize] |= bit; }
            }
            sim.apply_iter(b.ops.iter());
            assert_eq!(sim.phase & 0xffff, 0);
            for (shot, &(la, lb, u, v)) in cases.iter().enumerate() {
                let bit = 1u64 << shot;
                let eff_u = if la.rem_euclid(64) == 0 { false } else { u };
                let eff_v = if lb.rem_euclid(64) == 1 { true } else { v };
                let got = (sim.qubits[tgt.0 as usize] & bit) != 0;
                assert_eq!(got, eff_u && eff_v, "T2-4 shot {shot} (la={la}, lb={lb}, u={u}, v={v}): mismatch!");
            }
        }

        // Explicit zero-`add_mod` `sh0` helper test (`diff = 0` and `diff = 32`, incl. OOE `LA = 64, LB = 32`!)
        {
            let env = 20u16;
            let mut b = B::new();
            let la_delta = b.alloc_n(6);
            let diff = b.alloc_n(6);
            let u0 = b.alloc();
            let v0 = b.alloc();
            let t_uv = b.alloc();
            let t_unv = b.alloc();
            let t_u = b.alloc();
            let dy = b.alloc_n(32);
            let mut ins = Vec::new();
            ins.extend_from_slice(&la_delta);
            ins.extend_from_slice(&diff);
            ins.extend_from_slice(&[u0, v0, t_uv, t_unv, t_u]);
            ins.extend_from_slice(&dy);
            b.declare_qubits(0, &ins);
            toggle_uv_gated_sh0_0clean(&mut b, false, env, &la_delta, &diff, u0, v0, &[], t_uv, &dy);
            toggle_u_notv_gated_sh0_0clean(&mut b, false, env, &la_delta, &diff, u0, v0, &[], t_unv, &dy);
            toggle_eff_u0_sh0_0clean(&mut b, false, env, &la_delta, &diff, u0, &[], t_u, &dy);
            let (nq, nb, _, _) = analyze_ops(b.ops.iter());
            let mut h = sha3::Shake256::default();
            h.update(b"t11f-sh0-zero-addmod-ooe");
            let mut xof_sim = h.finalize_xof();
            let mut sim = Simulator::new(nq as usize, (nb as usize).max(8), &mut xof_sim);
            let cases: [(isize, isize, bool, bool); 16] = [
                (0, 0, false, false), (0, 0, true, false), (0, 0, true, true), (0, 0, false, true),
                (64, 32, false, false), (64, 32, true, false), (64, 32, true, true), (64, 32, false, true),
                (1, 1, false, false), (1, 1, true, false), (1, 1, true, true), (1, 1, false, true),
                (33, 1, false, false), (33, 1, true, false), (33, 1, true, true), (33, 1, false, true),
            ];
            for (shot, &(la, lb, u, v)) in cases.iter().enumerate() {
                let bit = 1u64 << shot;
                let lb_d = (lb - env as isize).rem_euclid(64) as u64;
                let df = (la - lb).rem_euclid(64) as u64;
                assert_eq!(df & 31, 0);
                for i in 0..6 {
                    if ((lb_d >> i) & 1) != 0 { sim.qubits[la_delta[i].0 as usize] |= bit; }
                    if ((df >> i) & 1) != 0 { sim.qubits[diff[i].0 as usize] |= bit; }
                }
                if u { sim.qubits[u0.0 as usize] |= bit; }
                if v { sim.qubits[v0.0 as usize] |= bit; }
            }
            sim.apply_iter(b.ops.iter());
            assert_eq!(sim.phase & 0xffff, 0);
            for (shot, &(la, lb, u, v)) in cases.iter().enumerate() {
                let bit = 1u64 << shot;
                let eff_u = if la.rem_euclid(64) == 0 { false } else { u };
                let eff_v = if lb.rem_euclid(64) == 1 { true } else { v };
                assert_eq!((sim.qubits[t_uv.0 as usize] & bit) != 0, eff_u && eff_v, "sh0 uv shot {shot}");
                assert_eq!((sim.qubits[t_unv.0 as usize] & bit) != 0, eff_u && !eff_v, "sh0 unv shot {shot}");
                assert_eq!((sim.qubits[t_u.0 as usize] & bit) != 0, eff_u, "sh0 u shot {shot}");
            }
        }

        eprintln!("  [PASS] test_z2_sym_s2_all_regimes_guards_t2_1_to_4_and_diff5_immunity: {total_tested} real+synthetic states x 2 dy = {} trajectories + 16 T2-4 OOE states PASS (RAW + POST-PASS, peak <= 783 Q, 0 diff[5] touch, 0 dirty Hmr, phase=0)!", total_tested * 2);
    }

    #[test]
    fn test_z2_sym_s2_inv_helpers_and_5_guards_postpass() {
        let pp = p_u256();
        let mut xof = sha3::Shake256::default();
        xof.update(b"t11f-z2-sym-s2-inv-helpers-783q-v2");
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

        let mut rng = 0x783D_9911_20261210u64;
        let mut nxt = || { rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17; rng };

        // 1) Test L1 (`s = 128, 201`) & E1 (`s = 36, 127`) S2 `with_z2_sym_s2_seam_and_compress_hmr_*_783`
        //    AND `with_z2_sym_seam_cmp_phase_and_compress_hmr_783` at `peak <= 783 Q`, RAW + 6-stage POST-PASS!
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
            let a1 = b.alloc();
            let tmp0 = b.alloc();
            let tmp1 = b.alloc();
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

            z2_sym_packed_ring(
                &mut b, early, env, delta, &x_core, &y_core, &la_delta, &diff, par, tmp0, tmp1, ext[0], ext[1], &dy, true,
                if early { Some(a1) } else { None },
            );
            b.free(tmp1);
            b.free(tmp0);
            assert_eq!(b.live, 781);

            let (cs, cw, m_drop1) = if !early {
                with_z2_sym_s2_seam_and_compress_hmr_late_783(
                    &mut b, env, &x_core, &y_core, &ext, &tmp_z2, &la_delta, &diff, par, a1, &dy,
                )
            } else {
                with_z2_sym_s2_seam_and_compress_hmr_early_783(
                    &mut b, env, &x_core, &y_core, &ext, &tmp_z2, &la_delta, &diff, par, a1, &dy,
                )
            };
            assert_eq!(b.live, 777); // walk_live(775) + a1 + cs!
            assert_eq!(m_drop1[0], NO_BIT);
            assert_eq!(m_drop1[1], NO_BIT);
            assert!(b.peak <= 783, "slot {s} S2 seam+compress peak {} > 783!", b.peak);
            let ops_post = run_postpasses(b.ops.clone());
            let (nq, nb, _, _) = analyze_ops(ops_post.iter());
            assert!(nq <= 783, "slot {s} postpass width {nq} > 783!");

            let samples = &samples_by_slot[&s];
            let n_shots = samples.len().min(32);
            let mask_ok = (1u64 << n_shots) - 1;
            for flip_dy in [false, true] {
                let mut h = sha3::Shake256::default();
                h.update(format!("t11f-z2-s2-inv-{s}-{flip_dy}").as_bytes());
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
                    assert_eq!((sim.qubits[cs.0 as usize] & bit) != 0, exp_cs, "slot {s} shot {shot}: S2 cs mismatch!");
                    let (u0, v0) = if early { (st.ta.bit(0), st.tb.bit(0)) } else { (st.a.bit(0), st.b.bit(0)) };
                    let exp_cw = if early { (!v0) ^ (v0 && u0 && (st.par != 0)) } else { (!u0) ^ (u0 && v0 && (st.par != 0)) };
                    assert_eq!((sim.qubits[cw.0 as usize] & bit) != 0, exp_cw, "slot {s} shot {shot}: S2 cw_pre mismatch!");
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
                    assert_eq!(got_ext_hi, exp_ext_hi, "slot {s} shot {shot}: S2 ext[2..8] mismatch!");
                    assert_eq!((sim.phase & bit) != 0, exp_phase, "slot {s} shot {shot}: S2 m_drop1 phase mismatch!");
                }
            }

            // 2) Test `with_z2_sym_seam_cmp_phase_and_compress_hmr_783` at exact 783 Q!
            let mut b2 = B::new();
            let x_core = b2.alloc_n(w_x);
            let y_core = b2.alloc_n(w_y);
            let ext = b2.alloc_n(delta);
            let dy = b2.alloc_n(256);
            let la_delta = b2.alloc_n(6);
            let diff = b2.alloc_n(6);
            let par = b2.alloc();
            let cw_q = b2.alloc();
            let a1 = b2.alloc();
            let tmp2_hi = b2.alloc_n(delta - 1);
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
            b2.free_n(&tmp2_hi);
            assert_eq!(b2.live, 776);
            assert!(b2.peak <= 783);
            let ops2 = run_postpasses(b2.ops.clone());
            let (nq2, nb2, _, _) = analyze_ops(ops2.iter());
            assert!(nq2 <= 783);
            let mut h2 = sha3::Shake256::default();
            h2.update(format!("t11f-z2-s2-remat-{s}").as_bytes());
            let mut xof2 = h2.finalize_xof();
            let mut sim2 = Simulator::new(nq2 as usize, (nb2 as usize).max(16), &mut xof2);
            for i in 0..256 { sim2.qubits[dy[i].0 as usize] = nxt(); }
            for shot in 0..n_shots {
                let (st, a1_v) = &samples[shot];
                pack_mat(&mut sim2, shot, st, early, env, delta, &x_core, &y_core, &ext, &full_tmp2, &la_delta, &diff, par);
                if *a1_v != 0 { sim2.qubits[a1.0 as usize] |= 1u64 << shot; }
            }
            sim2.apply_iter(ops2.iter());
            assert_eq!(sim2.qubits[tmp1.0 as usize] & mask_ok, 0);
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
                assert_eq!((sim2.qubits[cw_q.0 as usize] & bit) != 0, exp_cw);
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
                assert_eq!((sim2.phase & bit) != 0, exp_phase);
            }
        }

        // 3) Test `compress_hmr_from_z2_783` on E0 & L2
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
            let par = b.alloc();
            let tmp0 = b.alloc();
            let tmp1 = b.alloc();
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
            b.free(tmp0);
            let (cw, m_drop) = compress_hmr_from_z2_783(
                &mut b, early, env, 783, &x_core, &y_core, &ext, &tmp_z2, &la_delta, &diff, par, &dy,
            );
            assert_eq!(b.live, (783 - delta) as u64);
            assert!(b.peak <= 783);
            let ops = run_postpasses(b.ops.clone());
            let (nq, nb, _, _) = analyze_ops(ops.iter());
            assert!(nq <= 783);
            let samples = &samples_by_slot[&s];
            let n_shots = samples.len().min(32);
            let mask_ok = (1u64 << n_shots) - 1;
            let mut h = sha3::Shake256::default();
            h.update(format!("t11f-z2-s2-comp-{s}").as_bytes());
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
                assert_eq!((sim.qubits[cw.0 as usize] & bit) != 0, exp_cw);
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
                assert_eq!((sim.phase & bit) != 0, exp_phase);
            }
        }
        eprintln!("  [PASS] test_z2_sym_s2_inv_helpers_and_5_guards_postpass: ALL S2 L1/E1 seam+compress, L1/E1 remat-cmp-phase, E0/L2 compress_hmr_from_z2_783 & all 5+4 layout guards PASS through 6-stage POST-PASS at <= 783 Q!");
    }
}
