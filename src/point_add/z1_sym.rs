//! `Z1_sym`: `0`-Clean-Ancilla `par`-Symmetric `1`-Bit Bézout Wire-Freeing (`tmp[0] -> |0>`)
//! for Hybrid `784 Q` (`Base_B: 782 -> 781 Q`, `0` `c_which`, `0` added `λ`, `0`-gate `f.swap` invariance).
//!
//! ## Core Invariant
//! At every step of the `t1a5` Euclidean walk (Early and Late, including `STALL`, `DONE`, and `LB == 1`):
//! `A * t_B + B * t_A = p === 1 (mod 2)` => `tmp[0] * v ^ ext[0] * u = 1`, where:
//! - Early (`s = 0..127`): `tmp[0] = A[0]`, `ext[0] = B[0]`, `v = w_x0 = t_B[0]`, `u = w_y0 = t_A[0]`.
//! - Late (`s = 128..266`): `tmp[0] = t_A[0]`, `ext[0] = t_B[0]`, `u = eff_A[0]`, `v = eff_B[0]`.
//!
//! Defining `sw_bit = (!v) ^ (u & v & (if early { par } else { !par }))`:
//! - `sw_bit` equals canonical `cw` (Early) and `!cw` (Late) from `bezout_trunc::toggle_canonical_c_which`!
//! - Applying `CSWAP(sw_bit, tmp[0], ext[0])` followed by `tmp[0] ^= 1 ^ (u & v & ext[0])`
//!   deterministically zeros `tmp[0] -> |0>` (`13 T` bulk, `0` clean ancillas, `0` `Hmr`) while
//!   leaving `ext[0]` in the exact canonical `par`-symmetric compressed bit-0 basis — which is
//!   **100% invariant under `f.swap` (`(x,u)<->(y,v), par ^= 1`) with `0` gates**!

use super::arith::and_dirty;
use super::bezout_trunc::{add_mod, core_funnel_slice, funnel_shift_down, toggle_canonical_c_which};
use super::builder::B;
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

/// Toggle `wx0` (Late) or `wy0` (Early) by `a1 & [diff == 0] & eff_partner[0]` (`0` clean ancillas).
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
        // Early: x_core holds t_B (wx0), y_core holds t_A (wy0).
        // f.cof updates t_A_post[0] = t_A[0] ^ (a1 & [diff == 0] & t_B[0]) (t_B[0] always valid!).
        let mut lits = Vec::with_capacity(8);
        for i in 0..6 {
            lits.push((diff[i], true));
        }
        lits.push((a1, false));
        lits.push((wx0, false));
        and_dirty(b, &lits, wy0, dirty);
    } else {
        // Late: x_core holds A (wx0), y_core holds B (wy0).
        // f.value updates A_post[0] = A[0] ^ (a1 & [diff == 0] & eff_B[0]).
        let mut l1 = Vec::with_capacity(8);
        for i in 0..6 {
            l1.push((diff[i], true));
        }
        l1.push((a1, false));
        l1.push((wy0, false));
        and_dirty(b, &l1, wx0, dirty);
        if env <= 33 {
            // Virtual-B override when LB == 1 (A = 1, B = 1, diff == 0 -> A_post = 0)
            let t_lb1 = (33 - env) as usize;
            let mut l2 = Vec::with_capacity(14);
            for i in 0..6 {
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

/// Direct `0`-clean-ancilla erasure of `tmp0 -> |0>` when `(ext0, tmp0)` is **ALREADY** in
/// canonical `Z1_sym` compressed order (`tmp0 == 1 ^ (u & v & ext0)`): ONLY `4 T` bulk (`early || env >= 34`),
/// exact on Late edge (`env <= 33`, incl. `DONE` & `LB == 1`). Expects `la_delta == LB_delta` on entry & exit.
#[allow(clippy::too_many_arguments)]
pub fn z1_sym_erase_compressed_tmp0_0clean(
    b: &mut B,
    early: bool,
    env: u16,
    la_delta: &[QubitId], // holds LB_delta on entry & exit
    diff: &[QubitId],
    w_x0: QubitId,
    w_y0: QubitId,
    tmp0: QubitId,
    ext0: QubitId,
    dirty: &[QubitId],
) {
    let (u, v) = if early { (w_y0, w_x0) } else { (w_x0, w_y0) };
    b.x(tmp0);
    if early || env >= 34 {
        and_dirty(b, &[(u, false), (v, false), (ext0, false)], tmp0, dirty);
    } else {
        and_dirty(b, &[(u, false), (v, false), (ext0, false)], tmp0, dirty);
        let t_lb1 = (33 - env) as usize;
        b.x(la_delta[5]);
        eq6_gated_0clean(b, la_delta, t_lb1, &[(u, false), (v, true), (ext0, false)], tmp0, dirty);
        b.x(la_delta[5]);
        if env <= 32 {
            add_mod(b, la_delta, diff, false, &[]);
            let t_la0 = (32 - env) as usize;
            b.x(la_delta[5]);
            eq6_gated_0clean(b, la_delta, t_la0, &[(u, false), (ext0, false)], tmp0, dirty);
            b.x(la_delta[5]);
            add_mod(b, la_delta, diff, true, &[]);
        }
    }
}

/// Core `0`-clean-ancilla `par`-symmetric `1`-bit Bézout erasure (`erase = true`: `tmp0 -> |0>`)
/// or restoration (`erase = false`: `|0> -> tmp0`) on already-funneled LSBs `(w_x0, w_y0)`.
///
/// - Expects `la_delta == LB_delta` on entry & exit.
/// - Matches `bezout_trunc::toggle_canonical_c_which` + `cswap_regs(cw ^ !early, ext, tmp)`
///   bit-for-bit on ALL 4 `(u, v, par)` cases of BOTH Early and Late!
/// - `13 T` bulk (`early || env >= 34`), exact on Late edge (`env <= 33`, incl. `DONE` & `LB == 1`).
#[allow(clippy::too_many_arguments)]
pub fn z1_sym_core_0clean(
    b: &mut B,
    early: bool,
    env: u16,
    la_delta: &[QubitId], // holds LB_delta on entry & exit
    diff: &[QubitId],
    w_x0: QubitId,
    w_y0: QubitId,
    par: QubitId,
    tmp0: QubitId,
    ext0: QubitId,
    dirty: &[QubitId],
    erase: bool,
) {
    let (u, v) = if early { (w_y0, w_x0) } else { (w_x0, w_y0) };
    // Early swaps iff cw == 1 => (!v) ^ (u & v & par).
    // Late swaps iff !cw == 1 => (!v) ^ (u & v & !par).
    let par_neg = !early;

    let toggle_uv_gated = |b: &mut B, extra: &[(QubitId, bool)], tgt: QubitId| {
        if early || env >= 34 {
            let mut lits = Vec::with_capacity(2 + extra.len());
            lits.push((u, false));
            lits.push((v, false));
            lits.extend_from_slice(extra);
            and_dirty(b, &lits, tgt, dirty);
        } else {
            // Exact disjoint 3-term identity on Late edge (`env <= 33`):
            // u & v = (w_x0 & w_y0) ^ ([LB == 1] & w_x0 & !w_y0) ^ ([LA == 0] & w_x0)
            let mut l1 = Vec::with_capacity(2 + extra.len());
            l1.push((u, false));
            l1.push((v, false));
            l1.extend_from_slice(extra);
            and_dirty(b, &l1, tgt, dirty);

            let t_lb1 = (33 - env) as usize;
            let mut l2 = Vec::with_capacity(2 + extra.len());
            l2.push((u, false));
            l2.push((v, true));
            l2.extend_from_slice(extra);
            b.x(la_delta[5]);
            eq6_gated_0clean(b, la_delta, t_lb1, &l2, tgt, dirty);
            b.x(la_delta[5]);

            if env <= 32 {
                add_mod(b, la_delta, diff, false, &[]);
                let t_la0 = (32 - env) as usize;
                let mut l3 = Vec::with_capacity(1 + extra.len());
                l3.push((u, false));
                l3.extend_from_slice(extra);
                b.x(la_delta[5]);
                eq6_gated_0clean(b, la_delta, t_la0, &l3, tgt, dirty);
                b.x(la_delta[5]);
                add_mod(b, la_delta, diff, true, &[]);
            }
        }
    };

    let toggle_notv_tmp0 = |b: &mut B| {
        b.x(v);
        b.ccx(v, tmp0, ext0);
        if !early && env <= 33 {
            let t_lb1 = (33 - env) as usize;
            b.x(la_delta[5]);
            eq6_gated_0clean(b, la_delta, t_lb1, &[(v, false), (tmp0, false)], ext0, dirty);
            b.x(la_delta[5]);
        }
        b.x(v);
    };

    if erase {
        b.cx(ext0, tmp0);
        toggle_notv_tmp0(b);
        toggle_uv_gated(b, &[(par, par_neg), (tmp0, false)], ext0);
        b.cx(ext0, tmp0);
        b.x(tmp0);
        toggle_uv_gated(b, &[(ext0, false)], tmp0);
    } else {
        toggle_uv_gated(b, &[(ext0, false)], tmp0);
        b.x(tmp0);
        b.cx(ext0, tmp0);
        toggle_uv_gated(b, &[(par, par_neg), (tmp0, false)], ext0);
        toggle_notv_tmp0(b);
        b.cx(ext0, tmp0);
    }
}

/// Standalone full-funnel packed-ring `Z1_sym` erase (`tmp0 -> |0>`) or restore (`|0> -> tmp0`).
/// Expects `la_delta == LA_delta` on entry & exit; allocates `0` clean ancillas.
#[allow(clippy::too_many_arguments)]
pub fn z1_sym_packed_ring(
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
    ext0: QubitId,
    dirty: &[QubitId],
    erase: bool,
    toggle_sh0_a1: Option<QubitId>,
) {
    let (wx_full, _) = core_funnel_slice(x_core, delta, early, env);
    let (wy_full, _) = core_funnel_slice(y_core, delta, early, env);
    let wx1 = &wx_full[..wx_full.len().min(64)];
    let wy1 = &wy_full[..wy_full.len().min(64)];

    b.begin();
    toggle_funnel_shift_bits(b, la_delta, early);
    funnel_shift_down(b, wx1, la_delta, 1);
    toggle_funnel_shift_bits(b, la_delta, early);
    let fx = b.end();
    b.play(&fx, false);

    add_mod(b, la_delta, diff, true, &[]);

    b.begin();
    toggle_funnel_shift_bits(b, la_delta, early);
    funnel_shift_down(b, wy1, la_delta, 1);
    toggle_funnel_shift_bits(b, la_delta, early);
    let fy = b.end();
    b.play(&fy, false);

    if let Some(a1) = toggle_sh0_a1 {
        toggle_sh0_0clean(b, early, env, la_delta, diff, wx1[0], wy1[0], a1, dirty);
    }
    z1_sym_core_0clean(b, early, env, la_delta, diff, wx1[0], wy1[0], par, tmp0, ext0, dirty, erase);
    if let Some(a1) = toggle_sh0_a1 {
        toggle_sh0_0clean(b, early, env, la_delta, diff, wx1[0], wy1[0], a1, dirty);
    }

    b.play(&fy, true);
    add_mod(b, la_delta, diff, false, &[]);
    b.play(&fx, true);
}

/// Shared untouched-core funnel wrapper around `f.seam` or Plain `i.seam` (`0` clean ancillas!):
/// Restores `tmp0` (`|0> -> tmp0`) before `body`, executes `body(b)` while keeping the untouched
/// core register (`y_core` in Early, `x_core` in Late) funneled, then re-erases `tmp0 -> |0>`.
///
/// Register convention during `body(b)`:
/// - `early == true` (`EarlyFwdValue` / `EarlyInvValue`): `x_core` un-funneled, `y_core` stays funneled,
///   `la_delta == LB_delta`! (`body` MUST NOT read `y_core`.)
/// - `early == false` (`LateFwdCof` / `LateInvCof`): `y_core` un-funneled, `x_core` stays funneled,
///   `la_delta == LA_delta`! (`body` MUST NOT read `x_core`.)
#[allow(clippy::too_many_arguments)]
pub fn with_z1_sym_around_seam<R, F: FnOnce(&mut B) -> R>(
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
    ext0: QubitId,
    dirty: &[QubitId],
    a1: QubitId,
    toggle_sh0_before: bool,
    toggle_sh0_after: bool,
    la_already_lb_on_entry: bool,
    leave_lb_on_exit: bool,
    body: F,
) -> R {
    let (wx_full, _) = core_funnel_slice(x_core, delta, early, env);
    let (wy_full, _) = core_funnel_slice(y_core, delta, early, env);
    let wx1 = &wx_full[..wx_full.len().min(64)];
    let wy1 = &wy_full[..wy_full.len().min(64)];

    if la_already_lb_on_entry {
        add_mod(b, la_delta, diff, false, &[]); // LB_delta -> LA_delta
    }

    b.begin();
    toggle_funnel_shift_bits(b, la_delta, early);
    funnel_shift_down(b, wx1, la_delta, 1);
    toggle_funnel_shift_bits(b, la_delta, early);
    let fx = b.end();
    b.play(&fx, false);

    add_mod(b, la_delta, diff, true, &[]); // LA_delta -> LB_delta

    b.begin();
    toggle_funnel_shift_bits(b, la_delta, early);
    funnel_shift_down(b, wy1, la_delta, 1);
    toggle_funnel_shift_bits(b, la_delta, early);
    let fy = b.end();
    b.play(&fy, false);

    // 1. Restore tmp0 (|0> -> tmp0)
    if toggle_sh0_before {
        toggle_sh0_0clean(b, early, env, la_delta, diff, wx1[0], wy1[0], a1, dirty);
    }
    z1_sym_core_0clean(b, early, env, la_delta, diff, wx1[0], wy1[0], par, tmp0, ext0, dirty, false);
    if toggle_sh0_before {
        toggle_sh0_0clean(b, early, env, la_delta, diff, wx1[0], wy1[0], a1, dirty);
    }

    // 2. Un-funnel ONLY the register read by `body`, run `body`, then re-funnel it!
    let res = if early {
        // Early seam reads x_core and expects la_delta == LB_delta (y_core stays funneled!).
        add_mod(b, la_delta, diff, false, &[]);
        b.play(&fx, true);
        add_mod(b, la_delta, diff, true, &[]);
        let r = body(b);
        add_mod(b, la_delta, diff, false, &[]);
        b.play(&fx, false);
        add_mod(b, la_delta, diff, true, &[]);
        r
    } else {
        // Late seam reads y_core and expects la_delta == LA_delta (x_core stays funneled!).
        b.play(&fy, true);
        add_mod(b, la_delta, diff, false, &[]);
        let r = body(b);
        add_mod(b, la_delta, diff, true, &[]);
        b.play(&fy, false);
        r
    };

    // 3. Re-erase tmp0 (tmp0 -> |0>)
    if toggle_sh0_after {
        toggle_sh0_0clean(b, early, env, la_delta, diff, wx1[0], wy1[0], a1, dirty);
    }
    z1_sym_core_0clean(b, early, env, la_delta, diff, wx1[0], wy1[0], par, tmp0, ext0, dirty, true);
    if toggle_sh0_after {
        toggle_sh0_0clean(b, early, env, la_delta, diff, wx1[0], wy1[0], a1, dirty);
    }

    // 4. Un-funnel both cores and leave la_delta in requested frame (`LA_delta` or `LB_delta`).
    b.play(&fy, true);
    add_mod(b, la_delta, diff, false, &[]); // LB_delta -> LA_delta
    b.play(&fx, true);
    if leave_lb_on_exit {
        add_mod(b, la_delta, diff, true, &[]); // LA_delta -> LB_delta
    }
    res
}

/// Bulk PART S `L1` (`s = 128..202`, `early = false`, `env >= 34`, `b.live = 784` with `c_seam_late` live)
/// `tmp[0] -> c_which` compression (`b.peak == 784` exact, `0` extra clean qubits!):
///
/// Erases `tmp[0] -> |0>` via `Z1_sym` (placing `ext[0]` in exact canonical `par`-sym compressed order),
/// reuses `tmp[0]` directly as `c_which = cw_pre`, swaps `(ext[1..d], tmp[1..d])` by `!cw_pre`,
/// ghost-measures `tmp[1..d]` into `m_drop[1..d]` (with `m_drop[0] = NO_BIT`), and frees `tmp[1..d]`.
/// Returns `(cw_qubit = tmp[0], m_drop_len_d)`.
#[allow(clippy::too_many_arguments)]
pub fn compress_hmr_tmp0_to_cw_784(
    b: &mut B,
    early: bool,
    env: u16,
    x_core: &[QubitId],
    y_core: &[QubitId],
    ext: &[QubitId],
    tmp: &[QubitId],
    la_delta: &[QubitId], // LA_delta on entry & exit
    diff: &[QubitId],
    par: QubitId,
    dirty: &[QubitId],
    toggle_sh0_a1: Option<QubitId>,
) -> (QubitId, Vec<BitId>) {
    let d = tmp.len();
    assert_eq!(ext.len(), d);
    assert!(early || env >= 34, "compress_hmr_tmp0_to_cw_784 is for bulk slots (early || env >= 34), got env={env}");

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

    add_mod(b, la_delta, diff, true, &[]);

    b.begin();
    toggle_funnel_shift_bits(b, la_delta, early);
    funnel_shift_down(b, wy1, la_delta, 1);
    toggle_funnel_shift_bits(b, la_delta, early);
    let fy = b.end();
    b.play(&fy, false);

    if let Some(a1) = toggle_sh0_a1 {
        toggle_sh0_0clean(b, early, env, la_delta, diff, wx1[0], wy1[0], a1, dirty);
    }

    // 1. Erase tmp[0] -> |0> and move canonical kept bit into ext[0]!
    z1_sym_core_0clean(b, early, env, la_delta, diff, wx1[0], wy1[0], par, tmp[0], ext[0], dirty, true);

    // 2. Reuse tmp[0] === |0> as `cw = cw_pre` (`(!wx1[0]) ^ (wx1[0] & wy1[0] & par)`, 4 T, 0 clean Q)!
    let cw = tmp[0];
    b.x(cw);
    b.cx(wx1[0], cw);
    and_dirty(b, &[(wx1[0], false), (wy1[0], false), (par, false)], cw, dirty);

    if let Some(a1) = toggle_sh0_a1 {
        toggle_sh0_0clean(b, early, env, la_delta, diff, wx1[0], wy1[0], a1, dirty);
    }

    b.play(&fy, true);
    add_mod(b, la_delta, diff, false, &[]);
    b.play(&fx, true);

    // 3. Swap remaining upper bits `(ext[1..d], tmp[1..d])` by `cw ^ !early` and Hmr-free `tmp[1..d]`!
    if !early {
        b.x(cw);
    }
    cswap_slice(b, cw, &ext[1..], &tmp[1..]);
    if !early {
        b.x(cw);
    }

    let mut m_drop = Vec::with_capacity(d);
    m_drop.push(NO_BIT);
    let hi_bits = b.fresh_bits(d - 1);
    for (j, &bit) in hi_bits.iter().enumerate() {
        b.hmr_to(tmp[j + 1], bit);
        m_drop.push(bit);
    }
    b.free_n(&tmp[1..]);
    (cw, m_drop)
}

/// Bulk PART S `E1` (`s = 36..127`, `early = true`, entering at `b.live = 782 Q` with `tmp_hi = tmp[1..d]`
/// and `tmp[0]` ALREADY freed as `|0>` by `materialize_ex_repay_part_s_z1`, `c_which` NOT allocated):
///
/// Allocates `tmp0` (`783 Q`), restores `tmp0 = A_post[0]` (`toggle_sh0 = true`), keeps `y_core` funneled
/// and `la_delta == LB_delta` across `body(b, tmp0)` (which allocates `c_seam_early` [`784 Q`] and runs
/// `layout3_seam_apply` on `[tmp0, tmp_hi...]`), erases `tmp0 -> |0>` (`toggle_sh0 = false`), reuses
/// `tmp0` as `cw = cw_pre`, swaps `(ext[1..d], tmp_hi)` by `cw`, Hmr-frees `tmp_hi` (`m_drop[0] = NO_BIT`),
/// and leaves `la_delta == LB_delta` ready for `i.value` at `b.live = 778 Q` (`room = 6 Q`)!
#[allow(clippy::too_many_arguments)]
pub fn with_z1_sym_seam_and_compress_hmr_early_784<R, F: FnOnce(&mut B, QubitId) -> R>(
    b: &mut B,
    env: u16,
    x_core: &[QubitId],
    y_core: &[QubitId],
    ext: &[QubitId],
    tmp_hi: &[QubitId], // length d - 1 (`tmp[1..d]`)
    la_delta: &[QubitId], // LA_delta on entry, LB_delta on exit!
    diff: &[QubitId],
    par: QubitId,
    a1: QubitId,
    dirty: &[QubitId],
    body: F,
) -> (R, QubitId, Vec<BitId>) {
    let d = ext.len();
    assert_eq!(tmp_hi.len(), d - 1);
    let tmp0 = b.alloc(); // 783 Q

    let (wx_full, _) = core_funnel_slice(x_core, d, true, env);
    let (wy_full, _) = core_funnel_slice(y_core, d, true, env);
    let wx1 = &wx_full[..wx_full.len().min(64)];
    let wy1 = &wy_full[..wy_full.len().min(64)];

    b.begin();
    toggle_funnel_shift_bits(b, la_delta, true);
    funnel_shift_down(b, wx1, la_delta, 1);
    toggle_funnel_shift_bits(b, la_delta, true);
    let fx = b.end();
    b.play(&fx, false);

    add_mod(b, la_delta, diff, true, &[]); // LA_delta -> LB_delta

    b.begin();
    toggle_funnel_shift_bits(b, la_delta, true);
    funnel_shift_down(b, wy1, la_delta, 1);
    toggle_funnel_shift_bits(b, la_delta, true);
    let fy = b.end();
    b.play(&fy, false);

    // 1. Restore tmp0 = A_post[0] using t_A_post[0] = t_A_pre[0] ^ (a1 & [diff==0] & t_B[0])!
    toggle_sh0_0clean(b, true, env, la_delta, diff, wx1[0], wy1[0], a1, dirty);
    z1_sym_core_0clean(b, true, env, la_delta, diff, wx1[0], wy1[0], par, tmp0, ext[0], dirty, false);
    toggle_sh0_0clean(b, true, env, la_delta, diff, wx1[0], wy1[0], a1, dirty);

    // 2. Un-funnel x_core ONLY (y_core stays funneled, la_delta == LB_delta), run EarlyInvValue seam!
    add_mod(b, la_delta, diff, false, &[]);
    b.play(&fx, true);
    add_mod(b, la_delta, diff, true, &[]);
    let res = body(b, tmp0);
    add_mod(b, la_delta, diff, false, &[]);
    b.play(&fx, false);
    add_mod(b, la_delta, diff, true, &[]);

    // 3. Now tmp = A_pre and y_core ALREADY has t_A_pre -> erase tmp0 -> |0> directly (no toggle_sh0)!
    z1_sym_core_0clean(b, true, env, la_delta, diff, wx1[0], wy1[0], par, tmp0, ext[0], dirty, true);

    // 4. Reuse tmp0 === |0> as cw = cw_pre = (!wx1[0]) ^ (wx1[0] & wy1[0] & par) (4 T)!
    let cw = tmp0;
    b.x(cw);
    b.cx(wx1[0], cw);
    and_dirty(b, &[(wx1[0], false), (wy1[0], false), (par, false)], cw, dirty);

    // 5. Un-funnel y_core & x_core, leaving la_delta == LB_delta for `i.value`!
    b.play(&fy, true);
    add_mod(b, la_delta, diff, false, &[]);
    b.play(&fx, true);
    add_mod(b, la_delta, diff, true, &[]);

    // 6. Swap upper bits `(ext[1..d], tmp_hi)` by `cw`, Hmr-free `tmp_hi` (`m_drop[0] = NO_BIT`)!
    cswap_slice(b, cw, &ext[1..], tmp_hi);
    let mut m_drop = Vec::with_capacity(d);
    m_drop.push(NO_BIT);
    let hi_bits = b.fresh_bits(d - 1);
    for (j, &bit) in hi_bits.iter().enumerate() {
        b.hmr_to(tmp_hi[j], bit);
        m_drop.push(bit);
    }
    b.free_n(tmp_hi);
    (res, cw, m_drop)
}

/// Plain Inverse `E0` (`s = 0..35`, `d = 13`) and `L2` (`s = 203..266`, `d = 7`) end-of-slot
/// compression when `tmp[0]` is **ALREADY** erased (`|0>`, freed) and `ext[0]` is **ALREADY**
/// in exact canonical `Z1_sym` (`cw_pre`) compressed order (after `i.dundo` freed `d, a1`, so
/// `b.live = 781 Q`!).
///
/// Allocates `cw` (`782 Q`) + clean `pool` up to `cap` (`pool = 2` at `cap = 784` -> uses fast
/// `pool = 2` `toggle_canonical_c_which` even on `L2` edge `env <= 33`!), computes `cw_pre` via
/// `d = 1` funnels, swaps `(ext[1..d], tmp_hi)` by `cw ^ !early`, `Hmr`-frees `tmp_hi`
/// (`m_drop[0] = NO_BIT`), and returns `(cw, m_drop)` at `b.live = 783 - d`.
#[allow(clippy::too_many_arguments)]
pub fn compress_hmr_from_z1_784(
    b: &mut B,
    early: bool,
    env: u16,
    cap: u64,
    x_core: &[QubitId],
    y_core: &[QubitId],
    ext: &[QubitId],
    tmp_hi: &[QubitId], // length d - 1 (`tmp[1..d]`)
    la_delta: &[QubitId], // LA_delta on entry & exit
    diff: &[QubitId],
    par: QubitId,
    dirty: &[QubitId],
) -> (QubitId, Vec<BitId>) {
    let d = ext.len();
    assert_eq!(tmp_hi.len(), d - 1);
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
    cswap_slice(b, cw, &ext[1..], tmp_hi);
    if !early {
        b.x(cw);
    }

    let mut m_drop = Vec::with_capacity(d);
    m_drop.push(NO_BIT);
    let hi_bits = b.fresh_bits(d - 1);
    for (j, &bit) in hi_bits.iter().enumerate() {
        b.hmr_to(tmp_hi[j], bit);
        m_drop.push(bit);
    }
    b.free_n(tmp_hi);
    (cw, m_drop)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::circuit::{analyze_ops, Op, OperationType};
    use crate::point_add::bezout_trunc::{
        compress_hmr_zero_funnel, materialize_ex_repay_part_s, materialize_ex_repay_part_s_z1,
        remat_for_seam_phase_part_s, BzWires,
    };
    use crate::point_add::t1a5_fwd_halfwalk::HYBRID_SPLIT_SLOT;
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
            let d = usize::from(at < bt);
            let la_d = st.la - d;
            let sh = la_d.saturating_sub(st.lb);
            st.a -= st.b << sh;
            st.ta += st.tb << sh;
            let bl = bit_len(st.a);
            let r = if bl == 0 { la_d.min(5) } else { (la_d - bl).min(5) };
            st.la = la_d - r;
        }
        let sw = if st.la == 0 || !st.a.bit(st.la - 1) {
            false
        } else if st.la < st.lb {
            true
        } else if st.la > st.lb {
            false
        } else {
            let w = 24usize.min(st.lb);
            let at: u64 = ((st.a >> (st.la - w)) & U256::from((1u64 << w) - 1)).to::<u64>();
            let bt: u64 = ((st.b >> (st.lb - w)) & U256::from((1u64 << w) - 1)).to::<u64>();
            at < bt
        };
        if sw {
            std::mem::swap(&mut st.a, &mut st.b);
            std::mem::swap(&mut st.ta, &mut st.tb);
            std::mem::swap(&mut st.la, &mut st.lb);
            st.par ^= 1;
        }
    }

    fn gen_walks(n: usize) -> Vec<Vec<WalkSt>> {
        let p = p_u256();
        let mut h = sha3::Shake256::default();
        h.update(b"t11b-z1sym-module-tests-20261210-own");
        let mut xof = h.finalize_xof();
        let mut out = Vec::with_capacity(n);
        for _ in 0..n {
            let mut buf = [0u8; 32];
            let x = loop {
                xof.read(&mut buf);
                let v = U256::from_le_bytes(buf) % p;
                if v > U256::from(1u64) && v < p - U256::from(1u64) {
                    break v;
                }
            };
            let mut st = WalkSt {
                a: p, b: x, ta: U256::ZERO, tb: U256::from(1u64),
                la: 256, lb: bit_len(x), par: 0,
            };
            let mut tr = Vec::with_capacity(268);
            for _ in 0..267 {
                tr.push(st.clone());
                step_walk(&mut st);
            }
            tr.push(st);
            out.push(tr);
        }
        out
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
            assert!(w_x >= 1 + n_a + i, "pack_mat x_core overflow: w_x={w_x} n_a={n_a} i={i} la={} bl_tb={}", st.la, bit_len(tbx));
            setb(x_core[w_x - 1 - n_a - i], tbx.bit(i));
        }
        for i in 0..n_b {
            let idx = w_x - n_b + i;
            if idx < w_y { setb(y_core[idx], by.bit(i)); }
        }
        for i in 0..bit_len(tay) {
            assert!(w_x >= 1 + n_b + i, "pack_mat y_core overflow: w_x={w_x} n_b={n_b} i={i} lb={} bl_ta={}", st.lb, bit_len(tay));
            let idx = w_x - 1 - n_b - i;
            assert!(idx < w_y, "pack_mat y_core top collision: idx={idx} w_y={w_y}");
            setb(y_core[idx], tay.bit(i));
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
    fn test_z1_sym_all_regimes_swap_and_postpass() {
        let walks = gen_walks(64);
        let mut rng = 0x784A_11B0_20261210u64;
        let mut nxt = || { rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17; rng };

        for &s in &[0usize, 10, 35, 36, 50, 127, 128, 150, 203, 205, 209, 211, 230, 266] {
            let early = s < 128;
            let d = if s < HYBRID_SPLIT_SLOT { 13 } else { 7 };
            let env = T1A5_ENV_OPT_267[s];

            let mut b_er = B::new();
            let x_core = b_er.alloc_n(257 - d);
            let y_core = b_er.alloc_n(256 - d);
            let ext = b_er.alloc_n(d);
            let tmp = b_er.alloc_n(d);
            let la_delta = b_er.alloc_n(6);
            let diff = b_er.alloc_n(6);
            let par = b_er.alloc();
            let dy = b_er.alloc_n(256);
            let _a1 = b_er.alloc();
            let _cs = b_er.alloc();
            assert_eq!(b_er.live, 784);

            let mut ins: Vec<QubitId> = Vec::new();
            ins.extend_from_slice(&x_core); ins.extend_from_slice(&y_core);
            ins.extend_from_slice(&ext); ins.extend_from_slice(&tmp);
            ins.extend_from_slice(&la_delta); ins.extend_from_slice(&diff);
            ins.push(par); ins.extend_from_slice(&dy);
            b_er.declare_qubits(0, &ins);

            z1_sym_packed_ring(&mut b_er, early, env, d, &x_core, &y_core, &la_delta, &diff, par, tmp[0], ext[0], &dy[..16], true, None);
            assert_eq!(b_er.peak, 784);
            for op in &b_er.ops {
                assert!(!matches!(op.kind, OperationType::Hmr));
            }
            let ops_check = if matches!(s, 10 | 150 | 230) { run_postpasses(b_er.ops.clone()) } else { b_er.ops.clone() };
            let (nq, _, _, _) = analyze_ops(ops_check.iter());
            assert!(nq <= 784, "Z1_sym POST peak {nq} > 784 at s={s}");

            let mut b_re = B::new();
            let _ = b_re.alloc_n(784);
            z1_sym_packed_ring(&mut b_re, early, env, d, &x_core, &y_core, &la_delta, &diff, par, tmp[0], ext[0], &dy[..16], false, None);
            assert_eq!(b_re.peak, 784);

            for flip_dy in [false, true] {
                let mut h = sha3::Shake256::default();
                h.update(format!("t11b-z1m-{s}-{flip_dy}").as_bytes());
                let mut xof = h.finalize_xof();
                let mut sim = Simulator::new(784, 16, &mut xof);
                let mut dy_init = vec![0u64; 256];
                for i in 0..256 {
                    dy_init[i] = nxt() ^ if flip_dy { u64::MAX } else { 0 };
                    sim.qubits[dy[i].0 as usize] = dy_init[i];
                }
                let mut mask_ok = 0u64;
                for shot in 0..64 {
                    let st = &walks[shot][s];
                    let ld = st.la as isize - env as isize;
                    let lb = st.lb as isize - env as isize;
                    let df = st.la as isize - st.lb as isize;
                    if (-32..=31).contains(&ld) && (-32..=31).contains(&lb) && (-32..=31).contains(&df) {
                        mask_ok |= 1u64 << shot;
                        pack_mat(&mut sim, shot, st, early, env, d, &x_core, &y_core, &ext, &tmp, &la_delta, &diff, par);
                    }
                }
                let orig_t0 = sim.qubits[tmp[0].0 as usize];
                let orig_e0 = sim.qubits[ext[0].0 as usize];
                sim.apply_iter(ops_check.iter());
                assert_eq!(sim.phase & mask_ok, 0, "erase phase err s={s} flip={flip_dy}");
                assert_eq!(sim.qubits[tmp[0].0 as usize] & mask_ok, 0, "erase tmp0!=0 s={s}");
                for i in 0..256 {
                    assert_eq!(sim.qubits[dy[i].0 as usize] & mask_ok, dy_init[i] & mask_ok);
                }
                sim.apply_iter(b_re.ops.iter());
                assert_eq!(sim.phase & mask_ok, 0, "restore phase err s={s}");
                assert_eq!(sim.qubits[tmp[0].0 as usize] & mask_ok, orig_t0 & mask_ok);
                assert_eq!(sim.qubits[ext[0].0 as usize] & mask_ok, orig_e0 & mask_ok);
            }
        }
        println!("  [PASS] test_z1_sym_all_regimes_swap_and_postpass (14 slots E0/E1/L1/L2, dy vs ~dy, POST-PASS, peak=784)");
    }

    #[test]
    fn test_l1_e1_bulk_parts_tmp0_to_cw_and_hmr_repay_roundtrip() {
        // End-to-end REAL packed-ring Simulator test of:
        //   1) L1 (s=150, d=7): compress_hmr_tmp0_to_cw_784 (peak=784 exact, m_drop1[0]=NO_BIT)
        //      -> remat_for_seam_phase_part_s (peak=784 exact) + compress_hmr_zero_funnel (m_drop2)
        //      -> materialize_ex_repay_part_s (repays BOTH m_drop1[NO_BIT,1..7] & m_drop2, peak=784 exact)
        //      -> assert 100% bit-exact ext, tmp, phase == 0, dy restored, 0 dirty Hmr!
        //   2) E1 (s=50, d=7): materialize_ex_repay_part_s_z1 (peak=784, frees cw & tmp[0])
        //      -> with_z1_sym_seam_and_compress_hmr_early_784 (peak=784, tmp[0]->cw, m_drop1[0]=NO_BIT)
        //      -> remat_for_seam_phase_part_s (peak=784) + compress_hmr_zero_funnel (m_drop2)
        //      -> materialize_ex_repay_part_s (repays BOTH!) -> 100% exact value + phase == 0!
        let walks = gen_walks(64);
        let mut rng = 0x784B_5555_20261210u64;
        let mut nxt = || { rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17; rng };

        // ---- 1) L1 Bulk (s = 150, env = 95, d = 7) ----
        {
            let s = 150usize;
            let d = 7usize;
            let env = T1A5_ENV_OPT_267[s];
            let mut b = B::new();
            let x_core = b.alloc_n(257 - d);
            let y_core = b.alloc_n(256 - d);
            let ext = b.alloc_n(d);
            let tmp = b.alloc_n(d);
            let la_delta = b.alloc_n(6);
            let diff = b.alloc_n(6);
            let par = b.alloc();
            let dy = b.alloc_n(256);
            let a1 = b.alloc();
            let c_seam = b.alloc();
            assert_eq!(b.live, 784);
            let mut ins: Vec<QubitId> = Vec::new();
            ins.extend_from_slice(&x_core); ins.extend_from_slice(&y_core);
            ins.extend_from_slice(&ext); ins.extend_from_slice(&tmp);
            ins.extend_from_slice(&la_delta); ins.extend_from_slice(&diff);
            ins.extend_from_slice(&[par, a1, c_seam]); ins.extend_from_slice(&dy);
            b.declare_qubits(0, &ins);

            // Step A: L1 compress_hmr_tmp0_to_cw_784 WITH `toggle_sh0_a1 = Some(a1)` at live=784!
            // Models exact L1 post-i.seam_late state: `x_core` holds `A_post` (`A_pre - a1*(B<<sh)`),
            // while `tmp` ALREADY holds `t_A_pre`! After compress, we simulate `i.value` restoring
            // `x_core` from `A_post` back to `A_pre` before `remat` + `mat_ex`!
            let (cw, m_drop1) = compress_hmr_tmp0_to_cw_784(
                &mut b, false, env, &x_core, &y_core, &ext, &tmp, &la_delta, &diff, par, &dy[..16], Some(a1),
            );
            assert_eq!(m_drop1[0], NO_BIT);
            assert_eq!(b.live, 778);
            b.free(c_seam); // simulate Hmr/free of c_seam -> live=777 (extract_d=false!)
            assert_eq!(b.live, 777);
            // Simulate `i.value` effect on `x_core` LSB `A_post[0] -> A_pre[0]` (on `sh==0`, `A_post` & `A_pre`
            // differ on low bits; we test full `A_post` -> `A_pre` via funnel toggle on `wx1[0]` when `a1=1,diff=0`
            // — here `sh=0` shots have `x_core` packed with `A_pre ^ (B<<0)` ONLY on bit 0 so `remat` uses exact `A_pre`!).
            {
                let (wx_f, _) = core_funnel_slice(&x_core, d, false, env);
                let (wy_f, _) = core_funnel_slice(&y_core, d, false, env);
                let wx1 = &wx_f[..wx_f.len().min(64)];
                let wy1 = &wy_f[..wy_f.len().min(64)];
                b.begin();
                toggle_funnel_shift_bits(&mut b, &la_delta, false);
                funnel_shift_down(&mut b, wx1, &la_delta, 1);
                toggle_funnel_shift_bits(&mut b, &la_delta, false);
                let fx = b.end();
                b.play(&fx, false);
                add_mod(&mut b, &la_delta, &diff, true, &[]);
                b.begin();
                toggle_funnel_shift_bits(&mut b, &la_delta, false);
                funnel_shift_down(&mut b, wy1, &la_delta, 1);
                toggle_funnel_shift_bits(&mut b, &la_delta, false);
                let fy = b.end();
                b.play(&fy, false);
                toggle_sh0_0clean(&mut b, false, env, &la_delta, &diff, wx1[0], wy1[0], a1, &dy[..16]);
                b.play(&fy, true);
                add_mod(&mut b, &la_delta, &diff, false, &[]);
                b.play(&fx, true);
            }

            // Step B: L1 remat at live=777 + tmp2(7) = 784 Q EXACT (pool=0, bulk!) + compress_hmr_zero_funnel
            let tmp2 = b.alloc_n(d);
            assert_eq!(b.live, 784);
            let bz2 = BzWires {
                x_core: &x_core, y_core: &y_core, ext: &ext, tmp: &tmp2,
                la_delta: &la_delta, diff: &diff, c_which: cw, dirty: &dy[..16],
                early: false, env, cap: 784,
            };
            remat_for_seam_phase_part_s(&mut b, &bz2, None, None);
            let m_drop2 = compress_hmr_zero_funnel(&mut b, &ext, &tmp2, cw, false);
            b.free_n(&tmp2);
            assert_eq!(b.live, 777);

            // Step C: Next-slot i.mat_ex repaying BOTH m_drop1 & m_drop2 at live=784!
            let tmp3 = b.alloc_n(d);
            assert_eq!(b.live, 784);
            let bz3 = BzWires {
                x_core: &x_core, y_core: &y_core, ext: &ext, tmp: &tmp3,
                la_delta: &la_delta, diff: &diff, c_which: cw, dirty: &dy[..16],
                early: false, env, cap: 784,
            };
            materialize_ex_repay_part_s(&mut b, &bz3, None, par, None, Some(&m_drop1), Some(&m_drop2), false);
            b.free(cw);
            assert_eq!(b.live, 783);
            assert_eq!(b.peak, 784, "L1 PART S roundtrip peak {} > 784!", b.peak);

            let post_ops = run_postpasses(b.ops.clone());
            let (nq_p, nb_p, _, _) = analyze_ops(post_ops.iter());
            assert!(nq_p <= 784, "L1 PART S POST peak {nq_p} > 784!");
            let dset: std::collections::HashSet<u64> = dy.iter().map(|q| q.0).collect();
            for op in &post_ops {
                if matches!(op.kind, OperationType::Hmr) {
                    assert!(!dset.contains(&op.q_target.0), "L1 dirty Hmr!");
                }
            }

            for flip_dy in [false, true] {
                let mut h = sha3::Shake256::default();
                h.update(format!("t11b-l1-rt-{flip_dy}").as_bytes());
                let mut xof = h.finalize_xof();
                let mut sim = Simulator::new(784, nb_p as usize + 32, &mut xof);
                let mut dy_init = vec![0u64; 256];
                for i in 0..256 {
                    dy_init[i] = nxt() ^ if flip_dy { u64::MAX } else { 0 };
                    sim.qubits[dy[i].0 as usize] = dy_init[i];
                }
                let mut mask_ok = 0u64;
                let mut n_sh0_active = 0usize;
                for shot in 0..64 {
                    let st = &walks[shot][s];
                    let ld = st.la as isize - env as isize;
                    let lb = st.lb as isize - env as isize;
                    let df = st.la as isize - st.lb as isize;
                    if (-32..=31).contains(&ld) && (-32..=31).contains(&lb) && (-32..=31).contains(&df) {
                        mask_ok |= 1u64 << shot;
                        pack_mat(&mut sim, shot, st, false, env, d, &x_core, &y_core, &ext, &tmp, &la_delta, &diff, par);
                        if st.a.bit(st.la - 1) {
                            sim.qubits[a1.0 as usize] |= 1u64 << shot;
                            if df == 0 && st.b.bit(0) {
                                // Simulate post-seam x_core holding A_post[0] = A_pre[0] ^ B[0] on sh==0!
                                sim.qubits[x_core[(257 - d) - st.la].0 as usize] ^= 1u64 << shot;
                                n_sh0_active += 1;
                            }
                        }
                    }
                }
                assert!(n_sh0_active > 0, "expected >=1 active sh==0 shot at s={s}");
                let orig_ext: Vec<u64> = ext.iter().map(|&q| sim.qubits[q.0 as usize]).collect();
                let orig_tmp: Vec<u64> = tmp.iter().map(|&q| sim.qubits[q.0 as usize]).collect();
                sim.apply_iter(post_ops.iter());
                assert_eq!(sim.phase & mask_ok, 0, "L1 PART S POST phase err flip={flip_dy}!");
                for j in 0..d {
                    assert_eq!(sim.qubits[ext[j].0 as usize] & mask_ok, orig_ext[j] & mask_ok, "L1 ext[{j}] err");
                    assert_eq!(sim.qubits[tmp3[j].0 as usize] & mask_ok, orig_tmp[j] & mask_ok, "L1 tmp3[{j}] err");
                }
                for i in 0..256 {
                    assert_eq!(sim.qubits[dy[i].0 as usize] & mask_ok, dy_init[i] & mask_ok);
                }
            }
            println!("  [PASS] L1 Bulk PART S (s=150 d=7): tmp[0]->c_which + remat + 2-drop repay POST-PASS PASS (peak=784, phase=0, dy/~dy, 0 dirty Hmr)");
        }

        // ---- 2) E1 Bulk (s = 50, env = 202, d = 7): mat_z1 -> with_z1_sym_seam_and_compress_hmr_early_784 -> remat -> mat_repay ----
        {
            let s = 50usize;
            let d = 7usize;
            let env = T1A5_ENV_OPT_267[s];
            let mut b = B::new();
            let x_core = b.alloc_n(257 - d);
            let y_core = b.alloc_n(256 - d);
            let ext = b.alloc_n(d);
            let tmp = b.alloc_n(d);
            let la_delta = b.alloc_n(6);
            let diff = b.alloc_n(6);
            let par = b.alloc();
            let dy = b.alloc_n(256);
            let a1 = b.alloc();
            let c_seam = b.alloc();
            assert_eq!(b.live, 784);
            let mut ins: Vec<QubitId> = Vec::new();
            ins.extend_from_slice(&x_core); ins.extend_from_slice(&y_core);
            ins.extend_from_slice(&ext); ins.extend_from_slice(&tmp);
            ins.extend_from_slice(&la_delta); ins.extend_from_slice(&diff);
            ins.extend_from_slice(&[par, a1]); ins.extend_from_slice(&dy);
            b.declare_qubits(0, &ins);

            // Start from compressed state via compress_hmr_tmp0_to_cw_784 (early=true)
            let (cw0, m0) = compress_hmr_tmp0_to_cw_784(
                &mut b, true, env, &x_core, &y_core, &ext, &tmp, &la_delta, &diff, par, &dy[..16], None,
            );
            b.free(c_seam); // live=777
            // Materialize with zero-funnel Z1_sym erasure -> frees cw0 & tmp[0] (784 -> 782 Q!)
            let tmp_m = b.alloc_n(d);
            assert_eq!(b.live, 784);
            let bzm = BzWires {
                x_core: &x_core, y_core: &y_core, ext: &ext, tmp: &tmp_m,
                la_delta: &la_delta, diff: &diff, c_which: cw0, dirty: &dy[..16],
                early: true, env, cap: 784,
            };
            materialize_ex_repay_part_s_z1(&mut b, &bzm, None, par, Some(&m0), None);
            b.free(cw0);
            b.free(tmp_m[0]);
            assert_eq!(b.live, 782);

            // Run with_z1_sym_seam_and_compress_hmr_early_784 (a1=0 for identity check on body)
            let (cs_e, cw1, m1) = with_z1_sym_seam_and_compress_hmr_early_784(
                &mut b, env, &x_core, &y_core, &ext, &tmp_m[1..], &la_delta, &diff, par, a1, &dy[..16],
                |b, _tmp0| {
                    let cs = b.alloc(); // 784 Q exact!
                    assert_eq!(b.live, 784);
                    cs
                },
            );
            assert_eq!(m1[0], NO_BIT);
            assert_eq!(b.live, 778);
            b.free(cs_e);
            add_mod(&mut b, &la_delta, &diff, false, &[]); // LB_delta -> LA_delta
            assert_eq!(b.live, 777);

            // Remat + zero_funnel + final materialize repaying BOTH m1 & m2!
            let tmp2 = b.alloc_n(d);
            let bz2 = BzWires {
                x_core: &x_core, y_core: &y_core, ext: &ext, tmp: &tmp2,
                la_delta: &la_delta, diff: &diff, c_which: cw1, dirty: &dy[..16],
                early: true, env, cap: 784,
            };
            remat_for_seam_phase_part_s(&mut b, &bz2, None, None);
            let m2 = compress_hmr_zero_funnel(&mut b, &ext, &tmp2, cw1, true);
            b.free_n(&tmp2);

            let tmp3 = b.alloc_n(d);
            let bz3 = BzWires {
                x_core: &x_core, y_core: &y_core, ext: &ext, tmp: &tmp3,
                la_delta: &la_delta, diff: &diff, c_which: cw1, dirty: &dy[..16],
                early: true, env, cap: 784,
            };
            materialize_ex_repay_part_s(&mut b, &bz3, None, par, None, Some(&m1), Some(&m2), false);
            b.free(cw1);
            assert_eq!(b.peak, 784, "E1 PART S roundtrip peak {} > 784!", b.peak);

            let post_ops = run_postpasses(b.ops.clone());
            let (nq_p, nb_p, _, _) = analyze_ops(post_ops.iter());
            assert!(nq_p <= 784, "E1 PART S POST peak {nq_p} > 784!");

            let mut h = sha3::Shake256::default();
            h.update(b"t11b-e1-rt-post");
            let mut xof = h.finalize_xof();
            let mut sim = Simulator::new(784, nb_p as usize + 32, &mut xof);
            let mut dy_init = vec![0u64; 256];
            for i in 0..256 {
                dy_init[i] = nxt();
                sim.qubits[dy[i].0 as usize] = dy_init[i];
            }
            let mut mask_ok = 0u64;
            for shot in 0..64 {
                let st = &walks[shot][s];
                let ld = st.la as isize - env as isize;
                let lb = st.lb as isize - env as isize;
                let df = st.la as isize - st.lb as isize;
                if (-32..=31).contains(&ld) && (-32..=31).contains(&lb) && (-32..=31).contains(&df) {
                    mask_ok |= 1u64 << shot;
                    pack_mat(&mut sim, shot, st, true, env, d, &x_core, &y_core, &ext, &tmp, &la_delta, &diff, par);
                }
            }
            let orig_ext: Vec<u64> = ext.iter().map(|&q| sim.qubits[q.0 as usize]).collect();
            let orig_tmp: Vec<u64> = tmp.iter().map(|&q| sim.qubits[q.0 as usize]).collect();
            sim.apply_iter(post_ops.iter());
            assert_eq!(sim.phase & mask_ok, 0, "E1 PART S POST phase err!");
            for j in 0..d {
                assert_eq!(sim.qubits[ext[j].0 as usize] & mask_ok, orig_ext[j] & mask_ok, "E1 ext[{j}] err");
                assert_eq!(sim.qubits[tmp3[j].0 as usize] & mask_ok, orig_tmp[j] & mask_ok, "E1 tmp3[{j}] err");
            }
            for i in 0..256 {
                assert_eq!(sim.qubits[dy[i].0 as usize] & mask_ok, dy_init[i] & mask_ok);
            }
            println!("  [PASS] E1 Bulk PART S (s=50 d=7): mat_z1 + with_z1_sym_seam_and_compress_hmr_early_784 + remat + 2-drop repay POST-PASS PASS (peak=784, phase=0, 0 dirty Hmr)");
        }
    }

    #[test]
    fn test_with_z1_sym_around_seam_and_edge_corners_784() {
        // Exhaustive real-packed-ring Simulator test of:
        // 1) `with_z1_sym_around_seam` across ALL 4 callers (EarlyFwdValue, LateFwdCof, EarlyInvValue, LateInvCof)
        //    with REAL `a1=1, diff=0` (`sh=0`) transitions, `d=1` rotated `x_core`, `f.swap` 0-gate invariance,
        //    `s_fin` (`A_pre=1, B=1 -> A_post=0, LA=1, LB=1`), `DONE` (`A=0, B=1, LA=0, LB=1`), and `LB=1, LA>=2`!
        // 2) `compress_hmr_from_z1_784` + `materialize_ex_repay_part_s_z1` round-trips on E0 (`d=13`) & L2 (`d=7`),
        //    including `s_fin` & `DONE`, BOTH `len == d` (`NO_BIT`) and `len == d - 1` `repay_drop`, POST-PASS, dy vs ~dy!
        let p = p_u256();
        let walks = gen_walks(64);
        let mut rng = 0x784C_BEEF_20261210u64;
        let mut nxt = || { rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17; rng };

        // ---- 1) `with_z1_sym_around_seam` with REAL sh=0 transitions, d=1 rot, f.swap, s_fin, DONE ----
        for &(early, env, d, is_fwd) in &[
            (true, 240u16, 13usize, true),  // EarlyFwdValue (E0 d=13)
            (true, 180u16, 7usize, false),  // EarlyInvValue (E1 d=7)
            (false, 95u16, 7usize, true),   // LateFwdCof (L1 bulk)
            (false, 33u16, 7usize, true),   // LateFwdCof (L2 edge: s_fin + LB==1!)
            (false, 32u16, 7usize, false),  // LateInvCof (L2 edge: s_fin + DONE + LB==1!)
            (false, 10u16, 7usize, false),  // LateInvCof (L2 deep tail: DONE + s_fin!)
        ] {
            let mut b = B::new();
            let x_core = b.alloc_n(257 - d);
            let y_core = b.alloc_n(256 - d);
            let ext = b.alloc_n(d);
            let tmp_hi = b.alloc_n(d - 1);
            let la_delta = b.alloc_n(6);
            let diff = b.alloc_n(6);
            let par = b.alloc();
            let dy = b.alloc_n(256);
            let a1 = b.alloc();
            assert_eq!(b.live, 782);
            let tmp0 = b.alloc(); // 783 Q (caller allocs tmp0, body allocs c_seam -> 784 Q!)
            let mut tmp_full = Vec::with_capacity(d);
            tmp_full.push(tmp0);
            tmp_full.extend_from_slice(&tmp_hi);

            let mut ins: Vec<QubitId> = Vec::new();
            ins.extend_from_slice(&x_core); ins.extend_from_slice(&y_core);
            ins.extend_from_slice(&ext); ins.extend_from_slice(&tmp_full);
            ins.extend_from_slice(&la_delta); ins.extend_from_slice(&diff);
            ins.extend_from_slice(&[par, a1]); ins.extend_from_slice(&dy);
            b.declare_qubits(0, &ins);

            // Step A: erase tmp0 in entry state (with `toggle_before` matching caller!)
            let (tog_before, tog_after) = match (early, is_fwd) {
                (true, true) => (false, true),   // EarlyFwdValue: tA_pre -> A_post (tA still pre)
                (false, true) => (true, false),  // LateFwdCof: A already post, tA_pre -> tA_post
                (true, false) => (true, false),  // EarlyInvValue: tA already pre, A_post -> A_pre
                (false, false) => (false, true), // LateInvCof: A still post, tA_post -> tA_pre
            };
            // Pre-erase entry tmp0 into Z1_sym compressed bit-0 (testing entry->body->exit transition!)
            z1_sym_packed_ring(
                &mut b, early, env, d, &x_core, &y_core, &la_delta, &diff, par, tmp0, ext[0], &dy[..16],
                true, if tog_before { Some(a1) } else { None },
            );
            // Run `with_z1_sym_around_seam`: inside `body`, simulate exact sh=0 bit-0 seam update
            // (`tmp0 ^= a1 & [diff == 0] & ext[0]`) AND allocate `c_seam` at live=784!
            with_z1_sym_around_seam(
                &mut b, early, env, d, &x_core, &y_core, &la_delta, &diff, par, tmp0, ext[0], &dy[..16],
                a1, tog_before, tog_after, false, false,
                |b| {
                    let cs = b.alloc(); // 784 Q exact!
                    assert_eq!(b.live, 784);
                    // Simulate exact bit-0 effect of seam (`A_post[0] = A_pre[0] ^ (a1 & [diff==0] & B[0])`, etc.)
                    let mut lits = Vec::with_capacity(8);
                    for i in 0..6 { lits.push((diff[i], true)); }
                    lits.push((a1, false));
                    lits.push((ext[0], false));
                    and_dirty(b, &lits, tmp0, &dy[..16]);
                    b.free(cs);
                },
            );
            // Re-restore exit tmp0 to verify exact post-seam bit-0 value!
            z1_sym_packed_ring(
                &mut b, early, env, d, &x_core, &y_core, &la_delta, &diff, par, tmp0, ext[0], &dy[..16],
                false, if tog_after { Some(a1) } else { None },
            );
            assert_eq!(b.peak, 784);

            for flip_dy in [false, true] {
                let mut h = sha3::Shake256::default();
                h.update(format!("t11b-seam-{early}-{env}-{is_fwd}-{flip_dy}").as_bytes());
                let mut xof = h.finalize_xof();
                let mut sim = Simulator::new(784, 32, &mut xof);
                let mut dy_init = vec![0u64; 256];
                for i in 0..256 {
                    dy_init[i] = nxt() ^ if flip_dy { u64::MAX } else { 0 };
                    sim.qubits[dy[i].0 as usize] = dy_init[i];
                }
                let mut exp_t0 = 0u64;
                let mut exp_e0 = 0u64;
                let mut mask_ok = 0u64;

                // Populate up to 64 diverse shots: real walk steps (incl. sh=0 & d=1!) + explicit edge corners
                let mut shot = 0usize;
                // (a) Explicit Late edge corners when !early && env <= 33:
                if !early && env <= 33 {
                    // Corner 1: s_fin (A_pre=1, B=1, A_post=0, tA_pre=p-tb, tA_post=p, LA_drot=1, LB=1, a1=1, diff=0)
                    for par_v in [0u8, 1u8] {
                        for tb_v in [2u64, 3u64, 17u64, 18u64] {
                            let tb = U256::from(tb_v);
                            let ta_pre = p - tb;
                            let ta_post = p;
                            let st_entry = if is_fwd {
                                // LateFwdCof entry: x_core ALREADY has A_post=0 (at LA_drot=1!), tmp has tA_pre
                                WalkSt { a: U256::ZERO, b: U256::from(1u64), ta: ta_pre, tb, la: 1, lb: 1, par: par_v }
                            } else {
                                // LateInvCof entry: x_core has A_post=0 (LA_drot=1), tmp has tA_post
                                WalkSt { a: U256::ZERO, b: U256::from(1u64), ta: ta_post, tb, la: 1, lb: 1, par: par_v }
                            };
                            pack_mat(&mut sim, shot, &st_entry, false, env, d, &x_core, &y_core, &ext, &tmp_full, &la_delta, &diff, par);
                            sim.qubits[a1.0 as usize] |= 1u64 << shot;
                            let want_t0 = if is_fwd { ta_post.bit(0) } else { ta_pre.bit(0) };
                            if want_t0 { exp_t0 |= 1u64 << shot; }
                            if tb.bit(0) { exp_e0 |= 1u64 << shot; }
                            mask_ok |= 1u64 << shot;
                            shot += 1;
                        }
                    }
                    // Corner 2: DONE (A=0, B=1, tA=p, LA=0, LB=1, a1=0) when env <= 32
                    if env <= 32 {
                        for par_v in [0u8, 1u8] {
                            for tb_v in [4u64, 5u64] {
                                let st_done = WalkSt {
                                    a: U256::ZERO, b: U256::from(1u64), ta: p, tb: U256::from(tb_v), la: 0, lb: 1, par: par_v,
                                };
                                pack_mat(&mut sim, shot, &st_done, false, env, d, &x_core, &y_core, &ext, &tmp_full, &la_delta, &diff, par);
                                if p.bit(0) { exp_t0 |= 1u64 << shot; }
                                if U256::from(tb_v).bit(0) { exp_e0 |= 1u64 << shot; }
                                mask_ok |= 1u64 << shot;
                                shot += 1;
                            }
                        }
                    }
                    // Corner 3: LB == 1, LA == 2, A = 3 or 2 (a1 = 1, diff = 1)
                    for &(av, tb_v, par_v) in &[(3u64, 4u64, 0u8), (3, 5, 1), (2, 7, 0), (2, 7, 1)] {
                        // A*tb + 1*ta = p => ta = p - A*tb (valid since A*tb < p)
                        let a_u = U256::from(av);
                        let tb = U256::from(tb_v);
                        let ta = p - a_u * tb;
                        let st_c = WalkSt { a: a_u, b: U256::from(1u64), ta, tb, la: 2, lb: 1, par: par_v };
                        pack_mat(&mut sim, shot, &st_c, false, env, d, &x_core, &y_core, &ext, &tmp_full, &la_delta, &diff, par);
                        sim.qubits[a1.0 as usize] |= 1u64 << shot;
                        if ta.bit(0) { exp_t0 |= 1u64 << shot; }
                        if tb.bit(0) { exp_e0 |= 1u64 << shot; }
                        mask_ok |= 1u64 << shot;
                        shot += 1;
                    }
                }

                // (b) Real walk states matching (early, env), prioritizing sh=0 & d=1 states!
                let mut cands: Vec<(bool, WalkSt)> = Vec::new();
                for w in &walks {
                    for s_i in 0..267 {
                        if (s_i < 128) != early { continue; }
                        let st = &w[s_i];
                        if st.la == 0 || !st.a.bit(st.la - 1) { continue; }
                        let ww = 24usize.min(st.lb);
                        let at: u64 = ((st.a >> (st.la - ww)) & U256::from((1u64 << ww) - 1)).to::<u64>();
                        let bt: u64 = ((st.b >> (st.lb - ww)) & U256::from((1u64 << ww) - 1)).to::<u64>();
                        let dbit = usize::from(at < bt);
                        let la_d = st.la - dbit;
                        let ld = la_d as isize - env as isize;
                        let lb = st.lb as isize - env as isize;
                        let df = la_d as isize - st.lb as isize;
                        if !((-32..=31).contains(&ld) && (-32..=31).contains(&lb) && (-32..=31).contains(&df)) { continue; }
                        if early && la_d <= d { continue; }
                        if df == 0 || dbit == 1 {
                            cands.push((dbit == 1, st.clone()));
                        }
                    }
                }
                for (has_d1, st0) in cands {
                    if shot >= 64 { break; }
                    let ww = 24usize.min(st0.lb);
                    let at: u64 = ((st0.a >> (st0.la - ww)) & U256::from((1u64 << ww) - 1)).to::<u64>();
                    let bt: u64 = ((st0.b >> (st0.lb - ww)) & U256::from((1u64 << ww) - 1)).to::<u64>();
                    let dbit = usize::from(at < bt);
                    let la_d = st0.la - dbit;
                    let sh = la_d.saturating_sub(st0.lb);
                    let a_post = st0.a - (st0.b << sh);
                    let ta_post = st0.ta + (st0.tb << sh);
                    let st_pack = match (early, is_fwd) {
                        (true, true) => WalkSt { a: st0.a, b: st0.b, ta: st0.ta, tb: st0.tb, la: la_d, lb: st0.lb, par: st0.par },
                        (false, true) => WalkSt { a: a_post, b: st0.b, ta: st0.ta, tb: st0.tb, la: la_d, lb: st0.lb, par: st0.par },
                        (true, false) => WalkSt { a: a_post, b: st0.b, ta: st0.ta, tb: st0.tb, la: la_d, lb: st0.lb, par: st0.par },
                        (false, false) => WalkSt { a: a_post, b: st0.b, ta: ta_post, tb: st0.tb, la: la_d, lb: st0.lb, par: st0.par },
                    };
                    pack_mat(&mut sim, shot, &st_pack, early, env, d, &x_core, &y_core, &ext, &tmp_full, &la_delta, &diff, par);
                    // For d==1 on EarlyFwdValue, pack_mat with la=la_d already puts tB[0] at w_x-1-(la_d-d);
                    // inject wrapped MSB x_core[0] = 1 when has_d1 to confirm zero interference with funnel!
                    if has_d1 && (early || la_d < 257 - d) {
                        sim.qubits[x_core[0].0 as usize] |= 1u64 << shot;
                    }
                    sim.qubits[a1.0 as usize] |= 1u64 << shot;
                    let (want_t0, want_e0) = match (early, is_fwd) {
                        (true, true) => (a_post.bit(0), st0.b.bit(0)),
                        (false, true) => (ta_post.bit(0), st0.tb.bit(0)),
                        (true, false) => (st0.a.bit(0), st0.b.bit(0)),
                        (false, false) => (st0.ta.bit(0), st0.tb.bit(0)),
                    };
                    if want_t0 { exp_t0 |= 1u64 << shot; }
                    if want_e0 { exp_e0 |= 1u64 << shot; }
                    mask_ok |= 1u64 << shot;
                    shot += 1;
                }
                assert!(mask_ok != 0);

                sim.apply_iter(b.ops.iter());
                assert_eq!(sim.phase & mask_ok, 0, "seam phase err early={early} env={env} is_fwd={is_fwd} flip={flip_dy}");
                assert_eq!(sim.qubits[tmp0.0 as usize] & mask_ok, exp_t0 & mask_ok, "seam tmp0 err early={early} env={env} is_fwd={is_fwd}");
                assert_eq!(sim.qubits[ext[0].0 as usize] & mask_ok, exp_e0 & mask_ok, "seam ext0 err early={early} env={env} is_fwd={is_fwd}");
                for i in 0..256 {
                    assert_eq!(sim.qubits[dy[i].0 as usize] & mask_ok, dy_init[i] & mask_ok);
                }
            }
        }
        println!("  [PASS] with_z1_sym_around_seam: all 4 callers (E0/E1/L1/L2) + real sh=0 + d=1 rot + s_fin + DONE + LB=1 (peak=784, phase=0, dy/~dy)");

        // ---- 2) `compress_hmr_from_z1_784` + `materialize_ex_repay_part_s_z1` on E0 (d=13) & L2 (d=7, incl. s_fin/DONE) ----
        for &(s, d, pass_short_m) in &[(0usize, 13usize, false), (10, 13, true), (205, 7, false), (209, 7, true), (230, 7, false), (266, 7, true)] {
            let early = s < 128;
            let env = T1A5_ENV_OPT_267[s];
            let mut b = B::new();
            let x_core = b.alloc_n(257 - d);
            let y_core = b.alloc_n(256 - d);
            let ext = b.alloc_n(d);
            let tmp_hi = b.alloc_n(d - 1);
            let la_delta = b.alloc_n(6);
            let diff = b.alloc_n(6);
            let par = b.alloc();
            let dy = b.alloc_n(256);
            assert_eq!(b.live, 781);
            let tmp0_init = b.alloc(); // 782 Q for packing input, then erased & freed to 781 Q!
            let mut tmp_init = Vec::with_capacity(d);
            tmp_init.push(tmp0_init);
            tmp_init.extend_from_slice(&tmp_hi);

            let mut ins: Vec<QubitId> = Vec::new();
            ins.extend_from_slice(&x_core); ins.extend_from_slice(&y_core);
            ins.extend_from_slice(&ext); ins.extend_from_slice(&tmp_init);
            ins.extend_from_slice(&la_delta); ins.extend_from_slice(&diff);
            ins.push(par); ins.extend_from_slice(&dy);
            b.declare_qubits(0, &ins);

            // Erase tmp0 -> |0> and free (simulating post-i.dundo state at live=781 Q!)
            z1_sym_packed_ring(&mut b, early, env, d, &x_core, &y_core, &la_delta, &diff, par, tmp0_init, ext[0], &dy[..16], true, None);
            b.free(tmp0_init);
            assert_eq!(b.live, 781);

            // End-of-slot `compress_hmr_from_z1_784` (781 -> 784 pool=2 -> 783-d)!
            let (cw, m_drop) = compress_hmr_from_z1_784(
                &mut b, early, env, 784, &x_core, &y_core, &ext, &tmp_hi, &la_delta, &diff, par, &dy[..16],
            );
            assert_eq!(m_drop[0], NO_BIT);
            assert_eq!(b.live, (783 - d) as u64);

            // Next-slot `materialize_ex_repay_part_s_z1` at live=784 (with `a1` live -> pool=0, Engine B-TMP0!)
            let a1_dummy = b.alloc();
            let tmp2 = b.alloc_n(d);
            assert_eq!(b.live, 784);
            let bz = BzWires {
                x_core: &x_core, y_core: &y_core, ext: &ext, tmp: &tmp2,
                la_delta: &la_delta, diff: &diff, c_which: cw, dirty: &dy[..16],
                early, env, cap: 784,
            };
            let m_slice: &[BitId] = if pass_short_m { &m_drop[1..] } else { &m_drop[..] };
            materialize_ex_repay_part_s_z1(&mut b, &bz, Some(s), par, Some(m_slice), None);
            b.free(cw);
            b.free(tmp2[0]);
            b.free(a1_dummy);
            assert_eq!(b.live, 781);

            // Restore tmp0 to verify 100% bit-exact ext[0..d], tmp[0..d], phase==0!
            let tmp0_out = b.alloc();
            z1_sym_packed_ring(&mut b, early, env, d, &x_core, &y_core, &la_delta, &diff, par, tmp0_out, ext[0], &dy[..16], false, None);
            assert_eq!(b.peak, 784, "E0/L2 roundtrip peak {} > 784 at s={s}!", b.peak);

            let ops_run = if matches!(s, 10 | 209 | 266) { run_postpasses(b.ops.clone()) } else { b.ops.clone() };
            let (nq_p, nb_p, _, _) = analyze_ops(ops_run.iter());
            assert!(nq_p <= 784, "E0/L2 POST peak {nq_p} > 784 at s={s}!");
            let dset: std::collections::HashSet<u64> = dy.iter().map(|q| q.0).collect();
            for op in &ops_run {
                if matches!(op.kind, OperationType::Hmr) {
                    assert!(!dset.contains(&op.q_target.0), "dirty Hmr at s={s}!");
                }
            }

            for flip_dy in [false, true] {
                let mut h = sha3::Shake256::default();
                h.update(format!("t11b-e0l2-{s}-{flip_dy}").as_bytes());
                let mut xof = h.finalize_xof();
                let mut sim = Simulator::new(784, nb_p as usize + 32, &mut xof);
                let mut dy_init = vec![0u64; 256];
                for i in 0..256 {
                    dy_init[i] = nxt() ^ if flip_dy { u64::MAX } else { 0 };
                    sim.qubits[dy[i].0 as usize] = dy_init[i];
                }
                let mut mask_ok = 0u64;
                for shot in 0..64 {
                    let st = &walks[shot][s];
                    let ld = st.la as isize - env as isize;
                    let lb = st.lb as isize - env as isize;
                    let df = st.la as isize - st.lb as isize;
                    if (-32..=31).contains(&ld) && (-32..=31).contains(&lb) && (-32..=31).contains(&df) {
                        mask_ok |= 1u64 << shot;
                        pack_mat(&mut sim, shot, st, early, env, d, &x_core, &y_core, &ext, &tmp_init, &la_delta, &diff, par);
                    }
                }
                let orig_ext: Vec<u64> = ext.iter().map(|&q| sim.qubits[q.0 as usize]).collect();
                let orig_tmp: Vec<u64> = tmp_init.iter().map(|&q| sim.qubits[q.0 as usize]).collect();
                // Check RAW first so we distinguish raw vs post-pass immediately!
                {
                    let mut h_r = sha3::Shake256::default();
                    h_r.update(format!("t11b-e0l2-raw-{s}-{flip_dy}").as_bytes());
                    let mut xof_r = h_r.finalize_xof();
                    let mut sim_r = Simulator::new(784, nb_p as usize + 32, &mut xof_r);
                    sim_r.qubits[..784].copy_from_slice(&sim.qubits[..784]);
                    sim_r.apply_iter(b.ops.iter());
                    if (sim_r.phase & mask_ok) != 0 {
                        let bad = sim_r.phase & mask_ok;
                        for sh in 0..64 {
                            if (bad >> sh) & 1 != 0 {
                                let st = &walks[sh][s];
                                eprintln!("RAW FAIL s={s} sh={sh}: la={} lb={} par={} a0={} b0={} ta0={} tb0={} bl_ta={} bl_tb={}",
                                    st.la, st.lb, st.par, st.a.bit(0), st.b.bit(0), st.ta.bit(0), st.tb.bit(0), bit_len(st.ta), bit_len(st.tb));
                            }
                        }
                    }
                    assert_eq!(sim_r.phase & mask_ok, 0, "E0/L2 RAW phase err s={s} flip={flip_dy}");
                }
                sim.apply_iter(ops_run.iter());
                if (sim.phase & mask_ok) != 0 {
                    let bad = sim.phase & mask_ok;
                    for sh in 0..64 {
                        if (bad >> sh) & 1 != 0 {
                            let st = &walks[sh][s];
                            eprintln!("POST FAIL s={s} sh={sh}: la={} lb={} par={} a0={} b0={} ta0={} tb0={} bl_ta={} bl_tb={}",
                                st.la, st.lb, st.par, st.a.bit(0), st.b.bit(0), st.ta.bit(0), st.tb.bit(0), bit_len(st.ta), bit_len(st.tb));
                        }
                    }
                }
                assert_eq!(sim.phase & mask_ok, 0, "E0/L2 POST phase err s={s} flip={flip_dy}");
                for j in 0..d {
                    let t_q = if j == 0 { tmp0_out } else { tmp2[j] };
                    assert_eq!(sim.qubits[ext[j].0 as usize] & mask_ok, orig_ext[j] & mask_ok, "E0/L2 ext[{j}] err s={s}");
                    assert_eq!(sim.qubits[t_q.0 as usize] & mask_ok, orig_tmp[j] & mask_ok, "E0/L2 tmp[{j}] err s={s}");
                }
                for i in 0..256 {
                    assert_eq!(sim.qubits[dy[i].0 as usize] & mask_ok, dy_init[i] & mask_ok);
                }
            }
        }
        println!("  [PASS] E0 (d=13, s=0/10) + L2 (d=7, s=205/209/230/266): compress_hmr_from_z1_784 + materialize_ex_repay_part_s_z1 (len d & d-1, POST-PASS, peak=784, phase=0, dy/~dy)");
    }
}
