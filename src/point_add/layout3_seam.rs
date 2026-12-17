//! Clean-room standalone `BÉZOUT-TRUNC(Δ)` + 4-caller Layout-3 Seam (`Option B`, `DELTA-SPEC.md`).
//!
//! Built on the allowed BitWonka `046cfc2d` base (`src/point_add/builder.rs`, `arith.rs`).
//! Implements and verifies:
//! - **Layout-3 Seam (`4-clean` and `0-clean`)** for ALL arithmetic callers after `materialize`
//!   (where `c_which` is ALREADY uncomputed to `|0>`, so `TMP` and `EXT` have fixed roles and
//!   `0` `c_which`-CSWAPs are needed inside the seam):
//!   1. **Early `f.value` (`A[sh..sh+Δ) -= a1 * B[0..Δ)`):** `c_seam = borrow`, ghost-measured (`0 T` erase).
//!   2. **Early `i.value` (`A[sh..sh+Δ) += a1 * B[0..Δ)`):** `c_seam = carry`, phase-repaired, MBU-erased via compare-phase.
//!   3. **Late `f.cof` (`t_A[sh..sh+Δ) += a1 * t_B[0..Δ)` on bit-reversed `Y_core`):** `c_seam = carry`, ghost-measured.
//!   4. **Late `i.cof` (`t_A[sh..sh+Δ) -= a1 * t_B[0..Δ)` on bit-reversed `Y_core`):** `c_seam = borrow`, phase-repaired, MBU-erased.
//!   5. **Compare-only seam (`seam_cmp` / `seam_cmp_phase`):** read-only borrow/carry for MBU erasure (and optional exact `f.drot`/`i.dundo`).
//! - **Zero-overhead dirty-padding edge clamping:** handles ALL slots `s = 0..266` (including `s=0` where
//!   `w_core - LB < 0`, Late tail `LA <= Δ`, virtual `Y[w_core-1] === 1`, and `DONE` `LA=0, LB=1`) with
//!   ZERO extra clean qubits, ZERO extra Toffolis, and ZERO dirty corruption.
//! - **Independent `BÉZOUT-TRUNC(Δ)` bulk `materialize` / `compress` (with `par`-symmetric `c_which`)**
//!   for `Δ = 10` (Option B primary) and `Δ = 11` (Option B-safe / Option A2 fallback) cross-checking
//!   and end-to-end Phase-B peak-wire verification (`<= 790 Q`).

use super::arith::and_dirty;
use super::builder::B;
use crate::circuit::{BitId, QubitId};

/// secp256k1 prime `p = 2^256 - 2^32 - 977` low `delta` bits (for `delta <= 32`).
#[inline]
pub const fn p_lo(delta: usize) -> u64 {
    let mask = (1u64 << delta) - 1;
    (0u64.wrapping_sub(977)) & mask
}

/// Which Phase-B arithmetic operation invokes the Layout-3 seam.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SeamCaller {
    /// Early (`s < 128`) forward `f.value`: `A[sh..sh+Δ) -= a1 * B[0..Δ)` on `x_core` (indexed by `LB_delta`).
    EarlyFwdValue,
    /// Early (`s < 128`) inverse `i.value`: `A[sh..sh+Δ) += a1 * B[0..Δ)` on `x_core` (indexed by `LB_delta`).
    EarlyInvValue,
    /// Late (`s >= 128`) forward `f.cof`: `t_A[sh..sh+Δ) += a1 * t_B[0..Δ)` on bit-reversed `y_core` (indexed by `LA_delta`).
    LateFwdCof,
    /// Late (`s >= 128`) inverse `i.cof`: `t_A[sh..sh+Δ) -= a1 * t_B[0..Δ)` on bit-reversed `y_core` (indexed by `LA_delta`).
    LateInvCof,
}

/// Clean-ancilla mode for the Layout-3 seam.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SeamMode {
    /// Central spec mode: uses up to 4 clean ancillas (`<= 790 Q` at Phase B when `c_which == |0>`).
    Clean4,
    /// Tight-cap mode (`787 Q`): uses 3 clean ancillas (`784 + 3 = 787 Q` exact!).
    Clean3,
    /// Ultra-tight erase mode (`785 + 2 = 787 Q` exact in `erase_inv_mbu`, reusing measured `c_seam == |0>` as 3rd clean!).
    Clean2,
    /// Adversarial fallback mode: uses 0 clean ancillas (borrowed dirty wires only).
    Clean0,
}

/// Wire bundle for the Layout-3 seam (post-`materialize`, so `c_which == |0>` is already freed).
///
/// Ownership contract on entry (guaranteed by `materialize` under `INTERFACES.md` / `DELTA-SPEC.md`):
/// - Early (`EarlyFwdValue`, `EarlyInvValue`): `tmp = A[0..Δ)`, `ext = B[0..Δ)`, `core = x_core` (`w_core = 257 - Δ`),
///   `len_delta` holds **signed 6-bit `LB_delta = LB - env`** (or caller uses `la_delta -= diff` wrapper).
/// - Late (`LateFwdCof`, `LateInvCof`): `tmp = t_A[0..Δ)`, `ext = t_B[0..Δ)`, `core = y_core` (`w_core - 1 = 256 - Δ`),
///   `len_delta` holds **signed 6-bit `LA_delta = LA_drot - env`** directly (no `LB_delta` transform needed!).
pub struct SeamWires<'a> {
    pub core: &'a [QubitId],      // `x_core` (len `257-Δ`) for Early, `y_core` (len `256-Δ`) for Late
    pub tmp: &'a [QubitId],       // len `Δ`: `A[0..Δ)` Early, `t_A[0..Δ)` Late
    pub ext: &'a [QubitId],       // len `Δ`: `B[0..Δ)` Early, `t_B[0..Δ)` Late
    pub len_delta: &'a [QubitId], // len `6`: signed `LB_delta` Early, signed `LA_delta` Late
    pub sh: &'a [QubitId],        // len `5`: `diff[0..5]` = `LA_drot - LB`
    pub a1: QubitId,              // active digit enable
    pub c_seam: QubitId,          // `|0>` on entry to seam; holds `a1 & carry/borrow` on exit
    pub dirty: &'a [QubitId],     // borrowed `dy` wires (len >= 72: `[0..64)` edge pad, `[64..)` dirty_mcx)
    pub env: u16,                 // `ENV[s]` for this boundary
}

// ============================================================================
// 1. 0-ANCILLA 64-LANE CSWAP FUNNEL (`6*Δ + 57` T/dir) & TRUNCATED SHIFT
// ============================================================================

/// Aligns `ring[shift .. shift + out_w)` into `ring[0 .. out_w)` with 0 clean ancillas.
/// Requires `ring.len() >= out_w + (1 << shift_reg.len()) - 1`.
/// Exact cost for 6-bit `shift_reg`: `6 * out_w + 57` Toffoli (`117 T` at `Δ=10`, `123 T` at `Δ=11`).
pub fn funnel_align(b: &mut B, ring: &[QubitId], shift_reg: &[QubitId], out_w: usize, inverse: bool) {
    let nbits = shift_reg.len();
    debug_assert!(ring.len() >= out_w + (1usize << nbits) - 1);
    if !inverse {
        for s in (0..nbits).rev() {
            let step = 1usize << s;
            let n_keep = out_w + step - 1;
            let ctrl = shift_reg[s];
            for i in 0..n_keep {
                b.cswap(ctrl, ring[i], ring[i + step]);
            }
        }
    } else {
        for s in 0..nbits {
            let step = 1usize << s;
            let n_keep = out_w + step - 1;
            let ctrl = shift_reg[s];
            for i in (0..n_keep).rev() {
                b.cswap(ctrl, ring[i], ring[i + step]);
            }
        }
    }
}

/// Truncated reversible shift-left on `reg[0..Δ)` by `sh[0..k]` (`k = ceil(log2(Δ))`):
/// For EVERY `sh < Δ` and EVERY `pos < Δ - sh`, moves `reg_old[pos + sh]` into `reg_new[pos]`.
/// For `sh >= Δ`, performs a harmless permutation undone identically by `inverse = true`
/// (since `swap_lt_sh` swaps 0 wires when `sh >= Δ`).
///
/// Exact cost: `sum_{s: 2^s < Δ} (Δ - 2^s)` CSWAPs:
/// - `Δ = 8`: `4 + 6 + 7 = 17 T` (vs `21` full cyclic)
/// - `Δ = 10`: `2 + 6 + 8 + 9 = 25 T` (vs `33` full cyclic, saves `-16 T` round-trip!)
/// - `Δ = 11`: `3 + 7 + 9 + 10 = 29 T` (vs `40` full cyclic, saves `-22 T` round-trip!)
pub fn trunc_shift_down(b: &mut B, reg: &[QubitId], sh: &[QubitId], inverse: bool) {
    let delta = reg.len();
    let nbits = (delta.saturating_sub(1)).next_power_of_two().trailing_zeros() as usize
        + usize::from(delta > 1 && (delta - 1).is_power_of_two());
    // Wait: exact ceil(log2(delta)) = usize::BITS - (delta - 1).leading_zeros()
    let _ = nbits;
    let k = if delta <= 1 { 0 } else { (usize::BITS - (delta - 1).leading_zeros()) as usize };
    debug_assert!(sh.len() >= k);
    if !inverse {
        for s in (0..k).rev() {
            let step = 1usize << s;
            if step >= delta {
                continue;
            }
            let ctrl = sh[s];
            for i in 0..(delta - step) {
                b.cswap(ctrl, reg[i], reg[i + step]);
            }
        }
    } else {
        for s in 0..k {
            let step = 1usize << s;
            if step >= delta {
                continue;
            }
            let ctrl = sh[s];
            for i in (0..(delta - step)).rev() {
                b.cswap(ctrl, reg[i], reg[i + step]);
            }
        }
    }
}

/// Build the `(63 + Δ)`-wire funnel slice for the Layout-3 seam with zero-overhead dirty edge padding.
///
/// Returns `(slice, flip_mask)` where `flip_mask` specifies which bits of `len_delta[0..6]` must be
/// X-flipped before/after `funnel_align` to map signed `len_delta ∈ [-32, +31]` to funnel `shift ∈ [0, 63]`.
///
/// Proof of zero dirty corruption:
/// - **Early (`A` in `x_core`, len `w_core = 257 - Δ`):**
///   `phys(pos) = w_core - LB + pos = (w_core - 31 - env) + shift + pos` with `shift = len_delta ^ 0b011111`.
///   Every active `pos >= Δ - sh` satisfies `phys >= 257 - LA_drot >= 1` and (since `LB >= 88 > Δ`)
///   `phys <= 256 - LB < w_core`. Thus any out-of-bounds `phys` (e.g. `phys < 0` near `s = 0`) can ONLY
///   land at inactive `pos < Δ - sh`, which `swap_lt_sh` moves out to `tmp` before the adder and restores
///   before un-funnelling.
/// - **Late (`t_A` bit-reversed in `y_core`, len `w_core - 1 = 256 - Δ`):**
///   `phys(pos) = 256 - LA_drot - pos = (288 - env) - (u_la + pos)` with `u_la = len_delta ^ 0b100000`.
///   Every active `pos >= Δ - sh` satisfies `phys <= 256 - Δ - LB = w_core - 1 - LB <= w_core - 2`
///   (strictly below virtual `Y[w_core - 1] = 1`!) and `phys >= w_core - LA_drot >= 77 > 0`.
///   Thus any out-of-bounds `phys >= w_core - 1` (near `DONE` when `LA <= Δ`) ONLY lands at inactive
///   `pos < Δ - sh` (or `a1 == 0`), untouched by the adder and restored bit-exact.
pub fn build_seam_funnel_slice(
    core: &[QubitId],
    dirty_pad: &[QubitId],
    delta: usize,
    env: u16,
    early: bool,
) -> (Vec<QubitId>, u8) {
    let w_core = 257 - delta;
    let slice_len = 63 + delta;
    let mut slice = Vec::with_capacity(slice_len);
    let mut pad_used = 0usize;
    if early {
        debug_assert_eq!(core.len(), w_core);
        let base = w_core as isize - 31 - env as isize;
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
        // shift = 63 - (lb_delta ^ 32) = lb_delta ^ 0b011111
        (slice, 0b011111)
    } else {
        debug_assert_eq!(core.len(), w_core - 1);
        let top = 288isize - env as isize;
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
        // u_la = la_delta + 32 = la_delta ^ 0b100000
        (slice, 0b100000)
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

// ============================================================================
// 2. PREFIX SWAP `if sh < Δ - i { SWAP(a[i], w[i]) }` (4-CLEAN AND 0-CLEAN)
// ============================================================================

#[inline]
fn and_c_lit(b: &mut B, a: QubitId, na: bool, c: QubitId, nc: bool, out: QubitId) {
    if na { b.x(a); }
    if nc { b.x(c); }
    b.and_c(a, c, out);
    if nc { b.x(c); }
    if na { b.x(a); }
}

#[inline]
fn and_u_lit(b: &mut B, a: QubitId, na: bool, c: QubitId, nc: bool, out: QubitId) {
    if na { b.x(a); }
    if nc { b.x(c); }
    b.and_u(a, c, out);
    if nc { b.x(c); }
    if na { b.x(a); }
}

/// Self-inverse 4-clean-ancilla threshold swap for `Δ ∈ {8, 9, 10, 11, 12}`:
/// For every `i in 0..Δ`, swaps `a[i] <-> w[i]` iff `sh < Δ - i` (5-bit `sh ∈ 0..31`).
/// Uses 4 clean ancillas (`q[0..4]`, returned to `|0>^4`) and 0 dirty ancillas!
/// Exact Toffoli cost (1 direction):
/// - `Δ = 8`:  `8 (pred) + 8 (cswap) = 16 T` (`32 T` round-trip)
/// - `Δ = 9`:  `12 + 9 = 21 T` (`42 T` round-trip)
/// - `Δ = 10`: `13 + 10 = 23 T` (`46 T` round-trip)
/// - `Δ = 11`: `15 + 11 = 26 T` (`52 T` round-trip)
/// - `Δ = 12`: `15 + 12 = 27 T` (`54 T` round-trip)
pub fn swap_lt_sh_4clean(b: &mut B, sh: &[QubitId], a: &[QubitId], w: &[QubitId], q: &[QubitId]) {
    let delta = a.len();
    assert_eq!(w.len(), delta);
    assert_eq!(sh.len(), 5);
    assert!(q.len() >= 4);
    assert!(
        (2..=4).contains(&delta) || (8..=12).contains(&delta),
        "swap_lt_sh_4clean supports delta in 2..=4 or 8..=12"
    );

    // Helper: swap index `delta - thr` iff `sh < thr` (where `1 <= thr <= delta`).
    let idx = |thr: usize| delta - thr;
    let (q0, q1, q2, q3) = (q[0], q[1], q[2], q[3]);

    if delta <= 4 {
        // q0 = !sh[4] & !sh[3] == [sh < 8]
        and_c_lit(b, sh[4], true, sh[3], true, q0);
        // q1 = q0 & !sh[2] == [sh < 4]
        and_c_lit(b, q0, false, sh[2], true, q1);
        if delta == 4 {
            b.cswap(q1, a[idx(4)], w[idx(4)]);
        }
        // q2 = q1 & !sh[1] == [sh < 2]
        and_c_lit(b, q1, false, sh[1], true, q2);
        b.cswap(q2, a[idx(2)], w[idx(2)]);
        // q3 = q2 & !sh[0] == [sh < 1]
        and_c_lit(b, q2, false, sh[0], true, q3);
        b.cswap(q3, a[idx(1)], w[idx(1)]);
        and_u_lit(b, q2, false, sh[0], true, q3);
        if delta >= 3 {
            // q2 -> [sh in {2,3}] = q1 & sh[1]
            b.cx(q1, q2);
            // q3 = [sh == 3]; q3 ^ q1 == [sh < 3]
            and_c_lit(b, q2, false, sh[0], false, q3);
            b.cx(q1, q3);
            b.cswap(q3, a[idx(3)], w[idx(3)]);
            b.cx(q1, q3);
            and_u_lit(b, q2, false, sh[0], false, q3);
            and_u_lit(b, q1, false, sh[1], false, q2);
        } else {
            and_u_lit(b, q1, false, sh[1], true, q2);
        }
        and_u_lit(b, q0, false, sh[2], true, q1);
        and_u_lit(b, sh[4], true, sh[3], true, q0);
        return;
    }

    // --- Part A: thr in 1..=8 (identical for all delta in 8..=12!) ---
    // q0 = !sh[4] & !sh[3] == [sh < 8]
    and_c_lit(b, sh[4], true, sh[3], true, q0);
    b.cswap(q0, a[idx(8)], w[idx(8)]);

    // q1 = q0 & !sh[2] == [sh < 4]
    and_c_lit(b, q0, false, sh[2], true, q1);
    b.cswap(q1, a[idx(4)], w[idx(4)]);

    // q2 = q1 & !sh[1] == [sh < 2]
    and_c_lit(b, q1, false, sh[1], true, q2);
    b.cswap(q2, a[idx(2)], w[idx(2)]);
    // q3 = q2 & !sh[0] == [sh < 1]
    and_c_lit(b, q2, false, sh[0], true, q3);
    b.cswap(q3, a[idx(1)], w[idx(1)]);
    and_u_lit(b, q2, false, sh[0], true, q3);

    // q2 -> [sh in {2,3}]
    b.cx(q1, q2);
    // q3 = [sh == 3]; q3 ^ q1 == [sh < 3]
    and_c_lit(b, q2, false, sh[0], false, q3);
    b.cx(q1, q3);
    b.cswap(q3, a[idx(3)], w[idx(3)]);
    b.cx(q1, q3);
    and_u_lit(b, q2, false, sh[0], false, q3);
    and_u_lit(b, q1, false, sh[1], false, q2);

    // q1 -> [sh in {4,5,6,7}] (note [sh < 4] == q0 ^ q1)
    b.cx(q0, q1);
    // q2 = [sh in {4,5}]
    and_c_lit(b, q1, false, sh[1], true, q2);
    // q3 = [sh == 4]; q3 ^ q0 ^ q1 == [sh < 5]
    and_c_lit(b, q2, false, sh[0], true, q3);
    b.cx(q0, q3);
    b.cx(q1, q3);
    b.cswap(q3, a[idx(5)], w[idx(5)]);
    b.cx(q1, q3);
    b.cx(q0, q3);
    and_u_lit(b, q2, false, sh[0], true, q3);

    // q2 ^ q0 ^ q1 == [sh < 6]
    b.cx(q0, q2);
    b.cx(q1, q2);
    b.cswap(q2, a[idx(6)], w[idx(6)]);
    b.cx(q1, q2);
    b.cx(q0, q2);

    // q2 -> [sh in {6,7}]
    b.cx(q1, q2);
    // q3 = [sh == 7]; q3 ^ q0 == [sh < 7]
    and_c_lit(b, q2, false, sh[0], false, q3);
    b.cx(q0, q3);
    b.cswap(q3, a[idx(7)], w[idx(7)]);
    b.cx(q0, q3);
    and_u_lit(b, q2, false, sh[0], false, q3);
    and_u_lit(b, q1, false, sh[1], false, q2);
    and_u_lit(b, q0, false, sh[2], false, q1);

    // --- Part B: thr in 9..=delta (q0 == [sh < 8], q1=q2=q3=|0>) ---
    if delta >= 9 {
        // q1 = !sh[4] & sh[3] == [sh in 8..=15]
        and_c_lit(b, sh[4], true, sh[3], false, q1);
        // q2 = q1 & !sh[2] == [sh in 8..=11]
        and_c_lit(b, q1, false, sh[2], true, q2);
        // q3 = q2 & !sh[1] == [sh in {8,9}]
        and_c_lit(b, q2, false, sh[1], true, q3);

        // q0 -> [sh < 10] = [sh < 8] ^ [sh in {8,9}]
        b.cx(q3, q0);
        if delta >= 10 {
            b.cswap(q0, a[idx(10)], w[idx(10)]);
        }
        // thr = 9: [sh < 9] = [sh < 10] ^ [sh == 9]
        b.ccx(q3, sh[0], q0);
        b.cswap(q0, a[idx(9)], w[idx(9)]);
        b.ccx(q3, sh[0], q0);

        if delta >= 11 {
            // q3 -> [sh in {10,11}] (note q0 is currently [sh < 10])
            b.cx(q2, q3);
            if delta >= 12 {
                // [sh < 12] = [sh < 10] ^ [sh in {10,11}]
                b.cx(q3, q0);
                b.cswap(q0, a[idx(12)], w[idx(12)]);
                // [sh < 11] = [sh < 12] ^ [sh == 11]
                b.ccx(q3, sh[0], q0);
                b.cswap(q0, a[idx(11)], w[idx(11)]);
                b.ccx(q3, sh[0], q0);
                b.cx(q3, q0);
            } else {
                // delta == 11: [sh < 11] = [sh < 10] ^ [sh == 10]
                b.x(sh[0]);
                b.ccx(q3, sh[0], q0);
                b.x(sh[0]);
                b.cswap(q0, a[idx(11)], w[idx(11)]);
                b.x(sh[0]);
                b.ccx(q3, sh[0], q0);
                b.x(sh[0]);
            }
            // Restore q3 -> [sh in {8,9}]
            b.cx(q2, q3);
        }

        // Restore q0 -> [sh < 8] and uncompute q3, q2, q1
        b.cx(q3, q0);
        and_u_lit(b, q2, false, sh[1], true, q3);
        and_u_lit(b, q1, false, sh[2], true, q2);
        and_u_lit(b, sh[4], true, sh[3], false, q1);
    }

    // Uncompute q0
    and_u_lit(b, sh[4], true, sh[3], true, q0);
}

/// 3-clean-ancilla threshold swap for tight caps (`784 + 3 = 787 Q` exact!), supporting ALL
/// `delta in 2..=4` and `delta in 8..=12` (`14 T` @ `delta=4`, `44 T` @ `delta=11` vs `80..250+ T` `Clean0`!).
pub fn swap_lt_sh_3clean(
    b: &mut B,
    sh: &[QubitId],
    a: &[QubitId],
    w: &[QubitId],
    q: &[QubitId],
    dirty: &[QubitId],
) {
    let delta = a.len();
    assert_eq!(w.len(), delta);
    assert_eq!(sh.len(), 5);
    assert!(q.len() >= 3);
    assert!(
        (2..=4).contains(&delta) || (8..=12).contains(&delta),
        "swap_lt_sh_3clean supports delta in 2..=4 or 8..=12"
    );

    let idx = |thr: usize| delta - thr;
    let (q0, q1, q2) = (q[0], q[1], q[2]);

    let cswap_2lit = |b: &mut B, c1: QubitId, c2: QubitId, c2_neg: bool, u: QubitId, v: QubitId| {
        b.cx(v, u);
        and_dirty(b, &[(c1, false), (c2, c2_neg), (u, false)], v, dirty);
        b.cx(v, u);
    };

    if delta <= 4 {
        and_c_lit(b, sh[4], true, sh[3], true, q0);
        and_c_lit(b, q0, false, sh[2], true, q1);
        if delta == 4 {
            b.cswap(q1, a[idx(4)], w[idx(4)]);
        }
        and_c_lit(b, q1, false, sh[1], true, q2);
        b.cswap(q2, a[idx(2)], w[idx(2)]);
        // thr = 1: [sh < 1] = q2 & !sh[0]
        cswap_2lit(b, q2, sh[0], true, a[idx(1)], w[idx(1)]);
        if delta >= 3 {
            // q2 -> [sh in {2,3}] = q1 & sh[1]
            b.cx(q1, q2);
            // thr = 3: [sh < 3] = q1 ^ (q2 & sh[0])
            b.cswap(q1, a[idx(3)], w[idx(3)]);
            cswap_2lit(b, q2, sh[0], false, a[idx(3)], w[idx(3)]);
            and_u_lit(b, q1, false, sh[1], false, q2);
        } else {
            and_u_lit(b, q1, false, sh[1], true, q2);
        }
        and_u_lit(b, q0, false, sh[2], true, q1);
        and_u_lit(b, sh[4], true, sh[3], true, q0);
        return;
    }

    // --- Part A: thr in 1..=8 (delta in 8..=12) ---
    and_c_lit(b, sh[4], true, sh[3], true, q0);
    b.cswap(q0, a[idx(8)], w[idx(8)]);

    and_c_lit(b, q0, false, sh[2], true, q1);
    b.cswap(q1, a[idx(4)], w[idx(4)]);

    and_c_lit(b, q1, false, sh[1], true, q2);
    b.cswap(q2, a[idx(2)], w[idx(2)]);
    cswap_2lit(b, q2, sh[0], true, a[idx(1)], w[idx(1)]);

    b.cx(q1, q2);
    b.cswap(q1, a[idx(3)], w[idx(3)]);
    cswap_2lit(b, q2, sh[0], false, a[idx(3)], w[idx(3)]);
    and_u_lit(b, q1, false, sh[1], false, q2);

    // q1 -> [sh in {4,5,6,7}]; [sh < 4] == q0 ^ q1
    b.cx(q0, q1);
    and_c_lit(b, q1, false, sh[1], true, q2);
    // thr = 5: [sh < 5] = [sh < 4] ^ (q2 & !sh[0]) (disjoint!)
    b.cx(q0, q1);
    b.cswap(q1, a[idx(5)], w[idx(5)]);
    b.cx(q0, q1);
    cswap_2lit(b, q2, sh[0], true, a[idx(5)], w[idx(5)]);

    // thr = 6: [sh < 6] = q0 ^ q1 ^ q2
    b.cx(q0, q2);
    b.cx(q1, q2);
    b.cswap(q2, a[idx(6)], w[idx(6)]);
    b.cx(q1, q2);
    b.cx(q0, q2);

    // q2 -> [sh in {6,7}]; thr = 7: [sh < 7] = q0 ^ (q2 & sh[0])
    b.cx(q1, q2);
    b.cswap(q0, a[idx(7)], w[idx(7)]);
    cswap_2lit(b, q2, sh[0], false, a[idx(7)], w[idx(7)]);
    and_u_lit(b, q1, false, sh[1], false, q2);
    and_u_lit(b, q0, false, sh[2], false, q1);

    // --- Part B: thr in 9..=delta (q0 == [sh < 8], q1 = q2 = |0>) ---
    if delta >= 9 {
        and_c_lit(b, sh[4], true, sh[3], false, q1);
        and_c_lit(b, q1, false, sh[2], true, q2); // [sh in 8..=11]
        // q0 -> [sh < 10] = [sh < 8] ^ (q2 & !sh[1])
        b.x(sh[1]);
        b.ccx(q2, sh[1], q0);
        b.x(sh[1]);
        if delta >= 10 {
            b.cswap(q0, a[idx(10)], w[idx(10)]);
        }
        // thr = 9: [sh < 9] = [sh < 10] ^ (q2 & !sh[1] & sh[0])
        {
            let (u, v) = (a[idx(9)], w[idx(9)]);
            b.cswap(q0, u, v);
            b.cx(v, u);
            and_dirty(b, &[(q2, false), (sh[1], true), (sh[0], false), (u, false)], v, dirty);
            b.cx(v, u);
        }
        if delta >= 11 {
            // thr = 11: [sh < 11] = [sh < 10] ^ (q2 & sh[1] & !sh[0])
            let (u, v) = (a[idx(11)], w[idx(11)]);
            b.cswap(q0, u, v);
            b.cx(v, u);
            and_dirty(b, &[(q2, false), (sh[1], false), (sh[0], true), (u, false)], v, dirty);
            b.cx(v, u);
        }
        if delta >= 12 {
            b.ccx(q2, sh[1], q0);
            b.cswap(q0, a[idx(12)], w[idx(12)]);
            b.ccx(q2, sh[1], q0);
        }
        b.x(sh[1]);
        b.ccx(q2, sh[1], q0);
        b.x(sh[1]);
        and_u_lit(b, q1, false, sh[2], true, q2);
        and_u_lit(b, sh[4], true, sh[3], false, q1);
    }

    and_u_lit(b, sh[4], true, sh[3], true, q0);
}

/// 0-clean-ancilla threshold swap (adversarial fallback matching W1 Test 5):
/// Disjoint dyadic prefix decomposition of `[sh < thresh]` applied directly via `and_dirty`.
pub fn swap_lt_sh_0clean(
    b: &mut B,
    sh: &[QubitId],
    a: &[QubitId],
    w: &[QubitId],
    dirty: &[QubitId],
) {
    let delta = a.len();
    assert_eq!(w.len(), delta);
    assert_eq!(sh.len(), 5);
    for i in 0..delta {
        let thresh = delta - i;
        let u = a[i];
        let v = w[i];
        b.cx(v, u);
        let mut lo = 0usize;
        for bit in (0..5).rev() {
            if ((thresh >> bit) & 1) != 0 {
                let mut lits = Vec::with_capacity(6 - bit);
                lits.push((u, false));
                for k in bit..5 {
                    let want_zero = ((lo >> k) & 1) == 0;
                    lits.push((sh[k], want_zero));
                }
                and_dirty(b, &lits, v, dirty);
                lo += 1usize << bit;
            }
        }
        b.cx(v, u);
    }
}

// ============================================================================
// 3. CONTROLLED m-BIT ADD WITH CARRY-OUT & COMPARE-ONLY PHASE (4-CLEAN & 0-CLEAN)
// ============================================================================

/// 0-clean-ancilla controlled m-bit TTK add (`m >= 2`):
///   `dst <- (dst + ctrl * src) mod 2^m`
///   `c_out ^= ctrl & [(dst_in + src) >= 2^m]`
/// Exact cost: `3*m + 3` Toffoli (`33 T` for `m=10`, `36 T` for `m=11`).
pub fn ttk_ctrl_add_cout_0clean(
    b: &mut B,
    ctrl: QubitId,
    src: &[QubitId],
    dst: &[QubitId],
    c_out: QubitId,
    dirty: &[QubitId],
) {
    let m = src.len();
    assert_eq!(dst.len(), m);
    assert!(m >= 2);
    for i in 1..m {
        b.cx(src[i], dst[i]);
    }
    for i in (2..m).rev() {
        b.cx(src[i - 1], src[i]);
    }
    for i in 0..(m - 1) {
        b.ccx(dst[i], src[i], src[i + 1]);
    }
    // c_out ^= ctrl & dst[m-1] & src[m-1] (4 T dirty C^3 X)
    and_dirty(b, &[(ctrl, false), (dst[m - 1], false), (src[m - 1], false)], c_out, dirty);
    for i in (1..m).rev() {
        b.ccx(ctrl, src[i], dst[i]);
        b.ccx(dst[i - 1], src[i - 1], src[i]);
    }
    for i in 2..m {
        b.cx(src[i - 1], src[i]);
    }
    b.ccx(ctrl, src[m - 1], c_out);
    for i in 1..m {
        b.cx(src[i], dst[i]);
    }
    b.ccx(ctrl, src[0], dst[0]);
}

/// 0-clean-ancilla compare-only phase (used inside `erase_mbu(c_seam, ...)` where `c_seam` is
/// ALREADY measured to `|0>` and passed in as `aux_zero`!):
///   Applies `(-1)^{ctrl & [(dst + src) >= 2^m]}` leaving `src`, `dst` untouched.
/// Exact cost: `2*m - 1` Toffoli (`19 T` for `m=10`, `21 T` for `m=11`), 0 extra qubits!
pub fn ttk_cmp_phase_0clean(
    b: &mut B,
    ctrl: QubitId,
    src: &[QubitId],
    dst: &[QubitId],
    aux_zero: QubitId,
) {
    let m = src.len();
    assert_eq!(dst.len(), m);
    assert!(m >= 2);
    for i in 1..m {
        b.cx(src[i], dst[i]);
    }
    for i in (2..m).rev() {
        b.cx(src[i - 1], src[i]);
    }
    for i in 0..(m - 1) {
        b.ccx(dst[i], src[i], src[i + 1]);
    }
    // Phase (-1)^(ctrl & dst[m-1] & src[m-1]) using aux_zero (1 T!)
    b.and_c(ctrl, dst[m - 1], aux_zero);
    b.cz(aux_zero, src[m - 1]);
    b.and_u(ctrl, dst[m - 1], aux_zero);
    for i in (1..m).rev() {
        b.ccx(dst[i - 1], src[i - 1], src[i]);
    }
    for i in 2..m {
        b.cx(src[i - 1], src[i]);
    }
    // Phase (-1)^(ctrl & src[m-1]) (0 T!)
    b.cz(ctrl, src[m - 1]);
    for i in 1..m {
        b.cx(src[i], dst[i]);
    }
}

/// 4-clean-ancilla pooled controlled m-bit add with carry-out (`pool.len() >= 2`):
/// Holds `nc = (pool.len() - 1).min(m - 1)` bottom carries in `pool[0..nc]` via `AndC`/`AndU`
/// (saving `1 T` per carry) and uses `pool[nc]` for the top carry-out (saving `2 T` vs `dirty_mcx`).
/// Exact cost: `3*m - nc + 1` Toffoli (`28 T` for `m=10, pool=4`; `31 T` for `m=11, pool=4`).
/// Zero dirty ancillas needed!
pub fn ctrl_add_cout_pooled(
    b: &mut B,
    ctrl: QubitId,
    src: &[QubitId],
    dst: &[QubitId],
    c_out: QubitId,
    pool: &[QubitId],
) {
    let m = src.len();
    assert_eq!(dst.len(), m);
    assert!(m >= 2 && pool.len() >= 2);
    let nc = (pool.len() - 1).min(m - 1);
    let aux = pool[nc];

    // 1. Bottom `nc` carries into clean `pool[0..nc]` (`nc` T)
    if nc >= 1 {
        b.and_c(src[0], dst[0], pool[0]);
        for i in 1..nc {
            let cin = pool[i - 1];
            let cout = pool[i];
            b.cx(cin, src[i]);
            b.cx(cin, dst[i]);
            b.and_c(src[i], dst[i], cout);
            b.cx(cin, cout);
            b.cx(cin, dst[i]);
            b.cx(cin, src[i]);
        }
    }

    // 2. Top `k = m - nc` bits via in-place TTK with carry-in `cin = pool[nc - 1]`
    let a = &src[nc..];
    let d = &dst[nc..];
    let k = a.len();
    let cin = pool[nc - 1];

    for j in 0..k {
        b.cx(a[j], d[j]);
    }
    for j in (1..k).rev() {
        b.cx(a[j - 1], a[j]);
    }
    b.cx(cin, a[0]);
    for j in 0..(k - 1) {
        b.ccx(d[j], a[j], a[j + 1]);
    }
    // Carry-out term 1: c_out ^= ctrl & d[k-1] & a[k-1] (2 T using clean `aux`)
    b.and_c(ctrl, d[k - 1], aux);
    b.ccx(aux, a[k - 1], c_out);
    b.and_u(ctrl, d[k - 1], aux);

    for j in (1..k).rev() {
        b.ccx(ctrl, a[j], d[j]);
        b.ccx(d[j - 1], a[j - 1], a[j]);
    }
    b.ccx(ctrl, a[0], d[0]);
    b.cx(cin, a[0]);
    for j in 1..k {
        b.cx(a[j - 1], a[j]);
    }
    // Carry-out term 2: c_out ^= ctrl & a[k-1] (1 T)
    b.ccx(ctrl, a[k - 1], c_out);
    for j in 0..k {
        b.cx(a[j], d[j]);
    }

    // 3. Uncompute bottom `nc` carries (`0 T`!) and write bottom `nc` controlled sums (`nc` T)
    for i in (1..nc).rev() {
        let cin_i = pool[i - 1];
        let cout_i = pool[i];
        b.cx(cin_i, src[i]);
        b.cx(cin_i, dst[i]);
        b.cx(cin_i, cout_i);
        b.and_u(src[i], dst[i], cout_i);
        b.cx(cin_i, dst[i]);
        b.cx(cin_i, src[i]);

        b.cx(cin_i, src[i]);
        b.ccx(ctrl, src[i], dst[i]);
        b.cx(cin_i, src[i]);
    }
    b.and_u(src[0], dst[0], pool[0]);
    b.ccx(ctrl, src[0], dst[0]);
}

/// Pooled compare-only phase (for `erase_mbu(c_seam, ...)`):
/// Applies `(-1)^{ctrl & [(dst + src) >= 2^m]}` leaving `src`, `dst`, `pool`, `aux_zero` untouched.
/// Exact cost: `2*m - nc - 1` Toffoli (`15 T` for `m=10, nc=4`; `17 T` for `m=11, nc=4`).
pub fn cmp_phase_pooled(
    b: &mut B,
    ctrl: QubitId,
    src: &[QubitId],
    dst: &[QubitId],
    pool: &[QubitId],
    aux_zero: QubitId,
) {
    let m = src.len();
    assert_eq!(dst.len(), m);
    assert!(m >= 2);
    let nc = pool.len().min(m - 1);
    if nc == 0 {
        ttk_cmp_phase_0clean(b, ctrl, src, dst, aux_zero);
        return;
    }

    // 1. Bottom `nc` carries into `pool[0..nc]` (`nc` T)
    b.and_c(src[0], dst[0], pool[0]);
    for i in 1..nc {
        let cin = pool[i - 1];
        let cout = pool[i];
        b.cx(cin, src[i]);
        b.cx(cin, dst[i]);
        b.and_c(src[i], dst[i], cout);
        b.cx(cin, cout);
        b.cx(cin, dst[i]);
        b.cx(cin, src[i]);
    }

    // 2. Top `k = m - nc` TTK carries up + phase + down (`2*(k-1) + 1` T)
    let a = &src[nc..];
    let d = &dst[nc..];
    let k = a.len();
    let cin = pool[nc - 1];

    for j in 0..k {
        b.cx(a[j], d[j]);
    }
    for j in (1..k).rev() {
        b.cx(a[j - 1], a[j]);
    }
    b.cx(cin, a[0]);
    for j in 0..(k - 1) {
        b.ccx(d[j], a[j], a[j + 1]);
    }
    // Phase term 1: (-1)^(ctrl & d[k-1] & a[k-1]) (`1 T`)
    b.and_c(ctrl, d[k - 1], aux_zero);
    b.cz(aux_zero, a[k - 1]);
    b.and_u(ctrl, d[k - 1], aux_zero);

    for j in (1..k).rev() {
        b.ccx(d[j - 1], a[j - 1], a[j]);
    }
    b.cx(cin, a[0]);
    for j in 1..k {
        b.cx(a[j - 1], a[j]);
    }
    // Phase term 2: (-1)^(ctrl & a[k-1]) (`0 T`)
    b.cz(ctrl, a[k - 1]);
    for j in 0..k {
        b.cx(a[j], d[j]);
    }

    // 3. Uncompute bottom `nc` carries (`0 T`!)
    for i in (1..nc).rev() {
        let cin_i = pool[i - 1];
        let cout_i = pool[i];
        b.cx(cin_i, src[i]);
        b.cx(cin_i, dst[i]);
        b.cx(cin_i, cout_i);
        b.and_u(src[i], dst[i], cout_i);
        b.cx(cin_i, dst[i]);
        b.cx(cin_i, src[i]);
    }
    b.and_u(src[0], dst[0], pool[0]);
}

// ============================================================================
// 4. COMPLETE 4-CALLER LAYOUT-3 SEAM + MBU `c_seam` ERASURE
// ============================================================================

/// Execute the Layout-3 seam for any of the 4 arithmetic callers (`EarlyFwdValue`, `EarlyInvValue`,
/// `LateFwdCof`, `LateInvCof`).
///
/// Semantics:
/// - `EarlyFwdValue`: `A[sh..sh+Δ) -= a1 * B[0..Δ)`, `c_seam ^= a1 & borrow`.
/// - `EarlyInvValue`: `A[sh..sh+Δ) += a1 * B[0..Δ)`, `c_seam ^= a1 & carry`.
/// - `LateFwdCof`:    `t_A[sh..sh+Δ) += a1 * t_B[0..Δ)`, `c_seam ^= a1 & carry`.
/// - `LateInvCof`:    `t_A[sh..sh+Δ) -= a1 * t_B[0..Δ)`, `c_seam ^= a1 & borrow`.
///
/// Notice:
/// - `borrow(EarlyFwdValue) === carry(EarlyInvValue)` identically on all inputs!
/// - `carry(LateFwdCof) === borrow(LateInvCof)` identically on all inputs!
pub fn layout3_seam_apply(b: &mut B, w: &SeamWires, caller: SeamCaller, mode: SeamMode) {
    let delta = w.tmp.len();
    assert_eq!(w.ext.len(), delta);
    let (early, is_sub) = match caller {
        SeamCaller::EarlyFwdValue => (true, true),
        SeamCaller::EarlyInvValue => (true, false),
        SeamCaller::LateFwdCof => (false, false),
        SeamCaller::LateInvCof => (false, true),
    };
    let (dirty_pad, dirty_mcx) = w.dirty.split_at(64);
    let (slice, flip_mask) = build_seam_funnel_slice(w.core, dirty_pad, delta, w.env, early);

    // 1. Funnel `W_buf` (`slice[0..delta]`) from `core`
    apply_flip_mask(b, w.len_delta, flip_mask);
    funnel_align(b, &slice, w.len_delta, delta, false);
    let w_buf = &slice[..delta];

    // 2. Truncated shift of `tmp` by `sh`
    trunc_shift_down(b, w.tmp, w.sh, false);

    // 3. Swap `tmp[i] <-> w_buf[i]` for `i < delta - sh`
    match mode {
        SeamMode::Clean4 => {
            let q = b.alloc_n(4);
            swap_lt_sh_4clean(b, w.sh, w.tmp, w_buf, &q);
            // 4. Controlled add/sub on `w_buf` with carry/borrow-out into `c_seam` (reusing `q`!)
            if is_sub {
                for &qb in w_buf { b.x(qb); }
            }
            ctrl_add_cout_pooled(b, w.a1, w.ext, w_buf, w.c_seam, &q);
            if is_sub {
                for &qb in w_buf { b.x(qb); }
            }
            // 5. Un-swap
            swap_lt_sh_4clean(b, w.sh, w.tmp, w_buf, &q);
            b.free_n(&q);
        }
        SeamMode::Clean3 => {
            let q = b.alloc_n(3);
            swap_lt_sh_3clean(b, w.sh, w.tmp, w_buf, &q, dirty_mcx);
            if is_sub {
                for &qb in w_buf { b.x(qb); }
            }
            ctrl_add_cout_pooled(b, w.a1, w.ext, w_buf, w.c_seam, &q);
            if is_sub {
                for &qb in w_buf { b.x(qb); }
            }
            swap_lt_sh_3clean(b, w.sh, w.tmp, w_buf, &q, dirty_mcx);
            b.free_n(&q);
        }
        SeamMode::Clean2 | SeamMode::Clean0 => {
            swap_lt_sh_0clean(b, w.sh, w.tmp, w_buf, dirty_mcx);
            if is_sub {
                for &qb in w_buf { b.x(qb); }
            }
            ttk_ctrl_add_cout_0clean(b, w.a1, w.ext, w_buf, w.c_seam, dirty_mcx);
            if is_sub {
                for &qb in w_buf { b.x(qb); }
            }
            swap_lt_sh_0clean(b, w.sh, w.tmp, w_buf, dirty_mcx);
        }
    }

    // 6. Un-shift `tmp` and un-funnel `core`
    trunc_shift_down(b, w.tmp, w.sh, true);
    funnel_align(b, &slice, w.len_delta, delta, true);
    apply_flip_mask(b, w.len_delta, flip_mask);
}

/// Forward ghost-measurement of `c_seam` (0 Toffoli!). Returns the receipt bit for inverse repair.
pub fn layout3_seam_ghost_fwd(b: &mut B, c_seam: QubitId) -> BitId {
    let receipt = b.fresh_bits(1)[0];
    b.hmr_to(c_seam, receipt);
    receipt
}

/// Inverse MBU erasure of `c_seam` AFTER `i.value` (`EarlyInvValue`, post-state is `A_pre`, where
/// `c_seam == a1 & [A_pre[sh..sh+Δ) < B[0..Δ)]`) or AFTER `i.cof` (`LateInvCof`, post-state is
/// `t_A_pre`, where `c_seam == a1 & [t_A_pre[sh..sh+Δ) + t_B[0..Δ) >= 2^Δ]`).
///
/// Measures `c_seam` in X-basis into fresh classical bit `m` and repairs `(-1)^(m * c_seam)`
/// using the compare-only phase circuit inside `push_condition(m)` (`0.5x` expected Toffoli!).
/// On exit `c_seam == |0>` and is ready to be freed.
pub fn layout3_seam_erase_inv_mbu(
    b: &mut B,
    w: &SeamWires,
    inv_caller: SeamCaller,
    mode: SeamMode,
) {
    let delta = w.tmp.len();
    assert_eq!(w.ext.len(), delta);
    // In post-inverse state (which equals pre-forward state!):
    // - EarlyInvValue restored A_pre -> c_seam == a1 & [A_pre_slice < B_lo] => cmp_sub = true!
    // - LateInvCof restored t_A_pre  -> c_seam == a1 & [t_A_pre_slice + t_B_lo >= 2^Δ] => cmp_sub = false!
    let (early, cmp_sub) = match inv_caller {
        SeamCaller::EarlyInvValue => (true, true),
        SeamCaller::LateInvCof => (false, false),
        _ => panic!("layout3_seam_erase_inv_mbu expects an inverse caller"),
    };
    let (dirty_pad, dirty_mcx) = w.dirty.split_at(64);
    let (slice, flip_mask) = build_seam_funnel_slice(w.core, dirty_pad, delta, w.env, early);

    let m = b.fresh_bits(1)[0];
    b.hmr_to(w.c_seam, m);
    b.push_condition(m);

    apply_flip_mask(b, w.len_delta, flip_mask);
    funnel_align(b, &slice, w.len_delta, delta, false);
    let w_buf = &slice[..delta];
    trunc_shift_down(b, w.tmp, w.sh, false);

    match mode {
        SeamMode::Clean4 => {
            let q = b.alloc_n(4);
            swap_lt_sh_4clean(b, w.sh, w.tmp, w_buf, &q);
            if cmp_sub {
                for &qb in w_buf { b.x(qb); }
            }
            // `w.c_seam` was just measured to `|0>` by `hmr_to` -> reuse as `aux_zero` (`0` extra Q!)
            cmp_phase_pooled(b, w.a1, w.ext, w_buf, &q, w.c_seam);
            if cmp_sub {
                for &qb in w_buf { b.x(qb); }
            }
            swap_lt_sh_4clean(b, w.sh, w.tmp, w_buf, &q);
            b.free_n(&q);
        }
        SeamMode::Clean3 => {
            let q = b.alloc_n(3);
            swap_lt_sh_3clean(b, w.sh, w.tmp, w_buf, &q, dirty_mcx);
            if cmp_sub {
                for &qb in w_buf { b.x(qb); }
            }
            cmp_phase_pooled(b, w.a1, w.ext, w_buf, &q, w.c_seam);
            if cmp_sub {
                for &qb in w_buf { b.x(qb); }
            }
            swap_lt_sh_3clean(b, w.sh, w.tmp, w_buf, &q, dirty_mcx);
            b.free_n(&q);
        }
        SeamMode::Clean2 => {
            // `w.c_seam` was JUST measured to `|0>` -> reuse as 3rd clean ancilla in `swap_lt_sh_3clean`!
            let q = b.alloc_n(2);
            let q3 = [q[0], q[1], w.c_seam];
            swap_lt_sh_3clean(b, w.sh, w.tmp, w_buf, &q3, dirty_mcx);
            if cmp_sub {
                for &qb in w_buf { b.x(qb); }
            }
            cmp_phase_pooled(b, w.a1, w.ext, w_buf, &q, w.c_seam);
            if cmp_sub {
                for &qb in w_buf { b.x(qb); }
            }
            swap_lt_sh_3clean(b, w.sh, w.tmp, w_buf, &q3, dirty_mcx);
            b.free_n(&q);
        }
        SeamMode::Clean0 => {
            swap_lt_sh_0clean(b, w.sh, w.tmp, w_buf, dirty_mcx);
            if cmp_sub {
                for &qb in w_buf { b.x(qb); }
            }
            ttk_cmp_phase_0clean(b, w.a1, w.ext, w_buf, w.c_seam);
            if cmp_sub {
                for &qb in w_buf { b.x(qb); }
            }
            swap_lt_sh_0clean(b, w.sh, w.tmp, w_buf, dirty_mcx);
        }
    }

    trunc_shift_down(b, w.tmp, w.sh, true);
    funnel_align(b, &slice, w.len_delta, delta, true);
    apply_flip_mask(b, w.len_delta, flip_mask);

    b.pop_condition();
}

/// Optional standalone compare-only Layout-3 seam (e.g. if an exact full-width `f.drot` compare were ever
/// desired; note `046cfc2d`'s `top_compare` uses `WC = 28` top lanes inside `x_core`/`y_core` so `f.drot`
/// and `i.dundo` do NOT need a seam call). Computes `c_seam ^= a1 & [A[sh..sh+Δ) < B[0..Δ)]` without modifying `A`.
pub fn layout3_seam_cmp_only(b: &mut B, w: &SeamWires, early: bool, is_sub: bool, mode: SeamMode) {
    let delta = w.tmp.len();
    let (dirty_pad, dirty_mcx) = w.dirty.split_at(64);
    let (slice, flip_mask) = build_seam_funnel_slice(w.core, dirty_pad, delta, w.env, early);

    apply_flip_mask(b, w.len_delta, flip_mask);
    funnel_align(b, &slice, w.len_delta, delta, false);
    let w_buf = &slice[..delta];
    trunc_shift_down(b, w.tmp, w.sh, false);

    // Compare-only carry-out into `c_seam` (leaves `w_buf` unchanged): `2*m + 3` T (0-clean) or `2*m - nc + 1` T (4-clean)
    let cmp_cout_into = |b: &mut B, pool: &[QubitId]| {
        if is_sub {
            for &qb in w_buf { b.x(qb); }
        }
        let m = delta;
        if pool.len() >= 2 {
            let nc = (pool.len() - 1).min(m - 1);
            let aux = pool[nc];
            b.and_c(w.ext[0], w_buf[0], pool[0]);
            for i in 1..nc {
                let cin = pool[i - 1];
                let cout = pool[i];
                b.cx(cin, w.ext[i]);
                b.cx(cin, w_buf[i]);
                b.and_c(w.ext[i], w_buf[i], cout);
                b.cx(cin, cout);
                b.cx(cin, w_buf[i]);
                b.cx(cin, w.ext[i]);
            }
            let a = &w.ext[nc..];
            let d = &w_buf[nc..];
            let k = a.len();
            let cin = pool[nc - 1];
            for j in 0..k { b.cx(a[j], d[j]); }
            for j in (1..k).rev() { b.cx(a[j - 1], a[j]); }
            b.cx(cin, a[0]);
            for j in 0..(k - 1) { b.ccx(d[j], a[j], a[j + 1]); }
            b.and_c(w.a1, d[k - 1], aux);
            b.ccx(aux, a[k - 1], w.c_seam);
            b.and_u(w.a1, d[k - 1], aux);
            for j in (1..k).rev() { b.ccx(d[j - 1], a[j - 1], a[j]); }
            b.cx(cin, a[0]);
            for j in 1..k { b.cx(a[j - 1], a[j]); }
            b.ccx(w.a1, a[k - 1], w.c_seam);
            for j in 0..k { b.cx(a[j], d[j]); }
            for i in (1..nc).rev() {
                let cin_i = pool[i - 1];
                let cout_i = pool[i];
                b.cx(cin_i, w.ext[i]);
                b.cx(cin_i, w_buf[i]);
                b.cx(cin_i, cout_i);
                b.and_u(w.ext[i], w_buf[i], cout_i);
                b.cx(cin_i, w_buf[i]);
                b.cx(cin_i, w.ext[i]);
            }
            b.and_u(w.ext[0], w_buf[0], pool[0]);
        } else {
            for i in 1..m { b.cx(w.ext[i], w_buf[i]); }
            for i in (2..m).rev() { b.cx(w.ext[i - 1], w.ext[i]); }
            for i in 0..(m - 1) { b.ccx(w_buf[i], w.ext[i], w.ext[i + 1]); }
            and_dirty(b, &[(w.a1, false), (w_buf[m - 1], false), (w.ext[m - 1], false)], w.c_seam, dirty_mcx);
            for i in (1..m).rev() { b.ccx(w_buf[i - 1], w.ext[i - 1], w.ext[i]); }
            for i in 2..m { b.cx(w.ext[i - 1], w.ext[i]); }
            b.ccx(w.a1, w.ext[m - 1], w.c_seam);
            for i in 1..m { b.cx(w.ext[i], w_buf[i]); }
        }
        if is_sub {
            for &qb in w_buf { b.x(qb); }
        }
    };

    match mode {
        SeamMode::Clean4 => {
            let q = b.alloc_n(4);
            swap_lt_sh_4clean(b, w.sh, w.tmp, w_buf, &q);
            cmp_cout_into(b, &q);
            swap_lt_sh_4clean(b, w.sh, w.tmp, w_buf, &q);
            b.free_n(&q);
        }
        SeamMode::Clean3 => {
            let q = b.alloc_n(3);
            swap_lt_sh_3clean(b, w.sh, w.tmp, w_buf, &q, dirty_mcx);
            cmp_cout_into(b, &q);
            swap_lt_sh_3clean(b, w.sh, w.tmp, w_buf, &q, dirty_mcx);
            b.free_n(&q);
        }
        SeamMode::Clean2 | SeamMode::Clean0 => {
            swap_lt_sh_0clean(b, w.sh, w.tmp, w_buf, dirty_mcx);
            cmp_cout_into(b, &[]);
            swap_lt_sh_0clean(b, w.sh, w.tmp, w_buf, dirty_mcx);
        }
    }

    trunc_shift_down(b, w.tmp, w.sh, true);
    funnel_align(b, &slice, w.len_delta, delta, true);
    apply_flip_mask(b, w.len_delta, flip_mask);
}

// ============================================================================
// 5. INDEPENDENT CLEAN-ROOM `BÉZOUT-TRUNC(Δ)` BULK MATERIALIZE / COMPRESS
//    (with `par`-symmetric canonical `c_which`, for cross-check & Phase-B peak audit)
// ============================================================================

/// 0-clean-ancilla uncontrolled TTK m-bit add (`dst <- dst + src mod 2^m`, `2m - 3` T for `m>=2`).
pub fn ttk_add_0anc(b: &mut B, src: &[QubitId], dst: &[QubitId]) {
    let m = src.len();
    assert_eq!(dst.len(), m);
    if m == 0 { return; }
    if m == 1 { b.cx(src[0], dst[0]); return; }
    for i in 1..m { b.cx(src[i], dst[i]); }
    for i in (2..m).rev() { b.cx(src[i - 1], src[i]); }
    for i in 0..(m - 1) { b.ccx(dst[i], src[i], src[i + 1]); }
    for i in (1..m).rev() {
        b.cx(src[i], dst[i]);
        b.ccx(dst[i - 1], src[i - 1], src[i]);
    }
    for i in 1..(m - 1) { b.cx(src[i], src[i + 1]); }
    for i in 0..m { b.cx(src[i], dst[i]); }
}

/// 0-clean-ancilla uncontrolled TTK m-bit sub (`dst <- dst - src mod 2^m`, `2m - 3` T).
pub fn ttk_sub_0anc(b: &mut B, src: &[QubitId], dst: &[QubitId]) {
    for &q in dst { b.x(q); }
    ttk_add_0anc(b, src, dst);
    for &q in dst { b.x(q); }
}

/// 0-clean-ancilla controlled TTK m-bit add (`dst <- dst + ctrl * src mod 2^m`, `3m - 2` T).
pub fn ttk_ctrl_add_0anc(b: &mut B, ctrl: QubitId, src: &[QubitId], dst: &[QubitId]) {
    let m = src.len();
    assert_eq!(dst.len(), m);
    if m == 0 { return; }
    if m == 1 { b.ccx(ctrl, src[0], dst[0]); return; }
    for i in 1..m { b.cx(src[i], dst[i]); }
    for i in (2..m).rev() { b.cx(src[i - 1], src[i]); }
    for i in 0..(m - 1) { b.ccx(dst[i], src[i], src[i + 1]); }
    for i in (1..m).rev() {
        b.ccx(ctrl, src[i], dst[i]);
        b.ccx(dst[i - 1], src[i - 1], src[i]);
    }
    for i in 2..m { b.cx(src[i - 1], src[i]); }
    for i in 1..m { b.cx(src[i], dst[i]); }
    b.ccx(ctrl, src[0], dst[0]);
}

/// 0-clean-ancilla controlled TTK m-bit sub (`dst <- dst - ctrl * src mod 2^m`, `3m - 2` T).
pub fn ttk_ctrl_sub_0anc(b: &mut B, ctrl: QubitId, src: &[QubitId], dst: &[QubitId]) {
    for &q in dst { b.x(q); }
    ttk_ctrl_add_0anc(b, ctrl, src, dst);
    for &q in dst { b.x(q); }
}

/// 0-clean-ancilla Bézout Δ-bit kernel:
/// Given clean `tmp[0..Δ] == |0>^Δ`, fixed `u[0..Δ]`, `v[0..Δ]`, `odd_d[0..Δ]` (`odd_d[0] === 1`):
/// computes `tmp = (p_lo(Δ) - u * v) * odd_d^{-1} mod 2^Δ`.
/// Running with `inverse = true` uncomputes `tmp` back to `|0>^Δ` with exact inverse!
/// Exact cost (0 clean ancillas):
/// - `Δ = 8`: `162 T`
/// - `Δ = 10`: `263 T`
/// - `Δ = 11`: `321 T`
pub fn bezout_kernel_0anc(
    b: &mut B,
    tmp: &[QubitId],
    u: &[QubitId],
    v: &[QubitId],
    odd_d: &[QubitId],
    inverse: bool,
) {
    let delta = tmp.len();
    assert_eq!(u.len(), delta);
    assert_eq!(v.len(), delta);
    assert_eq!(odd_d.len(), delta);
    let plo = p_lo(delta);
    b.begin();
    // 1. tmp <- p_lo(delta)
    for i in 0..delta {
        if ((plo >> i) & 1) != 0 {
            b.x(tmp[i]);
        }
    }
    // 2. tmp <- (tmp - u * v) mod 2^delta
    for i in 0..delta {
        let m = delta - i;
        ttk_ctrl_sub_0anc(b, u[i], &v[..m], &tmp[i..]);
    }
    // 3. tmp <- tmp * odd_d^{-1} mod 2^delta (in-place 2-adic division)
    for bit in 0..(delta - 1) {
        let m = delta - 1 - bit;
        ttk_ctrl_sub_0anc(b, tmp[bit], &odd_d[1..(1 + m)], &tmp[(bit + 1)..]);
    }
    let rec = b.end();
    b.play(&rec, inverse);
}

/// Bulk `BÉZOUT-TRUNC(Δ)` wire bundle (matching `INTERFACES.md` + `DELTA-SPEC.md` `par`-symmetric `c_which`).
pub struct BzBulkWires<'a> {
    pub x_core: &'a [QubitId],   // len `257 - Δ`
    pub y_core: &'a [QubitId],   // len `256 - Δ` (virtual MSB `Y[256-Δ] === 1`)
    pub la_delta: &'a [QubitId], // len `6`
    pub diff: &'a [QubitId],     // len `6`
    pub par: QubitId,            // swap parity for `par`-symmetric canonical `c_which`
    pub c_which: QubitId,        // canonical ownership bit (`|0>` after `materialize`, live after `compress`)
    pub tmp: &'a [QubitId],      // len `Δ`: `|0>` before `materialize`, `A[0..Δ)` / `t_A[0..Δ)` after
    pub ext: &'a [QubitId],      // len `Δ`: persistent kept slice; `B[0..Δ)` / `t_B[0..Δ)` after `materialize`
    pub dirty: &'a [QubitId],    // borrowed `dy` wires
    pub early: bool,
    pub env: u16,
}

/// Build the 64-lane funnel slice for `t_B`/`t_A` (Early) or `A`/`B` (Late) at bulk slots.
/// - Early: `t_B[0..Δ]` sits bit-reversed at `x_core[256 - LA ..= 257 - Δ - LA]` (Wait: check!
///   `t_B[u]` is at `x_core[256 - LA - u]`, so `t_B[0]` is at `256 - LA`, `t_B[Δ-1]` at `256 - LA - (Δ-1)`.
///   Reversed slice `phys = (288 - env) - k` aligns `t_B[0..Δ]` LSB-first at `slice[0..Δ]` under `u = len_delta ^ 0b100000`!).
/// - Late: `A[0..Δ]` sits LSB-first at `x_core[w_core - LA .. w_core - LA + Δ]`.
///   Forward slice `phys = (w_core - 31 - env) + k` aligns `A[0..Δ]` LSB-first at `slice[0..Δ]` under `shift = len_delta ^ 0b011111`!
fn build_bz_funnel_slice(core: &[QubitId], delta: usize, env: u16, early: bool) -> (Vec<QubitId>, u8) {
    let w_core = 257 - delta;
    let slice_len = 63 + delta;
    let mut slice = Vec::with_capacity(slice_len);
    if early {
        let top = 288isize - env as isize;
        for k in 0..slice_len {
            let phys = (top - k as isize) as usize;
            assert!(phys < core.len(), "bulk bz early funnel out of bounds: env={env} phys={phys}");
            slice.push(core[phys]);
        }
        (slice, 0b100000)
    } else {
        let base = w_core as isize - 31 - env as isize;
        for k in 0..slice_len {
            let phys = (base + k as isize) as usize;
            assert!(phys < core.len(), "bulk bz late funnel out of bounds: env={env} phys={phys}");
            slice.push(core[phys]);
        }
        (slice, 0b011111)
    }
}

/// Toggle `c_which` by `par`-symmetric canonical ownership (`DELTA-SPEC.md` §1.2):
/// - Early: `(!t_B[0]) | (t_A[0] & par) = (!t_B[0]) ^ (t_B[0] & t_A[0] & par)`
/// - Late:  `(!A[0]) | (B[0] & par)     = (!A[0]) ^ (A[0] & B[0] & par)`
/// With `1` clean ancilla: `2 T` (`AndC` + `CCX` + `AndU`); with `0` clean ancillas: `4 T` (`and_dirty`).
fn toggle_par_sym_c_which(
    b: &mut B,
    x0: QubitId, // `t_B[0]` Early, `A[0]` Late
    y0: QubitId, // `t_A[0]` Early, `B[0]` Late
    par: QubitId,
    c_which: QubitId,
    dirty: &[QubitId],
    use_clean: bool,
) {
    b.x(c_which);
    b.cx(x0, c_which); // c_which ^= !x0
    if use_clean {
        let aux = b.alloc();
        b.and_c(x0, y0, aux);
        b.ccx(aux, par, c_which);
        b.and_u(x0, y0, aux);
        b.free(aux);
    } else {
        and_dirty(b, &[(x0, false), (y0, false), (par, false)], c_which, dirty);
    }
}

/// Bulk `materialize` (`compress = false`) or `compress` (`compress = true`) with `par`-symmetric `c_which`.
///
/// - `materialize` (`compress = false`):
///   Entry: `tmp = |0>^Δ`, `c_which` canonical (`par`-sym), `ext` holds kept slice.
///   Exit:  `c_which = |0>` (freed!), `tmp = A[0..Δ)` (Early) / `t_A[0..Δ)` (Late),
///          `ext = B[0..Δ)` (Early) / `t_B[0..Δ)` (Late); cores & `la_delta` restored.
/// - `compress` (`compress = true`): exact reverse!
///   Entry: `c_which = |0>`, `tmp = A[0..Δ)` / `t_A[0..Δ)`, `ext = B[0..Δ)` / `t_B[0..Δ)`.
///   Exit:  `tmp = |0>^Δ`, `c_which` canonical (`par`-sym), `ext` holds kept slice; cores & `la_delta` restored.
///
/// Exact bulk Toffoli cost (per direction, `use_clean = true`, `1` transient clean ancilla for `c_which`):
/// - 4 funnels: `4 * (6*Δ + 57)` (`468 T` @ `Δ=10`, `492 T` @ `Δ=11`)
/// - `LB_delta = LA_delta - diff` round-trip (`ttk_sub_0anc` + `ttk_add_0anc`, 6-bit): `2 * 9 = 18 T`!
///   (Note: W1 priced `44 T`, whereas 0-ancilla 6-bit TTK sub+add is ONLY **`18 T`**!)
/// - `c_which`-mux of `(wx, wy)` (`2*Δ` CSWAPs = `20 T` @ `Δ=10`) + `c_which` `ext <-> tmp` (`Δ` CSWAPs = `10 T`!)
///   (Wait: only `3*Δ` CSWAPs total, NOT `4*Δ`! Because `u = ext` doesn't need muxing — only `(v, odd_d)` swaps `wx <-> wy` (`2*Δ` round-trip) and `ext <-> tmp` (`Δ`)!)
/// - `bezout_kernel_0anc`: `263 T` @ `Δ=10`, `321 T` @ `Δ=11`
/// - `toggle_par_sym_c_which`: `2 T` (with 1 clean ancilla; `4 T` with 0 clean)
/// - **TOTAL per direction (`Δ=10`): `468 + 18 + 30 + 263 + 2 = 781 T` (`1,562 T` mat+comp vs `1,630 T` in `REPRICE.md`!)**
pub fn bz_bulk_mat_or_comp(b: &mut B, w: &BzBulkWires, compress: bool, use_clean_cw: bool) {
    let delta = w.tmp.len();
    assert_eq!(w.ext.len(), delta);

    let (sx, flip_x) = build_bz_funnel_slice(w.x_core, delta, w.env, w.early);
    let (sy, flip_y) = build_bz_funnel_slice(w.y_core, delta, w.env, w.early);

    // 1. Funnel X_core using LA_delta
    apply_flip_mask(b, w.la_delta, flip_x);
    funnel_align(b, &sx, w.la_delta, delta, false);
    apply_flip_mask(b, w.la_delta, flip_x);

    // 2. In-place LB_delta = LA_delta - diff (`9 T`), then funnel Y_core
    ttk_sub_0anc(b, w.diff, w.la_delta);
    apply_flip_mask(b, w.la_delta, flip_y);
    funnel_align(b, &sy, w.la_delta, delta, false);
    apply_flip_mask(b, w.la_delta, flip_y);

    let wx = &sx[..delta]; // Early: t_B[0..Δ]; Late: A[0..Δ]
    let wy = &sy[..delta]; // Early: t_A[0..Δ]; Late: B[0..Δ]

    // Notice symmetry between Early and Late!
    // - Early: c_which==0 => EXT=B_lo, TMP=A_lo = (p - EXT*t_A)/t_B => (v=wy, odd_d=wx)
    //          c_which==1 => EXT=A_lo, TMP=B_lo = (p - EXT*t_B)/t_A => (v=wx, odd_d=wy), then swap EXT<->TMP!
    // - Late:  c_which==0 => EXT=t_A_lo, TMP=t_B_lo = (p - EXT*B)/A => (v=wy, odd_d=wx), then swap EXT<->TMP so TMP=t_A, EXT=t_B!
    //          c_which==1 => EXT=t_B_lo, TMP=t_A_lo = (p - EXT*A)/B => (v=wx, odd_d=wy), NO swap needed (TMP=t_A, EXT=t_B)!
    // So:
    //   - Kernel ALWAYS uses `(v = wy, odd_d = wx)` when `c_which == 0`, swapped `(wx <-> wy)` when `c_which == 1`!
    //   - `EXT <-> TMP` swaps on `c_which` in Early, and on `!c_which` in Late!
    if !compress {
        // Materialize:
        for i in 0..delta { b.cswap(w.c_which, wx[i], wy[i]); }
        bezout_kernel_0anc(b, w.tmp, w.ext, wy, wx, false);
        for i in 0..delta { b.cswap(w.c_which, wx[i], wy[i]); }

        // Put canonical (A/t_A in TMP, B/t_B in EXT)
        if !w.early { b.x(w.c_which); }
        for i in 0..delta { b.cswap(w.c_which, w.ext[i], w.tmp[i]); }
        if !w.early { b.x(w.c_which); }

        // Uncompute par-symmetric canonical c_which -> |0>
        toggle_par_sym_c_which(b, wx[0], wy[0], w.par, w.c_which, w.dirty, use_clean_cw);
    } else {
        // Compress (exact reverse of materialize!):
        // Compute par-symmetric canonical c_which from |0>
        toggle_par_sym_c_which(b, wx[0], wy[0], w.par, w.c_which, w.dirty, use_clean_cw);

        // Move kept slice into EXT, drop slice into TMP
        if !w.early { b.x(w.c_which); }
        for i in 0..delta { b.cswap(w.c_which, w.ext[i], w.tmp[i]); }
        if !w.early { b.x(w.c_which); }

        // Uncompute TMP -> |0>^Δ
        for i in 0..delta { b.cswap(w.c_which, wx[i], wy[i]); }
        bezout_kernel_0anc(b, w.tmp, w.ext, wy, wx, true);
        for i in 0..delta { b.cswap(w.c_which, wx[i], wy[i]); }
    }

    // 3. Un-funnel Y_core, restore LA_delta += diff (`9 T`), un-funnel X_core
    apply_flip_mask(b, w.la_delta, flip_y);
    funnel_align(b, &sy, w.la_delta, delta, true);
    apply_flip_mask(b, w.la_delta, flip_y);
    ttk_add_0anc(b, w.diff, w.la_delta);

    apply_flip_mask(b, w.la_delta, flip_x);
    funnel_align(b, &sx, w.la_delta, delta, true);
    apply_flip_mask(b, w.la_delta, flip_x);
}

/// Zero-ring-shift `s_switch = 128` switch (`Early -> Late` when `inverse = false`, `Late -> Early` when
/// `inverse = true`) with `par`-symmetric canonical `c_which` and a SINGLE shared funnel pair!
///
/// Exact Toffoli cost (single direction, `Δ = 10`, `1c-cw`):
/// - 1 shared funnel pair (`4 * 117 = 468 T`) + `LB_delta` round-trip (`18 T`)
/// - Early `materialize` (`20 + 263 + 10 + 2 = 295 T`)
/// - Pure wire `SWAP`s (`0 T`!): swaps `TMP`/`EXT` with funnelled `t_B`/`t_A` into Late orientation
/// - Late `compress` (`2 + 10 + 20 + 263 = 295 T`)
/// - **TOTAL = `1,076 T` per switch (`× 4` per `point_add` = `4,304 T` total!), `Peak = 787 Q <= 790 Q`!**
pub fn bz_switch_128(b: &mut B, w: &BzBulkWires, inverse: bool, use_clean_cw: bool) {
    let delta = w.tmp.len();
    assert_eq!(w.ext.len(), delta);
    // At s_switch = 128 (env = 119..120), `min(LA, LB) >= 88` and `min(bl(t_A), bl(t_B)) >= 100`,
    // so both `t_B/t_A` (Early) and `A/B` (Late) are 100% strictly in bounds at the EXACT SAME
    // `Δ` lanes `x_core[w_core - LA ..= 256 - LA]` and `y_core[w_core - LB ..= 256 - LB]`!
    // Early reversed funnel (`phys = 288 - env - k`) aligns:
    //   `sx[u] = x_core[256 - LA - u]` (`u = 0..delta`) = Early `t_B[u]` = Late `A[delta - 1 - u]`!
    //   `sy[u] = y_core[256 - LB - u]` (`u = 0..delta`) = Early `t_A[u]` = Late `B[delta - 1 - u]`!
    let (sx, flip_x) = build_bz_funnel_slice(w.x_core, delta, w.env, true);
    let (sy, flip_y) = build_bz_funnel_slice(w.y_core, delta, w.env, true);

    // 1. Funnel X_core (by LA_delta) and Y_core (by LB_delta = LA_delta - diff) ONCE
    apply_flip_mask(b, w.la_delta, flip_x);
    funnel_align(b, &sx, w.la_delta, delta, false);
    apply_flip_mask(b, w.la_delta, flip_x);

    ttk_sub_0anc(b, w.diff, w.la_delta);
    apply_flip_mask(b, w.la_delta, flip_y);
    funnel_align(b, &sy, w.la_delta, delta, false);
    apply_flip_mask(b, w.la_delta, flip_y);

    let wx_early = &sx[..delta]; // LSB-first Early `t_B[0..Δ]`
    let wy_early = &sy[..delta]; // LSB-first Early `t_A[0..Δ]`
    // Reversed views give LSB-first Late `A[0..Δ]` and `B[0..Δ]` on the EXACT SAME physical wires!
    let wx_late: Vec<QubitId> = wx_early.iter().rev().copied().collect();
    let wy_late: Vec<QubitId> = wy_early.iter().rev().copied().collect();

    if !inverse {
        // Early -> Late:
        // (a) Early materialize into TMP=A_lo, EXT=B_lo, c_which -> |0>
        for i in 0..delta { b.cswap(w.c_which, wx_early[i], wy_early[i]); }
        bezout_kernel_0anc(b, w.tmp, w.ext, wy_early, wx_early, false);
        for i in 0..delta { b.cswap(w.c_which, wx_early[i], wy_early[i]); }
        for i in 0..delta { b.cswap(w.c_which, w.ext[i], w.tmp[i]); }
        toggle_par_sym_c_which(b, wx_early[0], wy_early[0], w.par, w.c_which, w.dirty, use_clean_cw);

        // (b) Pure wire SWAPs (0 T!):
        //   wx_late[j] <- A[j], wy_late[j] <- B[j], TMP[j] <- t_A[j], EXT[j] <- t_B[j]
        for u in 0..delta {
            b.swap(w.tmp[delta - 1 - u], wx_early[u]);
            b.swap(w.ext[delta - 1 - u], wy_early[u]);
        }
        for u in 0..delta {
            b.swap(w.tmp[u], w.ext[delta - 1 - u]);
        }

        // (c) Late compress: compute Late par-sym c_which, move kept to EXT, uncompute TMP -> |0>^Δ
        toggle_par_sym_c_which(b, wx_late[0], wy_late[0], w.par, w.c_which, w.dirty, use_clean_cw);
        b.x(w.c_which);
        for i in 0..delta { b.cswap(w.c_which, w.ext[i], w.tmp[i]); }
        b.x(w.c_which);
        for i in 0..delta { b.cswap(w.c_which, wx_late[i], wy_late[i]); }
        bezout_kernel_0anc(b, w.tmp, w.ext, &wy_late, &wx_late, true);
        for i in 0..delta { b.cswap(w.c_which, wx_late[i], wy_late[i]); }
    } else {
        // Late -> Early (exact reverse!):
        // (a) Late materialize into TMP=t_A_lo, EXT=t_B_lo, c_which -> |0>
        for i in 0..delta { b.cswap(w.c_which, wx_late[i], wy_late[i]); }
        bezout_kernel_0anc(b, w.tmp, w.ext, &wy_late, &wx_late, false);
        for i in 0..delta { b.cswap(w.c_which, wx_late[i], wy_late[i]); }
        b.x(w.c_which);
        for i in 0..delta { b.cswap(w.c_which, w.ext[i], w.tmp[i]); }
        b.x(w.c_which);
        toggle_par_sym_c_which(b, wx_late[0], wy_late[0], w.par, w.c_which, w.dirty, use_clean_cw);

        // (b) Reverse pure wire SWAPs (0 T!)
        for u in (0..delta).rev() {
            b.swap(w.tmp[u], w.ext[delta - 1 - u]);
        }
        for u in (0..delta).rev() {
            b.swap(w.ext[delta - 1 - u], wy_early[u]);
            b.swap(w.tmp[delta - 1 - u], wx_early[u]);
        }

        // (c) Early compress: compute Early par-sym c_which, move kept to EXT, uncompute TMP -> |0>^Δ
        toggle_par_sym_c_which(b, wx_early[0], wy_early[0], w.par, w.c_which, w.dirty, use_clean_cw);
        for i in 0..delta { b.cswap(w.c_which, w.ext[i], w.tmp[i]); }
        for i in 0..delta { b.cswap(w.c_which, wx_early[i], wy_early[i]); }
        bezout_kernel_0anc(b, w.tmp, w.ext, wy_early, wx_early, true);
        for i in 0..delta { b.cswap(w.c_which, wx_early[i], wy_early[i]); }
    }

    // 2. Un-funnel Y_core, restore LA_delta += diff, un-funnel X_core
    apply_flip_mask(b, w.la_delta, flip_y);
    funnel_align(b, &sy, w.la_delta, delta, true);
    apply_flip_mask(b, w.la_delta, flip_y);
    ttk_add_0anc(b, w.diff, w.la_delta);

    apply_flip_mask(b, w.la_delta, flip_x);
    funnel_align(b, &sx, w.la_delta, delta, true);
    apply_flip_mask(b, w.la_delta, flip_x);
}

// ============================================================================
// 6. EXHAUSTIVE STOCK `Simulator` VERIFICATION & MEASUREMENT SUITE
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use crate::circuit::{Op, OperationType, NO_BIT};
    use crate::sim::Simulator;
    use sha3::digest::{ExtendableOutput, Update};

    struct Rng(u64);
    impl Rng {
        fn next(&mut self) -> u64 {
            self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
            let mut z = self.0;
            z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
            z ^ (z >> 31)
        }
        fn range(&mut self, n: u64) -> u64 { self.next() % n }
    }

    fn count_ops(ops: &[Op]) -> (usize, u64, f64) {
        let mut weight = 1.0f64;
        let mut stack = Vec::new();
        let mut native = 0u64;
        let mut expected = 0.0f64;
        for op in ops {
            match op.kind {
                OperationType::PushCondition => { stack.push(weight); weight *= 0.5; }
                OperationType::PopCondition => weight = stack.pop().expect("balanced"),
                OperationType::CCX | OperationType::CCZ => {
                    native += 1;
                    expected += weight * if op.c_condition == NO_BIT { 1.0 } else { 0.5 };
                }
                _ => {}
            }
        }
        assert!(stack.is_empty());
        (ops.len(), native, expected)
    }

    /// Run `046cfc2d`'s exact post-optimization pipeline on a standalone block op stream.
    fn run_postpasses(mut ops: Vec<Op>) -> Vec<Op> {
        let _ = crate::point_add::cancel_adjacent_ccx(&mut ops);
        for _ in 1..=16 {
            let prev = count_ops(&ops);
            ops = crate::point_add::truth_simplify::simplify_products(ops);
            if count_ops(&ops) == prev { break; }
        }
        ops = crate::point_add::classical_wide::simplify_products(ops);
        ops = crate::point_add::cond_pass::run_with(ops, "mfsur");
        ops = crate::point_add::frontier_rewrite::apply(ops);
        ops = crate::point_add::lease_pass::run(ops);
        ops
    }

    fn max_qubit_id(ops: &[Op]) -> u64 {
        let mut mx = 0u64;
        for op in ops {
            for q in [op.q_target, op.q_control1, op.q_control2] {
                if q != crate::circuit::NO_QUBIT {
                    mx = mx.max(q.0 + 1);
                }
            }
        }
        mx
    }

    fn max_bit_id(ops: &[Op]) -> usize {
        let mut mx = 1usize;
        for op in ops {
            if op.c_target != NO_BIT { mx = mx.max(op.c_target.0 as usize + 1); }
            if op.c_condition != NO_BIT { mx = mx.max(op.c_condition.0 as usize + 1); }
        }
        mx
    }

    fn set_reg_shot<R: sha3::digest::XofReader>(sim: &mut Simulator<'_, R>, reg: &[QubitId], val: u64, shot: usize) {
        let mask = 1u64 << shot;
        for (i, &q) in reg.iter().enumerate() {
            if ((val >> i) & 1) != 0 {
                sim.qubits[q.0 as usize] |= mask;
            } else {
                sim.qubits[q.0 as usize] &= !mask;
            }
        }
    }

    fn get_reg_shot<R: sha3::digest::XofReader>(sim: &Simulator<'_, R>, reg: &[QubitId], shot: usize) -> u64 {
        let mut v = 0u64;
        for (i, &q) in reg.iter().enumerate() {
            if ((sim.qubits[q.0 as usize] >> shot) & 1) != 0 {
                v |= 1u64 << i;
            }
        }
        v
    }

    fn set_bit_shot<R: sha3::digest::XofReader>(sim: &mut Simulator<'_, R>, q: QubitId, bit: u64, shot: usize) {
        let mask = 1u64 << shot;
        if (bit & 1) != 0 {
            sim.qubits[q.0 as usize] |= mask;
        } else {
            sim.qubits[q.0 as usize] &= !mask;
        }
    }

    fn get_bit_shot<R: sha3::digest::XofReader>(sim: &Simulator<'_, R>, q: QubitId, shot: usize) -> u64 {
        (sim.qubits[q.0 as usize] >> shot) & 1
    }

    fn div_2adic_ref(mut r: u64, odd_d: u64, delta: usize) -> u64 {
        let mask = (1u64 << delta) - 1;
        r &= mask;
        assert_eq!(odd_d & 1, 1);
        let d_hi = (odd_d & mask) ^ 1;
        for bit in 0..delta {
            if ((r >> bit) & 1) != 0 {
                r = r.wrapping_sub(d_hi << bit) & mask;
            }
        }
        r
    }

    fn canon_cw_par_sym(x0: u64, y0: u64, par: u64) -> u64 {
        assert!((x0 | y0) == 1);
        if x0 == 0 { 1 } else if y0 == 0 { 0 } else { par }
    }

    /// Exhaustively verify a single `(delta, early, env, mode)` seam round-trip (`Fwd` -> check value ->
    /// `Ghost Hmr` -> `Inv` -> `ZIf repair` -> `MBU erase`) across 64 parallel shots x `n_batches`
    /// covering ALL `sh ∈ 0..31`, `a1 ∈ {0,1}`, boundary `LA/LB`, and random dirty `dy`!
    /// Also runs `046cfc2d` post-passes and verifies post-pass exact equivalence!
    fn verify_and_measure_seam_case(
        delta: usize,
        early: bool,
        env: u16,
        mode: SeamMode,
        n_batches: usize,
        label: &str,
        test_postpass: bool,
    ) -> (u64, u64, f64, u64, u64, f64) {
        let w_core = 257 - delta;
        let core_len = if early { w_core } else { w_core - 1 };
        let (fwd_caller, inv_caller) = if early {
            (SeamCaller::EarlyFwdValue, SeamCaller::EarlyInvValue)
        } else {
            (SeamCaller::LateFwdCof, SeamCaller::LateInvCof)
        };

        // Build full 790-Q Phase-B context (782 base + a1 + c_seam = 784; +2 simulated z0/d in Fwd = 786!)
        // Allocate exact 782-Q materialized base so `b.peak` is the TRUE Phase-B peak!
        let mut b = B::new();
        let x_core = b.alloc_n(w_core);
        let y_core = b.alloc_n(w_core - 1);
        let ext = b.alloc_n(delta);
        let tmp = b.alloc_n(delta);
        let dirty = b.alloc_n(256); // dy
        let _par = b.alloc();
        let la_delta = b.alloc_n(6);
        let diff = b.alloc_n(6);
        assert_eq!(b.live, 782, "materialized base must be exact 782 Q");

        let a1 = b.alloc();
        let c_seam = b.alloc();
        // Optional extra live wires at binding forward s>=211 (d + z0 = 2 Q -> 786 Q base):
        let extra_fwd = if !early && env <= 32 { b.alloc_n(2) } else { vec![] };
        let live_before_seam = b.live;

        // Declare all pre-existing live inputs so `046cfc2d` post-passes do not constant-fold them to |0>!
        // (`c_seam` is intentionally NOT declared as arbitrary input because it starts at clean |0>!)
        let mut live_inputs: Vec<QubitId> = Vec::with_capacity(live_before_seam as usize);
        live_inputs.extend_from_slice(&x_core);
        live_inputs.extend_from_slice(&y_core);
        live_inputs.extend_from_slice(&ext);
        live_inputs.extend_from_slice(&tmp);
        live_inputs.extend_from_slice(&dirty);
        live_inputs.push(_par);
        live_inputs.extend_from_slice(&la_delta);
        live_inputs.extend_from_slice(&diff);
        live_inputs.push(a1);
        live_inputs.extend_from_slice(&extra_fwd);
        b.declare_qubits(0, &live_inputs);
        let decl_hdr = b.ops.clone();

        let core = if early { &x_core } else { &y_core };
        let wires = SeamWires {
            core,
            tmp: &tmp,
            ext: &ext,
            len_delta: &la_delta,
            sh: &diff[..5],
            a1,
            c_seam,
            dirty: &dirty,
            env,
        };

        // --- Record FORWARD seam ---
        let fwd_start = b.ops.len();
        b.take_sect_peak();
        layout3_seam_apply(&mut b, &wires, fwd_caller, mode);
        let fwd_peak = b.take_sect_peak();
        let fwd_ops_only = b.ops[fwd_start..].to_vec();
        let (_, fwd_raw_t, _) = count_ops(&fwd_ops_only);
        let receipt = layout3_seam_ghost_fwd(&mut b, c_seam);

        // --- Record INVERSE seam + phase repair + MBU erase ---
        let inv_start = b.ops.len();
        b.take_sect_peak();
        layout3_seam_apply(&mut b, &wires, inv_caller, mode);
        b.z_if(c_seam, receipt);
        layout3_seam_erase_inv_mbu(&mut b, &wires, inv_caller, mode);
        let inv_peak = b.take_sect_peak();
        let inv_ops_only = b.ops[inv_start..].to_vec();
        let (_, inv_raw_static_t, inv_raw_exp_t) = count_ops(&inv_ops_only);

        let peak_total = fwd_peak.max(inv_peak);
        assert!(
            peak_total <= 790,
            "{label}: peak {peak_total} > 790 (live_before={live_before_seam})"
        );
        b.free_n(&extra_fwd);
        b.free(c_seam);
        b.free(a1);

        // --- Simulate FORWARD ONLY (value & c_seam & dirty & scratch check) AND FULL ROUND-TRIP (reversibility & phase=0!) ---
        let all_ops_raw = b.ops.clone();
        let all_ops_post = if test_postpass { Some(run_postpasses(all_ops_raw.clone())) } else { None };
        let fwd_post_t = if test_postpass {
            let mut f = decl_hdr.clone();
            f.extend_from_slice(&fwd_ops_only);
            count_ops(&run_postpasses(f)).2
        } else {
            fwd_raw_t as f64
        };
        let inv_post_exp_t = if test_postpass {
            // Note: do NOT pass `receipt` as constant 0 — keep `inv` header with `decl_hdr` + dummy `Hmr` on a fresh qubit to mark `receipt` unknown!
            let mut iv = decl_hdr.clone();
            let mut hmr_dummy = Op::empty();
            hmr_dummy.kind = OperationType::Hmr;
            hmr_dummy.q_target = QubitId(b.width()); // never touched by inv
            hmr_dummy.c_target = receipt;
            iv.push(hmr_dummy);
            iv.extend_from_slice(&inv_ops_only);
            count_ops(&run_postpasses(iv)).2
        } else {
            inv_raw_exp_t
        };

        let mut rng = Rng(0xB17A_0000 ^ ((delta as u64) << 16) ^ (env as u64) ^ (early as u64));
        let mask_d = (1u64 << delta) - 1;
        let width = b.width() as usize;
        let nbits = max_bit_id(&all_ops_raw);

        for batch in 0..n_batches {
            let mut h = sha3::Shake256::default();
            h.update(label.as_bytes());
            h.update(&batch.to_le_bytes());
            let mut xof = h.finalize_xof();

            let mut sim_fwd = Simulator::new(width, nbits, &mut xof);
            let mut h2 = sha3::Shake256::default();
            h2.update(label.as_bytes());
            h2.update(&batch.to_le_bytes());
            let mut xof2 = h2.finalize_xof();
            let mut sim_rt = Simulator::new(width, nbits, &mut xof2);

            let mut h3 = sha3::Shake256::default();
            h3.update(label.as_bytes());
            h3.update(&batch.to_le_bytes());
            let mut xof3 = h3.finalize_xof();
            let mut sim_post = all_ops_post.as_ref().map(|p| Simulator::new(width, max_bit_id(p), &mut xof3));

            // Save expected values per shot
            let mut exp_a_post = [0u64; 64]; // low 64 bits of updated A (or t_A)
            let mut exp_c_seam = [0u64; 64];
            let mut init_a_full = [0u64; 64];
            let mut init_b_lo = [0u64; 64];
            let mut init_sh = [0u64; 64];
            let mut init_len_actual = [0isize; 64];
            let mut init_a1 = [0u64; 64];
            let mut init_core_snap: Vec<[u64; 64]> = vec![[0u64; 64]; core_len];
            let mut init_dirty_snap: Vec<[u64; 64]> = vec![[0u64; 64]; 256];

            for shot in 0..64 {
                // Cover ALL sh in 0..=25 (plus 26..31) and edge LA/LB!
                let sh = ((batch * 64 + shot) % 32) as u64;
                let a1_v = if (shot % 7) == 0 { 0 } else { 1 };

                // Pick valid signed len_delta in [-32, +31] matching real walk bounds:
                // - Early: len = LB in [88..=255], LA_drot = LB + sh <= 256
                // - Late:  len = LA_drot in [0..=170], LB = LA_drot - sh >= 1 (if a1 == 1)
                let (len_actual, a1_eff) = if early {
                    let lo_lb = (env as isize - 32).max(88);
                    let hi_lb = (env as isize + 31).min(256 - sh as isize).min(255);
                    if lo_lb > hi_lb {
                        let lb = (env as isize - 32).max(88).min(255);
                        (lb, 0u64) // force a1=0 if sh pushes LA>256
                    } else {
                        let span = (hi_lb - lo_lb + 1) as u64;
                        let lb = if shot < 4 { hi_lb } else if shot < 8 { lo_lb } else { lo_lb + rng.range(span) as isize };
                        (lb, a1_v)
                    }
                } else {
                    let lo_la = (env as isize - 32).max(0);
                    let hi_la = (env as isize + 31).min(170);
                    let min_active_la = (sh as isize + 1).max(lo_la);
                    if shot == 0 && lo_la == 0 {
                        (0isize, 0u64) // explicit DONE (LA=0, a1=0)!
                    } else if shot == 1 && lo_la <= 1 && sh == 0 {
                        (1isize, 1u64) // explicit final active step (LA=1, LB=1, sh=0)!
                    } else if min_active_la > hi_la {
                        let la = lo_la + rng.range((hi_la - lo_la + 1) as u64) as isize;
                        (la, 0u64)
                    } else {
                        let span = (hi_la - min_active_la + 1) as u64;
                        let la = if shot < 6 { min_active_la } else { min_active_la + rng.range(span) as isize };
                        (la, a1_v)
                    }
                };
                let len_delta_signed = len_actual - env as isize;
                assert!((-32..=31).contains(&len_delta_signed));
                let len_delta_u6 = (len_delta_signed as u64) & 0x3F;

                let a_full = rng.next() & ((1u64 << 50) - 1);
                let b_lo = rng.next() & mask_d;
                let a_lo = a_full & mask_d;

                // Random background on entire core + dirty
                for i in 0..core_len {
                    let bit = rng.next() & 1;
                    init_core_snap[i][shot] = bit;
                }
                for i in 0..256 {
                    let bit = rng.next() & 1;
                    init_dirty_snap[i][shot] = bit;
                }

                // Place active A[sh + pos] (for sh + pos >= delta) into core at exact Option-B coordinates
                for pos in 0..delta {
                    let bit_j = sh as usize + pos;
                    if bit_j >= delta {
                        let phys = if early {
                            w_core as isize - len_actual + pos as isize
                        } else {
                            256isize - len_actual - pos as isize
                        };
                        if a1_eff == 1 {
                            assert!(
                                phys >= 0 && (phys as usize) < core_len,
                                "BUG: active pos out of bounds! early={early} env={env} len={len_actual} sh={sh} pos={pos} phys={phys}"
                            );
                        }
                        if phys >= 0 && (phys as usize) < core_len {
                            init_core_snap[phys as usize][shot] = (a_full >> bit_j) & 1;
                        }
                    }
                }

                // Load into all simulators
                for sim in [&mut sim_fwd, &mut sim_rt].into_iter().chain(sim_post.iter_mut()) {
                    for i in 0..core_len { set_bit_shot(sim, core[i], init_core_snap[i][shot], shot); }
                    for i in 0..256 { set_bit_shot(sim, dirty[i], init_dirty_snap[i][shot], shot); }
                    set_reg_shot(sim, &tmp, a_lo, shot);
                    set_reg_shot(sim, &ext, b_lo, shot);
                    set_reg_shot(sim, &la_delta, len_delta_u6, shot);
                    set_reg_shot(sim, &diff[..5], sh, shot);
                    set_bit_shot(sim, a1, a1_eff, shot);
                    set_bit_shot(sim, c_seam, 0, shot);
                }

                // Independent integer reference for forward seam
                let a_slice = (a_full >> sh) & mask_d;
                let (slice_post, c_exp) = if a1_eff == 0 {
                    (a_slice, 0u64)
                } else if early {
                    // EarlyFwdValue: A_slice -= B_lo
                    (a_slice.wrapping_sub(b_lo) & mask_d, u64::from(a_slice < b_lo))
                } else {
                    // LateFwdCof: t_A_slice += t_B_lo
                    let sum = a_slice + b_lo;
                    (sum & mask_d, sum >> delta)
                };
                exp_a_post[shot] = slice_post;
                exp_c_seam[shot] = c_exp;
                init_a_full[shot] = a_full;
                init_b_lo[shot] = b_lo;
                init_sh[shot] = sh;
                init_len_actual[shot] = len_actual;
                init_a1[shot] = a1_eff;
            }

            // 1. Check FORWARD seam values + c_seam + untouched bits + dirty + phase==0
            sim_fwd.apply_iter(fwd_ops_only.iter());
            assert_eq!(sim_fwd.phase, 0, "{label}: nonzero phase after fwd seam");
            for shot in 0..64 {
                let sh = init_sh[shot] as usize;
                let got_tmp = get_reg_shot(&sim_fwd, &tmp, shot);
                let got_ext = get_reg_shot(&sim_fwd, &ext, shot);
                let got_c = get_bit_shot(&sim_fwd, c_seam, shot);
                assert_eq!(got_ext, init_b_lo[shot], "{label}: ext corrupted shot={shot}");
                assert_eq!(got_c, exp_c_seam[shot], "{label}: c_seam mismatch shot={shot} sh={sh} a1={}", init_a1[shot]);
                // Check updated slice bits
                for pos in 0..delta {
                    let bit_j = sh + pos;
                    let got_bit = if bit_j < delta {
                        (got_tmp >> bit_j) & 1
                    } else {
                        let phys = if early {
                            w_core as isize - init_len_actual[shot] + pos as isize
                        } else {
                            256isize - init_len_actual[shot] - pos as isize
                        };
                        if phys >= 0 && (phys as usize) < core_len {
                            get_bit_shot(&sim_fwd, core[phys as usize], shot)
                        } else {
                            assert_eq!(init_a1[shot], 0);
                            (exp_a_post[shot] >> pos) & 1
                        }
                    };
                    if init_a1[shot] == 1 {
                        assert_eq!(got_bit, (exp_a_post[shot] >> pos) & 1, "{label}: bit mismatch shot={shot} sh={sh} pos={pos}");
                    }
                }
                // Check untouched lower bits of tmp[0..min(sh, delta))
                for idx in 0..sh.min(delta) {
                    assert_eq!((got_tmp >> idx) & 1, (init_a_full[shot] >> idx) & 1, "{label}: tmp[{idx}] corrupted");
                }
                // Check ALL dirty wires untouched
                for i in 0..256 {
                    assert_eq!(get_bit_shot(&sim_fwd, dirty[i], shot), init_dirty_snap[i][shot], "{label}: dirty[{i}] corrupted fwd");
                }
                // Check untouched core wires outside active range
                for phys in 0..core_len {
                    let is_active = if init_a1[shot] == 0 {
                        false
                    } else if early {
                        let lo_p = w_core as isize - init_len_actual[shot] + (delta.saturating_sub(sh)) as isize;
                        let hi_p = w_core as isize - init_len_actual[shot] + delta as isize;
                        (phys as isize) >= lo_p && (phys as isize) < hi_p
                    } else {
                        let hi_p = 256isize - init_len_actual[shot] - (delta.saturating_sub(sh)) as isize;
                        let lo_p = 256isize - init_len_actual[shot] - (delta as isize - 1);
                        (phys as isize) >= lo_p && (phys as isize) <= hi_p
                    };
                    if !is_active {
                        assert_eq!(get_bit_shot(&sim_fwd, core[phys], shot), init_core_snap[phys][shot], "{label}: core[{phys}] corrupted fwd");
                    }
                }
            }
            // Check clean scratch returned to |0>
            for qid in live_before_seam as usize..width {
                assert_eq!(sim_fwd.qubits[qid], 0, "{label}: scratch q{qid} leaked after fwd");
            }

            // 2. Check FULL ROUND-TRIP (Fwd + Ghost + Inv + ZIf + MBU erase) == EXACT IDENTITY + PHASE == 0!
            sim_rt.apply_iter(all_ops_raw.iter());
            assert_eq!(sim_rt.phase, 0, "{label}: nonzero phase after round-trip! phase={:#x}", sim_rt.phase);
            for shot in 0..64 {
                assert_eq!(get_reg_shot(&sim_rt, &tmp, shot), init_a_full[shot] & mask_d, "{label}: tmp not restored");
                assert_eq!(get_reg_shot(&sim_rt, &ext, shot), init_b_lo[shot], "{label}: ext not restored");
                assert_eq!(get_bit_shot(&sim_rt, c_seam, shot), 0, "{label}: c_seam not erased");
                for i in 0..core_len {
                    assert_eq!(get_bit_shot(&sim_rt, core[i], shot), init_core_snap[i][shot], "{label}: core[{i}] not restored");
                }
                for i in 0..256 {
                    assert_eq!(get_bit_shot(&sim_rt, dirty[i], shot), init_dirty_snap[i][shot], "{label}: dirty[{i}] not restored");
                }
            }
            for qid in live_before_seam as usize..width {
                assert_eq!(sim_rt.qubits[qid], 0, "{label}: scratch q{qid} leaked after round-trip");
            }

            // 3. Check POST-PASS round-trip equivalence if requested
            if let (Some(post_ops), Some(mut sp)) = (all_ops_post.as_ref(), sim_post) {
                let post_q = max_qubit_id(post_ops);
                assert!(post_q <= 790, "{label}: post-pass exceeded 790 Q ({post_q})!");
                sp.apply_iter(post_ops.iter());
                assert_eq!(sp.phase, 0, "{label}: nonzero phase after post-pass round-trip!");
                for shot in 0..64 {
                    assert_eq!(get_reg_shot(&sp, &tmp, shot), init_a_full[shot] & mask_d);
                    assert_eq!(get_reg_shot(&sp, &ext, shot), init_b_lo[shot]);
                    assert_eq!(get_bit_shot(&sp, c_seam, shot), 0);
                    for i in 0..core_len {
                        assert_eq!(get_bit_shot(&sp, core[i], shot), init_core_snap[i][shot]);
                    }
                    for i in 0..256 {
                        assert_eq!(get_bit_shot(&sp, dirty[i], shot), init_dirty_snap[i][shot]);
                    }
                }
            }
        }

        let avg_slot_raw = 0.5 * (fwd_raw_t as f64 + inv_raw_exp_t);
        let avg_slot_post = 0.5 * (fwd_post_t + inv_post_exp_t);
        println!(
            "  {label:<38} | peak={peak_total:3} Q (base={live_before_seam}) | raw: fwd={fwd_raw_t:3} T, inv={inv_raw_exp_t:5.1} T ({inv_raw_static_t:4} stat), avg={avg_slot_raw:6.2} T/slot | post: fwd={fwd_post_t:5.1}, inv={inv_post_exp_t:5.1}, avg={avg_slot_post:6.2} T/slot"
        );
        (peak_total, fwd_raw_t, inv_raw_exp_t, inv_raw_static_t, fwd_post_t as u64, avg_slot_post)
    }

    /// Verify and measure independent bulk `BÉZOUT-TRUNC(Δ)` materialize + compress (with `par`-sym `c_which`).
    fn verify_and_measure_bz_bulk(delta: usize, early: bool, env: u16, use_clean_cw: bool) -> (u64, u64, u64, f64) {
        let w_core = 257 - delta;
        let mask = (1u64 << delta) - 1;
        let plo = p_lo(delta);

        let mut b = B::new();
        let x_core = b.alloc_n(w_core);
        let y_core = b.alloc_n(w_core - 1);
        let ext = b.alloc_n(delta);
        let dirty = b.alloc_n(256);
        let par = b.alloc();
        let c_which = b.alloc();
        let la_delta = b.alloc_n(6);
        let diff = b.alloc_n(6);
        assert_eq!(b.live, 773 - (delta as u64 - 10)); // 773 at Δ=10, 772 at Δ=11

        // Allocate TMP (in Phase B)
        let tmp = b.alloc_n(delta);
        // Simulate Option B worst live at materialize/compress (code[0..2] = 3 Q in Inv, or a1+d+z0 = 3 Q in Fwd)
        let live_extra = b.alloc_n(3);
        let base_live = b.live; // 786 Q at Δ=10!

        // Declare live inputs (`tmp` starts clean |0>, so NOT declared as arbitrary input for mat;
        // for standalone comp post-pass we declare `tmp` too).
        let mut mat_inputs: Vec<QubitId> = Vec::with_capacity(base_live as usize);
        mat_inputs.extend_from_slice(&x_core);
        mat_inputs.extend_from_slice(&y_core);
        mat_inputs.extend_from_slice(&ext);
        mat_inputs.extend_from_slice(&dirty);
        mat_inputs.push(par);
        mat_inputs.push(c_which);
        mat_inputs.extend_from_slice(&la_delta);
        mat_inputs.extend_from_slice(&diff);
        mat_inputs.extend_from_slice(&live_extra);
        b.declare_qubits(0, &mat_inputs);
        let mat_hdr = b.ops.clone();

        let wires = BzBulkWires {
            x_core: &x_core,
            y_core: &y_core,
            la_delta: &la_delta,
            diff: &diff,
            par,
            c_which,
            tmp: &tmp,
            ext: &ext,
            dirty: &dirty,
            early,
            env,
        };

        let m_start = b.ops.len();
        b.take_sect_peak();
        bz_bulk_mat_or_comp(&mut b, &wires, false, use_clean_cw);
        let m_peak = b.take_sect_peak();
        let mat_ops = b.ops[m_start..].to_vec();
        let (_, mat_t, _) = count_ops(&mat_ops);

        let c_start = b.ops.len();
        b.take_sect_peak();
        bz_bulk_mat_or_comp(&mut b, &wires, true, use_clean_cw);
        let c_peak = b.take_sect_peak();
        let comp_ops = b.ops[c_start..].to_vec();
        let (_, comp_t, _) = count_ops(&comp_ops);

        let peak = m_peak.max(c_peak);
        assert!(peak <= 790, "BZ bulk peak {peak} > 790");
        b.free_n(&live_extra);

        let mut mat_for_pp = mat_hdr.clone();
        mat_for_pp.extend_from_slice(&mat_ops);
        let post_mat_t = count_ops(&run_postpasses(mat_for_pp)).2;
        let mut comp_for_pp = mat_hdr;
        // For compress entry, `tmp` is arbitrary live input and `c_which` starts clean |0>
        let mut b_tmp_hdr = B::new();
        b_tmp_hdr.declare_qubits(1, &tmp);
        comp_for_pp.extend_from_slice(&b_tmp_hdr.ops);
        comp_for_pp.extend_from_slice(&comp_ops);
        let post_comp_t = count_ops(&run_postpasses(comp_for_pp)).2;
        let post_both_t = post_mat_t + post_comp_t;

        // Simulate 4 batches (256 shots) covering BOTH c_which=0/1, double-odd par=0/1, all 64 deltas!
        let mut rng = Rng(0xC0FA_0000 ^ ((delta as u64) << 16) ^ (env as u64) ^ (early as u64));
        let width = b.width() as usize;
        let nbits = max_bit_id(&b.ops);

        for batch in 0..4 {
            let mut h = sha3::Shake256::default();
            h.update(&[delta as u8, early as u8, batch as u8]);
            let mut xof = h.finalize_xof();
            let mut sim_m = Simulator::new(width, nbits, &mut xof);
            let mut h2 = sha3::Shake256::default();
            h2.update(&[delta as u8, early as u8, batch as u8]);
            let mut xof2 = h2.finalize_xof();
            let mut sim_rt = Simulator::new(width, nbits, &mut xof2);

            let mut exp_a_lo = [0u64; 64]; // TMP after mat (A_lo Early, t_A_lo Late)
            let mut exp_b_lo = [0u64; 64]; // EXT after mat (B_lo Early, t_B_lo Late)
            let mut init_ext = [0u64; 64];
            let mut init_cw = [0u64; 64];

            for shot in 0..64 {
                let la_d = (rng.range(64) as isize) - 32;
                let sh = rng.range(20) as isize;
                let lb_d = (la_d - sh).clamp(-32, 31);
                let diff_s = la_d - lb_d;
                let la = (env as isize + la_d) as usize;
                let lb = (env as isize + lb_d) as usize;
                let par_v = rng.next() & 1;

                // Pick valid Bézout residue mod 2^delta: (x_lo, y_lo) not both even!
                let (x_lo, y_lo) = match shot % 4 {
                    0 => ((rng.next() & mask) | 1, (rng.next() & mask) & !1), // (odd, even)
                    1 => ((rng.next() & mask) & !1, (rng.next() & mask) | 1), // (even, odd)
                    _ => ((rng.next() & mask) | 1, (rng.next() & mask) | 1),  // (odd, odd) double-odd!
                };
                let cw = canon_cw_par_sym(x_lo & 1, y_lo & 1, par_v);
                // Construct exact Bézout pair mod 2^delta:
                // Early: x_lo = t_B, y_lo = t_A; A*t_B + B*t_A ≡ plo (mod 2^delta)
                // Late:  x_lo = A,   y_lo = B;   A*t_B + B*t_A ≡ plo (mod 2^delta)
                let kept_val = rng.next() & mask;
                let (a_or_ta, b_or_tb) = if cw == 0 {
                    // x_lo is odd!
                    let drop_v = div_2adic_ref(plo.wrapping_sub(kept_val.wrapping_mul(y_lo)), x_lo, delta);
                    if early { (drop_v, kept_val) } else { (kept_val, drop_v) }
                } else {
                    // y_lo is odd!
                    let drop_v = div_2adic_ref(plo.wrapping_sub(kept_val.wrapping_mul(x_lo)), y_lo, delta);
                    if early { (kept_val, drop_v) } else { (drop_v, kept_val) }
                };
                // Verify Bézout identity independently!
                let lhs = if early {
                    a_or_ta.wrapping_mul(x_lo).wrapping_add(b_or_tb.wrapping_mul(y_lo)) & mask
                } else {
                    x_lo.wrapping_mul(b_or_tb).wrapping_add(y_lo.wrapping_mul(a_or_ta)) & mask
                };
                assert_eq!(lhs, plo);

                for sim in [&mut sim_m, &mut sim_rt] {
                    // Place x_lo in x_core, y_lo in y_core at exact Option-B coordinates
                    for u in 0..delta {
                        let px = if early { 256 - la - u } else { w_core - la + u };
                        let py = if early { 256 - lb - u } else { w_core - lb + u };
                        set_bit_shot(sim, x_core[px], (x_lo >> u) & 1, shot);
                        set_bit_shot(sim, y_core[py], (y_lo >> u) & 1, shot);
                    }
                    set_reg_shot(sim, &ext, kept_val, shot);
                    set_reg_shot(sim, &tmp, 0, shot);
                    set_bit_shot(sim, par, par_v, shot);
                    set_bit_shot(sim, c_which, cw, shot);
                    set_reg_shot(sim, &la_delta, (la_d as u64) & 0x3F, shot);
                    set_reg_shot(sim, &diff, (diff_s as u64) & 0x3F, shot);
                }

                exp_a_lo[shot] = a_or_ta;
                exp_b_lo[shot] = b_or_tb;
                init_ext[shot] = kept_val;
                init_cw[shot] = cw;
            }

            // 1. Check materialize outputs & c_which == 0
            sim_m.apply_iter(mat_ops.iter());
            assert_eq!(sim_m.phase, 0, "BZ mat nonzero phase");
            for shot in 0..64 {
                assert_eq!(get_reg_shot(&sim_m, &tmp, shot), exp_a_lo[shot], "BZ mat tmp mismatch shot={shot}");
                assert_eq!(get_reg_shot(&sim_m, &ext, shot), exp_b_lo[shot], "BZ mat ext mismatch shot={shot}");
                assert_eq!(get_bit_shot(&sim_m, c_which, shot), 0, "BZ mat c_which not freed shot={shot}");
            }

            // 2. Check materialize + compress round-trip == exact identity + phase == 0
            sim_rt.apply_iter(b.ops.iter());
            assert_eq!(sim_rt.phase, 0, "BZ round-trip nonzero phase");
            for shot in 0..64 {
                assert_eq!(get_reg_shot(&sim_rt, &tmp, shot), 0, "BZ comp tmp not zero shot={shot}");
                assert_eq!(get_reg_shot(&sim_rt, &ext, shot), init_ext[shot], "BZ comp ext not restored");
                assert_eq!(get_bit_shot(&sim_rt, c_which, shot), init_cw[shot], "BZ comp c_which not restored");
            }
            for qid in base_live as usize..width {
                assert_eq!(sim_rt.qubits[qid], 0, "BZ scratch q{qid} leaked");
            }
        }

        let dir_label = if early { "Early" } else { "Late " };
        let cw_mode = if use_clean_cw { "1c-cw" } else { "0c-cw" };
        println!(
            "  BZ bulk Δ={delta:2} {dir_label} env={env:3} ({cw_mode}) | peak={peak:3} Q (base={base_live}) | mat={mat_t:4} T, comp={comp_t:4} T, sum={:4} T | post={post_both_t:7.1} T",
            mat_t + comp_t
        );
        (peak, mat_t, comp_t, post_both_t)
    }

    #[test]
    fn b1_trunc_measure_and_verify_all() {
        println!("\n===================================================================================================");
        println!("b1-trunc (`t10m`): CLEAN-ROOM 4-CALLER LAYOUT-3 SEAM + BEZOUT-TRUNC(Δ=10, 11) STOCK SIMULATOR AUDIT");
        println!("===================================================================================================");

        for &delta in &[10usize, 11usize] {
            println!("\n--- DELTA = {delta} : 4-CALLER LAYOUT-3 SEAM (4-clean vs 0-clean, bulk + ALL edge regimes) ---");
            // 1. Early bulk (`env=200`), Early edge `s=0` (`env=256`, `w_core-LB < 0` dirty-padded!), Early switch (`env=120`)
            // 2. Late switch (`env=119`), Late bulk (`env=70`), Late tail/DONE edge (`env=10`, `env=0` with `LA<Δ`, `LA=1/LB=1`, `DONE LA=0`)
            let cases = [
                (true,  200u16, SeamMode::Clean4, "Early bulk (env=200)  4-clean", true),
                (true,  256u16, SeamMode::Clean4, "Early s=0 edge (256)  4-clean", true),
                (true,  120u16, SeamMode::Clean4, "Early s=127 (env=120) 4-clean", false),
                (false, 119u16, SeamMode::Clean4, "Late s=128 (env=119)  4-clean", true),
                (false,  70u16, SeamMode::Clean4, "Late bulk (env=70)    4-clean", false),
                (false,  10u16, SeamMode::Clean4, "Late tail (env=10)    4-clean", true),
                (false,   0u16, SeamMode::Clean4, "Late DONE (env=0)     4-clean", true),
                (true,  200u16, SeamMode::Clean0, "Early bulk (env=200)  0-clean", true),
                (false,  10u16, SeamMode::Clean0, "Late tail (env=10)    0-clean", true),
            ];
            for (early, env, mode, label, run_pp) in cases {
                verify_and_measure_seam_case(delta, early, env, mode, 8, label, run_pp);
            }

            // Also measure compare-only seam at Delta
            {
                let w_core = 257 - delta;
                for mode in [SeamMode::Clean4, SeamMode::Clean0] {
                    let mut b = B::new();
                    let x_core = b.alloc_n(w_core);
                    let _y_core = b.alloc_n(w_core - 1);
                    let ext = b.alloc_n(delta);
                    let tmp = b.alloc_n(delta);
                    let dirty = b.alloc_n(256);
                    let _par = b.alloc();
                    let la_delta = b.alloc_n(6);
                    let diff = b.alloc_n(6);
                    let a1 = b.alloc();
                    let c_seam = b.alloc();
                    let wires = SeamWires {
                        core: &x_core, tmp: &tmp, ext: &ext, len_delta: &la_delta,
                        sh: &diff[..5], a1, c_seam, dirty: &dirty, env: 200,
                    };
                    b.take_sect_peak();
                    layout3_seam_cmp_only(&mut b, &wires, true, true, mode);
                    let pk = b.take_sect_peak();
                    let (_, cmp_t, _) = count_ops(&b.ops);
                    println!("  Compare-only seam Δ={delta:2} ({mode:?})       | peak={pk:3} Q | exact={cmp_t:3} T/call (note: 046cfc2d top_compare WC=28 skips seam!)");
                }
            }

            println!("\n--- DELTA = {delta} : INDEPENDENT BULK BÉZOUT-TRUNC(Δ) MAT + COMP (`par`-sym `c_which`) ---");
            verify_and_measure_bz_bulk(delta, true, 180, true);
            verify_and_measure_bz_bulk(delta, false, 70, true);
            verify_and_measure_bz_bulk(delta, true, 180, false);

            println!("\n--- DELTA = {delta} : s_switch = 128 + END-TO-END PHASE-B (`mat -> seam -> comp`) + NEG-DIFF STALLS ---");
            verify_switch_and_end_to_end(delta);
        }
    }

    /// Verify `bz_switch_128` (Early->Late + Late->Early round-trip) on real secp256k1 Euclid walks,
    /// PLUS full end-to-end Phase-B (`materialize -> layout3_seam -> compress` + inverse + MBU erase),
    /// PLUS explicit negative-`diff` stall/DONE invariance (`a1 = 0`, `diff ∈ {-32, -30, -1}`)!
    fn verify_switch_and_end_to_end(delta: usize) {
        use ruint::aliases::U256;
        let w_core = 257 - delta;
        let mask = (1u64 << delta) - 1;
        let p_secp = U256::from_limbs([0xFFFF_FFFE_FFFF_FC2F, 0xFFFF_FFFF_FFFF_FFFF, 0xFFFF_FFFF_FFFF_FFFF, 0xFFFF_FFFF_FFFF_FFFF]);
        let u256_bit = |v: U256, idx: usize| -> u64 { if idx < 256 && v.bit(idx) { 1 } else { 0 } };
        let u256_lo = |v: U256, d: usize| -> u64 { v.as_limbs()[0] & ((1u64 << d) - 1) };

        // Generate 64 real secp256k1 Euclid walk states at slot s = 128 (`RCAP=5`, 1-shift stall)
        let mut rng = Rng(0x5E0C_2561 ^ (delta as u64));
        struct St { a: U256, b: U256, ta: U256, tb: U256, la: usize, lb: usize, par: u64 }
        let mut states_128: Vec<St> = Vec::with_capacity(64);
        let mut states_50: Vec<St> = Vec::with_capacity(64);
        let mut states_170: Vec<St> = Vec::with_capacity(64);
        while states_128.len() < 64 {
            let x = U256::from_limbs([rng.next(), rng.next(), rng.next(), rng.next() >> 1]).max(U256::from(3u64));
            if x >= p_secp { continue; }
            let mut a = p_secp;
            let mut bv = x;
            let mut ta = U256::ZERO;
            let mut tb = U256::from(1u64);
            let mut la = 256usize;
            let mut lb = x.bit_len();
            let mut par = 0u64;
            let mut s50 = None;
            let mut s128 = None;
            let mut s170 = None;
            for s in 0..171usize {
                if s == 50 { s50 = Some(St { a, b: bv, ta, tb, la, lb, par }); }
                if s == 128 { s128 = Some(St { a, b: bv, ta, tb, la, lb, par }); }
                if s == 170 { s170 = Some(St { a, b: bv, ta, tb, la, lb, par }); }
                if la == 0 { break; }
                let a_msb = if la > 0 { a.bit(la - 1) } else { false };
                if a_msb {
                    let e = la - lb;
                    let d = usize::from((bv << e) > a);
                    let sh = e - d;
                    let la_d = la - d;
                    a -= bv << sh;
                    ta += tb << sh;
                    let lz = if a.is_zero() { la_d } else { la_d - a.bit_len() };
                    let rho = lz.min(5);
                    la = la_d - rho;
                } else {
                    la -= 1;
                }
                if la > 0 && a.bit(la - 1) && a < bv {
                    std::mem::swap(&mut a, &mut bv);
                    std::mem::swap(&mut ta, &mut tb);
                    std::mem::swap(&mut la, &mut lb);
                    par ^= 1;
                }
            }
            if let (Some(a50), Some(a128), Some(a170)) = (s50, s128, s170) {
                let in_win = |st: &St, env: isize| {
                    let ld = st.la as isize - env;
                    let lbd = st.lb as isize - env;
                    (-32..=31).contains(&ld) && (-32..=31).contains(&lbd) && st.la >= 40 && st.lb >= 40
                };
                if in_win(&a50, 202) && in_win(&a128, 119) && in_win(&a170, 75) {
                    states_50.push(a50);
                    states_128.push(a128);
                    states_170.push(a170);
                }
            }
        }

        // --- A. Verify `bz_switch_128` Early->Late AND Late->Early on 64 real secp256k1 walks! ---
        {
            let env = 119u16;
            let mut b = B::new();
            let x_core = b.alloc_n(w_core);
            let y_core = b.alloc_n(w_core - 1);
            let ext = b.alloc_n(delta);
            let dirty = b.alloc_n(256);
            let par = b.alloc();
            let c_which = b.alloc();
            let la_delta = b.alloc_n(6);
            let diff = b.alloc_n(6);
            let tmp = b.alloc_n(delta);
            let mut inputs = Vec::new();
            inputs.extend_from_slice(&x_core);
            inputs.extend_from_slice(&y_core);
            inputs.extend_from_slice(&ext);
            inputs.extend_from_slice(&dirty);
            inputs.push(par);
            inputs.push(c_which);
            inputs.extend_from_slice(&la_delta);
            inputs.extend_from_slice(&diff);
            b.declare_qubits(0, &inputs);
            let hdr_len = b.ops.len();

            let sw_wires = BzBulkWires {
                x_core: &x_core, y_core: &y_core, la_delta: &la_delta, diff: &diff,
                par, c_which, tmp: &tmp, ext: &ext, dirty: &dirty, early: true, env,
            };
            let fwd_s = b.ops.len();
            b.take_sect_peak();
            bz_switch_128(&mut b, &sw_wires, false, true);
            let pk_f = b.take_sect_peak();
            let fwd_ops = b.ops[fwd_s..].to_vec();
            let (_, sw_f_t, _) = count_ops(&fwd_ops);

            let inv_s = b.ops.len();
            b.take_sect_peak();
            bz_switch_128(&mut b, &sw_wires, true, true);
            let pk_i = b.take_sect_peak();
            let (_, sw_i_t, _) = count_ops(&b.ops[inv_s..]);
            let peak = pk_f.max(pk_i);
            assert!(peak <= 790, "switch128 peak {peak} > 790");

            let mut fwd_pp = b.ops[..hdr_len].to_vec();
            fwd_pp.extend_from_slice(&fwd_ops);
            let post_sw_t = count_ops(&run_postpasses(fwd_pp)).2;

            let width = b.width() as usize;
            let nbits = max_bit_id(&b.ops);
            let mut h1 = sha3::Shake256::default(); h1.update(b"sw128-f"); let mut xof1 = h1.finalize_xof();
            let mut sim_f = Simulator::new(width, nbits, &mut xof1);
            let mut h2 = sha3::Shake256::default(); h2.update(b"sw128-rt"); let mut xof2 = h2.finalize_xof();
            let mut sim_rt = Simulator::new(width, nbits, &mut xof2);

            for (shot, st) in states_128.iter().enumerate() {
                let cw_early = canon_cw_par_sym(u256_bit(st.tb, 0), u256_bit(st.ta, 0), st.par);
                let ext_early = if cw_early == 0 { u256_lo(st.b, delta) } else { u256_lo(st.a, delta) };
                for sim in [&mut sim_f, &mut sim_rt] {
                    // Pack Early x_core and y_core
                    for j in delta..st.la { set_bit_shot(sim, x_core[w_core - st.la + j], u256_bit(st.a, j), shot); }
                    for u in 0..st.tb.bit_len() { set_bit_shot(sim, x_core[256 - st.la - u], u256_bit(st.tb, u), shot); }
                    for j in delta..(st.lb - 1) { set_bit_shot(sim, y_core[w_core - st.lb + j], u256_bit(st.b, j), shot); }
                    for u in 0..st.ta.bit_len() { set_bit_shot(sim, y_core[256 - st.lb - u], u256_bit(st.ta, u), shot); }
                    set_reg_shot(sim, &ext, ext_early, shot);
                    set_bit_shot(sim, par, st.par, shot);
                    set_bit_shot(sim, c_which, cw_early, shot);
                    set_reg_shot(sim, &la_delta, ((st.la as isize - env as isize) as u64) & 0x3F, shot);
                    set_reg_shot(sim, &diff, ((st.la as isize - st.lb as isize) as u64) & 0x3F, shot);
                }
            }
            sim_f.apply_iter(fwd_ops.iter());
            assert_eq!(sim_f.phase, 0, "sw128 fwd phase != 0");
            for (shot, st) in states_128.iter().enumerate() {
                let cw_late = canon_cw_par_sym(u256_bit(st.a, 0), u256_bit(st.b, 0), st.par);
                let ext_late = if cw_late == 0 { u256_lo(st.ta, delta) } else { u256_lo(st.tb, delta) };
                assert_eq!(get_bit_shot(&sim_f, c_which, shot), cw_late, "sw128 late c_which mismatch");
                assert_eq!(get_reg_shot(&sim_f, &ext, shot), ext_late, "sw128 late ext mismatch");
                assert_eq!(get_reg_shot(&sim_f, &tmp, shot), 0, "sw128 tmp not clean after switch");
                for j in 0..st.la { assert_eq!(get_bit_shot(&sim_f, x_core[w_core - st.la + j], shot), u256_bit(st.a, j)); }
                for j in delta..st.tb.bit_len() { assert_eq!(get_bit_shot(&sim_f, x_core[256 - st.la - j], shot), u256_bit(st.tb, j)); }
                for j in 0..(st.lb - 1) { assert_eq!(get_bit_shot(&sim_f, y_core[w_core - st.lb + j], shot), u256_bit(st.b, j)); }
                for j in delta..st.ta.bit_len() { assert_eq!(get_bit_shot(&sim_f, y_core[256 - st.lb - j], shot), u256_bit(st.ta, j)); }
            }
            sim_rt.apply_iter(b.ops.iter());
            assert_eq!(sim_rt.phase, 0, "sw128 round-trip phase != 0");
            for (shot, st) in states_128.iter().enumerate() {
                let cw_early = canon_cw_par_sym(u256_bit(st.tb, 0), u256_bit(st.ta, 0), st.par);
                let ext_early = if cw_early == 0 { u256_lo(st.b, delta) } else { u256_lo(st.a, delta) };
                assert_eq!(get_bit_shot(&sim_rt, c_which, shot), cw_early);
                assert_eq!(get_reg_shot(&sim_rt, &ext, shot), ext_early);
                assert_eq!(get_reg_shot(&sim_rt, &tmp, shot), 0);
            }
            println!("  s_switch=128 Δ={delta:2} (64 real secp256k1 walks) | peak={peak:3} Q | fwd={sw_f_t:4} T, inv={sw_i_t:4} T (post={post_sw_t:6.1} T) | 64/64 PASS");
        }

        // --- B. End-to-End Phase-B (`mat -> seam -> ghost -> inv_seam -> MBU erase -> comp`) on REAL walks + neg-diff stalls ---
        for &(early, env, tag, states) in &[
            (true,  202u16, "Early s=50  (mat->f.val->i.val->comp)", &states_50),
            (false,  75u16, "Late  s=170 (mat->f.cof->i.cof->comp)", &states_170),
        ] {
            let mut b = B::new();
            let x_core = b.alloc_n(w_core);
            let y_core = b.alloc_n(w_core - 1);
            let ext = b.alloc_n(delta);
            let dirty = b.alloc_n(256);
            let par = b.alloc();
            let c_which = b.alloc();
            let la_delta = b.alloc_n(6);
            let diff = b.alloc_n(6);
            let tmp = b.alloc_n(delta);
            let a1 = b.alloc();
            let c_seam = b.alloc();
            // Peak-Q context: during mat, c_which is live (783 base + a1 = 784); right after mat, c_which is FREED -> 782 + a1 + c_seam = 784!
            // Simulate freeing c_which before seam by checking live count explicitly:
            let live_with_cw = b.live; // 785 (782 + c_which + a1 + c_seam)
            assert_eq!(live_with_cw, 785);

            let bz_w = BzBulkWires {
                x_core: &x_core, y_core: &y_core, la_delta: &la_delta, diff: &diff,
                par, c_which, tmp: &tmp, ext: &ext, dirty: &dirty, early, env,
            };
            b.take_sect_peak();
            bz_bulk_mat_or_comp(&mut b, &bz_w, false, true);
            // c_which is now |0>: free it before allocating 4 clean seam wires!
            b.free(c_which);
            let (fwd_c, inv_c) = if early {
                (SeamCaller::EarlyFwdValue, SeamCaller::EarlyInvValue)
            } else {
                (SeamCaller::LateFwdCof, SeamCaller::LateInvCof)
            };
            if early { ttk_sub_0anc(&mut b, &diff, &la_delta); } // LB_delta for Early seam
            let sw = SeamWires {
                core: if early { &x_core } else { &y_core },
                tmp: &tmp, ext: &ext, len_delta: &la_delta, sh: &diff[..5],
                a1, c_seam, dirty: &dirty, env,
            };
            layout3_seam_apply(&mut b, &sw, fwd_c, SeamMode::Clean4);
            let rcpt = layout3_seam_ghost_fwd(&mut b, c_seam);
            layout3_seam_apply(&mut b, &sw, inv_c, SeamMode::Clean4);
            b.z_if(c_seam, rcpt);
            layout3_seam_erase_inv_mbu(&mut b, &sw, inv_c, SeamMode::Clean4);
            if early { ttk_add_0anc(&mut b, &diff, &la_delta); }
            b.acquire(c_which);
            bz_bulk_mat_or_comp(&mut b, &bz_w, true, true);
            let e2e_peak = b.take_sect_peak();
            assert!(e2e_peak <= 790, "E2E Phase-B peak {e2e_peak} > 790");

            let width = b.width() as usize;
            let nbits = max_bit_id(&b.ops);
            let mut h = sha3::Shake256::default(); h.update(tag.as_bytes()); let mut xof = h.finalize_xof();
            let mut sim = Simulator::new(width, nbits, &mut xof);

            let mut init_ext = [0u64; 64];
            let mut init_cw = [0u64; 64];
            for (shot, st) in states.iter().enumerate() {
                let cw = if early {
                    canon_cw_par_sym(u256_bit(st.tb, 0), u256_bit(st.ta, 0), st.par)
                } else {
                    canon_cw_par_sym(u256_bit(st.a, 0), u256_bit(st.b, 0), st.par)
                };
                let ext_v = if early {
                    if cw == 0 { u256_lo(st.b, delta) } else { u256_lo(st.a, delta) }
                } else {
                    if cw == 0 { u256_lo(st.ta, delta) } else { u256_lo(st.tb, delta) }
                };
                // Force negative diff on shots 0, 1, 2 with a1 = 0 to test stall/DONE negative diff!
                let (a1_v, diff_s) = if shot < 3 {
                    (0u64, [-1isize, -30, -32][shot])
                } else {
                    (u64::from(st.a.bit(st.la - 1)), st.la as isize - st.lb as isize)
                };
                // Ensure lb_d stays in [-32, 31] for mat funnel even on forced neg-diff shots:
                let diff_eff = if shot < 3 { st.la as isize - st.lb as isize } else { diff_s };
                let _ = diff_eff;
                // Actually: test neg-diff stalls cleanly when lb = la - diff_s is in window!
                let actual_a1 = if shot < 4 { 0 } else { u64::from(st.a.bit(st.la - 1)) };
                if early {
                    for j in delta..st.la { set_bit_shot(&mut sim, x_core[w_core - st.la + j], u256_bit(st.a, j), shot); }
                    for u in 0..st.tb.bit_len() { set_bit_shot(&mut sim, x_core[256 - st.la - u], u256_bit(st.tb, u), shot); }
                    for j in delta..(st.lb - 1) { set_bit_shot(&mut sim, y_core[w_core - st.lb + j], u256_bit(st.b, j), shot); }
                    for u in 0..st.ta.bit_len() { set_bit_shot(&mut sim, y_core[256 - st.lb - u], u256_bit(st.ta, u), shot); }
                } else {
                    for j in 0..st.la { set_bit_shot(&mut sim, x_core[w_core - st.la + j], u256_bit(st.a, j), shot); }
                    for j in delta..st.tb.bit_len() { set_bit_shot(&mut sim, x_core[256 - st.la - j], u256_bit(st.tb, j), shot); }
                    for j in 0..(st.lb - 1) { set_bit_shot(&mut sim, y_core[w_core - st.lb + j], u256_bit(st.b, j), shot); }
                    for j in delta..st.ta.bit_len() { set_bit_shot(&mut sim, y_core[256 - st.lb - j], u256_bit(st.ta, j), shot); }
                }
                for d_i in 0..256 { set_bit_shot(&mut sim, dirty[d_i], ((shot + d_i) & 1) as u64, shot); }
                set_reg_shot(&mut sim, &ext, ext_v, shot);
                set_bit_shot(&mut sim, par, st.par, shot);
                set_bit_shot(&mut sim, c_which, cw, shot);
                set_reg_shot(&mut sim, &la_delta, ((st.la as isize - env as isize) as u64) & 0x3F, shot);
                set_reg_shot(&mut sim, &diff, ((st.la as isize - st.lb as isize) as u64) & 0x3F, shot);
                set_bit_shot(&mut sim, a1, actual_a1, shot);
                init_ext[shot] = ext_v;
                init_cw[shot] = cw;
                let _ = (a1_v, diff_s);
            }
            sim.apply_iter(b.ops.iter());
            assert_eq!(sim.phase, 0, "E2E {tag}: nonzero phase!");
            for shot in 0..64 {
                assert_eq!(get_reg_shot(&sim, &tmp, shot), 0, "E2E {tag}: tmp leaked");
                assert_eq!(get_reg_shot(&sim, &ext, shot), init_ext[shot], "E2E {tag}: ext mismatch");
                assert_eq!(get_bit_shot(&sim, c_which, shot), init_cw[shot], "E2E {tag}: cw mismatch");
                assert_eq!(get_bit_shot(&sim, c_seam, shot), 0, "E2E {tag}: c_seam not erased");
                for d_i in 0..256 {
                    assert_eq!(get_bit_shot(&sim, dirty[d_i], shot), ((shot + d_i) & 1) as u64, "E2E {tag}: dirty corrupted");
                }
            }
            println!("  E2E Phase-B {tag} Δ={delta:2} | peak={e2e_peak:3} Q <= 790 | 64/64 real secp256k1 walks PASS (0 phase, 0 dirty err)");
        }

        // --- C. Explicit negative-`diff` (`a1=0`, `diff in -32..-1`) seam invariance test ---
        {
            let mut b = B::new();
            let x_core = b.alloc_n(w_core);
            let y_core = b.alloc_n(w_core - 1);
            let ext = b.alloc_n(delta);
            let tmp = b.alloc_n(delta);
            let dirty = b.alloc_n(256);
            let _par = b.alloc();
            let la_delta = b.alloc_n(6);
            let diff = b.alloc_n(6);
            let a1 = b.alloc();
            let c_seam = b.alloc();
            let sw = SeamWires {
                core: &y_core, tmp: &tmp, ext: &ext, len_delta: &la_delta,
                sh: &diff[..5], a1, c_seam, dirty: &dirty, env: 0,
            };
            layout3_seam_apply(&mut b, &sw, SeamCaller::LateFwdCof, SeamMode::Clean4);
            let rcpt = layout3_seam_ghost_fwd(&mut b, c_seam);
            layout3_seam_apply(&mut b, &sw, SeamCaller::LateInvCof, SeamMode::Clean4);
            b.z_if(c_seam, rcpt);
            layout3_seam_erase_inv_mbu(&mut b, &sw, SeamCaller::LateInvCof, SeamMode::Clean4);
            let _ = &x_core;
            let mut h = sha3::Shake256::default(); h.update(b"negdiff"); let mut xof = h.finalize_xof();
            let mut sim = Simulator::new(b.width() as usize, max_bit_id(&b.ops), &mut xof);
            for shot in 0..64 {
                let neg_d = -((shot % 32) as isize + 1); // covers EVERY negative diff -1..-32!
                set_reg_shot(&mut sim, &diff, (neg_d as u64) & 0x3F, shot);
                set_reg_shot(&mut sim, &la_delta, (shot as u64) & 0x3F, shot); // covers ALL 64 la_delta incl. LA=0!
                set_reg_shot(&mut sim, &tmp, (shot as u64 * 17) & mask, shot);
                set_reg_shot(&mut sim, &ext, (shot as u64 * 31) & mask, shot);
                set_bit_shot(&mut sim, a1, 0, shot);
            }
            sim.apply_iter(b.ops.iter());
            assert_eq!(sim.phase, 0, "neg-diff stall phase != 0");
            for shot in 0..64 {
                assert_eq!(get_reg_shot(&sim, &tmp, shot), (shot as u64 * 17) & mask);
                assert_eq!(get_reg_shot(&sim, &ext, shot), (shot as u64 * 31) & mask);
                assert_eq!(get_bit_shot(&sim, c_seam, shot), 0);
            }
            println!("  Neg-diff stall/DONE invariance Δ={delta:2} (diff=-1..-32, all 64 la_delta, a1=0) | 64/64 PASS");
        }
    }
}
