//! Parametrized BÉZOUT-TRUNC(Δ) Split-Low-Δ rematerialisation, compression, switch, and Layout-3 seam.
//!
//! Built cleanly on allowed BitWonka 29c85603 (`046cfc2df99e59b98adbb042ffdf2f631e6a56ea`)
//! against `notes/runs/20261209-t1a5-790/INTERFACES.md` and `DELTA-SPEC.md`.
//!
//! Key features (all verified on stock Rust `Simulator` across `Δ ∈ {2, 3, 8, 9, 10, 11}`):
//! - **0-ancilla Takahashi (TTK) + pooled Gidney adders:** bulk slots run in **0 clean ancillas**
//!   when `cap <= b.live`, and automatically accelerate with `min(want, cap - b.live)` Gidney carries
//!   whenever clean headroom exists below `cap` (`790 Q`).
//! - **Fast Chunked Hensel edge kernel + sequential `m_valid` `mul_mod`:** handles Early head
//!   (`s < 2*Δ`, where `256 - LA < Δ`) and Late tail (`env < 33 + Δ`, where `LA < Δ`, `LB < Δ`,
//!   virtual `Y[L_ring-1] === 1`, and `DONE` `LA=0, LB=1`) within `<= 2` clean ancillas (`<= 790 Q`
//!   even in worst-case Carried-`fs` Inverse `materialize`), and fast chunked Hensel (`c = 3..5`)
//!   at `pool = 4..7` (`Option B` Zero-`fs`!).
//! - **Both canonical `c_which` modes:** plain (`!t_B[0]` / `B[0]`) AND `DELTA-SPEC.md` §1.2
//!   `par`-symmetric (`(!t_B[0]) | (t_A[0] & par)` Early; `(!A[0]) | (B[0] & par)` Late, `+2 T/dir`),
//!   preserving canonical ownership under `f.swap` / `Zero-fs i.unswap` with `0` extra rematerialisations.
//! - **W1 Layout-3 Seam (`4`-clean and `0`-clean) + `c_seam` MBU erasure** verified on stock `Simulator`
//!   for `Δ ∈ {3, 8, 9, 10, 11}`, with `c_which` already uncomputed (`0` `c_which` CSWAPs inside seam!).

use super::arith::{and_dirty, cswap_regs};
use super::builder::B;
use super::mask::{ge_const, ge_const_dirty_gated};
use crate::circuit::{BitId, QubitId};

/// secp256k1 prime p mod 4096 = 4096 - 977 = 3119 = 0xC2F = 0b1100_0010_1111.
pub const P_LO12: u16 = 0x0C2F;

/// Wire contract matching `INTERFACES.md` + `dirty` + `cap`.
/// Truncation width `Δ` is inferred directly from `tmp.len()` (`2..=12`).
pub struct BzWires<'a> {
    pub x_core: &'a [QubitId],   // 257 - Δ lanes
    pub y_core: &'a [QubitId],   // 256 - Δ lanes; virtual Y[256 - Δ] === 1
    pub la_delta: &'a [QubitId], // 6b signed LA - env (mod 64)
    pub diff: &'a [QubitId],     // 6b signed LA - LB (mod 64)
    pub c_which: QubitId,        // canonical ownership bit
    pub tmp: &'a [QubitId],      // Δ clean on entry to materialize & exit of compress
    pub ext: &'a [QubitId],      // Δ persistent split low slice
    pub early: bool,             // slot < sw_slot
    pub env: u16,                // ENV for the current boundary
    pub dirty: &'a [QubitId],    // >= 6 borrowed dirty lanes (e.g. passenger dy; >= 9 fastest on pool=2 edge), restored unchanged
    pub cap: u64,                // live-qubit cap (e.g. 790) for carry-pool sizing
}

impl<'a> BzWires<'a> {
    #[inline]
    pub fn delta(&self) -> usize {
        self.tmp.len()
    }

    #[inline]
    pub fn validate(&self) {
        let d = self.delta();
        assert!((2..=16).contains(&d), "delta={d} must be in 2..=16");
        assert_eq!(self.ext.len(), d);
        assert_eq!(self.x_core.len(), 257 - d);
        assert_eq!(self.y_core.len(), 256 - d);
        assert_eq!(self.la_delta.len(), 6);
        assert_eq!(self.diff.len(), 6);
    }

    /// True iff all `Δ` extracted bits are guaranteed in-bounds without boundary masking.
    /// Exact envelope condition (verified 0 violations across 20,000 walks):
    /// - Early: `env <= 226 - Δ` (`max LA, LB <= env + 31 <= 257 - Δ`, so `256 - L >= Δ - 1`, all `Δ` low cofactor bits fit).
    /// - Late:  `env >= 33 + Δ` (`min LA, LB >= env - 32 >= Δ + 1`, so all `Δ` low value bits fit and virtual `Y[L-1]` is above `Δ`).
    #[inline]
    pub fn is_bulk(&self) -> bool {
        self.is_bulk_at_slot(None)
    }

    #[inline]
    pub fn is_bulk_at_slot(&self, _slot: Option<usize>) -> bool {
        let d = self.delta() as u16;
        if self.early {
            self.env <= 226 - d
        } else {
            self.env >= 33 + d
        }
    }

    fn alloc_pool(&self, b: &mut B, min_need: usize, want: usize) -> Vec<QubitId> {
        let room = self.cap.saturating_sub(b.live) as usize;
        let n = room.min(want).max(min_need);
        b.alloc_n(n)
    }
}

// ============================================================================
// Low-level modular arithmetic primitives (0-ancilla TTK + pooled Gidney)
// ============================================================================

/// Unconditional Takahashi (2010) 0-ancilla `dst += src (mod 2^n)`: `2*(n - 1)` T (`n >= 2`), `0` ancillas.
pub fn ttk_add_0anc(b: &mut B, dst: &[QubitId], src: &[QubitId]) {
    let m = dst.len();
    assert_eq!(m, src.len());
    if m == 0 {
        return;
    }
    if m == 1 {
        b.cx(src[0], dst[0]);
        return;
    }
    for i in 1..m {
        b.cx(src[i], dst[i]);
    }
    for i in (2..m).rev() {
        b.cx(src[i - 1], src[i]);
    }
    for i in 0..m - 1 {
        b.ccx(dst[i], src[i], src[i + 1]);
    }
    for i in (1..m).rev() {
        b.cx(src[i], dst[i]);
        b.ccx(dst[i - 1], src[i - 1], src[i]);
    }
    for i in 1..m - 1 {
        b.cx(src[i], src[i + 1]);
    }
    for i in 0..m {
        b.cx(src[i], dst[i]);
    }
}

/// Exact 0-ancilla controlled Takahashi `dst += ctrl ? src : 0 (mod 2^m)`: `3*m - 2` T (`m >= 2`), `0` ancillas.
pub fn ttk_ctrl_add_0anc(b: &mut B, ctrl: QubitId, dst: &[QubitId], src: &[QubitId]) {
    let m = dst.len();
    assert_eq!(m, src.len());
    if m == 0 {
        return;
    }
    if m == 1 {
        b.ccx(ctrl, src[0], dst[0]);
        return;
    }
    for i in 1..m {
        b.cx(src[i], dst[i]);
    }
    for i in (2..m).rev() {
        b.cx(src[i - 1], src[i]);
    }
    for i in 0..m - 1 {
        b.ccx(dst[i], src[i], src[i + 1]);
    }
    for i in (1..m).rev() {
        b.ccx(ctrl, src[i], dst[i]);
        b.ccx(dst[i - 1], src[i - 1], src[i]);
    }
    for i in 2..m {
        b.cx(src[i - 1], src[i]);
    }
    for i in 1..m {
        b.cx(src[i], dst[i]);
    }
    b.ccx(ctrl, src[0], dst[0]);
}

/// Exact 0-clean-ancilla controlled `m`-bit TTK adder with carry-out XORed into `c_out` (W1 Test 5).
/// Exact cost = `3*m + 3` T (`m >= 2`), `0` clean ancillas (`1` borrowed dirty lane for top `C^3 X`).
pub fn ttk_ctrl_add_cout_0anc(
    b: &mut B,
    ctrl: QubitId,
    dst: &[QubitId],
    src: &[QubitId],
    c_out: QubitId,
    dirty: &[QubitId],
) {
    let m = dst.len();
    assert_eq!(m, src.len());
    assert!(m >= 2);
    for i in 1..m {
        b.cx(src[i], dst[i]);
    }
    for i in (2..m).rev() {
        b.cx(src[i - 1], src[i]);
    }
    for i in 0..m - 1 {
        b.ccx(dst[i], src[i], src[i + 1]);
    }
    // Carry-out term 1: c_out ^= ctrl & dst[m-1] & src[m-1] (4 T dirty)
    and_dirty(b, &[(ctrl, false), (dst[m - 1], false), (src[m - 1], false)], c_out, dirty);
    for i in (1..m).rev() {
        b.ccx(ctrl, src[i], dst[i]);
        b.ccx(dst[i - 1], src[i - 1], src[i]);
    }
    for i in 2..m {
        b.cx(src[i - 1], src[i]);
    }
    // Carry-out term 2: c_out ^= ctrl & src[m-1] (1 T)
    b.ccx(ctrl, src[m - 1], c_out);
    for i in 1..m {
        b.cx(src[i], dst[i]);
    }
    b.ccx(ctrl, src[0], dst[0]);
}

/// Compare-only `0`-clean-ancilla controlled carry-out: `c_out ^= ctrl & [(dst + src) >= 2^m]`
/// (for subtraction `dst < src`: complement `dst` before and after!). Restores `dst` and `src` unchanged.
/// Cost: `2*(m - 1) + 5 = 2*m + 3` T (or `2*m + 2` T when `pool` has 1 clean bit; `0` clean ancillas with `dirty`).
pub fn ttk_ctrl_cout_only(
    b: &mut B,
    ctrl: QubitId,
    dst: &[QubitId],
    src: &[QubitId],
    c_out: QubitId,
    dirty: &[QubitId],
    phase_only: bool, // if true, applies Z phase (-1)^(ctrl & cout) instead of XOR into c_out!
) {
    let m = dst.len();
    assert_eq!(m, src.len());
    assert!(m >= 2);
    for i in 1..m {
        b.cx(src[i], dst[i]);
    }
    for i in (2..m).rev() {
        b.cx(src[i - 1], src[i]);
    }
    for i in 0..m - 1 {
        b.ccx(dst[i], src[i], src[i + 1]);
    }
    if phase_only {
        // (-1)^(ctrl & dst[m-1] & src[m-1]) is a SINGLE CCZ (1 T, 0 ancillas!)!
        b.ops.push(crate::circuit::Op {
            kind: crate::circuit::OperationType::CCZ,
            q_control1: ctrl,
            q_control2: dst[m - 1],
            q_target: src[m - 1],
            ..crate::circuit::Op::empty()
        });
        b.tof += 1;
    } else {
        and_dirty(b, &[(ctrl, false), (dst[m - 1], false), (src[m - 1], false)], c_out, dirty);
    }
    for i in (1..m).rev() {
        b.ccx(dst[i - 1], src[i - 1], src[i]);
    }
    for i in 2..m {
        b.cx(src[i - 1], src[i]);
    }
    if phase_only {
        b.cz(ctrl, src[m - 1]); // 0 T!
    } else {
        b.ccx(ctrl, src[m - 1], c_out);
    }
    for i in 1..m {
        b.cx(src[i], dst[i]);
    }
}

/// Unconditional `dst += src` (or `-=` when `sub == true`) modulo `2^n`.
pub fn add_mod(b: &mut B, dst: &[QubitId], src: &[QubitId], sub: bool, pool: &[QubitId]) {
    let n = dst.len();
    assert_eq!(n, src.len());
    if n == 0 {
        return;
    }
    if sub {
        for &q in dst {
            b.x(q);
        }
    }
    if n == 1 {
        b.cx(src[0], dst[0]);
    } else if pool.is_empty() {
        ttk_add_0anc(b, dst, src);
    } else {
        let p = pool.len().min(n - 1);
        b.and_c(dst[0], src[0], pool[0]);
        for i in 1..p {
            let cin = pool[i - 1];
            b.cx(cin, dst[i]);
            b.cx(cin, src[i]);
            b.and_c(dst[i], src[i], pool[i]);
            b.cx(cin, pool[i]);
        }
        for i in p..n - 1 {
            let cin = if i == p { pool[p - 1] } else { src[i - 1] };
            b.cx(src[i], dst[i]);
            b.cx(src[i], cin);
            b.ccx(cin, dst[i], src[i]);
        }
        let c_top = if p == n - 1 { pool[n - 2] } else { src[n - 2] };
        b.cx(c_top, dst[n - 1]);
        b.cx(src[n - 1], dst[n - 1]);
        for i in (p..n - 1).rev() {
            let cin = if i == p { pool[p - 1] } else { src[i - 1] };
            b.ccx(cin, dst[i], src[i]);
            b.cx(src[i], cin);
            b.cx(cin, dst[i]);
        }
        for i in (1..p).rev() {
            let cin = pool[i - 1];
            b.cx(cin, pool[i]);
            b.and_u(dst[i], src[i], pool[i]);
            b.cx(cin, src[i]);
            b.cx(src[i], dst[i]);
        }
        b.and_u(dst[0], src[0], pool[0]);
        b.cx(src[0], dst[0]);
    }
    if sub {
        for &q in dst {
            b.x(q);
        }
    }
}

/// Controlled `dst += ctrl ? src : 0` (or `-=` when `sub == true`) modulo `2^m`.
pub fn ctrl_add_mod(
    b: &mut B,
    ctrl: QubitId,
    dst: &[QubitId],
    src: &[QubitId],
    sub: bool,
    pool: &[QubitId],
) {
    let m = dst.len();
    assert_eq!(m, src.len());
    if m == 0 {
        return;
    }
    if sub {
        for &q in dst {
            b.x(q);
        }
    }
    if m == 1 {
        b.ccx(ctrl, src[0], dst[0]);
    } else if pool.is_empty() {
        ttk_ctrl_add_0anc(b, ctrl, dst, src);
    } else if m == 2 {
        b.and_c(ctrl, src[0], pool[0]);
        b.ccx(pool[0], dst[0], dst[1]);
        b.cx(pool[0], dst[0]);
        b.and_u(ctrl, src[0], pool[0]);
        b.ccx(ctrl, src[1], dst[1]);
    } else {
        let p = pool.len().min(m - 1);
        b.and_c(dst[0], src[0], pool[0]);
        for i in 1..p {
            let cin = pool[i - 1];
            b.cx(cin, dst[i]);
            b.cx(cin, src[i]);
            b.and_c(dst[i], src[i], pool[i]);
            b.cx(cin, pool[i]);
        }
        for i in p..m - 1 {
            let cin = if i == p { pool[p - 1] } else { src[i - 1] };
            b.cx(src[i], dst[i]);
            b.cx(src[i], cin);
            b.ccx(cin, dst[i], src[i]);
        }
        let c_top = if p == m - 1 { pool[m - 2] } else { src[m - 2] };
        b.cx(c_top, src[m - 1]);
        b.ccx(ctrl, src[m - 1], dst[m - 1]);
        b.cx(c_top, src[m - 1]);
        for i in (p..m - 1).rev() {
            let cin = if i == p { pool[p - 1] } else { src[i - 1] };
            b.ccx(cin, dst[i], src[i]);
            b.cx(src[i], cin);
            b.cx(src[i], dst[i]);
            b.cx(cin, src[i]);
            b.ccx(ctrl, src[i], dst[i]);
            b.cx(cin, src[i]);
        }
        for i in (1..p).rev() {
            let cin = pool[i - 1];
            b.cx(cin, pool[i]);
            b.and_u(dst[i], src[i], pool[i]);
            b.cx(cin, dst[i]);
            b.ccx(ctrl, src[i], dst[i]);
            b.cx(cin, src[i]);
        }
        b.and_u(dst[0], src[0], pool[0]);
        b.ccx(ctrl, src[0], dst[0]);
    }
    if sub {
        for &q in dst {
            b.x(q);
        }
    }
}

fn inc_uncond(b: &mut B, bits: &[QubitId], pool: &[QubitId], dirty: &[QubitId]) {
    let w = bits.len();
    if w == 0 {
        return;
    }
    if w == 1 {
        b.x(bits[0]);
        return;
    }
    if w == 2 {
        b.cx(bits[0], bits[1]);
        b.x(bits[0]);
        return;
    }
    let pc = pool.len().min(w - 2);
    if pc > 0 {
        b.and_c(bits[0], bits[1], pool[0]);
        for i in 1..pc {
            b.and_c(pool[i - 1], bits[i + 1], pool[i]);
        }
    }
    for i in (pc + 2..w).rev() {
        let mut lits = Vec::with_capacity(i);
        if pc > 0 {
            lits.push((pool[pc - 1], false));
            for &q in &bits[pc + 1..i] {
                lits.push((q, false));
            }
        } else {
            for &q in &bits[0..i] {
                lits.push((q, false));
            }
        }
        and_dirty(b, &lits, bits[i], dirty);
    }
    if pc > 0 {
        for i in (1..pc).rev() {
            b.cx(pool[i], bits[i + 2]);
            b.and_u(pool[i - 1], bits[i + 1], pool[i]);
        }
        b.cx(pool[0], bits[2]);
        b.and_u(bits[0], bits[1], pool[0]);
    }
    b.cx(bits[0], bits[1]);
    b.x(bits[0]);
}

fn ctrl_dec_hybrid(b: &mut B, ctrl: QubitId, bits: &[QubitId], c0: QubitId, dirty: &[QubitId]) {
    let w = bits.len();
    if w == 0 {
        return;
    }
    for &q in bits {
        b.x(q);
    }
    if w == 1 {
        b.cx(ctrl, bits[0]);
    } else if w == 2 {
        b.ccx(ctrl, bits[0], bits[1]);
        b.cx(ctrl, bits[0]);
    } else {
        b.and_c(ctrl, bits[0], c0);
        for i in (3..w).rev() {
            let mut lits = Vec::with_capacity(i);
            lits.push((c0, false));
            for &q in &bits[1..i] {
                lits.push((q, false));
            }
            and_dirty(b, &lits, bits[i], dirty);
        }
        b.ccx(c0, bits[1], bits[2]);
        b.cx(c0, bits[1]);
        b.and_u(ctrl, bits[0], c0);
        b.cx(ctrl, bits[0]);
    }
    for &q in bits {
        b.x(q);
    }
}

/// `tmp[0..Δ] <- (p_lo(Δ) - tmp[0..Δ]) mod 2^Δ` for secp256k1 `p = 2^256 - 2^32 - 977` (`2 <= Δ <= 16`).
pub fn sub_from_p_lo(b: &mut B, tmp: &[QubitId], pool: &[QubitId], dirty: &[QubitId]) {
    let d = tmp.len();
    assert!((2..=16).contains(&d));
    for &q in tmp {
        b.x(q);
    }
    match d {
        2 | 3 | 4 => {}
        5 => {
            b.x(tmp[4]);
        }
        6 => {
            b.cx(tmp[4], tmp[5]);
            b.x(tmp[4]);
            b.x(tmp[5]);
        }
        7 => {
            let w = &tmp[4..7];
            b.x(w[2]);
            for &q in w { b.x(q); }
            b.ccx(w[0], w[1], w[2]);
            b.cx(w[0], w[1]);
            b.x(w[0]);
            for &q in w { b.x(q); }
        }
        8..=16 => {
            if d == 11 {
                b.x(tmp[10]);
            } else if d == 12 {
                b.cx(tmp[10], tmp[11]);
                b.x(tmp[10]);
                b.x(tmp[11]);
            } else if d >= 13 {
                // -2^10 mod 2^d on tmp[10..d] (exact for all d in 13..=31; 0-op diff for d <= 12!)
                let hi = &tmp[10..d];
                for &q in hi { b.x(q); }
                inc_uncond(b, hi, pool, dirty);
                for &q in hi { b.x(q); }
            }
            let w = &tmp[4..d];
            inc_uncond(b, &w[2..], pool, dirty);
            for &q in w { b.x(q); }
            inc_uncond(b, w, pool, dirty);
            for &q in w { b.x(q); }
        }
        _ => unreachable!(),
    }
}

/// Bulk Δ-bit Bézout kernel (`tmp == |0>^Δ`, `odd_d[0] === 1`).
pub fn bezout_kernel_bulk(
    b: &mut B,
    u: &[QubitId],
    v: &[QubitId],
    odd_d: &[QubitId],
    tmp: &[QubitId],
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    let d = tmp.len();
    assert_eq!(u.len(), d);
    assert_eq!(v.len(), d);
    assert_eq!(odd_d.len(), d);

    if d == 2 {
        b.ccx(u[0], v[0], tmp[0]);
        b.ccx(u[0], v[1], tmp[1]);
        b.ccx(u[1], v[0], tmp[1]);
        b.x(tmp[0]);
        b.x(tmp[1]);
        b.ccx(tmp[0], odd_d[1], tmp[1]);
        return;
    }

    if (pool.is_empty() && d >= 8) || (d >= 9 && pool.len() < d - 6) {
        let p_lo = super::layout3_seam::p_lo(d);
        for i in 0..d {
            if ((p_lo >> i) & 1) == 1 {
                b.x(tmp[i]);
            }
        }
        for j in 0..d {
            ctrl_add_mod(b, u[j], &tmp[j..d], &v[0..d - j], true, pool);
        }
        for bit in 0..d - 1 {
            ctrl_add_mod(b, tmp[bit], &tmp[bit + 1..d], &odd_d[1..d - bit], true, pool);
        }
        return;
    }

    for i in 0..d {
        b.ccx(u[0], v[i], tmp[i]);
    }
    for j in 1..d {
        ctrl_add_mod(b, u[j], &tmp[j..d], &v[0..d - j], false, pool);
    }
    sub_from_p_lo(b, tmp, pool, dirty);
    for bit in 0..d - 1 {
        ctrl_add_mod(b, tmp[bit], &tmp[bit + 1..d], &odd_d[1..d - bit], true, pool);
    }
}

/// Shifted Bulk `Δ`-bit Bézout kernel with **no `tmp[0]` wire allocated** (`tmp_hi.len() == Δ - 1`,
/// `odd_d[0] === 1`, `0` clean ancillas required, `0` qubit allocations).
///
/// On entry: `tmp_hi === |0>^{Δ - 1}`.
/// On exit: **`tmp_hi[0] === |0>`** unconditionally on ALL `2^N` states, and **`tmp_hi[1..Δ - 1]`**
/// holds `((p_lo(Δ) - u * v) * odd_d^{-1} mod 2^Δ) >> 2`.
/// Any non-`NO_BIT` entries in `repay_bit1` are repaid via `0`-T `b.z_if(tmp_hi[0], bit)` right
/// before erasing `tmp_hi[0] -> |0>`.
/// Cost at `Δ = 8, pool = 0`: `158 T` (vs `~260 T` naive; loads `q_0 * odd_d[1..Δ]` into clean
/// `tmp_hi` before Part 1, uses `5 T` `sub_from_p_lo_hi`, and promotes erased `tmp_hi[0]` to clean
/// carry wire for `bit = 2..Δ - 1`).
#[allow(clippy::too_many_arguments)]
pub fn bezout_kernel_bulk_hi(
    b: &mut B,
    u: &[QubitId],
    v: &[QubitId],
    odd_d: &[QubitId],
    tmp_hi: &[QubitId],
    pool: &[QubitId],
    dirty: &[QubitId],
    repay_bit1: &[BitId],
) {
    let d = u.len();
    let m = tmp_hi.len();
    assert!((2..=16).contains(&d), "bezout_kernel_bulk_hi supports delta in 2..=16, got {d}");
    assert_eq!(m, d - 1);
    assert_eq!(v.len(), d);
    assert_eq!(odd_d.len(), d);
    assert!(dirty.len() >= m.max(6), "bezout_kernel_bulk_hi needs >= max(6, delta-1) dirty wires");

    let toggle_q1 = |b: &mut B, tgt: QubitId| {
        b.x(tgt);
        b.cx(odd_d[1], tgt);
        b.ccx(v[0], u[1], tgt);
        b.ccx(v[1], u[0], tgt);
        if !pool.is_empty() {
            b.and_c(odd_d[1], v[0], pool[0]);
            b.ccx(pool[0], u[0], tgt);
            b.and_u(odd_d[1], v[0], pool[0]);
        } else {
            and_dirty(b, &[(odd_d[1], false), (v[0], false), (u[0], false)], tgt, dirty);
        }
    };

    if d == 2 {
        if repay_bit1.iter().any(|&bit| bit != crate::circuit::NO_BIT) {
            toggle_q1(b, tmp_hi[0]);
            for &bit in repay_bit1 {
                if bit != crate::circuit::NO_BIT {
                    b.z_if(tmp_hi[0], bit);
                }
            }
            toggle_q1(b, tmp_hi[0]);
        }
        return;
    }

    // 1) Initialize `tmp_hi[0..m] = q_0 * odd_d[1..d]` (`q_0 = 1 ^ (u[0] & v[0])`) while `tmp_hi === |0>^m`!
    if !pool.is_empty() {
        let q0 = pool[0];
        b.x(q0);
        b.ccx(u[0], v[0], q0);
        for i in 0..m {
            b.ccx(q0, odd_d[i + 1], tmp_hi[i]);
        }
        b.ccx(u[0], v[0], q0);
        b.x(q0);
    } else {
        b.x(tmp_hi[0]);
        b.ccx(u[0], v[0], tmp_hi[0]);
        for i in 1..m {
            b.ccx(tmp_hi[0], odd_d[i + 1], tmp_hi[i]);
        }
        b.x(odd_d[1]);
        b.cx(odd_d[1], tmp_hi[0]);
        and_dirty(b, &[(odd_d[1], false), (u[0], false), (v[0], false)], tmp_hi[0], dirty);
        b.x(odd_d[1]);
    }

    // 2) Add `P_hi = ((u * v) >> 1) mod 2^m`, then `tmp_hi <- (p_hi(d) - tmp_hi) mod 2^m`!
    //    Since `(p_hi - P_hi) - q_0 * odd_d[1..d] === p_hi - (q_0 * odd_d[1..d] + P_hi)`, `bit = 0` is DONE!
    ctrl_add_mod(b, v[0], tmp_hi, &u[1..d], false, pool);
    for j in 1..d {
        ctrl_add_mod(b, v[j], &tmp_hi[j - 1..m], &u[0..d - j], false, pool);
    }
    super::bezout_edge_lowpool::sub_from_p_lo_hi(b, tmp_hi, dirty);

    // 3) `bit = 1`: `tmp_hi[1..m] -= tmp_hi[0] * odd_d[1..m] mod 2^{m-1}`
    ctrl_add_mod(b, tmp_hi[0], &tmp_hi[1..m], &odd_d[1..m], true, pool);

    // 4) Repay `repay_bit1` on `tmp_hi[0]` (`0 T`), then erase `tmp_hi[0] -> |0>` via exact `q_1`!
    for &bit in repay_bit1 {
        if bit != crate::circuit::NO_BIT {
            b.z_if(tmp_hi[0], bit);
        }
    }
    toggle_q1(b, tmp_hi[0]);

    // 5) `bit = 2..d - 1` using `[tmp_hi[0], pool...]` as clean carry pool (`>= 1` clean wire even at `pool = 0`!)
    let mut eff_pool = Vec::with_capacity(1 + pool.len());
    eff_pool.push(tmp_hi[0]);
    eff_pool.extend_from_slice(pool);
    for bit in 2..d - 1 {
        ctrl_add_mod(b, tmp_hi[bit - 1], &tmp_hi[bit..m], &odd_d[1..d - bit], true, &eff_pool);
    }
}

/// W3's exact `17 T` reference kernel for `Δ = 3` (`0` ancillas).
pub fn bezout_kernel_delta3_w3ref(b: &mut B, u: &[QubitId], v: &[QubitId], odd_d: &[QubitId], tmp: &[QubitId]) {
    assert_eq!(u.len(), 3);
    for &q in tmp { b.x(q); }
    for j in 0..3 { ctrl_add_mod(b, u[j], &tmp[j..3], &v[0..3 - j], true, &[]); }
    for bit in 0..2 { ctrl_add_mod(b, tmp[bit], &tmp[bit + 1..3], &odd_d[1..3 - bit], true, &[]); }
}

// ============================================================================
// Exact zero-ancilla (63 + Δ)-lane -> Δ-lane binary CSWAP funnel
// ============================================================================

pub fn funnel_shift_down(b: &mut B, w: &[QubitId], shift_bits: &[QubitId], delta: usize) {
    assert_eq!(shift_bits.len(), 6);
    assert!(w.len() >= delta);
    for k in (0..6).rev() {
        let stride = 1usize << k;
        let max_j = delta + stride - 1;
        let lim = max_j.min(w.len().saturating_sub(stride));
        for j in 0..lim {
            b.cswap(shift_bits[k], w[j], w[j + stride]);
        }
    }
}

pub fn core_funnel_slice(core: &[QubitId], delta: usize, early: bool, env: u16) -> (Vec<QubitId>, bool) {
    let full_len = 63 + delta;
    if early {
        let hi_idx = 288isize - env as isize;
        assert!(hi_idx >= (delta as isize - 1) && (hi_idx as usize) < core.len(), "early env={env} d={delta}");
        let len = full_len.min((hi_idx + 1) as usize);
        let slice = (0..len).map(|j| core[(hi_idx as usize) - j]).collect();
        (slice, len < full_len)
    } else {
        let lo_idx = (226 - delta as isize) - env as isize;
        assert!(lo_idx >= 0 && (lo_idx as usize) + delta <= core.len(), "late env={env} d={delta}");
        let lo = lo_idx as usize;
        let len = full_len.min(core.len() - lo);
        let slice = (0..len).map(|j| core[lo + j]).collect();
        (slice, len < full_len)
    }
}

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

// ============================================================================
// FAST Edge-slot Bézout kernel: Clean ge_const / eq + Chunked Hensel div_2adic!
// ============================================================================

fn bit_always_valid(early: bool, env: u16, k: usize) -> bool {
    if early {
        (env as usize) + k <= 225
    } else {
        (env as usize) >= k + 34
    }
}

fn ge_dirty_cost(n: usize, k: isize, g_len: usize) -> usize {
    if k >= (1isize << n) { return 0; }
    let and_cost = |l: usize| -> usize { if l <= 1 { 0 } else if l == 2 { 1 } else { 4 * (l - 2) } };
    if k <= 0 { return and_cost(g_len); }
    let kk = k as usize;
    let mut tot = 0usize;
    for i in (0..n).rev() {
        if (kk >> i) & 1 == 0 {
            tot += and_cost(g_len + (n - 1 - i) + 1);
        }
    }
    tot += and_cost(g_len + n);
    tot
}

fn ge_const_dirty_opt(b: &mut B, v: &[QubitId], k: isize, out: QubitId, gate: &[(QubitId, bool)], dirty: &[QubitId]) {
    let n = v.len();
    let maxv = 1isize << n;
    if k >= maxv { return; }
    if k <= 0 {
        if gate.is_empty() { b.x(out); } else { and_dirty(b, gate, out, dirty); }
        return;
    }
    let c_direct = ge_dirty_cost(n, k, gate.len());
    let k_comp = maxv - k;
    let g_cost = if gate.len() <= 1 { 0 } else if gate.len() == 2 { 1 } else { 4 * (gate.len() - 2) };
    let c_comp = g_cost + ge_dirty_cost(n, k_comp, gate.len());
    if c_comp < c_direct {
        if gate.is_empty() { b.x(out); } else { and_dirty(b, gate, out, dirty); }
        for &q in v { b.x(q); }
        ge_const_dirty_gated(b, v, k_comp, out, gate, dirty);
        for &q in v { b.x(q); }
    } else {
        ge_const_dirty_gated(b, v, k, out, gate, dirty);
    }
}

/// Fast `out ^= [u == target]` on 6-bit unsigned `u` using `aux` clean ancillas (5 T if `aux.len() >= 4`, else `and_dirty` 16 T).
fn eq6_fast(b: &mut B, u: &[QubitId], target: usize, out: QubitId, aux: &[QubitId], dirty: &[QubitId]) {
    assert!(target < 64);
    let lits: Vec<(QubitId, bool)> = (0..6).map(|i| (u[i], ((target >> i) & 1) == 0)).collect();
    if aux.len() >= 4 {
        // Inline clean 6-literal AND using caller's aux[0..4] (5 T, 0 allocations!)
        for &(q, ng) in &lits { if ng { b.x(q); } }
        b.and_c(lits[0].0, lits[1].0, aux[0]);
        b.and_c(aux[0], lits[2].0, aux[1]);
        b.and_c(aux[1], lits[3].0, aux[2]);
        b.and_c(aux[2], lits[4].0, aux[3]);
        b.ccx(aux[3], lits[5].0, out);
        b.and_u(aux[2], lits[4].0, aux[3]);
        b.and_u(aux[1], lits[3].0, aux[2]);
        b.and_u(aux[0], lits[2].0, aux[1]);
        b.and_u(lits[0].0, lits[1].0, aux[0]);
        for &(q, ng) in &lits { if ng { b.x(q); } }
    } else if aux.len() >= 2 {
        // 2-clean hybrid: aux[0] = l0&l1 (1 T), aux[1] = aux[0]&l2 (1 T), and_dirty([aux[1], l3, l4, l5], out) (8 T) = 10 T!
        for &(q, ng) in &lits { if ng { b.x(q); } }
        b.and_c(lits[0].0, lits[1].0, aux[0]);
        b.and_c(aux[0], lits[2].0, aux[1]);
        and_dirty(b, &[(aux[1], false), (lits[3].0, false), (lits[4].0, false), (lits[5].0, false)], out, dirty);
        b.and_u(aux[0], lits[2].0, aux[1]);
        b.and_u(lits[0].0, lits[1].0, aux[0]);
        for &(q, ng) in &lits { if ng { b.x(q); } }
    } else if aux.len() == 1 {
        // 1-clean hybrid: aux[0] = l0&l1 (1 T), and_dirty([aux[0], l2..l5], out) (12 T) = 13 T!
        for &(q, ng) in &lits { if ng { b.x(q); } }
        b.and_c(lits[0].0, lits[1].0, aux[0]);
        and_dirty(b, &[(aux[0], false), (lits[2].0, false), (lits[3].0, false), (lits[4].0, false), (lits[5].0, false)], out, dirty);
        b.and_u(lits[0].0, lits[1].0, aux[0]);
        for &(q, ng) in &lits { if ng { b.x(q); } }
    } else {
        and_dirty(b, &lits, out, dirty);
    }
}

/// Safe `and_dirty` supporting up to 10 literals with `dirty.len() >= 6` (zero overhead when `dirty.len() >= lits.len() - 2`).
fn and_dirty_safe(b: &mut B, lits: &[(QubitId, bool)], tgt: QubitId, dirty: &[QubitId]) {
    if lits.len() <= 2 || dirty.len() + 2 >= lits.len() {
        and_dirty(b, lits, tgt, dirty);
        return;
    }
    assert!(dirty.len() >= 5, "and_dirty_safe needs >= 5 dirty lanes");
    // Barenco Lemma 7.3 dirty split: head = lits[..k], tail = [c, lits[k..]] using c = dirty[0], rest = dirty[1..].
    let c = dirty[0];
    let rest = &dirty[1..];
    let k = (lits.len() - rest.len() - 1).max(2).min(lits.len() - 2);
    let head = &lits[..k];
    let mut tail = Vec::with_capacity(1 + lits.len() - k);
    tail.push((c, false));
    tail.extend_from_slice(&lits[k..]);
    and_dirty_safe(b, head, c, rest);
    and_dirty_safe(b, &tail, tgt, rest);
    and_dirty_safe(b, head, c, rest);
    and_dirty_safe(b, &tail, tgt, rest);
}

/// Exact 0-clean-ancilla borrowed-dirty controlled incrementer `dst[0..m] += ctrl ? 1 : 0 (mod 2^m)`:
/// - Fast path (`dirty.len() >= m`): uses `m` borrowed dirty qubits `g = &dirty[0..m]` in `4*(m - 1)` T.
/// - Compact path (`dirty.len() < m`, requires `dirty.len() >= 4`, supports all `m <= 12` at `dirty.len() >= 6`!):
///   recursively splits `dst` into `(lo, hi)` using `c_wire = dirty[0]` + `rest = &dirty[1..]` via the exact
///   4-case toggle identity `cx(c,hi); c^=carry; hi+=c; c^=carry; cx(c,hi); hi+=c`, restoring all dirty wires!
pub fn ctrl_inc_dirty_ttk(b: &mut B, ctrl: QubitId, dst: &[QubitId], dirty: &[QubitId]) {
    let m = dst.len();
    if m == 0 {
        return;
    }
    if m == 1 {
        b.cx(ctrl, dst[0]);
        return;
    }
    if m == 2 {
        b.ccx(ctrl, dst[0], dst[1]);
        b.cx(ctrl, dst[0]);
        return;
    }
    if dirty.len() >= m {
        let g = &dirty[..m];
        for &q in dst { b.cx(ctrl, q); }
        ttk_add_0anc(b, dst, g);
        for &q in dst { b.cx(ctrl, q); }
        for &q in g { b.cx(ctrl, q); }
        add_mod(b, dst, g, true, &[]);
        for &q in g { b.cx(ctrl, q); }
        return;
    }
    assert!(dirty.len() >= 4, "ctrl_inc_dirty_ttk(m={m}) needs >= 4 dirty wires");
    let c_wire = dirty[0];
    let rest = &dirty[1..]; // len >= 3 (>= 5 when caller passes 6!)
    // Choose split point `half <= rest.len()` so `lo` fits direct TTK and `ctrl & lo[0..half]` has `half+1 <= rest.len()+1` lits!
    let half = rest.len().min(m - 1);
    let (lo, hi) = dst.split_at(half);
    let mut carry_lits = Vec::with_capacity(half + 1);
    carry_lits.push((ctrl, false));
    for &q in lo {
        carry_lits.push((q, false));
    }
    for &q in hi { b.cx(c_wire, q); }
    and_dirty_safe(b, &carry_lits, c_wire, rest);
    ctrl_inc_dirty_ttk(b, c_wire, hi, rest);
    and_dirty_safe(b, &carry_lits, c_wire, rest);
    for &q in hi { b.cx(c_wire, q); }
    ctrl_inc_dirty_ttk(b, c_wire, hi, rest);
    // Finally increment `lo` controlled on `ctrl` (fits `dirty.len() >= half` directly!)
    ctrl_inc_dirty_ttk(b, ctrl, lo, dirty);
}

/// Exact 3-bit comparison `out = [u[0..3] >= t]` (`1 <= t <= 7`) into CLEAN `out` (`|0>`) using
/// at most `1` clean ancilla `tmp` (`<= 2 T` compute; `0 T` `and_u` when inverted via `play(..., true)`!).
fn ge3_into_clean(b: &mut B, u: &[QubitId], t: usize, out: QubitId, tmp: QubitId) {
    let (a, bb, c) = (u[0], u[1], u[2]);
    match t {
        1 => {
            // a | b | c = 1 ^ (!a & !b & !c)
            b.x(a); b.x(bb); b.x(c);
            b.and_c(a, bb, tmp);
            b.and_c(tmp, c, out);
            b.and_u(a, bb, tmp);
            b.x(c); b.x(bb); b.x(a);
            b.x(out);
        }
        2 => {
            // b | c = 1 ^ (!b & !c)
            b.x(bb); b.x(c);
            b.and_c(bb, c, out);
            b.x(c); b.x(bb);
            b.x(out);
        }
        3 => {
            // c | (a & b) = 1 ^ (!c & !(a & b))
            b.and_c(a, bb, tmp);
            b.x(c); b.x(tmp);
            b.and_c(c, tmp, out);
            b.x(tmp); b.x(c);
            b.and_u(a, bb, tmp);
            b.x(out);
        }
        4 => {
            b.cx(c, out);
        }
        5 => {
            // c & (a | b) = c & !(!a & !b)
            b.x(a); b.x(bb);
            b.and_c(a, bb, tmp);
            b.x(tmp);
            b.and_c(c, tmp, out);
            b.x(tmp);
            b.and_u(a, bb, tmp);
            b.x(bb); b.x(a);
        }
        6 => {
            // c & b
            b.and_c(c, bb, out);
        }
        7 => {
            // a & b & c
            b.and_c(a, bb, tmp);
            b.and_c(tmp, c, out);
            b.and_u(a, bb, tmp);
        }
        _ => unreachable!(),
    }
}

/// Exact 6-bit comparison `out ^= [u >= thresh]` (`1 <= thresh <= 63`) using ONLY `3` clean ancillas `aux[0..3]`!
/// Cost: **`<= 7 T`** (vs `~48 T` `and_dirty`!). Works cleanly inside `b.begin()..b.end()` recordings too!
pub fn ge6_clean3(b: &mut B, u: &[QubitId], thresh: usize, out: QubitId, aux: &[QubitId]) {
    assert!((1..64).contains(&thresh) && aux.len() >= 3);
    let t_hi = thresh >> 3;
    let t_lo = thresh & 7;
    if t_lo == 0 {
        // [u >= 8 * t_hi] === [u[3..6] >= t_hi]
        b.begin();
        ge3_into_clean(b, &u[3..6], t_hi, aux[0], aux[1]);
        let r = b.end();
        b.play(&r, false);
        b.cx(aux[0], out);
        b.play(&r, true);
        return;
    }
    // Term 1: [u[3..6] >= t_hi + 1]
    if t_hi < 7 {
        b.begin();
        ge3_into_clean(b, &u[3..6], t_hi + 1, aux[0], aux[1]);
        let r1 = b.end();
        b.play(&r1, false);
        b.cx(aux[0], out);
        b.play(&r1, true);
    }
    // Term 2: [u[3..6] == t_hi] & [u[0..3] >= t_lo]
    b.begin();
    for i in 0..3 {
        if ((t_hi >> i) & 1) == 0 { b.x(u[3 + i]); }
    }
    b.and_c(u[3], u[4], aux[2]);
    b.and_c(aux[2], u[5], aux[0]);
    b.and_u(u[3], u[4], aux[2]);
    for i in 0..3 {
        if ((t_hi >> i) & 1) == 0 { b.x(u[3 + i]); }
    }
    ge3_into_clean(b, &u[0..3], t_lo, aux[1], aux[2]);
    let r2 = b.end();
    b.play(&r2, false);
    b.ccx(aux[0], aux[1], out);
    b.play(&r2, true);
}

/// Fast `out ^= [u >= thresh]` on 6-bit unsigned `u` using `aux` clean ancillas:
/// `<= 5 T` if `aux.len() >= 5`, `<= 7 T` if `aux.len() >= 3` (`ge6_clean3`!), else `ge_const_dirty_opt`.
fn ge6_fast(b: &mut B, u: &[QubitId], thresh: isize, out: QubitId, aux: &[QubitId], dirty: &[QubitId]) {
    if thresh <= 0 {
        b.x(out);
        return;
    }
    if thresh >= 64 {
        return;
    }
    if aux.len() >= 5 {
        ge_const(b, u, thresh, out, &aux[..5]);
    } else if aux.len() >= 3 {
        ge6_clean3(b, u, thresh as usize, out, &aux[..3]);
    } else {
        ge_const_dirty_opt(b, u, thresh, out, &[], dirty);
    }
}

/// Compute `eq_bit = [u == target]` using `aux` (while keeping prefix ancillas live!), execute `body(b, eq_bit, rem_aux)`,
/// then uncompute `eq_bit` with `0-T` `and_u` wherever clean ancillas exist!
/// Cuts `[u == target]` + body + uncompute from `20..36 T` down to **`5..11 T`**!
fn with_eq6_fast(
    b: &mut B,
    u: &[QubitId],
    target: usize,
    avail: &[QubitId], // clean qubits available (avail.len() >= 1)
    dirty: &[QubitId],
    mut body: impl FnMut(&mut B, QubitId, &[QubitId]),
) {
    assert!(target < 64 && !avail.is_empty());
    let lits: [(QubitId, bool); 6] = std::array::from_fn(|i| (u[i], ((target >> i) & 1) == 0));
    if avail.len() >= 5 {
        // 5+ clean: 4 prefix + eq_bit, 5 T compute + 0 T and_u uncompute!
        for &(q, ng) in &lits { if ng { b.x(q); } }
        b.and_c(lits[0].0, lits[1].0, avail[0]);
        b.and_c(avail[0], lits[2].0, avail[1]);
        b.and_c(avail[1], lits[3].0, avail[2]);
        b.and_c(avail[2], lits[4].0, avail[3]);
        b.and_c(avail[3], lits[5].0, avail[4]);
        for &(q, ng) in &lits { if ng { b.x(q); } }
        body(b, avail[4], &avail[5..]);
        for &(q, ng) in &lits { if ng { b.x(q); } }
        b.and_u(avail[3], lits[5].0, avail[4]);
        b.and_u(avail[2], lits[4].0, avail[3]);
        b.and_u(avail[1], lits[3].0, avail[2]);
        b.and_u(avail[0], lits[2].0, avail[1]);
        b.and_u(lits[0].0, lits[1].0, avail[0]);
        for &(q, ng) in &lits { if ng { b.x(q); } }
    } else if avail.len() == 4 {
        // 4 clean: 3 prefix + eq_bit via 3-lit and_dirty (3 T + 4 T = 7 T compute, 4 T uncompute = 11 T total!)
        for &(q, ng) in &lits { if ng { b.x(q); } }
        b.and_c(lits[0].0, lits[1].0, avail[0]);
        b.and_c(avail[0], lits[2].0, avail[1]);
        b.and_c(avail[1], lits[3].0, avail[2]);
        and_dirty(b, &[(avail[2], false), (lits[4].0, false), (lits[5].0, false)], avail[3], dirty);
        for &(q, ng) in &lits { if ng { b.x(q); } }
        body(b, avail[3], &[]);
        for &(q, ng) in &lits { if ng { b.x(q); } }
        and_dirty(b, &[(avail[2], false), (lits[4].0, false), (lits[5].0, false)], avail[3], dirty);
        b.and_u(avail[1], lits[3].0, avail[2]);
        b.and_u(avail[0], lits[2].0, avail[1]);
        b.and_u(lits[0].0, lits[1].0, avail[0]);
        for &(q, ng) in &lits { if ng { b.x(q); } }
    } else if avail.len() == 3 {
        // 3 clean: 2 prefix + eq_bit via 4-lit and_dirty (2 T + 8 T + 8 T = 18 T total)
        for &(q, ng) in &lits { if ng { b.x(q); } }
        b.and_c(lits[0].0, lits[1].0, avail[0]);
        b.and_c(avail[0], lits[2].0, avail[1]);
        and_dirty(b, &[(avail[1], false), (lits[3].0, false), (lits[4].0, false), (lits[5].0, false)], avail[2], dirty);
        for &(q, ng) in &lits { if ng { b.x(q); } }
        body(b, avail[2], &[]);
        for &(q, ng) in &lits { if ng { b.x(q); } }
        and_dirty(b, &[(avail[1], false), (lits[3].0, false), (lits[4].0, false), (lits[5].0, false)], avail[2], dirty);
        b.and_u(avail[0], lits[2].0, avail[1]);
        b.and_u(lits[0].0, lits[1].0, avail[0]);
        for &(q, ng) in &lits { if ng { b.x(q); } }
    } else if avail.len() == 2 {
        // 2 clean: 1 prefix + eq_bit via 5-lit and_dirty (1 T + 12 T + 12 T = 25 T total)
        for &(q, ng) in &lits { if ng { b.x(q); } }
        b.and_c(lits[0].0, lits[1].0, avail[0]);
        and_dirty(b, &[(avail[0], false), (lits[2].0, false), (lits[3].0, false), (lits[4].0, false), (lits[5].0, false)], avail[1], dirty);
        for &(q, ng) in &lits { if ng { b.x(q); } }
        body(b, avail[1], &[]);
        for &(q, ng) in &lits { if ng { b.x(q); } }
        and_dirty(b, &[(avail[0], false), (lits[2].0, false), (lits[3].0, false), (lits[4].0, false), (lits[5].0, false)], avail[1], dirty);
        b.and_u(lits[0].0, lits[1].0, avail[0]);
        for &(q, ng) in &lits { if ng { b.x(q); } }
    } else {
        and_dirty(b, &lits, avail[0], dirty);
        body(b, avail[0], &[]);
        and_dirty(b, &lits, avail[0], dirty);
    }
}

/// Record forward materialization of `eff[k_start .. k_start + buf.len()]` into `buf` (keeping `m_valid` live!).
/// Because `buf[0..len]` all start `|0>`, BOTH `ge6_fast` AND early `idx` steps reuse still-clean `buf[idx+1..]`
/// as extra clean ancillas, AND `b.play(&rec, true)` automatically uncomputes `buf` + `m_valid` with `0-T` `and_u`!
fn record_fill_effective_slice(
    b: &mut B,
    early: bool,
    env: u16,
    k_start: usize,
    delta_reg: &[QubitId],
    raw: &[QubitId],
    is_y_lit: Option<(QubitId, bool)>,
    buf: &[QubitId],     // starts |0>^len, holds eff[k_start..k_start+len] on exit
    m_valid: QubitId,    // starts |0>, holds final running m_valid on exit (restored by play(..., true)!)
    scr: &[QubitId],     // extra clean scratch (scr.len() >= 1)
    dirty: &[QubitId],
) {
    let len = buf.len();
    if len == 0 {
        return;
    }
    if (k_start..k_start + len).all(|k| bit_always_valid(early, env, k)) {
        for idx in 0..len {
            b.cx(raw[k_start + idx], buf[idx]);
        }
        return;
    }

    // All `buf[0..len]` + `scr` are clean |0> right now!
    let mut all_clean: Vec<QubitId> = Vec::with_capacity(scr.len() + len);
    all_clean.extend_from_slice(scr);
    all_clean.extend_from_slice(buf);

    b.x(delta_reg[5]);
    if early {
        let t0 = 289isize - env as isize - k_start as isize;
        b.x(m_valid);
        ge6_fast(b, delta_reg, t0, m_valid, &all_clean, dirty);
        for idx in 0..len {
            let k = k_start + idx;
            let mut avail: Vec<QubitId> = Vec::with_capacity(scr.len() + len - idx);
            avail.extend_from_slice(scr);
            avail.extend_from_slice(&buf[idx..]); // buf[idx] is STILL |0> during eq step!
            if idx > 0 {
                let eq_t = 289isize - env as isize - k as isize;
                if (0..64).contains(&eq_t) {
                    eq6_fast(b, delta_reg, eq_t as usize, m_valid, &avail, dirty);
                }
            }
            if bit_always_valid(true, env, k) {
                b.cx(raw[k], buf[idx]);
            } else {
                b.ccx(m_valid, raw[k], buf[idx]);
            }
        }
    } else {
        let t0 = (k_start as isize) + 33 - env as isize;
        ge6_fast(b, delta_reg, t0, m_valid, &all_clean, dirty);
        for idx in 0..len {
            let k = k_start + idx;
            let tk = (k as isize) + 33 - env as isize;
            let has_eq = (0..64).contains(&tk);
            if bit_always_valid(false, env, k) {
                b.cx(raw[k], buf[idx]);
                if has_eq && idx + 1 < len {
                    let mut avail: Vec<QubitId> = Vec::with_capacity(scr.len() + len - 1 - idx);
                    avail.extend_from_slice(scr);
                    avail.extend_from_slice(&buf[idx + 1..]);
                    eq6_fast(b, delta_reg, tk as usize, m_valid, &avail, dirty);
                }
                continue;
            }
            b.ccx(m_valid, raw[k], buf[idx]);
            let need_adv = idx + 1 < len;
            let need_y = is_y_lit.is_some();
            if has_eq && (need_adv || need_y) {
                let mut avail: Vec<QubitId> = Vec::with_capacity(scr.len() + len - 1 - idx);
                avail.extend_from_slice(scr);
                avail.extend_from_slice(&buf[idx + 1..]);
                if !need_adv && need_y && avail.len() <= 1 {
                    // Direct 8-literal Term 2 using 1 clean temp saves 1 full eq6 uncompute!
                    let (iy_q, iy_neg) = is_y_lit.unwrap();
                    if iy_neg { b.x(iy_q); }
                    b.x(raw[k]);
                    let t = tk as usize;
                    if avail.len() == 1 {
                        b.and_c(iy_q, raw[k], avail[0]);
                        let mut lits = Vec::with_capacity(7);
                        lits.push((avail[0], false));
                        for i in 0..6 { lits.push((delta_reg[i], ((t >> i) & 1) == 0)); }
                        and_dirty(b, &lits, buf[idx], dirty);
                        b.and_u(iy_q, raw[k], avail[0]);
                    } else {
                        let mut lits = Vec::with_capacity(8);
                        lits.push((iy_q, false));
                        lits.push((raw[k], false));
                        for i in 0..6 { lits.push((delta_reg[i], ((t >> i) & 1) == 0)); }
                        and_dirty(b, &lits, buf[idx], dirty);
                    }
                    b.x(raw[k]);
                    if iy_neg { b.x(iy_q); }
                } else {
                    with_eq6_fast(b, delta_reg, tk as usize, &avail, dirty, |b, eq_bit, rem_aux| {
                        if let Some((iy_q, iy_neg)) = is_y_lit {
                            if iy_neg { b.x(iy_q); }
                            b.x(raw[k]);
                            if !rem_aux.is_empty() {
                                b.and_c(eq_bit, iy_q, rem_aux[0]);
                                b.ccx(rem_aux[0], raw[k], buf[idx]);
                                b.and_u(eq_bit, iy_q, rem_aux[0]);
                            } else {
                                and_dirty(b, &[(eq_bit, false), (iy_q, false), (raw[k], false)], buf[idx], dirty);
                            }
                            b.x(raw[k]);
                            if iy_neg { b.x(iy_q); }
                        }
                        if need_adv {
                            b.cx(eq_bit, m_valid);
                        }
                    });
                }
            }
        }
    }
    b.x(delta_reg[5]);
}

/// Fast single-bit `out ^= gate & eff[k]` using clean `aux` (for residual single bits like `k = 1` in final block).
fn xor_effective_bit_fast(
    b: &mut B,
    early: bool,
    env: u16,
    k: usize,
    delta_reg: &[QubitId],
    raw_bit: QubitId,
    is_y_lit: Option<(QubitId, bool)>,
    gate: Option<QubitId>,
    out: QubitId,
    aux: &[QubitId], // optional clean ancillas (uses aux[0] as clean temp if available!)
    dirty: &[QubitId],
) {
    if bit_always_valid(early, env, k) {
        match gate {
            Some(g) => b.ccx(g, raw_bit, out),
            None => b.cx(raw_bit, out),
        }
        return;
    }
    if aux.len() >= 2 {
        // Compute eff[k] into aux[0] using scratch = [aux[1], ...]? Better: reuse xor_effective_slice_seq when aux >= 3!
        let tmp_b = aux[0];
        let rest = &aux[1..];
        if rest.len() >= 2 {
            // Compute single bit into tmp_b, then ccx(gate, tmp_b, out) (or cx), then uncompute!
            let raw_dummy_idx = 0usize;
            let _ = raw_dummy_idx;
            // Direct clean path: aux[0] = [valid], rest[0..] = ge/eq chain!
            b.x(delta_reg[5]);
            if early {
                let thresh = 289isize - env as isize - k as isize;
                b.x(tmp_b);
                ge6_fast(b, delta_reg, thresh, tmp_b, rest, dirty);
                match gate {
                    Some(g) => {
                        b.and_c(tmp_b, raw_bit, rest[0]);
                        b.ccx(g, rest[0], out);
                        b.and_u(tmp_b, raw_bit, rest[0]);
                    }
                    None => b.ccx(tmp_b, raw_bit, out),
                }
                ge6_fast(b, delta_reg, thresh, tmp_b, rest, dirty);
                b.x(tmp_b);
            } else {
                let thresh = (k as isize) + 33 - env as isize;
                ge6_fast(b, delta_reg, thresh, tmp_b, rest, dirty);
                match gate {
                    Some(g) => {
                        b.and_c(tmp_b, raw_bit, rest[0]);
                        b.ccx(g, rest[0], out);
                        b.and_u(tmp_b, raw_bit, rest[0]);
                    }
                    None => b.ccx(tmp_b, raw_bit, out),
                }
                ge6_fast(b, delta_reg, thresh, tmp_b, rest, dirty);
                if let Some((iy_q, iy_neg)) = is_y_lit {
                    if (0..64).contains(&thresh) {
                        eq6_fast(b, delta_reg, thresh as usize, tmp_b, rest, dirty);
                        if iy_neg { b.x(iy_q); }
                        b.x(raw_bit);
                        match gate {
                            Some(g) => {
                                b.and_c(tmp_b, iy_q, rest[0]);
                                b.and_c(rest[0], raw_bit, rest[1]);
                                b.ccx(g, rest[1], out);
                                b.and_u(rest[0], raw_bit, rest[1]);
                                b.and_u(tmp_b, iy_q, rest[0]);
                            }
                            None => {
                                b.and_c(tmp_b, iy_q, rest[0]);
                                b.ccx(rest[0], raw_bit, out);
                                b.and_u(tmp_b, iy_q, rest[0]);
                            }
                        }
                        b.x(raw_bit);
                        if iy_neg { b.x(iy_q); }
                        eq6_fast(b, delta_reg, thresh as usize, tmp_b, rest, dirty);
                    }
                }
            }
            b.x(delta_reg[5]);
            return;
        }
    }
    // 0-or-1-aux dirty fallback
    b.x(delta_reg[5]);
    let mut base_gate: Vec<(QubitId, bool)> = Vec::with_capacity(3);
    if let Some(g) = gate { base_gate.push((g, false)); }
    if early {
        let thresh = 289isize - env as isize - k as isize;
        match gate { Some(g) => b.ccx(g, raw_bit, out), None => b.cx(raw_bit, out) }
        base_gate.push((raw_bit, false));
        ge_const_dirty_opt(b, delta_reg, thresh, out, &base_gate, dirty);
    } else {
        let thresh = (k as isize) + 33 - env as isize;
        {
            let mut g1 = base_gate.clone();
            g1.push((raw_bit, false));
            ge_const_dirty_opt(b, delta_reg, thresh, out, &g1, dirty);
        }
        if let Some(iy) = is_y_lit {
            if (0..64).contains(&thresh) {
                let mut lits = base_gate;
                lits.push(iy);
                lits.push((raw_bit, true));
                let t = thresh as usize;
                for i in 0..6 { lits.push((delta_reg[i], ((t >> i) & 1) == 0)); }
                and_dirty_safe(b, &lits, out, dirty);
            }
        }
    }
    b.x(delta_reg[5]);
}

/// Clean Cuccaro `dst[0..w] -= ctrl ? zero_ext(src[0..s]) : 0 (mod 2^w)` (`1 <= s <= w`),
/// using `pool.len() >= 1` (`c0 = pool[0]`, optional `vb = pool[1]` if `pool.len() >= 2`) + `ctrl_inc_dirty_ttk`!
pub(crate) fn ctrl_sub_ext_clean(b: &mut B, ctrl: QubitId, dst: &[QubitId], src: &[QubitId], pool: &[QubitId], dirty: &[QubitId]) {
    let w = dst.len();
    let s = src.len();
    assert!(s >= 1 && s <= w);
    if s == w {
        ctrl_add_mod(b, ctrl, dst, src, true, pool);
        return;
    }
    if s == 1 {
        if !pool.is_empty() {
            let vb = pool[0];
            b.and_c(ctrl, src[0], vb);
            if w >= 4 {
                for &q in dst { b.x(q); }
                ctrl_inc_dirty_ttk(b, vb, dst, dirty);
                for &q in dst { b.x(q); }
            } else if pool.len() >= 2 {
                ctrl_dec_hybrid(b, vb, dst, pool[1], dirty);
            } else {
                for &q in dst { b.x(q); }
                for i in (1..w).rev() {
                    let mut lits = Vec::with_capacity(i + 1);
                    lits.push((vb, false));
                    for &q in &dst[0..i] { lits.push((q, false)); }
                    and_dirty(b, &lits, dst[i], dirty);
                }
                b.cx(vb, dst[0]);
                for &q in dst { b.x(q); }
            }
            b.and_u(ctrl, src[0], vb);
        } else {
            for &q in dst { b.x(q); }
            for i in (1..w).rev() {
                let mut lits = Vec::with_capacity(i + 2);
                lits.push((ctrl, false));
                lits.push((src[0], false));
                for &q in &dst[0..i] { lits.push((q, false)); }
                and_dirty(b, &lits, dst[i], dirty);
            }
            b.ccx(ctrl, src[0], dst[0]);
            for &q in dst { b.x(q); }
        }
        return;
    }
    assert!(!pool.is_empty(), "ctrl_sub_ext_clean(2 <= s < w) needs >= 1 clean carry c0");
    let c0 = pool[0];
    for &q in dst {
        b.x(q);
    }
    // Cuccaro MAJ up on bits 0..s: bit 0 uses and_c into c0, bits 1..s leave carry-out c_s on src[s-1]!
    b.and_c(dst[0], src[0], c0);
    for i in 1..s {
        let cin = if i == 1 { c0 } else { src[i - 1] };
        b.cx(src[i], dst[i]);
        b.cx(src[i], cin);
        b.ccx(cin, dst[i], src[i]);
    }
    // Increment dst[s..w] controlled on `ctrl & src[s-1]`!
    let rem_w = w - s;
    if rem_w == 1 {
        b.ccx(ctrl, src[s - 1], dst[s]);
    } else if pool.len() >= 2 {
        let vb = pool[1];
        b.and_c(ctrl, src[s - 1], vb);
        if rem_w >= 4 {
            ctrl_inc_dirty_ttk(b, vb, &dst[s..w], dirty);
        } else {
            for i in (s + 2..w).rev() {
                let mut lits = Vec::with_capacity(i - s + 1);
                lits.push((vb, false));
                for &q in &dst[s..i] { lits.push((q, false)); }
                and_dirty(b, &lits, dst[i], dirty);
            }
            b.ccx(vb, dst[s], dst[s + 1]);
            b.cx(vb, dst[s]);
        }
        b.and_u(ctrl, src[s - 1], vb);
    } else if rem_w >= 4 {
        // pool.len() == 1 (c0 busy!): borrow dirty[rem_w] as temporary? No, dirty is arbitrary!
        // Compute ctrl_inc_dirty_ttk on dst[s..w] using ctrl = (ctrl & src[s-1])?
        // Wait: `dst[s..w] += (ctrl & src[s-1])` via 2-control dirty-TTK:
        //   cswap(ctrl, src[s-1], ...) doesn't work, instead `for &q in &dst[s..w] { ccx(ctrl, src[s-1], q) }`
        //   = rem_w Toffolis x 4 = 4*rem_w + 4*(rem_w - 1) = 8*rem_w - 4 (beats and_dirty for rem_w >= 6: 44 vs 61 T!)
        if rem_w >= 6 && dirty.len() >= rem_w {
            let g = &dirty[..rem_w];
            for &q in &dst[s..w] { b.ccx(ctrl, src[s - 1], q); }
            ttk_add_0anc(b, &dst[s..w], g);
            for &q in &dst[s..w] { b.ccx(ctrl, src[s - 1], q); }
            for &q in g { b.ccx(ctrl, src[s - 1], q); }
            add_mod(b, &dst[s..w], g, true, &[]);
            for &q in g { b.ccx(ctrl, src[s - 1], q); }
        } else {
            for i in (s + 1..w).rev() {
                let mut lits = Vec::with_capacity(i - s + 2);
                lits.push((ctrl, false));
                lits.push((src[s - 1], false));
                for &q in &dst[s..i] { lits.push((q, false)); }
                and_dirty_safe(b, &lits, dst[i], dirty);
            }
            b.ccx(ctrl, src[s - 1], dst[s]);
        }
    } else {
        for i in (s + 1..w).rev() {
            let mut lits = Vec::with_capacity(i - s + 2);
            lits.push((ctrl, false));
            lits.push((src[s - 1], false));
            for &q in &dst[s..i] { lits.push((q, false)); }
            and_dirty(b, &lits, dst[i], dirty);
        }
        b.ccx(ctrl, src[s - 1], dst[s]);
    }
    // Cuccaro UMA down on bits (s-1)..1 + Gidney AndU on bit 0
    for i in (1..s).rev() {
        let cin = if i == 1 { c0 } else { src[i - 1] };
        b.ccx(cin, dst[i], src[i]);
        b.cx(src[i], cin);
        b.cx(src[i], dst[i]);
        b.cx(cin, src[i]);
        b.ccx(ctrl, src[i], dst[i]);
        b.cx(cin, src[i]);
    }
    b.and_u(dst[0], src[0], c0);
    b.ccx(ctrl, src[0], dst[0]);
    for &q in dst {
        b.x(q);
    }
}

/// FAST Edge-slot Δ-bit Bézout kernel using `bit_always_valid` fast-paths + `ge6_clean3` + `with_eq6_fast`
/// + recorded `record_fill_effective_slice` Chunked Hensel `div_2adic` + `ctrl_inc_dirty_ttk`!
fn bezout_kernel_edge(
    b: &mut B,
    delta: usize,
    early: bool,
    env: u16,
    la_delta: &[QubitId], // currently holds LB_delta
    diff: &[QubitId],
    c_which: QubitId,
    ext: &[QubitId],
    w_x: &[QubitId],      // raw odd_d
    w_y: &[QubitId],      // raw v
    tmp: &[QubitId],
    pool: &[QubitId],     // pool.len() >= 2
    dirty: &[QubitId],
) {
    bezout_kernel_edge_ex(b, delta, early, env, la_delta, diff, c_which, ext, w_x, w_y, tmp, pool, dirty, None);
}

/// Extended `bezout_kernel_edge` with optional `d_inject: Option<QubitId>` (Revision B PART S/F):
/// In Late `A_drot` frame (`!early` after `i.value`), injects TRUE `d` (NEVER `X_core[0]`!) into
/// bit `LA_drot` of `A` (`u_la == bit + 32 - env`, 100% disjoint from `m_valid` and virtual-B).
pub(crate) fn bezout_kernel_edge_ex(
    b: &mut B,
    delta: usize,
    early: bool,
    env: u16,
    la_delta: &[QubitId], // currently holds LB_delta
    diff: &[QubitId],
    c_which: QubitId,
    ext: &[QubitId],
    w_x: &[QubitId],      // raw odd_d
    w_y: &[QubitId],      // raw v
    tmp: &[QubitId],
    pool: &[QubitId],     // pool.len() >= 2
    dirty: &[QubitId],
    d_inject: Option<QubitId>,
) {
    // Guard Rail #2 (`bezout_trunc.rs:77` `!early => env >= 33 + d` == `bezout_edge_lowpool.rs:448`) &
    // Guard Rail #3 (`d_inject` NEVER passed on Early): enforce unconditionally before low-pool/standard dispatch!
    assert!(!early || d_inject.is_none(), "Guard Rail #3: Early d_inject forbidden without is_bulk=225-d");
    if pool.len() < 2 {
        super::bezout_edge_lowpool::bezout_kernel_edge_lowpool(
            b, delta, early, env, la_delta, diff, c_which, ext, w_x, w_y, tmp, pool, dirty, d_inject,
        );
        return;
    }
    assert!(pool.len() >= 2, "bezout_kernel_edge needs >= 2 clean ancillas");
    assert!(dirty.len() >= 6, "bezout_kernel_edge needs >= 6 borrowed dirty lanes");

    // ---- 1. FAST Sequential `m_valid` `mul_mod`: tmp = (p_lo(delta) - ext * eff_v) mod 2^delta ----
    ctrl_add_mod(b, c_which, la_delta, diff, false, pool);
    let direct_sub = delta >= 9 && pool.len() < delta - 6;
    if direct_sub {
        let p_lo = super::layout3_seam::p_lo(delta);
        for i in 0..delta {
            if ((p_lo >> i) & 1) == 1 { b.x(tmp[i]); }
        }
    }

    // First handle any leading classically-always-valid bits 0..j_first with ZERO masking overhead!
    let j_first = (0..delta).find(|&j| !bit_always_valid(early, env, j)).unwrap_or(delta);
    for j in 0..j_first {
        if j == 0 && !direct_sub {
            for i in 0..delta { b.ccx(w_y[0], ext[i], tmp[i]); }
        } else {
            ctrl_add_mod(b, w_y[j], &tmp[j..delta], &ext[0..delta - j], direct_sub, pool);
        }
    }

    if j_first < delta {
        let m_valid = pool[0];
        let vb = pool[1];
        b.x(la_delta[5]);
        if early {
            let t0 = 289isize - env as isize - j_first as isize;
            b.x(m_valid);
            ge6_fast(b, la_delta, t0, m_valid, &pool[1..], dirty);
            for j in j_first..delta {
                if j > j_first {
                    let eq_t = 289isize - env as isize - j as isize;
                    if (0..64).contains(&eq_t) {
                        eq6_fast(b, la_delta, eq_t as usize, m_valid, &pool[1..], dirty);
                    }
                }
                b.and_c(m_valid, w_y[j], vb);
                if j == 0 && !direct_sub {
                    for i in 0..delta { b.ccx(vb, ext[i], tmp[i]); }
                } else {
                    ctrl_add_mod(b, vb, &tmp[j..delta], &ext[0..delta - j], direct_sub, &pool[2..]);
                }
                b.and_u(m_valid, w_y[j], vb);
            }
            let t_end = 289isize - env as isize - (delta - 1) as isize;
            ge6_fast(b, la_delta, t_end, m_valid, &pool[1..], dirty);
            b.x(m_valid);
        } else {
            // Late: for j in j_first..delta, keep `vb` computed/uncomputed using `with_eq6_fast`
            // (at pool >= 7, avail = pool[2..] has 5 clean qubits -> 5 T compute + 0 T and_u uncompute!!)!
            let t0 = (j_first as isize) + 33 - env as isize;
            ge6_fast(b, la_delta, t0, m_valid, &pool[1..], dirty);
            for j in j_first..delta {
                let tj = (j as isize) + 33 - env as isize;
                let has_eq = (0..64).contains(&tj);
                if pool.len() >= 3 && has_eq && d_inject.is_none() {
                    // Record vb computation (using pool[2..] clean ancillas!) AND uncompute by playing in reverse,
                    // keeping c0 alive ONLY if pool.len() == 3..5? Actually with_eq6_fast @ pool>=7 is 5 T + 4 T = 9 T!
                    // Even better: when pool.len() >= 4, keep eq_bit = pool[2] alive ACROSS ctrl_add_mod so we
                    // compute eq_bit ONCE (5 T @ pool>=7 / 7 T @ pool>=6 / 10 T @ pool=5 / 13 T @ pool=4) and uncompute ONCE!
                    if pool.len() >= 7 {
                        // pool[2..7] = 5 clean: compute eq_bit = pool[2] via 4-anc and_c (5 T), keep eq_bit live
                        // during ctrl_add_mod (leaving pool[3..7] = 4 clean carries!), then advance m_valid & uncompute (5 T)!
                        let eq_bit = pool[2];
                        let rest = &pool[3..]; // len >= 4!
                        eq6_fast(b, la_delta, tj as usize, eq_bit, rest, dirty);
                        b.ccx(m_valid, w_y[j], vb);
                        b.x(c_which); b.x(w_y[j]);
                        b.and_c(eq_bit, c_which, rest[0]);
                        b.ccx(rest[0], w_y[j], vb);
                        b.and_u(eq_bit, c_which, rest[0]);
                        b.x(w_y[j]); b.x(c_which);
                        if j == 0 && !direct_sub {
                            for i in 0..delta { b.ccx(vb, ext[i], tmp[i]); }
                        } else {
                            ctrl_add_mod(b, vb, &tmp[j..delta], &ext[0..delta - j], direct_sub, rest);
                        }
                        b.ccx(m_valid, w_y[j], vb);
                        b.x(c_which); b.x(w_y[j]);
                        b.and_c(eq_bit, c_which, rest[0]);
                        b.ccx(rest[0], w_y[j], vb);
                        b.and_u(eq_bit, c_which, rest[0]);
                        b.x(w_y[j]); b.x(c_which);
                        if j + 1 < delta { b.cx(eq_bit, m_valid); }
                        eq6_fast(b, la_delta, tj as usize, eq_bit, rest, dirty);
                    } else if pool.len() >= 4 && d_inject.is_none() {
                        // pool = 4..6: keep eq_bit = pool[2] alive across ctrl_add_mod (rest = pool[3..], len 1..3)!
                        let eq_bit = pool[2];
                        let rest = &pool[3..];
                        eq6_fast(b, la_delta, tj as usize, eq_bit, rest, dirty);
                        b.ccx(m_valid, w_y[j], vb);
                        b.x(c_which); b.x(w_y[j]);
                        b.and_c(eq_bit, c_which, rest[0]);
                        b.ccx(rest[0], w_y[j], vb);
                        b.and_u(eq_bit, c_which, rest[0]);
                        b.x(w_y[j]); b.x(c_which);
                        if j == 0 && !direct_sub {
                            for i in 0..delta { b.ccx(vb, ext[i], tmp[i]); }
                        } else {
                            ctrl_add_mod(b, vb, &tmp[j..delta], &ext[0..delta - j], direct_sub, rest);
                        }
                        b.ccx(m_valid, w_y[j], vb);
                        b.x(c_which); b.x(w_y[j]);
                        b.and_c(eq_bit, c_which, rest[0]);
                        b.ccx(rest[0], w_y[j], vb);
                        b.and_u(eq_bit, c_which, rest[0]);
                        b.x(w_y[j]); b.x(c_which);
                        if j + 1 < delta { b.cx(eq_bit, m_valid); }
                        eq6_fast(b, la_delta, tj as usize, eq_bit, rest, dirty);
                    } else {
                        // pool == 3: keep eq_bit = pool[2] alive, 0-anc TTK ctrl_add_mod!
                        let eq_bit = pool[2];
                        eq6_fast(b, la_delta, tj as usize, eq_bit, &[], dirty);
                        b.ccx(m_valid, w_y[j], vb);
                        and_dirty(b, &[(eq_bit, false), (c_which, true), (w_y[j], true)], vb, dirty);
                        if j == 0 && !direct_sub {
                            for i in 0..delta { b.ccx(vb, ext[i], tmp[i]); }
                        } else {
                            ctrl_add_mod(b, vb, &tmp[j..delta], &ext[0..delta - j], direct_sub, &[]);
                        }
                        b.ccx(m_valid, w_y[j], vb);
                        and_dirty(b, &[(eq_bit, false), (c_which, true), (w_y[j], true)], vb, dirty);
                        if j + 1 < delta { b.cx(eq_bit, m_valid); }
                        eq6_fast(b, la_delta, tj as usize, eq_bit, &[], dirty);
                    }
                } else {
                    // pool == 2 or !has_eq or d_inject.is_some()
                    let td = (j as isize) + 32 - env as isize;
                    let has_d_inj = j >= 1 && d_inject.is_some() && (0..64).contains(&td);
                    let toggle_vb = |b: &mut B| {
                        b.ccx(m_valid, w_y[j], vb);
                        if has_eq {
                            let t = tj as usize;
                            let mut lits = Vec::with_capacity(8);
                            lits.push((c_which, true));
                            lits.push((w_y[j], true));
                            for i in 0..6 { lits.push((la_delta[i], ((t >> i) & 1) == 0)); }
                            and_dirty(b, &lits, vb, dirty);
                        }
                        if has_d_inj {
                            let dq = d_inject.unwrap();
                            let t = td as usize;
                            let mut lits = Vec::with_capacity(8);
                            lits.push((dq, false));
                            lits.push((c_which, false));
                            for i in 0..6 { lits.push((la_delta[i], ((t >> i) & 1) == 0)); }
                            and_dirty_safe(b, &lits, vb, dirty);
                        }
                    };
                    toggle_vb(b);
                    if j == 0 && !direct_sub {
                        for i in 0..delta { b.ccx(vb, ext[i], tmp[i]); }
                    } else {
                        ctrl_add_mod(b, vb, &tmp[j..delta], &ext[0..delta - j], direct_sub, &pool[2..]);
                    }
                    toggle_vb(b);
                    if has_eq && j + 1 < delta {
                        eq6_fast(b, la_delta, tj as usize, m_valid, &pool[1..], dirty);
                    }
                }
            }
            let t_end = ((delta - 1) as isize) + 33 - env as isize;
            ge6_fast(b, la_delta, t_end, m_valid, &pool[1..], dirty);
        }
        b.x(la_delta[5]);
    }

    if !direct_sub {
        sub_from_p_lo(b, tmp, pool, dirty);
    }
    ctrl_add_mod(b, c_which, la_delta, diff, true, pool);

    // ---- 2. FAST Recorded Chunked Hensel `div_2adic`: tmp = tmp * eff_d^{-1} mod 2^delta ----
    b.x(c_which);
    ctrl_add_mod(b, c_which, la_delta, diff, false, pool);
    b.x(c_which);
    let is_y_d = if early { None } else { Some((c_which, false)) };

    // Count leading classically-always-valid bits 1..=k_val_max of odd_d!
    let k_val_max = (1..delta).take_while(|&k| bit_always_valid(early, env, k)).count();

    if delta == 2 && d_inject.is_none() {
        xor_effective_bit_fast(b, early, env, 1, la_delta, w_x[1], is_y_d, Some(tmp[0]), tmp[1], pool, dirty);
    } else if pool.len() >= delta + 1 && d_inject.is_none() {
        // Full buffer + m_valid + >=1 scr (e.g. Δ=3 @ pool>=4): materialize ALL eff_d[1..delta] ONCE via fill_rec!
        let buf = &pool[0..delta - 1];
        let m_valid = pool[delta - 1];
        let scr = &pool[delta..];
        b.begin();
        record_fill_effective_slice(b, early, env, 1, la_delta, w_x, is_y_d, buf, m_valid, scr, dirty);
        let fill_rec = b.end();
        b.play(&fill_rec, false);
        for bit in 0..delta - 1 {
            ctrl_add_mod(b, tmp[bit], &tmp[bit + 1..delta], &buf[0..delta - 1 - bit], true, scr);
        }
        b.play(&fill_rec, true);
    } else if pool.len() >= 4 && d_inject.is_none() {
        // OPTIMAL RECORDED CHUNKED HENSEL `div_2adic`:
        // Reserve `m_valid` (1 Q) + `scr` (`>=1` Q at pool=4, `>=2` Q at pool>=5) so `c`:
        //   pool=4 -> c=2 (scr=1), pool=5 -> c=2 (scr=2), pool=6 -> c=3 (scr=2), pool=7 -> c=4 (scr=2)!
        let scr_reserve = if pool.len() >= 5 { 3 } else { 2 }; // m_valid + scr
        let c = (pool.len() - scr_reserve).min(delta - 1);
        let buf = &pool[0..c];
        let m_valid = pool[c];
        let scr = &pool[c + 1..]; // len >= 1 (len >= 2 for pool >= 5!)

        let mut b0 = 0usize;
        while b0 < delta - 1 {
            let rem_bits = delta - 1 - b0;
            // Fast-path 1: if ALL remaining bits 1..=rem_bits are classically valid, finish ALL remaining bits
            // with full-pool bulk `ctrl_add_mod` (ZERO masking overhead!)!
            if rem_bits <= k_val_max {
                for bit in b0..delta - 1 {
                    ctrl_add_mod(b, tmp[bit], &tmp[bit + 1..delta], &w_x[1..delta - bit], true, pool);
                }
                break;
            }
            // Fast-path 2: if k_val_max > c, use direct raw w_x[1..=k_val_max] for Chunk 0 -> resolves `k_val_max + 1`
            // quotient bits at ZERO masking cost!!
            let c0_step = c.max(k_val_max).min(rem_bits);
            let b_hi = (b0 + c0_step + 1).min(delta - 1);

            if k_val_max >= c0_step {
                // Chunk 0 is 100% classically valid — NO buffer copy needed at all!
                for bit in b0..b_hi {
                    let k_need = (delta - 1 - bit).min(c0_step);
                    ctrl_sub_ext_clean(b, tmp[bit], &tmp[bit + 1..delta], &w_x[1..1 + k_need], pool, dirty);
                }
            } else {
                // Chunk 0 needs masking on k = 1..=c0_step
                let c0_len = c.min(rem_bits);
                b.begin();
                record_fill_effective_slice(b, early, env, 1, la_delta, w_x, is_y_d, &buf[..c0_len], m_valid, scr, dirty);
                let fill_rec = b.end();
                b.play(&fill_rec, false);
                for bit in b0..b_hi {
                    let k_need = (delta - 1 - bit).min(c0_len);
                    ctrl_sub_ext_clean(b, tmp[bit], &tmp[bit + 1..delta], &buf[..k_need], scr, dirty);
                }
                b.play(&fill_rec, true);
            }

            // Higher chunks: k_lo = c0_step + 1 ..= rem_bits
            let mut k_lo = c0_step + 1;
            while k_lo <= rem_bits {
                let c_len = c.min(rem_bits - k_lo + 1);
                if c_len == 1 && b0 + k_lo == delta - 1 {
                    // Single top-bit residual: tmp[delta-1] ^= tmp[b0] & eff_d[k_lo] directly!
                    xor_effective_bit_fast(b, early, env, k_lo, la_delta, w_x[k_lo], is_y_d, Some(tmp[b0]), tmp[delta - 1], pool, dirty);
                } else if (k_lo..k_lo + c_len).all(|k| bit_always_valid(early, env, k)) {
                    for bit in b0..b_hi {
                        if bit + k_lo >= delta { break; }
                        let w_rem = delta - (bit + k_lo);
                        let k_need = w_rem.min(c_len);
                        ctrl_sub_ext_clean(b, tmp[bit], &tmp[bit + k_lo..delta], &w_x[k_lo..k_lo + k_need], pool, dirty);
                    }
                } else {
                    b.begin();
                    record_fill_effective_slice(b, early, env, k_lo, la_delta, w_x, is_y_d, &buf[..c_len], m_valid, scr, dirty);
                    let fill_rec = b.end();
                    b.play(&fill_rec, false);
                    for bit in b0..b_hi {
                        if bit + k_lo >= delta { break; }
                        let w_rem = delta - (bit + k_lo);
                        let k_need = w_rem.min(c_len);
                        ctrl_sub_ext_clean(b, tmp[bit], &tmp[bit + k_lo..delta], &buf[..k_need], scr, dirty);
                    }
                    b.play(&fill_rec, true);
                }
                k_lo += c_len;
            }
            b0 = b_hi;
        }
    } else {
        // Tight-cap `pool = 2..3` (Carried-fs Inv materialize @ 790 Q):
        // Uses `ctrl_inc_dirty_ttk` (`4*(w-1)` T instead of `O(w^2)` `and_dirty`!) + `bit_always_valid` fast-path!
        let m_valid = pool[0];
        let vb = pool[1];
        b.x(la_delta[5]);
        for bit in 0..delta - 1 {
            let k_max = delta - 1 - bit;
            if (1..=k_max).all(|k| bit_always_valid(early, env, k)) {
                b.x(la_delta[5]);
                ctrl_add_mod(b, tmp[bit], &tmp[bit + 1..delta], &w_x[1..1 + k_max], true, pool);
                b.x(la_delta[5]);
                continue;
            }
            let k_first = (1..=k_max).find(|&k| !bit_always_valid(early, env, k)).unwrap_or(k_max + 1);
            if k_first > 1 {
                b.x(la_delta[5]);
                ctrl_sub_ext_clean(b, tmp[bit], &tmp[bit + 1..delta], &w_x[1..k_first], pool, dirty);
                b.x(la_delta[5]);
            }
            if early {
                let t1 = 289isize - env as isize - k_first as isize;
                b.x(m_valid);
                ge6_fast(b, la_delta, t1, m_valid, &pool[1..], dirty);
                for k in k_first..=k_max {
                    if k > k_first {
                        let eq_t = 289isize - env as isize - k as isize;
                        if (0..64).contains(&eq_t) {
                            eq6_fast(b, la_delta, eq_t as usize, m_valid, &pool[1..], dirty);
                        }
                    }
                    let w = delta - bit - k;
                    if w == 1 {
                        and_dirty(b, &[(tmp[bit], false), (m_valid, false), (w_x[k], false)], tmp[delta - 1], dirty);
                    } else {
                        and_dirty(b, &[(tmp[bit], false), (m_valid, false), (w_x[k], false)], vb, dirty);
                        for &q in &tmp[bit + k..delta] { b.x(q); }
                        if w >= 4 {
                            ctrl_inc_dirty_ttk(b, vb, &tmp[bit + k..delta], dirty);
                        } else {
                            for i in (1..w).rev() {
                                let mut lits = Vec::with_capacity(i + 1);
                                lits.push((vb, false));
                                for &q in &tmp[bit + k..bit + k + i] { lits.push((q, false)); }
                                and_dirty(b, &lits, tmp[bit + k + i], dirty);
                            }
                            b.cx(vb, tmp[bit + k]);
                        }
                        for &q in &tmp[bit + k..delta] { b.x(q); }
                        and_dirty(b, &[(tmp[bit], false), (m_valid, false), (w_x[k], false)], vb, dirty);
                    }
                }
                let t_end = 289isize - env as isize - k_max as isize;
                ge6_fast(b, la_delta, t_end, m_valid, &pool[1..], dirty);
                b.x(m_valid);
            } else {
                let t1 = (k_first as isize) + 33 - env as isize;
                ge6_fast(b, la_delta, t1, m_valid, &pool[1..], dirty);
                for k in k_first..=k_max {
                    let tk = (k as isize) + 33 - env as isize;
                    let has_eq = (0..64).contains(&tk);
                    let td = (k as isize) + 32 - env as isize;
                    let has_d_inj = d_inject.is_some() && (0..64).contains(&td);
                    let w = delta - bit - k;
                    let apply_vb = |b: &mut B, tgt: QubitId| {
                        and_dirty(b, &[(tmp[bit], false), (m_valid, false), (w_x[k], false)], tgt, dirty);
                        if has_eq {
                            let t = tk as usize;
                            let mut lits = Vec::with_capacity(9);
                            lits.push((tmp[bit], false));
                            lits.push((c_which, false));
                            lits.push((w_x[k], true));
                            for i in 0..6 { lits.push((la_delta[i], ((t >> i) & 1) == 0)); }
                            and_dirty_safe(b, &lits, tgt, dirty);
                        }
                        if has_d_inj {
                            let dq = d_inject.unwrap();
                            let t = td as usize;
                            let mut lits = Vec::with_capacity(9);
                            lits.push((tmp[bit], false));
                            lits.push((dq, false));
                            lits.push((c_which, true));
                            for i in 0..6 { lits.push((la_delta[i], ((t >> i) & 1) == 0)); }
                            and_dirty_safe(b, &lits, tgt, dirty);
                        }
                    };
                    if w == 1 {
                        apply_vb(b, tmp[delta - 1]);
                    } else {
                        apply_vb(b, vb);
                        for &q in &tmp[bit + k..delta] { b.x(q); }
                        if w >= 4 {
                            ctrl_inc_dirty_ttk(b, vb, &tmp[bit + k..delta], dirty);
                        } else {
                            for i in (1..w).rev() {
                                let mut lits = Vec::with_capacity(i + 1);
                                lits.push((vb, false));
                                for &q in &tmp[bit + k..bit + k + i] { lits.push((q, false)); }
                                and_dirty(b, &lits, tmp[bit + k + i], dirty);
                            }
                            b.cx(vb, tmp[bit + k]);
                        }
                        for &q in &tmp[bit + k..delta] { b.x(q); }
                        apply_vb(b, vb);
                    }
                    if has_eq && k < k_max {
                        eq6_fast(b, la_delta, tk as usize, m_valid, &pool[1..], dirty);
                    }
                }
                let t_end = (k_max as isize) + 33 - env as isize;
                ge6_fast(b, la_delta, t_end, m_valid, &pool[1..], dirty);
            }
        }
        b.x(la_delta[5]);
    }

    b.x(c_which);
    ctrl_add_mod(b, c_which, la_delta, diff, true, pool);
    b.x(c_which);
}

/// Toggle `c_which` by canonical ownership bit (`plain` or `DELTA-SPEC.md` §1.2 `par`-symmetric!):
/// - Plain (`par = None`): Early `!t_B[0]`; Late `B[0]` (incl. virtual `1` when `LB == 1`).
/// - `par`-symmetric (`par = Some(par_q)`):
///   - Early: `(!t_B[0]) | (t_A[0] & par) = (!t_B[0]) ^ (t_B[0] & t_A[0] & par)` (`+2 T` w/ clean, `+4 T` dirty).
///   - Late:  `(!A[0]) | (B[0] & par) = (!A[0]) ^ (A[0] & B[0] & par)` (`+2 T` w/ clean, `+4 T` dirty;
///     note at `DONE` `A=0, B=1`, `!A[0] = 1` and `A[0]=0`, so `c_which === 1` regardless of `par`!!).
pub(crate) fn toggle_canonical_c_which(
    b: &mut B,
    early: bool,
    env: u16,
    la_delta: &[QubitId], // currently holds LB_delta!
    diff: &[QubitId],
    w_x0: QubitId,
    w_y0: QubitId,
    c_which: QubitId,
    par_sym: Option<QubitId>,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    if let Some(par_q) = par_sym {
        if early {
            // (!t_B[0]) ^ (t_B[0] & t_A[0] & par) — both t_B[0] and t_A[0] ALWAYS in bounds!
            b.x(c_which);
            b.cx(w_x0, c_which);
            if !pool.is_empty() {
                b.and_c(w_x0, w_y0, pool[0]);
                b.ccx(pool[0], par_q, c_which);
                b.and_u(w_x0, w_y0, pool[0]);
            } else {
                and_dirty(b, &[(w_x0, false), (w_y0, false), (par_q, false)], c_which, dirty);
            }
        } else {
            // Late: (!A[0]) ^ (A[0] & B[0] & par).
            // Note: when env >= 34, BOTH LA >= 2 and LB >= 2 always, so A[0]=w_x0, B[0]=w_y0!
            // When env <= 33: A[0] = [LA >= 1] & w_x0, B[0] = ([LB >= 2] & w_y0) ^ [LB == 1].
            if env >= 34 {
                b.x(c_which);
                b.cx(w_x0, c_which);
                if !pool.is_empty() {
                    b.and_c(w_x0, w_y0, pool[0]);
                    b.ccx(pool[0], par_q, c_which);
                    b.and_u(w_x0, w_y0, pool[0]);
                } else {
                    and_dirty(b, &[(w_x0, false), (w_y0, false), (par_q, false)], c_which, dirty);
                }
            } else {
                if pool.len() < 2 {
                    super::bezout_edge_lowpool::toggle_canonical_c_which_lowpool(
                        b, false, env, la_delta, diff, w_x0, w_y0, c_which, Some(par_q), pool, dirty,
                    );
                    return;
                }
                // Edge Late (env <= 33): use pool[0] = eff_a0, pool[1] = eff_b0, recorded for 0-T and_u!
                assert!(pool.len() >= 2);
                let ea0 = pool[0];
                let eb0 = pool[1];
                let rest = &pool[2..];
                let mut avail_eb: Vec<QubitId> = Vec::with_capacity(rest.len() + 1);
                avail_eb.extend_from_slice(rest);
                avail_eb.push(ea0); // ea0 is still |0> while computing eb0!
                b.begin();
                b.cx(w_y0, eb0);
                {
                    let target = (33 - env) as usize;
                    b.x(la_delta[5]);
                    with_eq6_fast(b, la_delta, target, &avail_eb, dirty, |b, eq_b, _| {
                        b.x(w_y0);
                        b.ccx(eq_b, w_y0, eb0);
                        b.x(w_y0);
                    });
                    b.x(la_delta[5]);
                }
                add_mod(b, la_delta, diff, false, rest);
                b.cx(w_x0, ea0);
                if env <= 32 {
                    let target = (32 - env) as usize;
                    b.x(la_delta[5]);
                    if !rest.is_empty() {
                        with_eq6_fast(b, la_delta, target, rest, dirty, |b, eq_a, _| {
                            b.ccx(eq_a, w_x0, ea0);
                        });
                    } else {
                        let mut lits = Vec::with_capacity(7);
                        lits.push((w_x0, false));
                        for i in 0..6 { lits.push((la_delta[i], ((target >> i) & 1) == 0)); }
                        and_dirty(b, &lits, ea0, dirty);
                    }
                    b.x(la_delta[5]);
                }
                let prep_rec = b.end();
                b.play(&prep_rec, false);
                // Toggle c_which ^= (!ea0) ^ (ea0 & eb0 & par_q)
                b.x(c_which);
                b.cx(ea0, c_which);
                if !rest.is_empty() {
                    b.and_c(ea0, eb0, rest[0]);
                    b.ccx(rest[0], par_q, c_which);
                    b.and_u(ea0, eb0, rest[0]);
                } else {
                    and_dirty(b, &[(ea0, false), (eb0, false), (par_q, false)], c_which, dirty);
                }
                b.play(&prep_rec, true);
            }
        }
        return;
    }

    // Plain canonical c_which (DESIGN-FOR-BUILD.md): Early !t_B[0], Late B[0]
    if early {
        b.x(c_which);
        b.cx(w_x0, c_which);
    } else {
        b.cx(w_y0, c_which);
        if env <= 33 {
            let target = (33 - env) as usize;
            b.x(la_delta[5]);
            if !pool.is_empty() {
                with_eq6_fast(b, la_delta, target, pool, dirty, |b, eq_b, _| {
                    b.x(w_y0);
                    b.ccx(eq_b, w_y0, c_which);
                    b.x(w_y0);
                });
            } else {
                let mut lits = Vec::with_capacity(7);
                lits.push((w_y0, true));
                for i in 0..6 { lits.push((la_delta[i], ((target >> i) & 1) == 0)); }
                and_dirty(b, &lits, c_which, dirty);
            }
            b.x(la_delta[5]);
        }
    }
}

// ============================================================================
// Public Stage-3 API: materialize, compress, switch_early_to_late, switch_late_to_early
// ============================================================================

/// Standard `INTERFACES.md` v1 / `DELTA-SPEC.md` §1.2 entry point (`par`-symmetric canonical `c_which`).
pub fn materialize(b: &mut B, w: &BzWires, par: QubitId) {
    materialize_ex(b, w, None, Some(par));
}

/// Standard `INTERFACES.md` v1 / `DELTA-SPEC.md` §1.2 entry point (`par`-symmetric canonical `c_which`).
pub fn compress(b: &mut B, w: &BzWires, par: QubitId) {
    compress_ex(b, w, None, Some(par));
}

/// Extended entry point supporting slot-aware deterministic Early bulk (`slot >= 2*Δ`) AND
/// `DELTA-SPEC.md` §1.2 `par`-symmetric canonical `c_which` (`par_sym = Some(par)`).
pub fn materialize_ex(b: &mut B, w: &BzWires, slot: Option<usize>, par_sym: Option<QubitId>) {
    materialize_ex_repay(b, w, slot, par_sym, None);
}

/// Extended `materialize_ex` with optional `repay_drop: Option<&[BitId]>` phase repayment for
/// `i.comp_hmr`: right after `bezout_kernel` reconstructs the dropped `d`-bit tail `D` into
/// `w.tmp[0..d]` (and right BEFORE `cswap_regs(c_which ^ late, w.ext, w.tmp)`), applies
/// `z_if(w.tmp[j], m_drop[j])` (`0 T`, `0 Q`) to cancel the `Hmr(tmp -> m_drop)` kickback
/// from the immediately preceding intra-regime `compress_hmr_ex`.
pub fn materialize_ex_repay(
    b: &mut B,
    w: &BzWires,
    slot: Option<usize>,
    par_sym: Option<QubitId>,
    repay_drop: Option<&[BitId]>,
) {
    w.validate();
    let d = w.delta();
    let bulk = w.is_bulk_at_slot(slot);
    let min_pool = 0; // `bezout_edge_lowpool` handles `pool.len() in {0, 1}`; `alloc_pool` takes `min(cap-live, want_pool)`.
    let want_pool = if bulk { (d.saturating_sub(1)).max(5) } else { 7 };
    let pool = w.alloc_pool(b, min_pool, want_pool);

    let (wx_slice, _) = core_funnel_slice(w.x_core, d, w.early, w.env);
    let (wy_slice, _) = core_funnel_slice(w.y_core, d, w.early, w.env);

    b.begin();
    toggle_funnel_shift_bits(b, w.la_delta, w.early);
    funnel_shift_down(b, &wx_slice, w.la_delta, d);
    toggle_funnel_shift_bits(b, w.la_delta, w.early);
    let fx_rec = b.end();
    b.play(&fx_rec, false);

    add_mod(b, w.la_delta, w.diff, true, &pool);

    b.begin();
    toggle_funnel_shift_bits(b, w.la_delta, w.early);
    funnel_shift_down(b, &wy_slice, w.la_delta, d);
    toggle_funnel_shift_bits(b, w.la_delta, w.early);
    let fy_rec = b.end();
    b.play(&fy_rec, false);

    let wxd = &wx_slice[..d];
    let wyd = &wy_slice[..d];

    cswap_regs(b, w.c_which, wxd, wyd);

    if bulk {
        bezout_kernel_bulk(b, w.ext, wyd, wxd, w.tmp, &pool, w.dirty);
    } else {
        bezout_kernel_edge(b, d, w.early, w.env, w.la_delta, w.diff, w.c_which, w.ext, wxd, wyd, w.tmp, &pool, w.dirty);
    }

    cswap_regs(b, w.c_which, wxd, wyd);

    if let Some(m_drop) = repay_drop {
        assert!(
            m_drop.len() == d || m_drop.len() == d - 1,
            "repay_drop length {} must be {} or {}",
            m_drop.len(), d, d - 1
        );
        let off = d - m_drop.len();
        for (j, &bit) in m_drop.iter().enumerate() {
            if bit != crate::circuit::NO_BIT {
                b.z_if(w.tmp[j + off], bit);
            }
        }
    }

    if !w.early {
        b.x(w.c_which);
    }
    cswap_regs(b, w.c_which, w.ext, w.tmp);
    if !w.early {
        b.x(w.c_which);
    }

    toggle_canonical_c_which(b, w.early, w.env, w.la_delta, w.diff, wxd[0], wyd[0], w.c_which, par_sym, &pool, w.dirty);

    b.play(&fy_rec, true);
    add_mod(b, w.la_delta, w.diff, false, &pool);
    b.play(&fx_rec, true);

    b.free_n(&pool);
}

/// Revision B PART S 1-line `c_which` in-place delta update (`cw_post -> cw_pre`, ZERO `i.comp_hmr` funnels!):
/// - Early: `c_which ^= a1 & [diff == 0] & wxd[0] & par` (`t_A_old[0] = t_A_new[0] ^ (a1 & [diff==0] & t_B[0])`)
/// - Late:  `c_which ^= a1 & [diff == 0] & eff_b0 & (!par)` (`A_old[0] = A_new[0] ^ (a1 & [diff==0] & B[0])`,
///          with `eff_b0 = wyd[0] ^ (!wyd[0] & [LB == 1])` when `env <= 33` using `la_delta` which holds `LB_delta`!)
fn toggle_delta_cw_part_s(
    b: &mut B,
    early: bool,
    env: u16,
    la_delta: &[QubitId], // currently holds LB_delta!
    diff: &[QubitId],
    w_x0: QubitId,
    w_y0: QubitId,
    a1: QubitId,
    par_q: QubitId,
    c_which: QubitId,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    // Common predicate `gate = a1 & [diff == 0] & (par if early else !par)`
    if early {
        let mut lits = Vec::with_capacity(9);
        lits.push((a1, false));
        lits.push((w_x0, false));
        lits.push((par_q, false));
        for i in 0..6 { lits.push((diff[i], true)); }
        super::t1a5_fwd_ival::mc_xor_hybrid(b, &lits, c_which, pool, dirty);
    } else if env >= 34 {
        let mut lits = Vec::with_capacity(9);
        lits.push((a1, false));
        lits.push((w_y0, false));
        lits.push((par_q, true));
        for i in 0..6 { lits.push((diff[i], true)); }
        super::t1a5_fwd_ival::mc_xor_hybrid(b, &lits, c_which, pool, dirty);
    } else {
        // Late edge (env <= 33): eff_b0 = w_y0 ^ (!w_y0 & [LB == 1]), where LB == 1 <=> (la_delta^32) == (33 - env).
        assert!(!pool.is_empty(), "toggle_delta_cw_part_s Late edge needs pool >= 1");
        let gate = pool[0];
        let rest = &pool[1..];
        let mut g_lits = Vec::with_capacity(8);
        g_lits.push((a1, false));
        g_lits.push((par_q, true));
        for i in 0..6 { g_lits.push((diff[i], true)); }
        super::t1a5_fwd_ival::mc_xor_hybrid(b, &g_lits, gate, rest, dirty);
        // Term 1: gate & w_y0
        b.ccx(gate, w_y0, c_which);
        // Term 2: gate & (!w_y0) & [LB == 1]
        let target = (33 - env) as usize;
        b.x(la_delta[5]);
        let mut e_lits = Vec::with_capacity(8);
        e_lits.push((gate, false));
        e_lits.push((w_y0, true));
        for i in 0..6 { e_lits.push((la_delta[i], ((target >> i) & 1) == 0)); }
        super::t1a5_fwd_ival::mc_xor_hybrid(b, &e_lits, c_which, rest, dirty);
        b.x(la_delta[5]);
        // Uncompute gate
        super::t1a5_fwd_ival::mc_xor_hybrid(b, &g_lits, gate, rest, dirty);
    }
}

/// Revision B PART S Stock-Order `i.mat_ex`:
/// - Runs stock Bézout on post-step state (ZERO `B2`, ZERO pre-step shift-add!).
/// - Repays BOTH `repay_drop1` AND optional `repay_drop2` (`0 T` Clifford `z_if`).
/// - If `keep_cw_pre == true`: updates `c_which` IN-PLACE from `cw_post` -> `cw_pre` via
///   `toggle_delta_cw_part_s` (`~6..12 T`, ZERO `i.comp_hmr` funnels!) and leaves `c_which` live!
/// - If `keep_cw_pre == false`: uncomputes `c_which` to `|0>` identically to `materialize_ex_repay`.
pub fn materialize_ex_repay_part_s(
    b: &mut B,
    w: &BzWires,
    slot: Option<usize>,
    par_q: QubitId,
    a1: Option<QubitId>,
    repay_drop1: Option<&[BitId]>,
    repay_drop2: Option<&[BitId]>,
    keep_cw_pre: bool,
) {
    w.validate();
    let d = w.delta();
    let bulk = w.is_bulk_at_slot(slot);
    let min_pool = 0; // `bezout_edge_lowpool` handles `pool.len() in {0, 1}`; `alloc_pool` takes `min(cap-live, want_pool)`.
    let want_pool = if bulk { (d.saturating_sub(1)).max(5) } else { 7 };
    let pool = w.alloc_pool(b, min_pool, want_pool);

    let (wx_slice, _) = core_funnel_slice(w.x_core, d, w.early, w.env);
    let (wy_slice, _) = core_funnel_slice(w.y_core, d, w.early, w.env);

    b.begin();
    toggle_funnel_shift_bits(b, w.la_delta, w.early);
    funnel_shift_down(b, &wx_slice, w.la_delta, d);
    toggle_funnel_shift_bits(b, w.la_delta, w.early);
    let fx_rec = b.end();
    b.play(&fx_rec, false);

    add_mod(b, w.la_delta, w.diff, true, &pool);

    b.begin();
    toggle_funnel_shift_bits(b, w.la_delta, w.early);
    funnel_shift_down(b, &wy_slice, w.la_delta, d);
    toggle_funnel_shift_bits(b, w.la_delta, w.early);
    let fy_rec = b.end();
    b.play(&fy_rec, false);

    let wxd = &wx_slice[..d];
    let wyd = &wy_slice[..d];

    cswap_regs(b, w.c_which, wxd, wyd);

    if bulk {
        bezout_kernel_bulk(b, w.ext, wyd, wxd, w.tmp, &pool, w.dirty);
    } else {
        bezout_kernel_edge_ex(b, d, w.early, w.env, w.la_delta, w.diff, w.c_which, w.ext, wxd, wyd, w.tmp, &pool, w.dirty, None);
    }

    cswap_regs(b, w.c_which, wxd, wyd);

    if let Some(m1) = repay_drop1 {
        assert!(m1.len() == d || m1.len() == d - 1, "repay_drop1 len {} != {} or {}", m1.len(), d, d - 1);
        let off = d - m1.len();
        for (j, &bit) in m1.iter().enumerate() {
            if bit != crate::circuit::NO_BIT {
                b.z_if(w.tmp[j + off], bit);
            }
        }
    }
    if let Some(m2) = repay_drop2 {
        assert!(m2.len() == d || m2.len() == d - 1, "repay_drop2 len {} != {} or {}", m2.len(), d, d - 1);
        let off = d - m2.len();
        for (j, &bit) in m2.iter().enumerate() {
            if bit != crate::circuit::NO_BIT {
                b.z_if(w.tmp[j + off], bit);
            }
        }
    }

    if !w.early {
        b.x(w.c_which);
    }
    cswap_regs(b, w.c_which, w.ext, w.tmp);
    if !w.early {
        b.x(w.c_which);
    }

    if keep_cw_pre {
        let a1_q = a1.expect("keep_cw_pre requires Some(a1)");
        toggle_delta_cw_part_s(b, w.early, w.env, w.la_delta, w.diff, wxd[0], wyd[0], a1_q, par_q, w.c_which, &pool, w.dirty);
    } else {
        toggle_canonical_c_which(b, w.early, w.env, w.la_delta, w.diff, wxd[0], wyd[0], w.c_which, Some(par_q), &pool, w.dirty);
    }

    b.play(&fy_rec, true);
    add_mod(b, w.la_delta, w.diff, false, &pool);
    b.play(&fx_rec, true);

    b.free_n(&pool);
}

/// Hybrid `784 Q` `i.mat_ex` with zero-funnel `Z1_sym` erasure of `w.tmp[0] -> |0>` before un-funneling!
///
/// Identical to `materialize_ex_repay_part_s(..., keep_cw_pre = false)` (supports `NO_BIT` in
/// `repay_drop1/repay_drop2` for `tmp[0]`-already-erased drops, uses `Engine B-TMP0` at `pool = 0`),
/// plus erases `w.tmp[0] -> |0>` via `z1_sym_core_0clean` while `wxd[0], wyd[0]` are already funneled
/// (`13 T` bulk, `0` extra funnels, `0` clean wires!). On exit, BOTH `w.c_which === |0>` AND
/// `w.tmp[0] === |0>` (caller frees both -> `784 -> 782 Q`, giving `1` clean wire `f` for `i.cof`!).
pub fn materialize_ex_repay_part_s_z1(
    b: &mut B,
    w: &BzWires,
    slot: Option<usize>,
    par_q: QubitId,
    repay_drop1: Option<&[BitId]>,
    repay_drop2: Option<&[BitId]>,
) {
    w.validate();
    let d = w.delta();
    let bulk = w.is_bulk_at_slot(slot);
    let min_pool = 0;
    let want_pool = if bulk { (d.saturating_sub(1)).max(5) } else { 7 };
    let pool = w.alloc_pool(b, min_pool, want_pool);

    let (wx_slice, _) = core_funnel_slice(w.x_core, d, w.early, w.env);
    let (wy_slice, _) = core_funnel_slice(w.y_core, d, w.early, w.env);

    b.begin();
    toggle_funnel_shift_bits(b, w.la_delta, w.early);
    funnel_shift_down(b, &wx_slice, w.la_delta, d);
    toggle_funnel_shift_bits(b, w.la_delta, w.early);
    let fx_rec = b.end();
    b.play(&fx_rec, false);

    add_mod(b, w.la_delta, w.diff, true, &pool);

    b.begin();
    toggle_funnel_shift_bits(b, w.la_delta, w.early);
    funnel_shift_down(b, &wy_slice, w.la_delta, d);
    toggle_funnel_shift_bits(b, w.la_delta, w.early);
    let fy_rec = b.end();
    b.play(&fy_rec, false);

    let wxd = &wx_slice[..d];
    let wyd = &wy_slice[..d];

    cswap_regs(b, w.c_which, wxd, wyd);

    if bulk {
        bezout_kernel_bulk(b, w.ext, wyd, wxd, w.tmp, &pool, w.dirty);
    } else {
        bezout_kernel_edge_ex(b, d, w.early, w.env, w.la_delta, w.diff, w.c_which, w.ext, wxd, wyd, w.tmp, &pool, w.dirty, None);
    }

    cswap_regs(b, w.c_which, wxd, wyd);

    if let Some(m1) = repay_drop1 {
        assert!(m1.len() == d || m1.len() == d - 1, "repay_drop1 len {} != {} or {}", m1.len(), d, d - 1);
        let off = d - m1.len();
        for (j, &bit) in m1.iter().enumerate() {
            if bit != crate::circuit::NO_BIT {
                b.z_if(w.tmp[j + off], bit);
            }
        }
    }
    if let Some(m2) = repay_drop2 {
        assert!(m2.len() == d || m2.len() == d - 1, "repay_drop2 len {} != {} or {}", m2.len(), d, d - 1);
        let off = d - m2.len();
        for (j, &bit) in m2.iter().enumerate() {
            if bit != crate::circuit::NO_BIT {
                b.z_if(w.tmp[j + off], bit);
            }
        }
    }

    // Only swap upper bits `1..d` into materialized order: bit 0 `(w.ext[0], w.tmp[0])` is ALREADY
    // in exact canonical `Z1_sym` compressed order, so `w.tmp[0]` erases directly via `1 ^ (u & v & w.ext[0])`!
    if !w.early {
        b.x(w.c_which);
    }
    cswap_regs(b, w.c_which, &w.ext[1..], &w.tmp[1..]);
    if !w.early {
        b.x(w.c_which);
    }

    super::z1_sym::z1_sym_erase_compressed_tmp0_0clean(
        b, w.early, w.env, w.la_delta, w.diff, wxd[0], wyd[0], w.tmp[0], w.ext[0], w.dirty,
    );

    toggle_canonical_c_which(b, w.early, w.env, w.la_delta, w.diff, wxd[0], wyd[0], w.c_which, Some(par_q), &pool, w.dirty);

    b.play(&fy_rec, true);
    add_mod(b, w.la_delta, w.diff, false, &pool);
    b.play(&fx_rec, true);

    b.free_n(&pool);
}

/// Hybrid `783 Q` shifted `i.mat_ex` with **no `tmp[0]` wire allocated** (`tmp_hi.len() == Δ - 1`)
/// and exact `Z2_sym` compressed `(ext[0..2], tmp_hi[0] === |0>)` exit!
///
/// ## Exact Contract
/// - On entry: `tmp_hi` (len `Δ - 1`) is `|0>^{Δ - 1}`, `c_which` holds `cw_post`, `ext[0..Δ]` is
///   compressed (so `ext[0..2]` is already in exact canonical `Z2_sym` order), `la_delta` holds `LA_delta`.
/// - Repays `repay_drop1/2[0]` (when `!= NO_BIT`, Bulk only!) right after `cswap(c_which, wxd, wyd)` via
///   native `0`-T per-op conditioned `Op::Neg { c_condition: bit }` + `Op::CZ { ext[0], wyd[0], c_condition: bit }`
///   (exact cancellation of `(-1)^{bit * (1 ^ (ext[0] & wyd[0]))}` with zero `sim.phase` residual!).
/// - Repays `repay_drop1/2[1]` (when `!= NO_BIT`) via `0`-T `b.z_if(tmp_hi[0], bit)` right before erasing `tmp_hi[0] -> |0>`.
/// - Repays `repay_drop1/2[2..Δ]` (when `!= NO_BIT`) via `0`-T `b.z_if(tmp_hi[j - 1], bit)`.
/// - Swaps ONLY `ext[2..Δ]` <-> `tmp_hi[1..Δ - 1]` by `c_which ^ !early` (leaving `ext[0..2]` in exact
///   canonical `Z2_sym` order!), uncomputes `c_which -> |0>` (borrowing already-clean `tmp_hi[0]` as `pool[0]`!),
///   and restores funnels and `la_delta == LA_delta`.
/// - On exit: BOTH `c_which === |0>` AND `tmp_hi[0] === |0>` (caller frees both -> `783 -> 781 Q`),
///   `tmp_hi[1..]` holds materialized `tmp[2..Δ]`, and `b.peak <= cap`.
#[allow(clippy::too_many_arguments)]
pub fn materialize_ex_repay_part_s_z2(
    b: &mut B,
    x_core: &[QubitId],
    y_core: &[QubitId],
    ext: &[QubitId],
    tmp_hi: &[QubitId],
    la_delta: &[QubitId],
    diff: &[QubitId],
    c_which: QubitId,
    dirty: &[QubitId],
    early: bool,
    env: u16,
    cap: u64,
    _slot: Option<usize>,
    par_q: QubitId,
    repay_drop1: Option<&[BitId]>,
    repay_drop2: Option<&[BitId]>,
) {
    let d = ext.len();
    assert!((2..=16).contains(&d), "materialize_ex_repay_part_s_z2: delta={d} must be in 2..=16");
    assert_eq!(tmp_hi.len(), d - 1, "materialize_ex_repay_part_s_z2: tmp_hi len must be delta - 1");
    assert_eq!(x_core.len(), 257 - d);
    assert_eq!(y_core.len(), 256 - d);
    assert_eq!(la_delta.len(), 6);
    assert_eq!(diff.len(), 6);
    assert!(
        dirty.len() >= (d + 2).max(10),
        "materialize_ex_repay_part_s_z2 needs >= max(10, delta+2) dirty wires"
    );

    let bulk = if early {
        env <= 226 - d as u16
    } else {
        env >= 33 + d as u16
    };
    let room = cap.saturating_sub(b.live) as usize;
    let want_pool = if bulk { (d.saturating_sub(1)).max(5) } else { 7 };
    let pool = b.alloc_n(room.min(want_pool));

    let (wx_slice, _) = core_funnel_slice(x_core, d, early, env);
    let (wy_slice, _) = core_funnel_slice(y_core, d, early, env);

    b.begin();
    toggle_funnel_shift_bits(b, la_delta, early);
    funnel_shift_down(b, &wx_slice, la_delta, d);
    toggle_funnel_shift_bits(b, la_delta, early);
    let fx_rec = b.end();
    b.play(&fx_rec, false);

    add_mod(b, la_delta, diff, true, &pool);

    b.begin();
    toggle_funnel_shift_bits(b, la_delta, early);
    funnel_shift_down(b, &wy_slice, la_delta, d);
    toggle_funnel_shift_bits(b, la_delta, early);
    let fy_rec = b.end();
    b.play(&fy_rec, false);

    let wxd = &wx_slice[..d];
    let wyd = &wy_slice[..d];

    cswap_regs(b, c_which, wxd, wyd);

    // Collect `repay_bit1` and repay `repay_drop1/2[0]` (when != NO_BIT, Bulk only!) while `wyd[0] === eff_v[0]`.
    let mut repay_bit1: Vec<BitId> = Vec::with_capacity(2);
    for m_opt in [repay_drop1, repay_drop2] {
        if let Some(m) = m_opt {
            assert!(
                m.len() <= d && m.len() >= d.saturating_sub(2),
                "repay_drop len {} must be in {}..={}",
                m.len(),
                d.saturating_sub(2),
                d
            );
            let off = d - m.len();
            if off == 0 && m[0] != crate::circuit::NO_BIT {
                assert!(
                    bulk,
                    "materialize_ex_repay_part_s_z2: repay_drop[0] != NO_BIT requires bulk slot (early={early}, env={env}, d={d})"
                );
                let bit = m[0];
                // Exact 0-T repayment of (-1)^{bit * (1 ^ (ext[0] & wyd[0]))} = (-1)^bit * (-1)^{bit * ext[0] * wyd[0]}!
                b.ops.push(crate::circuit::Op {
                    kind: crate::circuit::OperationType::Neg,
                    c_condition: bit,
                    ..crate::circuit::Op::empty()
                });
                b.ops.push(crate::circuit::Op {
                    kind: crate::circuit::OperationType::CZ,
                    q_control1: ext[0],
                    q_target: wyd[0],
                    c_condition: bit,
                    ..crate::circuit::Op::empty()
                });
            }
            if off <= 1 && m[1 - off] != crate::circuit::NO_BIT {
                repay_bit1.push(m[1 - off]);
            }
        }
    }

    if bulk {
        bezout_kernel_bulk_hi(b, ext, wyd, wxd, tmp_hi, &pool, dirty, &repay_bit1);
    } else {
        super::bezout_edge_lowpool::bezout_kernel_edge_lowpool_hi(
            b, d, early, env, la_delta, diff, c_which, ext, wxd, wyd, tmp_hi, &pool, dirty, None, &repay_bit1,
        );
    }

    cswap_regs(b, c_which, wxd, wyd);

    // Repay `repay_drop1/2[2..d]` on `tmp_hi[j - 1]` (which currently holds dropped `tmp[j]`).
    for m_opt in [repay_drop1, repay_drop2] {
        if let Some(m) = m_opt {
            let off = d - m.len();
            for j in 2..d {
                let bit = m[j - off];
                if bit != crate::circuit::NO_BIT {
                    b.z_if(tmp_hi[j - 1], bit);
                }
            }
        }
    }

    // Swap ONLY upper bits `2..d` (`ext[2..d]` <-> `tmp_hi[1..d-1]`):
    // `ext[0..2]` stays in exact canonical `Z2_sym` compressed order and `tmp_hi[0] === |0>`!
    if d > 2 {
        if !early {
            b.x(c_which);
        }
        cswap_regs(b, c_which, &ext[2..], &tmp_hi[1..]);
        if !early {
            b.x(c_which);
        }
    }

    // `tmp_hi[0]` is ALREADY `|0>` — borrow `[tmp_hi[0], pool...]` as clean pool (`>= 1` Q even at `783 Q`!)
    let mut eff_pool = Vec::with_capacity(1 + pool.len());
    eff_pool.push(tmp_hi[0]);
    eff_pool.extend_from_slice(&pool);

    toggle_canonical_c_which(
        b, early, env, la_delta, diff, wxd[0], wyd[0], c_which, Some(par_q), &eff_pool, dirty,
    );

    b.play(&fy_rec, true);
    add_mod(b, la_delta, diff, false, &eff_pool);
    b.play(&fx_rec, true);

    b.free_n(&pool);
}

/// Revision B Zero-Funnel `Hmr(tmp)` compression (`0` funnels, `0` clean Q, `d` Toffoli!):
/// Given `c_which` ALREADY holding the target canonical ownership bit (`cw_pre` in Inv / `cw_post` in Fwd),
/// swaps `(ext, tmp)` into compressed order and ghost-measures `tmp[0..d]` into `m_drop`.
pub fn compress_hmr_zero_funnel(
    b: &mut B,
    ext: &[QubitId],
    tmp: &[QubitId],
    c_which: QubitId,
    early: bool,
) -> Vec<BitId> {
    let d = tmp.len();
    assert_eq!(ext.len(), d);
    if !early {
        b.x(c_which);
    }
    cswap_regs(b, c_which, ext, tmp);
    if !early {
        b.x(c_which);
    }
    let m_drop = b.fresh_bits(d);
    for j in 0..d {
        b.hmr_to(tmp[j], m_drop[j]);
    }
    m_drop
}

/// Revision B Double-Tab conditional rematerialization (`0.5x` executed inside `push_condition(m_cs)`):
/// Reconstructs `tmp` from compressed `(ext, c_which = cw_pre)` and pre-step core registers (`A_old` / `t_A_old`),
/// injecting TRUE `d` (NEVER `X_core[0]`!) on Late edge slots (`!early && !bulk`), swaps `(ext, tmp)` into
/// materialized order (`ext = B/tB, tmp = A_old/tA_old`), and KEEPS `c_which = cw_pre` live!
pub fn remat_for_seam_phase_part_s(
    b: &mut B,
    w: &BzWires,
    slot: Option<usize>,
    d_inject: Option<QubitId>,
) {
    w.validate();
    let d = w.delta();
    let bulk = w.is_bulk_at_slot(slot);
    let min_pool = 0; // `bezout_edge_lowpool` handles `pool.len() in {0, 1}`; `alloc_pool` takes `min(cap-live, want_pool)`.
    let want_pool = if bulk { (d.saturating_sub(1)).max(5) } else { 7 };
    let pool = w.alloc_pool(b, min_pool, want_pool);

    let (wx_slice, _) = core_funnel_slice(w.x_core, d, w.early, w.env);
    let (wy_slice, _) = core_funnel_slice(w.y_core, d, w.early, w.env);

    b.begin();
    toggle_funnel_shift_bits(b, w.la_delta, w.early);
    funnel_shift_down(b, &wx_slice, w.la_delta, d);
    toggle_funnel_shift_bits(b, w.la_delta, w.early);
    let fx_rec = b.end();
    b.play(&fx_rec, false);

    add_mod(b, w.la_delta, w.diff, true, &pool);

    b.begin();
    toggle_funnel_shift_bits(b, w.la_delta, w.early);
    funnel_shift_down(b, &wy_slice, w.la_delta, d);
    toggle_funnel_shift_bits(b, w.la_delta, w.early);
    let fy_rec = b.end();
    b.play(&fy_rec, false);

    let wxd = &wx_slice[..d];
    let wyd = &wy_slice[..d];

    cswap_regs(b, w.c_which, wxd, wyd);

    if bulk {
        bezout_kernel_bulk(b, w.ext, wyd, wxd, w.tmp, &pool, w.dirty);
    } else {
        let dinj = if !w.early { d_inject } else { None };
        bezout_kernel_edge_ex(b, d, w.early, w.env, w.la_delta, w.diff, w.c_which, w.ext, wxd, wyd, w.tmp, &pool, w.dirty, dinj);
    }

    cswap_regs(b, w.c_which, wxd, wyd);

    if !w.early {
        b.x(w.c_which);
    }
    cswap_regs(b, w.c_which, w.ext, w.tmp);
    if !w.early {
        b.x(w.c_which);
    }

    b.play(&fy_rec, true);
    add_mod(b, w.la_delta, w.diff, false, &pool);
    b.play(&fx_rec, true);

    b.free_n(&pool);
}

/// Measurement-based inverse compression (`i.comp_hmr`, `0` extra Q, `0` added `λ`):
/// Replaces the Bézout kernel and `d`-wide funnels of `compress_ex` with `d = 1` parity funnels
/// (bringing only `wxd[0]` and `wyd[0]` to index `0` for `toggle_canonical_c_which`), swaps
/// `(w.ext, w.tmp)` into canonical compressed order, and releases `w.tmp[0..d]` via
/// `Hmr(w.tmp[j]) -> m_drop[j]` (`0 T`). The phase kickback `(-1)^{m_drop · D}` is repaid
/// inside the immediately following intra-regime `materialize_ex_repay(..., Some(&m_drop))`
/// at slot `s - 1` because `i.z0_end`, `i.z0_in`, `decode(s - 1)`, and `i.unrenorm(s - 1)`
/// preserve the dropped `d`-bit integer `D` identically (including `STALL`, `s_fin`, and `DONE`).
pub fn compress_hmr_ex(
    b: &mut B,
    w: &BzWires,
    par_sym: Option<QubitId>,
) -> Vec<BitId> {
    w.validate();
    let d = w.delta();
    let _edge_late_c = !w.early && w.env <= 33;
    let min_pool = 0; // `toggle_canonical_c_which_lowpool` handles `pool.len() <= 1`; `want_pool = 7` preserves >=785 Q behavior.
    let want_pool = 7; // add_mod(6b) uses up to 5; edge_late_c uses 2 + 5 = 7.
    let pool = w.alloc_pool(b, min_pool, want_pool);

    // Compute exact d-aligned funnel slices first (preserving Late lo_idx = (226 - d) - env),
    // then truncate to <= 64 lanes since d = 1 funnel_shift_down only accesses indices 0..64.
    let (wx_full, _) = core_funnel_slice(w.x_core, d, w.early, w.env);
    let (wy_full, _) = core_funnel_slice(w.y_core, d, w.early, w.env);
    let wx1 = &wx_full[..wx_full.len().min(64)];
    let wy1 = &wy_full[..wy_full.len().min(64)];

    b.begin();
    toggle_funnel_shift_bits(b, w.la_delta, w.early);
    funnel_shift_down(b, wx1, w.la_delta, 1);
    toggle_funnel_shift_bits(b, w.la_delta, w.early);
    let fx_rec = b.end();
    b.play(&fx_rec, false);

    add_mod(b, w.la_delta, w.diff, true, &pool);

    b.begin();
    toggle_funnel_shift_bits(b, w.la_delta, w.early);
    funnel_shift_down(b, wy1, w.la_delta, 1);
    toggle_funnel_shift_bits(b, w.la_delta, w.early);
    let fy_rec = b.end();
    b.play(&fy_rec, false);

    toggle_canonical_c_which(
        b,
        w.early,
        w.env,
        w.la_delta,
        w.diff,
        wx1[0],
        wy1[0],
        w.c_which,
        par_sym,
        &pool,
        w.dirty,
    );

    if !w.early {
        b.x(w.c_which);
    }
    cswap_regs(b, w.c_which, w.ext, w.tmp);
    if !w.early {
        b.x(w.c_which);
    }

    let m_drop = b.fresh_bits(d);
    for j in 0..d {
        b.hmr_to(w.tmp[j], m_drop[j]);
    }

    b.play(&fy_rec, true);
    add_mod(b, w.la_delta, w.diff, false, &pool);
    b.play(&fx_rec, true);

    b.free_n(&pool);
    m_drop
}

pub fn compress_ex(b: &mut B, w: &BzWires, slot: Option<usize>, par_sym: Option<QubitId>) {
    w.validate();
    let d = w.delta();
    let bulk = w.is_bulk_at_slot(slot);
    let min_pool = 0; // `bezout_edge_lowpool` handles `pool.len() in {0, 1}`; `alloc_pool` takes `min(cap-live, want_pool)`.
    let want_pool = if bulk { (d.saturating_sub(1)).max(5) } else { 7 };
    let pool = w.alloc_pool(b, min_pool, want_pool);

    let (wx_slice, _) = core_funnel_slice(w.x_core, d, w.early, w.env);
    let (wy_slice, _) = core_funnel_slice(w.y_core, d, w.early, w.env);

    b.begin();
    toggle_funnel_shift_bits(b, w.la_delta, w.early);
    funnel_shift_down(b, &wx_slice, w.la_delta, d);
    toggle_funnel_shift_bits(b, w.la_delta, w.early);
    let fx_rec = b.end();
    b.play(&fx_rec, false);

    add_mod(b, w.la_delta, w.diff, true, &pool);

    b.begin();
    toggle_funnel_shift_bits(b, w.la_delta, w.early);
    funnel_shift_down(b, &wy_slice, w.la_delta, d);
    toggle_funnel_shift_bits(b, w.la_delta, w.early);
    let fy_rec = b.end();
    b.play(&fy_rec, false);

    let wxd = &wx_slice[..d];
    let wyd = &wy_slice[..d];

    toggle_canonical_c_which(b, w.early, w.env, w.la_delta, w.diff, wxd[0], wyd[0], w.c_which, par_sym, &pool, w.dirty);

    if !w.early {
        b.x(w.c_which);
    }
    cswap_regs(b, w.c_which, w.ext, w.tmp);
    if !w.early {
        b.x(w.c_which);
    }

    cswap_regs(b, w.c_which, wxd, wyd);

    b.begin();
    if bulk {
        bezout_kernel_bulk(b, w.ext, wyd, wxd, w.tmp, &pool, w.dirty);
    } else {
        bezout_kernel_edge(b, d, w.early, w.env, w.la_delta, w.diff, w.c_which, w.ext, wxd, wyd, w.tmp, &pool, w.dirty);
    }
    let k_rec = b.end();
    b.play(&k_rec, true);

    cswap_regs(b, w.c_which, wxd, wyd);

    b.play(&fy_rec, true);
    add_mod(b, w.la_delta, w.diff, false, &pool);
    b.play(&fx_rec, true);

    b.free_n(&pool);
}

/// Standard `INTERFACES.md` v1 / `DELTA-SPEC.md` §1.2 entry point (`par`-symmetric canonical `c_which`).
pub fn switch_early_to_late(b: &mut B, w: &BzWires, par: QubitId) {
    switch_early_to_late_ex(b, w, Some(par));
}

/// Standard `INTERFACES.md` v1 / `DELTA-SPEC.md` §1.2 entry point (`par`-symmetric canonical `c_which`).
pub fn switch_late_to_early(b: &mut B, w: &BzWires, par: QubitId) {
    switch_late_to_early_ex(b, w, Some(par));
}

pub fn switch_early_to_late_ex(b: &mut B, w: &BzWires, par_sym: Option<QubitId>) {
    w.validate();
    let d = w.delta() as u16;
    assert!(w.env >= 33 + d && w.env <= 226 - d, "switch env={} must be bulk", w.env);
    let pool = w.alloc_pool(b, 0, (w.delta().saturating_sub(1)).max(5));
    b.begin();
    switch_early_to_late_body(b, w, par_sym, &pool);
    let rec = b.end();
    b.play(&rec, false);
    b.free_n(&pool);
}

pub fn switch_late_to_early_ex(b: &mut B, w: &BzWires, par_sym: Option<QubitId>) {
    w.validate();
    let d = w.delta() as u16;
    assert!(w.env >= 33 + d && w.env <= 226 - d, "switch env={} must be bulk", w.env);
    let pool = w.alloc_pool(b, 0, (w.delta().saturating_sub(1)).max(5));
    b.begin();
    switch_early_to_late_body(b, w, par_sym, &pool);
    let rec = b.end();
    b.play(&rec, true);
    b.free_n(&pool);
}

/// F2d-2 Zero-Bézout Early -> Late switch (`s_switch = 128`, `env = 119`) on ALREADY-MATERIALIZED
/// `782 Q` forward state (`tmp = A[0..d]`, `ext = B[0..d]` -> `tmp = t_A[0..d]`, `ext = t_B[0..d]`).
/// Zero Bézout kernels, zero `c_which`, `478 T`, `Peak = 787 Q <= 790 Q`!
pub fn switch_early_to_late_materialized(
    b: &mut B,
    x_core: &[QubitId],
    y_core: &[QubitId],
    la_delta: &[QubitId],
    diff: &[QubitId],
    tmp: &[QubitId],
    ext: &[QubitId],
    env: u16,
    cap: u64,
) {
    let d = ext.len();
    assert_eq!(tmp.len(), d);
    assert_eq!(x_core.len(), 257 - d);
    assert_eq!(y_core.len(), 256 - d);
    assert!(env >= 33 + d as u16 && env <= 226 - d as u16, "switch env={env} must be bulk");

    let pool_n = (cap.saturating_sub(b.live) as usize).min(5);
    let pool = b.alloc_n(pool_n);
    let (wx_slice, cx) = core_funnel_slice(x_core, d, true, env);
    let (wy_slice, cy) = core_funnel_slice(y_core, d, true, env);
    assert!(!cx && !cy);

    b.begin();
    toggle_funnel_shift_bits(b, la_delta, true);
    funnel_shift_down(b, &wx_slice, la_delta, d);
    toggle_funnel_shift_bits(b, la_delta, true);
    let fx_rec = b.end();
    b.play(&fx_rec, false);

    add_mod(b, la_delta, diff, true, &pool);

    b.begin();
    toggle_funnel_shift_bits(b, la_delta, true);
    funnel_shift_down(b, &wy_slice, la_delta, d);
    toggle_funnel_shift_bits(b, la_delta, true);
    let fy_rec = b.end();
    b.play(&fy_rec, false);

    let wxd = &wx_slice[..d];
    let wyd = &wy_slice[..d];

    // Exact 0-T swap core matching `switch_early_to_late_body`:
    //   Before: tmp[i] = A[i], ext[i] = B[i], wxd[i] = t_B[i], wyd[i] = t_A[i]
    //   After:  wxd[d-1-i] = A[i], wyd[d-1-i] = B[i], tmp[i] = t_A[i], ext[i] = t_B[i]
    for i in 0..d {
        b.swap(tmp[i], wxd[d - 1 - i]);
        b.swap(ext[i], wyd[d - 1 - i]);
    }
    for i in 0..(d / 2) {
        b.swap(tmp[i], tmp[d - 1 - i]);
        b.swap(ext[i], ext[d - 1 - i]);
    }
    for i in 0..d {
        b.swap(tmp[i], ext[i]);
    }

    b.play(&fy_rec, true);
    add_mod(b, la_delta, diff, false, &pool);
    b.play(&fx_rec, true);
    b.free_n(&pool);
}

/// Revision B Late -> Early switch at `s = 128` (`env = 119` bulk) repaying BOTH `m_drop1` AND `m_drop2`
/// from Late Double-Tab (`s = 128`) and returning `m_sw` from Early `compress_hmr_ex`!
pub fn switch_late_to_early_repay_2(
    b: &mut B,
    w: &BzWires,
    par_q: QubitId,
    repay_drop1: Option<&[BitId]>,
    repay_drop2: Option<&[BitId]>,
) -> Vec<BitId> {
    assert!(!w.early, "switch_late_to_early_repay_2 expects early == false on entry");
    let d = w.delta();
    assert!(w.env >= 33 + d as u16 && w.env <= 226 - d as u16, "switch env={} must be bulk", w.env);
    // 1. Late materialize repaying BOTH m_drop1 & m_drop2 -> c_which becomes |0>, ext=t_B_lo, tmp=t_A_lo
    materialize_ex_repay_part_s(b, w, None, par_q, None, repay_drop1, repay_drop2, false);
    // 2. Exact inverse of `switch_early_to_late_materialized` (0 Bézout, swaps Late <-> Early in-place!)
    {
        let pool_n = (w.cap.saturating_sub(b.live) as usize).min(5);
        let pool = b.alloc_n(pool_n);
        let (wx_slice, cx) = core_funnel_slice(w.x_core, d, true, w.env);
        let (wy_slice, cy) = core_funnel_slice(w.y_core, d, true, w.env);
        assert!(!cx && !cy);
        b.begin();
        toggle_funnel_shift_bits(b, w.la_delta, true);
        funnel_shift_down(b, &wx_slice, w.la_delta, d);
        toggle_funnel_shift_bits(b, w.la_delta, true);
        let fx_rec = b.end();
        b.play(&fx_rec, false);
        add_mod(b, w.la_delta, w.diff, true, &pool);
        b.begin();
        toggle_funnel_shift_bits(b, w.la_delta, true);
        funnel_shift_down(b, &wy_slice, w.la_delta, d);
        toggle_funnel_shift_bits(b, w.la_delta, true);
        let fy_rec = b.end();
        b.play(&fy_rec, false);
        let wxd = &wx_slice[..d];
        let wyd = &wy_slice[..d];
        // Reverse of lines 2169-2179:
        for i in 0..d {
            b.swap(w.tmp[i], w.ext[i]);
        }
        for i in 0..(d / 2) {
            b.swap(w.tmp[i], w.tmp[d - 1 - i]);
            b.swap(w.ext[i], w.ext[d - 1 - i]);
        }
        for i in 0..d {
            b.swap(w.tmp[i], wxd[d - 1 - i]);
            b.swap(w.ext[i], wyd[d - 1 - i]);
        }
        b.play(&fy_rec, true);
        add_mod(b, w.la_delta, w.diff, false, &pool);
        b.play(&fx_rec, true);
        b.free_n(&pool);
    }
    // 3. Early `compress_hmr_ex` -> sets `w.c_which = cw_early`, ghost-measures `tmp` -> returns `m_sw`!
    let bz_early = BzWires {
        x_core: w.x_core,
        y_core: w.y_core,
        ext: w.ext,
        tmp: w.tmp,
        la_delta: w.la_delta,
        diff: w.diff,
        c_which: w.c_which,
        dirty: w.dirty,
        early: true,
        env: w.env,
        cap: w.cap,
    };
    compress_hmr_ex(b, &bz_early, Some(par_q))
}

fn switch_early_to_late_body(b: &mut B, w: &BzWires, par_sym: Option<QubitId>, pool: &[QubitId]) {
    let d = w.delta();
    let (wx_slice, cx) = core_funnel_slice(w.x_core, d, true, w.env);
    let (wy_slice, cy) = core_funnel_slice(w.y_core, d, true, w.env);
    assert!(!cx && !cy);

    b.begin();
    toggle_funnel_shift_bits(b, w.la_delta, true);
    funnel_shift_down(b, &wx_slice, w.la_delta, d);
    toggle_funnel_shift_bits(b, w.la_delta, true);
    let fx_rec = b.end();
    b.play(&fx_rec, false);

    add_mod(b, w.la_delta, w.diff, true, pool);

    b.begin();
    toggle_funnel_shift_bits(b, w.la_delta, true);
    funnel_shift_down(b, &wy_slice, w.la_delta, d);
    toggle_funnel_shift_bits(b, w.la_delta, true);
    let fy_rec = b.end();
    b.play(&fy_rec, false);

    let wxd = &wx_slice[..d];
    let wyd = &wy_slice[..d];

    cswap_regs(b, w.c_which, wxd, wyd);
    bezout_kernel_bulk(b, w.ext, wyd, wxd, w.tmp, pool, w.dirty);
    cswap_regs(b, w.c_which, wxd, wyd);
    cswap_regs(b, w.c_which, w.ext, w.tmp);
    toggle_canonical_c_which(b, true, w.env, w.la_delta, w.diff, wxd[0], wyd[0], w.c_which, par_sym, pool, w.dirty);

    for i in 0..d {
        b.swap(w.tmp[i], wxd[d - 1 - i]);
        b.swap(w.ext[i], wyd[d - 1 - i]);
    }
    for i in 0..(d / 2) {
        b.swap(w.tmp[i], w.tmp[d - 1 - i]);
        b.swap(w.ext[i], w.ext[d - 1 - i]);
    }
    for i in 0..d {
        b.swap(w.tmp[i], w.ext[i]);
    }

    let a_lo: Vec<QubitId> = (0..d).map(|i| wxd[d - 1 - i]).collect();
    let b_lo: Vec<QubitId> = (0..d).map(|i| wyd[d - 1 - i]).collect();

    toggle_canonical_c_which(b, false, w.env, w.la_delta, w.diff, a_lo[0], b_lo[0], w.c_which, par_sym, pool, w.dirty);
    b.x(w.c_which);
    cswap_regs(b, w.c_which, w.ext, w.tmp);
    b.x(w.c_which);

    cswap_regs(b, w.c_which, &a_lo, &b_lo);
    b.begin();
    bezout_kernel_bulk(b, w.ext, &b_lo, &a_lo, w.tmp, pool, w.dirty);
    let k_late = b.end();
    b.play(&k_late, true);
    cswap_regs(b, w.c_which, &a_lo, &b_lo);

    b.play(&fy_rec, true);
    add_mod(b, w.la_delta, w.diff, false, pool);
    b.play(&fx_rec, true);
}

// ============================================================================
// W1 Layout-3 Seam (`4`-clean AND `0`-clean) + Exact `c_seam` Uncompute / MBU Erase!
// ============================================================================

/// Cyclic right-rotation `v_new[i] = v_old[(i + sh) mod d]` controlled by `sh_reg[0..ceil(log2(d))]`
/// (exact cycle decomposition, `0` ancillas!).
pub fn rot_delta_right(b: &mut B, v: &[QubitId], s: &[QubitId], inverse: bool) {
    let n = v.len();
    let ks: Vec<usize> = if inverse { (0..s.len()).rev().collect() } else { (0..s.len()).collect() };
    for k in ks {
        let step = (1usize << k) % n;
        if step == 0 { continue; }
        let mut visited = vec![false; n];
        for start in 0..n {
            if visited[start] { continue; }
            let mut cyc = Vec::new();
            let mut cur = start;
            while !visited[cur] {
                visited[cur] = true;
                cyc.push(cur);
                cur = (cur + step) % n;
            }
            if inverse {
                for idx in (0..cyc.len() - 1).rev() {
                    b.cswap(s[k], v[cyc[idx]], v[cyc[idx + 1]]);
                }
            } else {
                for idx in 0..cyc.len() - 1 {
                    b.cswap(s[k], v[cyc[idx]], v[cyc[idx + 1]]);
                }
            }
        }
    }
}

/// Cyclic left-rotation `v_new[i] = v_old[(i - sh) mod d]` (exact inverse of `rot_delta_right` when `d` is power of 2,
/// or uses `rot8` 13-CSWAP reflection when `d == 8`!).
pub fn rot_delta_left(b: &mut B, v: &[QubitId], s: &[QubitId], inverse: bool) {
    let n = v.len();
    if n == 8 {
        assert_eq!(s.len(), 3);
        let stages: [usize; 4] = if inverse { [3, 2, 1, 0] } else { [0, 1, 2, 3] };
        for stage in stages {
            let axis = [1isize, 0, -2, -6][stage];
            let ctrl = s[stage.min(2)];
            if stage == 1 || stage == 2 { b.cx(s[stage - 1], ctrl); }
            for i in 0..8isize {
                let j = (axis - i).rem_euclid(8);
                if i < j { b.cswap(ctrl, v[(7 - i) as usize], v[(7 - j) as usize]); }
            }
            if stage == 1 || stage == 2 { b.cx(s[stage - 1], ctrl); }
        }
        return;
    }
    let ks: Vec<usize> = if inverse { (0..s.len()).rev().collect() } else { (0..s.len()).collect() };
    for k in ks {
        let shift = (1usize << k) % n;
        if shift == 0 { continue; }
        if inverse {
            super::greedyfrog::crot_down(b, s[k], v, shift);
        } else {
            super::greedyfrog::crot_up(b, s[k], v, shift);
        }
    }
}

fn dyadic_prefixes(t: usize, nbits: usize) -> Vec<(usize, usize)> {
    let mut res = Vec::new();
    let mut lo = 0usize;
    for bit in (0..nbits).rev() {
        if ((t >> bit) & 1) == 1 {
            res.push((bit, lo));
            lo += 1 << bit;
        }
    }
    res
}

/// Exact W1 Layout-3 Seam (`4`-clean OR `0`-clean!) on `B` + stock `Simulator`!
///
/// Precondition:
/// - `c_which == |0>` (already uncomputed by `materialize`! Zero `c_which` CSWAPs inside seam!), OR
///   if `opt_c_which == Some(cw)`, runs `2*Δ` `c_which` CSWAPs matching W1's standalone Test 5!
/// - `tmp` holds `A[0..Δ)` (Early value) or `tA[0..Δ)` (Late cof); `ext` holds `B[0..Δ)` or `tB[0..Δ)`.
/// - `ring_slice` (`len = 63 + Δ` bulk, or clipped edge) aligns `W_buf[0..Δ]` via `funnel_shift_down(shift_reg)`.
/// - `sh_reg` (`5` bits: `diff[0..5]`, `0 <= sh <= 25`).
///
/// Modes:
/// - `is_sub == true`:  subtracts `ext` from `A[sh..sh+Δ)` when `a1 == 1`, XORing borrow-out into `c_seam`.
/// - `is_sub == false`: adds `ext` to `A[sh..sh+Δ)` when `a1 == 1`, XORing carry-out into `c_seam`.
/// - `write_target == false` (`compare_only` for `c_seam` uncompute / MBU erase!): leaves `tmp` and `ring_slice`
///   unchanged and only applies `c_seam ^= a1 & cout` (or Z-phase `(-1)^(a1 & cout)` when `phase_only == true`!).
/// - `use_4clean == true`: allocates **4 clean qubits** (`t_swap` + 3-bit `onehot` prefix of `sh_reg[0..5]`)
///   — fits `<= 790 Q` at EVERY seam instant in Option B (`784..785 + 4 = 788..789 Q`) AND Option A2 (`786 + 4 = 790 Q`)!
/// - `use_4clean == false`: allocates **0 clean qubits** (uses dyadic prefixes + `dirty`).
pub fn layout3_seam(
    b: &mut B,
    tmp: &[QubitId],
    ext: &[QubitId],
    ring_slice: &[QubitId],
    funnel_shift: &[QubitId], // 6b unsigned funnel shift
    sh_reg: &[QubitId],       // 5b shift diff[0..5]
    opt_c_which: Option<QubitId>,
    a1: QubitId,
    c_seam: QubitId,
    dirty: &[QubitId],
    is_sub: bool,
    write_target: bool,
    phase_only: bool,
    use_4clean: bool,
) {
    let d = tmp.len();
    assert_eq!(ext.len(), d);
    assert_eq!(funnel_shift.len(), 6);
    assert_eq!(sh_reg.len(), 5);

    // 1. Funnel W_buf = ring_slice[0..d] (0 ancillas!)
    b.begin();
    funnel_shift_down(b, ring_slice, funnel_shift, d);
    let f_rec = b.end();
    b.play(&f_rec, false);
    let w_buf = &ring_slice[..d];

    // 2. Optional c_which alignment (0 T when c_which is already uncomputed!)
    if let Some(cw) = opt_c_which {
        cswap_regs(b, cw, tmp, ext);
    }

    // 3. Cyclic right-rotate `tmp` by `sh_reg[0..n_rot]` (for d=8 uses 13-CSWAP reflection inverse!)
    let n_rot = (usize::BITS - (d - 1).leading_zeros()) as usize;
    if d == 8 {
        rot_delta_left(b, tmp, &sh_reg[..3], true);
    } else {
        rot_delta_right(b, tmp, &sh_reg[..n_rot], false);
    }

    // 4. Swap `tmp[i] <-> w_buf[i]` iff `sh < d - i`, then controlled TTK sub/add/cmp on (w_buf, ext), then un-swap!
    if use_4clean {
        // 4 clean qubits: `t_swap` (1 Q) + `pre[0..3]` (3 Q covering top 4 bits of 5-bit `sh_reg` -> 1 T/leaf!!)!
        // Note: `sh_reg` has 5 bits, and `d - 1 - i` runs `0, 1, ..., d - 1` (all < 16 -> top bit `sh_reg[4] == 0`!).
        // With `pre[0] = !sh4 & sh3`, `pre[1] = pre[0] & sh2`, `pre[2] = pre[1] & sh1`:
        //   EACH leaf `[sh == val]` is literally ONE `ccx(pre[2], sh0, t_swap)` = **1 T**!!
        let t_swap = b.alloc();
        let pre = b.alloc_n(3);
        let emit_leaf_toggle = |b: &mut B, val: usize, cur_hi: &mut Option<usize>| {
            let hi = val >> 1; // top 4 bits (0..15)
            // Update pre[0..3] to match `hi` (only changes on every 2nd step!)
            let rebuild_from = |b: &mut B, from: usize, h: usize, undo: bool| {
                let b4 = (h >> 3) & 1;
                let b3 = (h >> 2) & 1;
                let b2 = (h >> 1) & 1;
                let b1 = h & 1;
                let lits_arr = [(sh_reg[4], b4 == 0), (sh_reg[3], b3 == 0), (sh_reg[2], b2 == 0), (sh_reg[1], b1 == 0)];
                let range: Vec<usize> = if undo { (from..3).rev().collect() } else { (from..3).collect() };
                for lv in range {
                    if lv == 0 {
                        let (q0, n0) = lits_arr[0];
                        let (q1, n1) = lits_arr[1];
                        if n0 { b.x(q0); }
                        if n1 { b.x(q1); }
                        if undo { b.and_u(q0, q1, pre[0]); } else { b.and_c(q0, q1, pre[0]); }
                        if n1 { b.x(q1); }
                        if n0 { b.x(q0); }
                    } else {
                        let (q, n) = lits_arr[lv + 1];
                        if n { b.x(q); }
                        if undo { b.and_u(pre[lv - 1], q, pre[lv]); } else { b.and_c(pre[lv - 1], q, pre[lv]); }
                        if n { b.x(q); }
                    }
                }
            };
            match *cur_hi {
                None => {
                    rebuild_from(b, 0, hi, false);
                    *cur_hi = Some(hi);
                }
                Some(ch) if ch == hi => {}
                Some(ch) => {
                    let diff_h = ch ^ hi;
                    let top_chg = (usize::BITS - 1 - diff_h.leading_zeros()) as usize; // 0..3
                    if top_chg <= 1 {
                        // Only b1 (lv=2) or b2 (lv=1) changed: flip pre[first_lv] in 0 T!
                        let first_lv = 2 - top_chg;
                        rebuild_from(b, first_lv + 1, ch, true);
                        b.cx(pre[first_lv - 1], pre[first_lv]);
                        rebuild_from(b, first_lv + 1, hi, false);
                    } else if top_chg == 2 {
                        // b4 unchanged, b3 flipped: flip pre[0] in 0 T via CX(sh4_lit, pre[0])!
                        rebuild_from(b, 1, ch, true);
                        let b4_neg = ((ch >> 3) & 1) == 0;
                        if b4_neg { b.x(sh_reg[4]); }
                        b.cx(sh_reg[4], pre[0]);
                        if b4_neg { b.x(sh_reg[4]); }
                        rebuild_from(b, 1, hi, false);
                    } else {
                        // b4 changed: unbuild all 3 levels and rebuild
                        rebuild_from(b, 0, ch, true);
                        rebuild_from(b, 0, hi, false);
                    }
                    *cur_hi = Some(hi);
                }
            }
            let b0_neg = (val & 1) == 0;
            if b0_neg { b.x(sh_reg[0]); }
            b.ccx(pre[2], sh_reg[0], t_swap);
            if b0_neg { b.x(sh_reg[0]); }
        };

        let mut cur_hi = None;
        for i in (0..d).rev() {
            emit_leaf_toggle(b, d - 1 - i, &mut cur_hi);
            b.cswap(t_swap, tmp[i], w_buf[i]);
        }

        // Step 5: TTK sub/add/cmp (0 clean ancillas -> t_swap and pre stay live across Step 5!)
        if is_sub {
            for &q in w_buf { b.cx(a1, q); }
        }
        if write_target {
            ttk_ctrl_add_cout_0anc(b, a1, w_buf, ext, c_seam, dirty);
        } else {
            ttk_ctrl_cout_only(b, a1, w_buf, ext, c_seam, dirty, phase_only);
        }
        if is_sub {
            for &q in w_buf { b.cx(a1, q); }
        }

        // Reverse running thermometer swap!
        for i in 0..d {
            b.cswap(t_swap, tmp[i], w_buf[i]);
            emit_leaf_toggle(b, d - 1 - i, &mut cur_hi);
        }
        // Clear pre[0..3]
        if let Some(ch) = cur_hi {
            let b4 = (ch >> 3) & 1;
            let b3 = (ch >> 2) & 1;
            let b2 = (ch >> 1) & 1;
            let b1 = ch & 1;
            let lits_arr = [(sh_reg[4], b4 == 0), (sh_reg[3], b3 == 0), (sh_reg[2], b2 == 0), (sh_reg[1], b1 == 0)];
            for lv in (0..3).rev() {
                if lv == 0 {
                    let (q0, n0) = lits_arr[0];
                    let (q1, n1) = lits_arr[1];
                    if n0 { b.x(q0); }
                    if n1 { b.x(q1); }
                    b.and_u(q0, q1, pre[0]);
                    if n1 { b.x(q1); }
                    if n0 { b.x(q0); }
                } else {
                    let (q, n) = lits_arr[lv + 1];
                    if n { b.x(q); }
                    b.and_u(pre[lv - 1], q, pre[lv]);
                    if n { b.x(q); }
                }
            }
        }
        b.free_n(&pre);
        b.free(t_swap);
    } else {
        // 0-clean-ancilla dyadic prefix CSWAP (W1 adversarial 0c seam)
        let cswap_if_sh_lt = |b: &mut B, thresh: usize, u: QubitId, v: QubitId| {
            if thresh == 0 { return; }
            b.cx(v, u);
            for (low_free, pval) in dyadic_prefixes(thresh, 5) {
                let mut lits = Vec::with_capacity(6 - low_free);
                lits.push((u, false));
                for bit in low_free..5 {
                    lits.push((sh_reg[bit], ((pval >> bit) & 1) == 0));
                }
                and_dirty(b, &lits, v, dirty);
            }
            b.cx(v, u);
        };
        for i in 0..d {
            cswap_if_sh_lt(b, d - i, tmp[i], w_buf[i]);
        }
        if is_sub {
            for &q in w_buf { b.cx(a1, q); }
        }
        if write_target {
            ttk_ctrl_add_cout_0anc(b, a1, w_buf, ext, c_seam, dirty);
        } else {
            ttk_ctrl_cout_only(b, a1, w_buf, ext, c_seam, dirty, phase_only);
        }
        if is_sub {
            for &q in w_buf { b.cx(a1, q); }
        }
        for i in (0..d).rev() {
            cswap_if_sh_lt(b, d - i, tmp[i], w_buf[i]);
        }
    }

    // 6. Un-rotate `tmp`, optional un-mux `c_which`, un-funnel `ring_slice`
    if d == 8 {
        rot_delta_left(b, tmp, &sh_reg[..3], false);
    } else {
        rot_delta_right(b, tmp, &sh_reg[..n_rot], true);
    }
    if let Some(cw) = opt_c_which {
        cswap_regs(b, cw, tmp, ext);
    }
    b.play(&f_rec, true);
}

/// Measurement-based uncomputation (MBU) of `c_seam` at the end of an inverse ladder (`i.value` / `i.cof`):
/// Measures `c_seam` in X-basis into fresh `m_er` (`0 T`), then conditionally applies the phase-only
/// `layout3_seam(..., write_target=false, phase_only=true)` (`0.5x` expected T, `0` net phase garbage!).
///
/// Note on `is_sub_for_erase`:
/// - For `i.value` (restored `A_pre` by `add`): `c_seam === [A_pre < B]`, so pass `is_sub_for_erase = true`!
/// - For `i.cof` (restored `tA_pre` by `sub`): `c_seam === [tA_pre + tB >= 2^Δ]`, so pass `is_sub_for_erase = false`!
pub fn erase_c_seam_mbu(
    b: &mut B,
    tmp: &[QubitId],
    ext: &[QubitId],
    ring_slice: &[QubitId],
    funnel_shift: &[QubitId],
    sh_reg: &[QubitId],
    opt_c_which: Option<QubitId>,
    a1: QubitId,
    c_seam: QubitId,
    dirty: &[QubitId],
    is_sub_for_erase: bool,
    use_4clean: bool,
) {
    let m_er = b.fresh_bits(1)[0];
    b.hmr_to(c_seam, m_er);
    b.push_condition(m_er);
    layout3_seam(
        b,
        tmp,
        ext,
        ring_slice,
        funnel_shift,
        sh_reg,
        opt_c_which,
        a1,
        c_seam,
        dirty,
        is_sub_for_erase,
        false, // write_target = false (compare-only)
        true,  // phase_only = true (CCZ + CZ!)
        use_4clean,
    );
    b.pop_condition();
}

// ============================================================================
// Embedded sandbox-safe T1a-5 / S2 schedule tables (DESIGN-FOR-BUILD.md §7)
// ============================================================================

pub const T1A5_NSLOTS_267: usize = 267;
pub const T1A5_RCAP: usize = 5;
pub const T1A5_FIRST_Z0_SLOT_267: usize = 211;
pub const T1A5_FIRST_Z0_SLOT_254: usize = 197;

pub const T1A5_ENV_254: [u16; 254] = [
    256, 254, 252, 250, 249, 247, 246, 245, 244, 243, 242, 241, 240, 239, 238,
    236, 235, 234, 233, 232, 231, 230, 228, 227, 226, 225, 224, 223, 222, 221,
    219, 218, 217, 216, 215, 214, 213, 212, 211, 209, 208, 207, 206, 205, 204,
    202, 201, 200, 199, 198, 197, 196, 195, 194, 192, 191, 190, 189, 188, 187,
    186, 185, 184, 182, 181, 180, 179, 178, 177, 176, 175, 173, 172, 171, 170,
    168, 168, 166, 165, 164, 163, 162, 161, 160, 158, 157, 156, 155, 154, 153,
    152, 151, 150, 149, 148, 146, 145, 144, 143, 142, 141, 139, 138, 137, 136,
    135, 134, 133, 132, 131, 129, 128, 127, 126, 125, 123, 122, 121, 120, 119,
    118, 117, 116, 115, 114, 112, 111, 110, 109, 108, 106, 105, 104, 103, 102,
    101, 100,  99,  98,  96,  95,  94,  93,  92,  91,  89,  88,  87,  86,  85,
     84,  83,  82,  81,  80,  78,  77,  76,  75,  73,  72,  71,  70,  69,  68,
     67,  66,  65,  63,  62,  61,  60,  59,  58,  57,  56,  54,  53,  52,  51,
     50,  49,  48,  47,  46,  44,  43,  42,  41,  40,  39,  38,  37,  35,  34,
     33,  32,  30,  29,  28,  27,  26,  25,  24,  24,  23,  22,  21,  21,  20,
     20,  19,  18,  17,  17,  16,  16,  15,  15,  14,  14,  13,  13,  13,  12,
     12,  11,  11,  11,  10,  10,   9,   9,   9,   8,   8,   8,   8,   8,   8,
      7,   7,   6,   6,   6,   5,   5,   5,   3,   3,   3,   3,   2,   0,
];

pub const T1A5_ENV_267: [u16; 267] = [
    256, 254, 252, 251, 250, 249, 249, 247, 246, 245, 244, 244, 243, 241, 240,
    239, 238, 237, 236, 235, 234, 233, 232, 231, 229, 228, 227, 226, 225, 224,
    223, 222, 221, 220, 219, 218, 217, 215, 215, 214, 212, 211, 211, 209, 208,
    207, 206, 205, 204, 203, 202, 201, 200, 199, 198, 197, 195, 194, 193, 192,
    191, 190, 189, 188, 187, 186, 185, 184, 183, 181, 180, 179, 178, 177, 176,
    175, 174, 173, 172, 171, 170, 169, 168, 167, 165, 164, 163, 162, 161, 160,
    159, 158, 157, 156, 155, 154, 153, 151, 150, 150, 149, 147, 146, 145, 144,
    143, 142, 141, 140, 139, 138, 137, 136, 135, 134, 133, 132, 131, 129, 128,
    127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113,
    111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100,  99,  98,  97,
     95,  95,  93,  92,  91,  90,  89,  88,  87,  86,  85,  84,  82,  81,  80,
     79,  78,  77,  76,  75,  74,  73,  72,  71,  70,  69,  68,  67,  65,  64,
     63,  62,  61,  60,  59,  58,  57,  56,  55,  54,  53,  52,  51,  50,  49,
     48,  47,  45,  44,  43,  42,  41,  40,  39,  38,  37,  36,  35,  34,  33,
     32,  31,  29,  28,  27,  26,  25,  24,  23,  22,  21,  21,  20,  19,  19,
     18,  18,  17,  16,  16,  15,  15,  14,  14,  13,  13,  13,  12,  12,  11,
     11,  11,  10,  10,  10,  10,  10,   9,   9,   9,   8,   8,   8,   8,   8,
      8,   8,   7,   6,   6,   6,   5,   5,   4,   4,   2,   0,
];
