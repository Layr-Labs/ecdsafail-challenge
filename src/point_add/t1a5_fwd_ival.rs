//! T1a-5 Option B (`Δ = 10`, `Peak = 790 Q`) Phase-B forward ladders (`f.cof`, `f.value`)
//! and inverse value ladder (`i.value`), built on the `046cfc2d` builder (`super::builder::B`).
//!
//! ## Ring layout & conventions (`DELTA-SPEC.md` & `INTERFACES.md`)
//! Physical ring indices follow `046cfc2d`: lane `0` is the bottom, lane `W_X - 1` the top.
//! Under Option B (`Split-Low-Δ`, `Δ = 10`, marker-free, virtual `Y_core[W_X - 1] === 1`):
//! - `W_X = 257 - Δ` (`247` at `Δ = 10`), `W_Y = 256 - Δ` (`246` at `Δ = 10`).
//! - **Value lanes (`f.value` / `i.value`, LSB -> MSB ascending physical index):**
//!   - Early (`s < 128`): `A[Δ..LA-1]` in `X_core[257 - LA .. 247]`, `B[Δ..LB-2]` in
//!     `Y_core[257 - LB .. 246]` + virtual `Y_core[246] === 1`. `c_seam` (borrow-out from the
//!     Layout-3 low-`Δ` seam) enters at quantum lane `257 - LB`.
//!   - Late (`s >= 128`): `A[0..LA-1]` in `X_core[247 - LA .. 247]`, `B[0..LB-2]` in
//!     `Y_core[247 - LB .. 246]` + virtual `Y_core[246] === 1`. `c_seam = None` (`0` classically).
//!   - Because `B >= 1` (`LB >= 1`) on every active and `DONE` shot, physical lane `246`
//!     (virtual `Y_core[246] === 1`) is ALWAYS in the ordinary band (`f === 1`).
//!   - Carry-out of lane `246` (gated by `a1`) clears (`f.value`) / restores (`i.value`) `A`'s
//!     wrapped MSB at `X_core[0]` and extracts `d = a1 & carry_out` in `i.value`.
//! - **Cofactor lanes (`f.cof` / `i.cof`, bit-reversed, LSB -> MSB descending physical index):**
//!   - Early (`s < 128`): `t_B[u]` at `X_core[256 - LA_drot - u]`, `t_A[sh + u]` at
//!     `Y_core[256 - LA_drot - u]`, `c_seam = None`.
//!   - Late (`s >= 128`): `t_B[Δ + u]` at `X_core[246 - LA_drot - u]`, `t_A[Δ + sh + u]` at
//!     `Y_core[246 - LA_drot - u]`, `c_seam = Some(...)` entering at quantum lane `246 - LA_drot`.
//!   - Note: lanes before the cofactor LSB (`l < k`) hold non-zero `A/B` value bits, so `f.cof`
//!     and `i.cof` are **LSB-masked** (`f = [l >= k]`, masked `[0..M)` BEFORE ordinary `[M..L)`).
//! - **`I-4` 6-bit envelope-relative length codec:**
//!   - `la_delta` (6 Q) = `(LA_drot - ENV[s]) mod 64` (two's complement `[-32, +31]`).
//!   - `diff` (6 Q) = `(LA_drot - LB) mod 64`.
//!   - `f.value` / `i.value` transform `la_delta` in place via 0-ancilla 6-bit TTK subtraction
//!     `la_delta -= diff` (`9 T`) to obtain `LB_delta = (LB - ENV[s]) mod 64`, then restore
//!     `la_delta += diff` (`9 T`).
//!
//! ## Key exact gate-level optimizations verified here
//! 1. **Direct `c_seam` pass-through (ZERO `seam_inject` receipts!):** In rolled forward `f.value`
//!    (Early) and `f.cof` (Late), passing `c_seam` directly as the initial running carry `c`
//!    leaves `T, S` untouched and propagates `c_next = c_seam` whenever `f == 0` (`l < k`), while
//!    consuming and freeing `c_seam` at lane `0` (`+1` clean qubit in Forward!). In inverse
//!    `i.value` / `i.cof`, `c_link` holds `c_seam` for all `l < k` and `c_inv[l]` for all `l >= k`,
//!    so `z_if(c_link, rec)` (plus `z_if(a1, rec)` for `i.cof`) repays ALL masked receipts at
//!    **0 T Clifford** for both `l < k` and `l >= k`.
//! 2. **046cfc2d `5 T` (`2 T` up + `3 T` down) masked cell for arbitrary `c_seam in {0, 1}`:**
//!    In `i.value`, flipping `X` on `!a1` gives `c_inv[l] === c_fwd[l]` identically for both
//!    `a1 = 0` and `a1 = 1` and both `c_seam = 0` and `c_seam = 1`! For `l < k` (`f = 0`),
//!    `masked_up_cell` temporarily XORs `X[l], Y[l]` with `c_seam` and `masked_down_cell` restores
//!    them with `CX(c_link, X[l]); CX(c_link, Y[l])` at **0 extra T** (`5 T` cell vs Choice-D `8 T`!).
//! 3. **Idle clean-temp reuse inside `PrefixDec::toggle_leaf`:**
//!    - In Forward (`f.value`, `f.cof`), both `t_cell` and `c_next` are `|0>` during `toggle_leaf`
//!      (`2` clean temps -> `p_clean = 2` costs `3 T` leaf + `0.09 T` prefix = `~6.1 T/masked`,
//!      `0` dirty borrows; `p_clean = 3` costs `2 T` leaf + `0.22 T` prefix = `~5.2 T/masked`!).
//!    - In Inverse (`i.value`), `t_cell` is `|0>` during `toggle_leaf` (`1` clean temp ->
//!      `p_clean = 4` costs `1 T` leaf + `0.47 T` prefix; `p_clean = 3` costs `2 T` leaf + `0.22 T`
//!      prefix, **`0` dirty borrows**; `p_clean = 2` costs `5 T` leaf vs `8 T`!).
//! 4. **Zero-extra-Q idle-scratch ordinary carry pool (`ord_pool`):** During `i.value`'s ordinary
//!    band, `f`, `t_cell`, and `Dec` (`p_clean`) are all freed, giving `4..=5` free carry-pool
//!    qubits at `+0 Q` peak (`2 T/ord` instead of `3 T/ord`).
//!
//! ## Split with `t10j`
//! - `t10j` owns `src/point_add/t1a5_inv_cof.rs` (`i.cof` Early/Late + `i.dundo` + `d`/`a1` erase).
//! - `t10p` (this file) owns `f.cof`, `f.value`, and `i.value` (with `d` extraction).
//! - Shared receipt contract: `CofReceipts { pub masked: Vec<BitId>, pub ord: Vec<BitId> }`.

use super::arith::and_dirty;
use super::builder::B;
use crate::circuit::{BitId, QubitId};

/// Option B embedded 267-slot envelope (`DESIGN-FOR-BUILD.md` Sec 7.2, `RCAP = 5`, `s_switch = 128`).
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

/// Shared classical receipt contract between rolled forward `f.cof` (this module) and inverse
/// `i.cof` (`t1a5_inv_cof.rs`, `t10j`). Zero `seam_inject` bits are needed because `c_seam` is
/// passed directly as the initial running carry `c`.
#[derive(Clone, Debug)]
pub struct CofReceipts {
    /// Length `M`: `Hmr(c)` receipts for masked lanes `l = 0..M`.
    pub masked: Vec<BitId>,
    /// Length `L - M + 1`: `Hmr(c)` receipts for ordinary lanes `l = M..L` plus carry-out `c_L`.
    pub ord: Vec<BitId>,
}

/// Classical receipt contract between rolled forward `f.value` and inverse `i.value`.
#[derive(Clone, Debug)]
pub struct ValReceipts {
    /// Length `M`: `Hmr(c)` receipts for masked lanes `l = 0..M`.
    pub masked: Vec<BitId>,
    /// Length `L - M + 1`: `Hmr(c)` receipts for ordinary lanes `l = M..L` (including virtual-1
    /// top lane `L - 1`) plus borrow/carry-out `c_L`.
    pub ord: Vec<BitId>,
}

/// Slot specification for forward/inverse cofactor ladders (`f.cof` / `i.cof`).
#[derive(Clone, Copy, Debug)]
pub struct CofLadderSpec {
    /// Slot envelope `ENV[s]` (`la_delta = (LA_drot - env) mod 64`).
    pub env: u16,
    /// Minimum active `LA_drot` in the masked window (`>= delta + 1` Early, `>= 1` Late).
    pub lo: usize,
    /// Maximum active `LA_drot` in the masked window (`M = hi - lo + 1 <= 64`).
    pub hi: usize,
    /// `true` for Early (`s < 128`, `c_seam = None`); `false` for Late (`s >= 128`, `c_seam = Some`).
    pub early: bool,
    /// Split-Low-`delta` truncation width (`10` for Option B, `11` for Option B-safe / A2).
    pub delta: usize,
    /// Clean prefix qubits for unrooted 6-bit `PrefixDec` (`2` with `d` live, `3` with `d` ghosted).
    pub p_clean: usize,
    /// If `true` and `hi - lo + 1 < 64`, also toggle `f` at `LA_drot == hi + 1` after lane `M - 1`.
    pub allow_hi_plus_one: bool,
    /// If `true` (Late slots `s >= 211`, `env <= 32`), toggle `f` at `LA_drot == 0` (`DONE`)
    /// after the masked band so `f === 1` on both active and `DONE` shots before `X(f); free(f)`.
    pub handle_done: bool,
}

impl CofLadderSpec {
    pub fn w_x(&self) -> usize {
        257 - self.delta
    }
    pub fn w_y(&self) -> usize {
        256 - self.delta
    }
    pub fn masked_len(&self) -> usize {
        assert!(self.hi >= self.lo && self.hi - self.lo + 1 <= 64);
        self.hi - self.lo + 1
    }
    /// Highest physical ring lane touched (`l = 0`), corresponding to `LA_drot == lo`.
    pub fn phys_start(&self) -> usize {
        if self.early {
            assert!(self.lo >= self.delta + 1, "early lo {} too small for delta {}", self.lo, self.delta);
            256 - self.lo
        } else {
            assert!(self.lo >= 1, "late lo must be >= 1 so virtual Y[W_X-1] is never a cofactor lane");
            (self.w_x() - 1) - self.lo
        }
    }
    /// Total ladder length `L = phys_start + 1` (physical lanes `phys_start` down to `0`).
    pub fn total_len(&self) -> usize {
        self.phys_start() + 1
    }
    /// 6-bit `la_delta` key matching `LA_drot == la_val`.
    pub fn key_for_la(&self, la_val: usize) -> usize {
        (la_val as isize - self.env as isize).rem_euclid(64) as usize
    }
    /// 6-bit `la_delta` key at ladder lane `l` (`LA_drot == lo + l`).
    pub fn key_for_lane(&self, l: usize) -> usize {
        self.key_for_la(self.lo + l)
    }
}

/// Slot specification for forward/inverse value ladders (`f.value` / `i.value`).
#[derive(Clone, Copy, Debug)]
pub struct ValLadderSpec {
    /// Slot envelope `ENV[s]` (`lb_delta = (LB - env) mod 64`).
    pub env: u16,
    /// Minimum active `LB` in the masked window (`>= delta + 1` Early, `>= 1` Late).
    pub lo: usize,
    /// Maximum active `LB` in the masked window (`hi - lo + 1 <= 64`, `<= 256` Early, `<= W_X` Late).
    pub hi: usize,
    /// `true` for Early (`s < 128`, `c_seam = Some`); `false` for Late (`s >= 128`, `c_seam = None`).
    pub early: bool,
    /// Split-Low-`delta` truncation width (`10` for Option B, `11` for Option B-safe / A2).
    pub delta: usize,
    /// Clean prefix qubits for unrooted 6-bit `PrefixDec` in Forward (`f.value`) or Inverse up-pass (`i.value`).
    pub p_clean_up: usize,
    /// Clean prefix qubits for Inverse `i.value` down-pass (`p_clean_up - 1` when `d` stays live,
    /// or `p_clean_up` when `d` is recomputed in `i.dundo`). Ignored by `f.value`.
    pub p_clean_down: usize,
    /// Maximum clean carry-pool qubits to reuse during `i.value`'s ordinary band (`0` = strict 0 pool;
    /// e.g. `p_clean_up` or `p_clean_up + 1` = zero-extra-Q reuse of idle `f + t + dec` qubits).
    pub ord_pool_cap: usize,
}

impl ValLadderSpec {
    pub fn w_x(&self) -> usize {
        257 - self.delta
    }
    pub fn w_y(&self) -> usize {
        256 - self.delta
    }
    /// Lowest physical ring lane touched (`l = 0`), corresponding to `LB == hi`.
    pub fn phys_start(&self) -> usize {
        let p = if self.early {
            assert!(self.hi <= 256 && self.lo >= self.delta + 1);
            257 - self.hi
        } else {
            assert!(self.hi <= self.w_x() - 1 && self.lo >= 1);
            self.w_x() - self.hi
        };
        assert!(p >= 1, "phys_start must be >= 1 so X_core[0] stays reserved for wrapped MSB");
        p
    }
    /// Total ladder length `L = W_X - phys_start` (physical lanes `phys_start .. W_X`, where
    /// lane `L - 1` is physical `W_X - 1` with virtual `Y_core[W_X - 1] === 1`).
    pub fn total_len(&self) -> usize {
        self.w_x() - self.phys_start()
    }
    /// Number of masked lanes `M` strictly below the always-ordinary virtual-1 top lane `L - 1`.
    /// When `lo == 1` (Late only), `M = hi - 1 = L - 1` and a boundary toggle at `LB == 1` fires
    /// right before ordinary lane `L - 1` (`phys = W_X - 1`).
    pub fn masked_len(&self) -> usize {
        assert!(self.hi >= self.lo && self.hi - self.lo + 1 <= 64);
        let l_tot = self.total_len();
        (self.hi - self.lo + 1).min(l_tot - 1)
    }
    /// Whether `LB == 1` sits at the boundary `l == M == L - 1` (Late slots with `lo == 1`).
    pub fn has_top_boundary_toggle(&self) -> bool {
        !self.early && self.lo == 1
    }
    /// 6-bit `lb_delta` key matching `LB == lb_val`.
    pub fn key_for_lb(&self, lb_val: usize) -> usize {
        (lb_val as isize - self.env as isize).rem_euclid(64) as usize
    }
    /// 6-bit `lb_delta` key at ladder lane `l` (`LB == hi - l`).
    pub fn key_for_lane(&self, l: usize) -> usize {
        self.key_for_lb(self.hi - l)
    }
}

// =============================================================================
// 1. ZERO-ANCILLA 6-BIT IN-PLACE TTK ADD/SUB (FOR `LA_delta -= diff` / `+= diff`)
// =============================================================================

/// Exact 0-ancilla Takahashi (2010) in-place `m`-bit modular addition: `dst += src mod 2^m`.
/// Cost: `2m - 3` Toffolis for `m >= 2` (`9 T` for `m = 6`), `0` clean ancillas, `0` dirty ancillas.
pub fn ttk_add_inplace(b: &mut B, src: &[QubitId], dst: &[QubitId]) {
    let m = src.len();
    assert_eq!(dst.len(), m);
    if m == 0 {
        return;
    }
    if m == 1 {
        b.cx(src[0], dst[0]);
        return;
    }
    if m == 2 {
        b.ccx(dst[0], src[0], dst[1]);
        b.cx(src[1], dst[1]);
        b.cx(src[0], dst[0]);
        return;
    }
    for i in 1..m {
        b.cx(src[i], dst[i]);
    }
    for i in (2..m - 1).rev() {
        b.cx(src[i - 1], src[i]);
    }
    for i in 0..m - 2 {
        b.ccx(dst[i], src[i], src[i + 1]);
    }
    // Top bit `m - 1` carry `c_{m-1} = a_{m-2} ^ (dst[m-2] & src[m-2])` (1 CCX, no uncompute!).
    b.ccx(dst[m - 2], src[m - 2], dst[m - 1]);
    for i in (1..m - 1).rev() {
        b.cx(src[i], dst[i]);
        b.ccx(dst[i - 1], src[i - 1], src[i]);
    }
    for i in 1..m - 2 {
        b.cx(src[i], src[i + 1]);
    }
    b.cx(src[m - 2], dst[m - 1]);
    for i in 0..m - 1 {
        b.cx(src[i], dst[i]);
    }
}

/// Exact 0-ancilla Takahashi in-place `m`-bit modular subtraction: `dst -= src mod 2^m`.
/// Uses `dst - src = ~(~dst + src) mod 2^m`. Cost: `2m - 3` Toffolis (`9 T` for `m = 6`).
pub fn ttk_sub_inplace(b: &mut B, src: &[QubitId], dst: &[QubitId]) {
    for &q in dst {
        b.x(q);
    }
    ttk_add_inplace(b, src, dst);
    for &q in dst {
        b.x(q);
    }
}

// =============================================================================
// 2. UNROOTED 6-BIT INCREMENTAL PREFIX DECODER WITH CLEAN-TEMP REUSE
// =============================================================================

/// `target ^= AND(lits)` using clean `temps` (`and_c` / `and_u`, `1 T` each) as far as they go,
/// falling back to Barenco `and_dirty` only if `> 2` literals remain.
pub fn mc_xor_hybrid(
    b: &mut B,
    lits: &[(QubitId, bool)],
    target: QubitId,
    temps: &[QubitId],
    dirty: &[QubitId],
) {
    let n = lits.len();
    match n {
        0 => b.x(target),
        1 => {
            let (q, ng) = lits[0];
            if ng { b.x(q); }
            b.cx(q, target);
            if ng { b.x(q); }
        }
        2 => {
            let ((q0, n0), (q1, n1)) = (lits[0], lits[1]);
            if n0 { b.x(q0); }
            if n1 { b.x(q1); }
            b.ccx(q0, q1, target);
            if n1 { b.x(q1); }
            if n0 { b.x(q0); }
        }
        _ => {
            for &(q, ng) in lits {
                if ng { b.x(q); }
            }
            let mut acc = lits[0].0;
            let mut used: Vec<(QubitId, QubitId, QubitId)> = Vec::new();
            let mut i = 1usize;
            while n - i >= 2 && used.len() < temps.len() {
                let t = temps[used.len()];
                b.and_c(acc, lits[i].0, t);
                used.push((acc, lits[i].0, t));
                acc = t;
                i += 1;
            }
            let mut rem: Vec<(QubitId, bool)> = Vec::with_capacity(1 + (n - i));
            rem.push((acc, false));
            for &(q, _) in &lits[i..] {
                rem.push((q, false));
            }
            if rem.len() == 2 {
                b.ccx(rem[0].0, rem[1].0, target);
            } else {
                and_dirty(b, &rem, target, dirty);
            }
            for &(a, c, t) in used.iter().rev() {
                b.and_u(a, c, t);
            }
            for &(q, ng) in lits {
                if ng { b.x(q); }
            }
        }
    }
}

/// L3 (`mod 2^b` key-width reduction): smallest `b in 2..=5` (else `6`) such that for every
/// reachable runtime value `r in reach_lo..=reach_hi` (plus optional `extra_reach`, e.g. `0` for `DONE`)
/// and every queried value `q in query_lo..=query_hi` (plus optional `extra_query`),
/// `((r - env) mod 64) mod 2^b == ((q - env) mod 64) mod 2^b` iff `r == q`.
/// Strictly 0 added lambda (exact identity on all in-envelope & DONE states).
pub(crate) fn l3_key_bits(
    env: u16,
    reach_lo: usize,
    reach_hi: usize,
    extra_reach: Option<usize>,
    query_lo: usize,
    query_hi: usize,
    extra_query: Option<usize>,
) -> usize {
    let key = |v: usize| -> usize { (v as isize - env as isize).rem_euclid(64) as usize };
    'bits: for b in 2..=5usize {
        let mask = (1usize << b) - 1;
        let check_r = |r: usize| -> bool {
            let kr = key(r) & mask;
            for q in query_lo..=query_hi {
                if (kr == (key(q) & mask)) != (r == q) {
                    return false;
                }
            }
            if let Some(eq) = extra_query {
                if (kr == (key(eq) & mask)) != (r == eq) {
                    return false;
                }
            }
            true
        };
        for r in reach_lo..=reach_hi {
            if !check_r(r) {
                continue 'bits;
            }
        }
        if let Some(er) = extra_reach {
            if !check_r(er) {
                continue 'bits;
            }
        }
        return b;
    }
    6
}

/// Unrooted `b`-bit one-hot prefix decoder holding `p_clean` top prefix qubits `pre[0..h]`.
/// Uses the `046cfc2d::mask::Dec` 0-T CNOT flip whenever only a single non-MSB level flips,
/// plus caller-provided idle clean `temps` during `toggle_leaf`.
pub struct PrefixDec<'a> {
    v: &'a [QubitId],
    pre: Vec<QubitId>,
    cur: Option<usize>,
}

impl<'a> PrefixDec<'a> {
    pub fn alloc(b: &mut B, v: &'a [QubitId], p_clean: usize) -> Self {
        let h = p_clean.min(v.len().saturating_sub(1));
        let pre = b.alloc_n(h);
        Self { v, pre, cur: None }
    }

    fn n(&self) -> usize {
        self.v.len()
    }

    fn h(&self) -> usize {
        self.pre.len()
    }

    fn lit(&self, bit: usize, j: usize) -> (QubitId, bool) {
        (self.v[bit], ((j >> bit) & 1) == 0)
    }

    fn comp(&self, b: &mut B, lv: usize, j: usize, undo: bool) {
        let n = self.n();
        let (q1, n1) = if lv == 0 {
            self.lit(n - 1, j)
        } else {
            (self.pre[lv - 1], false)
        };
        let (q2, n2) = self.lit(n - 2 - lv, j);
        if n1 { b.x(q1); }
        if n2 { b.x(q2); }
        if undo {
            b.and_u(q1, q2, self.pre[lv]);
        } else {
            b.and_c(q1, q2, self.pre[lv]);
        }
        if n2 { b.x(q2); }
        if n1 { b.x(q1); }
    }

    fn goto(&mut self, b: &mut B, j: usize) {
        let n = self.n();
        let j = j & ((1usize << n) - 1);
        let h = self.h();
        if h == 0 {
            return;
        }
        let keep = match self.cur {
            None => 0,
            Some(c) => {
                let mut kp = 0;
                while kp < h && ((c ^ j) >> (n - 2 - kp)) == 0 {
                    kp += 1;
                }
                kp
            }
        };
        if let Some(c) = self.cur {
            if keep == h {
                return;
            }
            if ((c ^ j) >> (n - 1)) == 0 {
                // Fast 0-T CNOT flip at the first changed non-MSB bit (parent unchanged).
                for lv in (keep + 1..h).rev() {
                    self.comp(b, lv, c, true);
                }
                let (parent, neg) = if keep == 0 {
                    self.lit(n - 1, j)
                } else {
                    (self.pre[keep - 1], false)
                };
                if neg { b.x(parent); }
                b.cx(parent, self.pre[keep]);
                if neg { b.x(parent); }
                for lv in keep + 1..h {
                    self.comp(b, lv, j, false);
                }
                self.cur = Some(j);
                return;
            }
            for lv in (keep..h).rev() {
                self.comp(b, lv, c, true);
            }
        }
        for lv in keep..h {
            self.comp(b, lv, j, false);
        }
        self.cur = Some(j);
    }

    /// Return the literals whose AND equals `[v == j]` (after updating held prefixes to `j`).
    pub fn ctrls(&mut self, b: &mut B, j: usize) -> Vec<(QubitId, bool)> {
        let n = self.n();
        let j = j & ((1usize << n) - 1);
        let h = self.h();
        self.goto(b, j);
        let rem_bits = if h == 0 { n } else { n - 1 - h };
        let mut lits = Vec::with_capacity(rem_bits + usize::from(h > 0));
        if h > 0 {
            lits.push((self.pre[h - 1], false));
        }
        for bit in (0..rem_bits).rev() {
            lits.push(self.lit(bit, j));
        }
        lits
    }

    /// Toggle `target ^= [v == j]` using idle clean `temps` first and `dirty` only if needed.
    pub fn toggle_leaf(
        &mut self,
        b: &mut B,
        j: usize,
        target: QubitId,
        temps: &[QubitId],
        dirty: &[QubitId],
    ) {
        let lits = self.ctrls(b, j);
        mc_xor_hybrid(b, &lits, target, temps, dirty);
    }

    /// Uncompute held prefix qubits to `|0>` (`0 T` via `and_u`) and free them.
    pub fn free(mut self, b: &mut B) {
        if let Some(c) = self.cur {
            for lv in (0..self.h()).rev() {
                self.comp(b, lv, c, true);
            }
            self.cur = None;
        }
        b.free_n(&self.pre);
    }
}

// =============================================================================
// 3. FORWARD ROLLED COFACTOR LADDER (`f.cof`, EARLY & LATE, LSB-MASKED)
// =============================================================================

/// Exact 0-clean-ancilla Half-Barenco toggle helper (`2n - 3` CCX/key vs `4n - 8` Barenco:
/// `n=6: 9 T`, `n=5: 7 T`, `n=4: 5 T`, `n=3: 3 T`!).
/// When consecutive keys share upper `n - 1` bits (`key_b == key_a ^ 1`), defers uncomputing the
/// `n - 2` dirty prefix wires `dirty[0..n-2]` across the intervening lane body (caller's lane body
/// MUST use `&dirty[hb.reserved_dirty()..]`, leaving `k` and `dirty[0..n-2]` untouched!).
pub struct DirtyHalfBarenco<'a> {
    k: &'a [QubitId],
    held_hi: Option<usize>,
}

impl<'a> DirtyHalfBarenco<'a> {
    #[inline]
    pub fn new(k: &'a [QubitId]) -> Self {
        Self { k, held_hi: None }
    }

    #[inline]
    pub fn reserved_dirty(&self) -> usize {
        self.k.len().saturating_sub(2)
    }

    fn apply_half(&self, b: &mut B, key: usize, target: QubitId, d: &[QubitId]) {
        let n = self.k.len();
        debug_assert!(n >= 3 && d.len() >= n - 2);
        for bit in 0..n {
            if ((key >> bit) & 1) == 0 {
                b.x(self.k[bit]);
            }
        }
        b.ccx(d[n - 3], self.k[0], target);
        for j in (1..(n - 2)).rev() {
            b.ccx(d[j - 1], self.k[n - 2 - j], d[j]);
        }
        b.ccx(self.k[n - 1], self.k[n - 2], d[0]);
        for j in 1..(n - 2) {
            b.ccx(d[j - 1], self.k[n - 2 - j], d[j]);
        }
        b.ccx(d[n - 3], self.k[0], target);
        for bit in 0..n {
            if ((key >> bit) & 1) == 0 {
                b.x(self.k[bit]);
            }
        }
    }

    pub fn toggle(
        &mut self,
        b: &mut B,
        key: usize,
        next_key: Option<usize>,
        target: QubitId,
        dirty: &[QubitId],
    ) {
        let n = self.k.len();
        let mask = (1usize << n) - 1;
        let key = key & mask;
        if n < 3 {
            assert!(self.held_hi.is_none());
            let mut lits = Vec::with_capacity(n);
            for i in (0..n).rev() {
                lits.push((self.k[i], ((key >> i) & 1) == 0));
            }
            mc_xor_hybrid(b, &lits, target, &[], dirty);
            return;
        }
        let hi = key >> 1;
        if self.held_hi == Some(hi) {
            self.apply_half(b, key, target, dirty);
            self.held_hi = None;
        } else {
            assert!(
                self.held_hi.is_none(),
                "DirtyHalfBarenco unpaired held_hi {:?} before key {key}",
                self.held_hi
            );
            if next_key.map(|nk| (nk & mask) == (key ^ 1)).unwrap_or(false) {
                self.apply_half(b, key, target, dirty);
                self.held_hi = Some(hi);
            } else {
                let mut lits = Vec::with_capacity(n);
                for i in (0..n).rev() {
                    lits.push((self.k[i], ((key >> i) & 1) == 0));
                }
                mc_xor_hybrid(b, &lits, target, &[], dirty);
            }
        }
    }

    pub fn finish(self) {
        assert!(
            self.held_hi.is_none(),
            "DirtyHalfBarenco finished with unreleased dirty prefix {:?}",
            self.held_hi
        );
    }
}

/// Exact 0-clean-ancilla 6-Toffoli masked down-pass cell (`-2 T/lane` vs two 3-way `and_dirty`!):
/// Given `sl = S_l ^ c_l`, `tl = T_l ^ c_l`, `c = c_{l+1} = c_l ^ (f & sl & tl)`, restores `c = c_l`,
/// `sl = S_l`, and writes `tl = T_l ^ (a1 & f & (S_l ^ c_l))` using `g = dirty[0]` (restored identically).
#[inline]
pub fn masked_down_cell_6t_dirty(
    b: &mut B,
    f: QubitId,
    a1: QubitId,
    tl: QubitId,
    sl: QubitId,
    c: QubitId,
    dirty: &[QubitId],
) {
    let g = dirty[0];
    b.ccx(g, a1, tl);
    b.ccx(f, sl, g);
    b.ccx(g, a1, tl);
    b.cx(a1, tl);
    b.ccx(g, tl, c);
    b.ccx(f, sl, g);
    b.ccx(g, tl, c);
    b.cx(a1, tl);
    b.cx(c, tl);
    b.cx(c, sl);
}

/// Coherent single-carry Cuccaro/CDKM forward cofactor ladder `f.cof` for `cap <= 785 Q` (`Base_B(782) + a1 + c + f = 785 Q` EXACT!):
/// Drops `c_next` completely (`0` per-lane `Hmr` receipts!). In Late (`c_seam = Some(cs)`), Pass 2B restores
/// `c === c_seam`, which is consumed via a SINGLE `Hmr(c) -> rec_c0` (`masked: vec![rec_c0], ord: vec![]`)
/// repaid at `0 T` on `i.cof` entry. In Early (`c_seam = None`), `c === |0>` is freed with `0` receipts.
pub fn fwd_cof_ladder_cdkm_785(
    b: &mut B,
    x_core: &[QubitId],
    y_core: &[QubitId],
    la_delta: &[QubitId],
    a1: QubitId,
    c_seam: Option<QubitId>,
    dirty: &[QubitId],
    spec: &CofLadderSpec,
) -> CofReceipts {
    assert_eq!(x_core.len(), spec.w_x());
    assert_eq!(y_core.len(), spec.w_y());
    assert_eq!(la_delta.len(), 6);
    assert_eq!(c_seam.is_none(), spec.early, "Early f.cof has c_seam=None; Late has c_seam=Some");

    let l_tot = spec.total_len();
    let m_len = spec.masked_len();
    let p_start = spec.phys_start();

    let t_lanes: Vec<QubitId> = (0..l_tot).map(|l| y_core[p_start - l]).collect();
    let s_lanes: Vec<QubitId> = (0..l_tot).map(|l| x_core[p_start - l]).collect();

    let c = c_seam.unwrap_or_else(|| b.alloc()); // 784 Q
    let q_hi = if spec.allow_hi_plus_one && m_len < 64 { spec.hi + 1 } else { spec.hi };
    let extra_q = if spec.handle_done { Some(0) } else { None };
    let extra_r = if spec.handle_done || spec.env <= 32 { Some(0) } else { None };
    let kb = l3_key_bits(spec.env, spec.lo, q_hi, extra_r, spec.lo, q_hi, extra_q);

    // ---- PASS 1A: MASKED UP (`0..m_len`, `Base_B + a1 + c + f = 785 Q` EXACT, Half-Barenco `2n-3` T/key!) ----
    {
        let f = b.alloc();
        let mut hb = DirtyHalfBarenco::new(&la_delta[..kb]);
        let body_dirty = &dirty[hb.reserved_dirty()..];
        let has_hi1 = spec.allow_hi_plus_one && m_len < 64;
        for l in 0..m_len {
            let key = spec.key_for_lane(l);
            let next_key = if l + 1 < m_len {
                Some(spec.key_for_lane(l + 1))
            } else if has_hi1 {
                Some(spec.key_for_la(spec.hi + 1))
            } else {
                None
            };
            hb.toggle(b, key, next_key, f, dirty);
            let (tl, sl) = (t_lanes[l], s_lanes[l]);
            b.cx(c, tl);
            b.cx(c, sl);
            and_dirty(b, &[(f, false), (tl, false), (sl, false)], c, body_dirty);
        }
        if has_hi1 {
            let key_hi1 = spec.key_for_la(spec.hi + 1);
            hb.toggle(b, key_hi1, None, f, dirty);
        }
        if spec.handle_done {
            let key_done = spec.key_for_la(0);
            hb.toggle(b, key_done, None, f, dirty);
        }
        hb.finish();
        b.x(f);
        b.free(f);
    }

    // ---- PASS 1B + 2A: ORDINARY CUCCARO (`m_len..l_tot`, `b.live = 784 Q`, top lane `1 T`!) ----
    let ord_len = l_tot - m_len;
    if ord_len > 0 {
        let mut prev_c = c;
        for l in m_len..(l_tot - 1) {
            let (tl, sl) = (t_lanes[l], s_lanes[l]);
            b.cx(sl, tl);
            b.cx(sl, prev_c);
            b.ccx(prev_c, tl, sl);
            prev_c = sl;
        }
        // Top lane `l = l_tot - 1` (discard carry-out mod 2^L -> only `1 T`!):
        {
            let (tl, sl) = (t_lanes[l_tot - 1], s_lanes[l_tot - 1]);
            b.cx(prev_c, sl);
            b.ccx(a1, sl, tl);
            b.cx(prev_c, sl);
        }
        for l in (m_len..(l_tot - 1)).rev() {
            let pc = if l == m_len { c } else { s_lanes[l - 1] };
            let (tl, sl) = (t_lanes[l], s_lanes[l]);
            b.ccx(pc, tl, sl);
            b.cx(sl, pc);
            b.cx(sl, tl);
            b.cx(pc, sl);
            b.ccx(a1, sl, tl);
            b.cx(pc, sl);
        }
    }

    // ---- PASS 2B: MASKED DOWN (`(0..m_len).rev()`, `Base_B + a1 + c + f = 785 Q`, `6 T/lane` + Half-Barenco!) ----
    {
        let f = b.alloc();
        let mut hb = DirtyHalfBarenco::new(&la_delta[..kb]);
        let body_dirty = &dirty[hb.reserved_dirty()..];
        b.x(f);
        if spec.handle_done {
            let key_done = spec.key_for_la(0);
            hb.toggle(b, key_done, None, f, dirty);
        }
        if spec.allow_hi_plus_one && m_len < 64 {
            let key_hi1 = spec.key_for_la(spec.hi + 1);
            let next_key = if m_len > 0 { Some(spec.key_for_lane(m_len - 1)) } else { None };
            hb.toggle(b, key_hi1, next_key, f, dirty);
        }
        for l in (0..m_len).rev() {
            let (tl, sl) = (t_lanes[l], s_lanes[l]);
            masked_down_cell_6t_dirty(b, f, a1, tl, sl, c, body_dirty);
            let key = spec.key_for_lane(l);
            let next_key = if l > 0 { Some(spec.key_for_lane(l - 1)) } else { None };
            hb.toggle(b, key, next_key, f, dirty);
        }
        hb.finish();
        b.free(f);
    }

    if c_seam.is_some() {
        let rec_c0 = b.fresh_bits(1)[0];
        b.hmr_to(c, rec_c0);
        b.free(c);
        CofReceipts { masked: vec![rec_c0], ord: vec![] }
    } else {
        b.free(c);
        CofReceipts { masked: vec![], ord: vec![] }
    }
}

/// Coherent single-carry Cuccaro/CDKM forward value ladder `f.value` for `cap <= 785 Q` (`Base_B(782) + a1 + c + f = 785 Q` EXACT!):
/// Drops `c_next` completely (`0` per-lane `Hmr` receipts!). In Early (`c_seam = Some(cs)`), consumes restored
/// `c === c_seam` via a SINGLE `Hmr(c) -> rec_c0` (`masked: vec![rec_c0], ord: vec![]`); in Late frees `c === |0>`.
pub fn fwd_value_ladder_cdkm_785(
    b: &mut B,
    x_core: &[QubitId],
    y_core: &[QubitId],
    lb_delta: &[QubitId],
    a1: QubitId,
    c_seam: Option<QubitId>,
    dirty: &[QubitId],
    spec: &ValLadderSpec,
) -> ValReceipts {
    assert_eq!(x_core.len(), spec.w_x());
    assert_eq!(y_core.len(), spec.w_y());
    assert_eq!(lb_delta.len(), 6);
    assert_eq!(c_seam.is_some(), spec.early, "Early f.value has c_seam=Some; Late has c_seam=None");

    let l_tot = spec.total_len();
    let m_len = spec.masked_len();
    let p_start = spec.phys_start();

    let t_lanes: Vec<QubitId> = (0..l_tot).map(|l| x_core[p_start + l]).collect();
    let s_lanes: Vec<QubitId> = (0..l_tot - 1).map(|l| y_core[p_start + l]).collect();

    for &tl in &t_lanes {
        b.x(tl);
    }

    let c = c_seam.unwrap_or_else(|| b.alloc()); // 784 Q
    let extra_r = if !spec.early && spec.env <= 32 { Some(1) } else { None };
    let kb = l3_key_bits(spec.env, spec.lo, spec.hi, extra_r, spec.lo, spec.hi, None);

    // ---- PASS 1A: MASKED UP (`0..m_len`, `785 Q` EXACT, Half-Barenco `2n-3` T/key!) ----
    {
        let f = b.alloc();
        let mut hb = DirtyHalfBarenco::new(&lb_delta[..kb]);
        let body_dirty = &dirty[hb.reserved_dirty()..];
        let has_top = spec.has_top_boundary_toggle();
        for l in 0..m_len {
            let key = spec.key_for_lane(l);
            let next_key = if l + 1 < m_len {
                Some(spec.key_for_lane(l + 1))
            } else if has_top {
                Some(spec.key_for_lb(1))
            } else {
                None
            };
            hb.toggle(b, key, next_key, f, dirty);
            let (tl, sl) = (t_lanes[l], s_lanes[l]);
            b.cx(c, tl);
            b.cx(c, sl);
            and_dirty(b, &[(f, false), (tl, false), (sl, false)], c, body_dirty);
        }
        if has_top {
            let key_1 = spec.key_for_lb(1);
            hb.toggle(b, key_1, None, f, dirty);
        }
        hb.finish();
        b.x(f);
        b.free(f);
    }

    // ---- PASS 1B: ORDINARY CUCCARO UP (`m_len..l_tot - 1`, `b.live = 784 Q`) + TOP LANE (`785 Q`) ----
    let mut prev_c = c;
    for l in m_len..(l_tot - 1) {
        let (tl, sl) = (t_lanes[l], s_lanes[l]);
        b.cx(sl, tl);
        b.cx(sl, prev_c);
        b.ccx(prev_c, tl, sl);
        prev_c = sl;
    }

    // Top ordinary lane `l = l_tot - 1` (virtual `S === 1`): `b.live = 784 -> 785 -> 784 Q`.
    let t_top = t_lanes[l_tot - 1];
    {
        let co = b.alloc(); // 785 Q exact!
        b.x(t_top);
        b.x(prev_c);
        b.and_c(t_top, prev_c, co);
        b.x(prev_c);
        b.x(t_top);
        b.x(co);

        b.ccx(a1, co, x_core[0]);

        b.x(co);
        b.x(t_top);
        b.x(prev_c);
        b.and_u(t_top, prev_c, co);
        b.x(prev_c);
        b.x(t_top);
        b.free(co);

        b.x(prev_c);
        b.ccx(a1, prev_c, t_top);
        b.x(prev_c);
    }

    // ---- PASS 2A: ORDINARY CUCCARO DOWN (`(m_len..l_tot - 1).rev()`, `b.live = 784 Q`) ----
    for l in (m_len..(l_tot - 1)).rev() {
        let pc = if l == m_len { c } else { s_lanes[l - 1] };
        let (tl, sl) = (t_lanes[l], s_lanes[l]);
        b.ccx(pc, tl, sl);
        b.cx(sl, pc);
        b.cx(sl, tl);
        b.cx(sl, pc);
        b.ccx(a1, pc, tl);
        b.cx(sl, pc);
    }

    // ---- PASS 2B: MASKED DOWN (`(0..m_len).rev()`, `785 Q` EXACT, `6 T/lane` + Half-Barenco!) ----
    {
        let f = b.alloc();
        let mut hb = DirtyHalfBarenco::new(&lb_delta[..kb]);
        let body_dirty = &dirty[hb.reserved_dirty()..];
        b.x(f);
        if spec.has_top_boundary_toggle() {
            let key_1 = spec.key_for_lb(1);
            let next_key = if m_len > 0 { Some(spec.key_for_lane(m_len - 1)) } else { None };
            hb.toggle(b, key_1, next_key, f, dirty);
        }
        for l in (0..m_len).rev() {
            let (tl, sl) = (t_lanes[l], s_lanes[l]);
            masked_down_cell_6t_dirty(b, f, a1, tl, sl, c, body_dirty);
            let key = spec.key_for_lane(l);
            let next_key = if l > 0 { Some(spec.key_for_lane(l - 1)) } else { None };
            hb.toggle(b, key, next_key, f, dirty);
        }
        hb.finish();
        b.free(f);
    }

    let res = if c_seam.is_some() {
        let rec_c0 = b.fresh_bits(1)[0];
        b.hmr_to(c, rec_c0);
        b.free(c);
        ValReceipts { masked: vec![rec_c0], ord: vec![] }
    } else {
        b.free(c);
        ValReceipts { masked: vec![], ord: vec![] }
    };

    for &tl in &t_lanes {
        b.x(tl);
    }
    res
}

/// Rolled forward cofactor ladder `f.cof`:
///   `t_A += a1 * (t_B << sh)` (with optional `c_seam` from Layout-3 seam in Late half).
///
/// Direct `c_seam` pass-through:
/// - If `c_seam` is `Some(cs)` (Late), `cs` is consumed directly as the initial running carry `c`
///   and freed at the end of the ladder (`0` extra qubit, `0` `seam_inject` receipts!).
/// - If `c_seam` is `None` (Early), a clean `|0>` carry wire is allocated and freed internally.
///
/// Peak live qubits above `(X_core, Y_core, EXT, TMP, dy, par, la_delta, diff, a1, [d], [c_seam])`:
/// - `c_seam = Some`: `+3 + p_clean` (`f, t_cell, c_next, pre[p_clean]`).
/// - `c_seam = None`: `+4 + p_clean` (`c, f, t_cell, c_next, pre[p_clean]`).
/// Because `c_seam` is live only in Late, BOTH Early and Late have identical total live peak:
/// - `d` live (`784 Q` Early / `785 Q` Late entering): `p_clean = 2` -> **`790 Q` EXACT**!
/// - `d` ghosted (`783 Q` Early / `784 Q` Late entering): `p_clean = 3` -> **`790 Q` EXACT**!
pub fn fwd_cof_ladder(
    b: &mut B,
    x_core: &[QubitId],
    y_core: &[QubitId],
    la_delta: &[QubitId],
    a1: QubitId,
    c_seam: Option<QubitId>,
    dirty: &[QubitId],
    spec: &CofLadderSpec,
) -> CofReceipts {
    fwd_cof_ladder_ex(b, x_core, y_core, la_delta, a1, c_seam, dirty, spec, true)
}

/// Extended `fwd_cof_ladder` supporting `use_t_cell = false` (`0` extra `t_cell` qubit -> `786 Q` exact!).
pub fn fwd_cof_ladder_ex(
    b: &mut B,
    x_core: &[QubitId],
    y_core: &[QubitId],
    la_delta: &[QubitId],
    a1: QubitId,
    c_seam: Option<QubitId>,
    dirty: &[QubitId],
    spec: &CofLadderSpec,
    use_t_cell: bool,
) -> CofReceipts {
    assert_eq!(x_core.len(), spec.w_x());
    assert_eq!(y_core.len(), spec.w_y());
    assert_eq!(la_delta.len(), 6);
    assert_eq!(c_seam.is_none(), spec.early, "Early f.cof has c_seam=None; Late has c_seam=Some");

    let l_tot = spec.total_len();
    let m_len = spec.masked_len();
    let p_start = spec.phys_start();

    // Physical lanes in carry order: `p_start` down to `0` (LSB -> MSB of cofactor).
    let t_lanes: Vec<QubitId> = (0..l_tot).map(|l| y_core[p_start - l]).collect();
    let s_lanes: Vec<QubitId> = (0..l_tot).map(|l| x_core[p_start - l]).collect();

    let rec_m = b.fresh_bits(m_len);
    let rec_ord = b.fresh_bits(l_tot - m_len + 1);

    // Running carry ping-pong `(c, c_next)`. In Late, `c_seam` IS `c` (`0` extra qubit!).
    let mut c = c_seam.unwrap_or_else(|| b.alloc());
    let mut c_next = b.alloc();
    let f = b.alloc();
    let t_cell_opt = if use_t_cell { Some(b.alloc()) } else { None };
    let q_hi = if spec.allow_hi_plus_one && m_len < 64 { spec.hi + 1 } else { spec.hi };
    let extra_q = if spec.handle_done { Some(0) } else { None };
    let extra_r = if spec.handle_done || spec.env <= 32 { Some(0) } else { None };
    let kb = l3_key_bits(spec.env, spec.lo, q_hi, extra_r, spec.lo, q_hi, extra_q);
    let mut dec = PrefixDec::alloc(b, &la_delta[..kb], spec.p_clean);

    // Masked band `l = 0..M` (unrooted `f = [l >= k]`, `t_cell` & `c_next` idle during toggle!).
    for l in 0..m_len {
        let key = spec.key_for_lane(l);
        if let Some(tc) = t_cell_opt {
            dec.toggle_leaf(b, key, f, &[tc, c_next], dirty);
        } else {
            dec.toggle_leaf(b, key, f, &[c_next], dirty);
        }

        let (tl, sl) = (t_lanes[l], s_lanes[l]);
        if let Some(t_cell) = t_cell_opt {
            // Rolled 3-T masked forward add cell:
            //   t_cell = f & (S[l] ^ c)
            //   c_next = c ^ (t_cell & (T[l] ^ c))    [equals `c` (= c_seam) when f==0, MAJ when f==1!]
            //   T[l]  ^= a1 & t_cell
            b.cx(c, sl);
            b.and_c(f, sl, t_cell);
            b.cx(c, sl);

            b.cx(c, tl);
            b.and_c(t_cell, tl, c_next);
            b.cx(c, tl);
            b.cx(c, c_next);

            b.ccx(a1, t_cell, tl);

            b.cx(c, sl);
            b.and_u(f, sl, t_cell);
            b.cx(c, sl);
        } else {
            // 0-t_cell exact masked forward cell (`786 Q` exact!):
            b.cx(c, sl);
            b.cx(c, tl);
            and_dirty(b, &[(f, false), (sl, false), (tl, false)], c_next, dirty);
            b.cx(c, c_next);
            b.cx(c, tl);
            and_dirty(b, &[(a1, false), (f, false), (sl, false)], tl, dirty);
            b.cx(c, sl);
        }

        b.hmr_to(c, rec_m[l]);
        std::mem::swap(&mut c, &mut c_next);
    }

    // Boundary clean-up of `f`: toggle optional `hi+1` and/or `DONE` (`LA_drot == 0`), then `f === 1`.
    if spec.allow_hi_plus_one && m_len < 64 {
        let key_hi1 = spec.key_for_la(spec.hi + 1);
        if let Some(tc) = t_cell_opt {
            dec.toggle_leaf(b, key_hi1, f, &[tc, c_next], dirty);
        } else {
            dec.toggle_leaf(b, key_hi1, f, &[c_next], dirty);
        }
    }
    if spec.handle_done {
        let key_done = spec.key_for_la(0);
        if let Some(tc) = t_cell_opt {
            dec.toggle_leaf(b, key_done, f, &[tc, c_next], dirty);
        } else {
            dec.toggle_leaf(b, key_done, f, &[c_next], dirty);
        }
    }
    b.x(f);
    dec.free(b);
    if let Some(t_cell) = t_cell_opt {
        b.free(t_cell);
    }
    b.free(f);

    // Ordinary band `l = M..L` (`f === 1` classically; rolled `2 T/ord`).
    for l in m_len..l_tot {
        let (tl, sl) = (t_lanes[l], s_lanes[l]);
        b.cx(c, tl);
        b.cx(c, sl);
        b.and_c(tl, sl, c_next);
        b.cx(c, c_next);
        b.cx(c, sl);
        b.cx(c, tl);

        b.cx(c, sl);
        b.ccx(a1, sl, tl);
        b.cx(c, sl);

        b.hmr_to(c, rec_ord[l - m_len]);
        std::mem::swap(&mut c, &mut c_next);
    }

    // Measure final carry-out `c_L` and free both ping-pong carry wires (including consumed `c_seam`).
    b.hmr_to(c, rec_ord[l_tot - m_len]);
    b.free(c);
    b.free(c_next);

    CofReceipts { masked: rec_m, ord: rec_ord }
}

// =============================================================================
// 4. FORWARD ROLLED VALUE LADDER (`f.value`, EARLY & LATE, VIRTUAL `Y[246]=1`)
// =============================================================================

/// Rolled forward value ladder `f.value` operating on `lb_delta` directly:
///   `A -= a1 * ((B << sh) + c_seam)` (subtract form `cmpl = true`),
///   clearing wrapped MSB `X_core[0] ^= a1 & borrow_out`.
///
/// Direct `c_seam` pass-through:
/// - Early (`c_seam = Some(cs)`): consumes and frees `cs` directly as initial carry `c`.
/// - Late (`c_seam = None`): allocates and frees clean carry `c` internally.
/// - Physical lane `W_X - 1` (`246`) has virtual `Y_core[246] === 1` and is always ordinary (`f = 1`).
pub fn fwd_value_ladder_on_lb(
    b: &mut B,
    x_core: &[QubitId],
    y_core: &[QubitId],
    lb_delta: &[QubitId],
    a1: QubitId,
    c_seam: Option<QubitId>,
    dirty: &[QubitId],
    spec: &ValLadderSpec,
) -> ValReceipts {
    fwd_value_ladder_on_lb_ex(b, x_core, y_core, lb_delta, a1, c_seam, dirty, spec, true)
}

/// Extended `fwd_value_ladder_on_lb` supporting `use_t_cell = false` (`0` extra `t_cell` qubit -> `786 Q` exact!).
pub fn fwd_value_ladder_on_lb_ex(
    b: &mut B,
    x_core: &[QubitId],
    y_core: &[QubitId],
    lb_delta: &[QubitId],
    a1: QubitId,
    c_seam: Option<QubitId>,
    dirty: &[QubitId],
    spec: &ValLadderSpec,
    use_t_cell: bool,
) -> ValReceipts {
    assert_eq!(x_core.len(), spec.w_x());
    assert_eq!(y_core.len(), spec.w_y());
    assert_eq!(lb_delta.len(), 6);
    assert_eq!(c_seam.is_some(), spec.early, "Early f.value has c_seam=Some; Late has c_seam=None");

    let l_tot = spec.total_len();
    let m_len = spec.masked_len();
    let p_start = spec.phys_start();

    // Target `T = X_core[p_start .. W_X]` (len `L`); Source `S = Y_core[p_start .. W_X - 1]` (len `L - 1`)
    // plus virtual `S[L - 1] === 1` at physical lane `W_X - 1`.
    let t_lanes: Vec<QubitId> = (0..l_tot).map(|l| x_core[p_start + l]).collect();
    let s_lanes: Vec<QubitId> = (0..l_tot - 1).map(|l| y_core[p_start + l]).collect();

    // Subtract form (`cmpl = true`): complement all target lanes before & after.
    for &tl in &t_lanes {
        b.x(tl);
    }

    let rec_m = b.fresh_bits(m_len);
    let rec_ord = b.fresh_bits(l_tot - m_len + 1);

    let mut c = c_seam.unwrap_or_else(|| b.alloc());
    let mut c_next = b.alloc();
    let f = b.alloc();
    let t_cell_opt = if use_t_cell { Some(b.alloc()) } else { None };
    let extra_r = if !spec.early && spec.env <= 32 { Some(1) } else { None };
    let kb = l3_key_bits(spec.env, spec.lo, spec.hi, extra_r, spec.lo, spec.hi, None);
    let mut dec = PrefixDec::alloc(b, &lb_delta[..kb], spec.p_clean_up);

    // Masked band `l = 0..M` (`f = [l >= k]`, `t_cell` & `c_next` idle during `toggle_leaf`!).
    for l in 0..m_len {
        let key = spec.key_for_lane(l);
        if let Some(tc) = t_cell_opt {
            dec.toggle_leaf(b, key, f, &[tc, c_next], dirty);
        } else {
            dec.toggle_leaf(b, key, f, &[c_next], dirty);
        }

        let (tl, sl) = (t_lanes[l], s_lanes[l]);
        if let Some(t_cell) = t_cell_opt {
            b.cx(c, sl);
            b.and_c(f, sl, t_cell);
            b.cx(c, sl);

            b.cx(c, tl);
            b.and_c(t_cell, tl, c_next);
            b.cx(c, tl);
            b.cx(c, c_next);

            b.ccx(a1, t_cell, tl);

            b.cx(c, sl);
            b.and_u(f, sl, t_cell);
            b.cx(c, sl);
        } else {
            b.cx(c, sl);
            b.cx(c, tl);
            and_dirty(b, &[(f, false), (sl, false), (tl, false)], c_next, dirty);
            b.cx(c, c_next);
            b.cx(c, tl);
            and_dirty(b, &[(a1, false), (f, false), (sl, false)], tl, dirty);
            b.cx(c, sl);
        }

        b.hmr_to(c, rec_m[l]);
        std::mem::swap(&mut c, &mut c_next);
    }

    // If `lo == 1` (Late), toggle `LB == 1` at `l == M == L - 1` so `f === 1` for every `LB >= 1`.
    if spec.has_top_boundary_toggle() {
        let key_1 = spec.key_for_lb(1);
        if let Some(tc) = t_cell_opt {
            dec.toggle_leaf(b, key_1, f, &[tc, c_next], dirty);
        } else {
            dec.toggle_leaf(b, key_1, f, &[c_next], dirty);
        }
    }
    b.x(f);
    dec.free(b);
    if let Some(t_cell) = t_cell_opt {
        b.free(t_cell);
    }
    b.free(f);

    // Ordinary physical lanes `l = M .. L - 1` (`2 T/ord`).
    for l in m_len..l_tot - 1 {
        let (tl, sl) = (t_lanes[l], s_lanes[l]);
        b.cx(c, tl);
        b.cx(c, sl);
        b.and_c(tl, sl, c_next);
        b.cx(c, c_next);
        b.cx(c, sl);
        b.cx(c, tl);

        b.cx(c, sl);
        b.ccx(a1, sl, tl);
        b.cx(c, sl);

        b.hmr_to(c, rec_ord[l - m_len]);
        std::mem::swap(&mut c, &mut c_next);
    }

    // Top ordinary lane `l = L - 1` (physical `W_X - 1`, virtual `S = 1`):
    //   c_next = MAJ(t_top, 1, c) = t_top | c = !(!t_top & !c)   [1 T]
    //   t_top ^= a1 & (1 ^ c) = a1 & !c                          [1 T]
    //   X_core[0] ^= a1 & c_next                                 [1 T]
    let t_top = t_lanes[l_tot - 1];
    b.x(t_top);
    b.x(c);
    b.and_c(t_top, c, c_next);
    b.x(c);
    b.x(t_top);
    b.x(c_next);

    b.x(c);
    b.ccx(a1, c, t_top);
    b.x(c);

    b.hmr_to(c, rec_ord[(l_tot - 1) - m_len]);
    std::mem::swap(&mut c, &mut c_next);

    // Clear wrapped MSB `X_core[0]` where `a1 & borrow_out`.
    b.ccx(a1, c, x_core[0]);
    b.hmr_to(c, rec_ord[l_tot - m_len]);
    b.free(c);
    b.free(c_next);

    // Undo subtract complement on all target lanes.
    for &tl in &t_lanes {
        b.x(tl);
    }

    ValReceipts { masked: rec_m, ord: rec_ord }
}

/// Full `I-4` wrapper for `f.value`: converts `la_delta` in place to `lb_delta = la_delta - diff`
/// (`9 T`, `0` ancillas), runs `fwd_value_ladder_on_lb`, and restores `la_delta += diff` (`9 T`).
pub fn fwd_value_ladder(
    b: &mut B,
    x_core: &[QubitId],
    y_core: &[QubitId],
    la_delta: &[QubitId],
    diff: &[QubitId],
    a1: QubitId,
    c_seam: Option<QubitId>,
    dirty: &[QubitId],
    spec: &ValLadderSpec,
) -> ValReceipts {
    assert_eq!(la_delta.len(), 6);
    assert_eq!(diff.len(), 6);
    ttk_sub_inplace(b, diff, la_delta);
    let recs = fwd_value_ladder_on_lb(b, x_core, y_core, la_delta, a1, c_seam, dirty, spec);
    ttk_add_inplace(b, diff, la_delta);
    recs
}

// =============================================================================
// 5. INVERSE VALUE LADDER (`i.value`, EARLY & LATE, 5T CELL + `p_clean` + `d`)
// =============================================================================

/// Exact inverse value ladder `i.value` operating on `lb_delta` directly:
/// - Undoes `fwd_value_ladder_on_lb`: `A += a1 * ((B << sh) + c_seam)`.
/// - Restores `X_core[0] ^= a1 & carry_out` and optionally extracts `d = a1 & carry_out`
///   (allocating `d` at the ordinary turnaround so the up-pass runs at full `p_clean_up`
///   and the down-pass runs at `p_clean_down`).
/// - If `d_bits_repair` is `Some(bit_d)` and `extract_d == true`, applies `z_if(d, bit_d)`
///   immediately upon extracting `d`.
/// - If `extract_d == false` (when `i.dundo` recomputes `d = a1 & [B_top > A_rot_top]`),
///   repairs `bit_d` transiently at turnaround via `AndC(a1, co, tmp_d)` so `d` is NOT live
///   during the down-pass (`p_clean_down == p_clean_up`!).
/// - Preserves `c_seam` (if `Some`), restores every borrowed `dirty` wire, and cancels all
///   `ValReceipts` phases to exact `0` for arbitrary `(X, Y, LB, a1, c_seam)`.
pub fn inv_value_ladder_on_lb(
    b: &mut B,
    x_core: &[QubitId],
    y_core: &[QubitId],
    lb_delta: &[QubitId],
    a1: QubitId,
    c_seam: Option<QubitId>,
    dirty: &[QubitId],
    recs: &ValReceipts,
    extract_d: bool,
    bit_d: Option<BitId>,
    spec: &ValLadderSpec,
) -> Option<QubitId> {
    inv_value_ladder_on_lb_ex(b, x_core, y_core, lb_delta, a1, c_seam, dirty, recs, extract_d, bit_d, spec, true)
}

/// Extended `inv_value_ladder_on_lb` supporting `use_t_cell_down = false` (`0` extra `t_cell` in down-pass -> `786 Q` exact!).
#[allow(clippy::too_many_arguments)]
pub fn inv_value_ladder_on_lb_ex(
    b: &mut B,
    x_core: &[QubitId],
    y_core: &[QubitId],
    lb_delta: &[QubitId],
    a1: QubitId,
    c_seam: Option<QubitId>,
    dirty: &[QubitId],
    recs: &ValReceipts,
    extract_d: bool,
    bit_d: Option<BitId>,
    spec: &ValLadderSpec,
    use_t_cell_down: bool,
) -> Option<QubitId> {
    inv_value_ladder_on_lb_cap(
        b, x_core, y_core, lb_delta, a1, c_seam, dirty, recs, extract_d, bit_d, spec, true, use_t_cell_down,
    )
}

/// Full cap-aware `inv_value_ladder_on_lb` supporting `use_t_cell_up = false` (`785 Q` exact!),
/// `6 T` shared-`g` masked down cell, `0`-Q `CZ_if(a1, co, bit_d)` when `extract_d == false`,
/// and coherent CDKM receipts (`recs.ord.is_empty()`).
#[allow(clippy::too_many_arguments)]
pub fn inv_value_ladder_on_lb_cap(
    b: &mut B,
    x_core: &[QubitId],
    y_core: &[QubitId],
    lb_delta: &[QubitId],
    a1: QubitId,
    c_seam: Option<QubitId>,
    dirty: &[QubitId],
    recs: &ValReceipts,
    extract_d: bool,
    bit_d: Option<BitId>,
    spec: &ValLadderSpec,
    use_t_cell_up: bool,
    use_t_cell_down: bool,
) -> Option<QubitId> {
    assert_eq!(x_core.len(), spec.w_x());
    assert_eq!(y_core.len(), spec.w_y());
    assert_eq!(lb_delta.len(), 6);
    assert_eq!(c_seam.is_some(), spec.early, "Early i.value has c_seam=Some; Late has c_seam=None");

    let l_tot = spec.total_len();
    let m_len = spec.masked_len();
    let p_start = spec.phys_start();
    let cdkm_mode = recs.ord.is_empty();
    if cdkm_mode {
        assert_eq!(recs.masked.len(), usize::from(c_seam.is_some()));
    } else {
        assert_eq!(recs.masked.len(), m_len);
        assert_eq!(recs.ord.len(), l_tot - m_len + 1);
    }

    let t_lanes: Vec<QubitId> = (0..l_tot).map(|l| x_core[p_start + l]).collect();
    let s_lanes: Vec<QubitId> = (0..l_tot - 1).map(|l| y_core[p_start + l]).collect();

    // Unify `a1 = 0` and `a1 = 1`: flip `T` on `!a1` so for BOTH `a1 = 0` (`~X`) and
    // `a1 = 1` (`X_new = X - Y - c_seam`), the add carries satisfy `c_inv[l] === c_fwd[l]`
    // identically (with `c_link` starting at `c_seam` — NO `CX(a1, c_seam)` and NO `Z(a1)`!).
    b.x(a1);
    for &tl in &t_lanes {
        b.cx(a1, tl);
    }
    b.x(a1);

    // Running carry wire `c_link`: reuse `c_seam` in Early (`0` alloc!), allocate `|0>` in Late.
    let c_link = c_seam.unwrap_or_else(|| b.alloc());
    if cdkm_mode && !recs.masked.is_empty() {
        b.z_if(c_link, recs.masked[0]);
    }
    let extra_r = if !spec.early && spec.env <= 32 { Some(1) } else { None };
    let kb = l3_key_bits(spec.env, spec.lo, spec.hi, extra_r, spec.lo, spec.hi, None);

    // ---- PASS 1A: MASKED UP-PASS (`l = 0..M`, 046cfc2d `2 T` cell w/ `t_cell` or `4 T` + Half-Barenco at 785 Q) ----
    {
        let f = b.alloc();
        let t_cell_opt = if use_t_cell_up { Some(b.alloc()) } else { None };
        let use_hb = spec.p_clean_up == 0 && t_cell_opt.is_none();
        let has_top = spec.has_top_boundary_toggle();

        if use_hb {
            let mut hb = DirtyHalfBarenco::new(&lb_delta[..kb]);
            let body_dirty = &dirty[hb.reserved_dirty()..];
            for l in 0..m_len {
                let key = spec.key_for_lane(l);
                let next_key = if l + 1 < m_len {
                    Some(spec.key_for_lane(l + 1))
                } else if has_top {
                    Some(spec.key_for_lb(1))
                } else {
                    None
                };
                hb.toggle(b, key, next_key, f, dirty);
                if !cdkm_mode {
                    b.z_if(c_link, recs.masked[l]);
                }
                let (tl, sl) = (t_lanes[l], s_lanes[l]);
                b.cx(c_link, tl);
                b.cx(c_link, sl);
                and_dirty(b, &[(f, false), (tl, false), (sl, false)], c_link, body_dirty);
            }
            if has_top {
                hb.toggle(b, spec.key_for_lb(1), None, f, dirty);
            }
            hb.finish();
        } else {
            let mut dec = PrefixDec::alloc(b, &lb_delta[..kb], spec.p_clean_up);

            for l in 0..m_len {
                let key = spec.key_for_lane(l);
                if let Some(tc) = t_cell_opt {
                    dec.toggle_leaf(b, key, f, &[tc], dirty);
                } else {
                    dec.toggle_leaf(b, key, f, &[], dirty);
                }

                // Repay `recs.masked[l]` at 0 T Clifford:
                //   l < k (f=0): c_link == c_seam == c_fwd[l]
                //   l >= k (f=1): c_link == c_inv[l] == c_fwd[l]
                if !cdkm_mode {
                    b.z_if(c_link, recs.masked[l]);
                }

                // 046cfc2d `masked_up_cell`: works for arbitrary `c_link` even when `f == 0`!
                let (tl, sl) = (t_lanes[l], s_lanes[l]);
                b.cx(c_link, tl);
                b.cx(c_link, sl);
                if let Some(t_cell) = t_cell_opt {
                    b.and_c(tl, sl, t_cell);
                    b.ccx(f, t_cell, c_link);
                    b.and_u(tl, sl, t_cell);
                } else {
                    and_dirty(b, &[(f, false), (tl, false), (sl, false)], c_link, dirty);
                }
            }

            if has_top {
                let key_1 = spec.key_for_lb(1);
                if let Some(tc) = t_cell_opt {
                    dec.toggle_leaf(b, key_1, f, &[tc], dirty);
                } else {
                    dec.toggle_leaf(b, key_1, f, &[], dirty);
                }
            }
            dec.free(b);
        }
        b.x(f);
        if let Some(t_cell) = t_cell_opt {
            b.free(t_cell);
        }
        b.free(f);
    }

    // ---- PASS 1B: ORDINARY UP-PASS (`l = M .. L - 1`) + VIRTUAL-1 TOP LANE `L - 1` ----
    // `f`, `t_cell`, and `Dec` are now ALL freed, freeing `p_clean_up + 2` idle qubits (`6` at `790 Q`)!
    // `L2`: When `ord_pool_cap >= 5`, run Triangular Gidney-MBU (for `P = 6`, up to `max_kept = 4`
    // chunks `6+5+4+3 = 18` lanes holding `4` carries across `d_out + co` -> `784 + 6 = 790 Q` exact!).
    let ord_phys = (l_tot - 1) - m_len;
    let use_tri_mbu = spec.ord_pool_cap >= 5;
    let p_avail = spec.ord_pool_cap;
    let max_kept = p_avail.saturating_sub(2);
    let mut kept: Vec<QubitId> = Vec::new();
    let mut chunks: Vec<(usize, usize)> = Vec::new();
    let mut pos = 0usize;
    let mut prev_c = c_link;

    if use_tri_mbu {
        while chunks.len() < max_kept && pos < ord_phys {
            let avail_now = p_avail - chunks.len();
            let plain_cap_now = max_kept - chunks.len();
            let rem = ord_phys - pos;
            if rem <= plain_cap_now {
                break; // Remaining lanes fit directly in plain Gidney (2 T/lane, zero MBU!).
            }
            let k = avail_now.min(rem);
            let c_in = prev_c;
            let wk = b.alloc_n(k);
            for j in 0..k {
                let ord_idx = pos + j;
                let l = m_len + ord_idx;
                let pc = if j == 0 { c_in } else { wk[j - 1] };
                if !cdkm_mode {
                    b.z_if(pc, recs.ord[ord_idx]);
                }
                let (tl, sl) = (t_lanes[l], s_lanes[l]);
                b.cx(pc, tl);
                b.cx(pc, sl);
                b.and_c(tl, sl, wk[j]);
                b.cx(pc, wk[j]);
            }
            // Write sum & restore `(tl, sl)` on last lane `j = k - 1`, keeping `wk[k - 1]` live:
            {
                let l_last = m_len + pos + k - 1;
                let pc_last = if k == 1 { c_in } else { wk[k - 2] };
                let (tl, sl) = (t_lanes[l_last], s_lanes[l_last]);
                b.ccx(a1, sl, tl);
                b.cx(pc_last, tl);
                b.cx(pc_last, sl);
            }
            // Uncompute `wk[k-2..0]` via `and_u` (0 T!) and write sums `j = k-2..0`:
            for j in (0..(k - 1)).rev() {
                let l = m_len + pos + j;
                let pc = if j == 0 { c_in } else { wk[j - 1] };
                let (tl, sl) = (t_lanes[l], s_lanes[l]);
                b.cx(pc, wk[j]);
                b.and_u(tl, sl, wk[j]);
                b.ccx(a1, sl, tl);
                b.cx(pc, tl);
                b.cx(pc, sl);
            }
            b.free_n(&wk[..k - 1]);
            let c_out = wk[k - 1];
            kept.push(c_out);
            chunks.push((pos, pos + k));
            prev_c = c_out;
            pos += k;
        }
    }

    let rem_ord = ord_phys - pos;
    let n_pool = if use_tri_mbu {
        (max_kept - kept.len()).min(rem_ord)
    } else {
        spec.ord_pool_cap.min(rem_ord)
    };
    let pool = b.alloc_n(n_pool);
    let tail_c_in = prev_c;

    for t in 0..rem_ord {
        let ord_idx = pos + t;
        let l = m_len + ord_idx;
        if !cdkm_mode {
            b.z_if(prev_c, recs.ord[ord_idx]);
        }

        let (tl, sl) = (t_lanes[l], s_lanes[l]);
        if t < n_pool {
            // Pooled Gidney MAJ (`1 T` up + `1 T` down = `2 T/ord`!).
            let gq = pool[t];
            b.cx(prev_c, tl);
            b.cx(prev_c, sl);
            b.and_c(tl, sl, gq);
            b.cx(prev_c, gq);
            prev_c = gq;
        } else {
            // Unpooled Cuccaro MAJ (`1 T` up + `2 T` down = `3 T/ord`).
            b.cx(sl, tl);
            b.cx(sl, prev_c);
            b.ccx(prev_c, tl, sl);
            prev_c = sl;
        }
    }

    // Top ordinary lane `l = L - 1` (physical `W_X - 1`, virtual `S === 1`):
    let t_top = t_lanes[l_tot - 1];
    if !cdkm_mode {
        b.z_if(prev_c, recs.ord[(l_tot - 1) - m_len]);
    }

    let d_out = if extract_d { Some(b.alloc()) } else { None };
    let co = b.alloc();
    // `co = MAJ(t_top, 1, prev_c) = t_top | prev_c = !(!t_top & !prev_c)` [1 T]
    b.x(t_top);
    b.x(prev_c);
    b.and_c(t_top, prev_c, co);
    b.x(prev_c);
    b.x(t_top);
    b.x(co);

    // Repay top carry-out receipt `recs.ord[L - M]` (`0 T` Clifford).
    if !cdkm_mode {
        b.z_if(co, recs.ord[l_tot - m_len]);
    }

    // Restore wrapped MSB `X_core[0] ^= a1 & co` and extract/repair `d`.
    // `L4`: `d_q` is fresh `|0>`, so `and_c(a1, co, d_q); cx(d_q, x_core[0])` saves `1 T` vs `2x ccx`!
    if let Some(d_q) = d_out {
        b.and_c(a1, co, d_q);
        b.cx(d_q, x_core[0]);
        if let Some(bd) = bit_d {
            b.z_if(d_q, bd);
        }
    } else if let Some(bd) = bit_d {
        // `extract_d == false` (`785 Q` exact!): `0`-Q `CZ_if(a1, co, bd)` + `ccx(a1, co, x_core[0])`!
        b.ccx(a1, co, x_core[0]);
        b.push_condition(bd);
        b.cz(a1, co);
        b.pop_condition();
    } else {
        b.ccx(a1, co, x_core[0]);
    }

    // Uncompute `co` via `AndU` (`0 T`!) and write top sum bit `t_top ^= a1 & !prev_c` (`1 T`).
    b.x(co);
    b.x(t_top);
    b.x(prev_c);
    b.and_u(t_top, prev_c, co);
    b.x(prev_c);
    b.x(t_top);
    b.free(co);

    b.x(prev_c);
    b.ccx(a1, prev_c, t_top);
    b.x(prev_c);

    // ---- PASS 2A: ORDINARY DOWN-PASS (`l = L - 2` down to `M`) ----
    for t in (0..rem_ord).rev() {
        let ord_idx = pos + t;
        let l = m_len + ord_idx;
        let pc = if t == 0 {
            tail_c_in
        } else if t - 1 < n_pool {
            pool[t - 1]
        } else {
            s_lanes[l - 1]
        };
        let (tl, sl) = (t_lanes[l], s_lanes[l]);
        if t < n_pool {
            let gq = pool[t];
            b.cx(pc, gq);
            b.and_u(tl, sl, gq);
            b.ccx(a1, sl, tl);
            b.cx(pc, tl);
            b.cx(pc, sl);
        } else {
            b.ccx(pc, tl, sl);
            b.cx(sl, pc);
            b.cx(sl, tl);

            b.cx(sl, pc);
            b.ccx(a1, pc, tl);
            b.cx(sl, pc);
        }
    }
    b.free_n(&pool);

    // Erase triangular MBU `kept` carries in reverse order (`0-T` `CX(a1, tl)` conjugation).
    // Free `c_out` IMMEDIATELY after `hmr_to` so `b.live` drops by 1 BEFORE allocating `tmp[0..k-1]`
    // (`784 + c + 1(d_out) + (k - 1) = 790 Q` exact!).
    for c_idx in (0..chunks.len()).rev() {
        let (start, end) = chunks[c_idx];
        let k = end - start;
        let c_in = if c_idx == 0 { c_link } else { kept[c_idx - 1] };
        let c_out = kept[c_idx];
        let m_bit = b.fresh_bits(1)[0];
        b.hmr_to(c_out, m_bit);
        b.free(c_out);
        b.push_condition(m_bit);
        for ord_idx in start..end {
            b.cx(a1, t_lanes[m_len + ord_idx]);
        }
        let tmp = b.alloc_n(k - 1);
        for j in 0..(k - 1) {
            let l = m_len + start + j;
            let pc = if j == 0 { c_in } else { tmp[j - 1] };
            let (tl, sl) = (t_lanes[l], s_lanes[l]);
            b.cx(pc, tl);
            b.cx(pc, sl);
            b.and_c(tl, sl, tmp[j]);
            b.cx(pc, tmp[j]);
        }
        {
            let l_last = m_len + end - 1;
            let pc = if k == 1 { c_in } else { tmp[k - 2] };
            let (tl, sl) = (t_lanes[l_last], s_lanes[l_last]);
            b.cx(pc, tl);
            b.cx(pc, sl);
            b.z(pc);
            b.cz(tl, sl);
            b.cx(pc, sl);
            b.cx(pc, tl);
        }
        for j in (0..(k - 1)).rev() {
            let l = m_len + start + j;
            let pc = if j == 0 { c_in } else { tmp[j - 1] };
            let (tl, sl) = (t_lanes[l], s_lanes[l]);
            b.cx(pc, tmp[j]);
            b.and_u(tl, sl, tmp[j]);
            b.cx(pc, sl);
            b.cx(pc, tl);
        }
        b.free_n(&tmp);
        for ord_idx in start..end {
            b.cx(a1, t_lanes[m_len + ord_idx]);
        }
        b.pop_condition();
    }

    // ---- PASS 2B: MASKED DOWN-PASS (`l = M - 1` down to `0`, 046cfc2d `3 T` cell or `6 T` + Half-Barenco!) ----
    {
        let f = b.alloc();
        let t_cell_opt = if use_t_cell_down { Some(b.alloc()) } else { None };
        let use_hb = spec.p_clean_down == 0 && t_cell_opt.is_none();

        b.x(f);
        if use_hb {
            let mut hb = DirtyHalfBarenco::new(&lb_delta[..kb]);
            let body_dirty = &dirty[hb.reserved_dirty()..];
            if spec.has_top_boundary_toggle() {
                let key_1 = spec.key_for_lb(1);
                let next_key = if m_len > 0 { Some(spec.key_for_lane(m_len - 1)) } else { None };
                hb.toggle(b, key_1, next_key, f, dirty);
            }
            for l in (0..m_len).rev() {
                let (tl, sl) = (t_lanes[l], s_lanes[l]);
                masked_down_cell_6t_dirty(b, f, a1, tl, sl, c_link, body_dirty);
                let key = spec.key_for_lane(l);
                let next_key = if l > 0 { Some(spec.key_for_lane(l - 1)) } else { None };
                hb.toggle(b, key, next_key, f, dirty);
            }
            hb.finish();
        } else {
            let mut dec = PrefixDec::alloc(b, &lb_delta[..kb], spec.p_clean_down);
            if spec.has_top_boundary_toggle() {
                let key_1 = spec.key_for_lb(1);
                if let Some(tc) = t_cell_opt {
                    dec.toggle_leaf(b, key_1, f, &[tc], dirty);
                } else {
                    dec.toggle_leaf(b, key_1, f, &[], dirty);
                }
            }

            for l in (0..m_len).rev() {
                let (tl, sl) = (t_lanes[l], s_lanes[l]);
                if let Some(t_cell) = t_cell_opt {
                    b.and_c(f, sl, t_cell);
                    b.ccx(t_cell, tl, c_link);
                    b.ccx(t_cell, a1, tl);
                    b.and_u(f, sl, t_cell);
                    b.cx(c_link, tl);
                    b.cx(c_link, sl);
                } else {
                    masked_down_cell_6t_dirty(b, f, a1, tl, sl, c_link, dirty);
                }

                let key = spec.key_for_lane(l);
                if let Some(tc) = t_cell_opt {
                    dec.toggle_leaf(b, key, f, &[tc], dirty);
                } else {
                    dec.toggle_leaf(b, key, f, &[], dirty);
                }
            }

            dec.free(b);
        }
        if let Some(t_cell) = t_cell_opt {
            b.free(t_cell);
        }
        b.free(f);
    }

    if c_seam.is_none() {
        b.free(c_link);
    }

    // Undo initial `!a1`-controlled flip of `T`.
    b.x(a1);
    for &tl in &t_lanes {
        b.cx(a1, tl);
    }
    b.x(a1);

    d_out
}

/// Full `I-4` wrapper for `i.value`: converts `la_delta` in place to `lb_delta = la_delta - diff`
/// (`9 T`, `0` ancillas), runs `inv_value_ladder_on_lb`, and restores `la_delta += diff` (`9 T`).
pub fn inv_value_ladder(
    b: &mut B,
    x_core: &[QubitId],
    y_core: &[QubitId],
    la_delta: &[QubitId],
    diff: &[QubitId],
    a1: QubitId,
    c_seam: Option<QubitId>,
    dirty: &[QubitId],
    recs: &ValReceipts,
    extract_d: bool,
    bit_d: Option<BitId>,
    spec: &ValLadderSpec,
) -> Option<QubitId> {
    assert_eq!(la_delta.len(), 6);
    assert_eq!(diff.len(), 6);
    ttk_sub_inplace(b, diff, la_delta);
    let d_out = inv_value_ladder_on_lb(
        b, x_core, y_core, la_delta, a1, c_seam, dirty, recs, extract_d, bit_d, spec,
    );
    ttk_add_inplace(b, diff, la_delta);
    d_out
}

// =============================================================================
// 6. GATE-LEVEL TESTS & STOCK-SIMULATOR MEASUREMENTS AT EXACT 790 Q WIRE BUDGET
// =============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use crate::circuit::{Op, OperationType, NO_BIT};
    use crate::sim::Simulator;
    use ruint::aliases::U256;
    use sha3::digest::{ExtendableOutput, Update};

    struct Rng(u64);
    impl Rng {
        fn next(&mut self) -> u64 {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            self.0
        }
        fn rand_u256(&mut self, bits: usize) -> U256 {
            let mut v = U256::ZERO;
            for w in 0..4 {
                v |= U256::from(self.next()) << (64 * w);
            }
            if bits < 256 {
                let mask = (U256::from(1u64) << bits) - U256::from(1u64);
                v &= mask;
            }
            v
        }
    }

    fn expected_tof(ops: &[Op]) -> (u64, f64) {
        let mut w = 1.0f64;
        let mut st = Vec::new();
        let mut stat = 0u64;
        let mut exp = 0.0f64;
        for op in ops {
            match op.kind {
                OperationType::PushCondition => {
                    st.push(w);
                    w *= 0.5;
                }
                OperationType::PopCondition => w = st.pop().unwrap(),
                OperationType::CCX | OperationType::CCZ => {
                    stat += 1;
                    exp += w * if op.c_condition == NO_BIT { 1.0 } else { 0.5 };
                }
                _ => {}
            }
        }
        assert!(st.is_empty());
        (stat, exp)
    }

    /// Allocate the FULL Option B (`Δ = 10`) Phase-B register frame so `b.peak` equals the REAL
    /// whole-circuit peak qubit count (`790 Q` exact!).
    struct PhaseBFrame {
        x_core: Vec<QubitId>,   // 247
        y_core: Vec<QubitId>,   // 246 (virtual Y[246] === 1)
        ext: Vec<QubitId>,      // 10
        tmp: Vec<QubitId>,      // 10
        dy: Vec<QubitId>,       // 256 (passenger + dirty borrow bank)
        par: QubitId,           // 1
        la_delta: Vec<QubitId>, // 6
        diff: Vec<QubitId>,     // 6
        a1: QubitId,            // 1
        extra_live: Vec<QubitId>, // optional live wires (e.g., d, c_which, fs_out)
    }

    impl PhaseBFrame {
        /// Base without `a1` or `extra_live` is `247 + 246 + 10 + 10 + 256 + 1 + 6 + 6 = 782 Q`.
        fn alloc(b: &mut B, delta: usize, n_extra_live: usize) -> Self {
            let x_core = b.alloc_n(257 - delta);
            let y_core = b.alloc_n(256 - delta);
            let ext = b.alloc_n(delta);
            let tmp = b.alloc_n(delta);
            let dy = b.alloc_n(256);
            let par = b.alloc();
            let la_delta = b.alloc_n(6);
            let diff = b.alloc_n(6);
            assert_eq!(b.live, 782, "Option B Phase-B materialized base must be 782 Q");
            let a1 = b.alloc();
            let extra_live = b.alloc_n(n_extra_live);
            Self { x_core, y_core, ext, tmp, dy, par, la_delta, diff, a1, extra_live }
        }

        fn persistent_ids(&self) -> std::collections::BTreeSet<u64> {
            let mut s = std::collections::BTreeSet::new();
            for &q in self.x_core.iter()
                .chain(&self.y_core)
                .chain(&self.ext)
                .chain(&self.tmp)
                .chain(&self.dy)
                .chain(std::iter::once(&self.par))
                .chain(&self.la_delta)
                .chain(&self.diff)
                .chain(std::iter::once(&self.a1))
                .chain(&self.extra_live)
            {
                s.insert(q.0);
            }
            s
        }
    }

    /// Reference inverse cofactor ladder (matching `t10j`'s agreed zero-`seam_inject` contract)
    /// used inside our standalone `f.cof` tests to verify `f.cof` phase + state round-trip.
    fn ref_inv_cof_ladder(
        b: &mut B,
        x_core: &[QubitId],
        y_core: &[QubitId],
        la_delta: &[QubitId],
        a1: QubitId,
        c_seam: Option<QubitId>,
        dirty: &[QubitId],
        recs: &CofReceipts,
        p_clean: usize,
        spec: &CofLadderSpec,
    ) {
        let l_tot = spec.total_len();
        let m_len = spec.masked_len();
        let p_start = spec.phys_start();
        let t_lanes: Vec<QubitId> = (0..l_tot).map(|l| y_core[p_start - l]).collect();
        let s_lanes: Vec<QubitId> = (0..l_tot).map(|l| x_core[p_start - l]).collect();

        for &sl in &s_lanes {
            b.cx(a1, sl);
        }
        let c_link = c_seam.unwrap_or_else(|| b.alloc());
        b.cx(a1, c_link);

        // Masked up-pass
        {
            let f = b.alloc();
            let t_cell = b.alloc();
            let mut dec = PrefixDec::alloc(b, la_delta, p_clean);
            for l in 0..m_len {
                dec.toggle_leaf(b, spec.key_for_lane(l), f, &[t_cell], dirty);
                b.z_if(c_link, recs.masked[l]);
                b.z_if(a1, recs.masked[l]);
                let (tl, sl) = (t_lanes[l], s_lanes[l]);
                b.cx(c_link, tl);
                b.cx(c_link, sl);
                b.and_c(tl, sl, t_cell);
                b.ccx(f, t_cell, c_link);
                b.and_u(tl, sl, t_cell);
            }
            if spec.allow_hi_plus_one && m_len < 64 {
                dec.toggle_leaf(b, spec.key_for_la(spec.hi + 1), f, &[t_cell], dirty);
            }
            if spec.handle_done {
                dec.toggle_leaf(b, spec.key_for_la(0), f, &[t_cell], dirty);
            }
            b.x(f);
            dec.free(b);
            b.free(t_cell);
            b.free(f);
        }

        // Ordinary up-pass
        let mut prev_c = c_link;
        for l in m_len..l_tot {
            b.z_if(prev_c, recs.ord[l - m_len]);
            b.z_if(a1, recs.ord[l - m_len]);
            let (tl, sl) = (t_lanes[l], s_lanes[l]);
            b.cx(sl, tl);
            b.cx(sl, prev_c);
            b.ccx(prev_c, tl, sl);
            prev_c = sl;
        }
        b.z_if(prev_c, recs.ord[l_tot - m_len]);
        b.z_if(a1, recs.ord[l_tot - m_len]);

        // Ordinary down-pass
        for l in (m_len..l_tot).rev() {
            let pc = if l == m_len { c_link } else { s_lanes[l - 1] };
            let (tl, sl) = (t_lanes[l], s_lanes[l]);
            b.ccx(pc, tl, sl);
            b.cx(sl, pc);
            b.cx(sl, tl);
            b.cx(sl, pc);
            b.ccx(a1, pc, tl);
            b.cx(sl, pc);
        }

        // Masked down-pass
        {
            let f = b.alloc();
            let t_cell = b.alloc();
            let mut dec = PrefixDec::alloc(b, la_delta, p_clean);
            b.x(f);
            if spec.handle_done {
                dec.toggle_leaf(b, spec.key_for_la(0), f, &[t_cell], dirty);
            }
            if spec.allow_hi_plus_one && m_len < 64 {
                dec.toggle_leaf(b, spec.key_for_la(spec.hi + 1), f, &[t_cell], dirty);
            }
            for l in (0..m_len).rev() {
                let (tl, sl) = (t_lanes[l], s_lanes[l]);
                b.and_c(f, sl, t_cell);
                b.ccx(t_cell, tl, c_link);
                b.ccx(t_cell, a1, tl);
                b.and_u(f, sl, t_cell);
                b.cx(c_link, tl);
                b.cx(c_link, sl);
                dec.toggle_leaf(b, spec.key_for_lane(l), f, &[t_cell], dirty);
            }
            dec.free(b);
            b.free(t_cell);
            b.free(f);
        }

        b.cx(a1, c_link);
        if c_seam.is_none() {
            b.free(c_link);
        }
        for &sl in &s_lanes {
            b.cx(a1, sl);
        }
    }

    #[test]
    fn t1a5_ttk_6bit_inplace_exact() {
        let mut b = B::new();
        let src = b.alloc_n(6);
        let dst = b.alloc_n(6);
        let t0 = b.tof;
        ttk_sub_inplace(&mut b, &src, &dst);
        let split = b.ops.len();
        let t1 = b.tof;
        ttk_add_inplace(&mut b, &src, &dst);
        let t2 = b.tof;
        assert_eq!(b.peak, 12, "6-bit TTK must use 0 ancillas");
        assert_eq!(t1 - t0, 9);
        assert_eq!(t2 - t1, 9);

        let mut h = sha3::Shake256::default();
        h.update(b"t1a5-ttk-6bit");
        let mut xof = h.finalize_xof();
        let mut sim = Simulator::new(b.width() as usize, 64, &mut xof);
        for a in 0..64usize {
            sim.clear_for_shot();
            for s in 0..64usize {
                for bit in 0..6 {
                    if ((a >> bit) & 1) == 1 { sim.qubits[dst[bit].0 as usize] |= 1u64 << s; }
                    if ((s >> bit) & 1) == 1 { sim.qubits[src[bit].0 as usize] |= 1u64 << s; }
                }
            }
            sim.apply_iter(b.ops[..split].iter());
            for s in 0..64usize {
                let mut got = 0usize;
                for bit in 0..6 {
                    got |= (((sim.qubits[dst[bit].0 as usize] >> s) & 1) as usize) << bit;
                }
                assert_eq!(got, a.wrapping_sub(s) & 63);
            }
            sim.apply_iter(b.ops[split..].iter());
            for s in 0..64usize {
                let mut got = 0usize;
                for bit in 0..6 {
                    got |= (((sim.qubits[dst[bit].0 as usize] >> s) & 1) as usize) << bit;
                }
                assert_eq!(got, a);
            }
            assert_eq!(sim.phase, 0);
        }
    }

    /// Test & measure `f.value` + `i.value` at the EXACT `790 Q` wire budget of `DELTA-SPEC.md`
    /// across Early (`s < 128`, nonzero `c_seam`) and Late (`s >= 128`, `c_seam = None`, incl. `lo = 1` / `DONE`),
    /// checking:
    /// 1. Exact forward arithmetic against independent `U256` integer reference (all 256 random shots
    ///    per config, including `a1 = 0/1`, `c_seam = 0/1`, arbitrary cofactor bits below `p_start`,
    ///    wrapped MSB `X_core[0]`, and `DONE` shots).
    /// 2. Exact round-trip restoration (`X_core, Y_core, la_delta, diff, c_seam, dirty`, `d == a1 & borrow_out`,
    ///    all scratch `== 0`, `sim.phase == 0`).
    /// 3. Exact `b.peak <= 790` on full Option B (`782 Q` base) register frame.
    /// 4. Exact measured Toffoli rates from `Simulator::stats.toffoli_gates` (and static/expected op counts).
    #[test]
    fn t1a5_val_ladders_790q_stock_sim_measure() {
        struct Cfg {
            name: &'static str,
            slot: usize,
            early: bool,
            lo: usize,
            hi: usize,
            extra_fwd: usize, // e.g., 1 = d live (base 782+a1+d=784); 0 = d ghosted (783); 2 = c_which+d (785)
            extra_inv: usize, // e.g., 0 = Opt B (782+a1=783); 1 = c_which live (784); 2 = pre-Zero-fs c_which+fs (785)
            p_fwd: usize,
            p_inv_up: usize,
            p_inv_dn: usize,
            ord_pool: usize,
            extract_d: bool,
            with_i4_sub: bool,
        }

        let cfgs = [
            // --- EARLY f.value + i.value (s = 60, ENV = 191, M = 48 masked, L - M = 88 ord) ---
            Cfg { name: "Early_OptB_full_dLive_pool0",  slot: 60, early: true, lo: 168, hi: 215, extra_fwd: 1, extra_inv: 0, p_fwd: 2, p_inv_up: 4, p_inv_dn: 3, ord_pool: 0, extract_d: true,  with_i4_sub: true },
            Cfg { name: "Early_OptB_full_dLive_pool4",  slot: 60, early: true, lo: 168, hi: 215, extra_fwd: 1, extra_inv: 0, p_fwd: 2, p_inv_up: 4, p_inv_dn: 3, ord_pool: 4, extract_d: true,  with_i4_sub: true },
            Cfg { name: "Early_OptB_full_Arot_pool4",   slot: 60, early: true, lo: 168, hi: 215, extra_fwd: 0, extra_inv: 0, p_fwd: 3, p_inv_up: 4, p_inv_dn: 4, ord_pool: 4, extract_d: false, with_i4_sub: true },
            Cfg { name: "Early_OptB_cons_cwLive_dLive", slot: 60, early: true, lo: 168, hi: 215, extra_fwd: 2, extra_inv: 1, p_fwd: 1, p_inv_up: 3, p_inv_dn: 2, ord_pool: 0, extract_d: true,  with_i4_sub: true },
            Cfg { name: "Early_OptB_cons_cwLive_Arot",  slot: 60, early: true, lo: 168, hi: 215, extra_fwd: 1, extra_inv: 1, p_fwd: 2, p_inv_up: 3, p_inv_dn: 3, ord_pool: 3, extract_d: false, with_i4_sub: true },
            Cfg { name: "Early_PreZfs_base784_Arot",    slot: 60, early: true, lo: 168, hi: 215, extra_fwd: 2, extra_inv: 2, p_fwd: 1, p_inv_up: 2, p_inv_dn: 2, ord_pool: 0, extract_d: false, with_i4_sub: true },
            Cfg { name: "Early_PreZfs_base784_dLive",   slot: 60, early: true, lo: 168, hi: 215, extra_fwd: 2, extra_inv: 2, p_fwd: 1, p_inv_up: 2, p_inv_dn: 1, ord_pool: 0, extract_d: true,  with_i4_sub: true },
            // --- EARLY full-64 window (s = 60, M = 64 masked, exact full 6-bit sweep) ---
            Cfg { name: "Early_Full64_OptB_dLive",      slot: 60, early: true, lo: 160, hi: 223, extra_fwd: 1, extra_inv: 0, p_fwd: 2, p_inv_up: 4, p_inv_dn: 3, ord_pool: 4, extract_d: true,  with_i4_sub: false },
            Cfg { name: "Early_Full64_OptB_Arot",       slot: 60, early: true, lo: 160, hi: 223, extra_fwd: 0, extra_inv: 0, p_fwd: 3, p_inv_up: 4, p_inv_dn: 4, ord_pool: 4, extract_d: false, with_i4_sub: false },
            Cfg { name: "Early_Full64_PreZfs_Arot",     slot: 60, early: true, lo: 160, hi: 223, extra_fwd: 2, extra_inv: 2, p_fwd: 1, p_inv_up: 2, p_inv_dn: 2, ord_pool: 0, extract_d: false, with_i4_sub: false },
            // --- LATE f.value + i.value (s = 160, ENV = 85, M = 48 masked, c_seam = None) ---
            Cfg { name: "Late_OptB_full_dLive_pool0",   slot: 160, early: false, lo: 62, hi: 109, extra_fwd: 1, extra_inv: 0, p_fwd: 2, p_inv_up: 4, p_inv_dn: 3, ord_pool: 0, extract_d: true,  with_i4_sub: true },
            Cfg { name: "Late_OptB_full_dLive_pool4",   slot: 160, early: false, lo: 62, hi: 109, extra_fwd: 1, extra_inv: 0, p_fwd: 2, p_inv_up: 4, p_inv_dn: 3, ord_pool: 4, extract_d: true,  with_i4_sub: true },
            Cfg { name: "Late_OptB_full_Arot_pool4",    slot: 160, early: false, lo: 62, hi: 109, extra_fwd: 0, extra_inv: 0, p_fwd: 3, p_inv_up: 4, p_inv_dn: 4, ord_pool: 4, extract_d: false, with_i4_sub: true },
            Cfg { name: "Late_OptB_cons_cwLive_dLive",  slot: 160, early: false, lo: 62, hi: 109, extra_fwd: 2, extra_inv: 1, p_fwd: 1, p_inv_up: 3, p_inv_dn: 2, ord_pool: 0, extract_d: true,  with_i4_sub: true },
            // --- LATE ENDGAME with lo = 1 (s = 235, ENV = 14, includes LB = 1 / DONE!) ---
            Cfg { name: "Late_End_lo1_OptB_dLive",      slot: 235, early: false, lo: 1, hi: 40, extra_fwd: 1, extra_inv: 0, p_fwd: 2, p_inv_up: 4, p_inv_dn: 3, ord_pool: 0, extract_d: true,  with_i4_sub: true },
        ];

        eprintln!("\n=== STOCK-SIMULATOR MEASUREMENTS: f.value & i.value @ Option B (Delta=10, Cap=790 Q) ===");
        eprintln!("{:<28} | {:>4} {:>4} | {:>5} {:>5} | {:>9} {:>9} | {:>9} {:>9} | {:>5}",
            "Config", "M", "Ord", "PkFwd", "PkInv", "Fwd_T", "Fwd_T/m", "Inv_T", "Inv_T/m", "Shots");

        let mut rng = Rng(0x2026_1209_B301_0001);
        for cfg in &cfgs {
            let env = T1A5_ENV_267[cfg.slot];
            let spec_fwd = ValLadderSpec {
                env, lo: cfg.lo, hi: cfg.hi, early: cfg.early, delta: 10,
                p_clean_up: cfg.p_fwd, p_clean_down: cfg.p_fwd, ord_pool_cap: 0,
            };
            let spec_inv = ValLadderSpec {
                env, lo: cfg.lo, hi: cfg.hi, early: cfg.early, delta: 10,
                p_clean_up: cfg.p_inv_up, p_clean_down: cfg.p_inv_dn, ord_pool_cap: cfg.ord_pool,
            };

            // Measure forward peak independently at exact Phase-B wire budget
            let mut bf = B::new();
            let ff = PhaseBFrame::alloc(&mut bf, 10, cfg.extra_fwd);
            let cs_f = if cfg.early { Some(bf.alloc()) } else { None };
            let tf0 = bf.tof;
            let _rf = if cfg.with_i4_sub {
                fwd_value_ladder(&mut bf, &ff.x_core, &ff.y_core, &ff.la_delta, &ff.diff, ff.a1, cs_f, &ff.dy, &spec_fwd)
            } else {
                fwd_value_ladder_on_lb(&mut bf, &ff.x_core, &ff.y_core, &ff.la_delta, ff.a1, cs_f, &ff.dy, &spec_fwd)
            };
            let fwd_tof = bf.tof - tf0;
            let peak_fwd = bf.peak;
            assert!(peak_fwd <= 790, "{}: forward peak {} > 790 Q!", cfg.name, peak_fwd);

            // Build paired forward + inverse circuit in a single builder to verify exact round-trip & phase=0!
            // Keep a separate `c_seam_ref` wire in Early, copy it into `c_seam_fwd` (consumed by f.value),
            // then pass `c_seam_ref` into `i.value` (preserved!).
            let mut b = B::new();
            let fr = PhaseBFrame::alloc(&mut b, 10, cfg.extra_inv);
            let cs_ref = if cfg.early { Some(b.alloc()) } else { None };
            let mut persist = fr.persistent_ids();
            if let Some(q) = cs_ref { persist.insert(q.0); }

            // Allocate a separate copy of `c_seam` only for Forward so `cs_ref` survives to Inverse.
            let cs_copy = if let Some(q) = cs_ref {
                let c = b.alloc();
                b.cx(q, c);
                Some(c)
            } else { None };

            let op_fwd_start = b.ops.len();
            let recs = if cfg.with_i4_sub {
                fwd_value_ladder(&mut b, &fr.x_core, &fr.y_core, &fr.la_delta, &fr.diff, fr.a1, cs_copy, &fr.dy, &spec_fwd)
            } else {
                fwd_value_ladder_on_lb(&mut b, &fr.x_core, &fr.y_core, &fr.la_delta, fr.a1, cs_copy, &fr.dy, &spec_fwd)
            };
            let op_fwd_end = b.ops.len();

            // Reset peak tracker so we measure inverse peak strictly on the inverse block!
            b.peak = b.live;
            let op_inv_start = b.ops.len();
            let ti0 = b.tof;
            let d_q = if cfg.with_i4_sub {
                inv_value_ladder(&mut b, &fr.x_core, &fr.y_core, &fr.la_delta, &fr.diff, fr.a1, cs_ref, &fr.dy, &recs, cfg.extract_d, None, &spec_inv)
            } else {
                inv_value_ladder_on_lb(&mut b, &fr.x_core, &fr.y_core, &fr.la_delta, fr.a1, cs_ref, &fr.dy, &recs, cfg.extract_d, None, &spec_inv)
            };
            let inv_tof = b.tof - ti0;
            let peak_inv = b.peak;
            let op_inv_end = b.ops.len();
            assert!(peak_inv <= 790, "{}: inverse peak {} > 790 Q!", cfg.name, peak_inv);

            if let Some(dq) = d_q { persist.insert(dq.0); }

            // Simulate 4 rounds x 64 = 256 random shots in the STOCK Simulator!
            let w_x = spec_fwd.w_x();
            let w_y = spec_fwd.w_y();
            let l_tot = spec_fwd.total_len();
            let m_len = spec_fwd.masked_len();
            let mut sim_fwd_t_tot = 0u64;
            let mut sim_inv_t_tot = 0u64;
            let n_rounds = 4usize;

            for round in 0..n_rounds {
                let mut h = sha3::Shake256::default();
                h.update(b"t1a5-val-stock-sim");
                h.update(cfg.name.as_bytes());
                h.update(&[round as u8]);
                let mut xof = h.finalize_xof();
                let nbits = 20_000 + b.ops.len();
                let mut sim = Simulator::new(b.width() as usize, nbits, &mut xof);

                let mut x_init = vec![U256::ZERO; 64];
                let mut y_init = vec![U256::ZERO; 64];
                let mut lb_init = vec![0usize; 64];
                let mut la_init = vec![0usize; 64];
                let mut a1_init = vec![0u8; 64];
                let mut cs_init = vec![0u8; 64];
                let mut dy_init = vec![U256::ZERO; 64];

                for sh in 0..64usize {
                    let xv = rng.rand_u256(w_x);
                    let yv = rng.rand_u256(w_y);
                    let lb = if sh == 0 { cfg.lo } else if sh == 1 { cfg.hi }
                        else { cfg.lo + (rng.next() as usize % (cfg.hi - cfg.lo + 1)) };
                    let diff_v = (rng.next() as usize) % 24;
                    let la = lb + diff_v;
                    let a1v = (sh & 1) as u8;
                    let csv = if cfg.early { ((sh >> 1) & 1) as u8 } else { 0 };
                    let dyv = rng.rand_u256(256);

                    x_init[sh] = xv;
                    y_init[sh] = yv;
                    lb_init[sh] = lb;
                    la_init[sh] = la;
                    a1_init[sh] = a1v;
                    cs_init[sh] = csv;
                    dy_init[sh] = dyv;

                    for i in 0..w_x { if xv.bit(i) { sim.qubits[fr.x_core[i].0 as usize] |= 1u64 << sh; } }
                    for i in 0..w_y { if yv.bit(i) { sim.qubits[fr.y_core[i].0 as usize] |= 1u64 << sh; } }
                    for i in 0..256 { if dyv.bit(i) { sim.qubits[fr.dy[i].0 as usize] |= 1u64 << sh; } }

                    let la_d = if cfg.with_i4_sub {
                        (la as isize - env as isize).rem_euclid(64) as usize
                    } else {
                        (lb as isize - env as isize).rem_euclid(64) as usize
                    };
                    let df = (la as isize - lb as isize).rem_euclid(64) as usize;
                    for bit in 0..6 {
                        if ((la_d >> bit) & 1) == 1 { sim.qubits[fr.la_delta[bit].0 as usize] |= 1u64 << sh; }
                        if ((df >> bit) & 1) == 1 { sim.qubits[fr.diff[bit].0 as usize] |= 1u64 << sh; }
                    }
                    if a1v == 1 { sim.qubits[fr.a1.0 as usize] |= 1u64 << sh; }
                    if let Some(q) = cs_ref {
                        if csv == 1 { sim.qubits[q.0 as usize] |= 1u64 << sh; }
                    }
                }

                // Prefix setup (copy cs_ref -> cs_copy)
                sim.apply_iter(b.ops[..op_fwd_start].iter());
                let st0 = sim.stats.toffoli_gates;
                // Forward ladder
                sim.apply_iter(b.ops[op_fwd_start..op_fwd_end].iter());
                let st1 = sim.stats.toffoli_gates;
                sim_fwd_t_tot += (st1 - st0) / 64;

                // Check forward value against independent U256 arithmetic reference!
                let mut exp_borrow = vec![0u8; 64];
                for sh in 0..64usize {
                    let mut got_x = U256::ZERO;
                    for i in 0..w_x {
                        if ((sim.qubits[fr.x_core[i].0 as usize] >> sh) & 1) == 1 {
                            got_x.set_bit(i, true);
                        }
                    }
                    // Verify Y_core and dy untouched at forward boundary!
                    for i in 0..w_y {
                        assert_eq!(((sim.qubits[fr.y_core[i].0 as usize] >> sh) & 1) == 1, y_init[sh].bit(i),
                            "{} round {} shot {}: Y_core[{}] mutated by fwd", cfg.name, round, sh, i);
                    }
                    for i in 0..256 {
                        assert_eq!(((sim.qubits[fr.dy[i].0 as usize] >> sh) & 1) == 1, dy_init[sh].bit(i),
                            "{} round {} shot {}: dy[{}] corrupted by fwd", cfg.name, round, sh, i);
                    }

                    // Active bit range in X_core: `p0 .. w_x` (len `n_act = w_x - p0`)
                    let p0 = if cfg.early { 257 - lb_init[sh] } else { w_x - lb_init[sh] };
                    let n_act = w_x - p0;
                    let mask_act = (U256::from(1u64) << n_act) - U256::from(1u64);
                    let a_slice = (x_init[sh] >> p0) & mask_act;
                    // Y_core slice with virtual MSB `1` at bit `n_act - 1`:
                    let mut b_slice = (y_init[sh] >> p0) & mask_act;
                    b_slice.set_bit(n_act - 1, true);

                    let cs_u = U256::from(cs_init[sh] as u64);
                    let sub_rhs = b_slice + cs_u;
                    let borrow = u8::from(sub_rhs > a_slice);
                    exp_borrow[sh] = borrow;

                    let mut want_x = x_init[sh];
                    if a1_init[sh] == 1 {
                        let diff_slice = a_slice.wrapping_sub(sub_rhs) & mask_act;
                        // Replace bits `p0 .. w_x` with `diff_slice`
                        want_x = (want_x & !(mask_act << p0)) | (diff_slice << p0);
                        // Clear/flip wrapped MSB `X_core[0]` by `a1 & borrow`
                        if borrow == 1 {
                            let cur0 = want_x.bit(0);
                            want_x.set_bit(0, !cur0);
                        }
                    }
                    assert_eq!(got_x, want_x,
                        "{} round {} shot {}: fwd value mismatch (lb={} p0={} a1={} cs={})",
                        cfg.name, round, sh, lb_init[sh], p0, a1_init[sh], cs_init[sh]);
                }

                // Inverse ladder
                let st2 = sim.stats.toffoli_gates;
                sim.apply_iter(b.ops[op_inv_start..op_inv_end].iter());
                let st3 = sim.stats.toffoli_gates;
                sim_inv_t_tot += (st3 - st2) / 64;

                // Check exact restoration, exact `d`, exact `phase == 0`, and zero scratch leaks!
                assert_eq!(sim.phase, 0, "{} round {}: phase error {:016x}", cfg.name, round, sim.phase);
                for q in 0..b.width() {
                    if !persist.contains(&q) {
                        assert_eq!(sim.qubits[q as usize], 0, "{} round {}: scratch q{} dirty", cfg.name, round, q);
                    }
                }
                for sh in 0..64usize {
                    for i in 0..w_x {
                        assert_eq!(((sim.qubits[fr.x_core[i].0 as usize] >> sh) & 1) == 1, x_init[sh].bit(i),
                            "{} round {} shot {}: X_core[{}] not restored", cfg.name, round, sh, i);
                    }
                    for i in 0..w_y {
                        assert_eq!(((sim.qubits[fr.y_core[i].0 as usize] >> sh) & 1) == 1, y_init[sh].bit(i),
                            "{} round {} shot {}: Y_core[{}] not restored", cfg.name, round, sh, i);
                    }
                    for i in 0..256 {
                        assert_eq!(((sim.qubits[fr.dy[i].0 as usize] >> sh) & 1) == 1, dy_init[sh].bit(i),
                            "{} round {} shot {}: dy[{}] not restored", cfg.name, round, sh, i);
                    }
                    if let Some(q) = cs_ref {
                        assert_eq!(((sim.qubits[q.0 as usize] >> sh) & 1) as u8, cs_init[sh],
                            "{} round {} shot {}: c_seam corrupted", cfg.name, round, sh);
                    }
                    if let Some(dq) = d_q {
                        let got_d = ((sim.qubits[dq.0 as usize] >> sh) & 1) as u8;
                        assert_eq!(got_d, a1_init[sh] & exp_borrow[sh],
                            "{} round {} shot {}: d mismatch", cfg.name, round, sh);
                    }
                }
            }

            let ord_len = l_tot - m_len;
            let avg_fwd = sim_fwd_t_tot as f64 / n_rounds as f64;
            let avg_inv = sim_inv_t_tot as f64 / n_rounds as f64;
            assert_eq!(avg_fwd as u64, fwd_tof);
            assert_eq!(avg_inv as u64, inv_tof);
            // Subtract ordinary lanes (`2 T/ord` fwd; `3 T/ord` inv minus `ord_pool` saves, minus `1` for virtual-1 top),
            // `x0`/`d` (`1` fwd, `1+extract_d` inv), and `18 T` if `with_i4_sub`:
            let i4_t = if cfg.with_i4_sub { 18.0 } else { 0.0 };
            let fwd_ord_base = 2.0 * (ord_len as f64) + 1.0 + i4_t;
            let inv_ord_base = (3.0 * (ord_len as f64) - 1.0 - (cfg.ord_pool.min(ord_len.saturating_sub(1)) as f64))
                + (1.0 + usize::from(cfg.extract_d) as f64) + i4_t;
            let fwd_rate = (avg_fwd - fwd_ord_base) / (m_len as f64);
            let inv_rate = (avg_inv - inv_ord_base) / (m_len as f64);

            eprintln!("{:<28} | {:>4} {:>4} | {:>5} {:>5} | {:>9.0} {:>9.2} | {:>9.0} {:>9.2} | {:>5}",
                cfg.name, m_len, ord_len, peak_fwd, peak_inv, avg_fwd, fwd_rate, avg_inv, inv_rate, 64 * n_rounds);
        }
    }

    /// Test & measure `f.cof` (Early & Late, including `DONE` on `s >= 211`) at the EXACT `790 Q`
    /// wire budget of `DELTA-SPEC.md`, verifying forward arithmetic against `U256` and round-trip
    /// phase=0 against `ref_inv_cof_ladder` (exact `t10j` zero-`seam_inject` contract).
    #[test]
    fn t1a5_fwd_cof_790q_stock_sim_measure() {
        struct Cfg {
            name: &'static str,
            slot: usize,
            early: bool,
            lo: usize,
            hi: usize,
            extra_fwd: usize, // 1 = d live (784/785); 0 = d ghosted (783/784); 2 = c_which+d
            p_fwd: usize,
            handle_done: bool,
        }

        let cfgs = [
            // Early f.cof (s = 60, ENV = 191, c_seam = None, M = 46 masked, L = 197 - 169 + ... )
            Cfg { name: "Early_fcof_OptB_dLive_p2",   slot: 60,  early: true,  lo: 168, hi: 213, extra_fwd: 1, p_fwd: 2, handle_done: false },
            Cfg { name: "Early_fcof_OptB_dGhost_p3",  slot: 60,  early: true,  lo: 168, hi: 213, extra_fwd: 0, p_fwd: 3, handle_done: false },
            Cfg { name: "Early_fcof_Cons_cw_d_p1",    slot: 60,  early: true,  lo: 168, hi: 213, extra_fwd: 2, p_fwd: 1, handle_done: false },
            Cfg { name: "Early_fcof_Full64_dLive_p2", slot: 60,  early: true,  lo: 160, hi: 223, extra_fwd: 1, p_fwd: 2, handle_done: false },
            Cfg { name: "Early_fcof_Full64_dGhost_p3",slot: 60,  early: true,  lo: 160, hi: 223, extra_fwd: 0, p_fwd: 3, handle_done: false },
            // Late f.cof (s = 160, ENV = 85, c_seam = Some, M = 46 masked)
            Cfg { name: "Late_fcof_OptB_dLive_p2",    slot: 160, early: false, lo: 62,  hi: 107, extra_fwd: 1, p_fwd: 2, handle_done: false },
            Cfg { name: "Late_fcof_OptB_dGhost_p3",   slot: 160, early: false, lo: 62,  hi: 107, extra_fwd: 0, p_fwd: 3, handle_done: false },
            Cfg { name: "Late_fcof_Cons_cw_d_p1",     slot: 160, early: false, lo: 62,  hi: 107, extra_fwd: 2, p_fwd: 1, handle_done: false },
            Cfg { name: "Late_fcof_Full64_dLive_p2",  slot: 160, early: false, lo: 54,  hi: 117, extra_fwd: 1, p_fwd: 2, handle_done: false },
            Cfg { name: "Late_fcof_Full64_dGhost_p3", slot: 160, early: false, lo: 54,  hi: 117, extra_fwd: 0, p_fwd: 3, handle_done: false },
            // Late endgame with DONE (s = 235, ENV = 14, LA_drot = 0 DONE shots included!)
            Cfg { name: "Late_fcof_DONE_OptB_dLive",  slot: 235, early: false, lo: 1,   hi: 44,  extra_fwd: 1, p_fwd: 2, handle_done: true  },
        ];

        eprintln!("\n=== STOCK-SIMULATOR MEASUREMENTS: f.cof (Early & Late) @ Option B (Delta=10, Cap=790 Q) ===");
        eprintln!("{:<28} | {:>4} {:>4} | {:>5} | {:>9} {:>9} | {:>5}",
            "Config", "M", "Ord", "PkFwd", "Fwd_T", "Fwd_T/m", "Shots");

        let mut rng = Rng(0x2026_1209_B302_0002);
        for cfg in &cfgs {
            let env = T1A5_ENV_267[cfg.slot];
            let spec = CofLadderSpec {
                env, lo: cfg.lo, hi: cfg.hi, early: cfg.early, delta: 10,
                p_clean: cfg.p_fwd, allow_hi_plus_one: false, handle_done: cfg.handle_done,
            };

            // 1. Standalone peak measurement at exact 790 Q budget
            let mut bf = B::new();
            let ff = PhaseBFrame::alloc(&mut bf, 10, cfg.extra_fwd);
            let cs_f = if !cfg.early { Some(bf.alloc()) } else { None };
            let tf0 = bf.tof;
            let _rf = fwd_cof_ladder(&mut bf, &ff.x_core, &ff.y_core, &ff.la_delta, ff.a1, cs_f, &ff.dy, &spec);
            let fwd_tof = bf.tof - tf0;
            let peak_fwd = bf.peak;
            assert!(peak_fwd <= 790, "{}: f.cof peak {} > 790 Q!", cfg.name, peak_fwd);

            // 2. Paired forward + ref inverse check in stock Simulator
            let mut b = B::new();
            let fr = PhaseBFrame::alloc(&mut b, 10, 0);
            let cs_ref = if !cfg.early { Some(b.alloc()) } else { None };
            let mut persist = fr.persistent_ids();
            if let Some(q) = cs_ref { persist.insert(q.0); }
            let cs_copy = if let Some(q) = cs_ref {
                let c = b.alloc();
                b.cx(q, c);
                Some(c)
            } else { None };

            let op_fwd_start = b.ops.len();
            let recs = fwd_cof_ladder(&mut b, &fr.x_core, &fr.y_core, &fr.la_delta, fr.a1, cs_copy, &fr.dy, &spec);
            let op_fwd_end = b.ops.len();
            ref_inv_cof_ladder(&mut b, &fr.x_core, &fr.y_core, &fr.la_delta, fr.a1, cs_ref, &fr.dy, &recs, 4, &spec);

            let w_x = spec.w_x();
            let w_y = spec.w_y();
            let l_tot = spec.total_len();
            let m_len = spec.masked_len();
            let p_start = spec.phys_start();
            let n_rounds = 4usize;
            let mut sim_fwd_t_tot = 0u64;

            for round in 0..n_rounds {
                let mut h = sha3::Shake256::default();
                h.update(b"t1a5-fcof-stock-sim");
                h.update(cfg.name.as_bytes());
                h.update(&[round as u8]);
                let mut xof = h.finalize_xof();
                let mut sim = Simulator::new(b.width() as usize, 20_000 + b.ops.len(), &mut xof);

                let mut x_init = vec![U256::ZERO; 64];
                let mut y_init = vec![U256::ZERO; 64];
                let mut la_init = vec![0usize; 64];
                let mut a1_init = vec![0u8; 64];
                let mut cs_init = vec![0u8; 64];
                let mut dy_init = vec![U256::ZERO; 64];

                for sh in 0..64usize {
                    let xv = rng.rand_u256(w_x);
                    let yv = rng.rand_u256(w_y);
                    let is_done = cfg.handle_done && (sh % 8 == 0);
                    let la = if is_done {
                        0
                    } else if sh == 1 {
                        cfg.lo
                    } else if sh == 2 {
                        cfg.hi
                    } else {
                        cfg.lo + (rng.next() as usize % (cfg.hi - cfg.lo + 1))
                    };
                    let a1v = if is_done { 0 } else { (sh & 1) as u8 };
                    let csv = if !cfg.early { ((sh >> 1) & 1) as u8 } else { 0 };
                    let dyv = rng.rand_u256(256);

                    x_init[sh] = xv;
                    y_init[sh] = yv;
                    la_init[sh] = la;
                    a1_init[sh] = a1v;
                    cs_init[sh] = csv;
                    dy_init[sh] = dyv;

                    for i in 0..w_x { if xv.bit(i) { sim.qubits[fr.x_core[i].0 as usize] |= 1u64 << sh; } }
                    for i in 0..w_y { if yv.bit(i) { sim.qubits[fr.y_core[i].0 as usize] |= 1u64 << sh; } }
                    for i in 0..256 { if dyv.bit(i) { sim.qubits[fr.dy[i].0 as usize] |= 1u64 << sh; } }
                    let la_d = spec.key_for_la(la);
                    for bit in 0..6 {
                        if ((la_d >> bit) & 1) == 1 { sim.qubits[fr.la_delta[bit].0 as usize] |= 1u64 << sh; }
                    }
                    if a1v == 1 { sim.qubits[fr.a1.0 as usize] |= 1u64 << sh; }
                    if let Some(q) = cs_ref {
                        if csv == 1 { sim.qubits[q.0 as usize] |= 1u64 << sh; }
                    }
                }

                sim.apply_iter(b.ops[..op_fwd_start].iter());
                let st0 = sim.stats.toffoli_gates;
                sim.apply_iter(b.ops[op_fwd_start..op_fwd_end].iter());
                let st1 = sim.stats.toffoli_gates;
                sim_fwd_t_tot += (st1 - st0) / 64;

                // Verify forward arithmetic against bit-reversed U256 integer addition!
                for sh in 0..64usize {
                    let mut got_y = U256::ZERO;
                    for i in 0..w_y {
                        if ((sim.qubits[fr.y_core[i].0 as usize] >> sh) & 1) == 1 {
                            got_y.set_bit(i, true);
                        }
                    }
                    // X_core & dy untouched
                    for i in 0..w_x {
                        assert_eq!(((sim.qubits[fr.x_core[i].0 as usize] >> sh) & 1) == 1, x_init[sh].bit(i));
                    }
                    for i in 0..256 {
                        assert_eq!(((sim.qubits[fr.dy[i].0 as usize] >> sh) & 1) == 1, dy_init[sh].bit(i));
                    }

                    let mut want_y = y_init[sh];
                    if a1_init[sh] == 1 {
                        let k = la_init[sh] - cfg.lo;
                        let n_act = l_tot - k;
                        let mut ta_int = U256::ZERO;
                        let mut tb_int = U256::ZERO;
                        for u in 0..n_act {
                            let phys = p_start - (k + u);
                            if y_init[sh].bit(phys) { ta_int.set_bit(u, true); }
                            if x_init[sh].bit(phys) { tb_int.set_bit(u, true); }
                        }
                        let mask_act = (U256::from(1u64) << n_act) - U256::from(1u64);
                        let sum = ta_int.wrapping_add(tb_int).wrapping_add(U256::from(cs_init[sh] as u64)) & mask_act;
                        for u in 0..n_act {
                            let phys = p_start - (k + u);
                            want_y.set_bit(phys, sum.bit(u));
                        }
                    }
                    assert_eq!(got_y, want_y,
                        "{} round {} shot {}: f.cof mismatch (la={} a1={} cs={})",
                        cfg.name, round, sh, la_init[sh], a1_init[sh], cs_init[sh]);
                }

                // Inverse check
                sim.apply_iter(b.ops[op_fwd_end..].iter());
                assert_eq!(sim.phase, 0, "{} round {}: phase error {:016x}", cfg.name, round, sim.phase);
                for q in 0..b.width() {
                    if !persist.contains(&q) {
                        assert_eq!(sim.qubits[q as usize], 0, "{} round {}: scratch q{} dirty", cfg.name, round, q);
                    }
                }
                for sh in 0..64usize {
                    for i in 0..w_y {
                        assert_eq!(((sim.qubits[fr.y_core[i].0 as usize] >> sh) & 1) == 1, y_init[sh].bit(i));
                    }
                    if let Some(q) = cs_ref {
                        assert_eq!(((sim.qubits[q.0 as usize] >> sh) & 1) as u8, cs_init[sh]);
                    }
                }
            }

            let ord_len = l_tot - m_len;
            let avg_fwd = sim_fwd_t_tot as f64 / n_rounds as f64;
            assert_eq!(avg_fwd as u64, fwd_tof);
            let fwd_rate = (avg_fwd - 2.0 * (ord_len as f64)) / (m_len as f64);
            eprintln!("{:<28} | {:>4} {:>4} | {:>5} | {:>9.0} {:>9.2} | {:>5}",
                cfg.name, m_len, ord_len, peak_fwd, avg_fwd, fwd_rate, 64 * n_rounds);
        }
    }

    /// Measure exact `046cfc2d` post-pass (`truth_simplify` + `classical_wide` + `cond_pass` +
    /// `frontier_rewrite` + `lease_pass`) effect on our `f.value + i.value` and `f.cof` blocks,
    /// verifying identical semantics and `phase == 0` in the stock `Simulator` AFTER post-passes!
    #[test]
    fn t1a5_postpass_exactness_and_savings() {
        let env = T1A5_ENV_267[60];
        let spec_fwd = ValLadderSpec {
            env, lo: 168, hi: 215, early: true, delta: 10,
            p_clean_up: 2, p_clean_down: 2, ord_pool_cap: 0,
        };
        let spec_inv = ValLadderSpec {
            env, lo: 168, hi: 215, early: true, delta: 10,
            p_clean_up: 4, p_clean_down: 3, ord_pool_cap: 4,
        };
        let mut b = B::new();
        let fr = PhaseBFrame::alloc(&mut b, 10, 0);
        let cs_ref = b.alloc();
        // Declare all persistent input registers so `truth_simplify` treats them as opaque inputs, not |0>!
        let mut inp_regs: Vec<QubitId> = Vec::new();
        inp_regs.extend_from_slice(&fr.x_core);
        inp_regs.extend_from_slice(&fr.y_core);
        inp_regs.extend_from_slice(&fr.ext);
        inp_regs.extend_from_slice(&fr.tmp);
        inp_regs.extend_from_slice(&fr.dy);
        inp_regs.push(fr.par);
        inp_regs.extend_from_slice(&fr.la_delta);
        inp_regs.extend_from_slice(&fr.diff);
        inp_regs.push(fr.a1);
        inp_regs.push(cs_ref);
        b.declare_qubits(0, &inp_regs);

        let cs_copy = b.alloc();
        b.cx(cs_ref, cs_copy);
        let recs = fwd_value_ladder(&mut b, &fr.x_core, &fr.y_core, &fr.la_delta, &fr.diff, fr.a1, Some(cs_copy), &fr.dy, &spec_fwd);
        let d_q = inv_value_ladder(&mut b, &fr.x_core, &fr.y_core, &fr.la_delta, &fr.diff, fr.a1, Some(cs_ref), &fr.dy, &recs, true, None, &spec_inv).unwrap();
        b.declare_qubits(1, &[d_q]);

        let raw_ops = b.ops.clone();
        let raw_c = expected_tof(&raw_ops);

        let mut ops = raw_ops.clone();
        super::super::cancel_adjacent_ccx(&mut ops);
        for _ in 0..8 {
            let prev = expected_tof(&ops);
            ops = super::super::truth_simplify::simplify_products(ops);
            if expected_tof(&ops) == prev { break; }
        }
        ops = super::super::classical_wide::simplify_products(ops);
        ops = super::super::cond_pass::run_with(ops, "mfsur");
        ops = super::super::frontier_rewrite::apply(ops);
        ops = super::super::lease_pass::run(ops);
        let post_c = expected_tof(&ops);
        let (nq_post, nb_post, _, _) = crate::circuit::analyze_ops(ops.iter());

        // Verify post-passed ops on 64 random shots in stock Simulator!
        let mut rng = Rng(0x2026_1209_9057_AA55);
        let mut h = sha3::Shake256::default();
        h.update(b"t1a5-postpass-val");
        let mut xof = h.finalize_xof();
        let mut sim = Simulator::new(nq_post as usize, (nb_post as usize).max(20_000), &mut xof);
        let mut persist = fr.persistent_ids();
        persist.insert(cs_ref.0);
        persist.insert(d_q.0);

        let mut x_init = vec![U256::ZERO; 64];
        for sh in 0..64usize {
            let xv = rng.rand_u256(247);
            let yv = rng.rand_u256(246);
            let lb = 168 + (rng.next() as usize % 48);
            let la = lb + (rng.next() as usize % 20);
            x_init[sh] = xv;
            for i in 0..247 { if xv.bit(i) { sim.qubits[fr.x_core[i].0 as usize] |= 1u64 << sh; } }
            for i in 0..246 { if yv.bit(i) { sim.qubits[fr.y_core[i].0 as usize] |= 1u64 << sh; } }
            let la_d = (la as isize - env as isize).rem_euclid(64) as usize;
            let df = (la as isize - lb as isize).rem_euclid(64) as usize;
            for bit in 0..6 {
                if ((la_d >> bit) & 1) == 1 { sim.qubits[fr.la_delta[bit].0 as usize] |= 1u64 << sh; }
                if ((df >> bit) & 1) == 1 { sim.qubits[fr.diff[bit].0 as usize] |= 1u64 << sh; }
            }
            if (sh & 1) == 1 { sim.qubits[fr.a1.0 as usize] |= 1u64 << sh; }
            if ((sh >> 1) & 1) == 1 { sim.qubits[cs_ref.0 as usize] |= 1u64 << sh; }
        }
        sim.apply_iter(ops.iter());
        assert_eq!(sim.phase, 0, "post-pass phase error {:016x}", sim.phase);
        for q in 0..nq_post {
            if !persist.contains(&q) {
                assert_eq!(sim.qubits[q as usize], 0, "post-pass scratch q{} dirty", q);
            }
        }
        for sh in 0..64usize {
            for i in 0..247 {
                assert_eq!(((sim.qubits[fr.x_core[i].0 as usize] >> sh) & 1) == 1, x_init[sh].bit(i));
            }
        }
        eprintln!(
            "\n=== POST-PASS CHECK (Early f.value + i.value, s=60, M=48, Ord=88) ===\n  raw:  static={} exp={:.1} (nq={})\n  post: static={} exp={:.1} (nq={}) | sim_exec_avg={:.1} | 64/64 PASS, phase=0",
            raw_c.0, raw_c.1, b.width(), post_c.0, post_c.1, nq_post, sim.stats.toffoli_gates as f64 / 64.0
        );
    }

    /// Verify our exact `A_rot_top` theorem (`d == a1 & [B_top > A_rot_top]`) on 10,000 random
    /// `(A, B, LA, LB)` pairs across both Early and Late regimes (including `LB < 28` and ties!).
    #[test]
    fn t1a5_arot_d_theorem_exact() {
        let mut rng = Rng(0xA407_D000_7900_0001);
        for _ in 0..10_000 {
            let lb = 1 + (rng.next() as usize % 255);
            let e = rng.next() as usize % (257 - lb);
            let la = lb + e;
            // Random normalized A (bit len la) and B (bit len lb) with A >= B when la == lb
            let mut a = rng.rand_u256(la);
            a.set_bit(la - 1, true);
            let mut b = rng.rand_u256(lb);
            b.set_bit(lb - 1, true);
            if e == 0 && a < b {
                std::mem::swap(&mut a, &mut b);
            }
            let wc = lb.min(28);
            let a_top = (a >> (la - wc)).to::<u64>();
            let b_top = (b >> (lb - wc)).to::<u64>();
            let d = usize::from(b_top > a_top);
            // Simulate rotating X_core up by d (dropping bit la-1, shifting in next bit of A or random bit if la<=wc)
            let next_bit = if d == 1 {
                if la > wc { u64::from(a.bit(la - 1 - wc)) } else { rng.next() & 1 }
            } else { 0 };
            let mask_wc = (1u64 << wc) - 1;
            let a_rot_top = if d == 1 { ((a_top << 1) | next_bit) & mask_wc } else { a_top };
            let d_recomp = usize::from(b_top > a_rot_top);
            assert_eq!(d_recomp, d, "A_rot_top theorem failed: la={la} lb={lb} wc={wc} a_top={a_top:#x} b_top={b_top:#x}");
        }
    }

    /// Boundary-slot stress test across the full 267-slot Option B schedule:
    /// tests `s = 0` (`ord_len = 0` on `f.cof`), `s = 127` (last Early), `s = 128` (first Late),
    /// `s = 211` (first `DONE`), and `s = 266` (final slot, `lo = 1`, `ENV = 0`, `DONE`),
    /// including `Hmr(d_fwd, bit_d)` + `z_if(d_q, bit_d)` phase repair in `i.value` (`extract_d = true`
    /// and `extract_d = false`), asserting `Peak <= 790 Q` and `phase == 0` on every boundary!
    #[test]
    fn t1a5_boundary_slots_and_d_phase_repair() {
        let mut rng = Rng(0x2026_1209_ED6E_0267);
        // (slot, early, val_lo, val_hi, cof_lo, cof_hi, handle_done)
        let cases = [
            (0usize,   true,  225usize, 255usize, 255usize, 256usize, false),
            (1usize,   true,  224,      255,      246,      255,      false),
            (127usize, true,  96,       143,      96,       143,      false),
            (128usize, false, 96,       143,      96,       143,      false),
            (211usize, false, 1,        52,       1,        52,       true),
            (266usize, false, 1,        8,        1,        8,        true),
            (266usize, false, 1,        1,        1,        2,        true), // degenerate LB === 1!
        ];

        for &(slot, early, vlo, vhi, clo, chi, handle_done) in &cases {
            let env = T1A5_ENV_267[slot];
            // 1. f.value + i.value with live `Hmr(d_fwd, bit_d)` phase cancellation check (both extract_d modes)
            for &extract_d in &[true, false] {
                let spec_f = ValLadderSpec {
                    env, lo: vlo, hi: vhi, early, delta: 10,
                    p_clean_up: 2, p_clean_down: 2, ord_pool_cap: 0,
                };
                let spec_i = ValLadderSpec {
                    env, lo: vlo, hi: vhi, early, delta: 10,
                    p_clean_up: 4, p_clean_down: if extract_d { 3 } else { 4 },
                    ord_pool_cap: 4,
                };
                let mut b = B::new();
                let fr = PhaseBFrame::alloc(&mut b, 10, 0);
                let cs_ref = if early { Some(b.alloc()) } else { None };
                let mut persist = fr.persistent_ids();
                if let Some(q) = cs_ref { persist.insert(q.0); }

                // Simulate `d_fwd` pre-initialized to the true `a1 & borrow_out` (tested by ghosting `d_fwd`
                // into `bit_d` and letting `i.value` cancel its phase via `z_if`!).
                let d_fwd = b.alloc();
                let bit_d = b.fresh_bits(1)[0];
                b.hmr_to(d_fwd, bit_d);
                b.free(d_fwd);

                let cs_copy = if let Some(q) = cs_ref {
                    let c = b.alloc();
                    b.cx(q, c);
                    Some(c)
                } else { None };
                let recs = fwd_value_ladder(&mut b, &fr.x_core, &fr.y_core, &fr.la_delta, &fr.diff, fr.a1, cs_copy, &fr.dy, &spec_f);
                b.peak = b.live;
                let d_q = inv_value_ladder(&mut b, &fr.x_core, &fr.y_core, &fr.la_delta, &fr.diff, fr.a1, cs_ref, &fr.dy, &recs, extract_d, Some(bit_d), &spec_i);
                assert!(b.peak <= 790, "slot {slot} extract_d={extract_d}: inv peak {} > 790", b.peak);
                if let Some(dq) = d_q { persist.insert(dq.0); }

                let mut h = sha3::Shake256::default();
                h.update(b"t1a5-boundary-val");
                h.update(&[slot as u8, u8::from(extract_d)]);
                let mut xof = h.finalize_xof();
                let mut sim = Simulator::new(b.width() as usize, 20_000 + b.ops.len(), &mut xof);
                let w_x = spec_f.w_x();
                let w_y = spec_f.w_y();

                let mut x_init = vec![U256::ZERO; 64];
                for sh in 0..64usize {
                    let xv = rng.rand_u256(w_x);
                    let yv = rng.rand_u256(w_y);
                    let lb = if sh == 0 { vlo } else if sh == 1 { vhi }
                        else { vlo + (rng.next() as usize % (vhi - vlo + 1)) };
                    let la = lb + (rng.next() as usize % 16);
                    let a1v = (sh & 1) as u8;
                    let csv = if early { ((sh >> 1) & 1) as u8 } else { 0 };
                    x_init[sh] = xv;
                    // Compute exact expected `a1 & borrow_out` and load into `d_fwd`!
                    let p0 = if early { 257 - lb } else { w_x - lb };
                    let n_act = w_x - p0;
                    let mask_act = (U256::from(1u64) << n_act) - U256::from(1u64);
                    let a_slice = (xv >> p0) & mask_act;
                    let mut b_slice = (yv >> p0) & mask_act;
                    b_slice.set_bit(n_act - 1, true);
                    let borrow = u8::from(b_slice + U256::from(csv as u64) > a_slice);
                    if (a1v & borrow) == 1 {
                        sim.qubits[d_fwd.0 as usize] |= 1u64 << sh;
                    }
                    for i in 0..w_x { if xv.bit(i) { sim.qubits[fr.x_core[i].0 as usize] |= 1u64 << sh; } }
                    for i in 0..w_y { if yv.bit(i) { sim.qubits[fr.y_core[i].0 as usize] |= 1u64 << sh; } }
                    let la_d = (la as isize - env as isize).rem_euclid(64) as usize;
                    let df = (la as isize - lb as isize).rem_euclid(64) as usize;
                    for bit in 0..6 {
                        if ((la_d >> bit) & 1) == 1 { sim.qubits[fr.la_delta[bit].0 as usize] |= 1u64 << sh; }
                        if ((df >> bit) & 1) == 1 { sim.qubits[fr.diff[bit].0 as usize] |= 1u64 << sh; }
                    }
                    if a1v == 1 { sim.qubits[fr.a1.0 as usize] |= 1u64 << sh; }
                    if let Some(q) = cs_ref {
                        if csv == 1 { sim.qubits[q.0 as usize] |= 1u64 << sh; }
                    }
                }
                sim.apply_iter(b.ops.iter());
                assert_eq!(sim.phase, 0, "slot {slot} extract_d={extract_d}: d-ghost phase mismatch {:016x}", sim.phase);
                for q in 0..b.width() {
                    if !persist.contains(&q) {
                        assert_eq!(sim.qubits[q as usize], 0, "slot {slot}: scratch q{} dirty", q);
                    }
                }
                for sh in 0..64usize {
                    for i in 0..w_x {
                        assert_eq!(((sim.qubits[fr.x_core[i].0 as usize] >> sh) & 1) == 1, x_init[sh].bit(i));
                    }
                }
            }

            // 2. f.cof + ref_inv_cof at exact boundary slot (incl. s=0 ord_len=0 and s=266 DONE!)
            let cspec = CofLadderSpec {
                env, lo: clo, hi: chi, early, delta: 10,
                p_clean: 2, allow_hi_plus_one: false, handle_done,
            };
            let mut bf = B::new();
            let ff = PhaseBFrame::alloc(&mut bf, 10, 1); // d live
            let cs_f = if !early { Some(bf.alloc()) } else { None };
            let _rf = fwd_cof_ladder(&mut bf, &ff.x_core, &ff.y_core, &ff.la_delta, ff.a1, cs_f, &ff.dy, &cspec);
            assert!(bf.peak <= 790, "slot {slot} f.cof peak {} > 790", bf.peak);

            let mut b = B::new();
            let fr = PhaseBFrame::alloc(&mut b, 10, 0);
            let cs_ref = if !early { Some(b.alloc()) } else { None };
            let mut persist = fr.persistent_ids();
            if let Some(q) = cs_ref { persist.insert(q.0); }
            let cs_copy = if let Some(q) = cs_ref {
                let c = b.alloc();
                b.cx(q, c);
                Some(c)
            } else { None };
            let recs = fwd_cof_ladder(&mut b, &fr.x_core, &fr.y_core, &fr.la_delta, fr.a1, cs_copy, &fr.dy, &cspec);
            ref_inv_cof_ladder(&mut b, &fr.x_core, &fr.y_core, &fr.la_delta, fr.a1, cs_ref, &fr.dy, &recs, 4, &cspec);

            let mut h = sha3::Shake256::default();
            h.update(b"t1a5-boundary-cof");
            h.update(&[slot as u8]);
            let mut xof = h.finalize_xof();
            let mut sim = Simulator::new(b.width() as usize, 20_000 + b.ops.len(), &mut xof);
            let w_x = cspec.w_x();
            let w_y = cspec.w_y();
            let mut y_init = vec![U256::ZERO; 64];
            for sh in 0..64usize {
                let xv = rng.rand_u256(w_x);
                let yv = rng.rand_u256(w_y);
                let is_done = handle_done && (sh % 8 == 0);
                let la = if is_done { 0 } else if sh == 1 { clo } else if sh == 2 { chi }
                    else { clo + (rng.next() as usize % (chi - clo + 1)) };
                let a1v = if is_done { 0 } else { (sh & 1) as u8 };
                let csv = if !early { ((sh >> 1) & 1) as u8 } else { 0 };
                y_init[sh] = yv;
                for i in 0..w_x { if xv.bit(i) { sim.qubits[fr.x_core[i].0 as usize] |= 1u64 << sh; } }
                for i in 0..w_y { if yv.bit(i) { sim.qubits[fr.y_core[i].0 as usize] |= 1u64 << sh; } }
                let la_d = cspec.key_for_la(la);
                for bit in 0..6 {
                    if ((la_d >> bit) & 1) == 1 { sim.qubits[fr.la_delta[bit].0 as usize] |= 1u64 << sh; }
                }
                if a1v == 1 { sim.qubits[fr.a1.0 as usize] |= 1u64 << sh; }
                if let Some(q) = cs_ref {
                    if csv == 1 { sim.qubits[q.0 as usize] |= 1u64 << sh; }
                }
            }
            sim.apply_iter(b.ops.iter());
            assert_eq!(sim.phase, 0, "slot {slot} f.cof phase error {:016x}", sim.phase);
            for q in 0..b.width() {
                if !persist.contains(&q) {
                    assert_eq!(sim.qubits[q as usize], 0, "slot {slot} f.cof scratch q{} dirty", q);
                }
            }
            for sh in 0..64usize {
                for i in 0..w_y {
                    assert_eq!(((sim.qubits[fr.y_core[i].0 as usize] >> sh) & 1) == 1, y_init[sh].bit(i));
                }
            }
        }
        eprintln!("\n=== BOUNDARY-SLOT & d-PHASE REPAIR CHECK: 7/7 boundary configs (s=0,1,127,128,211,266,LB=1) x 192 shots = 1,344 shots PASS ===");
    }
}
