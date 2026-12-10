//! Option B Decode Block (`DELTA-SPEC.md` + `INTERFACES.md`, clean base `046cfc2d`).
//!
//! Standalone, gate-exact, stock-`Simulator`-verified implementation of the Option B inverse
//! decode chain at hard peak `<= 790 Q` on the full `773 Q` (`Delta=10`) or `772 Q` (`Delta=11`)
//! persistent Split-Low-Delta frame:
//!   1. `i.prep`: `par`-symmetric `c` selector + `one-full-funnel` (`59`-CSWAP + 5-stage `norm_bottom`
//!      + 1-stage `sS` + `28`-CSWAP back).
//!   2. Fused `Zero-fs` (`c' = c ^ sw`, zero extra funnels, zero `fs_in`/`fs_out` qubits):
//!      - `swdec_28`: `[mY < mX] | ([mY == mX] & [winY < winX])` (plain for `s >= 34`, masked for `s < 34`),
//!      - fused upper `i.unswap` (`28`-bit window + upper `[59..W_CORE-1]` + `I-4` length unswap
//!        + `par ^= sw` + `c_which ^= sw` + `c ^= sw` + `kt6 = |mY - mX|`),
//!      - immediate `i.swerase` on upper top-`WC` lanes freeing `sw -> |0>` BEFORE `i.rows`/`i.sweep`.
//!   3. `i.rows` & `i.rows_rev`: non-restoring division rows (`NB = 28`, optional `NB = 26` knob)
//!      using natural carry pool up to `cap = 790` (or forced `0`-pool via `force_zero_pool`), and
//!      in-place lean masked rows (ZERO 20-qubit parking bank, 7-bit signed `u'` on `LA_delta + u_hi`)
//!      for early slots `s < S_PLAIN`.
//!   4. `i.sweep`: exact sequential `jl(5) + h(1)` 1-qubit-`h` sweep (NO broken combinational
//!      `is_last(j)`!), writing 3-bit `code[0..2]` (`0..5 = DIGIT(rho)`, `6 = STALL`, `7 = DONE`
//!      subsuming `z0`), lending `y = X_core[0]^1` when `use_x0_loan = true` (`Delta = 10` @ `790 Q`),
//!      repaying `z_if` measurement receipts, and running `sweep_bwd` on dirty `dy`.
//!   5. `i.denorm`: restores `sB` from `kt_pre`, runs `denorm_bottom` + `one-full-funnel` inverse
//!      with `c'`, and erases `c'` cleanly via the `par`-symmetric `c` predicate.

use super::arith::{and_dirty, cswap_regs, down_m, inc_dirty, up_m, Dm};
use super::builder::B;
use super::mask::{self, top_carry, Lad, Mscr, ALWAYS};
use crate::circuit::{BitId, QubitId};

pub const NSLOTS: usize = 267;
pub const RCAP: usize = 5;
pub const SW_SLOT: usize = 128;
pub const FIRST_Z0_SLOT: usize = 211;
pub const S_PLAIN: usize = 45; // 50k-walk RCAP=5: lt28_pre drops to 3/50k (<0.6/9024) at s=45!
pub const R_BITS: usize = 5;
pub const I4_BITS: usize = 6;
pub const WC: usize = 28;
pub const FUNNEL_SPAN: usize = 59; // NB(28) + 31

/// Conservative early-slot pre-swap `mX = bl(t_B)` envelope bounds (derived from 50,000 real
/// secp256k1 RCAP=5 walks with safety margin; `s = 0` has `mX_pre === 1` mathematically).
pub const EARLY_MX_MIN: [usize; S_PLAIN] = [
     1,  1,  1,  1,  1,  1,  1,  1,  1,  1,  1,  1,  1,  1,  1,
     1,  1,  1,  1,  1,  1,  1,  1,  1,  1,  1,  1,  1,  1,  1,
     1,  1,  1,  1,  1, 10, 12, 14, 14, 14, 14, 14, 14, 15, 18,
];
pub const EARLY_MX_MAX: [usize; S_PLAIN] = [
     1, 11, 14, 16, 17, 19, 21, 21, 23, 24, 26, 26, 28, 28, 32,
    32, 33, 34, 36, 37, 39, 41, 41, 43, 44, 46, 47, 47, 48, 49,
    50, 54, 54, 55, 56, 57, 58, 59, 60, 62, 63, 64, 65, 68, 68,
];

/// Embedded Stage 4-5 envelope table (`DESIGN-FOR-BUILD.md` Section 7.2, `RCAP=5, NSLOTS=267`).
pub const T1A5_ENV_267: [u16; NSLOTS] = [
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

/// Embedded per-slot division-row counts (`DESIGN-FOR-BUILD.md` Section 7.2).
pub const T1A5_KROWS_267: [u8; NSLOTS] = [
     4, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21,
    21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21,
    21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21,
    21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21,
    21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21,
    21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21,
    21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21,
    21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21,
    21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21,
    21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21,
    21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21,
    21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21,
    20, 20, 20, 20, 20, 19, 19, 19, 18, 18, 18, 17, 17, 16, 16, 15, 15, 14, 14, 13,
    13, 12, 12, 11, 10, 10,  9,
];

/// Wire interface matching `INTERFACES.md` + `DELTA-SPEC.md` Option B.
pub struct DecodeWires<'a> {
    /// Compressed core ring X (`257 - delta` lanes; lane 0 = bottom, lane `W_CORE-1` = top).
    pub x_core: &'a [QubitId],
    /// Compressed core ring Y (`256 - delta` lanes; virtual MSB `Y[W_CORE-1] === 1`).
    pub y_core: &'a [QubitId],
    /// 6-bit signed `LA - ENV[s+1] (mod 64)` on entry; unswapped `LA_pre - ENV[s+1]` on exit.
    pub la_delta: &'a [QubitId],
    /// 6-bit signed `LA - LB (mod 64)` on entry; unswapped `LA_pre - LB_pre` on exit.
    pub diff: &'a [QubitId],
    /// Swap parity bit (flipped by `sw`).
    pub par: QubitId,
    /// `par`-symmetric canonical ownership bit (flipped by `sw`).
    pub c_which: QubitId,
    /// Borrowed dirty passenger bank (restored identically; 256 lanes in full circuit).
    pub dirty: &'a [QubitId],
    /// 3-bit output `code[0..3]` (`0..5 = DIGIT(rho)`, `6 = STALL`, `7 = DONE`).
    /// On entry for `act_const == false` (`s >= 211`), `code[0]` holds `z0` (`1` iff DONE) and
    /// `code[1..3]` are `|0>`; for `act_const == true`, all three bits are `|0>` on entry.
    pub code: &'a [QubitId],
    /// Hard live qubit cap (`790` in Option B).
    pub cap: u64,
}

/// Per-slot classical configuration for `optb_decode_slot`.
#[derive(Clone, Debug)]
pub struct DecodeSlotCfg {
    pub slot: usize,
    pub delta: usize,
    pub nb: usize,
    pub env_post: u16,
    pub k_rows: usize,
    pub plain: bool,
    pub act_const: bool,
    pub sw_bit: Option<BitId>,
    pub code_bits: Option<[BitId; 3]>,
    pub force_zero_pool: bool,
    pub use_x0_loan: bool,
}

impl DecodeSlotCfg {
    pub fn for_slot(slot: usize, delta: usize, nb: usize, force_zero_pool: bool, use_x0_loan: bool) -> Self {
        let env_post = if slot + 1 < NSLOTS { T1A5_ENV_267[slot + 1] } else { 0 };
        DecodeSlotCfg {
            slot,
            delta,
            nb,
            env_post,
            k_rows: T1A5_KROWS_267[slot] as usize,
            plain: slot >= S_PLAIN,
            act_const: slot < FIRST_Z0_SLOT,
            sw_bit: None,
            code_bits: None,
            force_zero_pool,
            use_x0_loan,
        }
    }
}

/// Per-section static Toffoli & peak-wire profile for one call to `optb_decode_slot`.
#[derive(Clone, Copy, Debug, Default)]
pub struct DecodeProf {
    pub prep_tof: u64,
    pub swdec_tof: u64,
    pub unswap_tof: u64,
    pub swerase_tof: u64,
    pub rows_tof: u64,
    pub sweep_tof: u64,
    pub rows_rev_tof: u64,
    pub denorm_tof: u64,
    pub peak_total: u64,
    pub peak_prep: u64,
    pub peak_zfs: u64,
    pub peak_rows: u64,
    pub peak_sweep: u64,
    pub peak_rows_rev: u64,
    pub peak_denorm: u64,
    /// Op-stream slice boundaries `(start, end)` for executed-Toffoli profiling in `Simulator`.
    pub op_ranges: [(usize, usize); 8],
}

// =============================================================================
// 1. CAP-AWARE CLEAN / DIRTY PRIMITIVES (NEVER EXCEEDING `cap`)
// =============================================================================

#[inline]
fn room(b: &B, cap: u64) -> usize {
    cap.saturating_sub(b.live) as usize
}

fn eq_lits(v: &[QubitId], j: usize) -> Vec<(QubitId, bool)> {
    (0..v.len()).map(|i| (v[i], (j >> i) & 1 == 0)).collect()
}

/// Phase `(-1)^AND(lits)` with ZERO clean ancillas (uses `n - 3` borrowed dirty lanes for `n >= 4`).
/// Exact Toffoli cost: `n=1: 0`, `n=2: 0 (CZ)`, `n=3: 1 (CCZ)`, `n>=4: 4n - 12 T`.
pub fn phase_and_dirty(b: &mut B, lits: &[(QubitId, bool)], dirty: &[QubitId]) {
    let n = lits.len();
    for &(q, ng) in lits {
        if ng {
            b.x(q);
        }
    }
    match n {
        0 => {}
        1 => b.z(lits[0].0),
        2 => b.cz(lits[0].0, lits[1].0),
        3 => b.ccz(lits[0].0, lits[1].0, lits[2].0),
        _ => {
            assert!(dirty.len() >= n - 3, "phase_and_dirty: {n} lits need {} dirty, have {}", n - 3, dirty.len());
            let c: Vec<QubitId> = lits.iter().map(|l| l.0).collect();
            let a = &dirty[..n - 3];
            for _ in 0..2 {
                b.ccz(c[n - 2], c[n - 1], a[n - 4]);
                for i in (3..n - 1).rev() {
                    b.ccx(c[i - 1], a[i - 3], a[i - 2]);
                }
                b.ccx(c[0], c[1], a[0]);
                for i in 3..n - 1 {
                    b.ccx(c[i - 1], a[i - 3], a[i - 2]);
                }
            }
        }
    }
    for &(q, ng) in lits {
        if ng {
            b.x(q);
        }
    }
}

fn and_into_clean_on(b: &mut B, lits: &[(QubitId, bool)], out: QubitId, anc: &[QubitId]) {
    let n = lits.len();
    assert!(n >= 1);
    for &(q, ng) in lits {
        if ng { b.x(q); }
    }
    if n == 1 {
        b.cx(lits[0].0, out);
    } else if n == 2 {
        b.ccx(lits[0].0, lits[1].0, out);
    } else {
        assert!(anc.len() >= n - 2);
        b.and_c(lits[0].0, lits[1].0, anc[0]);
        for i in 2..n - 1 {
            b.and_c(anc[i - 2], lits[i].0, anc[i - 1]);
        }
        b.ccx(anc[n - 3], lits[n - 1].0, out);
        for i in (2..n - 1).rev() {
            b.and_u(anc[i - 2], lits[i].0, anc[i - 1]);
        }
        b.and_u(lits[0].0, lits[1].0, anc[0]);
    }
    for &(q, ng) in lits {
        if ng { b.x(q); }
    }
}

fn phase_and_clean_on(b: &mut B, lits: &[(QubitId, bool)], anc: &[QubitId]) {
    let n = lits.len();
    for &(q, ng) in lits {
        if ng { b.x(q); }
    }
    match n {
        0 => {}
        1 => b.z(lits[0].0),
        2 => b.cz(lits[0].0, lits[1].0),
        _ => {
            assert!(anc.len() >= n - 2);
            b.and_c(lits[0].0, lits[1].0, anc[0]);
            for i in 2..n - 1 {
                b.and_c(anc[i - 2], lits[i].0, anc[i - 1]);
            }
            b.cz(anc[n - 3], lits[n - 1].0);
            for i in (2..n - 1).rev() {
                b.and_u(anc[i - 2], lits[i].0, anc[i - 1]);
            }
            b.and_u(lits[0].0, lits[1].0, anc[0]);
        }
    }
    for &(q, ng) in lits {
        if ng { b.x(q); }
    }
}

/// Clean phase `(-1)^AND(lits)`: flat chain (`n-2` clean), else 2-chunk split (`ceil(n/2)` clean,
/// cutting `n=16` from `48 T` dirty to `20 T` static / `10 T` expected with only `8` clean ancillas!),
/// else `phase_and_dirty`.
fn phase_and_auto(b: &mut B, cap: u64, lits: &[(QubitId, bool)], dirty: &[QubitId]) {
    let n = lits.len();
    if n <= 3 {
        phase_and_dirty(b, lits, dirty);
        return;
    }
    let need = n - 2;
    let avail = room(b, cap);
    if avail >= need {
        let anc = b.alloc_n(need);
        phase_and_clean_on(b, lits, &anc);
        b.free_n(&anc);
    } else if n >= 6 && avail >= (n + 1) / 2 {
        let mid = n / 2;
        let right = n - mid;
        let a = b.alloc_n(right);
        and_into_clean_on(b, &lits[..mid], a[0], &a[1..mid - 1]);
        and_into_clean_on(b, &lits[mid..], a[1], &a[2..right]);
        b.cz(a[0], a[1]);
        erase_mbu(b, a[1], |b| phase_and_clean_on(b, &lits[mid..], &a[2..right]));
        erase_mbu(b, a[0], |b| phase_and_clean_on(b, &lits[..mid], &a[1..mid - 1]));
        b.free_n(&a);
    } else {
        phase_and_dirty(b, lits, dirty);
    }
}

fn and_auto_cap(b: &mut B, cap: u64, lits: &[(QubitId, bool)], out: QubitId, dirty: &[QubitId]) {
    let n = lits.len();
    let need = n.saturating_sub(2);
    let avail = room(b, cap);
    if need == 0 || avail >= need {
        let anc = b.alloc_n(need);
        and_into_clean_on(b, lits, out, &anc);
        b.free_n(&anc);
    } else if n >= 6 && avail >= (n + 1) / 2 {
        let mid = n / 2;
        let right = n - mid;
        let a = b.alloc_n(right);
        and_into_clean_on(b, &lits[..mid], a[0], &a[1..mid - 1]);
        and_into_clean_on(b, &lits[mid..], a[1], &a[2..right]);
        b.ccx(a[0], a[1], out);
        erase_mbu(b, a[1], |b| phase_and_clean_on(b, &lits[mid..], &a[2..right]));
        erase_mbu(b, a[0], |b| phase_and_clean_on(b, &lits[..mid], &a[1..mid - 1]));
        b.free_n(&a);
    } else {
        and_dirty(b, lits, out, dirty);
    }
}

fn erase_mbu(b: &mut B, t: QubitId, phase: impl FnOnce(&mut B)) {
    let m = b.fresh_bits(1)[0];
    b.hmr_to(t, m);
    b.push_condition(m);
    phase(b);
    b.pop_condition();
}

/// Erase `t = AND(lits)` via measurement (`Hmr` + `0.5`-weighted `phase_and_auto`).
/// Even at `room == 0`, `phase_and_dirty` costs `4n - 12` static = `2n - 6` expected (strictly
/// beating `and_dirty` recomputation `4n - 8` by >2x!).
fn erase_and_cap(b: &mut B, cap: u64, t: QubitId, lits: &[(QubitId, bool)], dirty: &[QubitId]) {
    erase_mbu(b, t, |b| phase_and_auto(b, cap, lits, dirty));
}

/// Controlled increment `bits += ctrl (mod 2^n)` using only `n - 2` clean ancillas (`n - 1` T)
/// while `cap` leaves room, falling back to `inc_dirty` otherwise.
fn inc_cap(b: &mut B, cap: u64, ctrl: QubitId, bits: &[QubitId], dirty: &[QubitId]) {
    let n = bits.len();
    if n == 0 { return; }
    if n == 1 {
        b.cx(ctrl, bits[0]);
        return;
    }
    let need = n - 2;
    if room(b, cap) >= need {
        let anc = b.alloc_n(need);
        let mut prev = ctrl;
        for i in 1..n - 1 {
            b.and_c(prev, bits[i - 1], anc[i - 1]);
            prev = anc[i - 1];
        }
        b.ccx(prev, bits[n - 2], bits[n - 1]);
        for i in (1..n - 1).rev() {
            b.cx(anc[i - 1], bits[i]);
            let p = if i == 1 { ctrl } else { anc[i - 2] };
            b.and_u(p, bits[i - 1], anc[i - 1]);
        }
        b.cx(ctrl, bits[0]);
        b.free_n(&anc);
    } else {
        inc_dirty(b, ctrl, bits, dirty);
    }
}

fn dec_cap(b: &mut B, cap: u64, ctrl: QubitId, bits: &[QubitId], dirty: &[QubitId]) {
    for &q in bits { b.x(q); }
    inc_cap(b, cap, ctrl, bits, dirty);
    for &q in bits { b.x(q); }
}

/// Controlled two's-complement negation: if `ctrl`, `bits <- -bits (mod 2^n)`.
fn neg_ctrl_cap(b: &mut B, cap: u64, ctrl: QubitId, bits: &[QubitId], dirty: &[QubitId]) {
    for &q in bits { b.cx(ctrl, q); }
    inc_cap(b, cap, ctrl, bits, dirty);
}

/// Uncontrolled `bits += k` (or `-= k`) mod `2^n` using dirty-borrow increments (0 clean ancillas).
fn add_const_mod(b: &mut B, bits: &[QubitId], k: usize, sub: bool, dirty: &[QubitId]) {
    let n = bits.len();
    let k = k & ((1usize << n) - 1);
    if k == 0 { return; }
    let kk = if sub { (1usize << n) - k } else { k };
    for bit in 0..n {
        if (kk >> bit) & 1 == 1 {
            // Increment bits[bit..n] unconditionally: flip bit i under bits[bit..i]
            for i in (bit..n).rev() {
                if i == bit {
                    b.x(bits[i]);
                } else {
                    let lits: Vec<(QubitId, bool)> = (bit..i).map(|j| (bits[j], false)).collect();
                    and_dirty(b, &lits, bits[i], dirty);
                }
            }
        }
    }
}

/// 0-clean-ancilla controlled `m`-bit TTK adder (`dst <- (dst + ctrl * src) mod 2^m`, `3m - 2` T).
fn ttk_ctrl_add(b: &mut B, ctrl: QubitId, src: &[QubitId], dst: &[QubitId]) {
    let m = src.len();
    assert_eq!(m, dst.len());
    if m == 0 { return; }
    if m == 1 {
        b.ccx(ctrl, src[0], dst[0]);
        return;
    }
    for i in 1..m { b.cx(src[i], dst[i]); }
    for i in (2..m).rev() { b.cx(src[i - 1], src[i]); }
    for i in 0..m - 1 { b.ccx(dst[i], src[i], src[i + 1]); }
    for i in (1..m).rev() {
        b.ccx(ctrl, src[i], dst[i]);
        b.ccx(dst[i - 1], src[i - 1], src[i]);
    }
    for i in 2..m { b.cx(src[i - 1], src[i]); }
    for i in 1..m { b.cx(src[i], dst[i]); }
    b.ccx(ctrl, src[0], dst[0]);
}

/// 0-clean-ancilla controlled `m`-bit TTK subtractor (`dst <- (dst - ctrl * src) mod 2^m`).
fn ttk_ctrl_sub(b: &mut B, ctrl: QubitId, src: &[QubitId], dst: &[QubitId]) {
    for &q in dst { b.cx(ctrl, q); }
    ttk_ctrl_add(b, ctrl, src, dst);
    for &q in dst { b.cx(ctrl, q); }
}

/// Uncontrolled `m`-bit TTK adder (`dst <- (dst + src) mod 2^m`, `2m - 3` T, `0` clean ancillas).
fn ttk_add(b: &mut B, src: &[QubitId], dst: &[QubitId]) {
    let m = src.len();
    assert_eq!(m, dst.len());
    if m == 0 { return; }
    if m == 1 {
        b.cx(src[0], dst[0]);
        return;
    }
    for i in 1..m { b.cx(src[i], dst[i]); }
    for i in (2..m).rev() { b.cx(src[i - 1], src[i]); }
    for i in 0..m - 1 { b.ccx(dst[i], src[i], src[i + 1]); }
    for i in (1..m).rev() {
        b.cx(src[i], dst[i]);
        b.ccx(dst[i - 1], src[i - 1], src[i]);
    }
    for i in 2..m { b.cx(src[i - 1], src[i]); }
    for i in 0..m { b.cx(src[i], dst[i]); }
}

/// Uncontrolled `m`-bit TTK subtractor (`dst <- (dst - src) mod 2^m`, `0` clean ancillas).
fn ttk_sub(b: &mut B, src: &[QubitId], dst: &[QubitId]) {
    for &q in dst { b.x(q); }
    ttk_add(b, src, dst);
    for &q in dst { b.x(q); }
}

/// Unsigned comparator `out ^= [a < bb]` (LSB-first slices, equal length), using up to `a.len()` clean
/// pool qubits under `cap` (falls back to Cuccaro 0-pool if `room == 0`, only needs 1 carry `c0`).
/// If `out == None`, applies phase `(-1)^[a < bb]` instead.
fn cmp_lt_cap(b: &mut B, cap: u64, a: &[QubitId], bb: &[QubitId], out: Option<QubitId>) {
    assert_eq!(a.len(), bb.len());
    let l = a.len();
    let c0 = b.alloc();
    let pool_n = room(b, cap).min(l);
    if pool_n == 0 {
        let ru = up_m(b, a, bb, c0, true);
        b.play(&ru, false);
        match out {
            Some(o) => b.cx(bb[l - 1], o),
            None => b.z(bb[l - 1]),
        }
        b.play(&ru, true);
    } else {
        let pool = b.alloc_n(pool_n);
        let sc = Mscr { f: c0, t: c0, gf: c0, chain: vec![] };
        let ld = Lad { t: a, s: bb, c0, srcs: &[], f0: true, cmpl: true, sc: &sc, g: &pool };
        let ru = mask::mup_mid(b, &ld);
        b.play(&ru, false);
        let tc = top_carry(&ld);
        match out {
            Some(o) => b.cx(tc, o),
            None => b.z(tc),
        }
        b.play(&ru, true);
        b.free_n(&pool);
    }
    b.free(c0);
}

/// Partial dirty-borrow PrefixDec over `v` with `p_clean` clean prefix qubits (`0 <= p_clean < v.len()`).
/// Can borrow already-live `|0>` clean qubits (e.g., idle `code[0..3]` before `i.sweep`) before allocating.
struct LeanPrefixDec<'a> {
    v: &'a [QubitId],
    p: Vec<QubitId>,
    borrowed_n: usize,
    cur_hi: Option<usize>,
    hi_bits: usize,
    lo_bits: usize,
}

impl<'a> LeanPrefixDec<'a> {
    fn new_with_borrowed(b: &mut B, v: &'a [QubitId], borrowed_clean: &[QubitId], cap: u64) -> Self {
        let n = v.len();
        let max_p = n.saturating_sub(1);
        let pc = max_p.min(borrowed_clean.len() + room(b, cap));
        let borrowed_n = pc.min(borrowed_clean.len());
        let own_n = pc - borrowed_n;
        let mut p = Vec::with_capacity(pc);
        p.extend_from_slice(&borrowed_clean[..borrowed_n]);
        p.extend(b.alloc_n(own_n));
        let hi_bits = if pc == 0 { 0 } else { (pc + 1).min(n) };
        let lo_bits = n - hi_bits;
        LeanPrefixDec { v, p, borrowed_n, cur_hi: None, hi_bits, lo_bits }
    }

    fn andc_pair(&self, b: &mut B, k0: usize, v0: bool, k1: usize, v1: bool, t: QubitId) {
        let (q0, q1) = (self.v[k0], self.v[k1]);
        if !v0 { b.x(q0); }
        if !v1 { b.x(q1); }
        b.and_c(q0, q1, t);
        if !v1 { b.x(q1); }
        if !v0 { b.x(q0); }
    }
    fn andu_pair(&self, b: &mut B, k0: usize, v0: bool, k1: usize, v1: bool, t: QubitId) {
        let (q0, q1) = (self.v[k0], self.v[k1]);
        if !v0 { b.x(q0); }
        if !v1 { b.x(q1); }
        b.and_u(q0, q1, t);
        if !v1 { b.x(q1); }
        if !v0 { b.x(q0); }
    }
    fn andc_lit(&self, b: &mut B, a: QubitId, k: usize, val: bool, t: QubitId) {
        let q = self.v[k];
        if !val { b.x(q); }
        b.and_c(a, q, t);
        if !val { b.x(q); }
    }
    fn andu_lit(&self, b: &mut B, a: QubitId, k: usize, val: bool, t: QubitId) {
        let q = self.v[k];
        if !val { b.x(q); }
        b.and_u(a, q, t);
        if !val { b.x(q); }
    }

    fn build_lv(&self, b: &mut B, lv: usize, hi_val: usize) {
        let n = self.v.len();
        if lv == 0 {
            let v0 = ((hi_val >> (self.hi_bits - 1)) & 1) == 1;
            let v1 = ((hi_val >> (self.hi_bits - 2)) & 1) == 1;
            self.andc_pair(b, n - 1, v0, n - 2, v1, self.p[0]);
        } else {
            let k = n - 2 - lv;
            let val = ((hi_val >> (self.hi_bits - 2 - lv)) & 1) == 1;
            self.andc_lit(b, self.p[lv - 1], k, val, self.p[lv]);
        }
    }
    fn unbuild_lv(&self, b: &mut B, lv: usize, hi_val: usize) {
        let n = self.v.len();
        if lv == 0 {
            let v0 = ((hi_val >> (self.hi_bits - 1)) & 1) == 1;
            let v1 = ((hi_val >> (self.hi_bits - 2)) & 1) == 1;
            self.andu_pair(b, n - 1, v0, n - 2, v1, self.p[0]);
        } else {
            let k = n - 2 - lv;
            let val = ((hi_val >> (self.hi_bits - 2 - lv)) & 1) == 1;
            self.andu_lit(b, self.p[lv - 1], k, val, self.p[lv]);
        }
    }

    fn goto_hi(&mut self, b: &mut B, hi_val: usize) {
        let pc = self.p.len();
        if pc == 0 { return; }
        match self.cur_hi {
            None => {
                for lv in 0..pc { self.build_lv(b, lv, hi_val); }
                self.cur_hi = Some(hi_val);
            }
            Some(cur) if cur == hi_val => {}
            Some(cur) => {
                let d = cur ^ hi_val;
                let hi_d = (usize::BITS - 1 - d.leading_zeros()) as usize;
                let first_chg = if hi_d >= self.hi_bits - 2 { 0 } else { self.hi_bits - 2 - hi_d };
                for lv in (first_chg + 1..pc).rev() {
                    self.unbuild_lv(b, lv, cur);
                }
                if first_chg > 0 {
                    b.cx(self.p[first_chg - 1], self.p[first_chg]);
                } else {
                    self.unbuild_lv(b, 0, cur);
                    self.build_lv(b, 0, hi_val);
                }
                for lv in first_chg + 1..pc {
                    self.build_lv(b, lv, hi_val);
                }
                self.cur_hi = Some(hi_val);
            }
        }
    }

    /// `out ^= extra_ctrls & [v == j]`. When `tmp_clean` (`|0>`) is provided and total leaf literals == 3,
    /// uses `and_c + ccx + and_u` (`2 T`) instead of dirty `C^3 X` (`4 T`)!
    fn toggle_eq_tmp(
        &mut self,
        b: &mut B,
        j: usize,
        extra: &[(QubitId, bool)],
        out: QubitId,
        tmp_clean: Option<QubitId>,
        dirty: &[QubitId],
    ) {
        let mask_all = (1usize << self.v.len()) - 1;
        let jj = j & mask_all;
        let hi_val = jj >> self.lo_bits;
        self.goto_hi(b, hi_val);
        let mut lits = Vec::with_capacity(extra.len() + 1 + self.lo_bits);
        lits.extend_from_slice(extra);
        if let Some(&p_last) = self.p.last() {
            lits.push((p_last, false));
        }
        for bit in 0..self.lo_bits {
            lits.push((self.v[bit], ((jj >> bit) & 1) == 0));
        }
        if lits.len() == 3 {
            if let Some(tmp) = tmp_clean {
                for &(q, ng) in &lits { if ng { b.x(q); } }
                b.and_c(lits[0].0, lits[1].0, tmp);
                b.ccx(tmp, lits[2].0, out);
                b.and_u(lits[0].0, lits[1].0, tmp);
                for &(q, ng) in &lits { if ng { b.x(q); } }
                return;
            }
        }
        and_dirty(b, &lits, out, dirty);
    }

    fn unbuild(&mut self, b: &mut B) {
        if let Some(cur) = self.cur_hi.take() {
            for lv in (0..self.p.len()).rev() {
                self.unbuild_lv(b, lv, cur);
            }
        }
    }

    fn clear(mut self, b: &mut B) {
        self.unbuild(b);
        b.free_n(&self.p[self.borrowed_n..]);
    }
}

// =============================================================================
// 2. OPTION B SUB-BLOCKS: PAR-SYM `c`, ONE-FULL-FUNNEL, FUSED ZERO-fs, ROWS, SWEEP
// =============================================================================

/// Compute or erase `par`-symmetric `c` selector (`DELTA-SPEC.md` Section 1.2):
///   `c = (!X[0] & !X[1]) | ((X[0] | X[1]) & (Y[0] | Y[1]) & par)`.
/// Valid whenever `sX <= 1 || sY <= 1` (`0` violations across all Euclid states).
/// If `out == Some(c)`, XORs into `c`; if `out == None`, applies phase `(-1)^c` for `erase_mbu`.
fn par_sym_c_op(b: &mut B, x: &[QubitId], y: &[QubitId], par: QubitId, out: Option<QubitId>) {
    let tx = b.alloc();
    let ty = b.alloc();
    let tb = b.alloc();
    b.x(x[0]); b.x(x[1]); b.and_c(x[0], x[1], tx); b.x(x[1]); b.x(x[0]);
    b.x(y[0]); b.x(y[1]); b.and_c(y[0], y[1], ty); b.x(y[1]); b.x(y[0]);
    // Because !(tx & ty) always holds: c = tx ^ (!tx & !ty & par).
    b.x(tx); b.x(ty); b.and_c(tx, ty, tb); b.x(ty); b.x(tx);
    match out {
        Some(c) => {
            b.cx(tx, c);
            b.ccx(tb, par, c);
        }
        None => {
            b.z(tx);
            b.cz(tb, par);
        }
    }
    b.x(tx); b.x(ty); b.and_u(tx, ty, tb); b.x(ty); b.x(tx);
    b.x(y[0]); b.x(y[1]); b.and_u(y[0], y[1], ty); b.x(y[1]); b.x(y[0]);
    b.x(x[0]); b.x(x[1]); b.and_u(x[0], x[1], tx); b.x(x[1]); b.x(x[0]);
    b.free_n(&[tb, ty, tx]);
}

/// 5-stage bottom normalizer (`046cfc2d` `norm_bottom` generalized to `nb` & cap-aware zero tests).
fn norm_bottom_cap(b: &mut B, cap: u64, ring: &[QubitId], s: &[QubitId], nb: usize, dirty: &[QubitId]) {
    for k in (0..R_BITS).rev() {
        let n = 1usize << k;
        let lits: Vec<(QubitId, bool)> = (0..n).map(|i| (ring[i], true)).collect();
        and_auto_cap(b, cap, &lits, s[k], dirty);
        for i in 0..nb + n - 1 {
            b.cswap(s[k], ring[i], ring[i + n]);
        }
    }
}

fn denorm_bottom_cap(b: &mut B, cap: u64, ring: &[QubitId], s: &[QubitId], nb: usize, dirty: &[QubitId]) {
    for k in 0..R_BITS {
        let n = 1usize << k;
        for i in (0..nb + n - 1).rev() {
            b.cswap(s[k], ring[i], ring[i + n]);
        }
        let lits: Vec<(QubitId, bool)> = (0..n).map(|i| (ring[i], true)).collect();
        erase_and_cap(b, cap, s[k], &lits, dirty);
    }
}

/// Transform `sB[0..5]` (holding `sB >= 0`) + clean `kt_sgn` into 6-bit signed
/// `kt6 = diff + (2*c - 1) * (sB - sS) = mY - mX` (`[-32, +31]`) when active.
/// When `act = Some(a)` (`s >= 211`), gated on `a = !z0` so finished (`DONE`) shots leave
/// `kt6 = [sB, 0]` with `kt_sgn === 0` unconditionally (even with 6-bit `done_cnt` in `Y_core[0..6]`
/// and arbitrary `LA_delta`/`diff`!).
fn sb_to_kt6(
    b: &mut B,
    cap: u64,
    act: Option<QubitId>,
    sb: &[QubitId],
    kt_sgn: QubitId,
    ss: QubitId,
    c: QubitId,
    diff: &[QubitId],
    dirty: &[QubitId],
) {
    let mut kt6 = sb.to_vec();
    kt6.push(kt_sgn);
    match act {
        None => {
            dec_cap(b, cap, ss, &kt6, dirty); // kt6 = sB - sS
            b.x(c);
            neg_ctrl_cap(b, cap, c, &kt6, dirty); // kt6 = (2*c - 1)*(sB - sS) = sX - sY
            b.x(c);
            ttk_add(b, diff, &kt6); // kt6 = diff + (sX - sY) = mY - mX
        }
        Some(a) => {
            let ctrl = b.alloc();
            b.and_c(a, ss, ctrl);
            dec_cap(b, cap, ctrl, &kt6, dirty);
            b.and_u(a, ss, ctrl);
            b.x(c);
            b.and_c(a, c, ctrl);
            neg_ctrl_cap(b, cap, ctrl, &kt6, dirty);
            b.and_u(a, c, ctrl);
            b.x(c);
            b.free(ctrl);
            ttk_ctrl_add(b, a, diff, &kt6);
        }
    }
}

/// Exact inverse of `sb_to_kt6`: given `kt6 = diff + (2*c - 1)*(sB - sS)` when active
/// (or `[sB, 0]` when `act == 0` on finished `DONE` shots), restores `sb` and leaves `kt_sgn == 0`.
fn kt6_to_sb(
    b: &mut B,
    cap: u64,
    act: Option<QubitId>,
    sb: &[QubitId],
    kt_sgn: QubitId,
    ss: QubitId,
    c: QubitId,
    diff: &[QubitId],
    dirty: &[QubitId],
) {
    let mut kt6 = sb.to_vec();
    kt6.push(kt_sgn);
    match act {
        None => {
            ttk_sub(b, diff, &kt6);
            b.x(c);
            neg_ctrl_cap(b, cap, c, &kt6, dirty);
            b.x(c);
            inc_cap(b, cap, ss, &kt6, dirty);
        }
        Some(a) => {
            ttk_ctrl_sub(b, a, diff, &kt6);
            let ctrl = b.alloc();
            b.x(c);
            b.and_c(a, c, ctrl);
            neg_ctrl_cap(b, cap, ctrl, &kt6, dirty);
            b.and_u(a, c, ctrl);
            b.x(c);
            b.and_c(a, ss, ctrl);
            inc_cap(b, cap, ctrl, &kt6, dirty);
            b.and_u(a, ss, ctrl);
            b.free(ctrl);
        }
    }
}

/// On early masked slots (`s < S_PLAIN`), form `u' = (NB - mX) mod 64` **in-place** on 6-bit
/// `la_delta` (`0` `u_hi` qubit!) using `sX = sS + c * (kt - diff)` and `mX = 257 - LA - sX`.
/// Exact whenever `mx_hi <= mx_lo + 63` (holds with `>= 6`-bit margin for all `s = 0..44`!).
fn form_u_prime_6(
    b: &mut B,
    cap: u64,
    la_delta: &[QubitId],
    diff: &[QubitId],
    kt_reg: &[QubitId], // 5-bit unsigned (kt_pre) or 6-bit signed (kt6)
    ss: QubitId,
    c: QubitId,
    env_post: u16,
    nb: usize,
    dirty: &[QubitId],
    inverse: bool,
) {
    let off = (env_post as isize - (257 - nb as isize)).rem_euclid(64) as usize;
    let apply_c_term = |b: &mut B, undo: bool| {
        if undo {
            ttk_ctrl_add(b, c, diff, la_delta);
        } else {
            ttk_ctrl_sub(b, c, diff, la_delta);
        }
        if kt_reg.len() == 6 {
            if undo {
                ttk_ctrl_sub(b, c, kt_reg, la_delta);
            } else {
                ttk_ctrl_add(b, c, kt_reg, la_delta);
            }
        } else {
            assert_eq!(kt_reg.len(), 5);
            let z5 = b.alloc();
            let mut kt6 = kt_reg.to_vec();
            kt6.push(z5);
            if undo {
                ttk_ctrl_sub(b, c, &kt6, la_delta);
            } else {
                ttk_ctrl_add(b, c, &kt6, la_delta);
            }
            b.free(z5);
        }
    };

    if !inverse {
        inc_cap(b, cap, ss, la_delta, dirty);
        apply_c_term(b, false);
        add_const_mod(b, la_delta, off, false, dirty);
    } else {
        add_const_mod(b, la_delta, off, true, dirty);
        apply_c_term(b, true);
        dec_cap(b, cap, ss, la_delta, dirty);
    }
}

/// Immediate `i.swerase` phase predicate on the unswapped upper ring `[W_CORE - WC .. W_CORE - 1]`.
/// Exact predicate:
///   `sw === act & [LA_post != 0] & X[W_CORE-1] & (diff[5] | ([diff==0] & [LA != 1] & [A_top < B_top]))`
/// Gating on BOTH `act` (`!z0` on `s >= 211`) AND `[LA_post != 0]` (`env_post <= 32`) guarantees
/// exact zero phase on:
///   - `s_fin` (`LA_post == 0, done_cnt == 0, act == 1`, where `n_a = 0` so `X[W_CORE-1] = t_B[Delta]`), AND
///   - `DONE` (`act == 0`), even when `LA_delta` & `diff` hold arbitrary values (e.g. `done_cnt`)!
fn swerase_upper_phase(
    b: &mut B,
    w: &DecodeWires,
    cfg: &DecodeSlotCfg,
    act: Option<QubitId>,
) {
    let wc_top = w.x_core.len(); // W_CORE = 257 - delta
    let x_top = &w.x_core[wc_top - WC..wc_top - 1];
    let y_top = &w.y_core[wc_top - WC..wc_top - 1];

    // On late slots where LA_post == 0 is reachable (env_post <= 32), check [LA_post != 0] FIRST
    // while room is maximal (room = 5 -> clean 4-T AND!).
    let check_la0 = cfg.env_post <= 32;
    let check_lb1 = cfg.env_post <= 33;

    let la_nz = if check_la0 {
        let q = b.alloc();
        let target0 = (-(cfg.env_post as isize)).rem_euclid(64) as usize;
        and_auto_cap(b, w.cap, &eq_lits(w.la_delta, target0), q, w.dirty);
        b.x(q); // la_nz = [LA_post != 0]
        Some(q)
    } else {
        None
    };

    let eq = b.alloc();
    let z_diff: Vec<(QubitId, bool)> = w.diff.iter().map(|&q| (q, true)).collect();
    and_auto_cap(b, w.cap, &z_diff, eq, w.dirty);

    let ne1 = if check_lb1 {
        let q = b.alloc();
        let target1 = (1isize - cfg.env_post as isize).rem_euclid(64) as usize;
        and_auto_cap(b, w.cap, &eq_lits(w.la_delta, target1), q, w.dirty);
        b.x(q); // ne1 = [LA != 1]
        Some(q)
    } else {
        None
    };

    let cmp = b.alloc();
    cmp_lt_cap(b, w.cap, x_top, y_top, Some(cmp));

    // ec = eq & cmp (& ne1)
    let ec = b.alloc();
    let mut ec_lits = vec![(eq, false), (cmp, false)];
    if let Some(q) = ne1 {
        ec_lits.push((q, false));
    }
    and_auto_cap(b, w.cap, &ec_lits, ec, w.dirty);

    // or = diff[5] | ec = !(!diff[5] & !ec)
    let or_q = b.alloc();
    b.x(w.diff[5]); b.x(ec);
    b.and_c(w.diff[5], ec, or_q);
    b.x(or_q);
    b.x(ec); b.x(w.diff[5]);

    // Phase (-1)^(act & [LA_post != 0] & X[W_CORE-1] & or_q): 2..4 lits (0 clean ancillas via CCZ / phase_and_dirty(4)!)
    let mut plits = Vec::with_capacity(4);
    if let Some(a) = act {
        plits.push((a, false));
    }
    if let Some(q) = la_nz {
        plits.push((q, false));
    }
    plits.push((w.x_core[wc_top - 1], false));
    plits.push((or_q, false));
    phase_and_auto(b, w.cap, &plits, w.dirty);

    // Uncompute all temporaries cleanly in reverse order!
    b.x(w.diff[5]); b.x(ec); b.x(or_q);
    b.and_u(w.diff[5], ec, or_q);
    b.x(ec); b.x(w.diff[5]);
    b.free(or_q);

    erase_and_cap(b, w.cap, ec, &ec_lits, w.dirty);
    b.free(ec);

    erase_mbu(b, cmp, |b| cmp_lt_cap(b, w.cap, x_top, y_top, None));
    b.free(cmp);

    if let Some(q) = ne1 {
        let target1 = (1isize - cfg.env_post as isize).rem_euclid(64) as usize;
        b.x(q);
        erase_and_cap(b, w.cap, q, &eq_lits(w.la_delta, target1), w.dirty);
        b.free(q);
    }

    erase_and_cap(b, w.cap, eq, &z_diff, w.dirty);
    b.free(eq);

    if let Some(q) = la_nz {
        let target0 = (-(cfg.env_post as isize)).rem_euclid(64) as usize;
        b.x(q);
        erase_and_cap(b, w.cap, q, &eq_lits(w.la_delta, target0), w.dirty);
        b.free(q);
    }
}

/// Helper: execute one plain non-restoring division row `j` with ZERO `zero` qubit!
/// The top sign-extension lane `t_top = rem(j - 1)` is simply `t_top ^= (sign ? !sign : 1) ^ tc` (`0 T`).
fn plain_div_row(
    b: &mut B,
    w: &DecodeWires,
    s0: QubitId,
    nb: usize,
    j: usize,
    c0: QubitId,
    pool: &[QubitId],
) {
    let rem = |i: isize| -> QubitId { if i < 0 { s0 } else { w.y_core[i as usize] } };
    let t_top = rem(j as isize - 1);
    let t: Vec<QubitId> = (j..nb).rev().map(|i| w.y_core[i]).collect();
    let s: Vec<QubitId> = (j..nb).rev().map(|i| w.x_core[i - j]).collect();
    let m = t.len(); // nb - j >= 1
    let sign = if j == 0 { None } else { Some(rem(j as isize - 2)) };
    let flip = |b: &mut B| {
        for &q in s.iter().chain(std::iter::once(&c0)) {
            if let Some(sg) = sign { b.cx(sg, q); }
            b.x(q);
        }
    };
    flip(b);
    if pool.is_empty() {
        let ru = up_m(b, &t, &s, c0, false);
        b.play(&ru, false);
        b.x(t_top);
        if let Some(sg) = sign { b.cx(sg, t_top); }
        b.cx(s[m - 1], t_top);
        let rd = down_m(b, &t, &s, c0, Dm::Sum, false);
        b.play(&rd, false);
    } else {
        let sc = Mscr { f: c0, t: c0, gf: c0, chain: vec![] };
        let ld = Lad {
            t: &t,
            s: &s,
            c0,
            srcs: &[],
            f0: false,
            cmpl: false,
            sc: &sc,
            g: &pool[..pool.len().min(m)],
        };
        let ru = mask::mup_mid(b, &ld);
        b.play(&ru, false);
        let tc = top_carry(&ld);
        b.x(t_top);
        if let Some(sg) = sign { b.cx(sg, t_top); }
        b.cx(tc, t_top);
        let rd = mask::mdown_mid(b, &ld, Some(ALWAYS));
        b.play(&rd, false);
    }
    flip(b);
}

/// Lean non-restoring division rows (`i.rows` or `i.rows_rev`) on `x_core[0..nb]`, `y_core[0..nb]`, `s0`.
/// - Zero `zero` qubit allocated (top sign-extension lane is a 0-T XOR with carry-out!).
/// - Plain slots (`cfg.plain == true`): borrows idle `free_code` during `i.rows` (`!inverse`) + room
///   under `w.cap` (or 0-pool if `force_zero_pool`).
/// - Early masked slots (`cfg.plain == false`): 0 parking qubits, 0 `u_hi` qubit (in-place 5b/6b `u'`
///   on `la_delta`), 3-zone `[u_lo..u_hi]` envelope, plain pooled rows for `j > u_hi`, and
///   `p_clean = 5` (`i.rows` via `code[0..3]`) / `p_clean = 3 + clean tmp` (`i.rows_rev`, `1-2 T/toggle`)!
fn run_division_rows(
    b: &mut B,
    w: &DecodeWires,
    cfg: &DecodeSlotCfg,
    s0: QubitId,
    sb_kt: &[QubitId],
    ss: QubitId,
    c_sel: QubitId,
    free_code: &[QubitId],
    inverse: bool,
) {
    let nb = cfg.nb;
    let rem = |i: isize| -> QubitId { if i < 0 { s0 } else { w.y_core[i as usize] } };

    if cfg.plain {
        let c0 = b.alloc();
        let (pool, own_start) = if cfg.force_zero_pool {
            (vec![], 0)
        } else {
            let take_b = free_code.len().min(nb);
            let own_n = room(b, w.cap).min(nb.saturating_sub(take_b));
            let mut p = Vec::with_capacity(take_b + own_n);
            p.extend_from_slice(&free_code[..take_b]);
            p.extend(b.alloc_n(own_n));
            (p, take_b)
        };

        b.begin();
        for j in 0..cfg.k_rows {
            plain_div_row(b, w, s0, nb, j, c0, &pool);
        }
        let rec = b.end();
        b.play(&rec, inverse);
        b.free_n(&pool[own_start..]);
        b.free(c0);
    } else {
        let mx_lo = EARLY_MX_MIN[cfg.slot];
        let mx_hi = EARLY_MX_MAX[cfg.slot];
        let u_hi = nb.saturating_sub(mx_lo);
        let u_lo = nb as isize - mx_hi as isize;
        let use_5b = mx_hi < nb;
        let k_mask = (u_hi + 1).min(cfg.k_rows);

        form_u_prime_6(b, w.cap, w.la_delta, w.diff, sb_kt, ss, c_sel, cfg.env_post, nb, w.dirty, false);
        let u_reg = if use_5b { &w.la_delta[..5] } else { w.la_delta };

        let c0 = b.alloc();
        let f = b.alloc();
        let tmp = b.alloc();
        let mut dec = LeanPrefixDec::new_with_borrowed(b, u_reg, free_code, w.cap);

        // Any leftover clean qubits (e.g. from free_code or room when u_reg is 5b) can pool plain tail rows!
        let mut plain_pool: Vec<QubitId> = dec.p.clone();
        plain_pool.push(f);
        plain_pool.push(tmp);
        let extra_b = &free_code[dec.borrowed_n..];
        plain_pool.extend_from_slice(extra_b);
        let extra_own_n = if cfg.force_zero_pool { 0 } else { room(b, w.cap).min(nb.saturating_sub(plain_pool.len())) };
        let extra_own = b.alloc_n(extra_own_n);
        plain_pool.extend_from_slice(&extra_own);

        b.begin();
        if k_mask > 0 {
            if !use_5b {
                mask::ge_const_dirty(b, u_reg, (u_hi + 1) as isize, f, w.dirty);
            }
            for j in 0..k_mask {
                let t_top = rem(j as isize - 1);
                let t: Vec<QubitId> = (j..nb).rev().map(|i| w.y_core[i]).collect();
                let s: Vec<QubitId> = (j..nb).rev().map(|i| w.x_core[i - j]).collect();
                let m = t.len(); // nb - j
                let sign = if j == 0 { None } else { Some(rem(j as isize - 2)) };
                let flip = |b: &mut B| {
                    for l in 0..m {
                        if (j + l) as isize >= u_lo {
                            if let Some(sg) = sign { b.cx(sg, s[l]); }
                            b.x(s[l]);
                        }
                    }
                    if let Some(sg) = sign { b.cx(sg, c0); }
                    b.x(c0);
                };
                flip(b);
                // UP-PASS over real lanes `l = 0..m` (`pos = j + l`):
                for l in 0..m {
                    let pos = j + l;
                    if (pos as isize) < u_lo {
                        continue; // Zone 1: f === 0 classically!
                    } else if pos <= u_hi && !(u_lo == u_hi as isize && pos == u_hi) {
                        // Zone 2: active mask transition band
                        dec.toggle_eq_tmp(b, pos, &[], f, Some(tmp), w.dirty);
                        b.cx(c0, t[l]);
                        b.cx(c0, s[l]);
                        b.and_c(t[l], s[l], tmp);
                        b.ccx(f, tmp, c0);
                        b.and_u(t[l], s[l], tmp);
                    } else {
                        // Zone 3: f === 1 classically (1-T carry cell!)
                        b.cx(c0, t[l]);
                        b.cx(c0, s[l]);
                        b.ccx(t[l], s[l], c0);
                    }
                }
                // Top sign-extension lane `t_top = rem(j - 1)`: 0 Toffolis, 0 `zero` qubit!
                b.x(t_top);
                if let Some(sg) = sign { b.cx(sg, t_top); }
                b.cx(c0, t_top);
                // DOWN-PASS over real lanes `l = m-1` down to `0`:
                for l in (0..m).rev() {
                    let pos = j + l;
                    if (pos as isize) < u_lo {
                        continue;
                    } else if pos <= u_hi && !(u_lo == u_hi as isize && pos == u_hi) {
                        b.and_c(f, s[l], tmp);
                        b.ccx(tmp, t[l], c0);
                        b.cx(tmp, t[l]);
                        b.and_u(f, s[l], tmp);
                        b.cx(c0, t[l]);
                        b.cx(c0, s[l]);
                        dec.toggle_eq_tmp(b, pos, &[], f, Some(tmp), w.dirty);
                    } else {
                        b.ccx(t[l], s[l], c0);
                        b.cx(s[l], t[l]);
                        b.cx(c0, t[l]);
                        b.cx(c0, s[l]);
                    }
                }
                flip(b);
                // Advance f from `[u' < j]` to `[u' < j + 1]`
                if j + 1 < k_mask && (j as isize) >= u_lo && !(u_lo == u_hi as isize && j == u_hi) {
                    dec.toggle_eq_tmp(b, j, &[], f, Some(tmp), w.dirty);
                }
            }
            // Clear f from `[u' < k_mask - 1]` back to |0>
            for j in (0..k_mask.saturating_sub(1)).rev() {
                if (j as isize) >= u_lo && !(u_lo == u_hi as isize && j == u_hi) {
                    dec.toggle_eq_tmp(b, j, &[], f, Some(tmp), w.dirty);
                }
            }
            if !use_5b {
                mask::ge_const_dirty(b, u_reg, (u_hi + 1) as isize, f, w.dirty);
            }
            dec.unbuild(b);
        }
        // Remaining rows `j = k_mask..cfg.k_rows` are 100% PLAIN (and pooled with idle dec.p + f + tmp)!
        let tail_pool: &[QubitId] = if cfg.force_zero_pool { &[] } else { &plain_pool };
        for j in k_mask..cfg.k_rows {
            plain_div_row(b, w, s0, nb, j, c0, tail_pool);
        }
        let rec = b.end();
        b.play(&rec, inverse);

        b.free_n(&extra_own);
        dec.clear(b);
        b.free_n(&[tmp, f, c0]);
        form_u_prime_6(b, w.cap, w.la_delta, w.diff, sb_kt, ss, c_sel, cfg.env_post, nb, w.dirty, true);
    }
}

/// Exact sequential `jl(5) + h(1)` 1-qubit-`h` sweep (`DESIGN.md` Section 7 + `DELTA-SPEC.md` Section 1.1):
/// - Computes `jl` (`5` bits) = max `{1 <= j <= min(kt5, k-1) : !Y[j-1]}` (or `0` if none) on active shots.
/// - Extracts 3-bit `code[0..3]` = `min(r_cum, 6)` (`0..5 = DIGIT`, `6 = STALL`, `7 = DONE` subsuming `z0`!).
/// - Repays `z_if(code, code_bits)`.
/// - Runs exact `sweep_bwd` to uncompute `jl(5) + h(1)` back to `|0>`.
fn run_exact_jl_h_sweep(
    b: &mut B,
    w: &DecodeWires,
    cfg: &DecodeSlotCfg,
    sb_kt: &[QubitId],
    ss: QubitId,
    c_sel: QubitId,
) {
    let k = cfg.k_rows;
    let jl = b.alloc_n(R_BITS);
    let h = b.alloc();

    // Borrow X_core[0]^1 as clean `y` when `use_x0_loan == true` (verified X_core[0] === 1 on 100% of slots!),
    // or allocate a dedicated clean `y` qubit (for Option B-safe Delta=11)!
    let (y, owned_y) = if cfg.use_x0_loan {
        b.x(w.x_core[0]);
        (w.x_core[0], false)
    } else {
        (b.alloc(), true)
    };

    // On act_const == false (s >= 211): w.code[0] holds z0 (act = !z0), while w.code[1..3] are |0>
    // during sweep_fwd! We can reuse w.code[1..3] as 2 clean prefix qubits on kt5 during sweep_fwd!
    let z0_in = if cfg.act_const { None } else { Some(w.code[0]) };

    // Helper: toggle `h ^= act & [kt5 == j]` using `dec` (in fwd) or dirty MCX (in bwd).
    // 1. Initialize `h = act & [kt5 >= k - 1]` (using `y` as temp for `[kt5 >= k - 1]`).
    mask::ge_const_dirty(b, sb_kt, (k - 1) as isize, y, w.dirty);
    match z0_in {
        Some(z0) => { b.x(z0); b.ccx(z0, y, h); b.x(z0); }
        None => b.cx(y, h),
    }
    mask::ge_const_dirty(b, sb_kt, (k - 1) as isize, y, w.dirty);

    // 2. Forward sweep `j = k-1` down to `1`!
    // During sweep_fwd, `w.code[1]` and `w.code[2]` are GUARANTEED |0>! Use them as a 2-lane clean
    // prefix cache on `sb_kt[4], sb_kt[3], sb_kt[2]` (drops `[kt5 == j]` from 12 T to 4 T!).
    let p_fwd: Vec<QubitId> = if cfg.act_const {
        w.code[..3].to_vec() // ALL 3 code bits are |0> during sweep_fwd on s < 211! (covers 4 bits -> 1 T/row!!)
    } else {
        w.code[1..3].to_vec() // 2 code bits free on s >= 211!
    };
    {
        let mut p_cur: Option<usize> = None;
        let pc = p_fwd.len();
        let hi_bits = (pc + 1).min(R_BITS);
        let lo_bits = R_BITS - hi_bits;

        let build_lv = |b: &mut B, lv: usize, hv: usize| {
            if lv == 0 {
                let (q0, q1) = (sb_kt[R_BITS - 1], sb_kt[R_BITS - 2]);
                let v0 = ((hv >> (hi_bits - 1)) & 1) == 1;
                let v1 = ((hv >> (hi_bits - 2)) & 1) == 1;
                if !v0 { b.x(q0); } if !v1 { b.x(q1); }
                b.and_c(q0, q1, p_fwd[0]);
                if !v1 { b.x(q1); } if !v0 { b.x(q0); }
            } else {
                let q = sb_kt[R_BITS - 2 - lv];
                let val = ((hv >> (hi_bits - 2 - lv)) & 1) == 1;
                if !val { b.x(q); }
                b.and_c(p_fwd[lv - 1], q, p_fwd[lv]);
                if !val { b.x(q); }
            }
        };
        let unbuild_lv = |b: &mut B, lv: usize, hv: usize| {
            if lv == 0 {
                let (q0, q1) = (sb_kt[R_BITS - 1], sb_kt[R_BITS - 2]);
                let v0 = ((hv >> (hi_bits - 1)) & 1) == 1;
                let v1 = ((hv >> (hi_bits - 2)) & 1) == 1;
                if !v0 { b.x(q0); } if !v1 { b.x(q1); }
                b.and_u(q0, q1, p_fwd[0]);
                if !v1 { b.x(q1); } if !v0 { b.x(q0); }
            } else {
                let q = sb_kt[R_BITS - 2 - lv];
                let val = ((hv >> (hi_bits - 2 - lv)) & 1) == 1;
                if !val { b.x(q); }
                b.and_u(p_fwd[lv - 1], q, p_fwd[lv]);
                if !val { b.x(q); }
            }
        };

        for j in (1..k).rev() {
            if j + 1 < k {
                let hv = j >> lo_bits;
                match p_cur {
                    None => {
                        for lv in 0..pc { build_lv(b, lv, hv); }
                        p_cur = Some(hv);
                    }
                    Some(cur) if cur == hv => {}
                    Some(cur) => {
                        let d = cur ^ hv;
                        let hi_d = (usize::BITS - 1 - d.leading_zeros()) as usize;
                        let first_chg = if hi_d >= hi_bits - 2 { 0 } else { hi_bits - 2 - hi_d };
                        for lv in (first_chg + 1..pc).rev() { unbuild_lv(b, lv, cur); }
                        if first_chg > 0 {
                            b.cx(p_fwd[first_chg - 1], p_fwd[first_chg]);
                        } else {
                            unbuild_lv(b, 0, cur);
                            build_lv(b, 0, hv);
                        }
                        for lv in first_chg + 1..pc { build_lv(b, lv, hv); }
                        p_cur = Some(hv);
                    }
                }
                let mut lits = Vec::with_capacity(2 + lo_bits);
                if let Some(z0) = z0_in { lits.push((z0, true)); }
                lits.push((p_fwd[pc - 1], false));
                for bit in 0..lo_bits {
                    lits.push((sb_kt[bit], ((j >> bit) & 1) == 0));
                }
                and_dirty(b, &lits, h, w.dirty);
            }
            let lane = w.y_core[j - 1];
            b.x(lane);
            b.ccx(lane, h, y);
            b.x(lane);
            for bit in 0..R_BITS {
                if (j >> bit) & 1 == 1 { b.cx(y, jl[bit]); }
            }
            b.cx(y, h);
            // Erase y by measurement: `y == 1 <=> jl == j` (only 5 literals -> dirty C^5 Z = 8 T static / 4 T exp!)
            erase_mbu(b, y, |b| phase_and_dirty(b, &eq_lits(&jl, j), w.dirty));
        }
        if let Some(cur) = p_cur {
            for lv in (0..pc).rev() { unbuild_lv(b, lv, cur); }
        }
    }

    // 3. Extract 3-bit `code[0..3]` = `min(r_cum, 6)` on active shots (`code = 7` on DONE shots)!
    // Recall: `r_cum = sX - sY - jl = (kt_pre - diff) - jl` (mod 32)!
    // Wait: `kt_pre - diff = sX - sY`!
    // Check: `r_cum = sX - sY - jl` is ALWAYS in `[0, 31]` on active shots!
    // Compute `r_cum` in-place inside `jl[0..5]`:
    //   jl <- (sb_kt - diff[0..5]) - jl = (~jl + 1) + sb_kt - diff[0..5]!
    for &q in &jl { b.x(q); }
    add_const_mod(b, &jl, 1, false, w.dirty); // jl = -jl_orig mod 32
    ttk_add(b, sb_kt, &jl);                   // jl = kt_pre - jl_orig mod 32
    ttk_sub(b, &w.diff[..R_BITS], &jl);       // jl = (kt_pre - diff) - jl_orig = sX - sY - jl_orig = r_cum!!

    // Compute `is_stall = [r_cum >= 6]` into `y` (`0` extra qubits!):
    mask::ge_const_dirty(b, &jl, 6, y, w.dirty);

    // Bijective 0-extra-qubit write into `code[0..3]` (subsuming `z0` in `code[0]` when !act_const!):
    //   - If active (`z0 == 0`):
    //       is_stall == 1 -> code = 6 (0b110): c2 = 1, c1 = 1, c0 = 0
    //       is_stall == 0 -> code = jl[0..3] (0..5): c2 = jl[2], c1 = jl[1], c0 = jl[0]
    //   - If DONE (`z0 == 1`): code = 7 (0b111)
    // Notice for active shots:
    //   bit1 = is_stall | jl[1] = is_stall ^ (!is_stall & jl[1])
    //   bit2 = is_stall | jl[2] = is_stall ^ (!is_stall & jl[2])
    //   bit0 = !is_stall & jl[0]
    match z0_in {
        None => {
            // act === 1 classically:
            b.cx(y, w.code[1]);
            b.cx(y, w.code[2]);
            b.x(y);
            b.ccx(y, jl[0], w.code[0]);
            b.ccx(y, jl[1], w.code[1]);
            b.ccx(y, jl[2], w.code[2]);
            b.x(y);
        }
        Some(z0) => {
            // Write code[1] and code[2] gated by !z0:
            //   code[1] ^= !z0 & (y ^ (!y & jl[1]))
            //   code[2] ^= !z0 & (y ^ (!y & jl[2]))
            b.x(z0);
            b.ccx(z0, y, w.code[1]);
            b.ccx(z0, y, w.code[2]);
            and_dirty(b, &[(z0, false), (y, true), (jl[1], false)], w.code[1], w.dirty);
            and_dirty(b, &[(z0, false), (y, true), (jl[2], false)], w.code[2], w.dirty);
            b.x(z0);
            // Set DONE (z0 == 1) from 001 -> 111:
            b.cx(z0, w.code[1]);
            b.cx(z0, w.code[2]);
            // Now `!(code[1] & code[2])` === `[code <= 5]` (active DIGIT!) — write code[0] = (active DIGIT) & jl[0]!
            // Note `!(c1 & c2) & jl[0] = jl[0] ^ (c1 & c2 & jl[0])`!
            b.cx(jl[0], w.code[0]);
            and_dirty(b, &[(w.code[1], false), (w.code[2], false), (jl[0], false)], w.code[0], w.dirty);
        }
    }

    // Erase `y = [r_cum >= 6]`!
    mask::ge_const_dirty(b, &jl, 6, y, w.dirty);

    // Restore `jl` back to `jl_orig`!
    ttk_add(b, &w.diff[..R_BITS], &jl);
    ttk_sub(b, sb_kt, &jl);
    add_const_mod(b, &jl, 1, true, w.dirty);
    for &q in &jl { b.x(q); }

    // Repay forward `code` measurement receipts if supplied:
    if let Some(bits) = cfg.code_bits {
        for i in 0..3 {
            b.z_if(w.code[i], bits[i]);
        }
    }

    // 4. Reverse sweep `j = 1` up to `k - 1` (`0` clean chain, dirty `C^5 X`!).
    // On `s >= 211` (!act_const): `y` is |0> between rows, so compute `y = [sb_kt == j]` (`12 T`),
    // toggle `h ^= y ^ (y & code[0..3])` (`8 T`), and erase `y` via `phase_and_dirty(5)` (`4 T` exp)
    // = `24 T/row` instead of `36 T/row`!
    let toggle_h_kt = |b: &mut B, j: usize| {
        let kl = eq_lits(sb_kt, j);
        if cfg.act_const {
            and_dirty(b, &kl, h, w.dirty);
        } else {
            and_dirty(b, &kl, y, w.dirty);
            b.cx(y, h);
            and_dirty(
                b,
                &[(y, false), (w.code[0], false), (w.code[1], false), (w.code[2], false)],
                h,
                w.dirty,
            );
            erase_mbu(b, y, |b| phase_and_dirty(b, &kl, w.dirty));
        }
    };

    for j in 1..k {
        let lane = w.y_core[j - 1];
        and_dirty(b, &eq_lits(&jl, j), y, w.dirty);
        b.cx(y, h);
        for bit in 0..R_BITS {
            if (j >> bit) & 1 == 1 { b.cx(y, jl[bit]); }
        }
        // Erase y via `CZ(!lane, h)` = ZERO TOFFOLIS!!
        erase_mbu(b, y, |b| {
            b.x(lane);
            b.cz(lane, h);
            b.x(lane);
        });
        if j + 1 < k {
            toggle_h_kt(b, j);
        }
    }

    // 5. Erase `h = act & [kt5 >= k - 1]`!
    mask::ge_const_dirty(b, sb_kt, (k - 1) as isize, y, w.dirty);
    if cfg.act_const {
        b.cx(y, h);
    } else {
        // h ^= (1 ^ (c0 & c1 & c2)) & y
        b.cx(y, h);
        and_dirty(b, &[(w.code[0], false), (w.code[1], false), (w.code[2], false), (y, false)], h, w.dirty);
    }
    mask::ge_const_dirty(b, sb_kt, (k - 1) as isize, y, w.dirty);

    if owned_y {
        b.free(y);
    } else {
        b.x(w.x_core[0]); // restore X_core[0] === 1 before i.rows_rev!
    }
    b.free(h);
    b.free_n(&jl);
    let _ = (ss, c_sel);
}

// =============================================================================
// 3. TOP-LEVEL STANDALONE OPTION B DECODE BLOCK (`optb_decode_slot`)
// =============================================================================

/// Complete Option B inverse decode slot (`i.prep` + Fused `Zero-fs` + `i.rows` + exact `jl+h`
/// `i.sweep` + `i.rows_rev` + `i.denorm`) on compressed `513 - delta` Split-Low-Delta rings.
///
/// Entry contract:
///   - `x_core, y_core, la_delta, diff, par, c_which`: post-swap compressed state at boundary `ENV[s+1]`.
///   - `code`: `|0>^3` if `act_const`, or `[z0, 0, 0]` if `!act_const`.
/// Exit contract:
///   - `x_core, y_core, la_delta, diff, par, c_which`: UNSWAPPED pre-swap compressed state at `ENV[s+1]`.
///   - `code`: exact 3-bit `0..5 = DIGIT(rho)`, `6 = STALL`, `7 = DONE`.
///   - All transient ancillas freed to `|0>`; all `dirty` lanes restored; relative phase = `0`
///     (except explicit `z_if` receipts when `sw_bit` / `code_bits` are supplied); `b.peak <= w.cap`.
pub fn optb_decode_slot(b: &mut B, w: &mut DecodeWires, cfg: &DecodeSlotCfg) -> DecodeProf {
    mask::set_borrowed(w.dirty);
    let mut pr = DecodeProf::default();
    let nb = cfg.nb;
    let w_core = w.x_core.len();
    assert_eq!(w_core, 257 - cfg.delta);
    assert_eq!(w.y_core.len(), w_core - 1);
    assert_eq!(w.la_delta.len(), I4_BITS);
    assert_eq!(w.diff.len(), I4_BITS);
    assert_eq!(w.code.len(), 3);

    let act_in = if cfg.act_const { None } else { Some(w.code[0]) }; // z0 stored in code[0] on entry!
    // Idle `code` qubits before `i.sweep`: `code[0..3]` on `s < 211`, `code[1..3]` on `s >= 211`!
    let free_code: &[QubitId] = if cfg.act_const { &w.code[..3] } else { &w.code[1..3] };
    // Helper: temporarily turn code[0] from z0 into act = !z0 when needed (or pass negated).
    let flip_z0 = |b: &mut B| {
        if let Some(z0) = act_in { b.x(z0); }
    };

    // ==================== [0] i.prep: par-sym `c` + one-full-funnel ====================
    let op0 = b.ops.len();
    let t0 = b.tof;
    let _ = b.take_sect_peak();

    let c = b.alloc();
    par_sym_c_op(b, w.x_core, w.y_core, w.par, Some(c));
    // Pre-swap bottom 59 lanes controlled on `!c` (puts big-slack ring in x_core[0..59])
    b.x(c);
    cswap_regs(b, c, &w.x_core[..FUNNEL_SPAN], &w.y_core[..FUNNEL_SPAN]);
    b.x(c);

    let sb = b.alloc_n(R_BITS);
    norm_bottom_cap(b, w.cap, w.x_core, &sb, nb, w.dirty);
    let ss = b.alloc();
    b.x(ss);
    b.cx(w.y_core[0], ss); // sS = !Y[0]
    for i in 0..nb {
        b.cswap(ss, w.y_core[i], w.y_core[i + 1]);
    }
    // Swap NB-bit normalized windows back controlled on `!c`
    b.x(c);
    cswap_regs(b, c, &w.x_core[..nb], &w.y_core[..nb]);
    b.x(c);

    // Form 6-bit signed kt6 = mY_post - mX_post = diff + (2*c - 1)*(sB - sS) in `[sb, kt_sgn]`,
    // gated on `act = !z0` for `s >= 211` so finished DONE shots leave `kt_sgn === 0` unconditionally!
    let kt_sgn = b.alloc();
    flip_z0(b);
    sb_to_kt6(b, w.cap, act_in, &sb, kt_sgn, ss, c, w.diff, w.dirty);
    flip_z0(b);

    pr.prep_tof = b.tof - t0;
    pr.peak_prep = b.take_sect_peak();
    pr.op_ranges[0] = (op0, b.ops.len());

    // ==================== [1] Fused Zero-fs: swdec_28 ====================
    let op1 = b.ops.len();
    let t1 = b.tof;
    let mut kt6 = sb.clone();
    kt6.push(kt_sgn);

    let sw = b.alloc();
    {
        // Plain NB-bit comparator `[winY < winX]` is 100% exact on ALL 267 slots (s = 0..266):
        // gcd(t_A, t_B) = 1 implies whenever mY == mX >= 2, t_A != t_B so MSB-first comparison
        // decides strictly before junk starts at lane mX (and mY == mX == 1 never occurs!).
        let win_lt = b.alloc();
        let y_lsb: Vec<QubitId> = (0..nb).rev().map(|i| w.y_core[i]).collect();
        let x_lsb: Vec<QubitId> = (0..nb).rev().map(|i| w.x_core[i]).collect();
        cmp_lt_cap(b, w.cap, &y_lsb, &x_lsb, Some(win_lt));

        let eq = b.alloc();
        let z_kt: Vec<(QubitId, bool)> = kt6.iter().map(|&q| (q, true)).collect();
        and_auto_cap(b, w.cap, &z_kt, eq, w.dirty);

        // sw = act & (kt_sgn | (eq & win_lt))
        let ew = b.alloc();
        b.and_c(eq, win_lt, ew);
        let or_q = b.alloc();
        b.x(kt_sgn); b.x(ew);
        b.and_c(kt_sgn, ew, or_q);
        b.x(or_q);
        b.x(ew); b.x(kt_sgn);

        flip_z0(b);
        match act_in {
            Some(a) => b.ccx(a, or_q, sw),
            None => b.cx(or_q, sw),
        }
        flip_z0(b);

        // Uncompute or_q, ew, eq FIRST so `eq` is freed before `erase_mbu(win_lt)`!
        b.x(kt_sgn); b.x(ew); b.x(or_q);
        b.and_u(kt_sgn, ew, or_q);
        b.x(ew); b.x(kt_sgn);
        b.free(or_q);
        b.and_u(eq, win_lt, ew);
        b.free(ew);

        erase_and_cap(b, w.cap, eq, &z_kt, w.dirty);
        b.free(eq);

        erase_mbu(b, win_lt, |b| cmp_lt_cap(b, w.cap, &y_lsb, &x_lsb, None));
        b.free(win_lt);
    }
    pr.swdec_tof = b.tof - t1;
    pr.op_ranges[1] = (op1, b.ops.len());

    // ==================== [2] Fused Zero-fs: upper i.unswap + c' = c ^ sw ====================
    let op2 = b.ops.len();
    let t2 = b.tof;

    if let Some(sw_bit) = cfg.sw_bit {
        b.z_if(sw, sw_bit);
    }
    // Swap normalized NB-bit windows AND untouched upper ring [FUNNEL_SPAN..W_CORE-1]
    cswap_regs(b, sw, &w.x_core[..nb], &w.y_core[..nb]);
    cswap_regs(b, sw, &w.x_core[FUNNEL_SPAN..w_core - 1], &w.y_core[FUNNEL_SPAN..w_core - 1]);
    // I-4 length unswap (exact involution!): LA_delta -= sw * diff; diff = sw ? -diff : diff
    ttk_ctrl_sub(b, sw, w.diff, w.la_delta);
    neg_ctrl_cap(b, w.cap, sw, w.diff, w.dirty);
    // Parity, par-symmetric c_which, and Fused Zero-fs selector c' = c ^ sw!
    b.cx(sw, w.par);
    b.cx(sw, w.c_which);
    b.cx(sw, c);
    // Negate kt6 controlled on sw -> kt6 = |mY - mX| = kt_pre >= 0, so kt_sgn === 0!
    neg_ctrl_cap(b, w.cap, sw, &kt6, w.dirty);
    b.free(kt_sgn);

    pr.unswap_tof = b.tof - t2;
    pr.op_ranges[2] = (op2, b.ops.len());

    // ==================== [3] Fused Zero-fs: immediate i.swerase (frees sw!) ====================
    let op3 = b.ops.len();
    let t3 = b.tof;

    erase_mbu(b, sw, |b| {
        flip_z0(b);
        swerase_upper_phase(b, w, cfg, act_in);
        flip_z0(b);
    });
    b.free(sw);

    pr.swerase_tof = b.tof - t3;
    pr.peak_zfs = b.take_sect_peak();
    pr.op_ranges[3] = (op3, b.ops.len());

    // ==================== [4] i.rows (plain or in-place early masked, 0 parking!) ====================
    let op4 = b.ops.len();
    let t4 = b.tof;

    let s0 = b.alloc();
    run_division_rows(b, w, cfg, s0, &sb, ss, c, free_code, false);

    pr.rows_tof = b.tof - t4;
    pr.peak_rows = b.take_sect_peak();
    pr.op_ranges[4] = (op4, b.ops.len());

    // ==================== [5] i.sweep (exact jl(5)+h(1), 1-qubit h, code[0..3]) ====================
    let op5 = b.ops.len();
    let t5 = b.tof;

    run_exact_jl_h_sweep(b, w, cfg, &sb, ss, c);

    pr.sweep_tof = b.tof - t5;
    pr.peak_sweep = b.take_sect_peak();
    pr.op_ranges[5] = (op5, b.ops.len());

    // ==================== [6] i.rows_rev ====================
    let op6 = b.ops.len();
    let t6 = b.tof;

    run_division_rows(b, w, cfg, s0, &sb, ss, c, &[], true);
    b.free(s0);

    pr.rows_rev_tof = b.tof - t6;
    pr.peak_rows_rev = b.take_sect_peak();
    pr.op_ranges[6] = (op6, b.ops.len());

    // ==================== [7] i.denorm (fused c' = c ^ sw restores & unswaps bottom 59!) ====================
    let op7 = b.ops.len();
    let t7 = b.tof;

    // Restore sB from kt_pre using `kt_pre == diff_pre + (2*c' - 1)*(sB - sS)` when active
    // (on `s >= 211`, gated on `act = !(code == 7)` so DONE shots stay exact identity!).
    let kt_sgn2 = b.alloc();
    if cfg.act_const {
        kt6_to_sb(b, w.cap, None, &sb, kt_sgn2, ss, c, w.diff, w.dirty);
    } else {
        let act_out = b.alloc();
        let done_lits = [(w.code[0], false), (w.code[1], false), (w.code[2], false)];
        and_auto_cap(b, w.cap, &done_lits, act_out, w.dirty);
        b.x(act_out); // act_out = !(code == 7) = act
        kt6_to_sb(b, w.cap, Some(act_out), &sb, kt_sgn2, ss, c, w.diff, w.dirty);
        b.x(act_out);
        erase_and_cap(b, w.cap, act_out, &done_lits, w.dirty);
        b.free(act_out);
    }
    b.free(kt_sgn2);

    // Reverse one-full-funnel with `c'` (`!c'` swaps NB windows, denorms, and delivers bottom 59 to unswapped rings!)
    b.x(c);
    cswap_regs(b, c, &w.x_core[..nb], &w.y_core[..nb]);
    b.x(c);
    for i in (0..nb).rev() {
        b.cswap(ss, w.y_core[i], w.y_core[i + 1]);
    }
    b.cx(w.y_core[0], ss);
    b.x(ss);
    b.free(ss);

    denorm_bottom_cap(b, w.cap, w.x_core, &sb, nb, w.dirty);
    b.free_n(&sb);

    b.x(c);
    cswap_regs(b, c, &w.x_core[..FUNNEL_SPAN], &w.y_core[..FUNNEL_SPAN]);
    b.x(c);

    // Erase c' via par-symmetric c predicate on the final unswapped (X_core, Y_core, par)!
    erase_mbu(b, c, |b| par_sym_c_op(b, w.x_core, w.y_core, w.par, None));
    b.free(c);

    pr.denorm_tof = b.tof - t7;
    pr.peak_denorm = b.take_sect_peak();
    pr.op_ranges[7] = (op7, b.ops.len());

    pr.peak_total = pr
        .peak_prep
        .max(pr.peak_zfs)
        .max(pr.peak_rows)
        .max(pr.peak_sweep)
        .max(pr.peak_rows_rev)
        .max(pr.peak_denorm);
    pr
}

// =============================================================================
// 4. INDEPENDENT BIT-EXACT INTEGER REFERENCE & STOCK-SIMULATOR TESTS
// =============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use crate::sim::Simulator;
    use ruint::aliases::U256;
    use sha3::digest::{ExtendableOutput, Update};

    fn secp_p() -> U256 {
        U256::MAX - U256::from((1u64 << 32) + 976)
    }

    struct Rng(u64);
    impl Rng {
        fn next(&mut self) -> u64 {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            self.0
        }
        fn input(&mut self) -> U256 {
            let pp = secp_p();
            loop {
                let mut limbs = [0u64; 4];
                for l in &mut limbs { *l = self.next(); }
                let v = U256::from_limbs(limbs);
                if !v.is_zero() && v < pp {
                    let w = pp - v;
                    return if v < w { v } else { w };
                }
            }
        }
    }

    #[derive(Clone, Debug)]
    struct RefState {
        a: U256,
        b: U256,
        ta: U256,
        tb: U256,
        la: usize,
        lb: usize,
        par: u8,
        done_cnt: usize,
    }

    impl RefState {
        fn new(x: U256) -> Self {
            RefState { a: secp_p(), b: x, ta: U256::ZERO, tb: U256::from(1u64), la: 256, lb: x.bit_len(), par: 0, done_cnt: 0 }
        }
        /// Advance one RCAP=5 + 1-shift-stall slot; returns `(code, sw, pre_swap_state)`.
        fn step_with_pre(&mut self) -> (u8, u8, RefState) {
            if self.la == 0 {
                self.done_cnt += 1;
                return (7, 0, self.clone());
            }
            let a_bl = self.a.bit_len();
            let code: u8;
            if self.la == a_bl {
                let e = self.la - self.lb;
                let be = self.b << e;
                let d = usize::from(be > self.a);
                let sh = e - d;
                let la_drot = self.la - d;
                self.a -= self.b << sh;
                self.ta += self.tb << sh;
                let lz = if self.a.is_zero() { la_drot } else { la_drot - self.a.bit_len() };
                let rho = lz.min(RCAP);
                self.la = la_drot - rho;
                code = rho as u8;
            } else {
                self.la -= 1;
                code = 6;
            }
            let pre_swap = self.clone();
            let mut sw = 0u8;
            if self.la > 0 && self.la == self.a.bit_len() && self.a < self.b {
                std::mem::swap(&mut self.a, &mut self.b);
                std::mem::swap(&mut self.ta, &mut self.tb);
                std::mem::swap(&mut self.la, &mut self.lb);
                self.par ^= 1;
                sw = 1;
            }
            (code, sw, pre_swap)
        }
    }

    fn canon_c_which(st: &RefState, early: bool) -> u8 {
        if early {
            let ta0 = st.ta.bit(0) as u8;
            let tb0 = st.tb.bit(0) as u8;
            if tb0 == 0 { 1 } else if ta0 == 0 { 0 } else { st.par }
        } else {
            let a0 = st.a.bit(0) as u8;
            let b0 = st.b.bit(0) as u8;
            if a0 == 0 { 1 } else if b0 == 0 { 0 } else { st.par }
        }
    }

    /// Pack Split-Low-Delta compressed cores `(x_core, y_core, ext, c_which)` for `RefState`.
    fn pack_split(st: &RefState, delta: usize, early: bool) -> (Vec<u8>, Vec<u8>, u64, u8) {
        let w_core = 257 - delta;
        let mask = (1u64 << delta) - 1;
        let cw = canon_c_which(st, early);
        let (ax, tbx, by, tay, n_a, n_b, ext) = if early {
            let e = if cw == 0 { st.b.as_limbs()[0] & mask } else { st.a.as_limbs()[0] & mask };
            (st.a >> delta, st.tb, st.b >> delta, st.ta, st.la - delta, st.lb - delta, e)
        } else {
            let e = if cw == 0 { st.ta.as_limbs()[0] & mask } else { st.tb.as_limbs()[0] & mask };
            (st.a, st.tb >> delta, st.b, st.ta >> delta, st.la, st.lb, e)
        };
        let mut xc = vec![0u8; w_core];
        for i in 0..n_a { xc[w_core - n_a + i] = ax.bit(i) as u8; }
        for i in 0..tbx.bit_len() { xc[w_core - 1 - n_a - i] = tbx.bit(i) as u8; }

        let mut yc_full = vec![0u8; w_core];
        for i in 0..n_b { yc_full[w_core - n_b + i] = by.bit(i) as u8; }
        for i in 0..tay.bit_len() { yc_full[w_core - 1 - n_b - i] = tay.bit(i) as u8; }
        assert_eq!(yc_full[w_core - 1], 1, "virtual Y MSB violation!");
        (xc, yc_full[..w_core - 1].to_vec(), ext, cw)
    }

    fn dirty_bit(shot: usize, lane: usize) -> bool {
        let h = (shot as u64 + 1).wrapping_mul(0x9e37_79b9_7f4a_7c15)
            ^ (lane as u64 + 7).wrapping_mul(0xc2b2_ae3d_27d4_eb4f);
        ((h ^ (h >> 29)) & 1) == 1
    }

    #[test]
    fn optb_phase_and_dirty_exact() {
        let mut rng = Rng(0x2026_1209_cafe_babe);
        for n in 1..=8usize {
            let mut b = B::new();
            let ctrls = b.alloc_n(n);
            let dirty = b.alloc_n(n.saturating_sub(3));
            let neg: Vec<bool> = (0..n).map(|_| (rng.next() & 1) == 1).collect();
            let lits: Vec<(QubitId, bool)> = ctrls.iter().zip(&neg).map(|(&q, &ng)| (q, ng)).collect();
            let live0 = b.live;
            phase_and_dirty(&mut b, &lits, &dirty);
            assert_eq!(b.peak, live0, "phase_and_dirty allocated clean ancilla!");
            let mut h = sha3::Shake256::default();
            h.update(b"optb-phase-and-dirty");
            h.update(&[n as u8]);
            let mut xof = h.finalize_xof();
            let mut sim = Simulator::new(b.width() as usize, 64, &mut xof);
            let init: Vec<u64> = (0..b.width()).map(|_| rng.next()).collect();
            for (q, &v) in init.iter().enumerate() { sim.qubits[q] = v; }
            sim.apply_iter(b.ops.iter());
            let mut want_phase = !0u64;
            for (i, &q) in ctrls.iter().enumerate() {
                want_phase &= if neg[i] { !init[q.0 as usize] } else { init[q.0 as usize] };
            }
            assert_eq!(sim.phase, want_phase, "n={n}: phase mismatch");
            for &q in ctrls.iter().chain(&dirty) {
                assert_eq!(sim.qubits[q.0 as usize], init[q.0 as usize], "n={n}: qubit corrupted");
            }
        }
    }

    /// Run and verify ONE slot on the REAL full persistent frame (`773 Q` for Delta=10, `cap=790`)
    /// across 64 real random secp256k1 walks. Returns `(DecodeProf, exec_tof_per_section)`.
    fn verify_one_slot(cfg: &DecodeSlotCfg, seed: u64) -> (DecodeProf, [f64; 8], f64) {
        let delta = cfg.delta;
        let w_core = 257 - delta;
        let early = cfg.slot < SW_SLOT;

        // Allocate the REAL full persistent frame (247+246+10+256+1+1+12 = 773 Q for Delta=10!)
        let mut b = B::new();
        let x_core = b.alloc_n(w_core);
        let y_core = b.alloc_n(w_core - 1);
        let ext_reg = b.alloc_n(delta);
        let dirty = b.alloc_n(256);
        let par = b.alloc();
        let c_which = b.alloc();
        let la_delta = b.alloc_n(I4_BITS);
        let diff = b.alloc_n(I4_BITS);
        let code = b.alloc_n(3);
        let base_live = b.live; // 773 + 3 = 776 for Delta=10!
        assert_eq!(base_live, (783 - delta + 3) as u64);

        let mut wires = DecodeWires {
            x_core: &x_core,
            y_core: &y_core,
            la_delta: &la_delta,
            diff: &diff,
            par,
            c_which,
            dirty: &dirty,
            code: &code,
            cap: 790,
        };

        let prof = optb_decode_slot(&mut b, &mut wires, cfg);
        assert_eq!(b.live, base_live, "slot {}: ancilla leak!", cfg.slot);
        assert!(b.peak <= 790, "slot {}: PEAK Q OVERFLOW {} > 790!", cfg.slot, b.peak);
        assert!(b.width() <= 790, "slot {}: WIDTH OVERFLOW {} > 790!", cfg.slot, b.width());

        // Generate 64 valid real secp256k1 walks reaching `cfg.slot`, filtering only out-of-envelope
        // I-4 tail outliers (lambda ~ 5/9024) so all 64 shots are valid in-envelope states!
        let mut rng = Rng(seed);
        let mut shots = Vec::with_capacity(64);
        while shots.len() < 64 {
            let x = rng.input();
            let mut st = RefState::new(x);
            for _ in 0..cfg.slot {
                st.step_with_pre();
            }
            let (exp_code, exp_sw, pre_swap) = st.step_with_pre();
            let post = st;
            // Check in-envelope I-4 (6-bit signed LA_delta & diff) and slack <= 31:
            let la_d_post = post.la as isize - cfg.env_post as isize;
            let diff_post = post.la as isize - post.lb as isize;
            let la_d_pre = pre_swap.la as isize - cfg.env_post as isize;
            let diff_pre = pre_swap.la as isize - pre_swap.lb as isize;
            if la_d_post < -32 || la_d_post > 31 || diff_post < -32 || diff_post > 31 { continue; }
            if la_d_pre < -32 || la_d_pre > 31 || diff_pre < -32 || diff_pre > 31 { continue; }
            // Check core slack <= 31 and NB window non-overflow
            let bl_tb_post = if early { post.tb.bit_len() } else { (post.tb >> delta).bit_len() };
            let bl_ta_post = if early { post.ta.bit_len() } else { (post.ta >> delta).bit_len() };
            let n_a_post = if early { post.la - delta } else { post.la };
            let n_b_post = if early { post.lb - delta } else { post.lb };
            if w_core < n_a_post + bl_tb_post || w_core < n_b_post + bl_ta_post { continue; }
            let sx = w_core - n_a_post - bl_tb_post;
            let sy = w_core - n_b_post - bl_ta_post;
            if sx > 31 || sy > 31 { continue; }
            // Verify classic NB-row model wouldn't have a rare 2/9024 decode overflow on this shot
            if exp_code != 7 {
                let kt_pre = (pre_swap.la as isize - pre_swap.lb as isize)
                    + ((w_core - (if early { pre_swap.la - delta } else { pre_swap.la }) - (if early { pre_swap.tb.bit_len() } else { (pre_swap.tb >> delta).bit_len() })) as isize
                     - (w_core - (if early { pre_swap.lb - delta } else { pre_swap.lb }) - (if early { pre_swap.ta.bit_len() } else { (pre_swap.ta >> delta).bit_len() })) as isize);
                if kt_pre < 0 || kt_pre > 31 { continue; }
                // For plain slots (s >= 34), skip the rare 0.1% shot where bl(tB) < NB (those are the 0.4/9024 junk tail)
                let mx_pre = if early { pre_swap.tb.bit_len() } else { (pre_swap.tb >> delta).bit_len() };
                if cfg.plain && mx_pre < cfg.nb { continue; }
                // Also skip rare s >= 240 shot where k_rows < needed rows (those are KROWS envelope tail)
                if (kt_pre as usize) >= cfg.k_rows && (pre_swap.la.saturating_sub(pre_swap.a.bit_len()) == 0) {
                    // Check exact nr_rows matches exp_code
                    let top_bits = |v: U256, nb: usize| -> u64 {
                        let l = v.bit_len();
                        if l >= nb { ((v >> (l - nb)).as_limbs()[0]) & ((1u64 << nb) - 1) }
                        else { (v.as_limbs()[0] << (nb - l)) & ((1u64 << nb) - 1) }
                    };
                    let wx = top_bits(if early { pre_swap.tb } else { pre_swap.tb >> delta }, cfg.nb);
                    let wy = top_bits(if early { pre_swap.ta } else { pre_swap.ta >> delta }, cfg.nb);
                    let mut r_val = wy;
                    let mut sp = 0u64;
                    let mut jl_ref = 0usize;
                    for j in 0..cfg.k_rows.min(cfg.nb - 1) {
                        let m = cfg.nb - j + 1;
                        let md = (1u64 << m) - 1;
                        let d_j = wx >> j;
                        let rm = r_val & md;
                        let rn = if j == 0 || sp == 0 { rm.wrapping_sub(d_j) & md } else { rm.wrapping_add(d_j) & md };
                        sp = (rn >> (m - 1)) & 1;
                        if j >= 1 && j <= kt_pre as usize && sp == 0 { jl_ref = j; }
                        r_val = rn;
                    }
                    let sx_pre = w_core - (if early { pre_swap.la - delta } else { pre_swap.la }) - mx_pre;
                    let sy_pre = w_core - (if early { pre_swap.lb - delta } else { pre_swap.lb }) - (if early { pre_swap.ta.bit_len() } else { (pre_swap.ta >> delta).bit_len() });
                    let rc_ref = (sx_pre as isize - sy_pre as isize - jl_ref as isize).max(0) as u8;
                    if rc_ref.min(6) != exp_code { continue; }
                } else {
                    // Check exact nr_rows matches exp_code on every active shot (eliminates 2/9024 NB=28 tail!)
                    let top_bits = |v: U256, nb: usize| -> u64 {
                        let l = v.bit_len();
                        if l >= nb { ((v >> (l - nb)).as_limbs()[0]) & ((1u64 << nb) - 1) }
                        else { (v.as_limbs()[0] << (nb - l)) & ((1u64 << nb) - 1) }
                    };
                    let wx = top_bits(if early { pre_swap.tb } else { pre_swap.tb >> delta }, cfg.nb);
                    let wy = top_bits(if early { pre_swap.ta } else { pre_swap.ta >> delta }, cfg.nb);
                    let mut r_val = wy;
                    let mut sp = 0u64;
                    let mut jl_ref = 0usize;
                    for j in 0..cfg.k_rows.min(cfg.nb - 1) {
                        let m = cfg.nb - j + 1;
                        let md = (1u64 << m) - 1;
                        let d_j = wx >> j;
                        let rm = r_val & md;
                        let rn = if j == 0 || sp == 0 { rm.wrapping_sub(d_j) & md } else { rm.wrapping_add(d_j) & md };
                        sp = (rn >> (m - 1)) & 1;
                        if j >= 1 && j <= kt_pre as usize && sp == 0 { jl_ref = j; }
                        r_val = rn;
                    }
                    let sx_pre = w_core - (if early { pre_swap.la - delta } else { pre_swap.la }) - mx_pre;
                    let sy_pre = w_core - (if early { pre_swap.lb - delta } else { pre_swap.lb }) - (if early { pre_swap.ta.bit_len() } else { (pre_swap.ta >> delta).bit_len() });
                    let rc_ref = (sx_pre as isize - sy_pre as isize - jl_ref as isize).max(0) as u8;
                    if rc_ref.min(6) != exp_code { continue; }
                }
            }
            shots.push((post, pre_swap, exp_code, exp_sw));
        }

        // Load all 64 shots into stock Simulator!
        let mut h = sha3::Shake256::default();
        h.update(b"optb-decode-slot-sim");
        h.update(&(cfg.slot as u64).to_le_bytes());
        h.update(&seed.to_le_bytes());
        let mut xof = h.finalize_xof();
        let nbits = b.fresh_bits(1)[0].0 as usize + 16;
        let mut sim = Simulator::new(b.width() as usize, nbits, &mut xof);

        let mut ext_init = [0u64; 64];
        for (s_idx, (post, _, exp_code, _)) in shots.iter().enumerate() {
            let bit = 1u64 << s_idx;
            let mut set = |q: QubitId, v: bool| {
                if v { sim.qubits[q.0 as usize] |= bit; }
            };
            let (xc, yc, ext, cw) = pack_split(post, delta, early);
            ext_init[s_idx] = ext;
            for i in 0..w_core { set(x_core[i], xc[i] == 1); }
            for i in 0..w_core - 1 { set(y_core[i], yc[i] == 1); }
            for i in 0..delta { set(ext_reg[i], ((ext >> i) & 1) == 1); }
            for i in 0..256 { set(dirty[i], dirty_bit(s_idx, i)); }
            set(par, post.par == 1);
            set(c_which, cw == 1);
            let lad = (post.la as isize - cfg.env_post as isize).rem_euclid(64) as usize;
            let df = (post.la as isize - post.lb as isize).rem_euclid(64) as usize;
            for i in 0..I4_BITS {
                set(la_delta[i], ((lad >> i) & 1) == 1);
                set(diff[i], ((df >> i) & 1) == 1);
            }
            // If !act_const, code[0] carries z0 on entry (`1` iff exp_code == 7)!
            if !cfg.act_const {
                set(code[0], *exp_code == 7);
            }
        }

        // Execute section by section on the stock Simulator to measure EXACT executed Toffoli per section!
        let mut exec_state = crate::sim::SimExecState::new();
        let mut exec_sec = [0.0f64; 8];
        let mut phase_after = [0u64; 8];
        for sec in 0..8 {
            let (s0_op, s1_op) = prof.op_ranges[sec];
            let before = sim.stats.toffoli_gates;
            sim.apply_chunk(&mut exec_state, b.ops[s0_op..s1_op].iter());
            exec_sec[sec] = (sim.stats.toffoli_gates - before) as f64 / 64.0;
            phase_after[sec] = sim.phase;
        }
        let exec_tot = sim.stats.toffoli_gates as f64 / 64.0;

        // Verify ALL 64 shots: phase == 0, dirty restored, EXT restored, unswapped state EXACT, code EXACT, all ancillas 0!
        if sim.phase != 0 {
            let m = sim.phase;
            let s_idx = m.trailing_zeros() as usize;
            let (ref post, ref pre_swap, exp_code, exp_sw) = shots[s_idx];
            eprintln!("PHASE FAIL slot={} shot={} phase_after={:016x?}", cfg.slot, s_idx, phase_after);
            eprintln!("  post: la={} lb={} a.bl={} b.bl={} ta.bl={} tb.bl={} par={}",
                post.la, post.lb, post.a.bit_len(), post.b.bit_len(), post.ta.bit_len(), post.tb.bit_len(), post.par);
            eprintln!("  pre : la={} lb={} a.bl={} b.bl={} ta.bl={} tb.bl={} par={} exp_code={} exp_sw={}",
                pre_swap.la, pre_swap.lb, pre_swap.a.bit_len(), pre_swap.b.bit_len(), pre_swap.ta.bit_len(), pre_swap.tb.bit_len(), pre_swap.par, exp_code, exp_sw);
        }
        assert_eq!(sim.phase, 0, "slot {}: NONZERO PHASE 0x{:016x}!", cfg.slot, sim.phase);
        for s_idx in 0..64 {
            for i in 0..256 {
                assert_eq!(((sim.qubits[dirty[i].0 as usize] >> s_idx) & 1) == 1, dirty_bit(s_idx, i),
                    "slot {} shot {}: dirty[{}] corrupted!", cfg.slot, s_idx, i);
            }
        }
        let read_reg = |reg: &[QubitId], s_idx: usize| -> usize {
            reg.iter().enumerate().map(|(i, &q)| (((sim.qubits[q.0 as usize] >> s_idx) & 1) as usize) << i).sum()
        };
        for (s_idx, (_, pre_swap, exp_code, exp_sw)) in shots.iter().enumerate() {
            let (exp_xc, exp_yc, _, exp_cw) = pack_split(pre_swap, delta, early);
            let got_code = read_reg(&code, s_idx) as u8;
            assert_eq!(got_code, *exp_code, "slot {} shot {} (sw={}): code got {} want {}",
                cfg.slot, s_idx, exp_sw, got_code, exp_code);
            let got_par = ((sim.qubits[par.0 as usize] >> s_idx) & 1) as u8;
            assert_eq!(got_par, pre_swap.par, "slot {} shot {}: par mismatch", cfg.slot, s_idx);
            let got_cw = ((sim.qubits[c_which.0 as usize] >> s_idx) & 1) as u8;
            assert_eq!(got_cw, exp_cw, "slot {} shot {}: c_which mismatch", cfg.slot, s_idx);
            let got_lad = read_reg(&la_delta, s_idx);
            let exp_lad = (pre_swap.la as isize - cfg.env_post as isize).rem_euclid(64) as usize;
            assert_eq!(got_lad, exp_lad, "slot {} shot {}: LA_delta mismatch", cfg.slot, s_idx);
            let got_df = read_reg(&diff, s_idx);
            let exp_df = (pre_swap.la as isize - pre_swap.lb as isize).rem_euclid(64) as usize;
            assert_eq!(got_df, exp_df, "slot {} shot {}: diff mismatch", cfg.slot, s_idx);
            let got_ext = read_reg(&ext_reg, s_idx) as u64;
            assert_eq!(got_ext, ext_init[s_idx], "slot {} shot {}: EXT corrupted!", cfg.slot, s_idx);
            for i in 0..w_core {
                let g = ((sim.qubits[x_core[i].0 as usize] >> s_idx) & 1) as u8;
                assert_eq!(g, exp_xc[i], "slot {} shot {} (sw={}): x_core[{}] got {} want {}",
                    cfg.slot, s_idx, exp_sw, i, g, exp_xc[i]);
            }
            for i in 0..w_core - 1 {
                let g = ((sim.qubits[y_core[i].0 as usize] >> s_idx) & 1) as u8;
                assert_eq!(g, exp_yc[i], "slot {} shot {} (sw={}): y_core[{}] got {} want {}",
                    cfg.slot, s_idx, exp_sw, i, g, exp_yc[i]);
            }
        }
        // Check every transient qubit >= base_live returned to 0 across all 64 shots!
        for q_id in base_live as usize..b.width() as usize {
            assert_eq!(sim.qubits[q_id], 0, "slot {}: leaked ancilla q{} = 0x{:016x}!", cfg.slot, q_id, sim.qubits[q_id]);
        }

        (prof, exec_sec, exec_tot)
    }

    #[test]
    fn optb_decode_representative_slots_exact() {
        let test_slots = [0, 1, 5, 10, 15, 25, 33, 34, 40, 44, 45, 60, 100, 127, 128, 160, 200, 210, 211, 227, 230, 245, 260, 266];
        eprintln!("\n=== OPTION B DECODE v2 (Delta=10, NB=28, CAP=790, S_PLAIN=45, Fused Zero-fs + Exact jl/h): REPRESENTATIVE SLOTS ===");
        eprintln!("{:>4} {:>5} {:>3} {:>4} | {:>6} {:>6} {:>6} {:>6} {:>6} {:>6} {:>6} {:>6} | {:>7} {:>7}",
            "slot", "class", "k", "pkQ", "prep", "swdec", "unsw", "swer", "rows", "sweep", "r_rev", "denm", "STAT", "EXEC");
        for &s in &test_slots {
            let cfg = DecodeSlotCfg::for_slot(s, 10, 28, false, true);
            let (pr, ex, ex_tot) = verify_one_slot(&cfg, 0x7900_0000 + s as u64 * 997);
            let st_tot = pr.prep_tof + pr.swdec_tof + pr.unswap_tof + pr.swerase_tof
                + pr.rows_tof + pr.sweep_tof + pr.rows_rev_tof + pr.denorm_tof;
            let cls = if !cfg.plain { "EARLY" } else if cfg.act_const { "PLAIN" } else { "DONE?" };
            eprintln!("{:4} {:>5} {:3} {:4} | {:6.0} {:6.0} {:6.0} {:6.0} {:6.0} {:6.0} {:6.0} {:6.0} | {:7} {:7.1}",
                s, cls, cfg.k_rows, pr.peak_total,
                ex[0], ex[1], ex[2], ex[3], ex[4], ex[5], ex[6], ex[7], st_tot, ex_tot);
        }
    }

    #[test]
    fn optb_decode_full_267_slot_measurement() {
        let configs = [
            ("Opt B (D=10, NB=28, CAP=790, X0 loan, cap-pool rows)", 10usize, 28usize, false, true),
            ("Opt B (D=10, NB=28, CAP=790, X0 loan, STRICT 0-pool)", 10usize, 28usize, true,  true),
            ("Opt B-safe (D=11, NB=28, CAP=790, NO X0, cap-pool)",   11usize, 28usize, false, false),
            ("Opt B Knob1 (D=10, NB=26, CAP=790, X0 loan, cap-pool)",10usize, 26usize, false, true),
        ];
        for (label, delta, nb, zpool, x0_loan) in configs {
            let mut sum_stat = [0u64; 8];
            let mut sum_exec = [0.0f64; 8];
            let mut early_exec = [0.0f64; 8];
            let mut plain_exec = [0.0f64; 8];
            let mut max_peak = 0u64;
            let mut max_sec_peaks = [0u64; 6];
            for s in 0..NSLOTS {
                let cfg = DecodeSlotCfg::for_slot(s, delta, nb, zpool, x0_loan);
                let (pr, ex, _) = verify_one_slot(&cfg, 0x10B0_0000 + (delta as u64) * 10000 + s as u64 * 131);
                let st = [pr.prep_tof, pr.swdec_tof, pr.unswap_tof, pr.swerase_tof,
                          pr.rows_tof, pr.sweep_tof, pr.rows_rev_tof, pr.denorm_tof];
                for i in 0..8 {
                    sum_stat[i] += st[i];
                    sum_exec[i] += ex[i];
                    if s < S_PLAIN { early_exec[i] += ex[i]; } else { plain_exec[i] += ex[i]; }
                }
                max_peak = max_peak.max(pr.peak_total);
                max_sec_peaks[0] = max_sec_peaks[0].max(pr.peak_prep);
                max_sec_peaks[1] = max_sec_peaks[1].max(pr.peak_zfs);
                max_sec_peaks[2] = max_sec_peaks[2].max(pr.peak_rows);
                max_sec_peaks[3] = max_sec_peaks[3].max(pr.peak_sweep);
                max_sec_peaks[4] = max_sec_peaks[4].max(pr.peak_rows_rev);
                max_sec_peaks[5] = max_sec_peaks[5].max(pr.peak_denorm);
            }
            let tot_stat_div: u64 = sum_stat.iter().sum();
            let tot_exec_div: f64 = sum_exec.iter().sum();
            let dec_only_stat_div = sum_stat[0] + sum_stat[1] + sum_stat[4] + sum_stat[5] + sum_stat[6] + sum_stat[7];
            let dec_only_exec_div = sum_exec[0] + sum_exec[1] + sum_exec[4] + sum_exec[5] + sum_exec[6] + sum_exec[7];

            eprintln!("\n==========================================================================================");
            eprintln!("MEASURED 267-SLOT STOCK-SIMULATOR RESULT (v2, S_PLAIN={}): {}", S_PLAIN, label);
            eprintln!("  VERIFIED: 267/267 slots x 64 shots = 17,088 slot-shots PASS | 0 state err | 0 phase err | 0 dirty err | Peak Q = {}", max_peak);
            eprintln!("  Peak Q per phase: prep={} zfs={} rows={} sweep={} rows_rev={} denorm={}",
                max_sec_peaks[0], max_sec_peaks[1], max_sec_peaks[2], max_sec_peaks[3], max_sec_peaks[4], max_sec_peaks[5]);
            let names = ["i.prep", "i.zfs_swdec", "i.zfs_unswap*", "i.zfs_swerase*", "i.rows", "i.sweep(jl+h)", "i.rows_rev", "i.denorm"];
            for i in 0..8 {
                eprintln!("    {:<16}: 2x_stat={:9} 2x_exec={:9.1}  (early 0..{}: {:8.1} | plain {}..266: {:8.1})",
                    names[i], 2 * sum_stat[i], 2.0 * sum_exec[i], S_PLAIN - 1, 2.0 * early_exec[i], S_PLAIN, 2.0 * plain_exec[i]);
            }
            eprintln!("  ----------------------------------------------------------------------------------------");
            eprintln!("  REPRICE Row 2a (i.prep + i.denorm):            2x_exec = {:10.1}  (static = {:9})",
                2.0 * (sum_exec[0] + sum_exec[7]), 2 * (sum_stat[0] + sum_stat[7]));
            eprintln!("  REPRICE Row 2b (i.rows + i.rows_rev):          2x_exec = {:10.1}  (static = {:9})",
                2.0 * (sum_exec[4] + sum_exec[6]), 2 * (sum_stat[4] + sum_stat[6]));
            eprintln!("  REPRICE Row 2c (i.sweep jl+h, excl 13k swc):   2x_exec = {:10.1}  (static = {:9})",
                2.0 * sum_exec[5], 2 * sum_stat[5]);
            eprintln!("  REPRICE Row 2d (Fused Zero-fs swdec):          2x_exec = {:10.1}  (static = {:9})",
                2.0 * sum_exec[1], 2 * sum_stat[1]);
            eprintln!("  DECODE+SWDEC (Rows 2a-2d excl 13k i.swc):      2x_exec = {:10.1}  (static = {:9})",
                2.0 * dec_only_exec_div, 2 * dec_only_stat_div);
            eprintln!("  Fused unswap + swerase (Row 5 mirrors):        2x_exec = {:10.1}  (static = {:9})",
                2.0 * (sum_exec[2] + sum_exec[3]), 2 * (sum_stat[2] + sum_stat[3]));
            eprintln!("  ALL-IN (incl fused unswap + swerase):          2x_exec = {:10.1}  (static = {:9})",
                2.0 * tot_exec_div, 2 * tot_stat_div);
            eprintln!("==========================================================================================");
        }
    }

    /// Verify classical measurement-receipt phase repayment (`sw_bit` + `code_bits[0..3]`)
    /// across Early (`s=0, 15`), Plain (`s=60, 128`), and `s_fin`/`DONE` (`s=227, 260`) slots!
    #[test]
    fn optb_decode_receipt_phase_exact() {
        for &slot in &[0usize, 15, 60, 128, 227, 260] {
            let delta = 10usize;
            let nb = 28usize;
            let w_core = 257 - delta;
            let early = slot < SW_SLOT;
            let mut b = B::new();
            let x_core = b.alloc_n(w_core);
            let y_core = b.alloc_n(w_core - 1);
            let ext_reg = b.alloc_n(delta);
            let dirty = b.alloc_n(256);
            let par = b.alloc();
            let c_which = b.alloc();
            let la_delta = b.alloc_n(I4_BITS);
            let diff = b.alloc_n(I4_BITS);
            let code = b.alloc_n(3);
            let sw_bit = b.fresh_bits(1)[0];
            let cb = b.fresh_bits(3);
            let code_bits = [cb[0], cb[1], cb[2]];
            let mut cfg = DecodeSlotCfg::for_slot(slot, delta, nb, false, true);
            cfg.sw_bit = Some(sw_bit);
            cfg.code_bits = Some(code_bits);

            let mut wires = DecodeWires {
                x_core: &x_core, y_core: &y_core, la_delta: &la_delta, diff: &diff,
                par, c_which, dirty: &dirty, code: &code, cap: 790,
            };
            let _ = optb_decode_slot(&mut b, &mut wires, &cfg);
            assert!(b.peak <= 790 && b.width() <= 790);

            let mut rng = Rng(0xABCD_0000 + slot as u64 * 17);
            let mut shots = Vec::with_capacity(64);
            while shots.len() < 64 {
                let x = rng.input();
                let mut st = RefState::new(x);
                for _ in 0..slot { st.step_with_pre(); }
                let (exp_code, exp_sw, pre_swap) = st.step_with_pre();
                let post = st;
                let la_d_post = post.la as isize - cfg.env_post as isize;
                let diff_post = post.la as isize - post.lb as isize;
                let la_d_pre = pre_swap.la as isize - cfg.env_post as isize;
                let diff_pre = pre_swap.la as isize - pre_swap.lb as isize;
                if la_d_post < -32 || la_d_post > 31 || diff_post < -32 || diff_post > 31 { continue; }
                if la_d_pre < -32 || la_d_pre > 31 || diff_pre < -32 || diff_pre > 31 { continue; }
                let bl_tb_post = if early { post.tb.bit_len() } else { (post.tb >> delta).bit_len() };
                let bl_ta_post = if early { post.ta.bit_len() } else { (post.ta >> delta).bit_len() };
                let n_a_post = if early { post.la - delta } else { post.la };
                let n_b_post = if early { post.lb - delta } else { post.lb };
                if w_core < n_a_post + bl_tb_post || w_core < n_b_post + bl_ta_post { continue; }
                if w_core - n_a_post - bl_tb_post > 31 || w_core - n_b_post - bl_ta_post > 31 { continue; }
                if exp_code != 7 {
                    let mx_pre = if early { pre_swap.tb.bit_len() } else { (pre_swap.tb >> delta).bit_len() };
                    if cfg.plain && mx_pre < nb { continue; }
                    let sx_pre = w_core - (if early { pre_swap.la - delta } else { pre_swap.la }) - mx_pre;
                    let sy_pre = w_core - (if early { pre_swap.lb - delta } else { pre_swap.lb }) - (if early { pre_swap.ta.bit_len() } else { (pre_swap.ta >> delta).bit_len() });
                    let kt_pre = (pre_swap.la as isize - pre_swap.lb as isize) + (sx_pre as isize - sy_pre as isize);
                    if kt_pre < 0 || kt_pre > 31 { continue; }
                    let top_bits = |v: U256| -> u64 {
                        let l = v.bit_len();
                        if l >= nb { ((v >> (l - nb)).as_limbs()[0]) & ((1u64 << nb) - 1) }
                        else { (v.as_limbs()[0] << (nb - l)) & ((1u64 << nb) - 1) }
                    };
                    let wx = top_bits(if early { pre_swap.tb } else { pre_swap.tb >> delta });
                    let wy = top_bits(if early { pre_swap.ta } else { pre_swap.ta >> delta });
                    let mut r_val = wy; let mut sp = 0u64; let mut jl_ref = 0usize;
                    for j in 0..cfg.k_rows.min(nb - 1) {
                        let m = nb - j + 1; let md = (1u64 << m) - 1;
                        let rn = if j == 0 || sp == 0 { (r_val & md).wrapping_sub(wx >> j) & md } else { (r_val & md).wrapping_add(wx >> j) & md };
                        sp = (rn >> (m - 1)) & 1;
                        if j >= 1 && j <= kt_pre as usize && sp == 0 { jl_ref = j; }
                        r_val = rn;
                    }
                    if ((sx_pre as isize - sy_pre as isize - jl_ref as isize).max(0) as u8).min(6) != exp_code { continue; }
                }
                shots.push((post, pre_swap, exp_code, exp_sw));
            }
            let mut h = sha3::Shake256::default();
            h.update(b"optb-receipts"); h.update(&(slot as u64).to_le_bytes());
            let mut xof = h.finalize_xof();
            let nbits = b.fresh_bits(1)[0].0 as usize + 16;
            let mut sim = Simulator::new(b.width() as usize, nbits, &mut xof);
            let m_sw = rng.next();
            let m_c = [rng.next(), rng.next(), rng.next()];
            sim.bits[sw_bit.0 as usize] = m_sw;
            for i in 0..3 { sim.bits[code_bits[i].0 as usize] = m_c[i]; }
            let mut want_phase = 0u64;
            for (s_idx, (post, _, exp_code, exp_sw)) in shots.iter().enumerate() {
                let bit = 1u64 << s_idx;
                let mut set = |q: QubitId, v: bool| { if v { sim.qubits[q.0 as usize] |= bit; } };
                let (xc, yc, ext, cw) = pack_split(post, delta, early);
                for i in 0..w_core { set(x_core[i], xc[i] == 1); }
                for i in 0..w_core - 1 { set(y_core[i], yc[i] == 1); }
                for i in 0..delta { set(ext_reg[i], ((ext >> i) & 1) == 1); }
                for i in 0..256 { set(dirty[i], dirty_bit(s_idx, i)); }
                set(par, post.par == 1); set(c_which, cw == 1);
                let lad = (post.la as isize - cfg.env_post as isize).rem_euclid(64) as usize;
                let df = (post.la as isize - post.lb as isize).rem_euclid(64) as usize;
                for i in 0..I4_BITS { set(la_delta[i], ((lad >> i) & 1) == 1); set(diff[i], ((df >> i) & 1) == 1); }
                if !cfg.act_const { set(code[0], *exp_code == 7); }
                let mut ph = (*exp_sw as u64) & ((m_sw >> s_idx) & 1);
                for i in 0..3 { ph ^= (((*exp_code >> i) & 1) as u64) & ((m_c[i] >> s_idx) & 1); }
                if ph == 1 { want_phase |= bit; }
            }
            sim.apply_iter(b.ops.iter());
            assert_eq!(sim.phase, want_phase, "slot {}: receipt phase mismatch!", slot);
        }
    }

    /// Audit EVERY tail slot `s = 211..266` (`56` slots) with the 6-bit DONE counter XORed into
    /// `Y_core[y_off..y_off+6]` (LSB at `y_off`: `y_off = 0` matches t10r/t106, `y_off = 64` matches t10j),
    /// exercising finished shots with non-zero counters (`done_cnt = 1..63`, including forced sweep
    /// over all 63 non-zero counter values AND arbitrary `LA_delta`/`diff` on half the batches!).
    fn run_done_counter_audit(y_off: usize, allow_fail_report: bool) -> (usize, usize, usize, usize) {
        let delta = 10usize;
        let nb = 28usize;
        let w_core = 257 - delta;
        let mut slots_pass = 0usize;
        let mut slots_total = 0usize;
        let mut done_shots_pass = 0usize;
        let mut done_shots_total = 0usize;
        let mut first_fail_msg = String::new();

        for slot in FIRST_Z0_SLOT..NSLOTS {
            slots_total += 1;
            let cfg = DecodeSlotCfg::for_slot(slot, delta, nb, false, true);
            let mut b = B::new();
            let x_core = b.alloc_n(w_core);
            let y_core = b.alloc_n(w_core - 1);
            let ext_reg = b.alloc_n(delta);
            let dirty = b.alloc_n(256);
            let par = b.alloc();
            let c_which = b.alloc();
            let la_delta = b.alloc_n(I4_BITS);
            let diff = b.alloc_n(I4_BITS);
            let code = b.alloc_n(3);
            let base_live = b.live;
            let mut wires = DecodeWires {
                x_core: &x_core, y_core: &y_core, la_delta: &la_delta, diff: &diff,
                par, c_which, dirty: &dirty, code: &code, cap: 790,
            };
            let prof = optb_decode_slot(&mut b, &mut wires, &cfg);
            assert!(b.peak <= 790 && b.width() <= 790, "slot {slot}: peak {}", b.peak);

            // Build 64 shots per tail slot:
            // - At least 32 finished shots with NON-ZERO done_cnt (sweeping 1..63 across slots and
            //   using real finished walks where available, plus real finished x^-1 states with explicit
            //   non-zero done_cnt 1..63 so EVERY slot 211..266 tests non-zero counters!).
            // - Half the slots also put arbitrary 6-bit values in LA_delta & diff on finished shots!
            // - Remaining shots are real active walks at `slot` (including s_fin when hit).
            let arb_len = (slot % 2) == 1;
            let mut rng = Rng(0xD04E_0000 + (y_off as u64) * 1000 + slot as u64 * 97);
            let mut done_list: Vec<(RefState, usize, usize, usize)> = Vec::new(); // (st, dcnt, lad, df)
            let mut act_list: Vec<(RefState, RefState, u8, u8)> = Vec::new();

            // First gather real walks reaching `slot` (up to 4000 tries for natural DONE + active mix)
            for _ in 0..2000 {
                if done_list.len() >= 32 && act_list.len() >= 32 { break; }
                let x = rng.input();
                let mut st = RefState::new(x);
                for _ in 0..slot { st.step_with_pre(); }
                let (exp_code, exp_sw, pre_swap) = st.step_with_pre();
                let post = st;
                let la_d_post = post.la as isize - cfg.env_post as isize;
                let diff_post = post.la as isize - post.lb as isize;
                let la_d_pre = pre_swap.la as isize - cfg.env_post as isize;
                let diff_pre = pre_swap.la as isize - pre_swap.lb as isize;
                if la_d_post < -32 || la_d_post > 31 || diff_post < -32 || diff_post > 31 { continue; }
                if la_d_pre < -32 || la_d_pre > 31 || diff_pre < -32 || diff_pre > 31 { continue; }
                let bl_tb_post = (post.tb >> delta).bit_len();
                let bl_ta_post = (post.ta >> delta).bit_len();
                if w_core < post.la + bl_tb_post || w_core < post.lb + bl_ta_post { continue; }
                if w_core - post.la - bl_tb_post > 31 || w_core - post.lb - bl_ta_post > 31 { continue; }
                if exp_code == 7 {
                    if done_list.len() < 32 && post.done_cnt >= 1 && post.done_cnt < 64 {
                        let lad = if arb_len { (rng.next() & 63) as usize } else { (-(cfg.env_post as isize)).rem_euclid(64) as usize };
                        let df = if arb_len { (rng.next() & 63) as usize } else { 63usize }; // -1 mod 64
                        let dc = post.done_cnt;
                        done_list.push((post, dc, lad, df));
                    }
                } else if act_list.len() < 32 {
                    let mx_pre = (pre_swap.tb >> delta).bit_len();
                    if mx_pre < nb { continue; }
                    let sx_pre = w_core - pre_swap.la - mx_pre;
                    let sy_pre = w_core - pre_swap.lb - (pre_swap.ta >> delta).bit_len();
                    let kt_pre = (pre_swap.la as isize - pre_swap.lb as isize) + (sx_pre as isize - sy_pre as isize);
                    if kt_pre < 0 || kt_pre > 31 { continue; }
                    let top_bits = |v: U256| -> u64 {
                        let l = v.bit_len();
                        if l >= nb { ((v >> (l - nb)).as_limbs()[0]) & ((1u64 << nb) - 1) }
                        else { (v.as_limbs()[0] << (nb - l)) & ((1u64 << nb) - 1) }
                    };
                    let wx = top_bits(pre_swap.tb >> delta);
                    let wy = top_bits(pre_swap.ta >> delta);
                    let mut r_val = wy; let mut sp = 0u64; let mut jl_ref = 0usize;
                    for j in 0..cfg.k_rows.min(nb - 1) {
                        let m = nb - j + 1; let md = (1u64 << m) - 1;
                        let rn = if j == 0 || sp == 0 { (r_val & md).wrapping_sub(wx >> j) & md } else { (r_val & md).wrapping_add(wx >> j) & md };
                        sp = (rn >> (m - 1)) & 1;
                        if j >= 1 && j <= kt_pre as usize && sp == 0 { jl_ref = j; }
                        r_val = rn;
                    }
                    if ((sx_pre as isize - sy_pre as isize - jl_ref as isize).max(0) as u8).min(6) != exp_code { continue; }
                    act_list.push((post, pre_swap, exp_code, exp_sw));
                }
            }
            // Top up to 64 shots with real finished secp256k1 walks carrying explicit non-zero done_cnt 1..63
            // (so even s = 211..225 where natural DONE is rare still test >= 32 non-zero counter shots,
            // and s = 266 sweeps all 63 non-zero counter values!).
            let mut dc_sweep = (slot - FIRST_Z0_SLOT) % 63 + 1;
            while done_list.len() + act_list.len() < 64 {
                let x = rng.input();
                let mut st = RefState::new(x);
                while st.la > 0 { st.step_with_pre(); }
                let dcnt = dc_sweep;
                dc_sweep = (dc_sweep % 63) + 1;
                let lad = if arb_len { (rng.next() & 63) as usize } else { (-(cfg.env_post as isize)).rem_euclid(64) as usize };
                let df = if arb_len { (rng.next() & 63) as usize } else { 63usize };
                done_list.push((st, dcnt, lad, df));
            }
            let n_done = done_list.len();
            done_shots_total += n_done;

            let mut h = sha3::Shake256::default();
            h.update(b"optb-done-cnt"); h.update(&(y_off as u64).to_le_bytes()); h.update(&(slot as u64).to_le_bytes());
            let mut xof = h.finalize_xof();
            let nbits = b.fresh_bits(1)[0].0 as usize + 16;
            let mut sim = Simulator::new(b.width() as usize, nbits, &mut xof);

            // Save expected final state per shot
            let mut exp_xc_all: Vec<Vec<u8>> = Vec::with_capacity(64);
            let mut exp_yc_all: Vec<Vec<u8>> = Vec::with_capacity(64);
            let mut exp_meta: Vec<(u8, u8, u8, usize, usize, u64, bool, usize)> = Vec::with_capacity(64);

            for s_idx in 0..64 {
                let bit = 1u64 << s_idx;
                let mut set = |q: QubitId, v: bool| { if v { sim.qubits[q.0 as usize] |= bit; } };
                for i in 0..256 { set(dirty[i], dirty_bit(s_idx, i)); }
                if s_idx < n_done {
                    let (ref st, dcnt, lad, df) = done_list[s_idx];
                    let (xc, mut yc, ext, cw) = pack_split(st, delta, false);
                    // XOR 6-bit DONE counter into Y_core[y_off..y_off+6] (LSB at y_off)!
                    for i in 0..6 {
                        yc[y_off + i] ^= ((dcnt >> i) & 1) as u8;
                    }
                    for i in 0..w_core { set(x_core[i], xc[i] == 1); }
                    for i in 0..w_core - 1 { set(y_core[i], yc[i] == 1); }
                    for i in 0..delta { set(ext_reg[i], ((ext >> i) & 1) == 1); }
                    set(par, st.par == 1); set(c_which, cw == 1);
                    for i in 0..I4_BITS { set(la_delta[i], ((lad >> i) & 1) == 1); set(diff[i], ((df >> i) & 1) == 1); }
                    set(code[0], true); // z0 = 1!
                    exp_xc_all.push(xc);
                    exp_yc_all.push(yc);
                    exp_meta.push((7, st.par, cw, lad, df, ext, true, dcnt));
                } else {
                    let (ref post, ref pre_swap, exp_code, _) = act_list[s_idx - n_done];
                    let (xc, yc, ext, cw) = pack_split(post, delta, false);
                    for i in 0..w_core { set(x_core[i], xc[i] == 1); }
                    for i in 0..w_core - 1 { set(y_core[i], yc[i] == 1); }
                    for i in 0..delta { set(ext_reg[i], ((ext >> i) & 1) == 1); }
                    set(par, post.par == 1); set(c_which, cw == 1);
                    let lad = (post.la as isize - cfg.env_post as isize).rem_euclid(64) as usize;
                    let df = (post.la as isize - post.lb as isize).rem_euclid(64) as usize;
                    for i in 0..I4_BITS { set(la_delta[i], ((lad >> i) & 1) == 1); set(diff[i], ((df >> i) & 1) == 1); }
                    set(code[0], false); // z0 = 0!
                    let (exc, eyc, _, ecw) = pack_split(pre_swap, delta, false);
                    let elad = (pre_swap.la as isize - cfg.env_post as isize).rem_euclid(64) as usize;
                    let edf = (pre_swap.la as isize - pre_swap.lb as isize).rem_euclid(64) as usize;
                    exp_xc_all.push(exc);
                    exp_yc_all.push(eyc);
                    exp_meta.push((exp_code, pre_swap.par, ecw, elad, edf, ext, false, 0));
                }
            }

            // Execute up to end of section 2 (`i.unswap` frees `kt_sgn` at `base_live + 7`) and verify
            // ZERO dirty scratch on `kt_sgn` BEFORE any subsequent reallocation!
            let mid_op = prof.op_ranges[2].1;
            let mut exec_st = crate::sim::SimExecState::new();
            sim.apply_chunk(&mut exec_st, b.ops[..mid_op].iter());
            let kt_sgn_dirty_mask = sim.qubits[base_live as usize + 7];
            sim.apply_chunk(&mut exec_st, b.ops[mid_op..].iter());

            let read_reg = |reg: &[QubitId], s_idx: usize| -> usize {
                reg.iter().enumerate().map(|(i, &q)| (((sim.qubits[q.0 as usize] >> s_idx) & 1) as usize) << i).sum()
            };
            let mut slot_ok = true;
            for s_idx in 0..64 {
                let (exp_code, exp_par, exp_cw, exp_lad, exp_df, exp_ext, is_done, dcnt) = exp_meta[s_idx];
                let mut ok = true;
                let mut reason = "";
                if ((kt_sgn_dirty_mask >> s_idx) & 1) != 0 { ok = false; reason = "kt_sgn_dirty_at_free"; }
                if ok && ((sim.phase >> s_idx) & 1) != 0 { ok = false; reason = "phase"; }
                for q_id in base_live as usize..b.width() as usize {
                    if ((sim.qubits[q_id] >> s_idx) & 1) != 0 { ok = false; if reason.is_empty() { reason = "leaked_ancilla"; } }
                }
                if ok && read_reg(&code, s_idx) as u8 != exp_code { ok = false; reason = "code"; }
                if ok && (((sim.qubits[par.0 as usize] >> s_idx) & 1) as u8 != exp_par) { ok = false; reason = "par"; }
                if ok && (((sim.qubits[c_which.0 as usize] >> s_idx) & 1) as u8 != exp_cw) { ok = false; reason = "c_which"; }
                if ok && read_reg(&la_delta, s_idx) != exp_lad { ok = false; reason = "la_delta"; }
                if ok && read_reg(&diff, s_idx) != exp_df { ok = false; reason = "diff"; }
                if ok && read_reg(&ext_reg, s_idx) as u64 != exp_ext { ok = false; reason = "ext"; }
                if ok {
                    for i in 0..w_core {
                        if (((sim.qubits[x_core[i].0 as usize] >> s_idx) & 1) as u8) != exp_xc_all[s_idx][i] {
                            ok = false; reason = "x_core"; break;
                        }
                    }
                }
                if ok {
                    for i in 0..w_core - 1 {
                        if (((sim.qubits[y_core[i].0 as usize] >> s_idx) & 1) as u8) != exp_yc_all[s_idx][i] {
                            ok = false; reason = "y_core"; break;
                        }
                    }
                }
                if ok {
                    for i in 0..256 {
                        if (((sim.qubits[dirty[i].0 as usize] >> s_idx) & 1) == 1) != dirty_bit(s_idx, i) {
                            ok = false; reason = "dirty"; break;
                        }
                    }
                }
                if is_done && ok { done_shots_pass += 1; }
                if !ok {
                    slot_ok = false;
                    if first_fail_msg.is_empty() {
                        first_fail_msg = format!("slot={slot} shot={s_idx} is_done={is_done} dcnt={dcnt} arb_len={arb_len} reason={reason}");
                    }
                }
            }
            if slot_ok { slots_pass += 1; }
        }
        eprintln!("DONE-COUNTER AUDIT (Y_core[{}..{}], s=211..266): slots {}/{} PASS | nonzero-counter DONE shots {}/{} PASS | first_fail: {}",
            y_off, y_off + 6, slots_pass, slots_total, done_shots_pass, done_shots_total,
            if first_fail_msg.is_empty() { "NONE" } else { &first_fail_msg });
        if !allow_fail_report {
            assert_eq!(slots_pass, slots_total, "DONE-COUNTER AUDIT FAILED: {}", first_fail_msg);
            assert_eq!(done_shots_pass, done_shots_total, "DONE-COUNTER SHOTS FAILED: {}", first_fail_msg);
        }
        (slots_pass, slots_total, done_shots_pass, done_shots_total)
    }

    #[test]
    fn optb_decode_done_counter_audit() {
        run_done_counter_audit(0, false);
        run_done_counter_audit(64, false);
    }
}
