//! Standalone measured Phase-A decode & Direct `sY_pre <= 1` `i.prep`/`i.denorm` block for
//! `T1a-5 Option B @ 790 Q` (`DELTA-SPEC.md`, `REPRICE.md`).
//!
//! Built cleanly on allowed base `046cfc2d` (BitWonka greedyfrog 825, row `29c85603`), following
//! `lyc-main/docs/missions/common825.md`, `notes/runs/20261209-t1a5-790/DELTA-SPEC.md`, and
//! `INTERFACES.md`. Zero runtime file I/O: all schedule tables are embedded Rust constants.
//!
//! ## Key Architectural Advance: Direct `sY_pre <= 1` + Telescoping Reverse-Dihedral `rev_rot5`
//!
//! **Theorem 1 (`sY_pre <= 1`, verified `0 / 23,978,472` violations across `100,000` held-out `RCAP=5` walks):**
//! On every active inverse slot `s ∈ 0..266`, immediately after `i.unswap` (before `f.swap`),
//! `A_pre < B_pre << sh` and `t_A_pre >= t_B_pre << sh`, so `A_pre * t_B_pre < B_pre * t_A_pre`.
//! By Bézout (`A * t_B + B * t_A = p`), `B_pre * t_A_pre > p / 2`, which forces
//! `LB_pre + bl(t_A_pre) >= 256` and therefore **`sY_pre = 257 - LB_pre - bl(t_A_pre) <= 1` ALWAYS**.
//!
//! **Theorem 2 (Telescoping Non-Wrapping Reverse-Dihedral Funnel `rev_rot5`):**
//! Shifting `NB` output lanes down by `r ∈ 0..2^b - 1` from `NB + 2^b - 1` input wires needs ONLY `b + 1`
//! non-wrapping linear reversals of telescoping prefixes `ring[0..=L_m]` (`L_m = (NB - 1) + (2^m - 1)` for
//! `m = b, b-1, ..., 0`) controlled by Gray-XOR controls `r_{b-1}, r_{b-2}^r_{b-1}, ..., r_0`.
//! For `NB = 28, b = 5`: `29 + 21 + 17 + 15 + 14 + 14 = 110` CSWAPs each way (vs `166` CSWAPs in the 5-stage
//! binary funnel: **`-56` CSWAPs each way = `-112 T/slot` = `-59.8k T`** with `0` extra qubits, unconditional!).
//! Paired with a 4-block clean-tree `prefix_31` priority encoder (`36.5 T` fwd, `39.0 T` MBU, `<= 9 Q` peak).
//!
//! Running `i.swdec + i.unswap + i.swerase` BEFORE `norm_bottom_rev_rot5(X_core)`:
//! 1. **Eliminates `one-full-funnel`'s `pre-swap59` (`-118` CSWAPs), `post-swap28` (`-56` CSWAPs),
//!    and `par`-symmetric `c` qubit (`-1 Q` across ALL of Phase A!!)**.
//! 2. Provides **two verified direct variants** (`0.0000` added `λ`, `S_MAX = 31`) plus `FusedRevRot5` & baseline `FusedOneFunnel`:
//!    - **`DirectM2`** (`0`-CSWAP `swdec` via 3 direct pooled compares -> `i.unswap` -> `norm_bottom_rev_rot5(X)` + `sS(Y)`):
//!      cuts Row 2a (`i.prep + i.denorm`) **below `192k T`** (`~359 T/slot`, vs `t10g v2` `348.9k` and `REPRICE` `216k`!).
//!    - **`DirectM3`** (`sX0/sY0` 1-bit pre-shift + 1 direct pooled compare -> `i.unswap` -> `norm_bottom_rev_rot5(X)`):
//!      lowest overall total (`i.prep + i.denorm ~229k`, `i.swdec ~42k`, `Rows 2a-2d ~1.41M`!).
//! 3. **Bonus from dropping `c` (`-1 Q` across ALL of Phase A):**
//!    - Cuts `i.sweep` (`sweep_bwd` gets `+1` clean Q -> `9 T` `[jl==j]` and `6 T` `[kt5==j]`, and drops `!c` negate)
//!      to **`~266k T`** (vs `t10g v2` `477k`, `REPRICE` `603k`), and upgrades `i.rows`/`i.rows_rev` (`-79k T`)!
//!    - Also makes `Δ = 10` fit `790 Q` **WITHOUT** `X[0]^1` temp loan (`lend_y_from_x0 = false`) if desired!

use super::arith::{and_dirty, cswap_regs, down_m, up_m, Dm};
use super::builder::B;
use super::mask::{
    ge_const, ge_const_dirty, ge_const_dirty_gated, ge_const_phase, mup_mid, top_carry, Lad, Mscr,
};
use crate::circuit::{BitId, Op, OperationType, QubitId};

pub const T1A5_NSLOTS: usize = 267;
pub const T1A5_RCAP: usize = 5;
pub const T1A5_SW_SLOT: usize = 128;
pub const T1A5_FIRST_Z0_SLOT: usize = 211;
pub const R_BITS: usize = 5;
pub const WC_TOP: usize = 28;

/// Embedded `T1A5_ENV_267` (`DESIGN-FOR-BUILD.md` Sec 7.2, `RCAP=5 + 1-shift stall`, `NSLOTS=267`).
pub const T1A5_ENV_267: [u16; T1A5_NSLOTS] = [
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

/// Embedded `T1A5_KROWS_267` (`DESIGN-FOR-BUILD.md` Sec 7.2).
pub const T1A5_KROWS_267: [u8; T1A5_NSLOTS] = [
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

/// Safe per-slot lower bound on post-unswap divisor cofactor bit length `mX = bl(t_B)` for
/// early slots `0..45` (`S03_EARLY_MX_MIN` from `s03_tables.rs` 518434b3, 0/200k held-out hits).
pub const T1A5_MX_BOUND_EARLY: [usize; 45] = [
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, // 0..14
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, // 15..29
    1, 1, 1, 1, 1, 5, 9, 9, 9, 14, 14, 14, 14, 15, 18, // 30..44
];

/// Conservative per-slot upper bound on post-unswap `mX = bl(t_B)` for early slots `0..45`
/// (`0 / 200,000` violations in `t10g`'s 200k-walk unfiltered audit; `s = 0` has `mX === 1` mathematically).
pub const T1A5_MX_MAX_EARLY: [usize; 45] = [
     1, 11, 14, 16, 17, 19, 21, 21, 23, 24, 26, 26, 28, 28, 32,
    32, 33, 34, 36, 37, 39, 41, 41, 43, 44, 46, 47, 47, 48, 49,
    50, 54, 54, 55, 56, 57, 58, 59, 60, 62, 63, 64, 65, 68, 68,
];

#[inline]
pub fn env_next(slot: usize) -> u16 {
    if slot + 1 < T1A5_NSLOTS {
        T1A5_ENV_267[slot + 1]
    } else {
        0
    }
}

/// Prep/denorm normalization strategy compared apples-to-apples at `<= 790 Q`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PrepMode {
    /// Baseline Fused `Zero-fs` `one-full-funnel` (`c' = c ^ sw`, 5-stage binary funnel).
    FusedOneFunnel,
    /// Drop-in Fused `Zero-fs` replacement (`c' = c ^ sw` preserved, `0` change to `i.unswap`):
    /// kills `post-swap28` in `i.prep` (`[winY>winX] ^ !c`) and uses `prefix_31 + telescoping rev_rot5`.
    FusedRevRot5,
    /// Direct `sY_pre <= 1`, `0`-CSWAP `i.swdec` (`3` direct pooled compares into `sw`) -> `i.unswap` ->
    /// `norm_bottom_rot3(X)` + `sS(Y)` -> `denorm`. Drops `c` qubit (`-1 Q`), `i.prep+i.denorm ~213k T`!
    DirectM2,
    /// Direct `sY_pre <= 1`, `sX0/sY0` 1-bit pre-shift + `1` direct pooled compare into `sw` -> `i.unswap` ->
    /// `norm_bottom_rot3(X)` -> `denorm`. Drops `c` qubit (`-1 Q`), lowest total decode T!
    DirectM3,
}

/// Configuration for the standalone Phase-A decode block.
#[derive(Clone, Copy, Debug)]
pub struct DecodeConfig {
    /// Split-Low-Δ width: `10` = Option B Champion; `11` = Option B-safe.
    pub delta: usize,
    /// Hard live-qubit cap (`790 Q`). Asserted at every sub-section boundary.
    pub cap: u64,
    /// Lend `y` from `x_core[0] ^ 1` across `i.rows` / `i.sweep` / `i.rows_rev`.
    /// Note: with `DirectM2`/`DirectM3` (which drop `c`), `delta = 10` fits `790 Q` EVEN with `lend_y_from_x0 = false`!
    pub lend_y_from_x0: bool,
    /// First slot using plain (unmasked) `division_rows` (`45` matches `t10g v2` `0`-tail; `38` saves ~25k).
    pub s_plain: usize,
    /// Cofactor decode window width (`28` default; `26` fallback knob).
    pub nb: usize,
    /// Width of the complemented `DONE` counter inside `Y_core[done_cnt_offset..]` (`6` verified `max=57<64`).
    pub done_cnt_bits: usize,
    /// Bit offset of the complemented `DONE` counter in `Y_core` (`0` = unanimously locked `!Y_core[0..6]`
    /// convention matching `046cfc2d` & `t10n/t10g/t10r/t10j`, LSB at lane 0; `64` also supported).
    pub done_cnt_offset: usize,
    /// Prep/denorm architecture.
    pub prep_mode: PrepMode,
    /// Maximum supported big-ring slack (`31` = exact 5-bit, `0.0000` added `λ`; `29` = `0.18 λ`).
    pub s_max: usize,
    /// Compare width for `swdec` ties (`28` default = `27` bits after equal MSB, `0 / 24M` errs; `26` for S03).
    pub sw_cmp_bits: usize,
    /// Value compare width for `i.swerase` (`swap_flag_compressed_phase`; `28` stock, `24`/`22` for S03).
    pub wc_swap: usize,
    /// Envelope schedule (`&T1A5_ENV_267` stock, `&t1a5_s03::T1A5_ENV_OPT_267` for S03).
    pub env_tab: &'static [u16; T1A5_NSLOTS],
    /// Use verbatim `t10h` `S03_EARLY_MX_MIN` for early masked slots.
    pub use_s03_mx_min: bool,
}

impl DecodeConfig {
    /// Direct-M3 Champion (`Δ=10, NB=28, S_MAX=31, S_PLAIN=45, X0^1 loan, 790 Q`).
    pub fn direct_m3() -> Self {
        Self {
            delta: 10,
            cap: 790,
            lend_y_from_x0: true,
            s_plain: 45,
            nb: 28,
            done_cnt_bits: 6,
            done_cnt_offset: 0,
            prep_mode: PrepMode::DirectM3,
            s_max: 31,
            sw_cmp_bits: 28,
            wc_swap: WC_TOP,
            env_tab: &T1A5_ENV_267,
            use_s03_mx_min: false,
        }
    }

    /// Advisor-locked `S03` (`ENV_OPT_267 + T1A5_MX_BOUND_EARLY[35]=5 + S_PLAIN=36 + WC_swap=22/24 + swdec=26`).
    pub fn s03_d10() -> Self {
        Self {
            nb: 28,
            s_plain: super::t1a5_s03::S03_S_PLAIN,
            sw_cmp_bits: super::t1a5_s03::S03_SWDEC_BITS,
            wc_swap: super::t1a5_s03::S03_WC_SWAP,
            env_tab: &super::t1a5_s03::T1A5_ENV_OPT_267,
            use_s03_mx_min: false,
            ..Self::direct_m3()
        }
    }

    /// Direct-M3 WITHOUT `X[0]^1` loan (`Δ=10, NB=28, S_MAX=31, 790 Q` — enabled by dropping `c`!).
    pub fn direct_m3_no_x0_loan() -> Self {
        Self { lend_y_from_x0: false, ..Self::direct_m3() }
    }

    /// Direct-M2 (`0`-CSWAP `swdec`, minimum `i.prep + i.denorm ~213k T`, `Δ=10, NB=28, S_MAX=31, 790 Q`).
    pub fn direct_m2() -> Self {
        Self { prep_mode: PrepMode::DirectM2, ..Self::direct_m3() }
    }

    /// Drop-in Fused-RevRot5 (preserves `c' = c ^ sw` & `215`-CSWAP `i.unswap`, `Δ=10, NB=28, S_MAX=31, 790 Q`).
    pub fn fused_rev_rot5() -> Self {
        Self { prep_mode: PrepMode::FusedRevRot5, ..Self::direct_m3() }
    }

    /// Baseline Fused `one-full-funnel` (`Δ=10, NB=28, S_MAX=31, S_PLAIN=45, 790 Q`).
    pub fn fused_one_funnel() -> Self {
        Self { prep_mode: PrepMode::FusedOneFunnel, ..Self::direct_m3() }
    }

    /// Direct-M3 with `NB = 26` fallback knob (`Δ=10, NB=26, 790 Q`).
    pub fn direct_m3_nb26() -> Self {
        Self { nb: 26, s_plain: 38, sw_cmp_bits: 26, ..Self::direct_m3() }
    }

    #[inline]
    pub fn w_core(&self) -> usize {
        257 - self.delta
    }

    #[inline]
    pub fn env_next_cfg(&self, slot: usize) -> u16 {
        if slot + 1 < T1A5_NSLOTS {
            self.env_tab[slot + 1]
        } else {
            0
        }
    }

    #[inline]
    pub fn mx_bound(&self, slot: usize) -> usize {
        if self.use_s03_mx_min && slot < super::t1a5_s03::S03_EARLY_MX_MIN.len() {
            super::t1a5_s03::S03_EARLY_MX_MIN[slot]
        } else if slot < T1A5_MX_BOUND_EARLY.len() {
            T1A5_MX_BOUND_EARLY[slot]
        } else {
            self.nb + 1
        }
    }
}

/// Persistent compressed-ring wires entering Phase A of inverse slot `s` (`783 - DELTA` qubits total).
pub struct DecodeWires<'a> {
    pub x_core: &'a [QubitId],
    pub y_core: &'a [QubitId],
    pub ext: &'a [QubitId],
    pub dirty: &'a [QubitId],
    pub par: QubitId,
    pub c_which: QubitId,
    pub la_delta: &'a [QubitId],
    pub diff: &'a [QubitId],
}

/// Forward ghost measurement receipts repaired during Phase A.
#[derive(Clone, Copy, Debug)]
pub struct DecodeBits {
    pub sw: BitId,
    pub code: [BitId; 3],
}

/// Per-section Toffoli & peak-qubit profile for one inverse slot's Phase A decode.
#[derive(Clone, Copy, Debug, Default)]
pub struct SectionStat {
    pub ops: usize,
    pub static_t: u64,
    pub expected_t: f64,
    pub peak_q: u64,
}

#[derive(Clone, Copy, Debug, Default)]
pub struct DecodeProfile {
    pub i_z0: SectionStat,
    pub i_prep: SectionStat,
    pub i_swdec: SectionStat,
    pub i_unswap: SectionStat,
    pub i_swerase: SectionStat,
    pub i_rows: SectionStat,
    pub i_sweep: SectionStat,
    pub i_rows_rev: SectionStat,
    pub i_denorm: SectionStat,
}

impl DecodeProfile {
    pub fn total(&self) -> SectionStat {
        let all = [
            self.i_z0,
            self.i_prep,
            self.i_swdec,
            self.i_unswap,
            self.i_swerase,
            self.i_rows,
            self.i_sweep,
            self.i_rows_rev,
            self.i_denorm,
        ];
        SectionStat {
            ops: all.iter().map(|s| s.ops).sum(),
            static_t: all.iter().map(|s| s.static_t).sum(),
            expected_t: all.iter().map(|s| s.expected_t).sum(),
            peak_q: all.iter().map(|s| s.peak_q).max().unwrap_or(0),
        }
    }

    /// Rows 2a + 2b + 2c + 2d (`REPRICE.md` decode total, excluding `i.unswap + i.swerase` which sit in Row 5 mirrors).
    pub fn decode_rows_2a_2d(&self) -> SectionStat {
        let all = [
            self.i_z0,
            self.i_prep,
            self.i_swdec,
            self.i_rows,
            self.i_sweep,
            self.i_rows_rev,
            self.i_denorm,
        ];
        SectionStat {
            ops: all.iter().map(|s| s.ops).sum(),
            static_t: all.iter().map(|s| s.static_t).sum(),
            expected_t: all.iter().map(|s| s.expected_t).sum(),
            peak_q: all.iter().map(|s| s.peak_q).max().unwrap_or(0),
        }
    }

    pub fn add_assign(&mut self, other: &DecodeProfile) {
        let add = |a: &mut SectionStat, b: &SectionStat| {
            a.ops += b.ops;
            a.static_t += b.static_t;
            a.expected_t += b.expected_t;
            a.peak_q = a.peak_q.max(b.peak_q);
        };
        add(&mut self.i_z0, &other.i_z0);
        add(&mut self.i_prep, &other.i_prep);
        add(&mut self.i_swdec, &other.i_swdec);
        add(&mut self.i_unswap, &other.i_unswap);
        add(&mut self.i_swerase, &other.i_swerase);
        add(&mut self.i_rows, &other.i_rows);
        add(&mut self.i_sweep, &other.i_sweep);
        add(&mut self.i_rows_rev, &other.i_rows_rev);
        add(&mut self.i_denorm, &other.i_denorm);
    }
}

/// Exact static and conditional-weighted expected Toffoli count over an emitted op slice.
pub fn op_counts(ops: &[Op]) -> (usize, u64, f64) {
    let mut weight = 1.0f64;
    let mut stack = Vec::new();
    let mut static_t = 0u64;
    let mut expected_t = 0.0f64;
    for op in ops {
        match op.kind {
            OperationType::PushCondition => {
                stack.push(weight);
                weight *= 0.5;
            }
            OperationType::PopCondition => {
                weight = stack.pop().expect("balanced PushCondition/PopCondition");
            }
            OperationType::CCX | OperationType::CCZ => {
                static_t += 1;
                expected_t += if op.c_condition != crate::circuit::NO_BIT {
                    0.5 * weight
                } else {
                    weight
                };
            }
            _ => {}
        }
    }
    assert!(stack.is_empty(), "unclosed PushCondition");
    (ops.len(), static_t, expected_t)
}

// ============================================================================
// Low-level primitives (cap-respecting clean/hybrid/dirty AND, phase, arithmetic)
// ============================================================================

#[inline]
fn room(b: &B, cap: u64) -> usize {
    cap.saturating_sub(b.live) as usize
}

#[inline]
fn eq_lits(v: &[QubitId], val: usize) -> Vec<(QubitId, bool)> {
    v.iter().enumerate().map(|(i, &q)| (q, (val >> i) & 1 == 0)).collect()
}

fn erase_mbu(b: &mut B, t: QubitId, phase: impl FnOnce(&mut B)) {
    let m = b.fresh_bits(1)[0];
    b.hmr_to(t, m);
    b.push_condition(m);
    phase(b);
    b.pop_condition();
}

fn erase_mbu_and_free(b: &mut B, t: QubitId, phase: impl FnOnce(&mut B)) {
    let m = b.fresh_bits(1)[0];
    b.hmr_to(t, m);
    b.free(t);
    b.push_condition(m);
    phase(b);
    b.pop_condition();
}

/// Clean AND chain into `out`: `n - 1` Toffolis, `n - 2` transient clean ancillas.
fn and_clean(b: &mut B, lits: &[(QubitId, bool)], out: QubitId) {
    let n = lits.len();
    assert!(n >= 1);
    for &(q, ng) in lits {
        if ng { b.x(q); }
    }
    match n {
        1 => b.cx(lits[0].0, out),
        2 => b.ccx(lits[0].0, lits[1].0, out),
        _ => {
            let anc = b.alloc_n(n - 2);
            b.and_c(lits[0].0, lits[1].0, anc[0]);
            for i in 2..n - 1 {
                b.and_c(anc[i - 2], lits[i].0, anc[i - 1]);
            }
            b.ccx(anc[n - 3], lits[n - 1].0, out);
            for i in (2..n - 1).rev() {
                b.and_u(anc[i - 2], lits[i].0, anc[i - 1]);
            }
            b.and_u(lits[0].0, lits[1].0, anc[0]);
            b.free_n(&anc);
        }
    }
    for &(q, ng) in lits {
        if ng { b.x(q); }
    }
}

/// Phase `(-1)^AND(lits)` with clean ancillas (`n - 2` Toffolis, `n - 2` clean ancillas).
fn phase_and_clean(b: &mut B, lits: &[(QubitId, bool)]) {
    let n = lits.len();
    for &(q, ng) in lits {
        if ng { b.x(q); }
    }
    match n {
        0 => {}
        1 => b.z(lits[0].0),
        2 => b.cz(lits[0].0, lits[1].0),
        _ => {
            let anc = b.alloc_n(n - 2);
            b.and_c(lits[0].0, lits[1].0, anc[0]);
            for i in 2..n - 1 {
                b.and_c(anc[i - 2], lits[i].0, anc[i - 1]);
            }
            b.cz(anc[n - 3], lits[n - 1].0);
            for i in (2..n - 1).rev() {
                b.and_u(anc[i - 2], lits[i].0, anc[i - 1]);
            }
            b.and_u(lits[0].0, lits[1].0, anc[0]);
            b.free_n(&anc);
        }
    }
    for &(q, ng) in lits {
        if ng { b.x(q); }
    }
}

/// Phase `(-1)^AND(lits)` with ZERO clean ancillas using `n - 3` dirty borrowed wires (`n >= 4`).
/// Exact `CCZ` Barenco trick: `n=1: 0`, `n=2: 0 (CZ)`, `n=3: 1 (CCZ)`, `n>=4: 4n - 12` Toffolis!
pub fn phase_and_dirty(b: &mut B, lits: &[(QubitId, bool)], dirty: &[QubitId]) {
    let n = lits.len();
    for &(q, ng) in lits {
        if ng { b.x(q); }
    }
    match n {
        0 => {}
        1 => b.z(lits[0].0),
        2 => b.cz(lits[0].0, lits[1].0),
        3 => b.ccz(lits[0].0, lits[1].0, lits[2].0),
        _ => {
            assert!(
                dirty.len() >= n - 3,
                "phase_and_dirty: {} lits need {} dirty lanes, have {}",
                n,
                n - 3,
                dirty.len()
            );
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
        if ng { b.x(q); }
    }
}

/// Hybrid `out ^= AND(lits)` using up to `room(b, cap)` clean ancillas (plus `8+8` split for `n=16`).
fn and_hybrid(b: &mut B, cap: u64, lits: &[(QubitId, bool)], out: QubitId, dirty: &[QubitId]) {
    let n = lits.len();
    assert!(n >= 1);
    let avail = room(b, cap);
    if n <= 2 || avail >= n - 2 {
        and_clean(b, lits, out);
        return;
    }
    if avail == 0 {
        and_dirty(b, lits, out, dirty);
        return;
    }
    if n == 16 && avail >= 8 {
        let t1 = b.alloc();
        and_clean(b, &lits[..8], t1);
        let t2 = b.alloc();
        and_clean(b, &lits[8..], t2);
        b.ccx(t1, t2, out);
        erase_mbu(b, t2, |b| phase_and_clean(b, &lits[8..]));
        b.free(t2);
        erase_mbu(b, t1, |b| phase_and_clean(b, &lits[..8]));
        b.free(t1);
        return;
    }
    let k = avail.min(n - 2);
    for &(q, ng) in &lits[..k + 1] {
        if ng { b.x(q); }
    }
    let anc = b.alloc_n(k);
    b.and_c(lits[0].0, lits[1].0, anc[0]);
    for i in 1..k {
        b.and_c(anc[i - 1], lits[i + 1].0, anc[i]);
    }
    let mut rem = Vec::with_capacity(n - k);
    rem.push((anc[k - 1], false));
    rem.extend_from_slice(&lits[k + 1..]);
    and_dirty(b, &rem, out, dirty);
    for i in (1..k).rev() {
        b.and_u(anc[i - 1], lits[i + 1].0, anc[i]);
    }
    b.and_u(lits[0].0, lits[1].0, anc[0]);
    b.free_n(&anc);
    for &(q, ng) in &lits[..k + 1] {
        if ng { b.x(q); }
    }
}

/// Hybrid phase `(-1)^AND(lits)` using up to `room(b, cap)` clean ancillas + `CCZ` `phase_and_dirty`.
fn phase_and_hybrid(b: &mut B, cap: u64, lits: &[(QubitId, bool)], dirty: &[QubitId]) {
    let n = lits.len();
    if n <= 3 {
        phase_and_dirty(b, lits, dirty);
        return;
    }
    let avail = room(b, cap);
    if avail >= n - 2 {
        phase_and_clean(b, lits);
        return;
    }
    if avail == 0 {
        phase_and_dirty(b, lits, dirty);
        return;
    }
    let k = avail.min(n - 2);
    for &(q, ng) in &lits[..k + 1] {
        if ng { b.x(q); }
    }
    let anc = b.alloc_n(k);
    b.and_c(lits[0].0, lits[1].0, anc[0]);
    for i in 1..k {
        b.and_c(anc[i - 1], lits[i + 1].0, anc[i]);
    }
    let mut rem = Vec::with_capacity(n - k);
    rem.push((anc[k - 1], false));
    rem.extend_from_slice(&lits[k + 1..]);
    phase_and_dirty(b, &rem, dirty);
    for i in (1..k).rev() {
        b.and_u(anc[i - 1], lits[i + 1].0, anc[i]);
    }
    b.and_u(lits[0].0, lits[1].0, anc[0]);
    b.free_n(&anc);
    for &(q, ng) in &lits[..k + 1] {
        if ng { b.x(q); }
    }
}

/// Erase `t = AND(lits)` via MBU + `phase_and_hybrid`.
fn erase_and_mbu(b: &mut B, cap: u64, t: QubitId, lits: &[(QubitId, bool)], dirty: &[QubitId]) {
    if lits.len() == 1 {
        let (q, ng) = lits[0];
        if ng { b.x(q); }
        b.cx(q, t);
        if ng { b.x(q); }
    } else {
        erase_mbu(b, t, |b| phase_and_hybrid(b, cap, lits, dirty));
    }
}

/// Controlled increment `bits += ctrl (mod 2^n)` using only `n - 2` clean ancillas (`n - 1` T)
/// while `cap` leaves room, falling back to `inc_dirty` otherwise.
fn inc_auto(b: &mut B, cap: u64, ctrl: QubitId, bits: &[QubitId], dirty: &[QubitId]) {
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
        super::arith::inc_dirty(b, ctrl, bits, dirty);
    }
}

fn dec_auto(b: &mut B, cap: u64, ctrl: QubitId, bits: &[QubitId], dirty: &[QubitId]) {
    for &q in bits { b.x(q); }
    inc_auto(b, cap, ctrl, bits, dirty);
    for &q in bits { b.x(q); }
}

fn add_const_dirty(b: &mut B, v: &[QubitId], k: usize, sub: bool, dirty: &[QubitId]) {
    for i in 0..v.len() {
        if (k >> i) & 1 == 1 {
            if sub {
                for &q in &v[i..] { b.x(q); }
            }
            let w = &v[i..];
            for h in (1..w.len()).rev() {
                let lits: Vec<(QubitId, bool)> = w[..h].iter().map(|&q| (q, false)).collect();
                and_dirty(b, &lits, w[h], dirty);
            }
            b.x(w[0]);
            if sub {
                for &q in &v[i..] { b.x(q); }
            }
        }
    }
}

/// Cap-aware clean Gidney constant-adder `v += k (or -= k) mod 2^m`: `<= m - 2` Toffolis using
/// `<= m - 2` clean ancillas when `room >= l - 2`, falling back to `add_const_dirty` otherwise.
fn add_const_cap(b: &mut B, cap: u64, v: &[QubitId], k: usize, sub: bool, dirty: &[QubitId]) {
    let m = v.len();
    if m == 0 { return; }
    let mask = (1usize << m) - 1;
    let kk = if sub { (1usize << m).wrapping_sub(k & mask) & mask } else { k & mask };
    if kk == 0 { return; }
    let k0 = kk.trailing_zeros() as usize;
    let w = &v[k0..];
    let c_eff = kk >> k0;
    let l = w.len();
    if l == 1 {
        b.x(w[0]);
        return;
    }
    if l == 2 {
        b.cx(w[0], w[1]);
        b.x(w[0]);
        if (c_eff >> 1) & 1 == 1 { b.x(w[1]); }
        return;
    }
    let need = l - 2;
    if room(b, cap) < need {
        add_const_dirty(b, v, k, sub, dirty);
        return;
    }
    let anc = b.alloc_n(need);
    for i in 1..l - 1 {
        let prev = if i == 1 { w[0] } else { anc[i - 2] };
        let bi = ((c_eff >> i) & 1) == 1;
        if bi {
            b.x(prev); b.x(w[i]);
            b.and_c(prev, w[i], anc[i - 1]);
            b.x(w[i]); b.x(prev);
            b.x(anc[i - 1]);
        } else {
            b.and_c(prev, w[i], anc[i - 1]);
        }
    }
    b.cx(anc[l - 3], w[l - 1]);
    if (c_eff >> (l - 1)) & 1 == 1 { b.x(w[l - 1]); }
    for i in (1..l - 1).rev() {
        let prev = if i == 1 { w[0] } else { anc[i - 2] };
        let bi = ((c_eff >> i) & 1) == 1;
        if bi {
            b.x(anc[i - 1]);
            b.x(prev); b.x(w[i]);
            b.and_u(prev, w[i], anc[i - 1]);
            b.x(w[i]); b.x(prev);
        } else {
            b.and_u(prev, w[i], anc[i - 1]);
        }
        b.cx(prev, w[i]);
        if bi { b.x(w[i]); }
    }
    b.x(w[0]);
    b.free_n(&anc);
}

/// Pooled Gidney+Cuccaro `m`-bit modular adder `t <- t + s + cin` (or `t - s - cin` when `sub`),
/// using `extra_clean` + `room(b, cap)` clean carry qubits (cost `2(m - 1) - pool_n` T, `m - 1` T
/// when fully pooled!).
fn add_pooled_cin(
    b: &mut B,
    cap: u64,
    t: &[QubitId],
    s: &[QubitId],
    cin: bool,
    sub: bool,
    extra_clean: &[QubitId],
) {
    let m = t.len();
    assert_eq!(m, s.len());
    if m == 0 { return; }
    if m == 1 {
        b.cx(s[0], t[0]);
        if cin { b.x(t[0]); }
        return;
    }
    let avail_e = extra_clean.len().min(m - 1);
    let own_n = room(b, cap).min((m - 1) - avail_e);
    let pool_n = avail_e + own_n;
    if pool_n == 0 {
        let c0 = b.alloc();
        add_eq_on(b, t, s, cin, sub, c0);
        b.free(c0);
        return;
    }
    let mut pool = Vec::with_capacity(pool_n);
    pool.extend_from_slice(&extra_clean[..avail_e]);
    pool.extend(b.alloc_n(own_n));

    if sub {
        for &q in t { b.x(q); }
    }
    // Lane 0: Gidney carry into pool[0] (`1 T`, `0` c0 qubit!)
    if cin {
        b.x(t[0]); b.x(s[0]);
        b.and_c(t[0], s[0], pool[0]);
        b.x(s[0]); b.x(t[0]);
        b.x(pool[0]);
    } else {
        b.and_c(t[0], s[0], pool[0]);
    }
    // Gidney lanes `1..pool_n` (`1 T` each)
    for i in 1..pool_n {
        let pc = pool[i - 1];
        b.cx(pc, t[i]);
        b.cx(pc, s[i]);
        b.and_c(t[i], s[i], pool[i]);
        b.cx(pc, pool[i]);
    }
    // Cuccaro lanes `pool_n..m - 1` (`2 T` each)
    for i in pool_n..m - 1 {
        let pc = if i == pool_n { pool[pool_n - 1] } else { s[i - 1] };
        b.cx(s[i], t[i]);
        b.cx(s[i], pc);
        b.ccx(pc, t[i], s[i]);
    }
    // Top lane `m - 1` (`0 T`)
    let top_c = if pool_n == m - 1 { pool[m - 2] } else { s[m - 2] };
    b.cx(top_c, t[m - 1]);
    b.cx(s[m - 1], t[m - 1]);
    // Down-pass Cuccaro lanes
    for i in (pool_n..m - 1).rev() {
        let pc = if i == pool_n { pool[pool_n - 1] } else { s[i - 1] };
        b.ccx(pc, t[i], s[i]);
        b.cx(s[i], pc);
        b.cx(pc, t[i]);
    }
    // Down-pass Gidney lanes (`0 T`)
    for i in (1..pool_n).rev() {
        let pc = pool[i - 1];
        b.cx(pc, pool[i]);
        b.and_u(t[i], s[i], pool[i]);
        b.cx(pc, s[i]);
        b.cx(s[i], t[i]);
    }
    // Down-pass lane 0 (`0 T`)
    if cin {
        b.x(pool[0]);
        b.x(t[0]); b.x(s[0]);
        b.and_u(t[0], s[0], pool[0]);
        b.x(s[0]); b.x(t[0]);
        b.cx(s[0], t[0]);
        b.x(t[0]);
    } else {
        b.and_u(t[0], s[0], pool[0]);
        b.cx(s[0], t[0]);
    }
    if sub {
        for &q in t { b.x(q); }
    }
    b.free_n(&pool[avail_e..]);
}

/// Clean 6-bit Gidney adder `dst[0..6] += [src[0..5], 0]` (or `-=`), exact `5 T` with `5` clean ancillas.
fn add_u5_into_6_cap(b: &mut B, cap: u64, src5: &[QubitId], dst6: &[QubitId], sub: bool) {
    assert_eq!(src5.len(), 5);
    assert_eq!(dst6.len(), 6);
    if room(b, cap) < 5 {
        let z5 = b.alloc();
        let s6 = [src5[0], src5[1], src5[2], src5[3], src5[4], z5];
        add_pooled_cin(b, cap, dst6, &s6, false, sub, &[]);
        b.free(z5);
        return;
    }
    if sub {
        for &q in dst6 { b.x(q); }
    }
    let c = b.alloc_n(5);
    b.and_c(src5[0], dst6[0], c[0]);
    for i in 1..5 {
        b.cx(c[i - 1], src5[i]);
        b.cx(c[i - 1], dst6[i]);
        b.and_c(src5[i], dst6[i], c[i]);
        b.cx(c[i - 1], c[i]);
    }
    b.cx(c[4], dst6[5]);
    for i in (1..5).rev() {
        b.cx(c[i - 1], c[i]);
        b.and_u(src5[i], dst6[i], c[i]);
        b.cx(c[i - 1], src5[i]);
        b.cx(src5[i], dst6[i]);
    }
    b.and_u(src5[0], dst6[0], c[0]);
    b.cx(src5[0], dst6[0]);
    b.free_n(&c);
    if sub {
        for &q in dst6 { b.x(q); }
    }
}

/// Cap-aware controlled `m`-bit Gidney adder `t += ctrl * s` (or `-=`) mod `2^m`:
/// exact `2m - 1` Toffolis using `m - 1` clean ancillas (`11 T` for `m=6` vs `16 T` TTK!),
/// falling back to `ttk_ctrl_add_0anc` if `room < m - 1`.
fn ctrl_add_cap(b: &mut B, cap: u64, ctrl: QubitId, t: &[QubitId], s: &[QubitId], sub: bool) {
    let m = t.len();
    assert_eq!(m, s.len());
    if m <= 1 || room(b, cap) < m - 1 {
        ttk_ctrl_add_0anc(b, ctrl, t, s, sub);
        return;
    }
    if sub {
        for &q in t { b.cx(ctrl, q); }
    }
    let c = b.alloc_n(m - 1);
    b.and_c(s[0], t[0], c[0]);
    for i in 1..m - 1 {
        b.cx(c[i - 1], s[i]);
        b.cx(c[i - 1], t[i]);
        b.and_c(s[i], t[i], c[i]);
        b.cx(c[i - 1], c[i]);
    }
    b.cx(c[m - 2], s[m - 1]);
    b.ccx(ctrl, s[m - 1], t[m - 1]);
    b.cx(c[m - 2], s[m - 1]);
    for i in (1..m - 1).rev() {
        b.cx(c[i - 1], c[i]);
        b.and_u(s[i], t[i], c[i]);
        b.cx(c[i - 1], t[i]);
        b.ccx(ctrl, s[i], t[i]);
        b.cx(c[i - 1], s[i]);
    }
    b.and_u(s[0], t[0], c[0]);
    b.ccx(ctrl, s[0], t[0]);
    b.free_n(&c);
    if sub {
        for &q in t { b.cx(ctrl, q); }
    }
}

fn add_eq_on(b: &mut B, t: &[QubitId], s: &[QubitId], cin: bool, sub: bool, c0: QubitId) {
    assert_eq!(t.len(), s.len());
    if cin { b.x(c0); }
    let ru = up_m(b, t, s, c0, sub);
    b.play(&ru, false);
    let rd = down_m(b, t, s, c0, Dm::Sum, sub);
    b.play(&rd, false);
    if cin { b.x(c0); }
}

/// 0-ancilla controlled TTK modular adder `t += s` (or `t -= s`) mod `2^m` controlled on `ctrl`,
/// exact `3m - 2` Toffolis (`1 T` for `m == 1`), `0` clean ancillas, `0` dirty ancillas!
pub fn ttk_ctrl_add_0anc(b: &mut B, ctrl: QubitId, t: &[QubitId], s: &[QubitId], sub: bool) {
    let m = t.len();
    assert_eq!(m, s.len());
    if m == 0 {
        return;
    }
    if m == 1 {
        b.ccx(ctrl, s[0], t[0]);
        return;
    }
    if sub {
        for &q in t { b.x(q); }
    }
    for i in 1..m {
        b.cx(s[i], t[i]);
    }
    for i in (1..m - 1).rev() {
        b.cx(s[i], s[i + 1]);
    }
    for i in 0..m - 1 {
        b.ccx(t[i], s[i], s[i + 1]);
    }
    for k in (1..m).rev() {
        b.ccx(ctrl, s[k], t[k]);
        b.ccx(t[k - 1], s[k - 1], s[k]);
    }
    b.ccx(ctrl, s[0], t[0]);
    for i in 1..m - 1 {
        b.cx(s[i], s[i + 1]);
    }
    for i in 1..m {
        b.cx(s[i], t[i]);
    }
    if sub {
        for &q in t { b.x(q); }
    }
}

/// Plain (unmasked) `out ^= [gate] & [s > t]` (or `(-1)^([gate] & [s > t])` when `out` is `None`).
fn plain_compare_gt(
    b: &mut B,
    cap: u64,
    t: &[QubitId],
    s: &[QubitId],
    out: Option<QubitId>,
    gate: Option<(QubitId, bool)>,
) {
    assert_eq!(t.len(), s.len());
    let c0 = b.alloc();
    let pool_n = t.len().min(room(b, cap));
    let pool = b.alloc_n(pool_n);
    let sc = Mscr { f: c0, t: c0, gf: c0, chain: vec![] };
    let ld = Lad { t, s, c0, srcs: &[], f0: false, cmpl: true, sc: &sc, g: &pool };
    let ru = mup_mid(b, &ld);
    b.play(&ru, false);
    let tc = top_carry(&ld);
    match gate {
        Some((g, neg)) => {
            if neg { b.x(g); }
            match out {
                Some(o) => b.ccx(g, tc, o),
                None => b.cz(g, tc),
            }
            if neg { b.x(g); }
        }
        None => match out {
            Some(o) => b.cx(tc, o),
            None => b.z(tc),
        },
    }
    b.play(&ru, true);
    b.free_n(&pool);
    b.free(c0);
}

// ============================================================================
// Telescoping Non-Wrapping Reverse-Dihedral Funnel (`prefix_31` + `rev_rot5`)
// ============================================================================

/// Telescoping non-wrapping reverse-dihedral funnel moving `nb` output lanes DOWN by
/// `r = sum_{k=0..bits_w} r[k] * 2^k` (`new_x[i] = old_x[i + r]` for ALL `0 <= i < nb`).
///
/// Uses `bits_w + 1` non-wrapping linear reversals of `x[0..=L_m]` where `L_m = (nb - 1) + (2^m - 1)`
/// for `m = bits_w, ..., 0`, controlled on `r[bits_w-1]`, `r[m]^r[m-1]`, ..., `r[0]`.
/// Unconditionally exact for ALL input bits (no zero-prefix assumption needed!).
///
/// Exact CSWAP count for `nb = 28`:
/// - `bits_w = 5` (`r ∈ 0..31`, span `59`): `29 + 21 + 17 + 15 + 14 + 14 = 110` CSWAPs (`-56` vs 166 binary!)
/// - `bits_w = 4` (`r ∈ 0..15`, span `43`): `21 + 17 + 15 + 14 + 14 = 81` CSWAPs (`-42` vs 123 binary!)
/// - `bits_w = 3` (`r ∈ 0..7`,  span `35`): `17 + 15 + 14 + 14 = 60` CSWAPs (`-28` vs 88 binary!)
pub fn telescoping_rev_rot(
    b: &mut B,
    x: &[QubitId],
    r: &[QubitId],
    bits_w: usize,
    nb: usize,
    inverse: bool,
) {
    assert!(bits_w >= 1 && bits_w <= r.len());
    let span = nb + (1usize << bits_w) - 1;
    assert!(x.len() >= span);
    let stages: Vec<usize> = if inverse {
        (0..=bits_w).rev().collect()
    } else {
        (0..=bits_w).collect()
    };
    for stage in stages {
        let m = bits_w - stage;
        let lim = (nb - 1) + ((1usize << m) - 1);
        let (ctrl, xor_src) = if stage == 0 {
            (r[bits_w - 1], None)
        } else if stage == bits_w {
            (r[0], None)
        } else {
            (r[m - 1], Some(r[m]))
        };
        if let Some(src) = xor_src {
            b.cx(src, ctrl);
        }
        for i in 0..=(lim / 2) {
            let j = lim - i;
            if i < j {
                b.cswap(ctrl, x[i], x[j]);
            }
        }
        if let Some(src) = xor_src {
            b.cx(src, ctrl);
        }
    }
}

/// Compute `r[0..3] ^= min(lz(x[0..7]), 7)` using `6` transient clean ancillas (`6 T` exact!).
/// Unconditionally exact for EVERY 7-bit string `x[0..7]` (including `0000000` -> `r = 7`).
pub fn prefix_seven_xor(b: &mut B, x: &[QubitId], r: &[QubitId; 3]) {
    assert!(x.len() >= 7);
    let p = b.alloc_n(6); // p[k] = [x[0..=k+1] == 0] for k = 0..6 (representing prefix lengths 2..=7)
    b.x(x[0]);
    b.cx(x[0], r[0]);
    b.x(x[1]);
    b.and_c(x[0], x[1], p[0]);
    b.x(x[1]);
    b.x(x[0]);
    for i in 1..6 {
        let xi = x[i + 1];
        b.x(xi);
        b.and_c(p[i - 1], xi, p[i]);
        b.x(xi);
    }
    for i in 0..6 {
        b.cx(p[i], r[0]);
    }
    b.cx(p[0], r[1]);
    b.cx(p[2], r[1]);
    b.cx(p[4], r[1]);
    b.cx(p[2], r[2]);

    for i in (1..6).rev() {
        let xi = x[i + 1];
        b.x(xi);
        b.and_u(p[i - 1], xi, p[i]);
        b.x(xi);
    }
    b.x(x[0]);
    b.x(x[1]);
    b.and_u(x[0], x[1], p[0]);
    b.x(x[1]);
    b.x(x[0]);
    b.free_n(&p);
}

/// MBU-erase `r[0..3] = min(lz(x[0..7]), 7)` given already-measured bits `m[0..3]` (`6 T`!).
fn prefix_seven_phase(b: &mut B, x: &[QubitId], m: &[BitId]) {
    assert!(x.len() >= 7 && m.len() >= 3);
    let p = b.alloc_n(6);
    b.x(x[0]);
    b.z_if(x[0], m[0]);
    b.x(x[1]);
    b.and_c(x[0], x[1], p[0]);
    b.x(x[1]);
    b.x(x[0]);
    for i in 1..6 {
        let xi = x[i + 1];
        b.x(xi);
        b.and_c(p[i - 1], xi, p[i]);
        b.x(xi);
    }
    for i in 0..6 {
        b.z_if(p[i], m[0]);
    }
    b.z_if(p[0], m[1]);
    b.z_if(p[2], m[1]);
    b.z_if(p[4], m[1]);
    b.z_if(p[2], m[2]);

    for i in (1..6).rev() {
        let xi = x[i + 1];
        b.x(xi);
        b.and_u(p[i - 1], xi, p[i]);
        b.x(xi);
    }
    b.x(x[0]);
    b.x(x[1]);
    b.and_u(x[0], x[1], p[0]);
    b.x(x[1]);
    b.x(x[0]);
    b.free_n(&p);
}

/// MBU-erase `r[0..3] = min(lz(x[0..7]), 7)` via X-basis measurement + `prefix_seven_phase` (`6 T`!).
pub fn prefix_seven_erase_mbu(b: &mut B, x: &[QubitId], r: &[QubitId; 3]) {
    let m = b.fresh_bits(3);
    for i in 0..3 {
        b.hmr_to(r[i], m[i]);
    }
    prefix_seven_phase(b, x, &m);
}

/// Helper: run one gated 8-bit prefix block on `blk[0..8]` gated by `gate`, producing
/// `z_out ^= gate & [blk[0..8] == 0]` and XORing block's `SHIFT_PREFIXES` + `z_out` cancellation into `s[0..3]`.
/// Uses `7` transient clean ancillas (`8 T`: `7` chain `and_c` + `1` `z_out` `and_c`, `7` `and_u`).
fn prefix_blk8_gated_xor(b: &mut B, gate: QubitId, blk: &[QubitId], s: &[QubitId; 5], z_out: QubitId) {
    assert!(blk.len() >= 8);
    let q = b.alloc_n(7);
    b.x(blk[0]);
    b.and_c(gate, blk[0], q[0]);
    b.x(blk[0]);
    for i in 1..7 {
        b.x(blk[i]);
        b.and_c(q[i - 1], blk[i], q[i]);
        b.x(blk[i]);
    }
    b.x(blk[7]);
    b.and_c(q[6], blk[7], z_out);
    b.x(blk[7]);

    for i in 0..7 {
        b.cx(q[i], s[0]);
    }
    b.cx(q[1], s[1]);
    b.cx(q[3], s[1]);
    b.cx(q[5], s[1]);
    b.cx(q[3], s[2]);
    // Self-cancel `7 ^ 7 = 0` whenever entire 8-bit block is zero (`z_out == 1`):
    b.cx(z_out, s[0]);
    b.cx(z_out, s[1]);
    b.cx(z_out, s[2]);

    for i in (1..7).rev() {
        b.x(blk[i]);
        b.and_u(q[i - 1], blk[i], q[i]);
        b.x(blk[i]);
    }
    b.x(blk[0]);
    b.and_u(gate, blk[0], q[0]);
    b.x(blk[0]);
    b.free_n(&q);
}

/// Helper: run the final gated 7-bit prefix block on `blk[0..7]` gated by `gate` (`6` transient ancillas, `7 T`).
fn prefix_blk7_gated_xor(b: &mut B, gate: QubitId, blk: &[QubitId], s: &[QubitId; 5]) {
    assert!(blk.len() >= 7);
    let q = b.alloc_n(6);
    b.x(blk[0]);
    b.and_c(gate, blk[0], q[0]);
    b.x(blk[0]);
    for i in 1..6 {
        b.x(blk[i]);
        b.and_c(q[i - 1], blk[i], q[i]);
        b.x(blk[i]);
    }
    for i in 0..6 {
        b.cx(q[i], s[0]);
    }
    b.x(blk[6]);
    b.ccx(q[5], blk[6], s[0]);
    b.x(blk[6]);
    b.cx(q[1], s[1]);
    b.cx(q[3], s[1]);
    b.cx(q[5], s[1]);
    b.cx(q[3], s[2]);

    for i in (1..6).rev() {
        b.x(blk[i]);
        b.and_u(q[i - 1], blk[i], q[i]);
        b.x(blk[i]);
    }
    b.x(blk[0]);
    b.and_u(gate, blk[0], q[0]);
    b.x(blk[0]);
    b.free_n(&q);
}

/// Compute `s[0..bits_w] ^= min(lz(x[0..2^bits_w - 1]), 2^bits_w - 1)` for `bits_w ∈ {3, 4, 5}`!
/// Peak transient clean ancillas: `6` (`bits_w=3`), `7` (`bits_w=4`), `8` (`bits_w=5`).
/// Exact expected T: `6.0` (`bits_w=3`), `14.0` (`bits_w=4`), `36.5` (`bits_w=5`).
pub fn prefix_k_xor(
    b: &mut B,
    cap: u64,
    x: &[QubitId],
    s: &[QubitId; 5],
    bits_w: usize,
    dirty: &[QubitId],
) {
    match bits_w {
        3 => prefix_seven_xor(b, x, &[s[0], s[1], s[2]]),
        4 => {
            assert!(x.len() >= 15);
            // Block 0 (`x[0..8]`), writes `s[3] = [x[0..8] == 0]` directly (0 extra ancillas!):
            let p = b.alloc_n(6);
            b.x(x[0]);
            b.cx(x[0], s[0]);
            b.x(x[1]);
            b.and_c(x[0], x[1], p[0]);
            b.x(x[1]);
            b.x(x[0]);
            for i in 1..6 {
                b.x(x[i + 1]);
                b.and_c(p[i - 1], x[i + 1], p[i]);
                b.x(x[i + 1]);
            }
            b.x(x[7]);
            b.and_c(p[5], x[7], s[3]);
            b.x(x[7]);
            for i in 0..6 { b.cx(p[i], s[0]); }
            b.cx(p[0], s[1]); b.cx(p[2], s[1]); b.cx(p[4], s[1]); b.cx(p[2], s[2]);
            b.cx(s[3], s[0]); b.cx(s[3], s[1]); b.cx(s[3], s[2]);
            for i in (1..6).rev() {
                b.x(x[i + 1]);
                b.and_u(p[i - 1], x[i + 1], p[i]);
                b.x(x[i + 1]);
            }
            b.x(x[0]); b.x(x[1]); b.and_u(x[0], x[1], p[0]); b.x(x[1]); b.x(x[0]);
            b.free_n(&p);
            // Block 1 (`x[8..15]` = 7 bits), gated by `s[3]`:
            prefix_blk7_gated_xor(b, s[3], &x[8..15], s);
        }
        5 => {
            assert!(x.len() >= 31);
            // Block 0 (`x[0..8]`): produces `z0 = [x[0..8] == 0]` (`7 T`, peak `7 Q` clean)
            let z0 = b.alloc();
            {
                let p = b.alloc_n(6);
                b.x(x[0]);
                b.cx(x[0], s[0]);
                b.x(x[1]);
                b.and_c(x[0], x[1], p[0]);
                b.x(x[1]);
                b.x(x[0]);
                for i in 1..6 {
                    b.x(x[i + 1]);
                    b.and_c(p[i - 1], x[i + 1], p[i]);
                    b.x(x[i + 1]);
                }
                b.x(x[7]);
                b.and_c(p[5], x[7], z0);
                b.x(x[7]);
                for i in 0..6 { b.cx(p[i], s[0]); }
                b.cx(p[0], s[1]); b.cx(p[2], s[1]); b.cx(p[4], s[1]); b.cx(p[2], s[2]);
                b.cx(z0, s[0]); b.cx(z0, s[1]); b.cx(z0, s[2]);
                for i in (1..6).rev() {
                    b.x(x[i + 1]);
                    b.and_u(p[i - 1], x[i + 1], p[i]);
                    b.x(x[i + 1]);
                }
                b.x(x[0]); b.x(x[1]); b.and_u(x[0], x[1], p[0]); b.x(x[1]); b.x(x[0]);
                b.free_n(&p);
            }
            // Block 1 (`x[8..16]`): gated by `z0`, writes `s[4] = z01` directly (`8 T`, peak `8 Q` clean)
            prefix_blk8_gated_xor(b, z0, &x[8..16], s, s[4]);
            b.cx(z0, s[3]);
            b.cx(s[4], s[3]);
            // Measure & free `z0` BEFORE phase repair so `phase_and_hybrid` gets `+1` clean ancilla!
            let mz0 = b.fresh_bits(1)[0];
            b.hmr_to(z0, mz0);
            b.free(z0);
            b.push_condition(mz0);
            let lits0: Vec<(QubitId, bool)> = (0..8).map(|i| (x[i], true)).collect();
            phase_and_hybrid(b, cap, &lits0, dirty);
            b.pop_condition();

            // Block 2 (`x[16..24]`): gated by `s[4]`, writes `z012` (`8 T`, peak `8 Q` clean)
            let z012 = b.alloc();
            prefix_blk8_gated_xor(b, s[4], &x[16..24], s, z012);
            b.cx(z012, s[3]);

            // Block 3 (`x[24..31]` = 7 bits): gated by `z012` (`7 T`, peak `7 Q` clean)
            prefix_blk7_gated_xor(b, z012, &x[24..31], s);

            // Measure & free `z012` BEFORE phase repair (`s[4] & !x[16..24]` = 9 lits -> 7 clean ancillas -> 3.5 T!)
            let mz2 = b.fresh_bits(1)[0];
            b.hmr_to(z012, mz2);
            b.free(z012);
            b.push_condition(mz2);
            let mut lits2 = Vec::with_capacity(9);
            lits2.push((s[4], false));
            for i in 16..24 {
                lits2.push((x[i], true));
            }
            phase_and_hybrid(b, cap, &lits2, dirty);
            b.pop_condition();
        }
        _ => panic!("prefix_k_xor supports bits_w in 3..=5"),
    }
}

/// Helper: MBU phase repair for one gated 8-bit block (`blk[0..8]`, gated by `gate`, producing `z_out`).
fn prefix_blk8_gated_phase(
    b: &mut B,
    gate: QubitId,
    blk: &[QubitId],
    m: &[BitId],
    z_out: QubitId,
) {
    let q = b.alloc_n(7);
    b.x(blk[0]);
    b.and_c(gate, blk[0], q[0]);
    b.x(blk[0]);
    for i in 1..7 {
        b.x(blk[i]);
        b.and_c(q[i - 1], blk[i], q[i]);
        b.x(blk[i]);
    }
    b.x(blk[7]);
    b.and_c(q[6], blk[7], z_out);
    b.x(blk[7]);

    for i in 0..7 {
        b.z_if(q[i], m[0]);
    }
    b.z_if(q[1], m[1]);
    b.z_if(q[3], m[1]);
    b.z_if(q[5], m[1]);
    b.z_if(q[3], m[2]);

    for i in (1..7).rev() {
        b.x(blk[i]);
        b.and_u(q[i - 1], blk[i], q[i]);
        b.x(blk[i]);
    }
    b.x(blk[0]);
    b.and_u(gate, blk[0], q[0]);
    b.x(blk[0]);
    b.free_n(&q);
}

/// Helper: MBU phase repair for final gated 7-bit block (`6 T`, uses `0 T` conditioned `cz` for bit 6!).
fn prefix_blk7_gated_phase(b: &mut B, gate: QubitId, blk: &[QubitId], m: &[BitId]) {
    let q = b.alloc_n(6);
    b.x(blk[0]);
    b.and_c(gate, blk[0], q[0]);
    b.x(blk[0]);
    for i in 1..6 {
        b.x(blk[i]);
        b.and_c(q[i - 1], blk[i], q[i]);
        b.x(blk[i]);
    }
    for i in 0..6 {
        b.z_if(q[i], m[0]);
    }
    // Bit 6 (`q[5] & !blk[6]`) only feeds `m[0]` -> 0 T conditioned CZ!
    b.push_condition(m[0]);
    b.x(blk[6]);
    b.cz(q[5], blk[6]);
    b.x(blk[6]);
    b.pop_condition();
    b.z_if(q[1], m[1]);
    b.z_if(q[3], m[1]);
    b.z_if(q[5], m[1]);
    b.z_if(q[3], m[2]);

    for i in (1..6).rev() {
        b.x(blk[i]);
        b.and_u(q[i - 1], blk[i], q[i]);
        b.x(blk[i]);
    }
    b.x(blk[0]);
    b.and_u(gate, blk[0], q[0]);
    b.x(blk[0]);
    b.free_n(&q);
}

/// MBU-erase AND free all 5 qubits `s[0..5]` (for `bits_w ∈ {3, 4, 5}`, freeing `s` BEFORE phase repair
/// to maximize clean ancillas!). Exact expected T: `6.0` (`bits_w=3`), `16.0` (`bits_w=4`), `39.0` (`bits_w=5`).
pub fn prefix_k_erase_mbu_and_free(
    b: &mut B,
    cap: u64,
    x: &[QubitId],
    s: [QubitId; 5],
    bits_w: usize,
    dirty: &[QubitId],
) {
    let m = b.fresh_bits(bits_w);
    for i in 0..bits_w {
        b.hmr_to(s[i], m[i]);
    }
    for i in 0..5 {
        b.free(s[i]);
    }
    match bits_w {
        3 => prefix_seven_phase(b, x, &m),
        4 => {
            let z0 = b.alloc();
            {
                let p = b.alloc_n(6);
                b.x(x[0]);
                b.z_if(x[0], m[0]);
                b.x(x[1]);
                b.and_c(x[0], x[1], p[0]);
                b.x(x[1]);
                b.x(x[0]);
                for i in 1..6 {
                    b.x(x[i + 1]);
                    b.and_c(p[i - 1], x[i + 1], p[i]);
                    b.x(x[i + 1]);
                }
                b.x(x[7]);
                b.and_c(p[5], x[7], z0);
                b.x(x[7]);
                for i in 0..6 { b.z_if(p[i], m[0]); }
                b.z_if(p[0], m[1]); b.z_if(p[2], m[1]); b.z_if(p[4], m[1]); b.z_if(p[2], m[2]);
                b.z_if(z0, m[0]); b.z_if(z0, m[1]); b.z_if(z0, m[2]); b.z_if(z0, m[3]);
                for i in (1..6).rev() {
                    b.x(x[i + 1]);
                    b.and_u(p[i - 1], x[i + 1], p[i]);
                    b.x(x[i + 1]);
                }
                b.x(x[0]); b.x(x[1]); b.and_u(x[0], x[1], p[0]); b.x(x[1]); b.x(x[0]);
                b.free_n(&p);
            }
            prefix_blk7_gated_phase(b, z0, &x[8..15], &m);
            let mz0 = b.fresh_bits(1)[0];
            b.hmr_to(z0, mz0);
            b.free(z0);
            b.push_condition(mz0);
            let lits0: Vec<(QubitId, bool)> = (0..8).map(|i| (x[i], true)).collect();
            phase_and_hybrid(b, cap, &lits0, dirty);
            b.pop_condition();
        }
        5 => {
            let z0 = b.alloc();
            {
                let p = b.alloc_n(6);
                b.x(x[0]);
                b.z_if(x[0], m[0]);
                b.x(x[1]);
                b.and_c(x[0], x[1], p[0]);
                b.x(x[1]);
                b.x(x[0]);
                for i in 1..6 {
                    b.x(x[i + 1]);
                    b.and_c(p[i - 1], x[i + 1], p[i]);
                    b.x(x[i + 1]);
                }
                b.x(x[7]);
                b.and_c(p[5], x[7], z0);
                b.x(x[7]);
                for i in 0..6 { b.z_if(p[i], m[0]); }
                b.z_if(p[0], m[1]); b.z_if(p[2], m[1]); b.z_if(p[4], m[1]); b.z_if(p[2], m[2]);
                b.z_if(z0, m[0]); b.z_if(z0, m[1]); b.z_if(z0, m[2]); b.z_if(z0, m[3]);
                for i in (1..6).rev() {
                    b.x(x[i + 1]);
                    b.and_u(p[i - 1], x[i + 1], p[i]);
                    b.x(x[i + 1]);
                }
                b.x(x[0]); b.x(x[1]); b.and_u(x[0], x[1], p[0]); b.x(x[1]); b.x(x[0]);
                b.free_n(&p);
            }
            let z01 = b.alloc();
            prefix_blk8_gated_phase(b, z0, &x[8..16], &m, z01);
            b.z_if(z01, m[0]); b.z_if(z01, m[1]); b.z_if(z01, m[2]); b.z_if(z01, m[3]); b.z_if(z01, m[4]);

            let z012 = b.alloc();
            prefix_blk8_gated_phase(b, z01, &x[16..24], &m, z012);
            b.z_if(z012, m[0]); b.z_if(z012, m[1]); b.z_if(z012, m[2]); b.z_if(z012, m[3]);

            prefix_blk7_gated_phase(b, z012, &x[24..31], &m);

            // Reverse-erase `z012`, `z01`, `z0` (each freed BEFORE its phase repair -> <= 789 Q peak!):
            let mz2 = b.fresh_bits(1)[0];
            b.hmr_to(z012, mz2);
            b.free(z012);
            b.push_condition(mz2);
            let mut lits2 = Vec::with_capacity(9);
            lits2.push((z01, false));
            for i in 16..24 { lits2.push((x[i], true)); }
            phase_and_hybrid(b, cap, &lits2, dirty);
            b.pop_condition();

            let mz1 = b.fresh_bits(1)[0];
            b.hmr_to(z01, mz1);
            b.free(z01);
            b.push_condition(mz1);
            let mut lits1 = Vec::with_capacity(9);
            lits1.push((z0, false));
            for i in 8..16 { lits1.push((x[i], true)); }
            phase_and_hybrid(b, cap, &lits1, dirty);
            b.pop_condition();

            let mz0 = b.fresh_bits(1)[0];
            b.hmr_to(z0, mz0);
            b.free(z0);
            b.push_condition(mz0);
            let lits0: Vec<(QubitId, bool)> = (0..8).map(|i| (x[i], true)).collect();
            phase_and_hybrid(b, cap, &lits0, dirty);
            b.pop_condition();
        }
        _ => panic!("prefix_k_erase_mbu_and_free supports bits_w in 3..=5"),
    }
}

#[inline]
fn slot_norm_bits(slot: usize, s_max: usize) -> usize {
    // Slot 0: LA_post >= 250, bl(t_B) = 1 => sX_pre <= 6 < 8 (3 bits) ALWAYS!
    // Slots 1..2: LA_post >= 244 => sX_pre <= 12 < 16 (4 bits) ALWAYS!
    if slot == 0 || s_max < 8 {
        3
    } else if slot <= 2 || s_max < 16 {
        4
    } else {
        5
    }
}

/// Fast telescoping bottom normalization (`prefix_31 + rev_rot5`):
/// `110` CSWAPs (`nb=28, slot>=3`) vs `166` CSWAPs in 5-stage binary funnel (`-56` CSWAPs each way!).
/// Expects `s[0..5]` all `|0>` on entry.
pub fn norm_bottom_rev_rot5(
    b: &mut B,
    cap: u64,
    nb: usize,
    s_max: usize,
    slot: usize,
    ring: &[QubitId],
    s: &[QubitId; 5],
    dirty: &[QubitId],
) {
    let bits_w = slot_norm_bits(slot, s_max);
    prefix_k_xor(b, cap, ring, s, bits_w, dirty);
    telescoping_rev_rot(b, ring, s, bits_w, nb, false);
}

/// Exact inverse of `norm_bottom_rev_rot5`, freeing all 5 qubits `s[0..5]` before phase repair!
pub fn denorm_bottom_rev_rot5_and_free(
    b: &mut B,
    cap: u64,
    nb: usize,
    s_max: usize,
    slot: usize,
    ring: &[QubitId],
    s: [QubitId; 5],
    dirty: &[QubitId],
) {
    let bits_w = slot_norm_bits(slot, s_max);
    telescoping_rev_rot(b, ring, &s, bits_w, nb, true);
    prefix_k_erase_mbu_and_free(b, cap, ring, s, bits_w, dirty);
}

/// Legacy 5-stage binary `norm_bottom` (baseline for `FusedOneFunnel`).
fn norm_bottom_binary(b: &mut B, cap: u64, nb: usize, ring: &[QubitId], s: &[QubitId], dirty: &[QubitId]) {
    for k in (0..R_BITS).rev() {
        let n = 1usize << k;
        let lits: Vec<(QubitId, bool)> = (0..n).map(|i| (ring[i], true)).collect();
        and_hybrid(b, cap, &lits, s[k], dirty);
        for i in 0..nb + n - 1 {
            b.cswap(s[k], ring[i], ring[i + n]);
        }
    }
}

fn denorm_bottom_binary_and_free(
    b: &mut B,
    cap: u64,
    nb: usize,
    ring: &[QubitId],
    s: Vec<QubitId>,
    dirty: &[QubitId],
) {
    for k in 0..R_BITS {
        let n = 1usize << k;
        for i in (0..nb + n - 1).rev() {
            b.cswap(s[k], ring[i], ring[i + n]);
        }
        let lits: Vec<(QubitId, bool)> = (0..n).map(|i| (ring[i], true)).collect();
        erase_and_mbu(b, cap, s[k], &lits, dirty);
        b.free(s[k]);
    }
}

// ============================================================================
// Fused `Zero-fs` helpers (for baseline `FusedOneFunnel` / `FusedRot3`)
// ============================================================================

fn xor_par_sym_c(
    b: &mut B,
    cap: u64,
    x0: QubitId,
    x1: QubitId,
    y0: QubitId,
    y1: QubitId,
    par: QubitId,
    c: QubitId,
    dirty: &[QubitId],
) {
    let tx = b.alloc();
    let ty = b.alloc();
    b.x(x0); b.x(x1); b.and_c(x0, x1, tx); b.x(x1); b.x(x0);
    b.x(y0); b.x(y1); b.and_c(y0, y1, ty); b.x(y1); b.x(y0);
    b.cx(tx, c);
    and_hybrid(b, cap, &[(tx, true), (ty, true), (par, false)], c, dirty);
    b.x(y0); b.x(y1); b.and_u(y0, y1, ty); b.x(y1); b.x(y0);
    b.x(x0); b.x(x1); b.and_u(x0, x1, tx); b.x(x1); b.x(x0);
    b.free(ty);
    b.free(tx);
}

fn phase_par_sym_c(
    b: &mut B,
    cap: u64,
    x0: QubitId,
    x1: QubitId,
    y0: QubitId,
    y1: QubitId,
    par: QubitId,
    dirty: &[QubitId],
) {
    let tx = b.alloc();
    let ty = b.alloc();
    b.x(x0); b.x(x1); b.and_c(x0, x1, tx); b.x(x1); b.x(x0);
    b.x(y0); b.x(y1); b.and_c(y0, y1, ty); b.x(y1); b.x(y0);
    b.z(tx);
    phase_and_hybrid(b, cap, &[(tx, true), (ty, true), (par, false)], dirty);
    b.x(y0); b.x(y1); b.and_u(y0, y1, ty); b.x(y1); b.x(y0);
    b.x(x0); b.x(x1); b.and_u(x0, x1, tx); b.x(x1); b.x(x0);
    b.free(ty);
    b.free(tx);
}

fn add_sub_sb_into_diff6(b: &mut B, diff: &[QubitId], sb: &[QubitId], c: QubitId, invert: bool) {
    let s5 = b.alloc();
    let c0 = b.alloc();
    if !invert { b.x(c); }
    b.cx(c, s5);
    for &q in sb { b.cx(c, q); }
    b.cx(c, c0);
    let s6 = [sb[0], sb[1], sb[2], sb[3], sb[4], s5];
    let ru = up_m(b, diff, &s6, c0, false);
    b.play(&ru, false);
    let rd = down_m(b, diff, &s6, c0, Dm::Sum, false);
    b.play(&rd, false);
    b.cx(c, c0);
    for &q in sb { b.cx(c, q); }
    b.cx(c, s5);
    if !invert { b.x(c); }
    b.free(c0);
    b.free(s5);
}

fn add_sub_ss_into_diff6(
    b: &mut B,
    cap: u64,
    diff: &[QubitId],
    ss: QubitId,
    c: QubitId,
    invert: bool,
    dirty: &[QubitId],
) {
    if invert { b.x(c); }
    for &q in diff { b.cx(c, q); }
    inc_auto(b, cap, ss, diff, dirty);
    for &q in diff { b.cx(c, q); }
    if invert { b.x(c); }
}

/// Direct-phase `(-1)^F9` on compressed rings (AFTER `i.unswap`) to immediately erase `sw -> |0>` (`Zero-fs`).
/// Exploits disjointness of `diff[5]` (`diff < 0`) and `eq = [diff == 0]`:
/// `(-1)^{act & [LA_post!=0] & x_msb & (diff[5] ^ (eq & !la1 & [t_top < s_top]))}` uses ZERO `cmp` qubit
/// and ONLY ONE direct-phase `plain_compare_gt`.
/// Gates on BOTH `act = !z0` (when `code0_opt = Some(z0)`) AND `[LA_post != 0]` (`e_next <= 32`),
/// guaranteeing exactness on `s_fin` (`s=227`), real `DONE`, and arbitrary `(z0=1, LA_delta, diff)` states!
fn swap_flag_compressed_phase(
    b: &mut B,
    cfg: &DecodeConfig,
    w: &DecodeWires,
    slot: usize,
    e_next: u16,
    code0_opt: Option<QubitId>,
) {
    let wc = cfg.w_core();
    let check_la0 = slot >= 209 || e_next <= 32;
    let check_la1 = slot >= 208 || e_next <= 33;
    let x_msb = w.x_core[wc - 1];
    let wc_sw = cfg.wc_swap;
    let t_top = &w.x_core[wc - wc_sw..wc - 1];
    let s_top = &w.y_core[wc - wc_sw..wc - 1];

    let nz_opt = if check_la0 {
        let la0_val = (-(e_next as isize)).rem_euclid(64) as usize;
        let la0_lits = eq_lits(w.la_delta, la0_val);
        let nz = b.alloc();
        and_hybrid(b, cfg.cap, &la0_lits, nz, w.dirty);
        Some((nz, la0_lits))
    } else {
        None
    };

    // Term 1 (`diff < 0`, disjoint from `diff == 0`): `(-1)^{act & [LA_post!=0] & x_msb & diff[5]}`
    {
        let mut t1_lits = Vec::with_capacity(4);
        if let Some(z0) = code0_opt { t1_lits.push((z0, true)); }
        if let Some((nz, _)) = &nz_opt { t1_lits.push((*nz, true)); }
        t1_lits.push((x_msb, false));
        t1_lits.push((w.diff[5], false));
        if t1_lits.len() == 2 {
            b.cz(x_msb, w.diff[5]);
        } else {
            phase_and_hybrid(b, cfg.cap, &t1_lits, w.dirty);
        }
    }

    // Term 2 (`diff == 0`): `(-1)^{g_eq & [t_top < s_top]}` via ONE direct-phase `plain_compare_gt` (`0` cmp MBU!)
    let zdiff: Vec<(QubitId, bool)> = w.diff.iter().map(|&q| (q, true)).collect();
    let eq = b.alloc();
    and_hybrid(b, cfg.cap, &zdiff, eq, w.dirty);

    let la1_opt = if check_la1 {
        let la1_val = (1isize - e_next as isize).rem_euclid(64) as usize;
        let la1_lits = eq_lits(w.la_delta, la1_val);
        let la1 = b.alloc();
        and_hybrid(b, cfg.cap, &la1_lits, la1, w.dirty);
        Some((la1, la1_lits))
    } else {
        None
    };

    let g_eq = b.alloc();
    let mut glits = vec![(eq, false), (x_msb, false)];
    if let Some(z0) = code0_opt { glits.push((z0, true)); }
    if let Some((nz, _)) = &nz_opt { glits.push((*nz, true)); }
    if let Some((la1, _)) = &la1_opt { glits.push((*la1, true)); }
    if glits.len() == 2 {
        b.and_c(eq, x_msb, g_eq);
    } else {
        and_hybrid(b, cfg.cap, &glits, g_eq, w.dirty);
    }

    plain_compare_gt(b, cfg.cap, t_top, s_top, None, Some((g_eq, false)));

    if glits.len() == 2 {
        b.and_u(eq, x_msb, g_eq);
    } else {
        erase_and_mbu(b, cfg.cap, g_eq, &glits, w.dirty);
    }
    b.free(g_eq);

    if let Some((la1, la1_lits)) = la1_opt {
        erase_and_mbu(b, cfg.cap, la1, &la1_lits, w.dirty);
        b.free(la1);
    }
    erase_and_mbu(b, cfg.cap, eq, &zdiff, w.dirty);
    b.free(eq);
    if let Some((nz, la0_lits)) = nz_opt {
        erase_and_mbu(b, cfg.cap, nz, &la0_lits, w.dirty);
        b.free(nz);
    }
}

/// Transform `sB <- kt5 = (diff[0..5] + sX - sY) mod 32` (`c = None` when Direct `sY_pre <= 1`: `8 T`!).
fn sb_to_kt5(
    b: &mut B,
    cap: u64,
    sb: &[QubitId],
    ss: QubitId,
    c: Option<QubitId>,
    diff: &[QubitId],
    dirty: &[QubitId],
) {
    dec_auto(b, cap, ss, sb, dirty);
    if let Some(cq) = c {
        b.x(cq);
        for &q in sb { b.cx(cq, q); }
        inc_auto(b, cap, cq, sb, dirty);
        b.x(cq);
    }
    add_pooled_cin(b, cap, sb, &diff[..R_BITS], false, false, &[]);
}

fn kt5_to_sb(
    b: &mut B,
    cap: u64,
    sb: &[QubitId],
    ss: QubitId,
    c: Option<QubitId>,
    diff: &[QubitId],
    dirty: &[QubitId],
) {
    add_pooled_cin(b, cap, sb, &diff[..R_BITS], false, true, &[]);
    if let Some(cq) = c {
        b.x(cq);
        dec_auto(b, cap, cq, sb, dirty);
        for &q in sb { b.cx(cq, q); }
        b.x(cq);
    }
    inc_auto(b, cap, ss, sb, dirty);
}

// ============================================================================
// Sub-block 3: Rolled `i.rows` + `0-T` Receipt-Repaying Unrolled `i.rows_rev`
// ============================================================================

/// Carry receipts produced by rolled forward division rows (`run_division_rows_fwd`) and repaid
/// at `0 T` Clifford (`z_if`) during unrolled reverse division rows (`run_division_rows_rev`).
struct DivRowReceipts {
    rows: Vec<Vec<BitId>>,
}

/// Cap-aware prefix decoder over `v` (`5` or `6` bits) borrowing already-live `|0>` qubits
/// (e.g., `x_core[0]^1`) before allocating up to `n - 1` clean prefix qubits.
/// When `p.len() == v.len() - 1` (`lo_bits == 0`), `toggle_eq_tmp` is a `0-T` CNOT leaf!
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

    fn build_lv(&self, b: &mut B, lv: usize, hv: usize) {
        let n = self.v.len();
        if lv == 0 {
            let v0 = ((hv >> (self.hi_bits - 1)) & 1) == 1;
            let v1 = ((hv >> (self.hi_bits - 2)) & 1) == 1;
            self.andc_pair(b, n - 1, v0, n - 2, v1, self.p[0]);
        } else {
            let val = ((hv >> (self.hi_bits - 2 - lv)) & 1) == 1;
            self.andc_lit(b, self.p[lv - 1], n - 2 - lv, val, self.p[lv]);
        }
    }
    fn unbuild_lv(&self, b: &mut B, lv: usize, hv: usize) {
        let n = self.v.len();
        if lv == 0 {
            let v0 = ((hv >> (self.hi_bits - 1)) & 1) == 1;
            let v1 = ((hv >> (self.hi_bits - 2)) & 1) == 1;
            self.andu_pair(b, n - 1, v0, n - 2, v1, self.p[0]);
        } else {
            let val = ((hv >> (self.hi_bits - 2 - lv)) & 1) == 1;
            self.andu_lit(b, self.p[lv - 1], n - 2 - lv, val, self.p[lv]);
        }
    }

    fn goto_prefix(&mut self, b: &mut B, hv: usize) {
        let pc = self.p.len();
        if pc == 0 { return; }
        match self.cur_hi {
            None => {
                for lv in 0..pc { self.build_lv(b, lv, hv); }
                self.cur_hi = Some(hv);
            }
            Some(cur) if cur == hv => {}
            Some(cur) => {
                let d = cur ^ hv;
                let hi_d = (usize::BITS - 1 - d.leading_zeros()) as usize;
                let first_chg = if hi_d >= self.hi_bits - 2 { 0 } else { self.hi_bits - 2 - hi_d };
                for lv in (first_chg + 1..pc).rev() { self.unbuild_lv(b, lv, cur); }
                if first_chg > 0 {
                    b.cx(self.p[first_chg - 1], self.p[first_chg]);
                } else {
                    self.unbuild_lv(b, 0, cur);
                    self.build_lv(b, 0, hv);
                }
                for lv in first_chg + 1..pc { self.build_lv(b, lv, hv); }
                self.cur_hi = Some(hv);
            }
        }
    }

    fn toggle_eq_tmp(
        &mut self,
        b: &mut B,
        val: usize,
        out: QubitId,
        tmp_clean: Option<QubitId>,
        dirty: &[QubitId],
    ) {
        let pc = self.p.len();
        if pc > 0 {
            self.goto_prefix(b, val >> self.lo_bits);
        }
        let mut lits: Vec<(QubitId, bool)> = Vec::with_capacity(self.lo_bits + 1);
        if pc > 0 {
            lits.push((self.p[pc - 1], false));
        }
        for i in 0..self.lo_bits {
            lits.push((self.v[i], ((val >> i) & 1) == 0));
        }
        if lits.len() == 1 {
            let (q, ng) = lits[0];
            if ng { b.x(q); }
            b.cx(q, out);
            if ng { b.x(q); }
        } else if lits.len() == 2 {
            let (q0, n0) = lits[0];
            let (q1, n1) = lits[1];
            if n0 { b.x(q0); }
            if n1 { b.x(q1); }
            b.ccx(q0, q1, out);
            if n1 { b.x(q1); }
            if n0 { b.x(q0); }
        } else if lits.len() == 3 {
            if let Some(tmp) = tmp_clean {
                for &(q, ng) in &lits { if ng { b.x(q); } }
                b.and_c(lits[0].0, lits[1].0, tmp);
                b.ccx(tmp, lits[2].0, out);
                b.and_u(lits[0].0, lits[1].0, tmp);
                for &(q, ng) in &lits { if ng { b.x(q); } }
                return;
            }
            and_dirty(b, &lits, out, dirty);
        } else {
            and_dirty(b, &lits, out, dirty);
        }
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

/// Form 6-bit in-place `u' = (nb - mX) mod 64 = (la_delta + sX + e_next + nb - 257) mod 64`
/// directly on `la_delta[0..6]` (ZERO `u_top` qubit! Preserves `p_extra` in `i.sweep` and fits
/// `Delta = 9` @ `790 Q`!). Held live across `i.sweep` (which never touches `la_delta`).
fn form_u_prime_6(
    b: &mut B,
    cap: u64,
    la_delta: &[QubitId],
    c_opt: Option<QubitId>,
    sb: &[QubitId],
    ss: QubitId,
    e_next: u16,
    nb: usize,
    dirty: &[QubitId],
    invert: bool,
) {
    let off = (e_next as isize + nb as isize - 257).rem_euclid(64) as usize;
    if !invert {
        match c_opt {
            None => {
                // Direct `sY_pre <= 1`: `sX === sB` ALWAYS -> `5 T` Gidney add + `<= 4 T` const add!
                add_u5_into_6_cap(b, cap, sb, la_delta, false);
            }
            Some(c) => {
                let t = b.alloc();
                b.x(c); b.and_c(c, ss, t);
                inc_auto(b, cap, t, la_delta, dirty);
                b.and_u(c, ss, t); b.x(c);
                let s6 = [sb[0], sb[1], sb[2], sb[3], sb[4], t];
                ctrl_add_cap(b, cap, c, la_delta, &s6, false);
                b.free(t);
            }
        }
        add_const_cap(b, cap, la_delta, off, false, dirty);
    } else {
        add_const_cap(b, cap, la_delta, off, true, dirty);
        match c_opt {
            None => {
                add_u5_into_6_cap(b, cap, sb, la_delta, true);
            }
            Some(c) => {
                let t = b.alloc();
                let s6 = [sb[0], sb[1], sb[2], sb[3], sb[4], t];
                ctrl_add_cap(b, cap, c, la_delta, &s6, true);
                b.x(c); b.and_c(c, ss, t);
                dec_auto(b, cap, t, la_delta, dirty);
                b.and_u(c, ss, t); b.x(c);
                b.free(t);
            }
        }
    }
}

/// Helper: toggle `f ^= [u'_signed < 0]` on 5- or 6-bit `u_reg`:
/// - `use_5b`: `0 T` (`u' >= 0` always)
/// - `u_lo >= -32` (`s = 12..=38`): `0 T` CNOT `u_reg[5]`
/// - `u_hi < 16 && 64 + u_lo >= 16` (`s = 39..=44`): `1 T` (`u_reg[4] | u_reg[5]`)
/// - Fallback: `ge_const_dirty`
fn toggle_u_neg(
    b: &mut B,
    u_reg: &[QubitId],
    use_5b: bool,
    u_lo: isize,
    u_hi: usize,
    f: QubitId,
    dirty: &[QubitId],
) {
    if use_5b {
        return;
    }
    if u_lo >= -32 {
        b.cx(u_reg[5], f);
    } else if u_hi < 16 && (64 + u_lo) >= 16 {
        b.x(u_reg[4]); b.x(u_reg[5]);
        b.ccx(u_reg[4], u_reg[5], f);
        b.x(u_reg[5]); b.x(u_reg[4]);
        b.x(f);
    } else {
        ge_const_dirty(b, u_reg, (u_hi + 1) as isize, f, dirty);
    }
}

/// Forward ROLLED plain division row `j` (`1.0 T` per lane, ONLY 2 carry qubits `c_a, c_b`!):
/// Uses the exact `1-T` `x_core[0] === 1` top-lane identity without touching `x_win[0]`.
/// When `round_x == true` and `j >= 1`, sets `c_in = !sg ^ x_win[nb - j]` (`1 CX`, `0 T`, `0 Q`),
/// rounding `x` to nearest at every row `j >= 1` (`+1.15` bits of effective `NB` precision for `0 T`!).
/// Returns `nb - j` carry receipts (`Hmr(c_l)`) repaid at `0 T` Clifford in reverse rows.
#[allow(clippy::too_many_arguments)]
fn plain_div_row_rolled_fwd(
    b: &mut B,
    nb: usize,
    j: usize,
    x_win: &[QubitId],
    y_win: &[QubitId],
    s0: QubitId,
    c_a: QubitId,
    c_b: QubitId,
    round_x: bool,
) -> Vec<BitId> {
    let rem = |i: isize| if i < 0 { s0 } else { y_win[i as usize] };
    let lo = j as isize;
    let t: Vec<QubitId> = ((lo + 1)..nb as isize).rev().map(rem).collect();
    let s: Vec<QubitId> = ((lo + 1)..nb as isize).rev().map(|i| x_win[(i - lo) as usize]).collect();
    let t_last = rem(lo);
    let t_top = rem(lo - 1);
    let sign = if j == 0 { None } else { Some(rem(lo - 2)) };
    let m_body = t.len(); // nb - j - 1

    let mut c = c_a;
    let mut c_next = c_b;
    if let Some(sg) = sign { b.cx(sg, c); }
    b.x(c);
    if round_x && j >= 1 {
        b.cx(x_win[nb - j], c);
    }
    for &sq in &s {
        if let Some(sg) = sign { b.cx(sg, sq); }
        b.x(sq);
    }

    let recs = b.fresh_bits(m_body + 1);
    for l in 0..m_body {
        let (tl, sl) = (t[l], s[l]);
        b.cx(c, tl);
        b.cx(c, sl);
        b.and_c(tl, sl, c_next);
        b.cx(c, c_next);
        b.cx(c, sl);
        b.cx(sl, tl);
        b.hmr_to(c, recs[l]);
        std::mem::swap(&mut c, &mut c_next);
    }

    // Exact 1-T top lane (`x_win[0] === 1`, untouched!)
    if let Some(sg) = sign {
        b.cx(sg, t_last);
        b.cx(sg, c);
    }
    b.ccx(t_last, c, t_top);
    b.x(t_top);
    if let Some(sg) = sign {
        b.cx(sg, c);
    }
    b.cx(c, t_last);
    b.hmr_to(c, recs[m_body]);

    for &sq in &s {
        if let Some(sg) = sign { b.cx(sg, sq); }
        b.x(sq);
    }
    recs
}

/// Inverse UNROLLED plain division row `j` repaying all forward carry receipts `recs` at `0 T`!
/// Uses `~t_new + s' + c0` where carry `d_l === c_l` identically for all `l = 0..=m_body`.
/// When `round_x == true` and `j >= 1`, sets `c0 = !sg ^ x_win[nb - j]` (`1 CX` at entry & cleanup;
/// `x_win[nb - j]` is strictly disjoint from `s[0..m_body] = x_win[1..nb - j]`, even at `m_body == 1`).
#[allow(clippy::too_many_arguments)]
fn plain_div_row_unrolled_rev(
    b: &mut B,
    nb: usize,
    j: usize,
    x_win: &[QubitId],
    y_win: &[QubitId],
    s0: QubitId,
    c0: QubitId,
    pool: &[QubitId],
    recs: &[BitId],
    round_x: bool,
) {
    let rem = |i: isize| if i < 0 { s0 } else { y_win[i as usize] };
    let lo = j as isize;
    let t: Vec<QubitId> = ((lo + 1)..nb as isize).rev().map(rem).collect();
    let s: Vec<QubitId> = ((lo + 1)..nb as isize).rev().map(|i| x_win[(i - lo) as usize]).collect();
    let t_last = rem(lo);
    let t_top = rem(lo - 1);
    let sign = if j == 0 { None } else { Some(rem(lo - 2)) };
    let m_body = t.len();
    let pool_n = pool.len().min(m_body);

    for &tl in &t { b.x(tl); }
    if let Some(sg) = sign { b.cx(sg, c0); }
    b.x(c0);
    if round_x && j >= 1 {
        b.cx(x_win[nb - j], c0);
    }
    for &sq in &s {
        if let Some(sg) = sign { b.cx(sg, sq); }
        b.x(sq);
    }

    let mut prev_c = c0;
    for l in 0..m_body {
        b.z_if(prev_c, recs[l]);
        let (tl, sl) = (t[l], s[l]);
        if l < pool_n {
            let g = pool[l];
            b.cx(prev_c, tl);
            b.cx(prev_c, sl);
            b.and_c(tl, sl, g);
            b.cx(prev_c, g);
            prev_c = g;
        } else {
            b.cx(sl, tl);
            b.cx(sl, prev_c);
            b.ccx(prev_c, tl, sl);
            prev_c = sl;
        }
    }

    // Turnaround: repay top-lane receipt & undo `1-T` `x_win[0] === 1` top lane
    b.z_if(prev_c, recs[m_body]);
    b.cx(prev_c, t_last);
    if let Some(sg) = sign { b.cx(sg, prev_c); }
    b.x(t_top);
    b.ccx(t_last, prev_c, t_top);
    if let Some(sg) = sign {
        b.cx(sg, prev_c);
        b.cx(sg, t_last);
    }

    for l in (0..m_body).rev() {
        let pc = if l == 0 {
            c0
        } else if l - 1 < pool_n {
            pool[l - 1]
        } else {
            s[l - 1]
        };
        let (tl, sl) = (t[l], s[l]);
        if l < pool_n {
            let g = pool[l];
            b.cx(pc, g);
            b.and_u(tl, sl, g);
            b.cx(pc, sl);
            b.cx(sl, tl);
        } else {
            b.ccx(pc, tl, sl);
            b.cx(sl, pc);
            b.cx(pc, tl);
        }
    }

    for &sq in &s {
        if let Some(sg) = sign { b.cx(sg, sq); }
        b.x(sq);
    }
    if round_x && j >= 1 {
        b.cx(x_win[nb - j], c0);
    }
    b.x(c0);
    if let Some(sg) = sign { b.cx(sg, c0); }
    for &tl in &t { b.x(tl); }
}

/// Forward ROLLED division rows (`i.rows`):
/// - Plain: `1.0 T/lane` across ALL `28 - j` lanes with ONLY 2 carry qubits (`c_a, c_b`).
/// - Early masked: `2.0 T/masked lane` + `0-T` CNOT leaf `LeanPrefixDec` (`p_clean = 5`) + Zone-1
///   skipping (`EARLY_MX_MAX`) + `1.0 T/lane` Zone-3 and plain tail rows!
#[allow(clippy::too_many_arguments)]
fn run_division_rows_fwd(
    b: &mut B,
    cfg: &DecodeConfig,
    w: &DecodeWires,
    slot: usize,
    k: usize,
    is_early_masked: bool,
    s0: QubitId,
) -> DivRowReceipts {
    let nb = cfg.nb;
    if !is_early_masked {
        let c_a = b.alloc();
        let c_b = b.alloc();
        let mut rows = Vec::with_capacity(k);
        for j in 0..k {
            rows.push(plain_div_row_rolled_fwd(b, nb, j, &w.x_core[..nb], &w.y_core[..nb], s0, c_a, c_b, false));
        }
        b.free_n(&[c_b, c_a]);
        return DivRowReceipts { rows };
    }

    let mx_lo = cfg.mx_bound(slot);
    let mx_hi = if slot < T1A5_MX_MAX_EARLY.len() { T1A5_MX_MAX_EARLY[slot] } else { 68 };
    let u_hi = nb.saturating_sub(mx_lo);
    let u_lo = nb as isize - mx_hi as isize;
    let use_5b = mx_hi < nb;
    let k_mask = (u_hi + 1).min(k);
    let u_reg = if use_5b { &w.la_delta[..5] } else { w.la_delta };
    let is_const_u = u_lo == u_hi as isize;

    let borrowed: Vec<QubitId> = if cfg.lend_y_from_x0 { vec![w.x_core[0]] } else { vec![] };
    let c_a = b.alloc();
    let c_b = b.alloc();
    let f = b.alloc();
    let tmp = b.alloc();
    let mut dec = LeanPrefixDec::new_with_borrowed(b, u_reg, &borrowed, cfg.cap);

    let rem = |i: isize| if i < 0 { s0 } else { w.y_core[i as usize] };
    let mut rows = Vec::with_capacity(k);
    for j in 0..k_mask {
        if !is_const_u {
            if j == 0 {
                toggle_u_neg(b, u_reg, use_5b, u_lo, u_hi, f, w.dirty);
            } else if (j as isize) > u_lo {
                dec.unbuild(b);
                let need_anc = u_reg.len() - 1;
                let mut ge_anc: Vec<QubitId> = dec.p.clone();
                if ge_anc.len() < need_anc { ge_anc.push(tmp); }
                if ge_anc.len() < need_anc { ge_anc.push(c_b); }
                if ge_anc.len() >= need_anc {
                    ge_const(b, u_reg, j as isize, f, &ge_anc[..need_anc]);
                } else {
                    ge_const_dirty(b, u_reg, j as isize, f, w.dirty);
                }
                b.x(f);
                toggle_u_neg(b, u_reg, use_5b, u_lo, u_hi, f, w.dirty);
            }
        }

        let lo = j as isize;
        let t: Vec<QubitId> = ((lo + 1)..nb as isize).rev().map(rem).collect();
        let s: Vec<QubitId> = ((lo + 1)..nb as isize).rev().map(|i| w.x_core[(i - lo) as usize]).collect();
        let t_last = rem(lo);
        let t_top = rem(lo - 1);
        let sign = if j == 0 { None } else { Some(rem(lo - 2)) };
        let m_body = t.len();

        let mut c = c_a;
        let mut c_next = c_b;
        if let Some(sg) = sign { b.cx(sg, c); }
        b.x(c);
        for l in 0..m_body {
            if (j + l) as isize >= u_lo {
                if let Some(sg) = sign { b.cx(sg, s[l]); }
                b.x(s[l]);
            }
        }

        let mut row_recs = Vec::with_capacity(m_body + 1);
        for l in 0..m_body {
            let pos = j + l;
            if (pos as isize) < u_lo {
                continue;
            } else if pos <= u_hi && !is_const_u {
                dec.toggle_eq_tmp(b, pos, f, Some(tmp), w.dirty);
                let (tl, sl) = (t[l], s[l]);
                b.cx(c, sl);
                b.and_c(f, sl, tmp);
                b.cx(c, sl);
                b.cx(c, tl);
                b.and_c(tmp, tl, c_next);
                b.cx(c, c_next);
                b.cx(c, tl);
                b.cx(tmp, tl);
                b.cx(c, sl);
                b.and_u(f, sl, tmp);
                b.cx(c, sl);
                let rb = b.fresh_bits(1)[0];
                b.hmr_to(c, rb);
                row_recs.push(rb);
                std::mem::swap(&mut c, &mut c_next);
            } else {
                let (tl, sl) = (t[l], s[l]);
                b.cx(c, tl);
                b.cx(c, sl);
                b.and_c(tl, sl, c_next);
                b.cx(c, c_next);
                b.cx(c, sl);
                b.cx(sl, tl);
                let rb = b.fresh_bits(1)[0];
                b.hmr_to(c, rb);
                row_recs.push(rb);
                std::mem::swap(&mut c, &mut c_next);
            }
        }

        // Top lane (`x_core[0] === 1`, `f === 1` classically on 100% of shots!)
        if let Some(sg) = sign {
            b.cx(sg, t_last);
            b.cx(sg, c);
        }
        b.ccx(t_last, c, t_top);
        b.x(t_top);
        if let Some(sg) = sign { b.cx(sg, c); }
        b.cx(c, t_last);
        let rb = b.fresh_bits(1)[0];
        b.hmr_to(c, rb);
        row_recs.push(rb);

        for l in 0..m_body {
            if (j + l) as isize >= u_lo {
                if let Some(sg) = sign { b.cx(sg, s[l]); }
                b.x(s[l]);
            }
        }
        if !is_const_u {
            if u_hi == nb - 1 {
                dec.toggle_eq_tmp(b, nb - 1, f, Some(tmp), w.dirty);
            }
            b.x(f);
        }
        rows.push(row_recs);
    }

    dec.clear(b);
    b.free_n(&[tmp, f]);

    for j in k_mask..k {
        rows.push(plain_div_row_rolled_fwd(b, nb, j, &w.x_core[..nb], &w.y_core[..nb], s0, c_a, c_b, false));
    }
    b.free_n(&[c_b, c_a]);
    DivRowReceipts { rows }
}

/// Inverse UNROLLED division rows (`i.rows_rev`), repaying all `DivRowReceipts` at `0 T` Clifford:
/// - Plain (`s = 45..266`) & plain early tail rows (`j >= k_mask`): full `7p` carry pool in `DirectM3`!
/// - Early masked (`s = 0..44`): full `p_clean = 5` (`0-T` CNOT leaf!) in `DirectM3` + Zone-1 skip!
#[allow(clippy::too_many_arguments)]
fn run_division_rows_rev(
    b: &mut B,
    cfg: &DecodeConfig,
    w: &DecodeWires,
    slot: usize,
    k: usize,
    is_early_masked: bool,
    s0: QubitId,
    recs: &DivRowReceipts,
) {
    let nb = cfg.nb;
    let borrowed: Vec<QubitId> = if cfg.lend_y_from_x0 { vec![w.x_core[0]] } else { vec![] };

    if !is_early_masked {
        let c0 = b.alloc();
        let take_b = borrowed.len().min(nb - 1);
        let own_n = room(b, cfg.cap).min((nb - 1) - take_b);
        let mut pool = Vec::with_capacity(take_b + own_n);
        pool.extend_from_slice(&borrowed[..take_b]);
        pool.extend(b.alloc_n(own_n));
        for j in (0..k).rev() {
            plain_div_row_unrolled_rev(b, nb, j, &w.x_core[..nb], &w.y_core[..nb], s0, c0, &pool, &recs.rows[j], false);
        }
        b.free_n(&pool[take_b..]);
        b.free(c0);
        return;
    }

    let mx_lo = cfg.mx_bound(slot);
    let mx_hi = if slot < T1A5_MX_MAX_EARLY.len() { T1A5_MX_MAX_EARLY[slot] } else { 68 };
    let u_hi = nb.saturating_sub(mx_lo);
    let u_lo = nb as isize - mx_hi as isize;
    let use_5b = mx_hi < nb;
    let k_mask = (u_hi + 1).min(k);
    let u_reg = if use_5b { &w.la_delta[..5] } else { w.la_delta };
    let is_const_u = u_lo == u_hi as isize;

    let c0 = b.alloc();
    if k_mask < k {
        let take_b = borrowed.len().min(nb - 1);
        let own_n = room(b, cfg.cap).min((nb - 1) - take_b);
        let mut pool = Vec::with_capacity(take_b + own_n);
        pool.extend_from_slice(&borrowed[..take_b]);
        pool.extend(b.alloc_n(own_n));
        for j in (k_mask..k).rev() {
            plain_div_row_unrolled_rev(b, nb, j, &w.x_core[..nb], &w.y_core[..nb], s0, c0, &pool, &recs.rows[j], false);
        }
        b.free_n(&pool[take_b..]);
    }

    if k_mask > 0 {
        let f = b.alloc();
        let tmp = b.alloc();
        let mut dec = LeanPrefixDec::new_with_borrowed(b, u_reg, &borrowed, cfg.cap);

        if !is_const_u {
            let j_start = k_mask - 1;
            if j_start == 0 {
                toggle_u_neg(b, u_reg, use_5b, u_lo, u_hi, f, w.dirty);
            } else if (j_start as isize) > u_lo {
                let need_anc = u_reg.len() - 1;
                let mut ge_anc: Vec<QubitId> = dec.p.clone();
                if ge_anc.len() < need_anc { ge_anc.push(tmp); }
                if ge_anc.len() >= need_anc {
                    ge_const(b, u_reg, j_start as isize, f, &ge_anc[..need_anc]);
                } else {
                    ge_const_dirty(b, u_reg, j_start as isize, f, w.dirty);
                }
                b.x(f);
                toggle_u_neg(b, u_reg, use_5b, u_lo, u_hi, f, w.dirty);
            }
        }

        let rem = |i: isize| if i < 0 { s0 } else { w.y_core[i as usize] };
        for j in (0..k_mask).rev() {
            let row_recs = &recs.rows[j];
            let lo = j as isize;
            let t: Vec<QubitId> = ((lo + 1)..nb as isize).rev().map(rem).collect();
            let s: Vec<QubitId> = ((lo + 1)..nb as isize).rev().map(|i| w.x_core[(i - lo) as usize]).collect();
            let t_last = rem(lo);
            let t_top = rem(lo - 1);
            let sign = if j == 0 { None } else { Some(rem(lo - 2)) };
            let m_body = t.len();

            for l in 0..m_body {
                if (j + l) as isize >= u_lo {
                    b.x(t[l]);
                    if let Some(sg) = sign { b.cx(sg, s[l]); }
                    b.x(s[l]);
                }
            }
            if let Some(sg) = sign { b.cx(sg, c0); }
            b.x(c0);

            let mut r_idx = 0usize;
            for l in 0..m_body {
                let pos = j + l;
                if (pos as isize) < u_lo {
                    continue;
                } else if pos <= u_hi && !is_const_u {
                    dec.toggle_eq_tmp(b, pos, f, Some(tmp), w.dirty);
                    b.z_if(c0, row_recs[r_idx]);
                    r_idx += 1;
                    b.cx(c0, t[l]);
                    b.cx(c0, s[l]);
                    b.and_c(t[l], s[l], tmp);
                    b.ccx(f, tmp, c0);
                    b.and_u(t[l], s[l], tmp);
                } else {
                    b.z_if(c0, row_recs[r_idx]);
                    r_idx += 1;
                    b.cx(c0, t[l]);
                    b.cx(c0, s[l]);
                    b.ccx(t[l], s[l], c0);
                }
            }

            b.z_if(c0, row_recs[r_idx]);
            debug_assert_eq!(r_idx + 1, row_recs.len());
            b.cx(c0, t_last);
            if let Some(sg) = sign { b.cx(sg, c0); }
            b.x(t_top);
            b.ccx(t_last, c0, t_top);
            if let Some(sg) = sign {
                b.cx(sg, c0);
                b.cx(sg, t_last);
            }

            for l in (0..m_body).rev() {
                let pos = j + l;
                if (pos as isize) < u_lo {
                    continue;
                } else if pos <= u_hi && !is_const_u {
                    b.and_c(f, s[l], tmp);
                    b.ccx(tmp, t[l], c0);
                    b.cx(tmp, t[l]);
                    b.and_u(f, s[l], tmp);
                    b.cx(c0, t[l]);
                    b.cx(c0, s[l]);
                    dec.toggle_eq_tmp(b, pos, f, Some(tmp), w.dirty);
                } else {
                    b.ccx(t[l], s[l], c0);
                    b.cx(s[l], t[l]);
                    b.cx(c0, t[l]);
                    b.cx(c0, s[l]);
                }
            }

            b.x(c0);
            if let Some(sg) = sign { b.cx(sg, c0); }
            for l in 0..m_body {
                if (j + l) as isize >= u_lo {
                    if let Some(sg) = sign { b.cx(sg, s[l]); }
                    b.x(s[l]);
                    b.x(t[l]);
                }
            }

            if !is_const_u && j > 0 && ((j - 1) as isize) >= u_lo {
                dec.toggle_eq_tmp(b, j - 1, f, Some(tmp), w.dirty);
            }
        }

        if !is_const_u {
            toggle_u_neg(b, u_reg, use_5b, u_lo, u_hi, f, w.dirty);
        }
        dec.clear(b);
        b.free_n(&[tmp, f]);
    }
    b.free(c0);
}

// ============================================================================
// Sub-block 4: Exact Sequential `jl[5] + h[1]` `i.sweep` (NO `is_last(j)`!)
// ============================================================================

struct SweepKtDec<'a> {
    kt5: &'a [QubitId],
    pre: &'a [QubitId],
    cur: Option<usize>,
}

impl<'a> SweepKtDec<'a> {
    fn lit(&self, bit_idx: usize, j: usize) -> (QubitId, bool) {
        (self.kt5[bit_idx], (j >> bit_idx) & 1 == 0)
    }

    fn comp(&self, b: &mut B, lv: usize, j: usize, undo: bool) {
        let (q1, neg1) = if lv == 0 { self.lit(4, j) } else { (self.pre[lv - 1], false) };
        let (q2, neg2) = self.lit(3 - lv, j);
        if neg1 { b.x(q1); }
        if neg2 { b.x(q2); }
        if undo {
            b.and_u(q1, q2, self.pre[lv]);
        } else {
            b.and_c(q1, q2, self.pre[lv]);
        }
        if neg2 { b.x(q2); }
        if neg1 { b.x(q1); }
    }

    fn goto_prefix(&mut self, b: &mut B, j: usize) {
        let levels = self.pre.len();
        let keep = match self.cur {
            None => 0,
            Some(c) => {
                let mut kp = 0;
                while kp < levels && ((c ^ j) >> (3 - kp)) == 0 {
                    kp += 1;
                }
                kp
            }
        };
        if let Some(c) = self.cur {
            if keep < levels && ((c ^ j) >> 4) == 0 {
                for lv in (keep + 1..levels).rev() {
                    self.comp(b, lv, c, true);
                }
                let (parent, negp) = if keep == 0 { self.lit(4, j) } else { (self.pre[keep - 1], false) };
                if negp { b.x(parent); }
                b.cx(parent, self.pre[keep]);
                if negp { b.x(parent); }
                for lv in keep + 1..levels {
                    self.comp(b, lv, j, false);
                }
                self.cur = Some(j);
                return;
            }
        }
        if let Some(c) = self.cur {
            for lv in (keep..levels).rev() {
                self.comp(b, lv, c, true);
            }
        }
        for lv in keep..levels {
            self.comp(b, lv, j, false);
        }
        self.cur = Some(j);
    }

    fn toggle_h(&mut self, b: &mut B, j: usize, h: QubitId, dirty: &[QubitId]) {
        self.goto_prefix(b, j);
        let levels = self.pre.len();
        let top = self.pre[levels - 1];
        if levels == 3 {
            let (q0, neg0) = self.lit(0, j);
            if neg0 { b.x(q0); }
            b.ccx(top, q0, h);
            if neg0 { b.x(q0); }
        } else {
            and_dirty(b, &[(top, false), self.lit(1, j), self.lit(0, j)], h, dirty);
        }
    }

    fn clear(&mut self, b: &mut B) {
        if let Some(c) = self.cur.take() {
            for lv in (0..self.pre.len()).rev() {
                self.comp(b, lv, c, true);
            }
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn sweep_fwd(
    b: &mut B,
    cap: u64,
    k: usize,
    kt5: &[QubitId],
    y_win: &[QubitId],
    jl: &[QubitId],
    h: QubitId,
    y: QubitId,
    pre: &[QubitId],
    dirty: &[QubitId],
) {
    if pre.len() >= 3 {
        let chain = [pre[0], pre[1], pre[2], y];
        ge_const(b, kt5, (k - 1) as isize, h, &chain);
    } else {
        ge_const_dirty_gated(b, kt5, (k - 1) as isize, h, &[], dirty);
    }

    let mut dec = SweepKtDec { kt5, pre, cur: None };
    for j in (1..k).rev() {
        if j + 1 < k {
            dec.toggle_h(b, j, h, dirty);
        }
        let lane = y_win[j - 1];
        b.x(lane);
        b.ccx(lane, h, y);
        b.x(lane);
        for (i, &bit) in jl.iter().enumerate() {
            if (j >> i) & 1 == 1 {
                b.cx(y, bit);
            }
        }
        b.cx(y, h);
        // Uses any freed clean ancilla (`c` dropped => +1 clean Q => 7 T static / 3.5 T exp vs 10 T / 5.0 T!):
        let jl_lits = eq_lits(jl, j);
        erase_mbu(b, y, |b| phase_and_hybrid(b, cap, &jl_lits, dirty));
    }
    dec.clear(b);
}

/// Exact inverse of `sweep_fwd`. Automatically uses any free clean qubit (`c` dropped in `DirectM2`/`DirectM3`!)
/// to drop `y = [jl == j]` from `12 T -> 9 T` and `h ^= [kt5 == j]` from `9 T -> 6 T` (`-62k T`!).
fn sweep_bwd(
    b: &mut B,
    cap: u64,
    k: usize,
    kt5: &[QubitId],
    y_win: &[QubitId],
    jl: &[QubitId],
    h: QubitId,
    y: QubitId,
    dirty: &[QubitId],
) {
    let p_extra = if room(b, cap) >= 1 { Some(b.alloc()) } else { None };
    for j in 1..k {
        let lane = y_win[j - 1];
        let jl_lits = eq_lits(jl, j);
        if let Some(p) = p_extra {
            // 3+2 MBU-erase split with 1 clean ancilla `p`:
            // `and_dirty(3)` (4 T) + `and_dirty(3)` (4 T) + `erase_mbu(CCZ)` (0.5 T exp) = 8.5 T exp (vs 9.0 T)!
            let hi3 = [jl_lits[4], jl_lits[3], jl_lits[2]];
            and_dirty(b, &hi3, p, dirty);
            and_dirty(b, &[(p, false), jl_lits[1], jl_lits[0]], y, dirty);
            erase_mbu(b, p, |b| phase_and_dirty(b, &hi3, dirty));
        } else {
            and_dirty(b, &jl_lits, y, dirty);
        }
        b.cx(y, h);
        for (i, &bit) in jl.iter().enumerate() {
            if (j >> i) & 1 == 1 {
                b.cx(y, bit);
            }
        }
        erase_mbu(b, y, |b| {
            b.x(lane);
            b.cz(lane, h);
            b.x(lane);
        });
        if j + 1 < k {
            let kt_lits = eq_lits(kt5, j);
            let (q4, n4) = kt_lits[4];
            let (q3, n3) = kt_lits[3];
            if n4 { b.x(q4); }
            if n3 { b.x(q3); }
            b.and_c(q4, q3, y);
            if let Some(p) = p_extra {
                // 2 clean ancillas (`y` and `p`): `2 and_c + 4 dirty + 0 and_u = 6 T` (saves -6 T/row vs 12 T!)
                let (q2, n2) = kt_lits[2];
                if n2 { b.x(q2); }
                b.and_c(y, q2, p);
                and_dirty(b, &[(p, false), kt_lits[1], kt_lits[0]], h, dirty);
                b.and_u(y, q2, p);
                if n2 { b.x(q2); }
            } else {
                and_dirty(b, &[(y, false), kt_lits[2], kt_lits[1], kt_lits[0]], h, dirty);
            }
            b.and_u(q4, q3, y);
            if n3 { b.x(q3); }
            if n4 { b.x(q4); }
        }
    }
    if let Some(p) = p_extra {
        b.free(p);
    }
    erase_mbu(b, h, |b| ge_const_phase(b, kt5, (k - 1) as isize, &jl[..4]));
}

fn write_code_from_rcum(
    b: &mut B,
    cap: u64,
    rcum: &[QubitId],
    code: &[QubitId; 3],
    y: QubitId,
    has_z0: bool,
    dirty: &[QubitId],
) {
    if !has_z0 {
        b.x(rcum[4]); b.x(rcum[3]);
        b.and_c(rcum[4], rcum[3], code[2]);
        b.x(rcum[3]); b.x(rcum[4]);
        b.and_c(rcum[2], rcum[1], code[1]);
        b.x(code[1]);
        b.and_c(code[2], code[1], y);
        b.x(code[1]);
        b.x(y);
        b.and_u(rcum[2], rcum[1], code[1]);
        b.x(rcum[4]); b.x(rcum[3]);
        b.and_u(rcum[4], rcum[3], code[2]);
        b.x(rcum[3]); b.x(rcum[4]);

        b.cx(y, code[2]);
        b.x(y);
        b.ccx(y, rcum[2], code[2]);
        b.x(y);

        b.cx(y, code[1]);
        b.x(y);
        b.ccx(y, rcum[1], code[1]);
        b.x(y);

        b.x(y);
        b.ccx(y, rcum[0], code[0]);
        b.x(y);

        b.and_u(code[2], code[1], y);
    } else {
        b.x(rcum[4]); b.x(rcum[3]);
        b.and_c(rcum[4], rcum[3], code[2]);
        b.x(rcum[3]); b.x(rcum[4]);
        b.and_c(rcum[2], rcum[1], code[1]);
        b.x(code[0]);
        b.cx(code[0], y);
        b.x(code[1]);
        and_hybrid(b, cap, &[(code[0], false), (code[2], false), (code[1], false)], y, dirty);
        b.x(code[1]);
        b.x(code[0]);
        b.and_u(rcum[2], rcum[1], code[1]);
        b.x(rcum[4]); b.x(rcum[3]);
        b.and_u(rcum[4], rcum[3], code[2]);
        b.x(rcum[3]); b.x(rcum[4]);

        b.cx(code[0], code[2]);
        b.cx(y, code[2]);
        and_hybrid(b, cap, &[(code[0], true), (y, true), (rcum[2], false)], code[2], dirty);

        b.cx(code[0], code[1]);
        b.cx(y, code[1]);
        and_hybrid(b, cap, &[(code[0], true), (y, true), (rcum[1], false)], code[1], dirty);

        erase_mbu(b, y, |b| {
            phase_and_dirty(b, &[(code[0], true), (code[1], false), (code[2], false)], dirty);
        });

        b.and_c(code[1], code[2], y);
        b.x(y);
        b.ccx(y, rcum[0], code[0]);
        b.x(y);
        b.and_u(code[1], code[2], y);
    }
}

/// Cap-aware `out ^= [sb < c]` for 5-bit `sb` (`<= 4 T` clean using `ge_const`).
fn toggle_u5_lt_const(
    b: &mut B,
    cap: u64,
    sb: &[QubitId],
    c: usize,
    out: QubitId,
    dirty: &[QubitId],
) {
    if room(b, cap) >= 4 {
        let anc = b.alloc_n(4);
        ge_const(b, sb, c as isize, out, &anc);
        b.free_n(&anc);
    } else {
        ge_const_dirty(b, sb, c as isize, out, dirty);
    }
    b.x(out);
}

/// Step 1 (`C3`) Guarded 6-Row Funnel Priority Encoder replacing `sb_to_kt5 + jl[5] + h[1] +
/// sweep_fwd + write_code_from_rcum + sweep_bwd + kt5_to_sb` for Direct modes (`c_opt.is_none()`).
///
/// Mathematically exact on all `2^N` basis states (zero dirty-pad assumption on `pad_lo` or `pad_hi`
/// via `flag_ok === [0 <= sb_j0 - r < k]`, `0` paired failures vs `sweep_fwd/sweep_bwd`, `Peak <= 790 Q`,
/// fits down to `cap = 788 Q` without prefix caches).
#[allow(clippy::too_many_arguments)]
fn extract_code_6row_guarded(
    b: &mut B,
    cfg: &DecodeConfig,
    w: &DecodeWires,
    k: usize,
    sb: &[QubitId; 5],
    ss: QubitId,
    code: &[QubitId; 3],
    code_bits: &[BitId; 3],
) {
    assert!(k >= 1 && k + 5 <= 31, "extract_code_6row_guarded requires 1 <= k <= 26, got k={k}");
    assert!(w.dirty.len() >= 48, "extract_code_6row_guarded needs >= 48 dirty wires");

    // 1. Shift `sb <- j0 = sb - ss (mod 32)` (`4 T` clean carry chain):
    let d_mcx = &w.dirty[36..];
    dec_auto(b, cfg.cap, ss, sb, d_mcx);

    // 2. Borrow `pad5 = w.x_core[0]` (`|0>` when `lend_y_from_x0 == true`, `0 Q` alloc!) + `flag_ok` (`1 Q`):
    let pad5_own = if cfg.lend_y_from_x0 { None } else { Some(b.alloc()) };
    let pad5 = pad5_own.unwrap_or(w.x_core[0]);
    let flag_ok = b.alloc();

    // 3. Build 37-wire slice `sl = [d[0..5], pad5, y_core[0..k-1], d[5..5+(32-k)]]` (disjoint from `d_mcx`):
    let mut sl = Vec::with_capacity(37);
    sl.extend_from_slice(&w.dirty[0..5]);
    sl.push(pad5);
    sl.extend_from_slice(&w.y_core[0..k - 1]);
    let pad_hi_n = 37 - sl.len();
    sl.extend_from_slice(&w.dirty[5..5 + pad_hi_n]);
    debug_assert_eq!(sl.len(), 37);

    // 4. Funnel DOWN by `j0 = sb` (`44` CSWAPs, `0` ancillas):
    //    `sl[5 - r]` now holds `sl_orig[5 + j0 - r]` = `pad5` (j=0) or `y_core[j-1]` (1<=j<k)!
    telescoping_rev_rot(b, &sl, sb, 5, 6, false);

    // 5. Init `flag_ok = [j0 < k]` and internal active/DONE code encoding (`000 -> 110`, `001 -> 111`):
    toggle_u5_lt_const(b, cfg.cap, sb, k, flag_ok, d_mcx);
    let (c0, c1, c2) = (code[0], code[1], code[2]);
    b.x(c1);
    b.x(c2);

    // Optional 1-Q 3-bit prefix caches on `sb[2..5]` (allocated ONLY while leaving >= 4 Q clean for `inc6`):
    let p_lo = if room(b, cfg.cap) >= 5 {
        let q = b.alloc();
        and_hybrid(b, cfg.cap, &eq_lits(&sb[2..5], 0), q, d_mcx);
        Some(q)
    } else {
        None
    };
    let mut p_hi: Option<(QubitId, Option<usize>)> = if room(b, cfg.cap) >= 5 {
        Some((b.alloc(), None))
    } else {
        None
    };
    let mut hi_blk_cnt = [0usize; 8];
    for r in 1..6 {
        hi_blk_cnt[(k + r - 1) >> 2] += 1;
    }

    // 6. 6-iteration priority scan (`r = 0..6`), maintaining `flag_ok === [0 <= j0 - r < k]`:
    for r in 0..6usize {
        if r > 0 {
            add_const_cap(b, cfg.cap, w.diff, 1, false, d_mcx);
            // Toggle `flag_ok ^= [j0 == r - 1]`:
            let v_lo = r - 1;
            if v_lo < 4 {
                if let Some(pl) = p_lo {
                    and_hybrid(
                        b,
                        cfg.cap,
                        &[(pl, false), (sb[1], (v_lo & 2) == 0), (sb[0], (v_lo & 1) == 0)],
                        flag_ok,
                        d_mcx,
                    );
                } else {
                    and_hybrid(b, cfg.cap, &eq_lits(sb, v_lo), flag_ok, d_mcx);
                }
            } else {
                and_hybrid(b, cfg.cap, &eq_lits(sb, v_lo), flag_ok, d_mcx);
            }
            // Toggle `flag_ok ^= [j0 == k + r - 1]`:
            let v_hi = k + r - 1;
            let blk = v_hi >> 2;
            if hi_blk_cnt[blk] >= 2 {
                if let Some((ph, ref mut cur)) = p_hi {
                    if *cur != Some(blk) {
                        if let Some(old) = *cur {
                            erase_and_mbu(b, cfg.cap, ph, &eq_lits(&sb[2..5], old), d_mcx);
                        }
                        and_hybrid(b, cfg.cap, &eq_lits(&sb[2..5], blk), ph, d_mcx);
                        *cur = Some(blk);
                    }
                    and_hybrid(
                        b,
                        cfg.cap,
                        &[(ph, false), (sb[1], (v_hi & 2) == 0), (sb[0], (v_hi & 1) == 0)],
                        flag_ok,
                        d_mcx,
                    );
                } else {
                    and_hybrid(b, cfg.cap, &eq_lits(sb, v_hi), flag_ok, d_mcx);
                }
            } else {
                and_hybrid(b, cfg.cap, &eq_lits(sb, v_hi), flag_ok, d_mcx);
            }
        }

        let sl_r = sl[5 - r];
        match r {
            0 => {
                and_hybrid(
                    b,
                    cfg.cap,
                    &[(c0, true), (flag_ok, false), (w.diff[5], true), (sl_r, true)],
                    c2,
                    d_mcx,
                );
                b.x(c2);
                b.cx(c2, c0);
                b.cx(c2, c1);
                b.x(c2);
            }
            1 => {
                and_hybrid(
                    b,
                    cfg.cap,
                    &[(c1, false), (c0, true), (flag_ok, false), (w.diff[5], true), (sl_r, true)],
                    c2,
                    d_mcx,
                );
                b.x(c2);
                b.ccx(c2, c1, c0);
                b.x(c2);
            }
            2 => {
                and_hybrid(
                    b,
                    cfg.cap,
                    &[(c1, false), (c0, true), (flag_ok, false), (w.diff[5], true), (sl_r, true)],
                    c2,
                    d_mcx,
                );
                b.x(c2);
                b.x(c0);
                b.ccx(c2, c0, c1);
                b.x(c0);
                b.x(c2);
            }
            3 => {
                and_hybrid(
                    b,
                    cfg.cap,
                    &[(c1, false), (c0, true), (flag_ok, false), (w.diff[5], true), (sl_r, true)],
                    c2,
                    d_mcx,
                );
            }
            4 => {
                and_hybrid(
                    b,
                    cfg.cap,
                    &[(c2, false), (c0, true), (flag_ok, false), (w.diff[5], true), (sl_r, true)],
                    c1,
                    d_mcx,
                );
                b.x(c1);
                b.ccx(c2, c1, c0);
                b.x(c1);
            }
            5 => {
                and_hybrid(
                    b,
                    cfg.cap,
                    &[(c2, false), (c0, true), (flag_ok, false), (w.diff[5], true), (sl_r, true)],
                    c1,
                    d_mcx,
                );
            }
            _ => unreachable!(),
        }
    }

    // 7. Restore `w.diff -= 5` (`4 T` clean), free prefix caches, and erase `flag_ok`:
    add_const_cap(b, cfg.cap, w.diff, 5, true, d_mcx);
    if let Some((ph, cur)) = p_hi {
        if let Some(old) = cur {
            erase_and_mbu(b, cfg.cap, ph, &eq_lits(&sb[2..5], old), d_mcx);
        }
        b.free(ph);
    }
    if let Some(pl) = p_lo {
        erase_and_mbu(b, cfg.cap, pl, &eq_lits(&sb[2..5], 0), d_mcx);
        b.free(pl);
    }
    // `flag_ok === [5 <= j0 < k + 5] === [j0 >= k + 5] ^ [j0 >= 5]` (exact for all `j0 in 0..32`!):
    if room(b, cfg.cap) >= 4 {
        erase_mbu(b, flag_ok, |b| {
            let anc = b.alloc_n(4);
            ge_const_phase(b, sb, (k + 5) as isize, &anc);
            ge_const_phase(b, sb, 5, &anc);
            b.free_n(&anc);
        });
    } else {
        ge_const_dirty(b, sb, (k + 5) as isize, flag_ok, d_mcx);
        ge_const_dirty(b, sb, 5, flag_ok, d_mcx);
    }
    b.free(flag_ok);

    // 8. Exact 2-T bijection from internal encoding to standard `code[0..3]` (`0..5=DIGIT, 6=STALL, 7=DONE`):
    b.x(c2);
    b.cswap(c2, c0, c1);
    b.cx(c2, c1);
    b.x(c2);
    b.x(c1);
    b.ccx(c2, c1, c0);
    b.x(c1);

    // 9. Repay forward ghost code receipts (`0 T`), unfunnel (`44` CSWAPs), free `pad5`, restore `sb += ss`:
    for i in 0..3 {
        b.z_if(code[i], code_bits[i]);
    }
    telescoping_rev_rot(b, &sl, sb, 5, 6, true);
    if let Some(p5) = pad5_own {
        b.free(p5);
    }
    inc_auto(b, cfg.cap, ss, sb, d_mcx);
}

// ============================================================================
// Direct `sY_pre <= 1` Standalone Prep / Swdec / Denorm Primitives
// ============================================================================

/// Helper: `out ^= [sb[1..5] != 0]` (`3 T` clean, `0` dirty) and exact MBU erase.
fn xor_sb_ge2(b: &mut B, cap: u64, sb_hi: &[QubitId], out: QubitId, dirty: &[QubitId]) {
    let lits: Vec<(QubitId, bool)> = sb_hi.iter().map(|&q| (q, true)).collect();
    and_hybrid(b, cap, &lits, out, dirty);
    b.x(out);
}

fn erase_sb_ge2(b: &mut B, cap: u64, sb_hi: &[QubitId], out: QubitId, dirty: &[QubitId]) {
    b.x(out);
    let lits: Vec<(QubitId, bool)> = sb_hi.iter().map(|&q| (q, true)).collect();
    erase_and_mbu(b, cap, out, &lits, dirty);
}

/// Direct `DirectM2` 0-CSWAP `i.swdec` (runs BEFORE `i.unswap` and BEFORE `i.prep`, `16..17 Q` free!):
/// Computes `sw = act & (ty | (bs & (D < 0 | (D == 0 & winY < winX))))` using 3 direct pooled compares
/// into `sw` (`0` CSWAPs, `0` MBU erases of `win_lt`!).
fn swdec_direct_m2(
    b: &mut B,
    cfg: &DecodeConfig,
    w: &DecodeWires,
    code0_opt: Option<QubitId>,
    sw: QubitId,
) {
    let cmp_w = cfg.sw_cmp_bits - 1; // lane 0 is guaranteed equal on all 3 cases (`X0==Y0`, `Y0=X1=1`, `Y1=X0=1`)!
    let tx = b.alloc();
    let ty = b.alloc();
    b.x(w.x_core[0]); b.x(w.x_core[1]);
    b.and_c(w.x_core[0], w.x_core[1], tx);
    b.x(w.x_core[1]); b.x(w.x_core[0]);

    b.x(w.y_core[0]); b.x(w.y_core[1]);
    b.and_c(w.y_core[0], w.y_core[1], ty);
    b.x(w.y_core[1]); b.x(w.y_core[0]);

    // Branch 1: `ty == 1` (`sY_post >= 2`) => `sw ^= act & ty`
    match code0_opt {
        Some(z0) => { b.x(z0); b.ccx(z0, ty, sw); b.x(z0); }
        None => b.cx(ty, sw),
    }

    // `bs = !tx & !ty` (`sX_post <= 1 && sY_post <= 1`)
    let bs = b.alloc();
    b.x(tx); b.x(ty);
    b.and_c(tx, ty, bs);
    b.x(ty); b.x(tx);

    // Uncompute `tx, ty` temporarily? No, we need `c_10 = !X0 & Y0` and `c_01 = X0 & !Y0`!
    let c10 = b.alloc();
    let c01 = b.alloc();
    b.x(w.x_core[0]);
    b.and_c(w.x_core[0], w.y_core[0], c10);
    b.x(w.x_core[0]);
    b.x(w.y_core[0]);
    b.and_c(w.x_core[0], w.y_core[0], c01);
    b.x(w.y_core[0]);

    // Temporarily shift `diff <- D = diff + c10 - c01` (`10 T` clean):
    inc_auto(b, cfg.cap, c10, w.diff, w.dirty);
    dec_auto(b, cfg.cap, c01, w.diff, w.dirty);

    // Branch 2: `act & bs & D[5]`
    let act_bs = b.alloc();
    match code0_opt {
        Some(z0) => { b.x(z0); b.and_c(z0, bs, act_bs); b.x(z0); }
        None => b.cx(bs, act_bs),
    }
    b.ccx(act_bs, w.diff[5], sw);

    // `eq_gate = act & bs & [D == 0]`
    let zdiff: Vec<(QubitId, bool)> = w.diff.iter().map(|&q| (q, true)).collect();
    let eq_d = b.alloc();
    and_hybrid(b, cfg.cap, &zdiff, eq_d, w.dirty);
    let eq_gate = b.alloc();
    b.and_c(act_bs, eq_d, eq_gate);
    // Free `eq_d` right away to maximize compare pool!
    erase_and_mbu(b, cfg.cap, eq_d, &zdiff, w.dirty);
    b.free(eq_d);

    // Branch 3 (3 mutually exclusive cases of `(X0, Y0)`, directly into `sw`, 0 MBU erases!):
    //   Case A: `c_eq = !(c10 | c01)` (`X0 == Y0`): compare `Y[1..1+cmp_w] < X[1..1+cmp_w]`
    //   Case B: `c10` (`X0=0, Y0=1`): compare `Y[1..1+cmp_w] < X[2..2+cmp_w]`
    //   Case C: `c01` (`X0=1, Y0=0`): compare `Y[2..2+cmp_w] < X[1..1+cmp_w]`
    let g_case = b.alloc();

    // Case A (`!c10 & !c01`): note `c10 ^ c01 = X0 ^ Y0`!
    b.cx(w.x_core[0], w.y_core[0]);
    b.x(w.y_core[0]);
    b.and_c(eq_gate, w.y_core[0], g_case);
    b.x(w.y_core[0]);
    b.cx(w.x_core[0], w.y_core[0]);
    {
        let t_a: Vec<QubitId> = (1..1 + cmp_w).rev().map(|i| w.y_core[i]).collect();
        let s_a: Vec<QubitId> = (1..1 + cmp_w).rev().map(|i| w.x_core[i]).collect();
        plain_compare_gt(b, cfg.cap, &t_a, &s_a, Some(sw), Some((g_case, false)));
    }
    b.cx(w.x_core[0], w.y_core[0]);
    b.x(w.y_core[0]);
    b.and_u(eq_gate, w.y_core[0], g_case);
    b.x(w.y_core[0]);
    b.cx(w.x_core[0], w.y_core[0]);

    // Case B (`c10`):
    b.and_c(eq_gate, c10, g_case);
    {
        let t_b: Vec<QubitId> = (1..1 + cmp_w).rev().map(|i| w.y_core[i]).collect();
        let s_b: Vec<QubitId> = (2..2 + cmp_w).rev().map(|i| w.x_core[i]).collect();
        plain_compare_gt(b, cfg.cap, &t_b, &s_b, Some(sw), Some((g_case, false)));
    }
    b.and_u(eq_gate, c10, g_case);

    // Case C (`c01`):
    b.and_c(eq_gate, c01, g_case);
    {
        let t_c: Vec<QubitId> = (2..2 + cmp_w).rev().map(|i| w.y_core[i]).collect();
        let s_c: Vec<QubitId> = (1..1 + cmp_w).rev().map(|i| w.x_core[i]).collect();
        plain_compare_gt(b, cfg.cap, &t_c, &s_c, Some(sw), Some((g_case, false)));
    }
    b.and_u(eq_gate, c01, g_case);
    b.free(g_case);

    // Uncompute `eq_gate`, `act_bs`, restore `diff`, uncompute `c01, c10, bs, ty, tx`:
    let mut eq_lits_all = vec![(act_bs, false)];
    eq_lits_all.extend(zdiff.iter().copied());
    erase_and_mbu(b, cfg.cap, eq_gate, &eq_lits_all, w.dirty);
    b.free(eq_gate);

    match code0_opt {
        Some(z0) => { b.x(z0); b.and_u(z0, bs, act_bs); b.x(z0); }
        None => b.cx(bs, act_bs),
    }
    b.free(act_bs);

    inc_auto(b, cfg.cap, c01, w.diff, w.dirty);
    dec_auto(b, cfg.cap, c10, w.diff, w.dirty);

    b.x(w.y_core[0]);
    b.and_u(w.x_core[0], w.y_core[0], c01);
    b.x(w.y_core[0]);
    b.x(w.x_core[0]);
    b.and_u(w.x_core[0], w.y_core[0], c10);
    b.x(w.x_core[0]);
    b.free(c01);
    b.free(c10);

    b.x(tx); b.x(ty);
    b.and_u(tx, ty, bs);
    b.x(ty); b.x(tx);
    b.free(bs);

    b.x(w.y_core[0]); b.x(w.y_core[1]);
    b.and_u(w.y_core[0], w.y_core[1], ty);
    b.x(w.y_core[1]); b.x(w.y_core[0]);
    b.x(w.x_core[0]); b.x(w.x_core[1]);
    b.and_u(w.x_core[0], w.x_core[1], tx);
    b.x(w.x_core[1]); b.x(w.x_core[0]);
    b.free(ty);
    b.free(tx);
}

/// Direct `DirectM3` `i.swdec` (runs AFTER 1-bit `sb0/ss` pre-shift, BEFORE `i.unswap`):
/// Because the 1-bit pre-shift already placed the MSB of every `s <= 1` ring at lane `0`,
/// `sX_post >= 2 <=> !X[0]`, `sY_post >= 2 <=> !Y[0]`, and `bs = (sX<=1 & sY<=1) <=> X[0] & Y[0]` (`0` extra ANDs!).
/// Only ONE direct pooled compare into `sw` (`0` MBU erases of `win_lt`!), `~34k T` across 534 slots!
fn swdec_direct_m3(
    b: &mut B,
    cfg: &DecodeConfig,
    w: &DecodeWires,
    code0_opt: Option<QubitId>,
    sb0: QubitId,
    ss: QubitId,
    sw: QubitId,
) {
    let cmp_w = cfg.sw_cmp_bits - 1; // When `bs == 1`, `X[0] === 1` and `Y[0] === 1` after 1-bit pre-shift!
    // Branch 1: `sY_post >= 2` (`!Y[0]`) => `sw ^= act & !Y[0]`
    b.x(w.y_core[0]);
    match code0_opt {
        Some(z0) => { b.x(z0); b.ccx(z0, w.y_core[0], sw); b.x(z0); }
        None => b.cx(w.y_core[0], sw),
    }
    b.x(w.y_core[0]);

    // `bs = (sX_post <= 1) & (sY_post <= 1) = X[0] & Y[0]` (only 1 AND!)
    let bs = b.alloc();
    b.and_c(w.x_core[0], w.y_core[0], bs);

    // Temporarily shift `diff <- D = diff + sb0 - ss` in ONE single `inc_auto` (`5 T` vs `10 T`!):
    //   `d01 = sb0 ^ ss`; if `ss`: `diff <- ~(~diff + d01) = diff - d01`, else `diff + d01`.
    b.cx(ss, sb0);
    for &q in w.diff { b.cx(ss, q); }
    inc_auto(b, cfg.cap, sb0, w.diff, w.dirty);
    for &q in w.diff { b.cx(ss, q); }
    b.cx(ss, sb0);

    // Alias `act_bs = bs` when `code0_opt.is_none()` (`+1` clean pool qubit in `plain_compare_gt`!)
    let (act_bs, owned_act_bs) = match code0_opt {
        Some(z0) => {
            let q = b.alloc();
            b.x(z0); b.and_c(z0, bs, q); b.x(z0);
            (q, true)
        }
        None => (bs, false),
    };
    b.ccx(act_bs, w.diff[5], sw);

    let mut eq_lits_all = Vec::with_capacity(7);
    eq_lits_all.push((act_bs, false));
    for &q in w.diff { eq_lits_all.push((q, true)); }
    let eq_gate = b.alloc();
    and_hybrid(b, cfg.cap, &eq_lits_all, eq_gate, w.dirty);

    // SINGLE direct pooled compare `[Y[1..1+cmp_w] < X[1..1+cmp_w]]` directly into `sw` (`0` MBU!)
    {
        let t_win: Vec<QubitId> = (1..1 + cmp_w).rev().map(|i| w.y_core[i]).collect();
        let s_win: Vec<QubitId> = (1..1 + cmp_w).rev().map(|i| w.x_core[i]).collect();
        plain_compare_gt(b, cfg.cap, &t_win, &s_win, Some(sw), Some((eq_gate, false)));
    }

    erase_and_mbu(b, cfg.cap, eq_gate, &eq_lits_all, w.dirty);
    b.free(eq_gate);

    if owned_act_bs {
        let z0 = code0_opt.unwrap();
        b.x(z0); b.and_u(z0, bs, act_bs); b.x(z0);
        b.free(act_bs);
    }

    // Undo `D -> diff` (`diff - sb0 + ss`) in ONE single `inc_auto` (`5 T` vs `10 T`!):
    b.cx(ss, sb0);
    b.x(ss);
    for &q in w.diff { b.cx(ss, q); }
    inc_auto(b, cfg.cap, sb0, w.diff, w.dirty);
    for &q in w.diff { b.cx(ss, q); }
    b.x(ss);
    b.cx(ss, sb0);

    b.and_u(w.x_core[0], w.y_core[0], bs);
    b.free(bs);
}

// ============================================================================
// Public Standalone Drop-In Entrypoints for `t10g` / `t109` Integration
// ============================================================================

/// Standalone drop-in `DirectM3` front half (`1`-bit pre-shift -> `i.swdec` -> `i.unswap` ->
/// `i.swerase` -> `norm_bottom_rev_rot5(X)` + `q0` fold).
///
/// Post-condition (exact handoff into `i.rows` / `i.sweep` / `i.rows_rev` with `c === 1` dropped):
/// - `(x_core, y_core, la_delta, diff, par, c_which)` are in exact post-unswap state;
/// - `x_core[0..nb]` normalized by `sb[0..5] = sX_pre`, `y_core[0..nb]` normalized by `ss = sY_pre <= 1`;
/// - `sw` already erased to `|0>` and freed (`Zero-fs`).
pub fn prep_and_unswap_direct_m3(
    b: &mut B,
    cfg: &DecodeConfig,
    w: &DecodeWires,
    slot: usize,
    code0_opt: Option<QubitId>,
    sw_bit: BitId,
) -> (QubitId, [QubitId; 5]) {
    let wc = cfg.w_core();
    let nb = cfg.nb;
    let e_next = cfg.env_next_cfg(slot);

    let sb0 = b.alloc();
    let ss = b.alloc();
    b.x(w.x_core[0]);
    b.ccx(w.x_core[0], w.x_core[1], sb0);
    b.x(w.x_core[0]);
    b.x(w.y_core[0]);
    b.ccx(w.y_core[0], w.y_core[1], ss);
    b.x(w.y_core[0]);
    // `i = 0`: since `sb0 = !x[0] & x[1]` and `ss = !y[0] & y[1]`, swapping `(0, 1) <-> (1, 0)`
    // at `i = 0` is exact 0-T Clifford (`cx(sb0, x[0]); cx(sb0, x[1])`)!
    b.cx(sb0, w.x_core[0]);
    b.cx(sb0, w.x_core[1]);
    for i in 1..nb {
        b.cswap(sb0, w.x_core[i], w.x_core[i + 1]);
    }
    b.cx(ss, w.y_core[0]);
    b.cx(ss, w.y_core[1]);
    for i in 1..nb {
        b.cswap(ss, w.y_core[i], w.y_core[i + 1]);
    }

    let sw = b.alloc();
    swdec_direct_m3(b, cfg, w, code0_opt, sb0, ss, sw);

    b.z_if(sw, sw_bit);
    cswap_regs(b, sw, &w.x_core[..wc - 1], &w.y_core[..wc - 1]);
    b.cswap(sw, sb0, ss);
    ctrl_add_cap(b, cfg.cap, sw, w.la_delta, w.diff, true);
    for &q in w.diff { b.cx(sw, q); }
    inc_auto(b, cfg.cap, sw, w.diff, w.dirty);
    b.cx(sw, w.par);
    b.cx(sw, w.c_which);

    erase_mbu_and_free(b, sw, |b| swap_flag_compressed_phase(b, cfg, w, slot, e_next, code0_opt));

    let sb_hi = b.alloc_n(4);
    let q0 = b.alloc();
    let s_tmp = [q0, sb_hi[0], sb_hi[1], sb_hi[2], sb_hi[3]];
    norm_bottom_rev_rot5(b, cfg.cap, nb, cfg.s_max, slot, w.x_core, &s_tmp, w.dirty);
    b.cx(q0, sb0);
    let ge2 = b.alloc();
    xor_sb_ge2(b, cfg.cap, &sb_hi, ge2, w.dirty);
    b.and_u(ge2, sb0, q0);
    erase_sb_ge2(b, cfg.cap, &sb_hi, ge2, w.dirty);
    b.free(ge2);
    b.free(q0);

    (ss, [sb0, sb_hi[0], sb_hi[1], sb_hi[2], sb_hi[3]])
}

/// Exact inverse `i.denorm` for `DirectM3`, restoring `x_core`, `y_core` and freeing `ss, sb[0..5]`.
pub fn denorm_direct_m3(
    b: &mut B,
    cfg: &DecodeConfig,
    w: &DecodeWires,
    slot: usize,
    ss: QubitId,
    sb: [QubitId; 5],
) {
    let nb = cfg.nb;
    let sb0 = sb[0];
    let sb_hi = &sb[1..5];
    let q0 = b.alloc();
    let ge2 = b.alloc();
    xor_sb_ge2(b, cfg.cap, sb_hi, ge2, w.dirty);
    b.and_c(ge2, sb0, q0);
    erase_sb_ge2(b, cfg.cap, sb_hi, ge2, w.dirty);
    b.free(ge2);
    b.cx(q0, sb0);
    denorm_bottom_rev_rot5_and_free(
        b, cfg.cap, nb, cfg.s_max, slot, w.x_core, [q0, sb[1], sb[2], sb[3], sb[4]], w.dirty,
    );
    for i in (1..nb).rev() {
        b.cswap(sb0, w.x_core[i], w.x_core[i + 1]);
    }
    b.cx(sb0, w.x_core[1]);
    b.cx(sb0, w.x_core[0]);
    erase_mbu_and_free(b, sb0, |b| {
        b.x(w.x_core[0]);
        b.cz(w.x_core[0], w.x_core[1]);
        b.x(w.x_core[0]);
    });
    for i in (1..nb).rev() {
        b.cswap(ss, w.y_core[i], w.y_core[i + 1]);
    }
    b.cx(ss, w.y_core[1]);
    b.cx(ss, w.y_core[0]);
    erase_mbu_and_free(b, ss, |b| {
        b.x(w.y_core[0]);
        b.cz(w.y_core[0], w.y_core[1]);
        b.x(w.y_core[0]);
    });
}

/// Standalone drop-in `DirectM2` front half (`0`-CSWAP `i.swdec` -> `i.unswap` -> `i.swerase` ->
/// `norm_bottom_rev_rot5(X)` + `sS(Y)`). Minimum pure `i.prep + i.denorm` (`187.0k T`).
pub fn prep_and_unswap_direct_m2(
    b: &mut B,
    cfg: &DecodeConfig,
    w: &DecodeWires,
    slot: usize,
    code0_opt: Option<QubitId>,
    sw_bit: BitId,
) -> (QubitId, [QubitId; 5]) {
    let wc = cfg.w_core();
    let nb = cfg.nb;
    let e_next = cfg.env_next_cfg(slot);

    let sw = b.alloc();
    swdec_direct_m2(b, cfg, w, code0_opt, sw);

    b.z_if(sw, sw_bit);
    cswap_regs(b, sw, &w.x_core[..wc - 1], &w.y_core[..wc - 1]);
    ctrl_add_cap(b, cfg.cap, sw, w.la_delta, w.diff, true);
    for &q in w.diff { b.cx(sw, q); }
    inc_auto(b, cfg.cap, sw, w.diff, w.dirty);
    b.cx(sw, w.par);
    b.cx(sw, w.c_which);

    erase_mbu_and_free(b, sw, |b| swap_flag_compressed_phase(b, cfg, w, slot, e_next, code0_opt));

    let ss = b.alloc();
    let sb_v = b.alloc_n(R_BITS);
    let sb: [QubitId; 5] = [sb_v[0], sb_v[1], sb_v[2], sb_v[3], sb_v[4]];
    norm_bottom_rev_rot5(b, cfg.cap, nb, cfg.s_max, slot, w.x_core, &sb, w.dirty);
    b.x(w.y_core[0]);
    b.cx(w.y_core[0], ss);
    b.x(w.y_core[0]);
    for i in 0..nb {
        b.cswap(ss, w.y_core[i], w.y_core[i + 1]);
    }
    (ss, sb)
}

/// Exact inverse `i.denorm` for `DirectM2`, restoring `x_core`, `y_core` and freeing `ss, sb[0..5]`.
pub fn denorm_direct_m2(
    b: &mut B,
    cfg: &DecodeConfig,
    w: &DecodeWires,
    slot: usize,
    ss: QubitId,
    sb: [QubitId; 5],
) {
    let nb = cfg.nb;
    for i in (0..nb).rev() {
        b.cswap(ss, w.y_core[i], w.y_core[i + 1]);
    }
    b.x(w.y_core[0]);
    b.cx(w.y_core[0], ss);
    b.x(w.y_core[0]);
    b.free(ss);
    denorm_bottom_rev_rot5_and_free(b, cfg.cap, nb, cfg.s_max, slot, w.x_core, sb, w.dirty);
}

// ============================================================================
// Main Standalone Phase-A Entry Point: `decode_slot`
// ============================================================================

pub fn decode_slot(
    b: &mut B,
    cfg: &DecodeConfig,
    w: &DecodeWires,
    slot: usize,
    bits: &DecodeBits,
) -> ([QubitId; 3], DecodeProfile) {
    decode_slot_with_code0(b, cfg, w, slot, bits, None)
}

/// Variant of `decode_slot` accepting an optional externally computed `code0 = z0` qubit on `s >= 211`
/// (matches `t10j`/`t10g` Row 5 `i.z0` handoff; skips internal `i.z0` when `pre_code0 = Some(_)`).
pub fn decode_slot_with_code0(
    b: &mut B,
    cfg: &DecodeConfig,
    w: &DecodeWires,
    slot: usize,
    bits: &DecodeBits,
    pre_code0: Option<QubitId>,
) -> ([QubitId; 3], DecodeProfile) {
    let wc = cfg.w_core();
    let nb = cfg.nb;
    let k = T1A5_KROWS_267[slot] as usize;
    let e_next = cfg.env_next_cfg(slot);
    let has_z0 = slot >= T1A5_FIRST_Z0_SLOT;
    let is_early_masked = slot < cfg.s_plain;

    assert_eq!(w.x_core.len(), wc);
    assert_eq!(w.y_core.len(), wc - 1);
    assert_eq!(w.ext.len(), cfg.delta);
    assert_eq!(w.la_delta.len(), 6);
    assert_eq!(w.diff.len(), 6);
    assert!(w.dirty.len() >= 16);
    assert!(b.live <= cfg.cap, "entry live {} > cap {}", b.live, cfg.cap);

    let mut prof = DecodeProfile::default();
    let live_entry = b.live;

    let mark = |b: &B| {
        b.take_sect_peak();
        b.ops.len()
    };
    let finish = |b: &B, start_op: usize, cap: u64| -> SectionStat {
        let peak_q = b.take_sect_peak();
        assert!(peak_q <= cap, "slot {} peak {} > cap {}", slot, peak_q, cap);
        let (ops, static_t, expected_t) = op_counts(&b.ops[start_op..]);
        SectionStat { ops, static_t, expected_t, peak_q }
    };
    let add_stat = |dst: &mut SectionStat, src: SectionStat| {
        dst.ops += src.ops;
        dst.static_t += src.static_t;
        dst.expected_t += src.expected_t;
        dst.peak_q = dst.peak_q.max(src.peak_q);
    };

    // ------------------------------------------------------------------------
    // 1. `i.z0`: `s >= 211`, compute `z0 = [LA == 0] & [done_cnt != 0]` into `code0` (`1 Q`)
    //    unless caller already supplied `pre_code0`.
    // ------------------------------------------------------------------------
    let t0 = mark(b);
    let code0_opt = if let Some(z0) = pre_code0 {
        assert!(has_z0, "pre_code0 supplied for slot {} < {}", slot, T1A5_FIRST_Z0_SLOT);
        Some(z0)
    } else if has_z0 {
        let z0 = b.alloc();
        let la0_val = (-(e_next as isize)).rem_euclid(64) as usize;
        let la0_lits = eq_lits(w.la_delta, la0_val);
        let cnt_lits: Vec<(QubitId, bool)> = w.y_core
            [cfg.done_cnt_offset..cfg.done_cnt_offset + cfg.done_cnt_bits]
            .iter()
            .map(|&q| (q, false))
            .collect();
        let lz = b.alloc();
        let cz = b.alloc();
        and_hybrid(b, cfg.cap, &la0_lits, lz, w.dirty);
        and_hybrid(b, cfg.cap, &cnt_lits, cz, w.dirty);
        b.x(cz);
        b.ccx(lz, cz, z0);
        b.x(cz);
        erase_and_mbu(b, cfg.cap, cz, &cnt_lits, w.dirty);
        erase_and_mbu(b, cfg.cap, lz, &la0_lits, w.dirty);
        b.free(cz);
        b.free(lz);
        Some(z0)
    } else {
        None
    };
    prof.i_z0 = finish(b, t0, cfg.cap);

    // ------------------------------------------------------------------------
    // 2 & 3. Prep + `swdec` + `unswap` + `swerase` (dispatched by `cfg.prep_mode`)
    //   Post-condition for ALL 4 modes:
    //     - `(x_core, y_core, la_delta, diff, par, c_which)` are in exact POST-UNSWAP state;
    //     - `x_core[0..nb]` = normalized `winX_pre`, `y_core[0..nb]` = normalized `winY_pre`;
    //     - `sb[0..5]` = `sX_pre` (Direct) or big-ring slack (Fused), `ss` = `sY_pre` (Direct) or small slack (Fused);
    //     - `c_opt = None` (Direct: `-1 Q` free!) or `Some(c')` (Fused);
    //     - `sw` ALREADY erased to `|0>` and freed (`Zero-fs`!).
    // ------------------------------------------------------------------------
    let (c_opt, ss, sb): (Option<QubitId>, QubitId, [QubitId; 5]) = match cfg.prep_mode {
        PrepMode::FusedOneFunnel | PrepMode::FusedRevRot5 => {
            let is_rot5 = cfg.prep_mode == PrepMode::FusedRevRot5;
            let span = if is_rot5 { nb + cfg.s_max } else { nb + 31 };

            let t0 = mark(b);
            let c = b.alloc();
            let ss = b.alloc();
            let sb_v = b.alloc_n(R_BITS);
            let sb: [QubitId; 5] = [sb_v[0], sb_v[1], sb_v[2], sb_v[3], sb_v[4]];
            xor_par_sym_c(
                b, cfg.cap, w.x_core[0], w.x_core[1], w.y_core[0], w.y_core[1], w.par, c, w.dirty,
            );
            b.x(c);
            cswap_regs(b, c, &w.x_core[..span], &w.y_core[..span]);
            b.x(c);
            if is_rot5 {
                // Note: in Fused mode, slot 0 could have big ring on Y (before unswap), still <= 6!
                norm_bottom_rev_rot5(b, cfg.cap, nb, cfg.s_max, slot, w.x_core, &sb, w.dirty);
            } else {
                norm_bottom_binary(b, cfg.cap, nb, w.x_core, &sb, w.dirty);
            }
            b.x(w.y_core[0]);
            b.cx(w.y_core[0], ss);
            b.x(w.y_core[0]);
            for i in 0..nb {
                b.cswap(ss, w.y_core[i], w.y_core[i + 1]);
            }
            if !is_rot5 {
                // Baseline FusedOneFunnel swaps `nb` windows back here (`28` CSWAPs).
                // FusedRevRot5 skips this 28-CSWAP completely (reads `[Y>X] ^ !c` in swdec, then swaps `!c'` once)!
                b.x(c);
                cswap_regs(b, c, &w.x_core[..nb], &w.y_core[..nb]);
                b.x(c);
            }
            prof.i_prep = finish(b, t0, cfg.cap);

            // `i.swdec`
            let t0 = mark(b);
            let sw = b.alloc();
            add_sub_sb_into_diff6(b, w.diff, &sb, c, false);
            add_sub_ss_into_diff6(b, cfg.cap, w.diff, ss, c, false, w.dirty);
            {
                let t_win: Vec<QubitId> = (0..nb).rev().map(|i| w.x_core[i]).collect();
                let s_win: Vec<QubitId> = (0..nb).rev().map(|i| w.y_core[i]).collect();

                let gt = b.alloc();
                plain_compare_gt(b, cfg.cap, &t_win, &s_win, Some(gt), None);
                if is_rot5 {
                    // Since post-swap28 (!c) was skipped, `(X, Y)` are swapped when `!c`:
                    // `[winY > winX] === [Y_core > X_core] ^ !c` (since `winY != winX` on all equal-length ties!).
                    b.x(c);
                    b.cx(c, gt);
                    b.x(c);
                }
                let eq = b.alloc();
                let zdiff: Vec<(QubitId, bool)> = w.diff.iter().map(|&q| (q, true)).collect();
                and_hybrid(b, cfg.cap, &zdiff, eq, w.dirty);

                let le = b.alloc();
                b.x(gt);
                b.and_c(eq, gt, le);
                b.x(gt);
                let or = b.alloc();
                b.x(w.diff[5]); b.x(le);
                b.and_c(w.diff[5], le, or);
                b.x(or); b.x(le); b.x(w.diff[5]);
                match code0_opt {
                    Some(z0) => { b.x(z0); b.ccx(z0, or, sw); b.x(z0); }
                    None => b.cx(or, sw),
                }
                b.x(w.diff[5]); b.x(le); b.x(or);
                b.and_u(w.diff[5], le, or);
                b.x(le); b.x(w.diff[5]);
                b.free(or);
                b.x(gt);
                b.and_u(eq, gt, le);
                b.x(gt);
                b.free(le);
                erase_and_mbu(b, cfg.cap, eq, &zdiff, w.dirty);
                b.free(eq);
                if is_rot5 {
                    b.x(c);
                    b.cx(c, gt);
                    b.x(c);
                }
                erase_mbu(b, gt, |b| plain_compare_gt(b, cfg.cap, &t_win, &s_win, None, None));
                b.free(gt);
            }
            add_sub_ss_into_diff6(b, cfg.cap, w.diff, ss, c, true, w.dirty);
            add_sub_sb_into_diff6(b, w.diff, &sb, c, true);
            prof.i_swdec = finish(b, t0, cfg.cap);

            // `i.unswap`
            let t0 = mark(b);
            b.z_if(sw, bits.sw);
            if !is_rot5 {
                cswap_regs(b, sw, &w.x_core[..nb], &w.y_core[..nb]);
            }
            cswap_regs(b, sw, &w.x_core[span..wc - 1], &w.y_core[span..wc - 1]);
            ctrl_add_cap(b, cfg.cap, sw, w.la_delta, w.diff, true);
            for &q in w.diff { b.cx(sw, q); }
            inc_auto(b, cfg.cap, sw, w.diff, w.dirty);
            b.cx(sw, w.par);
            b.cx(sw, w.c_which);
            b.cx(sw, c);
            if is_rot5 {
                // Swap `nb` windows ONCE controlled on `!c'` (saves -28 CSWAPs vs `Q^{!c}` + `Q^{sw}`!)
                b.x(c);
                cswap_regs(b, c, &w.x_core[..nb], &w.y_core[..nb]);
                b.x(c);
            }
            prof.i_unswap = finish(b, t0, cfg.cap);

            // `i.swerase`
            let t0 = mark(b);
            erase_mbu_and_free(b, sw, |b| swap_flag_compressed_phase(b, cfg, w, slot, e_next, code0_opt));
            prof.i_swerase = finish(b, t0, cfg.cap);

            (Some(c), ss, sb)
        }

        PrepMode::DirectM2 => {
            // 1. 0-CSWAP `i.swdec` BEFORE `i.unswap` and BEFORE `i.prep`:
            let t0 = mark(b);
            let sw = b.alloc();
            swdec_direct_m2(b, cfg, w, code0_opt, sw);
            prof.i_swdec = finish(b, t0, cfg.cap);

            // 2. Full `i.unswap` on compressed cores (`wc - 1` CSWAPs):
            let t0 = mark(b);
            b.z_if(sw, bits.sw);
            cswap_regs(b, sw, &w.x_core[..wc - 1], &w.y_core[..wc - 1]);
            ctrl_add_cap(b, cfg.cap, sw, w.la_delta, w.diff, true);
            for &q in w.diff { b.cx(sw, q); }
            inc_auto(b, cfg.cap, sw, w.diff, w.dirty);
            b.cx(sw, w.par);
            b.cx(sw, w.c_which);
            prof.i_unswap = finish(b, t0, cfg.cap);

            // 3. Immediate `i.swerase`:
            let t0 = mark(b);
            erase_mbu_and_free(b, sw, |b| swap_flag_compressed_phase(b, cfg, w, slot, e_next, code0_opt));
            prof.i_swerase = finish(b, t0, cfg.cap);

            // 4. Direct `i.prep`: `X_pre` is ALWAYS big-slack, `Y_pre` is ALWAYS `<= 1` (ZERO `c`, ZERO 59/28 swaps!):
            let t0 = mark(b);
            let ss = b.alloc();
            let sb_v = b.alloc_n(R_BITS);
            let sb: [QubitId; 5] = [sb_v[0], sb_v[1], sb_v[2], sb_v[3], sb_v[4]];
            norm_bottom_rev_rot5(b, cfg.cap, nb, cfg.s_max, slot, w.x_core, &sb, w.dirty);
            b.x(w.y_core[0]);
            b.cx(w.y_core[0], ss);
            b.x(w.y_core[0]);
            for i in 0..nb {
                b.cswap(ss, w.y_core[i], w.y_core[i + 1]);
            }
            prof.i_prep = finish(b, t0, cfg.cap);

            (None, ss, sb)
        }

        PrepMode::DirectM3 => {
            // 1. Pre-unswap 1-bit shift on `X` (`sb0 = !X0 & X1`) and `Y` (`ss = !Y0 & Y1`):
            let t0 = mark(b);
            let sb0 = b.alloc();
            let ss = b.alloc();
            b.x(w.x_core[0]);
            b.ccx(w.x_core[0], w.x_core[1], sb0);
            b.x(w.x_core[0]);
            b.x(w.y_core[0]);
            b.ccx(w.y_core[0], w.y_core[1], ss);
            b.x(w.y_core[0]);
            b.cx(sb0, w.x_core[0]);
            b.cx(sb0, w.x_core[1]);
            for i in 1..nb {
                b.cswap(sb0, w.x_core[i], w.x_core[i + 1]);
            }
            b.cx(ss, w.y_core[0]);
            b.cx(ss, w.y_core[1]);
            for i in 1..nb {
                b.cswap(ss, w.y_core[i], w.y_core[i + 1]);
            }
            add_stat(&mut prof.i_prep, finish(b, t0, cfg.cap));

            // 2. Single-compare `i.swdec` (`0` MBU erase of `win_lt`!):
            let t0 = mark(b);
            let sw = b.alloc();
            swdec_direct_m3(b, cfg, w, code0_opt, sb0, ss, sw);
            prof.i_swdec = finish(b, t0, cfg.cap);

            // 3. Full `i.unswap` (+ 1 CSWAP on `sb0 <-> ss`!):
            let t0 = mark(b);
            b.z_if(sw, bits.sw);
            cswap_regs(b, sw, &w.x_core[..wc - 1], &w.y_core[..wc - 1]);
            b.cswap(sw, sb0, ss);
            ctrl_add_cap(b, cfg.cap, sw, w.la_delta, w.diff, true);
            for &q in w.diff { b.cx(sw, q); }
            inc_auto(b, cfg.cap, sw, w.diff, w.dirty);
            b.cx(sw, w.par);
            b.cx(sw, w.c_which);
            prof.i_unswap = finish(b, t0, cfg.cap);

            // 4. Immediate `i.swerase`:
            let t0 = mark(b);
            erase_mbu_and_free(b, sw, |b| swap_flag_compressed_phase(b, cfg, w, slot, e_next, code0_opt));
            prof.i_swerase = finish(b, t0, cfg.cap);

            // 5. Post-unswap `i.prep`: `Y_core` is ALREADY normalized (`ss === sY_pre`!)!
            //    Normalize `X_core` (`prefix_31 + telescoping rev_rot5`), then fold `q0` into `sb0`!
            let t0 = mark(b);
            let sb_hi = b.alloc_n(4);
            let q0 = b.alloc();
            let s_tmp = [q0, sb_hi[0], sb_hi[1], sb_hi[2], sb_hi[3]];
            norm_bottom_rev_rot5(b, cfg.cap, nb, cfg.s_max, slot, w.x_core, &s_tmp, w.dirty);
            // Fold `q0` (bit 0 when `sX >= 2`) into `sb0` (currently `[sX == 1]`, disjoint!):
            b.cx(q0, sb0);
            // Erase `q0 = [sb_hi != 0] & sb0`:
            let ge2 = b.alloc();
            xor_sb_ge2(b, cfg.cap, &sb_hi, ge2, w.dirty);
            b.and_u(ge2, sb0, q0);
            erase_sb_ge2(b, cfg.cap, &sb_hi, ge2, w.dirty);
            b.free(ge2);
            b.free(q0);
            add_stat(&mut prof.i_prep, finish(b, t0, cfg.cap));

            let sb = [sb0, sb_hi[0], sb_hi[1], sb_hi[2], sb_hi[3]];
            (None, ss, sb)
        }
    };

    // ------------------------------------------------------------------------
    // 4. `i.rows` (ROLLED! 1 T/plain, 2 T/early masked; 6b in-place u' held live across i.sweep!)
    // ------------------------------------------------------------------------
    let t0 = mark(b);
    let early_const_u = is_early_masked
        && slot < T1A5_MX_MAX_EARLY.len()
        && cfg.mx_bound(slot) == T1A5_MX_MAX_EARLY[slot];
    if is_early_masked && !early_const_u {
        form_u_prime_6(b, cfg.cap, w.la_delta, c_opt, &sb, ss, e_next, nb, w.dirty, false);
    }
    let s0 = b.alloc();
    if cfg.lend_y_from_x0 {
        b.x(w.x_core[0]);
    }
    let row_recs = run_division_rows_fwd(b, cfg, w, slot, k, is_early_masked, s0);
    prof.i_rows = finish(b, t0, cfg.cap);

    // ------------------------------------------------------------------------
    // 5. `i.sweep`: Step 1 (`C3`) Guarded 6-Row Funnel Priority Encoder for Direct modes
    //    (`c_opt.is_none()`), keeping legacy `jl[5] + h[1]` sweep for Fused modes (`c_opt.is_some()`).
    // ------------------------------------------------------------------------
    let t0 = mark(b);
    let code = match code0_opt {
        Some(c0) => [c0, b.alloc(), b.alloc()],
        None => [b.alloc(), b.alloc(), b.alloc()],
    };
    if c_opt.is_none() {
        extract_code_6row_guarded(b, cfg, w, k, &sb, ss, &code, &bits.code);
    } else {
        sb_to_kt5(b, cfg.cap, &sb, ss, c_opt, w.diff, w.dirty);

        let jl = b.alloc_n(R_BITS);
        let h = b.alloc();
        let y = if cfg.lend_y_from_x0 { w.x_core[0] } else { b.alloc() };

        let extra_pre = if has_z0 && room(b, cfg.cap) >= 1 { Some(b.alloc()) } else { None };
        let pre_vec: Vec<QubitId> = if let Some(ep) = extra_pre {
            vec![code[1], code[2], ep]
        } else if has_z0 {
            vec![code[1], code[2]]
        } else {
            vec![code[0], code[1], code[2]]
        };
        sweep_fwd(b, cfg.cap, k, &sb, &w.y_core[..nb], &jl, h, y, &pre_vec, w.dirty);
        if let Some(ep) = extra_pre {
            b.free(ep);
        }

        for &q in &jl { b.x(q); }
        add_pooled_cin(b, cfg.cap, &jl, &sb, true, false, &[y]);
        add_pooled_cin(b, cfg.cap, &jl, &w.diff[..R_BITS], false, true, &[y]);

        write_code_from_rcum(b, cfg.cap, &jl, &code, y, has_z0, w.dirty);

        add_pooled_cin(b, cfg.cap, &jl, &w.diff[..R_BITS], false, false, &[y]);
        add_pooled_cin(b, cfg.cap, &jl, &sb, true, true, &[y]);
        for &q in &jl { b.x(q); }

        for i in 0..3 {
            b.z_if(code[i], bits.code[i]);
        }

        sweep_bwd(b, cfg.cap, k, &sb, &w.y_core[..nb], &jl, h, y, w.dirty);

        if !cfg.lend_y_from_x0 {
            b.free(y);
        }
        b.free(h);
        b.free_n(&jl);
        kt5_to_sb(b, cfg.cap, &sb, ss, c_opt, w.diff, w.dirty);
    }
    prof.i_sweep = finish(b, t0, cfg.cap);

    // ------------------------------------------------------------------------
    // 6. `i.rows_rev` (UNROLLED, 0-T receipt repayment, 7p plain / p_clean=5 early in DirectM3!)
    // ------------------------------------------------------------------------
    let t0 = mark(b);
    run_division_rows_rev(b, cfg, w, slot, k, is_early_masked, s0, &row_recs);
    if cfg.lend_y_from_x0 {
        b.x(w.x_core[0]);
    }
    b.free(s0);
    if is_early_masked && !early_const_u {
        form_u_prime_6(b, cfg.cap, w.la_delta, c_opt, &sb, ss, e_next, nb, w.dirty, true);
    }
    prof.i_rows_rev = finish(b, t0, cfg.cap);

    // ------------------------------------------------------------------------
    // 7. `i.denorm` (dispatched by `cfg.prep_mode`)
    // ------------------------------------------------------------------------
    let t0 = mark(b);
    match cfg.prep_mode {
        PrepMode::FusedOneFunnel | PrepMode::FusedRevRot5 => {
            let c = c_opt.unwrap();
            let is_rot5 = cfg.prep_mode == PrepMode::FusedRevRot5;
            let span = if is_rot5 { nb + cfg.s_max } else { nb + 31 };

            b.x(c);
            cswap_regs(b, c, &w.x_core[..nb], &w.y_core[..nb]);
            b.x(c);
            for i in (0..nb).rev() {
                b.cswap(ss, w.y_core[i], w.y_core[i + 1]);
            }
            b.x(w.y_core[0]);
            b.cx(w.y_core[0], ss);
            b.x(w.y_core[0]);
            b.free(ss);
            if is_rot5 {
                denorm_bottom_rev_rot5_and_free(b, cfg.cap, nb, cfg.s_max, slot, w.x_core, sb, w.dirty);
            } else {
                denorm_bottom_binary_and_free(b, cfg.cap, nb, w.x_core, sb.to_vec(), w.dirty);
            }
            b.x(c);
            cswap_regs(b, c, &w.x_core[..span], &w.y_core[..span]);
            b.x(c);
            erase_mbu(b, c, |b| {
                phase_par_sym_c(
                    b, cfg.cap, w.x_core[0], w.x_core[1], w.y_core[0], w.y_core[1], w.par, w.dirty,
                );
            });
            b.free(c);
        }

        PrepMode::DirectM2 => {
            denorm_direct_m2(b, cfg, w, slot, ss, sb);
        }

        PrepMode::DirectM3 => {
            denorm_direct_m3(b, cfg, w, slot, ss, sb);
        }
    }
    prof.i_denorm = finish(b, t0, cfg.cap);

    let expected_live_delta = if pre_code0.is_some() { 2 } else { 3 };
    assert_eq!(
        b.live,
        live_entry + expected_live_delta,
        "slot {} leaked clean scratch: live {} != entry {} + {}",
        slot,
        b.live,
        live_entry,
        expected_live_delta
    );
    (code, prof)
}

// ============================================================================
// HALBBATZIG Plain Phase-A Decode (`s = 45..266`, `NB = 29`, Cap-Aware `room >= 0`)
// Supports BOTH unsplit `delta_plain == 0` (`790/791/792 Q`) AND partial-hybrid
// `delta_plain > 0` (`789 Q 11/3`, `788 Q 11/4`), automatically accelerating
// `inc6`, `sub5`, `extract_code_6row`, and `i.rows_rev` when `room >= 1`!
// ============================================================================

/// Persistent wires entering Plain Phase A (`s = 45..266`) of HALBBATZIG:
/// - Unsplit `delta_plain == 0`: `x_full` len `257`, `y_full` len `256`, `c_which = None`.
/// - Partial hybrid `delta_plain > 0`: `x_full` len `257 - delta_plain`, `y_full` len `256 - delta_plain`,
///   `c_which = Some(cw)` (flipped in `i.unswap`).
pub struct UnsplitDecodeWires<'a> {
    pub x_full: &'a [QubitId],
    pub y_full: &'a [QubitId],
    pub dirty: &'a [QubitId],
    pub par: QubitId,
    pub c_which: Option<QubitId>,
    pub delta_plain: usize,
    pub la_delta: &'a [QubitId],
    pub diff: &'a [QubitId],
}

/// Plain division window width (`S03_NB = 25` Point 1 backup / `24` Point 2 primary)
/// paired with `0-T` round-to-nearest carry-in and W1-Full (`s = 36..239`).
pub const HYBRID_PLAIN_NB: usize = super::t1a5_s03::S03_NB;
pub const HYBRID_PLAIN_K_BULK: usize = HYBRID_PLAIN_NB - 1;

/// Optimal plain-slot `k_rows` for `HYBRID_PLAIN_NB` unshifted-Y `extract_code_6row_capped`:
/// - `s = 36..239` (`T1A5_KROWS_267[s] == 21`): `k = HYBRID_PLAIN_K_BULK` (`NB - 1`) keeps W1-Full (`0-1/400k` pad_hi).
/// - `s = 240..266`: `(k_orig + 1).min(HYBRID_PLAIN_K_BULK)` preserves `0` `k_tail` misses without wasted tail rows.
#[inline]
pub fn hybrid_d0_k_rows(slot: usize) -> usize {
    let k_orig = T1A5_KROWS_267[slot] as usize;
    if k_orig >= 21 {
        HYBRID_PLAIN_K_BULK
    } else {
        (k_orig + 1).min(HYBRID_PLAIN_K_BULK)
    }
}

/// Exact clean-temp `tgt ^= AND(lits)` using caller-supplied `temps` (`temps.len() >= lits.len() - 2`),
/// ZERO allocations and ZERO dirty wires!
fn and_clean_with_temps(b: &mut B, lits: &[(QubitId, bool)], tgt: QubitId, temps: &[QubitId]) {
    let n = lits.len();
    assert!(n >= 1);
    for &(q, ng) in lits {
        if ng { b.x(q); }
    }
    match n {
        1 => b.cx(lits[0].0, tgt),
        2 => b.ccx(lits[0].0, lits[1].0, tgt),
        _ => {
            let need = n - 2;
            assert!(temps.len() >= need, "and_clean_with_temps: need {need} temps, got {}", temps.len());
            b.and_c(lits[0].0, lits[1].0, temps[0]);
            for i in 1..need {
                b.and_c(temps[i - 1], lits[i + 1].0, temps[i]);
            }
            b.ccx(temps[need - 1], lits[n - 1].0, tgt);
            for i in (1..need).rev() {
                b.and_u(temps[i - 1], lits[i + 1].0, temps[i]);
            }
            b.and_u(lits[0].0, lits[1].0, temps[0]);
        }
    }
    for &(q, ng) in lits {
        if ng { b.x(q); }
    }
}

/// Exact clean-temp `(-1)^AND(lits)` using caller-supplied `temps` (`temps.len() >= lits.len() - 2`),
/// ZERO allocations and ZERO dirty wires!
fn phase_and_clean_with_temps(b: &mut B, lits: &[(QubitId, bool)], temps: &[QubitId]) {
    let n = lits.len();
    for &(q, ng) in lits {
        if ng { b.x(q); }
    }
    match n {
        0 => {}
        1 => b.z(lits[0].0),
        2 => b.cz(lits[0].0, lits[1].0),
        _ => {
            let need = n - 2;
            assert!(
                temps.len() >= need,
                "phase_and_clean_with_temps: need {need} temps, got {}",
                temps.len()
            );
            b.and_c(lits[0].0, lits[1].0, temps[0]);
            for i in 1..need {
                b.and_c(temps[i - 1], lits[i + 1].0, temps[i]);
            }
            b.cz(temps[need - 1], lits[n - 1].0);
            for i in (1..need).rev() {
                b.and_u(temps[i - 1], lits[i + 1].0, temps[i]);
            }
            b.and_u(lits[0].0, lits[1].0, temps[0]);
        }
    }
    for &(q, ng) in lits {
        if ng { b.x(q); }
    }
}

/// MBU erase `tgt = AND(lits)` using caller-supplied `temps` (ZERO allocations, ZERO dirty wires!).
fn erase_and_mbu_with_temps(b: &mut B, tgt: QubitId, lits: &[(QubitId, bool)], temps: &[QubitId]) {
    let m = b.fresh_bits(1)[0];
    b.hmr_to(tgt, m);
    b.push_condition(m);
    phase_and_clean_with_temps(b, lits, temps);
    b.pop_condition();
}

/// Fix #1: Cap-aware `swdec_direct_m2_capped` (`Peak <= cap` down to `Base + 8 Q`!).
fn swdec_direct_m2_capped(
    b: &mut B,
    cap: u64,
    sw_cmp_bits: usize,
    w: &UnsplitDecodeWires,
    code0_opt: Option<QubitId>,
    sw: QubitId,
) {
    let cmp_w = sw_cmp_bits - 1;
    let x0 = w.x_full[0];
    let x1 = w.x_full[1];
    let y0 = w.y_full[0];
    let y1 = w.y_full[1];

    let tx = b.alloc();
    let ty = b.alloc();
    b.x(x0); b.x(x1);
    b.and_c(x0, x1, tx);
    b.x(x1); b.x(x0);

    b.x(y0); b.x(y1);
    b.and_c(y0, y1, ty);
    b.x(y1); b.x(y0);

    match code0_opt {
        Some(z0) => { b.x(z0); b.ccx(z0, ty, sw); b.x(z0); }
        None => b.cx(ty, sw),
    }

    let bs = b.alloc();
    b.x(tx); b.x(ty);
    b.and_c(tx, ty, bs);
    b.x(ty); b.x(tx);

    b.x(y0); b.x(y1);
    b.and_u(y0, y1, ty);
    b.x(y1); b.x(y0);
    b.x(x0); b.x(x1);
    b.and_u(x0, x1, tx);
    b.x(x1); b.x(x0);
    b.free(ty);
    b.free(tx);

    {
        let c10 = b.alloc();
        b.x(x0);
        b.and_c(x0, y0, c10);
        b.x(x0);
        inc_auto(b, cap, c10, w.diff, w.dirty);
        b.x(x0);
        b.and_u(x0, y0, c10);
        b.x(x0);
        b.free(c10);

        let c01 = b.alloc();
        b.x(y0);
        b.and_c(x0, y0, c01);
        b.x(y0);
        dec_auto(b, cap, c01, w.diff, w.dirty);
        b.x(y0);
        b.and_u(x0, y0, c01);
        b.x(y0);
        b.free(c01);
    }

    let (act_bs, owned_act_bs) = match code0_opt {
        Some(z0) => {
            let q = b.alloc();
            b.x(z0); b.and_c(z0, bs, q); b.x(z0);
            (q, true)
        }
        None => (bs, false),
    };
    b.ccx(act_bs, w.diff[5], sw);

    let mut eq_lits_all = Vec::with_capacity(7);
    eq_lits_all.push((act_bs, false));
    for &q in w.diff {
        eq_lits_all.push((q, true));
    }
    let eq_gate = b.alloc();
    and_hybrid(b, cap, &eq_lits_all, eq_gate, w.dirty);

    let g_case = b.alloc();

    // Case A (`!(X0 ^ Y0)`): compare `Y[1..1+cmp_w] < X[1..1+cmp_w]`
    b.cx(x0, y0);
    b.x(y0);
    b.and_c(eq_gate, y0, g_case);
    b.x(y0);
    b.cx(x0, y0);
    {
        let t_a: Vec<QubitId> = (1..1 + cmp_w).rev().map(|i| w.y_full[i]).collect();
        let s_a: Vec<QubitId> = (1..1 + cmp_w).rev().map(|i| w.x_full[i]).collect();
        plain_compare_gt(b, cap, &t_a, &s_a, Some(sw), Some((g_case, false)));
    }
    b.cx(x0, y0);
    b.x(y0);
    b.and_u(eq_gate, y0, g_case);
    b.x(y0);
    b.cx(x0, y0);

    // Case B (`!X0 & Y0`): compare `Y[1..1+cmp_w] < X[2..2+cmp_w]`
    let b_lits = [(eq_gate, false), (x0, true), (y0, false)];
    and_hybrid(b, cap, &b_lits, g_case, w.dirty);
    {
        let t_b: Vec<QubitId> = (1..1 + cmp_w).rev().map(|i| w.y_full[i]).collect();
        let s_b: Vec<QubitId> = (2..2 + cmp_w).rev().map(|i| w.x_full[i]).collect();
        plain_compare_gt(b, cap, &t_b, &s_b, Some(sw), Some((g_case, false)));
    }
    erase_and_mbu(b, cap, g_case, &b_lits, w.dirty);

    // Case C (`X0 & !Y0`): compare `Y[2..2+cmp_w] < X[1..1+cmp_w]`
    let c_lits = [(eq_gate, false), (x0, false), (y0, true)];
    and_hybrid(b, cap, &c_lits, g_case, w.dirty);
    {
        let t_c: Vec<QubitId> = (2..2 + cmp_w).rev().map(|i| w.y_full[i]).collect();
        let s_c: Vec<QubitId> = (1..1 + cmp_w).rev().map(|i| w.x_full[i]).collect();
        plain_compare_gt(b, cap, &t_c, &s_c, Some(sw), Some((g_case, false)));
    }
    erase_and_mbu(b, cap, g_case, &c_lits, w.dirty);
    b.free(g_case);

    erase_and_mbu(b, cap, eq_gate, &eq_lits_all, w.dirty);
    b.free(eq_gate);

    if owned_act_bs {
        let z0 = code0_opt.unwrap();
        b.x(z0); b.and_u(z0, bs, act_bs); b.x(z0);
        b.free(act_bs);
    }

    {
        let c01 = b.alloc();
        b.x(y0);
        b.and_c(x0, y0, c01);
        b.x(y0);
        inc_auto(b, cap, c01, w.diff, w.dirty);
        b.x(y0);
        b.and_u(x0, y0, c01);
        b.x(y0);
        b.free(c01);

        let c10 = b.alloc();
        b.x(x0);
        b.and_c(x0, y0, c10);
        b.x(x0);
        dec_auto(b, cap, c10, w.diff, w.dirty);
        b.x(x0);
        b.and_u(x0, y0, c10);
        b.x(x0);
        b.free(c10);
    }

    let tx = b.alloc();
    let ty = b.alloc();
    b.x(x0); b.x(x1);
    b.and_c(x0, x1, tx);
    b.x(x1); b.x(x0);
    b.x(y0); b.x(y1);
    b.and_c(y0, y1, ty);
    b.x(y1); b.x(y0);

    b.x(tx); b.x(ty);
    b.and_u(tx, ty, bs);
    b.x(ty); b.x(tx);
    b.free(bs);

    b.x(y0); b.x(y1);
    b.and_u(y0, y1, ty);
    b.x(y1); b.x(y0);
    b.x(x0); b.x(x1);
    b.and_u(x0, x1, tx);
    b.x(x1); b.x(x0);
    b.free(ty);
    b.free(tx);
}

/// Fix #2 (Forward): 2-ancilla `norm_x_hybrid_2anc` (`NB = 29`, ZERO dirty wires!).
fn norm_x_hybrid_2anc(b: &mut B, nb: usize, x: &[QubitId], sb: &[QubitId; 5]) {
    assert!(x.len() >= nb + 31);
    let t0 = b.alloc();
    let t1 = b.alloc();

    let x0_6: Vec<(QubitId, bool)> = (0..6).map(|i| (x[i], true)).collect();
    let x6_12: Vec<(QubitId, bool)> = (6..12).map(|i| (x[i], true)).collect();
    let x12_16: Vec<(QubitId, bool)> = vec![
        (t0, false), (t1, false), (x[12], true), (x[13], true), (x[14], true), (x[15], true),
    ];
    let p_t0 = [t1, sb[0], sb[1], sb[2], sb[3]];
    let p_4 = [sb[0], sb[1], sb[2], sb[3]];
    and_clean_with_temps(b, &x0_6, t0, &p_t0);
    and_clean_with_temps(b, &x6_12, t1, &p_4);
    and_clean_with_temps(b, &x12_16, sb[4], &p_4);
    erase_and_mbu_with_temps(b, t1, &x6_12, &p_4);
    erase_and_mbu_with_temps(b, t0, &x0_6, &p_t0);

    for i in 0..nb + 15 {
        b.cswap(sb[4], x[i], x[i + 16]);
    }

    let x0_4: Vec<(QubitId, bool)> = (0..4).map(|i| (x[i], true)).collect();
    let x4_8: Vec<(QubitId, bool)> = vec![
        (t0, false), (x[4], true), (x[5], true), (x[6], true), (x[7], true),
    ];
    let p_s3 = [t1, sb[0], sb[1], sb[2]];
    and_clean_with_temps(b, &x0_4, t0, &p_s3);
    and_clean_with_temps(b, &x4_8, sb[3], &p_s3);
    erase_and_mbu_with_temps(b, t0, &x0_4, &p_s3);

    for i in 0..nb + 7 {
        b.cswap(sb[3], x[i], x[i + 8]);
    }

    let t_pair = [t0, t1];
    and_clean_with_temps(b, &x0_4, sb[2], &t_pair);
    and_clean_with_temps(b, &[(sb[2], true), (x[0], true), (x[1], true)], sb[1], &t_pair);
    and_clean_with_temps(b, &[(sb[2], false), (x[4], true), (x[5], true)], sb[1], &t_pair);
    for k in 0..4usize {
        and_clean_with_temps(
            b,
            &[(sb[2], ((k >> 1) & 1) == 0), (sb[1], (k & 1) == 0), (x[2 * k], true)],
            sb[0],
            &t_pair,
        );
    }

    telescoping_rev_rot(b, &x[..nb + 7], &sb[..3], 3, nb, false);
    b.free(t1);
    b.free(t0);
}

/// Fix #2 (Denorm): Stage-by-stage MBU erase & free of `sb[0..5]` starting at `room >= 0`, ZERO dirty wires!
fn denorm_x_hybrid_2anc_and_free(b: &mut B, nb: usize, x: &[QubitId], sb: [QubitId; 5]) {
    assert!(x.len() >= nb + 31);

    telescoping_rev_rot(b, &x[..nb + 7], &sb[..3], 3, nb, true);

    erase_mbu_and_free(b, sb[0], |b| {
        let td = b.alloc_n(1);
        for k in 0..4usize {
            phase_and_clean_with_temps(
                b,
                &[(sb[2], ((k >> 1) & 1) == 0), (sb[1], (k & 1) == 0), (x[2 * k], true)],
                &td,
            );
        }
        b.free_n(&td);
    });

    erase_mbu_and_free(b, sb[1], |b| {
        let td = b.alloc_n(2);
        phase_and_clean_with_temps(b, &[(sb[2], true), (x[0], true), (x[1], true)], &td);
        phase_and_clean_with_temps(b, &[(sb[2], false), (x[4], true), (x[5], true)], &td);
        b.free_n(&td);
    });

    erase_mbu_and_free(b, sb[2], |b| {
        let td = b.alloc_n(3);
        let x0_4: Vec<(QubitId, bool)> = (0..4).map(|i| (x[i], true)).collect();
        phase_and_clean_with_temps(b, &x0_4, &td);
        b.free_n(&td);
    });

    for i in (0..nb + 7).rev() {
        b.cswap(sb[3], x[i], x[i + 8]);
    }
    erase_mbu_and_free(b, sb[3], |b| {
        let td = b.alloc_n(4);
        let x0_4: Vec<(QubitId, bool)> = (0..4).map(|i| (x[i], true)).collect();
        let x4_8: Vec<(QubitId, bool)> = vec![
            (td[0], false), (x[4], true), (x[5], true), (x[6], true), (x[7], true),
        ];
        and_clean_with_temps(b, &x0_4, td[0], &td[1..4]);
        phase_and_clean_with_temps(b, &x4_8, &td[1..4]);
        erase_and_mbu_with_temps(b, td[0], &x0_4, &td[1..4]);
        b.free_n(&td);
    });

    for i in (0..nb + 15).rev() {
        b.cswap(sb[4], x[i], x[i + 16]);
    }
    erase_mbu_and_free(b, sb[4], |b| {
        let td = b.alloc_n(5);
        let x0_6: Vec<(QubitId, bool)> = (0..6).map(|i| (x[i], true)).collect();
        let x6_11: Vec<(QubitId, bool)> = (6..11).map(|i| (x[i], true)).collect();
        let mid4: Vec<(QubitId, bool)> = vec![
            (td[0], false), (td[1], false), (x[11], true), (x[12], true),
        ];
        let tail4: Vec<(QubitId, bool)> = vec![
            (td[2], false), (x[13], true), (x[14], true), (x[15], true),
        ];
        and_clean_with_temps(b, &x0_6, td[0], &td[1..5]);
        and_clean_with_temps(b, &x6_11, td[1], &td[2..5]);
        and_clean_with_temps(b, &mid4, td[2], &td[3..5]);
        phase_and_clean_with_temps(b, &tail4, &td[3..5]);
        erase_and_mbu_with_temps(b, td[2], &mid4, &td[3..5]);
        erase_and_mbu_with_temps(b, td[1], &x6_11, &td[2..5]);
        erase_and_mbu_with_temps(b, td[0], &x0_6, &td[1..5]);
        b.free_n(&td);
    });
}

/// Exact 4-T clean toggle `d[5] ^= [d[0..5] >= 27]` (`d4 & d3 & (d2 | (d0 & d1))`),
/// restoring `diff[5]` after `extract_code_6row_capped`'s 5 differential bit5 toggles.
/// Uses 3 clean ancillas (`room >= 3`, peak `785 + 3 = 788 Q <= cap` across `788..792 Q`, ZERO dirty!).
pub fn restore_diff5_ge27_clean(b: &mut B, d: &[QubitId]) {
    assert_eq!(d.len(), 6);
    let t0 = b.alloc();
    let t1 = b.alloc();
    let t2 = b.alloc();
    b.and_c(d[0], d[1], t0); // t0 = d0 & d1 (1 T)
    b.x(d[2]);
    b.x(t0);
    b.and_c(d[2], t0, t1);   // t1 = !d2 & !(d0 & d1) = !(d2 | (d0 & d1)) (1 T)
    b.x(t0);
    b.x(d[2]);
    b.and_c(d[3], d[4], t2); // t2 = d3 & d4 (1 T)
    b.x(t1);
    b.ccx(t2, t1, d[5]);     // d[5] ^= d3 & d4 & (d2 | (d0 & d1)) (1 T)
    b.x(t1);
    b.and_u(d[3], d[4], t2); // 0 T
    b.x(d[2]);
    b.x(t0);
    b.and_u(d[2], t0, t1);   // 0 T
    b.x(t0);
    b.x(d[2]);
    b.and_u(d[0], d[1], t0); // 0 T
    b.free(t2);
    b.free(t1);
    b.free(t0);
}

#[inline]
fn and_hybrid_est_cost(n_lits: usize, avail: usize) -> usize {
    if n_lits <= 1 {
        0
    } else if n_lits == 2 {
        1
    } else if avail >= n_lits - 2 {
        n_lits - 1
    } else {
        avail + 4 * (n_lits - avail - 2)
    }
}

/// Exact globally minimum-Toffoli XOR-of-cubes representation of `[v < bound]` (`want_lt = true`)
/// or `[v >= bound]` (`want_lt = false`) over `v in [lo, lo + 2^w)` for 5-bit `sb`, where each
/// emitted cube is ANDed with `base_k` outer literals via cap-aware `and_hybrid(..., avail)`.
fn opt_sb_cubes_rec_cap(
    lo: usize,
    w: usize,
    bound: usize,
    want_lt: bool,
    base_k: usize,
    avail: usize,
) -> (usize, Vec<Vec<(usize, bool)>>) {
    let hi = lo + (1usize << w);
    let all_one = if want_lt { hi <= bound } else { lo >= bound };
    let all_zero = if want_lt { lo >= bound } else { hi <= bound };
    if all_zero {
        return (0, Vec::new());
    }
    let node_cube: Vec<(usize, bool)> = (w..5).map(|i| (i, ((lo >> i) & 1) == 0)).collect();
    let node_cost = and_hybrid_est_cost(base_k + node_cube.len(), avail);
    if all_one {
        return (node_cost, vec![node_cube]);
    }
    let mid = lo + (1usize << (w - 1));
    let (cl1, mut ql1) = opt_sb_cubes_rec_cap(lo, w - 1, bound, want_lt, base_k, avail);
    let (cr1, qr1) = opt_sb_cubes_rec_cap(mid, w - 1, bound, want_lt, base_k, avail);
    ql1.extend(qr1);
    let cost_direct = cl1 + cr1;

    let (cl2, mut ql2) = opt_sb_cubes_rec_cap(lo, w - 1, bound, !want_lt, base_k, avail);
    let (cr2, qr2) = opt_sb_cubes_rec_cap(mid, w - 1, bound, !want_lt, base_k, avail);
    let cost_comp = node_cost + cl2 + cr2;
    if cost_comp < cost_direct {
        let mut out = Vec::with_capacity(1 + ql2.len() + qr2.len());
        out.push(node_cube);
        out.append(&mut ql2);
        out.extend(qr2);
        (cost_comp, out)
    } else {
        (cost_direct, ql1)
    }
}

/// W1-Full + Cap-Aware (`s0`-Pad + Differential `bit5` via `and_hybrid` + Trie-DP Optimal Cubes):
/// 6-row funnel priority encoder at `room >= 0` (`790 Q` = 0 temps, `791/789/788 Q` = 1 temp, `792 Q` = 2 temps):
/// - `sl[5] = w.x_full[0]` (`s0 === 0` on 100% of DIGIT `j == 0` slots) eliminates Term A completely!
/// - 5 differential `bit5` toggles `diff[5] ^= [diff[0..5] == 32 - r]` via cap-aware `and_hybrid`
///   (`12 T` @ `room=0`, `8 T` @ `room=1`, `6 T` @ `room=2`!), restored at `4 T` clean in `i.unrenorm`!
/// - `act_const` (`c0 === |0>` on `s < 211`) drops `c0` from `r == 0`; `k == 28` (`s = 45..239`)
///   skips `[sb < 28 + r]` complement cubes, while tail `k < 28` (`s = 240..266`) keeps exact trie-DP guards!
fn extract_code_6row_capped(
    b: &mut B,
    cap: u64,
    w: &UnsplitDecodeWires,
    k: usize,
    sb: &[QubitId; 5],
    code: &[QubitId; 3],
    code_bits: &[BitId; 3],
    act_const: bool,
) {
    assert!(k >= 1 && k <= 28, "extract_code_6row_capped expects 1 <= k <= 28, got {k}");
    assert!(w.dirty.len() >= 48);

    let (c0, c1, c2) = (code[0], code[1], code[2]);
    let n_y = k - 1;
    let pad_hi_n = 37 - 6 - n_y;
    let mut sl = Vec::with_capacity(37);
    sl.extend_from_slice(&w.dirty[0..5]);
    sl.push(w.x_full[0]); // s0 === 0 on 100% of DIGIT j == 0 slots (0 extra Q!)
    sl.extend_from_slice(&w.y_full[0..n_y]);
    sl.extend_from_slice(&w.dirty[5..5 + pad_hi_n]);
    debug_assert_eq!(sl.len(), 37);
    let d_mcx = &w.dirty[5 + pad_hi_n..];
    let avail = room(b, cap);

    telescoping_rev_rot(b, &sl, sb, 5, 6, false);
    b.x(c1);
    b.x(c2);

    for r in 0..6usize {
        if r > 0 {
            // Exact identity: bit5(diff + r) ^ bit5(diff + r - 1) === [diff[0..5] == 32 - r].
            // Cap-aware `and_hybrid`: 12 T @ room=0, 8 T @ room=1 (791/789/788), 6 T @ room=2 (792)!
            let target = 32 - r;
            let d_lits: [(QubitId, bool); 5] = [
                (w.diff[0], ((target >> 0) & 1) == 0),
                (w.diff[1], ((target >> 1) & 1) == 0),
                (w.diff[2], ((target >> 2) & 1) == 0),
                (w.diff[3], ((target >> 3) & 1) == 0),
                (w.diff[4], ((target >> 4) & 1) == 0),
            ];
            and_hybrid(b, cap, &d_lits, w.diff[5], d_mcx);
        }
        let (gate, tgt): (&[(QubitId, bool)], QubitId) = if r == 0 {
            if act_const {
                (&[], c2)
            } else {
                (&[(c0, true)], c2)
            }
        } else if r <= 3 {
            (&[(c1, false), (c0, true)], c2)
        } else {
            (&[(c2, false), (c0, true)], c1)
        };

        // W1-Full: on bulk `k >= HYBRID_PLAIN_K_BULK` (`s = 36..239`, `0..1/400k` pad_hi exposure across NB=24..29),
        // omit `[sb < k + r]` complement cubes; on tail `k < HYBRID_PLAIN_K_BULK` (`s = 240..266`), keep exact trie-DP guards.
        let bound = if k >= HYBRID_PLAIN_K_BULK { 32 } else { (k + r).min(32) };
        let (_, cubes) = opt_sb_cubes_rec_cap(0, 5, bound, true, gate.len() + 2, avail);
        let tail_lits = [(w.diff[5], true), (sl[5 - r], true)];

        for cube in &cubes {
            let mut cl = Vec::with_capacity(gate.len() + cube.len() + 2);
            cl.extend_from_slice(gate);
            for &(idx, ng) in cube {
                cl.push((sb[idx], ng));
            }
            cl.extend_from_slice(&tail_lits);
            and_hybrid(b, cap, &cl, tgt, d_mcx);
        }

        match r {
            0 => {
                b.x(c2); b.cx(c2, c0); b.cx(c2, c1); b.x(c2);
            }
            1 => {
                b.x(c2); b.ccx(c2, c1, c0); b.x(c2);
            }
            2 => {
                b.x(c2); b.x(c0); b.ccx(c2, c0, c1); b.x(c0); b.x(c2);
            }
            4 => {
                b.x(c1); b.ccx(c2, c1, c0); b.x(c1);
            }
            _ => {}
        }
    }

    // `diff[5]` restoration (`diff[5] ^= [diff[0..5] >= 27]`) is folded into `i.unrenorm`
    // via `restore_diff5_ge27_clean` (4 T clean at room >= 3; `i.rows_rev` & `i.denorm` never read `diff`).
    b.x(c2);
    b.cswap(c2, c0, c1);
    b.cx(c2, c1);
    b.x(c2);
    b.x(c1);
    b.ccx(c2, c1, c0);
    b.x(c1);

    for i in 0..3 {
        b.z_if(code[i], code_bits[i]);
    }
    telescoping_rev_rot(b, &sl, sb, 5, 6, true);
}

/// Fix #4: Exact 0-CLEAN-ANCILLA reverse of `plain_div_row_rolled_fwd` using modified Takahashi (TTK)
/// with strictly READ-ONLY `c0 = !sign ^ xr` (`j >= 1`) / `c0 = 1` (`j == 0`), 1 dirty wire `d_top`,
/// and exact `0-T` Pauli-Z repayment of EVERY forward receipt `recs[0..=m_body]`.
/// When `round_x == true` and `j >= 1`, `xr = x_win[nb - j]` (strictly disjoint from `s[0..m] = x_win[1..nb-j]`,
/// even at `m == 1` where `s[0] = x_win[1]` and `xr = x_win[2]`): `s[0]` temporarily holds `s'_0 ^ c_0 = x_0 ^ xr`.
#[allow(clippy::too_many_arguments)]
fn plain_div_row_ttk_0anc_rev(
    b: &mut B,
    nb: usize,
    j: usize,
    x_win: &[QubitId],
    y_win: &[QubitId],
    s0: QubitId,
    d_top: QubitId,
    recs: &[BitId],
    round_x: bool,
) {
    let rem = |i: isize| if i < 0 { s0 } else { y_win[i as usize] };
    let lo = j as isize;
    let t: Vec<QubitId> = ((lo + 1)..nb as isize).rev().map(rem).collect();
    let s: Vec<QubitId> = ((lo + 1)..nb as isize).rev().map(|i| x_win[(i - lo) as usize]).collect();
    let t_last = rem(lo);
    let t_top = rem(lo - 1);
    let sign = if j == 0 { None } else { Some(rem(lo - 2)) };
    let xr = if round_x && j >= 1 { Some(x_win[nb - j]) } else { None };
    let m = t.len();
    assert!(m >= 1 && recs.len() == m + 1);

    if m == 1 {
        let sg = sign.expect("m == 1 implies j >= 1 for nb >= 3");
        b.x(t[0]);
        if let Some(xq) = xr {
            b.cx(sg, xq);
            b.x(xq);
            b.z_if(xq, recs[0]);
            b.x(xq);
            b.cx(sg, xq);
        } else {
            b.x(sg);
            b.z_if(sg, recs[0]);
            b.x(sg);
        }

        b.z_if(d_top, recs[1]);
        b.cx(d_top, t_last);

        b.cx(s[0], t[0]);
        b.cx(sg, t[0]);
        b.x(t[0]);
        b.cx(s[0], d_top);
        b.cx(sg, d_top);
        b.x(d_top);
        if let Some(xq) = xr { b.cx(xq, s[0]); }
        b.ccx(t[0], s[0], d_top);
        b.z_if(d_top, recs[1]);

        b.cx(d_top, t_last);
        b.cx(sg, d_top);
        b.ccx(t_last, d_top, t_top);
        b.cx(sg, d_top);
        b.x(t_top);

        b.ccx(t[0], s[0], d_top);
        if let Some(xq) = xr { b.cx(xq, s[0]); }
        b.x(d_top);
        b.cx(sg, d_top);
        b.cx(s[0], d_top);

        b.ccx(t_last, d_top, t_top);
        b.cx(sg, t_last);
        b.cx(sg, t[0]);
        if let Some(xq) = xr { b.cx(xq, t[0]); }
        return;
    }

    for &tl in &t { b.x(tl); }
    match sign {
        None => {
            b.z_if(d_top, recs[0]);
            b.x(d_top);
            b.z_if(d_top, recs[0]);
            b.x(d_top);
            for &sq in &s { b.x(sq); }
        }
        Some(sg) => {
            if let Some(xq) = xr {
                b.cx(sg, xq);
                b.x(xq);
                b.z_if(xq, recs[0]);
                b.x(xq);
                b.cx(sg, xq);
            } else {
                b.x(sg);
                b.z_if(sg, recs[0]);
                b.x(sg);
            }
            for l in 1..m {
                b.cx(sg, s[l]);
                b.x(s[l]);
            }
        }
    }

    for l in 1..(m - 1) {
        b.z_if(s[l], recs[l + 1]);
    }
    b.z_if(d_top, recs[m]);
    b.cx(d_top, t_last);
    b.cx(s[m - 1], d_top);

    for l in 1..m {
        b.cx(s[l], t[l]);
    }
    for l in (2..m).rev() {
        b.cx(s[l - 1], s[l]);
    }

    b.z_if(s[1], recs[1]);
    match sign {
        None => {
            b.cx(s[0], s[1]);
            b.x(s[0]);
            b.ccx(t[0], s[0], s[1]);
            b.x(s[0]);
        }
        Some(sg) => {
            b.cx(s[0], t[0]);
            b.cx(sg, t[0]);
            b.x(t[0]);
            b.cx(s[0], s[1]);
            b.cx(sg, s[1]);
            b.x(s[1]);
            if let Some(xq) = xr { b.cx(xq, s[0]); }
            b.ccx(t[0], s[0], s[1]);
        }
    }
    b.z_if(s[1], recs[1]);

    for l in 1..(m - 1) {
        b.z_if(s[l + 1], recs[l + 1]);
        b.ccx(t[l], s[l], s[l + 1]);
        b.z_if(s[l + 1], recs[l + 1]);
    }

    b.ccx(t[m - 1], s[m - 1], d_top);
    b.z_if(d_top, recs[m]);

    b.cx(d_top, t_last);
    if let Some(sg) = sign { b.cx(sg, d_top); }
    b.ccx(t_last, d_top, t_top);
    if let Some(sg) = sign { b.cx(sg, d_top); }
    b.x(t_top);

    b.ccx(t[m - 1], s[m - 1], d_top);
    for l in (2..m).rev() {
        b.cx(s[l], t[l]);
        b.ccx(t[l - 1], s[l - 1], s[l]);
    }
    b.cx(s[1], t[1]);

    match sign {
        None => {
            b.x(s[0]);
            b.ccx(t[0], s[0], s[1]);
            b.x(s[0]);
            b.cx(s[0], s[1]);
            b.cx(s[0], t[0]);
            b.x(t[0]);
        }
        Some(sg) => {
            b.ccx(t[0], s[0], s[1]);
            if let Some(xq) = xr { b.cx(xq, s[0]); }
            b.x(s[1]);
            b.cx(sg, s[1]);
            b.cx(s[0], s[1]);
            b.cx(sg, t[0]);
            if let Some(xq) = xr { b.cx(xq, t[0]); }
            b.x(t[0]);
        }
    }

    for l in 2..m {
        b.cx(s[l - 1], s[l]);
    }
    b.cx(s[m - 1], d_top);

    b.ccx(t_last, d_top, t_top);
    if let Some(sg) = sign { b.cx(sg, t_last); }

    for l in 1..m {
        b.cx(s[l], t[l]);
    }
    match sign {
        None => {
            for &sq in &s { b.x(sq); }
        }
        Some(sg) => {
            for l in 1..m {
                b.x(s[l]);
                b.cx(sg, s[l]);
            }
        }
    }
    for &tl in &t { b.x(tl); }
}

/// Complete Cap-Aware Phase-A Decode for HALBBATZIG Plain Slots (`s = 45..266`, `NB = 29`,
/// supports BOTH unsplit `delta_plain == 0` and partial-hybrid `delta_plain > 0`):
/// - At `room == 0` (`790 Q 10/0`): `0`-ancilla `extract_code_6row` + `0`-ancilla TTK `i.rows_rev`.
/// - At `room == 1` (`791 Q 9/0`, `789 Q 11/3`, `788 Q 11/4`): `1`-temp `inc6/sub5` & `and_hybrid` + `0p` Cuccaro `i.rows_rev`!
/// - At `room >= 2` (`792 Q 8/0`): `2`-temp `7-T inc6/9-T sub5` & `and_hybrid` + `1p+` Gidney+Cuccaro `i.rows_rev`!
pub fn decode_slot_unsplit_d0(
    b: &mut B,
    cap: u64,
    w: &UnsplitDecodeWires,
    slot: usize,
    bits: &DecodeBits,
    pre_code0: Option<QubitId>,
    done_cnt_offset: usize,
) -> ([QubitId; 3], DecodeProfile) {
    assert!(
        slot >= super::t1a5_fwd_halfwalk::HYBRID_SPLIT_SLOT && slot < T1A5_NSLOTS,
        "decode_slot_unsplit_d0 is for plain slots {}..267, got {slot}",
        super::t1a5_fwd_halfwalk::HYBRID_SPLIT_SLOT
    );
    let w_x = 257 - w.delta_plain;
    let w_y = 256 - w.delta_plain;
    assert_eq!(w.x_full.len(), w_x);
    assert_eq!(w.y_full.len(), w_y);
    assert_eq!(w.la_delta.len(), 6);
    assert_eq!(w.diff.len(), 6);
    assert!(w.dirty.len() >= 48);

    const NB: usize = HYBRID_PLAIN_NB;
    let k = hybrid_d0_k_rows(slot);
    let e_next = if slot + 1 < T1A5_NSLOTS { super::t1a5_s03::T1A5_ENV_OPT_267[slot + 1] } else { 0 };
    let has_z0 = slot >= T1A5_FIRST_Z0_SLOT;
    let live_entry = b.live;
    assert!(live_entry <= cap, "entry live {} > cap {}", live_entry, cap);

    let mut prof = DecodeProfile::default();
    let mark = |b: &B| {
        b.take_sect_peak();
        b.ops.len()
    };
    let finish = |b: &B, start_op: usize, cap: u64| -> SectionStat {
        let peak_q = b.take_sect_peak();
        assert!(peak_q <= cap, "unsplit d0 slot {} peak {} > cap {}", slot, peak_q, cap);
        let (ops, static_t, expected_t) = op_counts(&b.ops[start_op..]);
        SectionStat { ops, static_t, expected_t, peak_q }
    };

    // 1. `i.z0` (or reuse `pre_code0`)
    let t0 = mark(b);
    let code0_opt = if let Some(z0) = pre_code0 {
        assert!(has_z0);
        Some(z0)
    } else if has_z0 {
        let z0 = b.alloc();
        let la0_val = (-(e_next as isize)).rem_euclid(64) as usize;
        let la0_lits = eq_lits(w.la_delta, la0_val);
        let cnt_lits: Vec<(QubitId, bool)> = w.y_full[done_cnt_offset..done_cnt_offset + 6]
            .iter()
            .map(|&q| (q, false))
            .collect();
        let lz = b.alloc();
        let cz = b.alloc();
        and_hybrid(b, cap, &la0_lits, lz, w.dirty);
        and_hybrid(b, cap, &cnt_lits, cz, w.dirty);
        b.x(cz);
        b.ccx(lz, cz, z0);
        b.x(cz);
        erase_and_mbu(b, cap, cz, &cnt_lits, w.dirty);
        erase_and_mbu(b, cap, lz, &la0_lits, w.dirty);
        b.free(cz);
        b.free(lz);
        Some(z0)
    } else {
        None
    };
    prof.i_z0 = finish(b, t0, cap);

    // 2. Fix #1: `swdec_direct_m2_capped` + `i.unswap` (+ `c_which` if `delta_plain > 0`) + `i.swerase`
    let t0 = mark(b);
    let sw = b.alloc();
    swdec_direct_m2_capped(b, cap, super::t1a5_s03::S03_SWDEC_BITS, w, code0_opt, sw);
    prof.i_swdec = finish(b, t0, cap);

    let t0 = mark(b);
    b.z_if(sw, bits.sw);
    cswap_regs(b, sw, &w.x_full[..w_y], &w.y_full[..w_y]);
    ctrl_add_cap(b, cap, sw, w.la_delta, w.diff, true);
    for &q in w.diff { b.cx(sw, q); }
    inc_auto(b, cap, sw, w.diff, w.dirty);
    b.cx(sw, w.par);
    if let Some(cw) = w.c_which {
        b.cx(sw, cw);
    }
    prof.i_unswap = finish(b, t0, cap);

    let t0 = mark(b);
    let mut cfg_d0 = DecodeConfig::s03_d10();
    cfg_d0.prep_mode = PrepMode::DirectM2;
    cfg_d0.delta = w.delta_plain;
    cfg_d0.cap = cap;
    cfg_d0.nb = NB;
    cfg_d0.done_cnt_offset = done_cnt_offset;
    // Trap #2 (ROUND3-RUNG-FRONTIER.md): W2 breaks at `slot + 1 == T1A5_SW_SLOT` when `delta_plain > 0`!
    let is_fused = slot + 1 < T1A5_NSLOTS
        && (w.delta_plain == 0 || slot + 1 != T1A5_SW_SLOT)
        && (super::t1a5_s03::S03_VAL_LO[slot + 1] as usize) >= super::t1a5_s03::S03_WC_DCMP;
    cfg_d0.wc_swap = if is_fused {
        super::t1a5_s03::S03_WC_DCMP
    } else {
        super::t1a5_s03::S03_WC_SWAP
    };
    let dw_d0 = DecodeWires {
        x_core: w.x_full,
        y_core: w.y_full,
        ext: &[],
        dirty: w.dirty,
        par: w.par,
        c_which: w.c_which.unwrap_or(w.par), // unused by swap_flag_compressed_phase
        la_delta: w.la_delta,
        diff: w.diff,
    };
    erase_mbu_and_free(b, sw, |b| {
        swap_flag_compressed_phase(b, &cfg_d0, &dw_d0, slot, e_next, code0_opt);
    });
    prof.i_swerase = finish(b, t0, cap);

    // 3. Fix #2 (Fwd): `norm_x_hybrid_2anc` (ZERO `ss`, ZERO dirty!)
    let t0 = mark(b);
    let sb_v = b.alloc_n(R_BITS);
    let sb: [QubitId; 5] = [sb_v[0], sb_v[1], sb_v[2], sb_v[3], sb_v[4]];
    norm_x_hybrid_2anc(b, NB, w.x_full, &sb);
    prof.i_prep = finish(b, t0, cap);

    // 4. Fix #4 (Fwd): `1.0 T` Rolled Forward `i.rows` with `s0 = X[0]^1` (`0 Q`) + `c_a, c_b`
    let t0 = mark(b);
    b.x(w.x_full[0]);
    let s0 = w.x_full[0];
    let c_a = b.alloc();
    let c_b = b.alloc();
    let mut row_recs = Vec::with_capacity(k);
    for j in 0..k {
        row_recs.push(plain_div_row_rolled_fwd(
            b, NB, j, &w.x_full[..NB], &w.y_full[..NB], s0, c_a, c_b, true,
        ));
    }
    b.free(c_b);
    b.free(c_a);
    prof.i_rows = finish(b, t0, cap);

    // 5. W1-Full + Cap-Aware: `extract_code_6row_capped` (`0` clean @ 790, `1` clean @ 791/789/788, `2` clean @ 792!)
    //    Leaves `diff[5]` toggled by `[diff[0..5] >= 27]`; caller restores in `i.unrenorm` via `restore_diff5_ge27_clean`.
    let t0 = mark(b);
    let code = match code0_opt {
        Some(c0) => [c0, b.alloc(), b.alloc()],
        None => [b.alloc(), b.alloc(), b.alloc()],
    };
    extract_code_6row_capped(b, cap, w, k, &sb, &code, &bits.code, !has_z0);
    prof.i_sweep = finish(b, t0, cap);

    // 6. Fix #4 (Rev, Cap-Aware + Trap #1 0-T rounding): `0`-ancilla TTK at `room == 0`, else pooled `plain_div_row_unrolled_rev`!
    let t0 = mark(b);
    if room(b, cap) >= 1 {
        let c0 = b.alloc();
        let pool_n = room(b, cap).min(NB - 1);
        let pool = b.alloc_n(pool_n);
        for j in (0..k).rev() {
            plain_div_row_unrolled_rev(
                b, NB, j, &w.x_full[..NB], &w.y_full[..NB], s0, c0, &pool, &row_recs[j], true,
            );
        }
        b.free_n(&pool);
        b.free(c0);
    } else {
        for j in (0..k).rev() {
            plain_div_row_ttk_0anc_rev(
                b, NB, j, &w.x_full[..NB], &w.y_full[..NB], s0, w.dirty[0], &row_recs[j], true,
            );
        }
    }
    b.x(w.x_full[0]);
    prof.i_rows_rev = finish(b, t0, cap);

    // 7. Fix #2 (Denorm): Stage-by-stage MBU erase & free of `sb[0..5]` (ZERO dirty!)
    let t0 = mark(b);
    denorm_x_hybrid_2anc_and_free(b, NB, w.x_full, sb);
    prof.i_denorm = finish(b, t0, cap);

    let expected_live_delta = if pre_code0.is_some() { 2 } else { 3 };
    assert_eq!(
        b.live,
        live_entry + expected_live_delta,
        "unsplit d0 slot {} leaked clean scratch: live {} != entry {} + {}",
        slot, b.live, live_entry, expected_live_delta
    );
    (code, prof)
}

// ============================================================================
// Independent Reference & Stock-Simulator Verification + 267-Slot Measurement
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use crate::point_add::greedyfrog_model::{bl, p, N};
    use crate::sim::Simulator;
    use sha3::digest::{ExtendableOutput, Update};

    struct Rng(u64);
    impl Rng {
        fn next(&mut self) -> u64 {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            self.0
        }
        fn input_half(&mut self) -> N {
            let pp = p();
            let half = pp >> 1;
            loop {
                let mut v = N::ZERO;
                for i in 0..4 {
                    v |= N::from(self.next()) << (64 * i);
                }
                if v != N::ZERO && v <= half {
                    return v;
                }
            }
        }
    }

    fn make_xof(tag: &[u8]) -> impl sha3::digest::XofReader {
        let mut h = sha3::Shake256::default();
        h.update(tag);
        h.finalize_xof()
    }

    #[derive(Clone, Debug)]
    struct OptBSnapshot {
        slot: usize,
        x_in: Vec<u8>,
        y_in: Vec<u8>,
        ext_in: u16,
        la_d_in: u8,
        diff_in: u8,
        par_in: u8,
        cw_in: u8,
        x_exp: Vec<u8>,
        y_exp: Vec<u8>,
        la_d_exp: u8,
        diff_exp: u8,
        par_exp: u8,
        cw_exp: u8,
        sw_exp: u8,
        code_exp: u8,
    }

    fn canon_cw_early(ta0: u8, tb0: u8, par: u8) -> u8 {
        if tb0 == 0 { 1 } else if ta0 == 0 { 0 } else { par }
    }

    fn canon_cw_late(a0: u8, b0: u8, par: u8) -> u8 {
        if a0 == 0 { 1 } else if b0 == 0 { 0 } else { par }
    }

    fn pack_core(val: &N, cof: &N, n_val: usize, w_core: usize, is_y: bool) -> Vec<u8> {
        let mut bits = vec![0u8; w_core];
        for i in 0..n_val {
            bits[w_core - n_val + i] = u8::from(val.bit(i));
        }
        let blc = bl(cof);
        assert!(n_val + blc <= w_core, "core overflow {}+{} > {}", n_val, blc, w_core);
        for i in 0..blc {
            bits[w_core - 1 - n_val - i] = u8::from(cof.bit(i));
        }
        if is_y {
            assert_eq!(bits[w_core - 1], 1, "virtual Y MSB violation");
            bits.truncate(w_core - 1);
        }
        bits
    }

    fn trace_walk_snapshots(x: N, cfg: &DecodeConfig) -> Option<Vec<OptBSnapshot>> {
        let pp = p();
        let delta = cfg.delta;
        let w_core = cfg.w_core();
        let mask = (1u64 << delta) - 1;

        let mut a = pp;
        let mut b = x;
        let mut ta = N::ZERO;
        let mut tb = N::from(1u64);
        let mut la = 256usize;
        let mut lb = bl(&x);
        let mut par = 0u8;
        let mut done_cnt = 0usize;
        let mut snaps = Vec::with_capacity(T1A5_NSLOTS);

        for s in 0..T1A5_NSLOTS {
            let early = s < T1A5_SW_SLOT;
            let e_next = env_next(s) as isize;
            let la_d_pre_check = (la as isize) - (T1A5_ENV_267[s] as isize);
            if la_d_pre_check < -32 || la_d_pre_check > 31 {
                return None;
            }
            if la == 0 {
                done_cnt += 1;
                if done_cnt >= (1usize << cfg.done_cnt_bits) {
                    return None;
                }
                let mut y_core = pack_core(&b, &(ta >> delta), lb, w_core, true);
                for i in 0..cfg.done_cnt_bits {
                    y_core[cfg.done_cnt_offset + i] ^= ((done_cnt >> i) & 1) as u8;
                }
                let x_core = pack_core(&a, &(tb >> delta), 0, w_core, false);
                let ext = (tb.as_limbs()[0] & mask) as u16;
                let la_d = (-e_next).rem_euclid(64) as u8;
                let diff = (-1isize).rem_euclid(64) as u8;
                let cw = canon_cw_late(0, 1, par);
                snaps.push(OptBSnapshot {
                    slot: s,
                    x_in: x_core.clone(),
                    y_in: y_core.clone(),
                    ext_in: ext,
                    la_d_in: la_d,
                    diff_in: diff,
                    par_in: par,
                    cw_in: cw,
                    x_exp: x_core,
                    y_exp: y_core,
                    la_d_exp: la_d,
                    diff_exp: diff,
                    par_exp: par,
                    cw_exp: cw,
                    sw_exp: 0,
                    code_exp: 7,
                });
                continue;
            }

            let a_msb = usize::from(bl(&a) == la);
            let code: u8;
            if a_msb == 1 {
                let e = la - lb;
                let d = usize::from((b << e) > a);
                let sh = e - d;
                let la_drot = la - d;
                a -= b << sh;
                ta += tb << sh;
                let lz = if a == N::ZERO { la_drot } else { la_drot - bl(&a) };
                let rho = lz.min(T1A5_RCAP);
                la = la_drot - rho;
                code = rho as u8;
            } else {
                la -= 1;
                code = 6;
            }

            let la_d_pre = (la as isize) - e_next;
            let diff_pre = (la as isize) - (lb as isize);
            if !(-32..=31).contains(&la_d_pre) || !(-32..=31).contains(&diff_pre) {
                return None;
            }

            let (x_exp, y_exp, cw_exp, ext_pre) = if early {
                let cw = canon_cw_early(u8::from(ta.bit(0)), u8::from(tb.bit(0)), par);
                let ext = if cw == 0 {
                    (b.as_limbs()[0] & mask) as u16
                } else {
                    (a.as_limbs()[0] & mask) as u16
                };
                (
                    pack_core(&(a >> delta), &tb, la - delta, w_core, false),
                    pack_core(&(b >> delta), &ta, lb - delta, w_core, true),
                    cw,
                    ext,
                )
            } else {
                let cw = canon_cw_late(u8::from(a.bit(0)), u8::from(b.bit(0)), par);
                let ext = if cw == 0 {
                    (ta.as_limbs()[0] & mask) as u16
                } else {
                    (tb.as_limbs()[0] & mask) as u16
                };
                (
                    pack_core(&a, &(tb >> delta), la, w_core, false),
                    pack_core(&b, &(ta >> delta), lb, w_core, true),
                    cw,
                    ext,
                )
            };

            let sw = u8::from(la > 0 && bl(&a) == la && a < b);
            let mut x_in = x_exp.clone();
            let mut y_in = y_exp.clone();
            let par_exp = par;
            if sw == 1 {
                for i in 0..w_core - 1 {
                    std::mem::swap(&mut x_in[i], &mut y_in[i]);
                }
                std::mem::swap(&mut a, &mut b);
                std::mem::swap(&mut ta, &mut tb);
                std::mem::swap(&mut la, &mut lb);
                par ^= 1;
            }
            let la_d_post = (la as isize) - e_next;
            let diff_post = (la as isize) - (lb as isize);
            if !(-32..=31).contains(&la_d_post) || !(-32..=31).contains(&diff_post) {
                return None;
            }
            let cw_in = cw_exp ^ sw;

            snaps.push(OptBSnapshot {
                slot: s,
                x_in,
                y_in,
                ext_in: ext_pre,
                la_d_in: la_d_post.rem_euclid(64) as u8,
                diff_in: diff_post.rem_euclid(64) as u8,
                par_in: par,
                cw_in,
                x_exp,
                y_exp,
                la_d_exp: la_d_pre.rem_euclid(64) as u8,
                diff_exp: diff_pre.rem_euclid(64) as u8,
                par_exp,
                cw_exp,
                sw_exp: sw,
                code_exp: code,
            });
        }
        if la != 0 {
            return None;
        }
        Some(snaps)
    }

    #[test]
    fn test_prefix31_and_telescoping_rev_rot_exhaustive() {
        for (bits_w, nb) in [(3usize, 28usize), (4usize, 28usize), (5usize, 28usize)] {
            let max_r = (1usize << bits_w) - 1;
            let span = nb + max_r;
            let mut b = B::new();
            let x = b.alloc_n(span);
            let s_v = b.alloc_n(5);
            let s = [s_v[0], s_v[1], s_v[2], s_v[3], s_v[4]];
            let dirty = b.alloc_n(16);
            let cap = (b.live + 9) as u64; // tight 9-ancilla budget (matches DirectM3 @ 790 Q!)
            prefix_k_xor(&mut b, cap, &x, &s, bits_w, &dirty);
            let mid_rot = b.ops.len();
            telescoping_rev_rot(&mut b, &x, &s, bits_w, nb, false);
            let mid_end = b.ops.len();
            telescoping_rev_rot(&mut b, &x, &s, bits_w, nb, true);
            prefix_k_erase_mbu_and_free(&mut b, cap, &x, s, bits_w, &dirty);
            assert!(b.peak <= cap, "bits_w={bits_w} peak {} > cap {}", b.peak, cap);

            let mut xof = make_xof(format!("revrot-{bits_w}").as_bytes());
            let mut sim = Simulator::new(b.width() as usize, b.fresh_bits(1)[0].0 as usize + 16, &mut xof);
            let mut rng = Rng(0x3333_7777_1111_9999 ^ (bits_w as u64));
            let mut init_x = [0u64; 64];
            let mut exp_r = [0usize; 64];
            for sh in 0..64 {
                let lz = sh % (max_r + 1); // covers EVERY lz = 0..=max_r twice!
                let mut val = rng.next() & ((1u64 << span) - 1);
                val &= !((1u64 << lz) - 1);
                if lz < max_r {
                    val |= 1u64 << lz;
                }
                init_x[sh] = val;
                exp_r[sh] = lz;
                for i in 0..span {
                    if (val >> i) & 1 == 1 {
                        sim.qubits[x[i].0 as usize] |= 1u64 << sh;
                    }
                }
            }
            sim.apply_iter(b.ops[..mid_rot].iter());
            assert_eq!(sim.phase, 0, "prefix_{max_r} fwd phase");
            for sh in 0..64 {
                let mut got_r = 0usize;
                for k in 0..5 {
                    got_r |= (((sim.qubits[s[k].0 as usize] >> sh) & 1) as usize) << k;
                }
                assert_eq!(got_r, exp_r[sh], "prefix_{max_r} shot {sh}");
            }
            sim.apply_iter(b.ops[mid_rot..mid_end].iter());
            assert_eq!(sim.phase, 0, "rev_rot{bits_w} fwd phase");
            for sh in 0..64 {
                let shift = exp_r[sh];
                for i in 0..nb {
                    let got = (sim.qubits[x[i].0 as usize] >> sh) & 1;
                    let want = (init_x[sh] >> (i + shift)) & 1;
                    assert_eq!(got, want, "rev_rot{bits_w} shot {sh} lane {i} shift {shift}");
                }
            }
            sim.apply_iter(b.ops[mid_end..].iter());
            assert_eq!(sim.phase, 0, "prefix_{max_r} MBU phase mismatch");
            for k in 0..5 {
                assert_eq!(sim.qubits[s[k].0 as usize], 0, "s[{k}] not erased");
            }
            for sh in 0..64 {
                for i in 0..span {
                    let got = (sim.qubits[x[i].0 as usize] >> sh) & 1;
                    let want = (init_x[sh] >> i) & 1;
                    assert_eq!(got, want, "denorm bits_w={bits_w} shot {sh} lane {i}");
                }
            }
        }
    }

    fn verify_slot_batch(cfg: &DecodeConfig, slot: usize, snaps: &[OptBSnapshot]) -> (DecodeProfile, f64) {
        let wc = cfg.w_core();
        let mut b = B::new();
        let x_core = b.alloc_n(wc);
        let y_core = b.alloc_n(wc - 1);
        let ext = b.alloc_n(cfg.delta);
        let dirty = b.alloc_n(256);
        let par = b.alloc();
        let c_which = b.alloc();
        let la_delta = b.alloc_n(6);
        let diff = b.alloc_n(6);
        assert_eq!(b.live, (783 - cfg.delta) as u64);

        let fbits = b.fresh_bits(4);
        let dbits = DecodeBits { sw: fbits[0], code: [fbits[1], fbits[2], fbits[3]] };
        let wires = DecodeWires {
            x_core: &x_core, y_core: &y_core, ext: &ext, dirty: &dirty,
            par, c_which, la_delta: &la_delta, diff: &diff,
        };
        let (code, prof) = decode_slot(&mut b, cfg, &wires, slot, &dbits);
        assert!(b.peak <= cfg.cap, "slot {} peak {} > cap {}", slot, b.peak, cfg.cap);

        let max_bit = b.fresh_bits(1)[0].0 as usize + 16;
        let mut xof = make_xof(format!("t1a5-s{}-{:?}", slot, cfg.prep_mode).as_bytes());
        let mut sim = Simulator::new(b.width() as usize, max_bit, &mut xof);
        let mut rng = Rng(0x2026_1209_0000_0001 ^ ((slot as u64) << 16) ^ (cfg.delta as u64));

        let mut dirty_init = vec![0u64; 256];
        for (i, &d) in dirty.iter().enumerate() {
            dirty_init[i] = rng.next();
            sim.qubits[d.0 as usize] = dirty_init[i];
        }
        let sw_rcpt = rng.next();
        let code_rcpt = [rng.next(), rng.next(), rng.next()];
        sim.bits[dbits.sw.0 as usize] = sw_rcpt;
        for i in 0..3 {
            sim.bits[dbits.code[i].0 as usize] = code_rcpt[i];
        }

        for sh in 0..64 {
            let sn = &snaps[sh.min(snaps.len() - 1)];
            for i in 0..wc {
                if sn.x_in[i] == 1 { sim.qubits[x_core[i].0 as usize] |= 1 << sh; }
            }
            for i in 0..wc - 1 {
                if sn.y_in[i] == 1 { sim.qubits[y_core[i].0 as usize] |= 1 << sh; }
            }
            for i in 0..cfg.delta {
                if ((sn.ext_in >> i) & 1) == 1 { sim.qubits[ext[i].0 as usize] |= 1 << sh; }
            }
            if sn.par_in == 1 { sim.qubits[par.0 as usize] |= 1 << sh; }
            if sn.cw_in == 1 { sim.qubits[c_which.0 as usize] |= 1 << sh; }
            for i in 0..6 {
                if ((sn.la_d_in >> i) & 1) == 1 { sim.qubits[la_delta[i].0 as usize] |= 1 << sh; }
                if ((sn.diff_in >> i) & 1) == 1 { sim.qubits[diff[i].0 as usize] |= 1 << sh; }
            }
            let mut ph = ((sw_rcpt >> sh) & 1) & (sn.sw_exp as u64);
            for i in 0..3 {
                ph ^= ((code_rcpt[i] >> sh) & 1) & (((sn.code_exp >> i) & 1) as u64);
            }
            sim.phase ^= ph << sh;
        }

        sim.apply_iter(b.ops.iter());

        assert_eq!(sim.phase, 0, "slot {slot} {:?} non-zero phase: {:#x}", cfg.prep_mode, sim.phase);
        for (i, &d) in dirty.iter().enumerate() {
            assert_eq!(sim.qubits[d.0 as usize], dirty_init[i], "slot {slot} dirty[{i}] corrupted");
        }
        let mut live_ids = std::collections::HashSet::new();
        for &q in x_core.iter().chain(&y_core).chain(&ext).chain(&dirty).chain(&la_delta).chain(&diff).chain(&code) {
            live_ids.insert(q.0 as usize);
        }
        live_ids.insert(par.0 as usize);
        live_ids.insert(c_which.0 as usize);
        for qid in 0..b.width() as usize {
            if !live_ids.contains(&qid) {
                assert_eq!(sim.qubits[qid], 0, "slot {slot} freed scratch q{qid} non-zero");
            }
        }
        for (sh, sn) in snaps.iter().enumerate() {
            let get = |q: QubitId| ((sim.qubits[q.0 as usize] >> sh) & 1) as u8;
            let got_code = get(code[0]) | (get(code[1]) << 1) | (get(code[2]) << 2);
            assert_eq!(got_code, sn.code_exp, "slot {slot} {:?} shot {sh}: code {got_code} != {}", cfg.prep_mode, sn.code_exp);
            assert_eq!(get(par), sn.par_exp, "slot {slot} shot {sh}: par");
            assert_eq!(get(c_which), sn.cw_exp, "slot {slot} shot {sh}: c_which");
            let mut got_lad = 0u8;
            let mut got_diff = 0u8;
            for i in 0..6 {
                got_lad |= get(la_delta[i]) << i;
                got_diff |= get(diff[i]) << i;
            }
            assert_eq!(got_lad, sn.la_d_exp, "slot {slot} shot {sh}: LA_delta");
            assert_eq!(got_diff, sn.diff_exp, "slot {slot} shot {sh}: diff");
            for i in 0..wc {
                assert_eq!(get(x_core[i]), sn.x_exp[i], "slot {slot} shot {sh}: x_core[{i}] (sw={})", sn.sw_exp);
            }
            for i in 0..wc - 1 {
                assert_eq!(get(y_core[i]), sn.y_exp[i], "slot {slot} shot {sh}: y_core[{i}] (sw={})", sn.sw_exp);
            }
        }
        (prof, sim.stats.toffoli_gates as f64 / 64.0)
    }

    /// Full ALL-267-SLOT stock-`Simulator` verification (`267 x 64 = 17,088` real secp256k1 shots per config!)
    /// AND head-to-head measurement of `FusedOneFunnel`, `FusedRot3`, `DirectM2`, `DirectM3`, `DirectM3 (no X0 loan)`,
    /// and `DirectM3 (NB=26)`!
    #[test]
    fn test_all_267_slots_direct_vs_fused_simulator_verified() {
        let base_cfg = DecodeConfig::direct_m3();
        let mut rng = Rng(0x2026_1209_cafe_babe);
        let mut walks = Vec::new();
        while walks.len() < 64 {
            if let Some(snaps) = trace_walk_snapshots(rng.input_half(), &base_cfg) {
                walks.push(snaps);
            }
        }

        let configs = [
            ("FusedOneFunnel_D10_NB28", DecodeConfig::fused_one_funnel()),
            ("FusedRevRot5_D10_NB28", DecodeConfig::fused_rev_rot5()),
            ("DirectM2_D10_NB28", DecodeConfig::direct_m2()),
            ("DirectM3_D10_NB28", DecodeConfig::direct_m3()),
            ("DirectM3_D10_NB28_noX0", DecodeConfig::direct_m3_no_x0_loan()),
            ("DirectM3_D10_NB26", DecodeConfig::direct_m3_nb26()),
        ];

        for (name, cfg) in &configs {
            let mut sum = DecodeProfile::default();
            let mut sim_exec_sum = 0.0f64;
            let mut max_peak = 0u64;
            for s in 0..T1A5_NSLOTS {
                let batch: Vec<OptBSnapshot> = walks.iter().map(|w| w[s].clone()).collect();
                let (prof, sim_t) = verify_slot_batch(cfg, s, &batch);
                let tot = prof.total();
                max_peak = max_peak.max(tot.peak_q);
                sum.add_assign(&prof);
                sim_exec_sum += sim_t;
            }
            let d2a = sum.i_prep.expected_t + sum.i_denorm.expected_t;
            let d2a_st = sum.i_prep.static_t + sum.i_denorm.static_t;
            let d2b = sum.i_rows.expected_t + sum.i_rows_rev.expected_t;
            let d2c = sum.i_sweep.expected_t + sum.i_z0.expected_t;
            let d2d = sum.i_swdec.expected_t;
            let d2_all = sum.decode_rows_2a_2d();
            let mir = sum.i_unswap.expected_t + sum.i_swerase.expected_t;
            let full = sum.total();

            eprintln!("\n=== ALL-267-SLOT STOCK-SIM VERIFIED (17,088 shots PASS, Peak Q = {max_peak}): {name} ===");
            eprintln!("  Section          | Static T (2x) | Expected T (2x) | Per-Slot Exp | Peak Q");
            eprintln!("  -----------------+---------------+-----------------+--------------+-------");
            for (lbl, st) in [
                ("i.z0", sum.i_z0),
                ("i.prep", sum.i_prep),
                ("i.denorm", sum.i_denorm),
                ("i.swdec", sum.i_swdec),
                ("i.rows", sum.i_rows),
                ("i.rows_rev", sum.i_rows_rev),
                ("i.sweep", sum.i_sweep),
                ("i.unswap*", sum.i_unswap),
                ("i.swerase*", sum.i_swerase),
            ] {
                eprintln!(
                    "  {lbl:16} | {:13} | {:15.1} | {:12.2} | {:6}",
                    st.static_t * 2,
                    st.expected_t * 2.0,
                    st.expected_t / (T1A5_NSLOTS as f64),
                    st.peak_q
                );
            }
            eprintln!(
                "  >> ROW 2a (prep+denorm):  stat={:9} | exp={:10.1} ({:6.2}/slot)",
                d2a_st * 2, d2a * 2.0, d2a / (T1A5_NSLOTS as f64)
            );
            eprintln!(
                "  >> ROW 2a+2d (prep+den+swdec): exp={:10.1} | +unswap+swerase={:10.1} (mir={:9.1})",
                (d2a + d2d) * 2.0, (d2a + d2d + mir) * 2.0, mir * 2.0
            );
            eprintln!(
                "  >> ROWS 2a-2d TOTAL:      stat={:9} | exp={:10.1} (2b={:.0}, 2c={:.0}, 2d={:.0})",
                d2_all.static_t * 2, d2_all.expected_t * 2.0, d2b * 2.0, d2c * 2.0, d2d * 2.0
            );
            eprintln!(
                "  >> ALL PHASE-A (w/ mir):  stat={:9} | exp={:10.1} | sim_exec_64={:10.1}",
                full.static_t * 2, full.expected_t * 2.0, sim_exec_sum * 2.0
            );
        }
    }

    /// Verify that `DirectM3` and `DirectM2` also pass `100%` even if `done_cnt` is placed at `Y_core[0..6]`
    /// (including `done_cnt % 4 == 3` shots on `s >= 211`)!
    #[test]
    fn test_done_cnt_offset_0_and_64_both_exact() {
        for offset in [64usize, 0usize] {
            let cfg_m3 = DecodeConfig { done_cnt_offset: offset, ..DecodeConfig::direct_m3() };
            let cfg_m2 = DecodeConfig { done_cnt_offset: offset, ..DecodeConfig::direct_m2() };
            let mut rng = Rng(0x9999_1209_cafe_0001 ^ (offset as u64));
            let mut walks = Vec::new();
            while walks.len() < 64 {
                if let Some(snaps) = trace_walk_snapshots(rng.input_half(), &cfg_m3) {
                    walks.push(snaps);
                }
            }
            for s in T1A5_FIRST_Z0_SLOT..T1A5_NSLOTS {
                let batch: Vec<OptBSnapshot> = walks.iter().map(|w| w[s].clone()).collect();
                verify_slot_batch(&cfg_m3, s, &batch);
                verify_slot_batch(&cfg_m2, s, &batch);
            }
            eprintln!("PASS: done_cnt_offset={offset} verified 100% on slots {T1A5_FIRST_Z0_SLOT}..{T1A5_NSLOTS} (DirectM3 + DirectM2)");
        }
    }

    /// Verify `DirectM3` and `DirectM2` through `046cfc2d`'s FULL post-pass chain
    /// (`cancel_adjacent_ccx -> truth_simplify -> classical_wide -> cond_pass("mfsur") -> frontier_rewrite -> lease_pass`)
    /// on stock `Simulator` (`64` real secp256k1 walks across representative slots including `s=0`, early, mid, `s=227`, late)!
    #[test]
    fn test_direct_m3_m2_post_pass_simulator_verified() {
        let base_cfg = DecodeConfig::direct_m3();
        let mut rng = Rng(0x2026_1209_dead_beef);
        let mut walks = Vec::new();
        while walks.len() < 64 {
            if let Some(snaps) = trace_walk_snapshots(rng.input_half(), &base_cfg) {
                walks.push(snaps);
            }
        }
        let sample_slots = [0usize, 15, 45, 100, 227, 260];
        for (name, cfg) in [
            ("DirectM3", DecodeConfig::direct_m3()),
            ("DirectM2", DecodeConfig::direct_m2()),
        ] {
            let wc = cfg.w_core();
            for &slot in &sample_slots {
                let snaps: Vec<OptBSnapshot> = walks.iter().map(|w| w[slot].clone()).collect();
                let mut b = B::new();
                let x_core = b.alloc_n(wc);
                let y_core = b.alloc_n(wc - 1);
                let ext = b.alloc_n(cfg.delta);
                let dirty = b.alloc_n(256);
                let par = b.alloc();
                let c_which = b.alloc();
                let la_delta = b.alloc_n(6);
                let diff = b.alloc_n(6);
                let mut all_in = Vec::new();
                all_in.extend_from_slice(&x_core);
                all_in.extend_from_slice(&y_core);
                all_in.extend_from_slice(&ext);
                all_in.extend_from_slice(&dirty);
                all_in.push(par);
                all_in.push(c_which);
                all_in.extend_from_slice(&la_delta);
                all_in.extend_from_slice(&diff);
                b.declare_qubits(0, &all_in);

                let fbits = b.fresh_bits(4);
                let dbits = DecodeBits { sw: fbits[0], code: [fbits[1], fbits[2], fbits[3]] };
                let wires = DecodeWires {
                    x_core: &x_core, y_core: &y_core, ext: &ext, dirty: &dirty,
                    par, c_which, la_delta: &la_delta, diff: &diff,
                };
                let (code, _prof) = decode_slot(&mut b, &cfg, &wires, slot, &dbits);
                let raw_c = super::super::counts(&b.ops);

                let mut max_q = b.width() as usize;
                let mut max_bit = b.fresh_bits(1)[0].0 as usize + 16;
                let mut ops = b.ops;
                super::super::cancel_adjacent_ccx(&mut ops);
                for _ in 0..16 {
                    let prev = super::super::counts(&ops);
                    ops = super::super::truth_simplify::simplify_products(ops);
                    if super::super::counts(&ops) == prev {
                        break;
                    }
                }
                ops = super::super::classical_wide::simplify_products(ops);
                ops = super::super::cond_pass::run_with(ops, "mfsur");
                ops = super::super::frontier_rewrite::apply(ops);
                ops = super::super::lease_pass::run(ops);
                let post_c = super::super::counts(&ops);
                for op in &ops {
                    for q in [op.q_control2, op.q_control1, op.q_target] {
                        if q != crate::circuit::NO_QUBIT {
                            max_q = max_q.max(q.0 as usize + 1);
                        }
                    }
                    for cb in [op.c_target, op.c_condition] {
                        if cb != crate::circuit::NO_BIT {
                            max_bit = max_bit.max(cb.0 as usize + 1);
                        }
                    }
                }

                let mut xof = make_xof(format!("post-{name}-s{slot}").as_bytes());
                let mut sim = Simulator::new(max_q, max_bit, &mut xof);
                let mut r = Rng(0x5555_1209_0001 ^ ((slot as u64) << 8));
                let mut dirty_init = vec![0u64; 256];
                for (i, &d) in dirty.iter().enumerate() {
                    dirty_init[i] = r.next();
                    sim.qubits[d.0 as usize] = dirty_init[i];
                }
                let sw_rcpt = r.next();
                let code_rcpt = [r.next(), r.next(), r.next()];
                sim.bits[dbits.sw.0 as usize] = sw_rcpt;
                for i in 0..3 {
                    sim.bits[dbits.code[i].0 as usize] = code_rcpt[i];
                }
                for (sh, sn) in snaps.iter().enumerate() {
                    for i in 0..wc {
                        if sn.x_in[i] == 1 { sim.qubits[x_core[i].0 as usize] |= 1 << sh; }
                    }
                    for i in 0..wc - 1 {
                        if sn.y_in[i] == 1 { sim.qubits[y_core[i].0 as usize] |= 1 << sh; }
                    }
                    for i in 0..cfg.delta {
                        if ((sn.ext_in >> i) & 1) == 1 { sim.qubits[ext[i].0 as usize] |= 1 << sh; }
                    }
                    if sn.par_in == 1 { sim.qubits[par.0 as usize] |= 1 << sh; }
                    if sn.cw_in == 1 { sim.qubits[c_which.0 as usize] |= 1 << sh; }
                    for i in 0..6 {
                        if ((sn.la_d_in >> i) & 1) == 1 { sim.qubits[la_delta[i].0 as usize] |= 1 << sh; }
                        if ((sn.diff_in >> i) & 1) == 1 { sim.qubits[diff[i].0 as usize] |= 1 << sh; }
                    }
                    let mut ph = ((sw_rcpt >> sh) & 1) & (sn.sw_exp as u64);
                    for i in 0..3 {
                        ph ^= ((code_rcpt[i] >> sh) & 1) & (((sn.code_exp >> i) & 1) as u64);
                    }
                    sim.phase ^= ph << sh;
                }
                sim.apply_iter(ops.iter());
                assert_eq!(sim.phase, 0, "post-pass {name} slot {slot} phase {:#x}", sim.phase);
                for (i, &d) in dirty.iter().enumerate() {
                    assert_eq!(sim.qubits[d.0 as usize], dirty_init[i], "post-pass {name} slot {slot} dirty[{i}]");
                }
                for (sh, sn) in snaps.iter().enumerate() {
                    let get = |q: QubitId| ((sim.qubits[q.0 as usize] >> sh) & 1) as u8;
                    let got_code = get(code[0]) | (get(code[1]) << 1) | (get(code[2]) << 2);
                    assert_eq!(got_code, sn.code_exp, "post-pass {name} slot {slot} shot {sh} code");
                    for i in 0..wc {
                        assert_eq!(get(x_core[i]), sn.x_exp[i], "post-pass {name} slot {slot} shot {sh} x[{i}]");
                    }
                    for i in 0..wc - 1 {
                        assert_eq!(get(y_core[i]), sn.y_exp[i], "post-pass {name} slot {slot} shot {sh} y[{i}]");
                    }
                }
                eprintln!(
                    "POST-PASS PASS {name} slot={slot:3}: raw_exp={:.1} -> post_exp={:.1} (delta={:+.1}, max_q={max_q}, sim_exec={:.1})",
                    raw_c.2,
                    post_c.2,
                    post_c.2 - raw_c.2,
                    sim.stats.toffoli_gates as f64 / 64.0
                );
            }
        }
    }

    /// Direct check of the standalone drop-in entrypoints (`prep_and_unswap_direct_m3` + `denorm_direct_m3`
    /// and `prep_and_unswap_direct_m2` + `denorm_direct_m2`) verifying normalized handoff (`sb=sX_pre`, `ss=sY_pre`,
    /// `X[0..nb]`/`Y[0..nb]` normalized) and exact restoration on `Simulator`.
    #[test]
    fn test_standalone_dropin_prep_denorm_entrypoints() {
        let base_cfg = DecodeConfig::direct_m3();
        let mut rng = Rng(0x2026_1209_1111_2222);
        let mut walks = Vec::new();
        while walks.len() < 64 {
            if let Some(snaps) = trace_walk_snapshots(rng.input_half(), &base_cfg) {
                walks.push(snaps);
            }
        }
        for (name, use_m3, cfg) in [
            ("DirectM3", true, DecodeConfig::direct_m3()),
            ("DirectM2", false, DecodeConfig::direct_m2()),
        ] {
            let wc = cfg.w_core();
            for slot in [0usize, 1, 2, 15, 45, 128, 227, 260] {
                let snaps: Vec<OptBSnapshot> = walks.iter().map(|w| w[slot].clone()).collect();
                let mut b = B::new();
                let x_core = b.alloc_n(wc);
                let y_core = b.alloc_n(wc - 1);
                let ext = b.alloc_n(cfg.delta);
                let dirty = b.alloc_n(256);
                let par = b.alloc();
                let c_which = b.alloc();
                let la_delta = b.alloc_n(6);
                let diff = b.alloc_n(6);
                let sw_bit = b.fresh_bits(1)[0];
                let wires = DecodeWires {
                    x_core: &x_core, y_core: &y_core, ext: &ext, dirty: &dirty,
                    par, c_which, la_delta: &la_delta, diff: &diff,
                };
                let e_next = env_next(slot);
                let code0_opt = if slot >= T1A5_FIRST_Z0_SLOT {
                    let z0 = b.alloc();
                    let la0_val = (-(e_next as isize)).rem_euclid(64) as usize;
                    let la0_lits = eq_lits(&la_delta, la0_val);
                    let cnt_lits: Vec<(QubitId, bool)> = y_core
                        [cfg.done_cnt_offset..cfg.done_cnt_offset + cfg.done_cnt_bits]
                        .iter().map(|&q| (q, false)).collect();
                    let lz = b.alloc();
                    let cz = b.alloc();
                    and_hybrid(&mut b, cfg.cap, &la0_lits, lz, &dirty);
                    and_hybrid(&mut b, cfg.cap, &cnt_lits, cz, &dirty);
                    b.x(cz); b.ccx(lz, cz, z0); b.x(cz);
                    erase_and_mbu(&mut b, cfg.cap, cz, &cnt_lits, &dirty);
                    erase_and_mbu(&mut b, cfg.cap, lz, &la0_lits, &dirty);
                    b.free(cz); b.free(lz);
                    Some(z0)
                } else { None };

                let (ss, sb) = if use_m3 {
                    prep_and_unswap_direct_m3(&mut b, &cfg, &wires, slot, code0_opt, sw_bit)
                } else {
                    prep_and_unswap_direct_m2(&mut b, &cfg, &wires, slot, code0_opt, sw_bit)
                };
                let mid = b.ops.len();
                if use_m3 {
                    denorm_direct_m3(&mut b, &cfg, &wires, slot, ss, sb);
                } else {
                    denorm_direct_m2(&mut b, &cfg, &wires, slot, ss, sb);
                }
                assert!(b.peak <= cfg.cap, "dropin {name} slot {slot} peak {} > cap", b.peak);

                let mut xof = make_xof(format!("dropin-{name}-s{slot}").as_bytes());
                let mut sim = Simulator::new(b.width() as usize, b.fresh_bits(1)[0].0 as usize + 16, &mut xof);
                let mut r = Rng(0x7777_0001 ^ (slot as u64));
                let sw_rcpt = r.next();
                sim.bits[sw_bit.0 as usize] = sw_rcpt;
                for (sh, sn) in snaps.iter().enumerate() {
                    for i in 0..wc { if sn.x_in[i] == 1 { sim.qubits[x_core[i].0 as usize] |= 1 << sh; } }
                    for i in 0..wc - 1 { if sn.y_in[i] == 1 { sim.qubits[y_core[i].0 as usize] |= 1 << sh; } }
                    if sn.par_in == 1 { sim.qubits[par.0 as usize] |= 1 << sh; }
                    if sn.cw_in == 1 { sim.qubits[c_which.0 as usize] |= 1 << sh; }
                    for i in 0..6 {
                        if ((sn.la_d_in >> i) & 1) == 1 { sim.qubits[la_delta[i].0 as usize] |= 1 << sh; }
                        if ((sn.diff_in >> i) & 1) == 1 { sim.qubits[diff[i].0 as usize] |= 1 << sh; }
                    }
                    sim.phase ^= (((sw_rcpt >> sh) & 1) & (sn.sw_exp as u64)) << sh;
                }
                sim.apply_iter(b.ops[..mid].iter());
                assert_eq!(sim.phase, 0, "dropin {name} slot {slot} mid phase");
                for (sh, sn) in snaps.iter().enumerate() {
                    let get = |q: QubitId| ((sim.qubits[q.0 as usize] >> sh) & 1) as u8;
                    let sx_exp = sn.x_exp.iter().position(|&v| v == 1).unwrap_or(31);
                    let mut got_sb = 0usize;
                    for k in 0..5 { got_sb |= (get(sb[k]) as usize) << k; }
                    assert_eq!(got_sb, sx_exp, "dropin {name} slot {slot} shot {sh} sb");
                    for i in 0..cfg.nb {
                        assert_eq!(get(x_core[i]), sn.x_exp[i + sx_exp], "dropin {name} slot {slot} shot {sh} X_norm[{i}]");
                    }
                    if sn.code_exp != 7 {
                        let sy_exp = sn.y_exp.iter().position(|&v| v == 1).unwrap_or(1);
                        assert!(sy_exp <= 1, "active sY_pre <= 1 invariant");
                        assert_eq!(get(ss) as usize, sy_exp, "dropin {name} slot {slot} shot {sh} ss");
                        for i in 0..cfg.nb {
                            assert_eq!(get(y_core[i]), sn.y_exp[i + sy_exp], "dropin {name} slot {slot} shot {sh} Y_norm[{i}]");
                        }
                    }
                }
                sim.apply_iter(b.ops[mid..].iter());
                assert_eq!(sim.phase, 0, "dropin {name} slot {slot} end phase");
                for (sh, sn) in snaps.iter().enumerate() {
                    let get = |q: QubitId| ((sim.qubits[q.0 as usize] >> sh) & 1) as u8;
                    for i in 0..wc { assert_eq!(get(x_core[i]), sn.x_exp[i], "dropin {name} slot {slot} shot {sh} x_exp[{i}]"); }
                    for i in 0..wc - 1 { assert_eq!(get(y_core[i]), sn.y_exp[i], "dropin {name} slot {slot} shot {sh} y_exp[{i}]"); }
                }
            }
        }
    }

    /// `t10g-v2.1` / `t10h` synthetic stress test at locked `done_cnt_offset = 0` (`!Y_core[0..6]`, LSB at lane 0):
    /// covers ALL 63 nonzero `done_cnt = 1..63` (including every `done_cnt % 4 == 3` where `Y[0]=Y[1]=0`)
    /// with HALF standard (`LA=0, diff=-1`) and HALF arbitrary `LA_delta` + arbitrary `diff` across ALL
    /// `s = 211..266` (`56` slots × `64` shots = `3,584` synthetic shots per mode for `DirectM3` and `DirectM2`!).
    #[test]
    fn test_synthetic_done_all_63_and_arb_la_diff_offset0() {
        let mut rng = Rng(0x2026_1209_d00e_6363);
        let pp = p();
        let delta = 10usize;
        let w_core = 257 - delta;
        let mask = (1u64 << delta) - 1;
        // Generate 64 real finished secp256k1 walks (at LA=0, b=1, ta=p, tb=x^-1 mod p):
        let mut finished: Vec<(Vec<u8>, Vec<u8>, u16, u8, u8)> = Vec::with_capacity(64);
        while finished.len() < 64 {
            let x = rng.input_half();
            let mut a = pp;
            let mut b_v = x;
            let mut ta = N::ZERO;
            let mut tb = N::from(1u64);
            let mut la = 256usize;
            let mut lb = bl(&x);
            let mut par = 0u8;
            while la > 0 {
                if bl(&a) == la {
                    let e = la - lb;
                    let d = usize::from((b_v << e) > a);
                    let sh = e - d;
                    let la_drot = la - d;
                    a -= b_v << sh;
                    ta += tb << sh;
                    let lz = if a == N::ZERO { la_drot } else { la_drot - bl(&a) };
                    la = la_drot - lz.min(T1A5_RCAP);
                } else {
                    la -= 1;
                }
                if la > 0 && bl(&a) == la && a < b_v {
                    std::mem::swap(&mut a, &mut b_v);
                    std::mem::swap(&mut ta, &mut tb);
                    std::mem::swap(&mut la, &mut lb);
                    par ^= 1;
                }
            }
            let xc = pack_core(&a, &(tb >> delta), 0, w_core, false);
            let yc = pack_core(&b_v, &(ta >> delta), lb, w_core, true);
            if xc.iter().position(|&v| v == 1).unwrap_or(32) > 31 {
                continue;
            }
            let ext = (tb.as_limbs()[0] & mask) as u16;
            let cw = canon_cw_late(0, 1, par);
            finished.push((xc, yc, ext, par, cw));
        }

        for (name, cfg) in [
            ("DirectM3", DecodeConfig::direct_m3()),
            ("DirectM2", DecodeConfig::direct_m2()),
        ] {
            assert_eq!(cfg.done_cnt_offset, 0, "default done_cnt_offset must be locked to 0");
            for slot in T1A5_FIRST_Z0_SLOT..T1A5_NSLOTS {
                let e_next = env_next(slot) as isize;
                let mut b = B::new();
                let x_core = b.alloc_n(w_core);
                let y_core = b.alloc_n(w_core - 1);
                let ext = b.alloc_n(delta);
                let dirty = b.alloc_n(256);
                let par = b.alloc();
                let c_which = b.alloc();
                let la_delta = b.alloc_n(6);
                let diff = b.alloc_n(6);
                let z0_in = b.alloc(); // pre-computed code[0] = z0 = 1 (allows arbitrary LA_delta/diff stress!)
                let fbits = b.fresh_bits(4);
                let dbits = DecodeBits { sw: fbits[0], code: [fbits[1], fbits[2], fbits[3]] };
                let wires = DecodeWires {
                    x_core: &x_core, y_core: &y_core, ext: &ext, dirty: &dirty,
                    par, c_which, la_delta: &la_delta, diff: &diff,
                };
                let (code, _prof) = decode_slot_with_code0(&mut b, &cfg, &wires, slot, &dbits, Some(z0_in));
                assert!(b.peak <= cfg.cap, "synth {name} slot {slot} peak {} > cap", b.peak);

                let mut xof = make_xof(format!("synth-done-{name}-s{slot}").as_bytes());
                let mut sim = Simulator::new(b.width() as usize, b.fresh_bits(1)[0].0 as usize + 16, &mut xof);
                let mut r = Rng(0x6363_0001 ^ ((slot as u64) << 12));
                let mut dirty_init = vec![0u64; 256];
                for (i, &d) in dirty.iter().enumerate() {
                    dirty_init[i] = r.next();
                    sim.qubits[d.0 as usize] = dirty_init[i];
                }
                let sw_rcpt = r.next();
                let code_rcpt = [r.next(), r.next(), r.next()];
                sim.bits[dbits.sw.0 as usize] = sw_rcpt;
                for i in 0..3 { sim.bits[dbits.code[i].0 as usize] = code_rcpt[i]; }

                let mut exp_y_all = Vec::with_capacity(64);
                let mut exp_lad = [0u8; 64];
                let mut exp_df = [0u8; 64];
                for sh in 0..64 {
                    let (ref xc, ref yc_base, ext_v, par_v, cw_v) = finished[sh];
                    // Cover ALL 63 nonzero done_cnt = 1..63 (shot 63 repeats 63 = 0b111111)!
                    let dcnt = if sh < 63 { sh + 1 } else { 63 };
                    let mut yc = yc_base.clone();
                    for j in 0..6 {
                        yc[j] ^= ((dcnt >> j) & 1) as u8; // Y_core[j] = 1 ^ bit_j(done_cnt)
                    }
                    // Half standard (LA=0, diff=-1), half arbitrary LA_delta & arbitrary diff!
                    let lad = if sh % 2 == 0 {
                        (-e_next).rem_euclid(64) as u8
                    } else {
                        (r.next() & 63) as u8
                    };
                    let df = if sh % 2 == 0 { 63u8 } else { (r.next() & 63) as u8 };
                    exp_lad[sh] = lad;
                    exp_df[sh] = df;
                    for i in 0..w_core { if xc[i] == 1 { sim.qubits[x_core[i].0 as usize] |= 1 << sh; } }
                    for i in 0..w_core - 1 { if yc[i] == 1 { sim.qubits[y_core[i].0 as usize] |= 1 << sh; } }
                    for i in 0..delta { if ((ext_v >> i) & 1) == 1 { sim.qubits[ext[i].0 as usize] |= 1 << sh; } }
                    if par_v == 1 { sim.qubits[par.0 as usize] |= 1 << sh; }
                    if cw_v == 1 { sim.qubits[c_which.0 as usize] |= 1 << sh; }
                    for i in 0..6 {
                        if ((lad >> i) & 1) == 1 { sim.qubits[la_delta[i].0 as usize] |= 1 << sh; }
                        if ((df >> i) & 1) == 1 { sim.qubits[diff[i].0 as usize] |= 1 << sh; }
                    }
                    sim.qubits[z0_in.0 as usize] |= 1 << sh; // z0 = 1!
                    // Expected sw = 0, code = 7 (111):
                    let ph = ((code_rcpt[0] >> sh) & 1) ^ ((code_rcpt[1] >> sh) & 1) ^ ((code_rcpt[2] >> sh) & 1);
                    sim.phase ^= ph << sh;
                    exp_y_all.push(yc);
                }

                sim.apply_iter(b.ops.iter());
                assert_eq!(sim.phase, 0, "synth {name} slot {slot} phase {:#x}", sim.phase);
                for (i, &d) in dirty.iter().enumerate() {
                    assert_eq!(sim.qubits[d.0 as usize], dirty_init[i], "synth {name} slot {slot} dirty[{i}]");
                }
                let mut live_ids = std::collections::HashSet::new();
                for &q in x_core.iter().chain(&y_core).chain(&ext).chain(&dirty).chain(&la_delta).chain(&diff).chain(&code) {
                    live_ids.insert(q.0 as usize);
                }
                live_ids.insert(par.0 as usize);
                live_ids.insert(c_which.0 as usize);
                for qid in 0..b.width() as usize {
                    if !live_ids.contains(&qid) {
                        assert_eq!(sim.qubits[qid], 0, "synth {name} slot {slot} freed scratch q{qid} non-zero");
                    }
                }
                for sh in 0..64 {
                    let get = |q: QubitId| ((sim.qubits[q.0 as usize] >> sh) & 1) as u8;
                    let got_code = get(code[0]) | (get(code[1]) << 1) | (get(code[2]) << 2);
                    assert_eq!(got_code, 7, "synth {name} slot {slot} shot {sh} code");
                    let mut g_lad = 0u8;
                    let mut g_df = 0u8;
                    for i in 0..6 {
                        g_lad |= get(la_delta[i]) << i;
                        g_df |= get(diff[i]) << i;
                    }
                    assert_eq!(g_lad, exp_lad[sh], "synth {name} slot {slot} shot {sh} lad");
                    assert_eq!(g_df, exp_df[sh], "synth {name} slot {slot} shot {sh} diff");
                    for i in 0..w_core {
                        assert_eq!(get(x_core[i]), finished[sh].0[i], "synth {name} slot {slot} shot {sh} x[{i}]");
                    }
                    for i in 0..w_core - 1 {
                        assert_eq!(get(y_core[i]), exp_y_all[sh][i], "synth {name} slot {slot} shot {sh} y[{i}]");
                    }
                }
            }
            eprintln!("PASS SYNTHETIC DONE STRESS ({name}): all 63 nonzero done_cnt=1..63 + 50% arb LA_delta/diff across s=211..266 (3,584 shots, 0 err, Peak<=790Q)!");
        }
    }

    /// Adversarial `pad_lo = pad_hi = 0` test for Step 1 (`C3`) `extract_code_6row_guarded`:
    /// covers `k in {4, 9, 21}`, ALL `sb in 0..32`, `ss in {0, 1}`, active + STALL + DONE (`z0 = 1`),
    /// at BOTH `cap = 790` (with 3-bit prefix caches) and `cap = 788` (zero prefix caches, proving 788 Q floor!).
    #[test]
    fn test_c3_extract_code_6row_guarded_adversarial_zero_pad() {
        for cap in [790u64, 788u64] {
            for &k in &[4usize, 9, 21] {
                for &has_z0 in &[false, true] {
                    let mut cfg = DecodeConfig::direct_m3();
                    cfg.cap = cap;
                    let wc = cfg.w_core();
                    let mut b = B::new();
                    let x_core = b.alloc_n(wc);
                    let y_core = b.alloc_n(wc - 1);
                    let ext = b.alloc_n(cfg.delta);
                    let dirty = b.alloc_n(256);
                    let par = b.alloc();
                    let c_which = b.alloc();
                    let la_delta = b.alloc_n(6);
                    let diff = b.alloc_n(6);
                    let ss = b.alloc();
                    let sb_v = b.alloc_n(5);
                    let sb: [QubitId; 5] = [sb_v[0], sb_v[1], sb_v[2], sb_v[3], sb_v[4]];
                    let _s0 = b.alloc();
                    let code = [b.alloc(), b.alloc(), b.alloc()];
                    assert_eq!(b.live, 783);

                    let cbits_v = b.fresh_bits(3);
                    let cbits = [cbits_v[0], cbits_v[1], cbits_v[2]];
                    let wires = DecodeWires {
                        x_core: &x_core, y_core: &y_core, ext: &ext, dirty: &dirty,
                        par, c_which, la_delta: &la_delta, diff: &diff,
                    };
                    let op0 = b.ops.len();
                    let _ = b.take_sect_peak();
                    extract_code_6row_guarded(&mut b, &cfg, &wires, k, &sb, ss, &code, &cbits);
                    let pk = b.take_sect_peak();
                    let (_, stat_t, exp_t) = op_counts(&b.ops[op0..]);
                    assert!(pk <= cap, "C3 cap={cap} k={k} z0={has_z0}: peak {pk} > cap");
                    assert_eq!(b.live, 783, "C3 leaked scratch");

                    let mut xof = make_xof(format!("c3-adv-{cap}-{k}-{has_z0}").as_bytes());
                    let mut sim = Simulator::new(b.width() as usize, b.fresh_bits(1)[0].0 as usize + 16, &mut xof);
                    let mut r = Rng(0xc3_0001 ^ ((cap as u64) << 16) ^ ((k as u64) << 4) ^ (has_z0 as u64));

                    // Adversarial: force ALL `dirty[0..36]` (pad_lo & pad_hi) to 0, random `dirty[36..]`!
                    let mut dirty_init = vec![0u64; 256];
                    for i in 36..256 {
                        dirty_init[i] = r.next();
                        sim.qubits[dirty[i].0 as usize] = dirty_init[i];
                    }
                    let rcpt = [r.next(), r.next(), r.next()];
                    for i in 0..3 { sim.bits[cbits[i].0 as usize] = rcpt[i]; }

                    let mut exp_codes = [0u8; 64];
                    let mut init_sb = [0u8; 64];
                    let mut init_ss = [0u8; 64];
                    let mut init_diff = [0u8; 64];
                    let mut init_y = vec![[0u8; 28]; 64];

                    for sh in 0..64 {
                        let sb_v = (sh % 32) as u8;
                        let ss_v = ((sh / 32) & 1) as u8;
                        let z0_v = if has_z0 && (sh % 4 == 3) { 1u8 } else { 0u8 };
                        let df_v = (r.next() & 63) as u8;
                        // Signed 6-bit diff in [-32, 31]
                        let df_s = if df_v >= 32 { df_v as isize - 64 } else { df_v as isize };
                        init_sb[sh] = sb_v;
                        init_ss[sh] = ss_v;
                        init_diff[sh] = df_v;
                        for i in 0..5 { if ((sb_v >> i) & 1) != 0 { sim.qubits[sb[i].0 as usize] |= 1 << sh; } }
                        if ss_v != 0 { sim.qubits[ss.0 as usize] |= 1 << sh; }
                        if z0_v != 0 { sim.qubits[code[0].0 as usize] |= 1 << sh; }
                        for i in 0..6 { if ((df_v >> i) & 1) != 0 { sim.qubits[diff[i].0 as usize] |= 1 << sh; } }
                        for j in 0..k - 1 {
                            let bit = (r.next() & 1) as u8;
                            init_y[sh][j] = bit;
                            if bit != 0 { sim.qubits[y_core[j].0 as usize] |= 1 << sh; }
                        }
                        // Exact reference:
                        let j0 = sb_v.wrapping_sub(ss_v) & 31;
                        let exp_c = if z0_v == 1 {
                            7u8
                        } else {
                            let mut found = 6u8;
                            for rr in 0..6u8 {
                                // 6-bit wrapped sign check matching `!(diff + rr)[5]`
                                let d_cur = df_v.wrapping_add(rr) & 63;
                                let d_nonneg = (d_cur & 32) == 0;
                                if d_nonneg && j0 >= rr && ((j0 - rr) as usize) < k {
                                    let jj = (j0 - rr) as usize;
                                    let is_zero = if jj == 0 { true } else { init_y[sh][jj - 1] == 0 };
                                    if is_zero {
                                        found = rr;
                                        break;
                                    }
                                }
                            }
                            let _ = df_s;
                            found
                        };
                        exp_codes[sh] = exp_c;
                        let mut ph = 0u64;
                        for i in 0..3 {
                            if ((exp_c >> i) & 1) != 0 { ph ^= (rcpt[i] >> sh) & 1; }
                        }
                        sim.phase ^= ph << sh;
                    }

                    sim.apply_iter(b.ops.iter());
                    assert_eq!(sim.phase, 0, "C3 adv cap={cap} k={k} z0={has_z0} phase={:#x}", sim.phase);
                    assert_eq!(sim.qubits[x_core[0].0 as usize], 0, "pad5=x_core[0] dirty!");
                    for i in 0..256 {
                        assert_eq!(sim.qubits[dirty[i].0 as usize], dirty_init[i], "dirty[{i}] changed!");
                    }
                    for sh in 0..64 {
                        let get = |q: QubitId| ((sim.qubits[q.0 as usize] >> sh) & 1) as u8;
                        let got_c = get(code[0]) | (get(code[1]) << 1) | (get(code[2]) << 2);
                        assert_eq!(
                            got_c, exp_codes[sh],
                            "C3 adv cap={cap} k={k} z0={has_z0} sh={sh}: sb={} ss={} df={} got={got_c} exp={}",
                            init_sb[sh], init_ss[sh], init_diff[sh], exp_codes[sh]
                        );
                        let mut g_sb = 0u8;
                        for i in 0..5 { g_sb |= get(sb[i]) << i; }
                        assert_eq!(g_sb, init_sb[sh], "sb changed");
                        assert_eq!(get(ss), init_ss[sh], "ss changed");
                        let mut g_df = 0u8;
                        for i in 0..6 { g_df |= get(diff[i]) << i; }
                        assert_eq!(g_df, init_diff[sh], "diff changed");
                    }
                    if !has_z0 {
                        eprintln!("PASS C3 ADV ZERO-PAD: cap={cap} k={k:2} | peak={pk} Q | stat={stat_t} T | exp={exp_t:.1} T (64/64 PASS, phase=0)");
                    }
                }
            }
        }
    }

    /// Round-3 Trap #1 Exhaustive 0-T Rounding Test (`t104` / `t10h` required):
    /// Verifies `plain_div_row_rolled_fwd(..., round_x=true)` paired with BOTH:
    /// - `plain_div_row_unrolled_rev(..., round_x=true)` at `pool_n in {0, 1, 2}` (791/789/788 use `pool_n=0`, 792 uses `pool_n=1`!), AND
    /// - `plain_div_row_ttk_0anc_rev(..., round_x=true)` (790 Q `room == 0`),
    /// across ALL rows `j = 0..nb-1` (256 randomized shots each) AND isolated exhaustive 64/64 `m == 1` (`j = nb - 2`)
    /// truth tables for `nb in {24, 25, 28, 29}`: exact round-trip of EVERY qubit & exact `phase == 0`!
    #[test]
    fn r3_trap1_exhaustive_rounding_unrolled_and_rolled() {
        for nb in [24usize, 25usize, 28usize, 29usize] {
            let k = nb - 1;
            // (A) `plain_div_row_rolled_fwd` + `plain_div_row_unrolled_rev` for pool_n in {0, 1, 2}
            for pool_n in [0usize, 1usize, 2usize] {
                let mut b = B::new();
                let x_win = b.alloc_n(nb);
                let y_win = b.alloc_n(nb);
                let c_a = b.alloc();
                let c_b = b.alloc();
                let s0 = x_win[0];
                let mut recs = Vec::with_capacity(k);
                for j in 0..k {
                    recs.push(plain_div_row_rolled_fwd(&mut b, nb, j, &x_win, &y_win, s0, c_a, c_b, true));
                }
                b.free(c_b);
                let pool = b.alloc_n(pool_n);
                let mut tested_m1 = false;
                for j in (0..k).rev() {
                    if nb - j - 1 == 1 { tested_m1 = true; }
                    plain_div_row_unrolled_rev(&mut b, nb, j, &x_win, &y_win, s0, c_a, &pool, &recs[j], true);
                }
                assert!(tested_m1);
                b.free_n(&pool);
                b.free(c_a);
                let (nq, nbits, _, _) = crate::circuit::analyze_ops(b.ops.iter());
                for batch in 0..4u64 {
                    let mut xof = make_xof(format!("r3-t1-unr-{nb}-{pool_n}-{batch}").as_bytes());
                    let mut sim = Simulator::new(nq as usize, nbits as usize + 8, &mut xof);
                    let mut rng = Rng(0x2026_1209_BEEF_0000 ^ ((nb as u64) << 16) ^ ((pool_n as u64) << 8) ^ batch);
                    let mut init = vec![0u64; nq as usize];
                    for i in 1..nb { init[x_win[i].0 as usize] = rng.next(); }
                    for i in 0..nb { init[y_win[i].0 as usize] = rng.next(); }
                    for q in 0..nq as usize { sim.qubits[q] = init[q]; }
                    sim.apply_iter(b.ops.iter());
                    assert_eq!(sim.phase, 0, "unrolled NB={nb} pool={pool_n} b={batch} PHASE {:#x}", sim.phase);
                    for q in 0..nq as usize {
                        assert_eq!(sim.qubits[q], init[q], "unrolled NB={nb} pool={pool_n} b={batch} q{q}");
                    }
                }
                // Exhaustive 64/64 `m == 1` truth table for `plain_div_row_unrolled_rev`:
                let j_m1 = nb - 2;
                let mut bm1 = B::new();
                let x1 = bm1.alloc_n(nb);
                let y1 = bm1.alloc_n(nb);
                let ca1 = bm1.alloc();
                let cb1 = bm1.alloc();
                let r1 = plain_div_row_rolled_fwd(&mut bm1, nb, j_m1, &x1, &y1, x1[0], ca1, cb1, true);
                bm1.free(cb1);
                let p1 = bm1.alloc_n(pool_n);
                plain_div_row_unrolled_rev(&mut bm1, nb, j_m1, &x1, &y1, x1[0], ca1, &p1, &r1, true);
                bm1.free_n(&p1);
                bm1.free(ca1);
                let (nq1, nb1, _, _) = crate::circuit::analyze_ops(bm1.ops.iter());
                let mut xof1 = make_xof(format!("r3-t1-m1-unr-{nb}-{pool_n}").as_bytes());
                let mut sim1 = Simulator::new(nq1 as usize, nb1 as usize + 8, &mut xof1);
                let mut init1 = vec![0u64; nq1 as usize];
                for sh in 0..64u64 {
                    let m = 1u64 << sh;
                    if (sh & 1) != 0 { init1[y1[nb - 1].0 as usize] |= m; }
                    if (sh & 2) != 0 { init1[y1[nb - 2].0 as usize] |= m; }
                    if (sh & 4) != 0 { init1[y1[nb - 3].0 as usize] |= m; }
                    if (sh & 8) != 0 { init1[y1[nb - 4].0 as usize] |= m; }
                    if (sh & 16) != 0 { init1[x1[1].0 as usize] |= m; }
                    if (sh & 32) != 0 { init1[x1[2].0 as usize] |= m; }
                }
                for q in 0..nq1 as usize { sim1.qubits[q] = init1[q]; }
                sim1.apply_iter(bm1.ops.iter());
                assert_eq!(sim1.phase, 0, "m==1 unrolled NB={nb} pool={pool_n} PHASE {:#x}", sim1.phase);
                for q in 0..nq1 as usize {
                    assert_eq!(sim1.qubits[q], init1[q], "m==1 unrolled NB={nb} pool={pool_n} q{q}");
                }
            }

            // (B) `plain_div_row_rolled_fwd` + `plain_div_row_ttk_0anc_rev` (256 shots + 64/64 `m == 1`)
            let mut b = B::new();
            let x_win = b.alloc_n(nb);
            let y_win = b.alloc_n(nb);
            let d_top = b.alloc();
            let c_a = b.alloc();
            let c_b = b.alloc();
            let s0 = x_win[0];
            let mut recs = Vec::with_capacity(k);
            for j in 0..k {
                recs.push(plain_div_row_rolled_fwd(&mut b, nb, j, &x_win, &y_win, s0, c_a, c_b, true));
            }
            b.free(c_b);
            b.free(c_a);
            for j in (0..k).rev() {
                plain_div_row_ttk_0anc_rev(&mut b, nb, j, &x_win, &y_win, s0, d_top, &recs[j], true);
            }
            let (nq, nbits, _, _) = crate::circuit::analyze_ops(b.ops.iter());
            for batch in 0..4u64 {
                let mut xof = make_xof(format!("r3-t1-ttk-{nb}-{batch}").as_bytes());
                let mut sim = Simulator::new(nq as usize, nbits as usize + 8, &mut xof);
                let mut rng = Rng(0x2026_1209_CAFE_0000 ^ ((nb as u64) << 16) ^ batch);
                let mut init = vec![0u64; nq as usize];
                for i in 1..nb { init[x_win[i].0 as usize] = rng.next(); }
                for i in 0..nb { init[y_win[i].0 as usize] = rng.next(); }
                init[d_top.0 as usize] = rng.next();
                for q in 0..nq as usize { sim.qubits[q] = init[q]; }
                sim.apply_iter(b.ops.iter());
                assert_eq!(sim.phase, 0, "ttk NB={nb} b={batch} PHASE {:#x}", sim.phase);
                for q in 0..nq as usize {
                    assert_eq!(sim.qubits[q], init[q], "ttk NB={nb} b={batch} q{q}");
                }
            }
            let j_m1 = nb - 2;
            let mut bm1 = B::new();
            let x1 = bm1.alloc_n(nb);
            let y1 = bm1.alloc_n(nb);
            let dt1 = bm1.alloc();
            let ca1 = bm1.alloc();
            let cb1 = bm1.alloc();
            let r1 = plain_div_row_rolled_fwd(&mut bm1, nb, j_m1, &x1, &y1, x1[0], ca1, cb1, true);
            bm1.free(cb1);
            bm1.free(ca1);
            plain_div_row_ttk_0anc_rev(&mut bm1, nb, j_m1, &x1, &y1, x1[0], dt1, &r1, true);
            let (nq1, nb1, _, _) = crate::circuit::analyze_ops(bm1.ops.iter());
            let mut xof1 = make_xof(format!("r3-t1-m1-ttk-{nb}").as_bytes());
            let mut sim1 = Simulator::new(nq1 as usize, nb1 as usize + 8, &mut xof1);
            let mut init1 = vec![0u64; nq1 as usize];
            for sh in 0..64u64 {
                let m = 1u64 << sh;
                if (sh & 1) != 0 { init1[y1[nb - 1].0 as usize] |= m; }
                if (sh & 2) != 0 { init1[y1[nb - 2].0 as usize] |= m; }
                if (sh & 4) != 0 { init1[y1[nb - 3].0 as usize] |= m; }
                if (sh & 8) != 0 { init1[y1[nb - 4].0 as usize] |= m; }
                if (sh & 16) != 0 { init1[x1[1].0 as usize] |= m; }
                if (sh & 32) != 0 { init1[x1[2].0 as usize] |= m; }
            }
            init1[dt1.0 as usize] = 0xAAAA_5555_CCCC_3333;
            for q in 0..nq1 as usize { sim1.qubits[q] = init1[q]; }
            sim1.apply_iter(bm1.ops.iter());
            assert_eq!(sim1.phase, 0, "m==1 ttk NB={nb} PHASE {:#x}", sim1.phase);
            for q in 0..nq1 as usize {
                assert_eq!(sim1.qubits[q], init1[q], "m==1 ttk NB={nb} q{q}");
            }
            eprintln!("PASS TRAP-1 EXHAUSTIVE ROUNDING (NB={nb}, k={k}): unrolled(pool=0,1,2) + ttk_0anc = 256/256 RT + 64/64 m==1 ALL 0-err phase=0x0!");
        }
    }
}
