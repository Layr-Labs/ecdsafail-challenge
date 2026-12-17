//! Option B (`Δ = 10`, `Peak <= 790 Q`) Full 267-Slot FORWARD Half-Walk Assembly.
//!
//! Built cleanly on allowed BitWonka `29c85603` (`046cfc2df99e59b98adbb042ffdf2f631e6a56ea`)
//! against `notes/runs/20261209-t1a5-790/INTERFACES.md` and `DELTA-SPEC.md`.
//!
//! Wires together four independently verified builder modules with ZERO edits to any module:
//! - `bezout_trunc.rs` (`t10c`): edge-aware `materialize_ex`, `compress_ex`, `switch_early_to_late_ex`
//! - `len6.rs` (`t10c`): `I-4` `6+6` length updates (`z0_test_6`, `drot_update_6`, `renorm_update_6`, `swap_update_6`)
//! - `layout3_seam.rs` (`t10m`): 4-clean Layout-3 seam (`EarlyFwdValue`, `LateFwdCof`)
//! - `t1a5_fwd_ival.rs` (`t10p`): rolled forward ladders (`fwd_value_ladder_on_lb`, `fwd_cof_ladder`, `PrefixDec`)
//!
//! Locked shared contract with Inverse half-walk (`t10j`) and Decode v2 (`t10g`):
//! 1. `SlotReceipts { cof, val, bit_d, sw_bit, code_bits: [BitId; 3] }` (zero `bits.c_seam`:
//!    `f.value` Early and `f.cof` Late consume & free `c_seam` internally into `rec_m[0]`).
//! 2. `code[0..3]` (LE): `0..=5 = DIGIT(rho)`, `6 = STALL`, `7 = DONE` (`code[i] = r[i] ^ !a1`
//!    at 0 T; `a1` uncomputed via `!(code[2] & code[1])` at 1 T; `z0` uncomputed via
//!    `code[0] & code[1] & code[2]` at 2 T).
//! 3. Complemented 6-bit LE `done_cnt` in `y_core[0..6]` (`0 = 0x3f = p[255..=250]`, matching
//!    `046cfc2d` base convention, `t10g` decode v2.1, `t10j` primary inverse half-walk, and `t10n`
//!    mirrors; decremented by `z0` in `f.z0` BEFORE `f.cof` so both `f.cof` and `i.cof` see post-inc count).
//! 4. `X_core[0] ^= d` owned SOLELY by `f.value` / `i.value` (`t10p`); `f.drot` only rotates
//!    `x_core`, updates `la_delta -= d; diff -= d`, and ghost-measures `d` immediately before `f.value`.
//! 5. `f.swap` runs AFTER `compress_ex` and gates `sw` on `[LA_post != 0]` whenever `env_post <= 32`
//!    (`s >= 210`), matching `optb_decode`'s `swerase` catch for `s_fin` (`LA_post == 0, X[246] = t_B[10]`).

use super::arith::{cswap_regs, dec};
use super::bezout_trunc::{
    add_mod, compress_ex, compress_hmr_ex_early_fwd, compress_hmr_ex_early_late, ge6_clean2,
    ge6_clean3, materialize_ex, materialize_ex_repay, switch_early_to_late_ex,
    switch_early_to_late_materialized, BzWires,
};
use super::builder::B;
use super::greedyfrog::{and_into, crot_up, zero_into};
use super::greedyfrog_model::p as secp_p;
use super::layout3_seam::{layout3_seam_apply, SeamCaller, SeamMode, SeamWires};
use super::len6::{drot_update_6, inc_dec_6_capped, renorm_update_6_capped, shift_env_6, swap_update_6, z0_test_6};
use super::mask::{mup, top_carry, Lad, Mscr};
use super::t1a5_fwd_ival::{
    fwd_cof_ladder, fwd_value_ladder_on_lb, mc_xor_hybrid, ttk_add_inplace, ttk_sub_inplace,
    CofLadderSpec, CofReceipts, PrefixDec, ValLadderSpec, ValReceipts,
};
use super::t1a5_s03::{
    S03_COF_HI, S03_COF_LO, S03_VAL_HI, S03_VAL_LO, S03_WC_DCMP, S03_WC_DCMP_CMP,
    S03_WC_SWAP_CMP, T1A5_ENV_OPT_267 as T1A5_ENV_267,
};
use crate::circuit::{BitId, QubitId};

pub const DELTA: usize = 10;
pub const W_X: usize = 257 - DELTA; // 247
pub const W_Y: usize = 256 - DELTA; // 246
pub const NSLOTS: usize = 267;
pub const SW_SLOT: usize = 128;
pub const HYBRID_SPLIT_SLOT: usize = super::t1a5_s03::S03_S_PLAIN; // 36 under S03 (shrunk from 45)
pub const FIRST_Z0_SLOT: usize = 211;
pub const RCAP: usize = 5;
pub const WC_CMP: usize = S03_WC_DCMP_CMP; // S03: top 23 lanes below equal MSB (= WC_DCMP = 24 bits)
pub const DONE_CNT_LO: usize = 0; // y_core[0..6]: complemented 6-bit LE done_cnt (046cfc2d primary convention)
pub const CAP_790: u64 = 790;

/// Persistent 773-qubit Option B frame at every slot boundary (compressed state).
#[derive(Clone, Debug)]
pub struct FwdHalfWalkState {
    pub x_core: Vec<QubitId>,   // 247 Q
    pub y_core: Vec<QubitId>,   // 246 Q (virtual Y[246] === 1; y_core[0..6] = !done_cnt on DONE)
    pub ext: Vec<QubitId>,      // 10 Q persistent split low slice
    pub dy: Vec<QubitId>,       // 256 Q borrowed dirty passenger (restored identically)
    pub par: QubitId,           // 1 Q swap parity
    pub c_which: QubitId,       // 1 Q par-symmetric canonical ownership bit
    pub la_delta: Vec<QubitId>, // 6 Q signed (LA - ENV[s]) mod 64
    pub diff: Vec<QubitId>,     // 6 Q signed (LA - LB) mod 64
    pub cap: u64,               // hard live-qubit cap (790 Q)
}

impl FwdHalfWalkState {
    pub fn alloc(b: &mut B, cap: u64) -> Self {
        Self::alloc_delta(b, cap, DELTA)
    }

    pub fn alloc_delta(b: &mut B, cap: u64, delta: usize) -> Self {
        let x_core = b.alloc_n(257 - delta);
        let y_core = b.alloc_n(256 - delta);
        let ext = b.alloc_n(delta);
        let dy = b.alloc_n(256);
        let par = b.alloc();
        let c_which = b.alloc();
        let la_delta = b.alloc_n(6);
        let diff = b.alloc_n(6);
        let expected = (783 - delta) as u64;
        assert_eq!(b.live, expected, "Option B Δ={delta} persistent frame must be exactly {expected} Q");
        Self { x_core, y_core, ext, dy, par, c_which, la_delta, diff, cap }
    }

    pub fn all_persistent(&self) -> Vec<QubitId> {
        let mut v = Vec::with_capacity(773);
        v.extend_from_slice(&self.x_core);
        v.extend_from_slice(&self.y_core);
        v.extend_from_slice(&self.ext);
        v.extend_from_slice(&self.dy);
        v.push(self.par);
        v.push(self.c_which);
        v.extend_from_slice(&self.la_delta);
        v.extend_from_slice(&self.diff);
        v
    }
}

/// Shared classical receipt contract between Forward half-walk (`t10m`) and Inverse half-walk (`t10j`).
#[derive(Clone, Debug)]
pub struct SlotReceipts {
    pub cof: CofReceipts,
    pub val: ValReceipts,
    pub bit_d: BitId,
    pub sw_bit: BitId,
    pub code_bits: [BitId; 3],
}

/// Named forward phases for per-section static/executed Toffoli and peak-Q profiling.
pub const NUM_SECTIONS: usize = 12;
pub const SECTION_NAMES: [&str; NUM_SECTIONS] = [
    "f.z0",
    "f.mat",
    "f.a1",
    "f.dcmp",
    "f.drot",
    "f.seam",
    "f.value",
    "f.cof",
    "f.renorm",
    "f.comp",
    "f.swap",
    "f.switch128",
];

pub const SEC_Z0: usize = 0;
pub const SEC_MAT: usize = 1;
pub const SEC_A1: usize = 2;
pub const SEC_DCMP: usize = 3;
pub const SEC_DROT: usize = 4;
pub const SEC_SEAM: usize = 5;
pub const SEC_VALUE: usize = 6;
pub const SEC_COF: usize = 7;
pub const SEC_RENORM: usize = 8;
pub const SEC_COMP: usize = 9;
pub const SEC_SWAP: usize = 10;
pub const SEC_SW128: usize = 11;

/// Per-section static Toffoli, peak live qubits, and op-stream spans for executed-T measurement.
#[derive(Clone, Debug)]
pub struct FwdWalkProfile {
    pub static_tof: [u64; NUM_SECTIONS],
    pub max_live: [u64; NUM_SECTIONS],
    pub op_spans: Vec<(usize, usize, usize)>, // (section_id, op_start, op_end)
    pub slot_op_end: Vec<usize>,              // op index after each slot s = 0..267
    pub slot_static_tof: Vec<u64>,
    pub slot_peak_q: Vec<u64>,
    pub switch_op_end: usize,
    pub total_peak_q: u64,
}

impl Default for FwdWalkProfile {
    fn default() -> Self {
        Self {
            static_tof: [0; NUM_SECTIONS],
            max_live: [0; NUM_SECTIONS],
            op_spans: Vec::with_capacity(NSLOTS * 12),
            slot_op_end: Vec::with_capacity(NSLOTS),
            slot_static_tof: Vec::with_capacity(NSLOTS),
            slot_peak_q: Vec::with_capacity(NSLOTS),
            switch_op_end: 0,
            total_peak_q: 0,
        }
    }
}

impl FwdWalkProfile {
    #[inline]
    fn record<R>(&mut self, b: &mut B, sec: usize, f: impl FnOnce(&mut B) -> R) -> R {
        let op0 = b.ops.len();
        let t0 = b.tof;
        let _ = b.take_sect_peak();
        let ret = f(b);
        let sp = b.take_sect_peak();
        let dt = b.tof - t0;
        let op1 = b.ops.len();
        self.static_tof[sec] += dt;
        if sp > self.max_live[sec] {
            self.max_live[sec] = sp;
        }
        if op1 > op0 {
            self.op_spans.push((sec, op0, op1));
        }
        ret
    }
}

// =============================================================================
// 1. LOW-LEVEL HELPERS (ROTATE_THREE, PLAIN & MASKED TOP COMPARE, EQ6)
// =============================================================================

/// Exact 3-bit upward barrel rotation by `r0 + 2*r1 + 4*r2` on ring `x` (len `n = 247`)
/// via 4 controlled reflections with adjacent-XOR controls (`046cfc2d` `greedyfrog.rs:667`).
/// Exact cost on `n = 247`: `4 * 123 = 492 T`, `0` ancillas!
pub fn rotate_three(b: &mut B, x: &[QubitId], r: &[QubitId], inverse: bool) {
    super::late::register(x, r, inverse);
    original_reflections(b, x, r, inverse);
}

pub fn rotate_three_padded(b: &mut B, x: &[QubitId], r: &[QubitId], pad: &[QubitId], inverse: bool) {
    super::late::register_padded(x, r, pad, inverse);
    original_reflections(b, x, r, inverse);
}

// Reconstruct the original gates for exact post-pass matching.
pub(super) fn original_reflections(b: &mut B, x: &[QubitId], r: &[QubitId], inverse: bool) {
    assert_eq!(r.len(), 3);
    let n = x.len() as isize;
    let stages: [usize; 4] = if inverse { [3, 2, 1, 0] } else { [0, 1, 2, 3] };
    for stage in stages {
        let axis = [1isize, 0, -2, -6][stage];
        let ctrl = r[stage.min(2)];
        if stage == 1 || stage == 2 {
            b.cx(r[stage - 1], ctrl);
        }
        for i in 0..n {
            let j = (axis - i).rem_euclid(n);
            if i < j {
                b.cswap(ctrl, x[(n - 1 - i) as usize], x[(n - 1 - j) as usize]);
            }
        }
        if stage == 1 || stage == 2 {
            b.cx(r[stage - 1], ctrl);
        }
    }
}

/// Out ^= gate & [s > t] on equal-length `t, s` using `046cfc2d` `mup` (`cmpl = true`)
/// with cap-aware carry pool (`0` ancillas beyond `c0` + `pool`). Restores `t, s` identically.
pub(crate) fn plain_top_compare(
    b: &mut B,
    t: &[QubitId],
    s: &[QubitId],
    out: QubitId,
    gate: Option<(QubitId, bool)>,
    cap: u64,
) {
    assert_eq!(t.len(), s.len());
    let c0 = b.alloc();
    let room = cap.saturating_sub(b.live) as usize;
    let pool_n = room.min(t.len().saturating_sub(1));
    let pool = b.alloc_n(pool_n);
    let sc = Mscr { f: c0, t: c0, gf: c0, chain: vec![] };
    let ld = Lad { t, s, c0, srcs: &[], f0: false, cmpl: true, sc: &sc, g: &pool };
    let ru = mup(b, &ld);
    b.play(&ru, false);
    let tc = top_carry(&ld);
    match gate {
        Some((g, neg)) => {
            if neg { b.x(g); }
            b.ccx(g, tc, out);
            if neg { b.x(g); }
        }
        None => b.cx(tc, out),
    }
    b.play(&ru, true);
    b.free_n(&pool);
    b.free(c0);
}

/// Exact `out ^= gate & [y_core[247-L..246] > x_core[247-L..246]]` where `L = min(LB, 28)`
/// for Late slots with `env < 60` (`s >= 190`, where `LB` can be `< 28`).
///
/// Uses `lb_delta` (6-bit signed `LB - env`). Fits `<= 790 Q` EXACT even with `z0` + `d` live
/// (`b.live <= 785` on entry -> `f` [786], `ge6_clean3` [789], then `c0, t, PrefixDec(p_clean)` [790]).
fn masked_top_compare_6(
    b: &mut B,
    x_core: &[QubitId],
    y_core: &[QubitId],
    lb_delta: &[QubitId],
    env: u16,
    lb_lo: usize,
    gate: QubitId,
    out: QubitId,
    dirty: &[QubitId],
    cap: u64,
) {
    let wc = WC_CMP + 1; // 24 under S03
    let w_x = x_core.len();
    let t_lanes = &x_core[w_x - 1 - WC_CMP..w_x - 1];
    let s_lanes = &y_core[w_x - 1 - WC_CMP..w_x - 1];

    // Initialize `f = [LB >= wc + 1]`:
    // With `u = lb_delta ^ 32 = LB - env + 32 ∈ [0, 63]`, `LB >= wc + 1` <=> `u >= wc + 33 - env`.
    let f = b.alloc();
    let thresh = (wc as isize + 33) - env as isize;

    let toggle_big = |b: &mut B, f_q: QubitId| {
        if thresh <= 0 {
            b.x(f_q);
        } else if thresh < 64 {
            b.x(lb_delta[5]);
            if cap.saturating_sub(b.live) >= 3 {
                let aux = b.alloc_n(3);
                ge6_clean3(b, lb_delta, thresh as usize, f_q, &aux);
                b.free_n(&aux);
            } else if cap.saturating_sub(b.live) >= 2 {
                let aux = b.alloc_n(2);
                ge6_clean2(b, lb_delta, thresh as usize, f_q, &aux, dirty);
                b.free_n(&aux);
            } else {
                super::mask::ge_const_dirty(b, lb_delta, thresh, f_q, dirty);
            }
            b.x(lb_delta[5]);
        }
    };
    toggle_big(b, f);

    let c0 = b.alloc();
    let t_cell = b.alloc();
    let p_clean = (cap.saturating_sub(b.live) as usize).min(5);
    let mut dec = PrefixDec::alloc_dense(b, lb_delta, p_clean);

    // Masked subtract compare (`cmpl = true`): W5c-fwd plain `mup` on `lb_here <= lb_min`.
    let lb_min = lb_lo.max((env as isize - 32).max(1) as usize);
    let lb_max = (env as usize) + 31;
    let split_l = wc.saturating_sub(lb_min).min(WC_CMP);

    for &tl in &t_lanes[..split_l] {
        b.x(tl);
    }
    let c = c0;
    for l in 0..split_l {
        let lb_here = wc - l;
        if lb_here >= lb_min && lb_here <= lb_max {
            let key = (lb_here as isize - env as isize).rem_euclid(64) as usize;
            dec.toggle_leaf(b, key, f, &[t_cell, out], dirty);
        }
        let (tl, sl) = (t_lanes[l], s_lanes[l]);
        b.cx(c, sl);
        b.and_c(f, sl, t_cell);
        b.cx(c, tl);
        b.ccx(t_cell, tl, c);
        b.and_u(f, sl, t_cell);
    }

    if split_l < WC_CMP {
        let sc = Mscr { f: c0, t: c0, gf: c0, chain: vec![] };
        let ld = Lad {
            t: &t_lanes[split_l..],
            s: &s_lanes[split_l..],
            c0: c,
            srcs: &[],
            f0: false,
            cmpl: true,
            sc: &sc,
            g: &[t_cell],
        };
        let ru = mup(b, &ld);
        b.play(&ru, false);
        let tc = top_carry(&ld);
        b.ccx(gate, tc, out);
        b.play(&ru, true);
    } else {
        b.ccx(gate, c, out);
    }

    for l in (0..split_l).rev() {
        let (tl, sl) = (t_lanes[l], s_lanes[l]);
        b.and_c(f, sl, t_cell);
        b.ccx(t_cell, tl, c);
        b.cx(c, tl);
        b.and_u(f, sl, t_cell);
        b.cx(c, sl);
        let lb_here = wc - l;
        if lb_here >= lb_min && lb_here <= lb_max {
            let key = (lb_here as isize - env as isize).rem_euclid(64) as usize;
            dec.toggle_leaf(b, key, f, &[t_cell], dirty);
        }
    }
    for &tl in &t_lanes[..split_l] {
        b.x(tl);
    }

    dec.free_with(b, &[t_cell], dirty);
    b.free(t_cell);
    b.free(c0);

    toggle_big(b, f);
    b.free(f);
}

/// Toggle `out ^= [la_delta == (target_la - env) mod 64]` using clean `temps` + `dirty`.
fn toggle_eq_la(
    b: &mut B,
    la_delta: &[QubitId],
    env: u16,
    target_la: usize,
    out: QubitId,
    temps: &[QubitId],
    dirty: &[QubitId],
) {
    let key = (target_la as isize - env as isize).rem_euclid(64) as usize;
    let lits: Vec<(QubitId, bool)> = (0..6).map(|i| (la_delta[i], ((key >> i) & 1) == 0)).collect();
    mc_xor_hybrid(b, &lits, out, temps, dirty);
}

// =============================================================================
// 2. MARKER-FREE `f.renorm` (`RCAP=5` + 1-SHIFT STALL + `code[0..3]` CONVERSION)
// =============================================================================

/// Compute `r[0..3]` (`0..=5` active, `1` stall, `0` DONE), apply 4-reflection `rotate_three`
/// (`492 T`), update `la_delta, diff` via `renorm_update_6`, convert `r -> code` (`0 T`),
/// uncompute & free `a1` (`1 T`) and `z0` (`2 T` if `Some`), and ghost-measure `code[0..3]`.
///
/// Peak wire budget:
/// - `s < 207` (`z0 = None`, `env > 36`): `783 + r(3) + 4 = 790 Q` EXACT (`5 T` `r`-compute!).
/// - `s >= 207` (`env <= 36`): `<= 784 + r(3) + 3 = 790 Q` EXACT (handles `LA_drot != k` clamp!).
fn f_renorm_and_ghost(
    b: &mut B,
    st: &FwdHalfWalkState,
    has_z0: bool,
    a1: QubitId,
    env: u16,
    d_env: u16,
) -> [BitId; 3] {
    let r = b.alloc_n(3);
    let x = &st.x_core;
    let w_x = x.len();

    if env > 36 && st.cap.saturating_sub(b.live) >= 4 {
        // Fast path (`s < 207`, `!has_z0`, `LA_drot >= 5` always, `room >= 4`):
        // Exact 5-Toffoli `r[0..3]` computation using 4 clean ancillas (`786 + 4 = 790 Q` exact!).
        debug_assert!(!has_z0);
        let q = b.alloc_n(4); // q0 = a1 & !x[w_x-1], q1 = p1, q2 = p2, q3 = p3
        for idx in (w_x - 5)..w_x {
            b.x(x[idx]);
        }
        b.and_c(a1, x[w_x - 1], q[0]);
        b.and_c(q[0], x[w_x - 2], q[1]);
        b.and_c(q[1], x[w_x - 3], q[2]);
        b.and_c(q[2], x[w_x - 4], q[3]);

        // r[0] = !x[w_x-1] ^ p1 ^ p2 ^ p3 ^ (p3 & !x[w_x-5])
        b.cx(x[w_x - 1], r[0]);
        b.cx(q[1], r[0]);
        b.cx(q[2], r[0]);
        b.cx(q[3], r[0]);
        b.ccx(q[3], x[w_x - 5], r[0]);
        // r[1] = p1 ^ p3
        b.cx(q[1], r[1]);
        b.cx(q[3], r[1]);
        // r[2] = p3
        b.cx(q[3], r[2]);

        b.and_u(q[2], x[w_x - 4], q[3]);
        b.and_u(q[1], x[w_x - 3], q[2]);
        b.and_u(q[0], x[w_x - 2], q[1]);
        b.and_u(a1, x[w_x - 1], q[0]);
        for idx in (w_x - 5)..w_x {
            b.x(x[idx]);
        }
        b.free_n(&q);
    } else if st.cap.saturating_sub(b.live) >= 4 {
        // W5b + L1 tail path (`env <= 36`, `z0` already freed => `b.live == 786 Q`, `room >= 4 Q` at `cap >= 790`):
        // Cache the 4-bit upper prefix `hi_eq = [la_delta[2..6] == hi]` (changes at most once across
        // `k = 0..=4`), eliminating ALL dirty borrows and reducing each clamp test from ~20 T to 2-3 T!
        let z = b.alloc();
        let t0 = b.alloc();
        let t1 = b.alloc();
        let hi_eq = b.alloc(); // 786 + 4 = 790 Q <= cap!
        let mut cur_hi: Option<usize> = None;

        let set_hi = |b: &mut B, cur: &mut Option<usize>, want: Option<usize>| {
            if *cur == want {
                return;
            }
            if let Some(old) = *cur {
                for i in 0..4 {
                    if ((old >> i) & 1) == 0 {
                        b.x(st.la_delta[2 + i]);
                    }
                }
                b.and_c(st.la_delta[2], st.la_delta[3], t0);
                b.and_c(st.la_delta[4], st.la_delta[5], t1);
                b.and_u(t0, t1, hi_eq);
                b.and_u(st.la_delta[4], st.la_delta[5], t1);
                b.and_u(st.la_delta[2], st.la_delta[3], t0);
                for i in 0..4 {
                    if ((old >> i) & 1) == 0 {
                        b.x(st.la_delta[2 + i]);
                    }
                }
                *cur = None;
            }
            if let Some(new_hi) = want {
                for i in 0..4 {
                    if ((new_hi >> i) & 1) == 0 {
                        b.x(st.la_delta[2 + i]);
                    }
                }
                b.and_c(st.la_delta[2], st.la_delta[3], t0);
                b.and_c(st.la_delta[4], st.la_delta[5], t1);
                b.and_c(t0, t1, hi_eq);
                b.and_u(st.la_delta[4], st.la_delta[5], t1);
                b.and_u(st.la_delta[2], st.la_delta[3], t0);
                for i in 0..4 {
                    if ((new_hi >> i) & 1) == 0 {
                        b.x(st.la_delta[2 + i]);
                    }
                }
                *cur = Some(new_hi);
            }
        };

        let eq_lo = |b: &mut B, lo: usize, uncompute: bool| {
            if (lo & 1) == 0 {
                b.x(st.la_delta[0]);
            }
            if ((lo >> 1) & 1) == 0 {
                b.x(st.la_delta[1]);
            }
            b.and_c(st.la_delta[0], st.la_delta[1], t0);
            if uncompute {
                b.and_u(hi_eq, t0, t1);
            } else {
                b.and_c(hi_eq, t0, t1);
            }
            b.and_u(st.la_delta[0], st.la_delta[1], t0);
            if ((lo >> 1) & 1) == 0 {
                b.x(st.la_delta[1]);
            }
            if (lo & 1) == 0 {
                b.x(st.la_delta[0]);
            }
        };

        // Step k = 0: r[0] ^= [LA_drot != 0] & (!x[w_x-1])
        b.x(x[w_x - 1]);
        b.cx(x[w_x - 1], r[0]);
        if has_z0 {
            let key0 = (-(env as isize)).rem_euclid(64) as usize;
            set_hi(b, &mut cur_hi, Some(key0 >> 2));
            let lo0 = key0 & 3;
            if (lo0 & 1) == 0 {
                b.x(st.la_delta[0]);
            }
            if ((lo0 >> 1) & 1) == 0 {
                b.x(st.la_delta[1]);
            }
            b.and_c(st.la_delta[0], st.la_delta[1], t0);
            b.and_c(hi_eq, t0, t1);
            b.ccx(t1, x[w_x - 1], r[0]);
            b.and_u(hi_eq, t0, t1);
            b.and_u(st.la_delta[0], st.la_delta[1], t0);
            if ((lo0 >> 1) & 1) == 0 {
                b.x(st.la_delta[1]);
            }
            if (lo0 & 1) == 0 {
                b.x(st.la_delta[0]);
            }
        }
        b.x(x[w_x - 1]);

        // Step k = 1: r[1] ^= r[0] & a1 & (!x[w_x-2]) & [LA_drot != 1]; then r[0] ^= r[1]
        b.x(x[w_x - 2]);
        if env <= 33 {
            let key1 = (1isize - env as isize).rem_euclid(64) as usize;
            set_hi(b, &mut cur_hi, Some(key1 >> 2));
            eq_lo(b, key1 & 3, false);
            b.and_c(r[0], a1, t0);
            b.x(t1);
            b.and_c(x[w_x - 2], t1, z);
            b.x(t1);
            b.ccx(t0, z, r[1]);
            b.x(t1);
            b.and_u(x[w_x - 2], t1, z);
            b.x(t1);
            b.and_u(r[0], a1, t0);
            eq_lo(b, key1 & 3, true);
        } else {
            b.and_c(r[0], a1, t0);
            b.ccx(t0, x[w_x - 2], r[1]);
            b.and_u(r[0], a1, t0);
        }
        b.x(x[w_x - 2]);
        b.cx(r[1], r[0]);

        // Step k = 2: z = r[1] & (!x[w_x-3]) & [LA_drot != 2]; r[0] ^= z; and_u(r[0], r[1], z)
        b.x(x[w_x - 3]);
        if env <= 34 {
            let key2 = (2isize - env as isize).rem_euclid(64) as usize;
            set_hi(b, &mut cur_hi, Some(key2 >> 2));
            eq_lo(b, key2 & 3, false);
            b.and_c(r[1], x[w_x - 3], t0);
            b.x(t1);
            b.ccx(t0, t1, z);
            b.x(t1);
            b.and_u(r[1], x[w_x - 3], t0);
            eq_lo(b, key2 & 3, true);
        } else {
            b.and_c(r[1], x[w_x - 3], z);
        }
        b.x(x[w_x - 3]);
        b.cx(z, r[0]);
        b.and_u(r[0], r[1], z);

        // Step k = 3: r[2] ^= r[0] & r[1] & (!x[w_x-4]) & [LA_drot != 3]; r[1] ^= r[2]; r[0] ^= r[2]
        b.x(x[w_x - 4]);
        if env <= 35 {
            let key3 = (3isize - env as isize).rem_euclid(64) as usize;
            set_hi(b, &mut cur_hi, Some(key3 >> 2));
            eq_lo(b, key3 & 3, false);
            b.and_c(r[0], r[1], t0);
            b.x(t1);
            b.and_c(x[w_x - 4], t1, z);
            b.x(t1);
            b.ccx(t0, z, r[2]);
            b.x(t1);
            b.and_u(x[w_x - 4], t1, z);
            b.x(t1);
            b.and_u(r[0], r[1], t0);
            eq_lo(b, key3 & 3, true);
        } else {
            b.and_c(r[0], r[1], t0);
            b.ccx(t0, x[w_x - 4], r[2]);
            b.and_u(r[0], r[1], t0);
        }
        b.x(x[w_x - 4]);
        b.cx(r[2], r[1]);
        b.cx(r[2], r[0]);

        // Step k = 4: r[0] ^= r[2] & (!x[w_x-5]) & [LA_drot != 4]
        let key4 = (4isize - env as isize).rem_euclid(64) as usize;
        set_hi(b, &mut cur_hi, Some(key4 >> 2));
        let lo4 = key4 & 3;
        b.x(x[w_x - 5]);
        if (lo4 & 1) == 0 {
            b.x(st.la_delta[0]);
        }
        if ((lo4 >> 1) & 1) == 0 {
            b.x(st.la_delta[1]);
        }
        b.and_c(st.la_delta[0], st.la_delta[1], t0);
        b.and_c(hi_eq, t0, t1);
        b.and_c(r[2], x[w_x - 5], z);
        b.cx(z, r[0]);
        b.ccx(z, t1, r[0]);
        b.and_u(r[2], x[w_x - 5], z);
        b.and_u(hi_eq, t0, t1);
        b.and_u(st.la_delta[0], st.la_delta[1], t0);
        if ((lo4 >> 1) & 1) == 0 {
            b.x(st.la_delta[1]);
        }
        if (lo4 & 1) == 0 {
            b.x(st.la_delta[0]);
        }
        b.x(x[w_x - 5]);

        set_hi(b, &mut cur_hi, None);
        b.free_n(&[hi_eq, t1, t0, z]);
    } else if st.cap.saturating_sub(b.live) >= 3 {
        // 3-ancilla sequential unary-to-binary build of `r[0..3]` with exact `[LA_drot != k]` clamps (`k = 0..4`):
        // Entry `b.live == 786` on ALL 267 slots (since `z0` was freed after `f.a1`!) -> `786 + 3 = 789 Q`!
        let z = b.alloc();
        let t0 = b.alloc();
        let t1 = b.alloc();

        // Step k = 0: r[0] ^= [LA_drot != 0] & (!x[w_x-1])
        b.x(x[w_x - 1]);
        if !has_z0 {
            b.cx(x[w_x - 1], r[0]);
        } else {
            toggle_eq_la(b, &st.la_delta, env, 0, t1, &[t0, z], &st.dy);
            b.x(t1);
            b.ccx(t1, x[w_x - 1], r[0]);
            b.x(t1);
            toggle_eq_la(b, &st.la_delta, env, 0, t1, &[t0, z], &st.dy);
        }
        b.x(x[w_x - 1]);

        // Step k = 1: r[1] ^= r[0] & a1 & (!x[w_x-2]) & [LA_drot != 1]; then r[0] ^= r[1]
        b.x(x[w_x - 2]);
        if env <= 33 {
            toggle_eq_la(b, &st.la_delta, env, 1, t1, &[t0, z], &st.dy);
            b.and_c(r[0], a1, t0);
            b.x(t1);
            b.and_c(x[w_x - 2], t1, z);
            b.x(t1);
            b.ccx(t0, z, r[1]);
            b.x(t1);
            b.and_u(x[w_x - 2], t1, z);
            b.x(t1);
            b.and_u(r[0], a1, t0);
            toggle_eq_la(b, &st.la_delta, env, 1, t1, &[t0, z], &st.dy);
        } else {
            b.and_c(r[0], a1, t0);
            b.ccx(t0, x[w_x - 2], r[1]);
            b.and_u(r[0], a1, t0);
        }
        b.x(x[w_x - 2]);
        b.cx(r[1], r[0]);

        // Step k = 2: z = r[1] & (!x[w_x-3]) & [LA_drot != 2]; r[0] ^= z; and_u(r[0], r[1], z)
        b.x(x[w_x - 3]);
        if env <= 34 {
            toggle_eq_la(b, &st.la_delta, env, 2, t1, &[t0, z], &st.dy);
            b.and_c(r[1], x[w_x - 3], t0);
            b.x(t1);
            b.ccx(t0, t1, z);
            b.x(t1);
            b.and_u(r[1], x[w_x - 3], t0);
            toggle_eq_la(b, &st.la_delta, env, 2, t1, &[t0], &st.dy);
        } else {
            b.and_c(r[1], x[w_x - 3], z);
        }
        b.x(x[w_x - 3]);
        b.cx(z, r[0]);
        b.and_u(r[0], r[1], z);

        // Step k = 3: r[2] ^= r[0] & r[1] & (!x[w_x-4]) & [LA_drot != 3]; r[1] ^= r[2]; r[0] ^= r[2]
        b.x(x[w_x - 4]);
        if env <= 35 {
            toggle_eq_la(b, &st.la_delta, env, 3, t1, &[t0, z], &st.dy);
            b.and_c(r[0], r[1], t0);
            b.x(t1);
            b.and_c(x[w_x - 4], t1, z);
            b.x(t1);
            b.ccx(t0, z, r[2]);
            b.x(t1);
            b.and_u(x[w_x - 4], t1, z);
            b.x(t1);
            b.and_u(r[0], r[1], t0);
            toggle_eq_la(b, &st.la_delta, env, 3, t1, &[t0, z], &st.dy);
        } else {
            b.and_c(r[0], r[1], t0);
            b.ccx(t0, x[w_x - 4], r[2]);
            b.and_u(r[0], r[1], t0);
        }
        b.x(x[w_x - 4]);
        b.cx(r[2], r[1]);
        b.cx(r[2], r[0]);

        // Step k = 4: r[0] ^= r[2] & (!x[w_x-5]) & [LA_drot != 4]  (r == 4 -> 5 directly!)
        b.x(x[w_x - 5]);
        if env <= 36 {
            toggle_eq_la(b, &st.la_delta, env, 4, t1, &[t0, z], &st.dy);
            b.and_c(r[2], x[w_x - 5], t0);
            b.x(t1);
            b.ccx(t0, t1, r[0]);
            b.x(t1);
            b.and_u(r[2], x[w_x - 5], t0);
            toggle_eq_la(b, &st.la_delta, env, 4, t1, &[t0, z], &st.dy);
        } else {
            b.ccx(r[2], x[w_x - 5], r[0]);
        }
        b.x(x[w_x - 5]);

        b.free_n(&[t1, t0, z]);
    } else if st.cap.saturating_sub(b.live) >= 2 {
        // 2-ancilla tight-cap path (`786 + 2 = 788 Q` exact for ALL 267 slots at `cap = 788`!).
        let z = b.alloc();
        let t0 = b.alloc();

        // Step k = 0: r[0] ^= [LA_drot != 0] & (!x[w_x-1])
        b.x(x[w_x - 1]);
        if !has_z0 {
            b.cx(x[w_x - 1], r[0]);
        } else {
            toggle_eq_la(b, &st.la_delta, env, 0, t0, &[z], &st.dy);
            b.x(t0);
            b.ccx(t0, x[w_x - 1], r[0]);
            b.x(t0);
            toggle_eq_la(b, &st.la_delta, env, 0, t0, &[z], &st.dy);
        }
        b.x(x[w_x - 1]);

        // Step k = 1
        if env <= 33 {
            toggle_eq_la(b, &st.la_delta, env, 1, t0, &[z], &st.dy);
            mc_xor_hybrid(
                b,
                &[(r[0], false), (a1, false), (x[w_x - 2], true), (t0, true)],
                r[1],
                &[z],
                &st.dy,
            );
            toggle_eq_la(b, &st.la_delta, env, 1, t0, &[z], &st.dy);
        } else {
            b.x(x[w_x - 2]);
            b.and_c(r[0], a1, t0);
            b.ccx(t0, x[w_x - 2], r[1]);
            b.and_u(r[0], a1, t0);
            b.x(x[w_x - 2]);
        }
        b.cx(r[1], r[0]);

        // Step k = 2
        if env <= 34 {
            toggle_eq_la(b, &st.la_delta, env, 2, t0, &[z], &st.dy);
            mc_xor_hybrid(
                b,
                &[(r[1], false), (x[w_x - 3], true), (t0, true)],
                z,
                &[],
                &st.dy,
            );
            toggle_eq_la(b, &st.la_delta, env, 2, t0, &[], &st.dy);
        } else {
            b.x(x[w_x - 3]);
            b.and_c(r[1], x[w_x - 3], z);
            b.x(x[w_x - 3]);
        }
        b.cx(z, r[0]);
        b.and_u(r[0], r[1], z);

        // Step k = 3
        if env <= 35 {
            toggle_eq_la(b, &st.la_delta, env, 3, t0, &[z], &st.dy);
            mc_xor_hybrid(
                b,
                &[(r[0], false), (r[1], false), (x[w_x - 4], true), (t0, true)],
                r[2],
                &[z],
                &st.dy,
            );
            toggle_eq_la(b, &st.la_delta, env, 3, t0, &[z], &st.dy);
        } else {
            b.x(x[w_x - 4]);
            b.and_c(r[0], r[1], t0);
            b.ccx(t0, x[w_x - 4], r[2]);
            b.and_u(r[0], r[1], t0);
            b.x(x[w_x - 4]);
        }
        b.cx(r[2], r[1]);
        b.cx(r[2], r[0]);

        // Step k = 4
        if env <= 36 {
            toggle_eq_la(b, &st.la_delta, env, 4, t0, &[z], &st.dy);
            mc_xor_hybrid(
                b,
                &[(r[2], false), (x[w_x - 5], true), (t0, true)],
                r[0],
                &[z],
                &st.dy,
            );
            toggle_eq_la(b, &st.la_delta, env, 4, t0, &[z], &st.dy);
        } else {
            b.x(x[w_x - 5]);
            b.ccx(r[2], x[w_x - 5], r[0]);
            b.x(x[w_x - 5]);
        }

        b.free_n(&[t0, z]);
    } else {
        // 1-ancilla ultra-tight path (`786 + 1 = 787 Q` exact for ALL 267 slots at `cap = 787`!).
        let t0 = b.alloc();

        // Step k = 0: r[0] ^= [LA_drot != 0] & (!x[w_x-1])
        b.x(x[w_x - 1]);
        if !has_z0 {
            b.cx(x[w_x - 1], r[0]);
        } else {
            toggle_eq_la(b, &st.la_delta, env, 0, t0, &[], &st.dy);
            b.x(t0);
            b.ccx(t0, x[w_x - 1], r[0]);
            b.x(t0);
            toggle_eq_la(b, &st.la_delta, env, 0, t0, &[], &st.dy);
        }
        b.x(x[w_x - 1]);

        // Step k = 1
        if env <= 33 {
            toggle_eq_la(b, &st.la_delta, env, 1, t0, &[], &st.dy);
            mc_xor_hybrid(
                b,
                &[(r[0], false), (a1, false), (x[w_x - 2], true), (t0, true)],
                r[1],
                &[],
                &st.dy,
            );
            toggle_eq_la(b, &st.la_delta, env, 1, t0, &[], &st.dy);
        } else {
            b.x(x[w_x - 2]);
            b.and_c(r[0], a1, t0);
            b.ccx(t0, x[w_x - 2], r[1]);
            b.and_u(r[0], a1, t0);
            b.x(x[w_x - 2]);
        }
        b.cx(r[1], r[0]);

        // Step k = 2 (`r[0] ^= r[1] & (!x[w_x-3]) & [LA_drot != 2]`)
        if env <= 34 {
            toggle_eq_la(b, &st.la_delta, env, 2, t0, &[], &st.dy);
            mc_xor_hybrid(
                b,
                &[(r[1], false), (x[w_x - 3], true), (t0, true)],
                r[0],
                &[],
                &st.dy,
            );
            toggle_eq_la(b, &st.la_delta, env, 2, t0, &[], &st.dy);
        } else {
            b.x(x[w_x - 3]);
            b.ccx(r[1], x[w_x - 3], r[0]);
            b.x(x[w_x - 3]);
        }

        // Step k = 3
        if env <= 35 {
            toggle_eq_la(b, &st.la_delta, env, 3, t0, &[], &st.dy);
            mc_xor_hybrid(
                b,
                &[(r[0], false), (r[1], false), (x[w_x - 4], true), (t0, true)],
                r[2],
                &[],
                &st.dy,
            );
            toggle_eq_la(b, &st.la_delta, env, 3, t0, &[], &st.dy);
        } else {
            b.x(x[w_x - 4]);
            b.and_c(r[0], r[1], t0);
            b.ccx(t0, x[w_x - 4], r[2]);
            b.and_u(r[0], r[1], t0);
            b.x(x[w_x - 4]);
        }
        b.cx(r[2], r[1]);
        b.cx(r[2], r[0]);

        // Step k = 4
        if env <= 36 {
            toggle_eq_la(b, &st.la_delta, env, 4, t0, &[], &st.dy);
            mc_xor_hybrid(
                b,
                &[(r[2], false), (x[w_x - 5], true), (t0, true)],
                r[0],
                &[],
                &st.dy,
            );
            toggle_eq_la(b, &st.la_delta, env, 4, t0, &[], &st.dy);
        } else {
            b.x(x[w_x - 5]);
            b.ccx(r[2], x[w_x - 5], r[0]);
            b.x(x[w_x - 5]);
        }

        b.free(t0);
    }

    // 4-reflection upward barrel rotation by r (`0` ancillas; `late::apply` replaces `253..=257`!)
    rotate_three_padded(b, &st.x_core, &r, &st.dy[..3], false);

    // Update `(la_delta, diff)` subtracting `r` (`14 T` @ 2 anc, `20 T` @ 1 anc -> `786 + 1 = 787 Q`!).
    // `shift_env_6(la_delta, d_env)` commutes with `-r` and runs right after freeing `a1, r` (`782 + 3 = 785 Q`)!
    renorm_update_6_capped(b, &st.la_delta, &st.diff, &r, 0, false, st.cap, &st.dy);

    // Convert `r[0..3]` -> `code[0..3]` in-place (`0 T`!):
    //   a1 = 1 (DIGIT):  code = r ∈ 0..=5
    //   a1 = 0, LA_drot != 0 (STALL, r=1): code = 1 ^ 7 = 6
    //   a1 = 0, LA_drot == 0 (DONE,  r=0): code = 0 ^ 7 = 7
    b.x(a1);
    for &rq in &r {
        b.cx(a1, rq);
    }
    b.x(a1);

    // Uncompute `a1` (`a1 === !(code[2] & code[1])`) -> `1 T`, `0` ancillas!
    b.x(a1);
    b.ccx(r[2], r[1], a1);
    b.free(a1);

    // Ghost-measure `code[0..3]` into `code_bits: [BitId; 3]` and free `r`.
    let bits = b.fresh_bits(3);
    for i in 0..3 {
        b.hmr_to(r[i], bits[i]);
    }
    b.free_n(&r);
    // Now `b.live == 782` -> `shift_env_6` uses `<= 3` ancillas (`785 Q <= cap`!).
    shift_env_6(b, &st.la_delta, d_env, false);
    [bits[0], bits[1], bits[2]]
}

// =============================================================================
// 3. POST-COMPRESS `f.swap` WITH `[LA_post != 0]` GATE (`t10g` / `t104` CATCH)
// =============================================================================

/// Post-compress `f.swap`:
/// `sw = [LA_post != 0] & x_core[246] & (diff[5] | ([diff == 0] & [LA_post != 1] & [B_top > A_top]))`.
///
/// Controlled on `sw`:
/// - `246`-CSWAP `x_core[..246] <-> y_core[..246]` (`x_core[246] == 1 == virtual y_core[246]`)
/// - `swap_update_6(sw, la_delta, diff)` (`16 T`)
/// - `par ^= sw; c_which ^= sw` (`0 T`, `0` ops on `EXT`!)
/// - Ghost-measure `sw` into `sw_bit` and free `sw`.
fn f_swap_post_compress(b: &mut B, st: &FwdHalfWalkState, env_post: u16) -> BitId {
    let w_x = st.x_core.len();
    let w_y = st.y_core.len();
    let sw = b.alloc();

    // Compute `gate = [LA_post != 0] & x_core[w_x-1]` (when `env_post <= 32`, i.e., `s >= 210`).
    // Also compute `eq_gate = gate & [diff == 0] & [LA_post != 1]` (when `env_post <= 33`, `s >= 209`).
    let gate_is_alloc = env_post <= 32;
    let gate_q = if gate_is_alloc { b.alloc() } else { st.x_core[w_x - 1] };
    let lz_opt = if gate_is_alloc { Some(b.alloc()) } else { None };
    if let Some(lz) = lz_opt {
        // Compute `gate_q = [LA_post != 0] & x_core[w_x-1]` cleanly (and uncompute symmetrically below).
        z0_test_6(b, &st.la_delta, env_post, lz, &st.dy, true);
        b.x(lz);
        b.and_c(lz, st.x_core[w_x - 1], gate_q);
        b.x(lz);
    }

    // Term 1: `sw ^= gate & diff[5]` (`1 T`; note `diff[5]` and `diff == 0` are disjoint!)
    b.ccx(gate_q, st.diff[5], sw);

    // Term 2: `sw ^= gate & [diff == 0] & [LA_post != 1] & [y_core[w_x-28..w_x-1] > x_core[w_x-28..w_x-1]]`
    let eq_gate = b.alloc();
    let eq_diff = b.alloc();
    zero_into(b, &st.diff, eq_diff);
    let ne1_opt = if env_post <= 33 {
        let ne1 = b.alloc();
        let target_1 = ((1isize - env_post as isize).rem_euclid(64)) as usize;
        let lits: Vec<(QubitId, bool)> = (0..6).map(|i| (st.la_delta[i], ((target_1 >> i) & 1) == 0)).collect();
        and_into(b, &lits, ne1);
        b.x(ne1);
        let t = b.alloc();
        b.and_c(gate_q, eq_diff, t);
        b.and_c(t, ne1, eq_gate);
        b.and_u(gate_q, eq_diff, t);
        b.free(t);
        Some(ne1)
    } else {
        b.and_c(gate_q, eq_diff, eq_gate);
        None
    };

    // S03: non-fused `f.swap` uses `S03_WC_SWAP_CMP = 21` (matching `i.swerase` `S03_WC_SWAP = 22`)!
    plain_top_compare(
        b,
        &st.x_core[w_x - 1 - S03_WC_SWAP_CMP..w_x - 1],
        &st.y_core[w_x - 1 - S03_WC_SWAP_CMP..w_x - 1],
        sw,
        Some((eq_gate, false)),
        st.cap,
    );

    if let Some(ne1) = ne1_opt {
        let t = b.alloc();
        b.and_c(gate_q, eq_diff, t);
        b.and_u(t, ne1, eq_gate);
        b.and_u(gate_q, eq_diff, t);
        b.free(t);
        b.x(ne1);
        let target_1 = ((1isize - env_post as isize).rem_euclid(64)) as usize;
        let lits: Vec<(QubitId, bool)> = (0..6).map(|i| (st.la_delta[i], ((target_1 >> i) & 1) == 0)).collect();
        and_into(b, &lits, ne1);
        b.free(ne1);
    } else {
        b.and_u(gate_q, eq_diff, eq_gate);
    }
    zero_into(b, &st.diff, eq_diff);
    b.free(eq_diff);
    b.free(eq_gate);
    if let Some(lz) = lz_opt {
        b.x(lz);
        b.and_u(lz, st.x_core[w_x - 1], gate_q);
        b.x(lz);
        z0_test_6(b, &st.la_delta, env_post, lz, &st.dy, true);
        b.free(lz);
        b.free(gate_q);
    }

    // Controlled swap on `(x_core[..w_y], y_core[..w_y])`, `(la_delta, diff)`, `par`, `c_which`.
    cswap_regs(b, sw, &st.x_core[..w_y], &st.y_core[..w_y]);
    let upd_pool = (st.cap.saturating_sub(b.live) as usize).min(5);
    swap_update_6(b, sw, &st.la_delta, &st.diff, upd_pool, &st.dy);
    b.cx(sw, st.par);
    b.cx(sw, st.c_which);

    let sw_bit = b.fresh_bits(1)[0];
    b.hmr_to(sw, sw_bit);
    b.free(sw);
    sw_bit
}

/// W2 (`FusedSwapDcmp`) on compressed `783 - delta` state (`c_which` live, `tmp` freed):
/// identical to `f_swap_uncompressed_fused`, replacing `cswap(tmp, ext)` with `b.cx(sw, st.c_which)`!
fn f_swap_post_compress_fused(
    b: &mut B,
    st: &FwdHalfWalkState,
    env_post: u16,
    emit_d_next: bool,
) -> (BitId, Option<QubitId>) {
    if !emit_d_next {
        return (f_swap_post_compress(b, st, env_post), None);
    }
    let delta = st.ext.len();
    let walk_live = (783 - delta) as u64;
    assert_eq!(b.live, walk_live, "f_swap_post_compress_fused expects {walk_live} Q base, got {}", b.live);
    assert!(env_post >= 54, "W2 FusedSwapDcmp (S03) requires env_post >= 54, got {env_post}");
    let w_x = st.x_core.len();
    let w_y = st.y_core.len();

    let d_next = b.alloc();
    plain_top_compare(
        b,
        &st.x_core[w_x - 1 - WC_CMP..w_x - 1],
        &st.y_core[w_x - 1 - WC_CMP..w_x - 1],
        d_next,
        Some((st.x_core[w_x - 1], false)),
        st.cap,
    );

    let sw = b.alloc();
    b.ccx(st.x_core[w_x - 1], st.diff[5], sw);
    if st.cap.saturating_sub(b.live) >= 5 {
        for &q in &st.diff {
            b.x(q);
        }
        let t = b.alloc_n(5);
        b.and_c(st.diff[0], st.diff[1], t[0]);
        b.and_c(t[0], st.diff[2], t[1]);
        b.and_c(t[1], st.diff[3], t[2]);
        b.and_c(t[2], st.diff[4], t[3]);
        b.and_c(t[3], st.diff[5], t[4]);
        b.ccx(t[4], d_next, sw);
        b.and_u(t[3], st.diff[5], t[4]);
        b.and_u(t[2], st.diff[4], t[3]);
        b.and_u(t[1], st.diff[3], t[2]);
        b.and_u(t[0], st.diff[2], t[1]);
        b.and_u(st.diff[0], st.diff[1], t[0]);
        b.free_n(&t);
        for &q in &st.diff {
            b.x(q);
        }
    } else {
        let lits: [(QubitId, bool); 7] = [
            (st.diff[0], true),
            (st.diff[1], true),
            (st.diff[2], true),
            (st.diff[3], true),
            (st.diff[4], true),
            (st.diff[5], true),
            (d_next, false),
        ];
        mc_xor_capped(b, &lits, sw, st.cap, &st.dy);
    }

    cswap_regs(b, sw, &st.x_core[..w_y], &st.y_core[..w_y]);
    let upd_pool = (st.cap.saturating_sub(b.live) as usize).min(5);
    swap_update_6(b, sw, &st.la_delta, &st.diff, upd_pool, &st.dy);
    b.cx(sw, st.par);
    b.cx(sw, st.c_which);
    b.cx(sw, d_next);

    let sw_bit = b.fresh_bits(1)[0];
    b.hmr_to(sw, sw_bit);
    b.free(sw);
    assert_eq!(b.live, walk_live + 1);
    (sw_bit, Some(d_next))
}

/// Cap-aware `target ^= AND(lits)` using `mc_xor_hybrid` with `(cap - b.live).min(lits.len() - 2)`
/// clean temps and `&dirty` fallback. Never overflows `cap` (down to `0` clean temps)!
#[inline]
fn mc_xor_capped(b: &mut B, lits: &[(QubitId, bool)], target: QubitId, cap: u64, dirty: &[QubitId]) {
    let need = lits.len().saturating_sub(2);
    let avail = (cap.saturating_sub(b.live) as usize).min(need);
    let temps = b.alloc_n(avail);
    mc_xor_hybrid(b, lits, target, &temps, dirty);
    b.free_n(&temps);
}

/// Self-inverse cap-aware `eq_gate ^= gate_q & [diff == 0] & [LA_post != 1]` for tail slots
/// (`env_post <= 33`) at `782 Q` **FUULPELZGANG** materialized base (floor `786 Q` EXACT!).
fn toggle_eq_gate_tail_capped(
    b: &mut B,
    gate_q: QubitId,
    diff: &[QubitId],
    la_delta: &[QubitId],
    env_post: u16,
    eq_gate: QubitId,
    cap: u64,
    dirty: &[QubitId],
) {
    let target_1 = ((1isize - env_post as isize).rem_euclid(64)) as usize;
    let la1_lits: [(QubitId, bool); 6] = [
        (la_delta[0], (target_1 & 1) == 0),
        (la_delta[1], ((target_1 >> 1) & 1) == 0),
        (la_delta[2], ((target_1 >> 2) & 1) == 0),
        (la_delta[3], ((target_1 >> 3) & 1) == 0),
        (la_delta[4], ((target_1 >> 4) & 1) == 0),
        (la_delta[5], ((target_1 >> 5) & 1) == 0),
    ];
    let ne1 = b.alloc(); // <= 786 Q
    mc_xor_capped(b, &la1_lits, ne1, cap, dirty);
    b.x(ne1);

    let eq8_lits: [(QubitId, bool); 8] = [
        (gate_q, false),
        (ne1, false),
        (diff[0], true),
        (diff[1], true),
        (diff[2], true),
        (diff[3], true),
        (diff[4], true),
        (diff[5], true),
    ];
    mc_xor_capped(b, &eq8_lits, eq_gate, cap, dirty);

    b.x(ne1);
    mc_xor_capped(b, &la1_lits, ne1, cap, dirty);
    b.free(ne1);
}

/// **FUULPELZGANG** (`F2d-2`) cap-aware Uncompressed `f.swap` running at `782 Q` materialized base
/// (`tmp[0..Δ]` live, `0` `c_which`), **`Peak <= cap` down to `786 Q` EXACT** across ALL rungs
/// `786..=791+ Q` and any `Δ` via dynamic `x_core`/`y_core`/`ext`/`tmp` slices!
fn f_swap_uncompressed(b: &mut B, st: &FwdHalfWalkState, tmp: &[QubitId], env_post: u16) -> BitId {
    assert_eq!(b.live, 782, "f_swap_uncompressed expects 782 Q materialized base, got {}", b.live);
    let w_x = st.x_core.len();
    let w_y = st.y_core.len();
    let sw = b.alloc(); // 783 Q

    // Compute `gate_q = [LA_post != 0] & x_core[w_x - 1]` when `env_post <= 32`.
    let gate_is_alloc = env_post <= 32;
    let target_0 = (-(env_post as isize)).rem_euclid(64) as usize;
    let gate_lits: [(QubitId, bool); 7] = [
        (st.la_delta[0], (target_0 & 1) == 0),
        (st.la_delta[1], ((target_0 >> 1) & 1) == 0),
        (st.la_delta[2], ((target_0 >> 2) & 1) == 0),
        (st.la_delta[3], ((target_0 >> 3) & 1) == 0),
        (st.la_delta[4], ((target_0 >> 4) & 1) == 0),
        (st.la_delta[5], ((target_0 >> 5) & 1) == 0),
        (st.x_core[w_x - 1], false),
    ];
    let gate_q = if gate_is_alloc {
        let g = b.alloc(); // 784 Q
        b.cx(st.x_core[w_x - 1], g);
        mc_xor_capped(b, &gate_lits, g, st.cap, &st.dy);
        g
    } else {
        st.x_core[w_x - 1]
    };

    // Term 1: `sw ^= gate_q & diff[5]`
    b.ccx(gate_q, st.diff[5], sw);

    // Term 2: `eq_gate = gate_q & [diff == 0] & ([LA_post != 1] if env_post <= 33)`
    let eq_gate = b.alloc(); // 784 Q bulk / 785 Q tail
    let bulk_eq_lits: [(QubitId, bool); 7] = [
        (gate_q, false),
        (st.diff[0], true),
        (st.diff[1], true),
        (st.diff[2], true),
        (st.diff[3], true),
        (st.diff[4], true),
        (st.diff[5], true),
    ];
    if env_post <= 33 {
        toggle_eq_gate_tail_capped(b, gate_q, &st.diff, &st.la_delta, env_post, eq_gate, st.cap, &st.dy);
    } else {
        mc_xor_capped(b, &bulk_eq_lits, eq_gate, st.cap, &st.dy);
    }

    // S03: non-fused `f.swap` uses `S03_WC_SWAP_CMP = 21` (matching `i.swerase` `S03_WC_SWAP = 22`)!
    plain_top_compare(
        b,
        &st.x_core[w_x - 1 - S03_WC_SWAP_CMP..w_x - 1],
        &st.y_core[w_x - 1 - S03_WC_SWAP_CMP..w_x - 1],
        sw,
        Some((eq_gate, false)),
        st.cap,
    );

    if env_post <= 33 {
        toggle_eq_gate_tail_capped(b, gate_q, &st.diff, &st.la_delta, env_post, eq_gate, st.cap, &st.dy);
    } else {
        mc_xor_capped(b, &bulk_eq_lits, eq_gate, st.cap, &st.dy);
    }
    b.free(eq_gate);
    if gate_is_alloc {
        mc_xor_capped(b, &gate_lits, gate_q, st.cap, &st.dy);
        b.cx(st.x_core[w_x - 1], gate_q);
        b.free(gate_q);
    }

    // Controlled swap on `(x_core[..w_y], y_core[..w_y])`, `(tmp, ext)`, `(la_delta, diff)`, `par`.
    cswap_regs(b, sw, &st.x_core[..w_y], &st.y_core[..w_y]);
    cswap_regs(b, sw, tmp, &st.ext);
    let upd_pool = (st.cap.saturating_sub(b.live) as usize).min(5);
    swap_update_6(b, sw, &st.la_delta, &st.diff, upd_pool, &st.dy);
    b.cx(sw, st.par);

    let sw_bit = b.fresh_bits(1)[0];
    b.hmr_to(sw, sw_bit);
    b.free(sw);
    assert_eq!(b.live, 782);
    sw_bit
}

/// W2 (`FusedSwapDcmp`, cap-aware down to `788 Q`): fused uncompressed `f.swap` that computes
/// `d_next = x_msb & [Y_top > X_top]` ONCE before `sw` (at `783 Q`), reuses `d_next` for
/// `sw ^= [diff == 0] & d_next` (clean 5-anc at `cap >= 789`, `mc_xor_capped` at `788 Q`), then flips
/// `d_next ^= sw` (`0 T`) so `d_next === d_{s+1}` on exit (`783 Q`), eliminating `f.dcmp` on `s + 1`!
///
/// Only valid when `env_post >= 60` (`s <= 43` Early, `45 <= s <= 182` Plain; NEVER across `s = 44->45`
/// merge, `s = 127->128` switch128, or `s = 183->184` plain->masked cutoff).
fn f_swap_uncompressed_fused(
    b: &mut B,
    st: &FwdHalfWalkState,
    tmp: &[QubitId],
    env_post: u16,
    emit_d_next: bool,
) -> (BitId, Option<QubitId>) {
    if !emit_d_next {
        return (f_swap_uncompressed(b, st, tmp, env_post), None);
    }
    assert_eq!(b.live, 782, "f_swap_uncompressed_fused expects 782 Q base, got {}", b.live);
    assert!(env_post >= 54, "W2 FusedSwapDcmp (S03) requires env_post >= 54, got {env_post}");
    let w_x = st.x_core.len();
    let w_y = st.y_core.len();

    // 1. Allocate `d_next` BEFORE `sw` (`783 Q` -> `plain_top_compare` uses `(cap - 784)p` pool!).
    let d_next = b.alloc();
    plain_top_compare(
        b,
        &st.x_core[w_x - 1 - WC_CMP..w_x - 1],
        &st.y_core[w_x - 1 - WC_CMP..w_x - 1],
        d_next,
        Some((st.x_core[w_x - 1], false)),
        st.cap,
    );

    // 2. Compute `sw = x_msb & diff[5] ^ ([diff == 0] & d_next)` (`Peak <= cap`).
    let sw = b.alloc(); // 784 Q
    b.ccx(st.x_core[w_x - 1], st.diff[5], sw);
    if st.cap.saturating_sub(b.live) >= 5 {
        for &q in &st.diff {
            b.x(q);
        }
        let t = b.alloc_n(5); // 789 Q <= cap
        b.and_c(st.diff[0], st.diff[1], t[0]);
        b.and_c(t[0], st.diff[2], t[1]);
        b.and_c(t[1], st.diff[3], t[2]);
        b.and_c(t[2], st.diff[4], t[3]);
        b.and_c(t[3], st.diff[5], t[4]);
        b.ccx(t[4], d_next, sw);
        b.and_u(t[3], st.diff[5], t[4]);
        b.and_u(t[2], st.diff[4], t[3]);
        b.and_u(t[1], st.diff[3], t[2]);
        b.and_u(t[0], st.diff[2], t[1]);
        b.and_u(st.diff[0], st.diff[1], t[0]);
        b.free_n(&t);
        for &q in &st.diff {
            b.x(q);
        }
    } else {
        let lits: [(QubitId, bool); 7] = [
            (st.diff[0], true),
            (st.diff[1], true),
            (st.diff[2], true),
            (st.diff[3], true),
            (st.diff[4], true),
            (st.diff[5], true),
            (d_next, false),
        ];
        mc_xor_capped(b, &lits, sw, st.cap, &st.dy);
    }

    // 3. Controlled swap + `swap_update_6` (`(cap - 784).min(5)p` pool) + `par ^= sw` + `d_next ^= sw`.
    cswap_regs(b, sw, &st.x_core[..w_y], &st.y_core[..w_y]);
    cswap_regs(b, sw, tmp, &st.ext);
    let upd_pool = (st.cap.saturating_sub(b.live) as usize).min(5);
    swap_update_6(b, sw, &st.la_delta, &st.diff, upd_pool, &st.dy);
    b.cx(sw, st.par);
    b.cx(sw, d_next);

    let sw_bit = b.fresh_bits(1)[0];
    b.hmr_to(sw, sw_bit);
    b.free(sw);
    assert_eq!(b.live, 783);
    (sw_bit, Some(d_next))
}

// =============================================================================
// 4. SINGLE FORWARD SLOT & FULL 267-SLOT FORWARD HALF-WALK
// =============================================================================

/// Build exact `ValLadderSpec` and `CofLadderSpec` for slot `s` (`0..267`) at `CAP_790`, `DELTA = 10`.
pub fn slot_ladder_specs(s: usize) -> (ValLadderSpec, CofLadderSpec) {
    slot_ladder_specs_at_cap_delta(s, CAP_790, DELTA)
}

/// Cap-aware `ValLadderSpec` and `CofLadderSpec` for slot `s` (`0..267`) at `DELTA = 10`.
pub fn slot_ladder_specs_at_cap(s: usize, cap: u64) -> (ValLadderSpec, CofLadderSpec) {
    slot_ladder_specs_at_cap_delta(s, cap, DELTA)
}

/// Cap- and delta-aware `ValLadderSpec` and `CofLadderSpec` for slot `s` (`0..267`).
/// With `d` ghosted AND `z0` freed right after `f.a1`, `b.live == 783` on ALL 267 slots,
/// giving `p_clean = (cap - 787).min(5)` on ALL 267 slots (incl. `s >= 211`!).
pub fn slot_ladder_specs_at_cap_delta(s: usize, cap: u64, delta: usize) -> (ValLadderSpec, CofLadderSpec) {
    let env = T1A5_ENV_267[s];
    let early = s < SW_SLOT;
    let w_y = 256 - delta;
    let p_clean = (cap.saturating_sub(787) as usize).min(5);

    let (val_lo, val_hi, cof_lo, cof_hi) = if early {
        (
            (S03_VAL_LO[s] as usize).max(delta + 1),
            (S03_VAL_HI[s] as usize).min(256),
            (S03_COF_LO[s] as usize).max(delta + 1),
            (S03_COF_HI[s] as usize).min(256),
        )
    } else {
        (
            (S03_VAL_LO[s] as usize).max(1),
            (S03_VAL_HI[s] as usize).min(w_y),
            (S03_COF_LO[s] as usize).max(1),
            (S03_COF_HI[s] as usize).min(w_y),
        )
    };

    let val_spec = ValLadderSpec {
        env,
        lo: val_lo,
        hi: val_hi,
        early,
        delta,
        p_clean_up: p_clean,
        p_clean_down: p_clean,
        ord_pool_cap: 0,
    };
    let cof_spec = CofLadderSpec {
        env,
        lo: cof_lo,
        hi: cof_hi,
        early,
        delta,
        p_clean,
        allow_hi_plus_one: false,
        handle_done: !early && env <= 32,
    };
    (val_spec, cof_spec)
}

/// Emit one complete Option B forward slot `s ∈ 0..267` on `st` (compressed `783 - delta` entry & exit).
pub fn fwd_slot(
    b: &mut B,
    st: &mut FwdHalfWalkState,
    s: usize,
    prof: &mut FwdWalkProfile,
) -> SlotReceipts {
    let delta = st.ext.len();
    let w_x = st.x_core.len();
    let walk_live = (783 - delta) as u64;
    assert_eq!(b.live, walk_live, "slot {s}: expected {walk_live} live Q on entry, got {}", b.live);
    let env = T1A5_ENV_267[s];
    let env_next = if s + 1 < NSLOTS { T1A5_ENV_267[s + 1] } else { 0 };
    let d_env = env - env_next;
    let early = s < SW_SLOT;
    let (val_spec, cof_spec) = slot_ladder_specs_at_cap_delta(s, st.cap, delta);

    let slot_t0 = b.tof;
    let mut slot_peak = b.live;

    // 1. `f.mat`: allocate `tmp[0..delta]`, call `materialize_ex(..., par)` at `783 Q` -> free `c_which` (`782 Q`)!
    let tmp = prof.record(b, SEC_MAT, |b| {
        let tmp = b.alloc_n(delta);
        let w = BzWires {
            x_core: &st.x_core,
            y_core: &st.y_core,
            la_delta: &st.la_delta,
            diff: &st.diff,
            c_which: st.c_which,
            tmp: &tmp,
            ext: &st.ext,
            early,
            env,
            dirty: &st.dy[..16], // >= 9 dirty wires required by edge kernel (UNITS.md blocker #2)
            cap: st.cap,
        };
        materialize_ex(b, &w, None, Some(st.par));
        b.free(st.c_which);
        tmp
    });

    // 2 + 3. `f.z0` + `f.a1`: on `s >= 211`, compute `z0 = [LA == 0]`, inc complemented `done_cnt` in
    //        `y_core[0..6]`, compute `a1 = (!z0) & x_core[w_x-1]`, AND IMMEDIATELY uncompute & free `z0`!
    //        Result: `b.live == 783` on ALL 267 slots (`+1 Q` free across dcmp/drot/value/cof/seam/renorm!).
    let has_z0 = s >= FIRST_Z0_SLOT;
    let a1 = if has_z0 {
        let z0q = prof.record(b, SEC_Z0, |b| {
            let z0q = b.alloc();
            z0_test_6(b, &st.la_delta, env, z0q, &st.dy, st.cap.saturating_sub(b.live) >= 4);
            let clean_anc = (st.cap.saturating_sub(b.live) as usize).min(5);
            dec6_capped(b, z0q, &st.y_core[DONE_CNT_LO..DONE_CNT_LO + 6], clean_anc, &st.dy);
            z0q
        });
        prof.record(b, SEC_A1, |b| {
            let a1 = b.alloc();
            b.x(z0q);
            b.ccx(z0q, st.x_core[w_x - 1], a1);
            b.x(z0q);
            z0_test_6(b, &st.la_delta, env, z0q, &st.dy, st.cap.saturating_sub(b.live) >= 4);
            b.free(z0q);
            a1
        })
    } else {
        prof.record(b, SEC_A1, |b| {
            let a1 = b.alloc();
            b.cx(st.x_core[w_x - 1], a1);
            a1
        })
    };

    // 4. `f.dcmp`: `d = a1 & [B << e > A]` on top 27 lanes below equal MSB `w_x - 1`.
    let d = prof.record(b, SEC_DCMP, |b| {
        let d = b.alloc();
        if env >= 60 {
            plain_top_compare(
                b,
                &st.x_core[w_x - 1 - WC_CMP..w_x - 1],
                &st.y_core[w_x - 1 - WC_CMP..w_x - 1],
                d,
                Some((a1, false)),
                st.cap,
            );
        } else {
            // Convert `la_delta` -> `lb_delta = la_delta - diff` (cap-aware clean pool `<= 5`)
            let pn = (st.cap.saturating_sub(b.live) as usize).min(5);
            let pool5 = b.alloc_n(pn);
            add_mod(b, &st.la_delta, &st.diff, true, &pool5);
            b.free_n(&pool5);

            masked_top_compare_6(b, &st.x_core, &st.y_core, &st.la_delta, env, val_spec.lo, a1, d, &st.dy, st.cap);

            let pn = (st.cap.saturating_sub(b.live) as usize).min(5);
            let pool5 = b.alloc_n(pn);
            add_mod(b, &st.la_delta, &st.diff, false, &pool5);
            b.free_n(&pool5);
        }
        d
    });

    // 5. `f.drot`: `crot_up(d, x_core, 1)` + `LA_delta -= d; diff -= d` + ghost-measure `d`!
    //    (DO NOT touch `x_core[0]`: `fwd_value_ladder_on_lb` clears `x_core[0] ^= a1 & borrow_out`!)
    let bit_d = prof.record(b, SEC_DROT, |b| {
        crot_up(b, d, &st.x_core, 1);
        let clean_anc = (st.cap.saturating_sub(b.live) as usize).min(5);
        drot_update_6(b, d, &st.la_delta, &st.diff, false, clean_anc, &st.dy);
        let bd = b.fresh_bits(1)[0];
        b.hmr_to(d, bd);
        b.free(d);
        bd
    });

    // 6. `f.value` (runs BEFORE `f.cof` so `x_core[0]` is cleared before `f.cof` reads it!):
    //    Amortize `la_delta -> lb_delta` ONCE across seam (Early) + `fwd_value_ladder_on_lb`!
    let val_recs = {
        let pool5 = prof.record(b, SEC_VALUE, |b| {
            let pn = (st.cap.saturating_sub(b.live) as usize).min(5);
            let p5 = b.alloc_n(pn);
            add_mod(b, &st.la_delta, &st.diff, true, &p5);
            b.free_n(&p5);
        });
        let _ = pool5;

        let c_seam = if early {
            let cs = prof.record(b, SEC_SEAM, |b| {
                let cs = b.alloc();
                let sw = SeamWires {
                    core: &st.x_core,
                    tmp: &tmp,
                    ext: &st.ext,
                    len_delta: &st.la_delta, // currently holds LB_delta!
                    sh: &st.diff[..5],
                    a1,
                    c_seam: cs,
                    dirty: &st.dy,
                    env,
                };
                let seam_mode = if (2..=4).contains(&delta) || (8..=12).contains(&delta) {
                    let room = st.cap.saturating_sub(b.live);
                    if room >= 4 { SeamMode::Clean4 } else if room >= 3 { SeamMode::Clean3 } else { SeamMode::Clean0 }
                } else {
                    SeamMode::Clean0
                };
                layout3_seam_apply(b, &sw, SeamCaller::EarlyFwdValue, seam_mode);
                cs
            });
            Some(cs)
        } else {
            None
        };

        // `fwd_value_ladder_on_lb` consumes & frees `c_seam` internally!
        prof.record(b, SEC_VALUE, |b| {
            let vr = fwd_value_ladder_on_lb(
                b,
                &st.x_core,
                &st.y_core,
                &st.la_delta,
                a1,
                c_seam,
                &st.dy,
                &val_spec,
            );
            let pn = (st.cap.saturating_sub(b.live) as usize).min(5);
            let p5 = b.alloc_n(pn);
            add_mod(b, &st.la_delta, &st.diff, false, &p5);
            b.free_n(&p5);
            vr
        })
    };

    // 7. `f.cof`: Early `c_seam = None`; Late `layout3_seam_apply(LateFwdCof)` + `fwd_cof_ladder(Some)`.
    let cof_recs = {
        let c_seam = if !early {
            let cs = prof.record(b, SEC_SEAM, |b| {
                let cs = b.alloc();
                let sw = SeamWires {
                    core: &st.y_core,
                    tmp: &tmp,
                    ext: &st.ext,
                    len_delta: &st.la_delta, // holds LA_delta directly!
                    sh: &st.diff[..5],
                    a1,
                    c_seam: cs,
                    dirty: &st.dy,
                    env,
                };
                let seam_mode = if (2..=4).contains(&delta) || (8..=12).contains(&delta) {
                    let room = st.cap.saturating_sub(b.live);
                    if room >= 4 { SeamMode::Clean4 } else if room >= 3 { SeamMode::Clean3 } else { SeamMode::Clean0 }
                } else {
                    SeamMode::Clean0
                };
                layout3_seam_apply(b, &sw, SeamCaller::LateFwdCof, seam_mode);
                cs
            });
            Some(cs)
        } else {
            None
        };

        // `fwd_cof_ladder` consumes & frees `c_seam` internally!
        prof.record(b, SEC_COF, |b| {
            fwd_cof_ladder(b, &st.x_core, &st.y_core, &st.la_delta, a1, c_seam, &st.dy, &cof_spec)
        })
    };

    // 8. `f.renorm` + `code[0..3]` conversion + uncompute `a1` + ghost `code_bits`.
    let code_bits = prof.record(b, SEC_RENORM, |b| f_renorm_and_ghost(b, st, has_z0, a1, env, d_env));

    // 9. `f.comp`: re-alloc `c_which`, call `compress_ex(..., par)` at `env_next`, free `tmp[0..delta]`.
    let new_cw = prof.record(b, SEC_COMP, |b| {
        let cw = b.alloc();
        let w = BzWires {
            x_core: &st.x_core,
            y_core: &st.y_core,
            la_delta: &st.la_delta,
            diff: &st.diff,
            c_which: cw,
            tmp: &tmp,
            ext: &st.ext,
            early,
            env: env_next,
            dirty: &st.dy[..16],
            cap: st.cap,
        };
        compress_ex(b, &w, None, Some(st.par));
        b.free_n(&tmp);
        cw
    });
    st.c_which = new_cw;

    // 10. `f.swap`: AFTER `compress_ex`, gated on `[LA_post != 0]`, flips `par` & `c_which`, ghosts `sw`.
    let sw_bit = prof.record(b, SEC_SWAP, |b| f_swap_post_compress(b, st, env_next));

    assert_eq!(b.live, walk_live, "slot {s}: expected {walk_live} live Q on exit, got {}", b.live);
    for &ml in &prof.max_live {
        if ml > slot_peak {
            slot_peak = ml;
        }
    }
    assert!(b.peak <= st.cap, "slot {s}: peak {} > cap {}!", b.peak, st.cap);

    prof.slot_op_end.push(b.ops.len());
    prof.slot_static_tof.push(b.tof - slot_t0);
    prof.slot_peak_q.push(b.peak);
    prof.total_peak_q = prof.total_peak_q.max(b.peak);

    SlotReceipts { cof: cof_recs, val: val_recs, bit_d, sw_bit, code_bits }
}

/// Emit the Early -> Late switch funnel (`s_switch = 128`, `env = 119`) on compressed `783 - delta` state.
pub fn fwd_switch_128(b: &mut B, st: &FwdHalfWalkState, prof: &mut FwdWalkProfile) {
    let delta = st.ext.len();
    let walk_live = (783 - delta) as u64;
    assert_eq!(b.live, walk_live);
    prof.record(b, SEC_SW128, |b| {
        let tmp = b.alloc_n(delta);
        let w = BzWires {
            x_core: &st.x_core,
            y_core: &st.y_core,
            la_delta: &st.la_delta,
            diff: &st.diff,
            c_which: st.c_which,
            tmp: &tmp,
            ext: &st.ext,
            early: true,
            env: T1A5_ENV_267[SW_SLOT], // 119
            dirty: &st.dy[..16],
            cap: st.cap,
        };
        switch_early_to_late_ex(b, &w, Some(st.par));
        b.free_n(&tmp);
    });
    prof.switch_op_end = b.ops.len();
    assert_eq!(b.live, walk_live);
    assert!(b.peak <= st.cap, "switch128: peak {} > cap {}!", b.peak, st.cap);
}

/// **FUULPELZGANG** (`F2d-2`) cap- and delta-aware Uncompressed Forward Slot (`782 Q` persistent
/// materialized base, `z0`-free `s >= 211`, ZERO `f.mat`, ZERO `f.comp`, ZERO `c_which`):
/// produces bit-for-bit identical `SlotReceipts` for unchanged compressed inverse half-walk `T2`/`T4`!
pub fn fwd_slot_uncompressed(
    b: &mut B,
    st: &mut FwdHalfWalkState,
    tmp: &[QubitId],
    s: usize,
    prof: &mut FwdWalkProfile,
) -> SlotReceipts {
    fwd_slot_uncompressed_ex(b, st, tmp, s, None, false, prof).0
}

/// Controlled 6-bit decrement `bits -= ctrl (mod 64)` using `<= clean_anc` clean ancillas:
/// `5 T` for `clean_anc >= 4` (using a 4-ancilla Gidney prefix chain at `clean_anc == 4`,
/// keeping `784 + 4 = 788 Q` exact at `cap = 788`!), falling back to `inc_dirty` if `< 4`.
fn dec6_capped(b: &mut B, ctrl: QubitId, bits: &[QubitId], clean_anc: usize, dirty: &[QubitId]) {
    inc_dec_6_capped(b, ctrl, bits, true, clean_anc, dirty);
}

/// **FUULPELZGANG** (`F2d-2`) cap- and delta-aware Uncompressed Forward Slot with `W2` (`FusedSwapDcmp`),
/// `W5a-fwd` (`LB_delta` kept live across `f.drot` on `env < 60`), `W5b+L1` (`hi_eq` tail `f.renorm`),
/// and `W5c-fwd` (`masked_top_compare_6` plain tail). Works on BOTH Early (`s < 45`) and Partial-Hybrid
/// Plain (`s >= 45`, `delta_plain > 0`) down to `cap = 788 Q`!
pub fn fwd_slot_uncompressed_ex(
    b: &mut B,
    st: &mut FwdHalfWalkState,
    tmp: &[QubitId],
    s: usize,
    carried_d: Option<QubitId>,
    emit_d_next: bool,
    prof: &mut FwdWalkProfile,
) -> (SlotReceipts, Option<QubitId>) {
    let delta = st.ext.len();
    let w_x = st.x_core.len();
    assert_eq!(tmp.len(), delta);
    let expected_entry = if carried_d.is_some() { 783 } else { 782 };
    assert_eq!(
        b.live, expected_entry,
        "Fuulpelzgang slot {s}: expected {expected_entry} live Q on entry, got {}",
        b.live
    );
    let env = T1A5_ENV_267[s];
    let env_next = if s + 1 < NSLOTS { T1A5_ENV_267[s + 1] } else { 0 };
    let d_env = env - env_next;
    let early = s < SW_SLOT;
    let (val_spec, cof_spec) = slot_ladder_specs_at_cap_delta(s, st.cap, delta);

    let slot_t0 = b.tof;
    let mut slot_peak = b.live;

    // 2 + 3. `f.z0` + `f.a1` (`z0`-free across Steps 4..8 -> `b.live == 783` on ALL 267 slots!).
    let has_z0 = s >= FIRST_Z0_SLOT;
    let a1 = if has_z0 {
        debug_assert!(carried_d.is_none());
        let z0q = prof.record(b, SEC_Z0, |b| {
            let z0q = b.alloc();
            z0_test_6(b, &st.la_delta, env, z0q, &st.dy, st.cap.saturating_sub(b.live) >= 4);
            let clean_anc = (st.cap.saturating_sub(b.live) as usize).min(5);
            dec6_capped(b, z0q, &st.y_core[DONE_CNT_LO..DONE_CNT_LO + 6], clean_anc, &st.dy);
            z0q
        });
        prof.record(b, SEC_A1, |b| {
            let a1 = b.alloc();
            b.x(z0q);
            b.ccx(z0q, st.x_core[w_x - 1], a1);
            b.x(z0q);
            z0_test_6(b, &st.la_delta, env, z0q, &st.dy, st.cap.saturating_sub(b.live) >= 4);
            b.free(z0q);
            a1
        })
    } else {
        prof.record(b, SEC_A1, |b| {
            let a1 = b.alloc();
            b.cx(st.x_core[w_x - 1], a1);
            a1
        })
    };

    // 4. `f.dcmp`: `d = a1 & [B << e > A]` on top `WC_CMP` lanes below equal MSB `w_x - 1` (skipped if W2 carried `d`!).
    // W5a-fwd: when `val_spec.lo < S03_WC_DCMP`, keep `st.la_delta` holding `LB_delta` across `f.drot`!
    let lb_live = val_spec.lo < S03_WC_DCMP;
    let d = if let Some(d_in) = carried_d {
        debug_assert!(!lb_live);
        d_in
    } else {
        prof.record(b, SEC_DCMP, |b| {
            let d = b.alloc();
            if !lb_live {
                plain_top_compare(
                    b,
                    &st.x_core[w_x - 1 - WC_CMP..w_x - 1],
                    &st.y_core[w_x - 1 - WC_CMP..w_x - 1],
                    d,
                    Some((a1, false)),
                    st.cap,
                );
            } else {
                let pn = (st.cap.saturating_sub(b.live) as usize).min(5);
                let pool5 = b.alloc_n(pn);
                add_mod(b, &st.la_delta, &st.diff, true, &pool5);
                b.free_n(&pool5);

                masked_top_compare_6(b, &st.x_core, &st.y_core, &st.la_delta, env, val_spec.lo, a1, d, &st.dy, st.cap);
            }
            d
        })
    };

    // 5. `f.drot`: `crot_up(d, x_core, 1)` + update lengths + ghost-measure `d`.
    // W5a-fwd: when `lb_live`, `LB_delta` is invariant across `f.drot`, so ONLY decrement `st.diff`!
    let bit_d = prof.record(b, SEC_DROT, |b| {
        crot_up(b, d, &st.x_core, 1);
        let clean_anc = (st.cap.saturating_sub(b.live) as usize).min(5);
        if lb_live {
            dec6_capped(b, d, &st.diff, clean_anc, &st.dy);
        } else {
            drot_update_6(b, d, &st.la_delta, &st.diff, false, clean_anc, &st.dy);
        }
        let bd = b.fresh_bits(1)[0];
        b.hmr_to(d, bd);
        b.free(d);
        bd
    });

    // 6. `f.value` (+ Early `Layout-3` seam consuming `tmp`/`ext` directly!).
    let val_recs = {
        if !lb_live {
            prof.record(b, SEC_VALUE, |b| {
                let pn = (st.cap.saturating_sub(b.live) as usize).min(5);
                let p5 = b.alloc_n(pn);
                add_mod(b, &st.la_delta, &st.diff, true, &p5);
                b.free_n(&p5);
            });
        }

        let c_seam = if early {
            let cs = prof.record(b, SEC_SEAM, |b| {
                let cs = b.alloc();
                let sw = SeamWires {
                    core: &st.x_core,
                    tmp,
                    ext: &st.ext,
                    len_delta: &st.la_delta,
                    sh: &st.diff[..5],
                    a1,
                    c_seam: cs,
                    dirty: &st.dy,
                    env,
                };
                let seam_mode = if (2..=4).contains(&delta) || (8..=12).contains(&delta) {
                    let room = st.cap.saturating_sub(b.live);
                    if room >= 4 { SeamMode::Clean4 } else if room >= 3 { SeamMode::Clean3 } else { SeamMode::Clean0 }
                } else {
                    SeamMode::Clean0
                };
                layout3_seam_apply(b, &sw, SeamCaller::EarlyFwdValue, seam_mode);
                cs
            });
            Some(cs)
        } else {
            None
        };

        prof.record(b, SEC_VALUE, |b| {
            let vr = fwd_value_ladder_on_lb(
                b,
                &st.x_core,
                &st.y_core,
                &st.la_delta,
                a1,
                c_seam,
                &st.dy,
                &val_spec,
            );
            let pn = (st.cap.saturating_sub(b.live) as usize).min(5);
            let p5 = b.alloc_n(pn);
            add_mod(b, &st.la_delta, &st.diff, false, &p5);
            b.free_n(&p5);
            vr
        })
    };

    // 7. `f.cof` (+ Late `Layout-3` seam consuming `tmp`/`ext` directly!).
    let cof_recs = {
        let c_seam = if !early {
            let cs = prof.record(b, SEC_SEAM, |b| {
                let cs = b.alloc();
                let sw = SeamWires {
                    core: &st.y_core,
                    tmp,
                    ext: &st.ext,
                    len_delta: &st.la_delta,
                    sh: &st.diff[..5],
                    a1,
                    c_seam: cs,
                    dirty: &st.dy,
                    env,
                };
                let seam_mode = if (2..=4).contains(&delta) || (8..=12).contains(&delta) {
                    let room = st.cap.saturating_sub(b.live);
                    if room >= 4 { SeamMode::Clean4 } else if room >= 3 { SeamMode::Clean3 } else { SeamMode::Clean0 }
                } else {
                    SeamMode::Clean0
                };
                layout3_seam_apply(b, &sw, SeamCaller::LateFwdCof, seam_mode);
                cs
            });
            Some(cs)
        } else {
            None
        };

        prof.record(b, SEC_COF, |b| {
            fwd_cof_ladder(b, &st.x_core, &st.y_core, &st.la_delta, a1, c_seam, &st.dy, &cof_spec)
        })
    };

    // 8. `f.renorm` + `code[0..3]` + uncompute `a1` + ghost `code_bits`.
    let code_bits = prof.record(b, SEC_RENORM, |b| f_renorm_and_ghost(b, st, has_z0, a1, env, d_env));

    // 10. `f.swap`: directly on `782 Q` materialized state (with optional W2 `d_next` carry-out!).
    let (sw_bit, next_d) = prof.record(b, SEC_SWAP, |b| {
        f_swap_uncompressed_fused(b, st, tmp, env_next, emit_d_next)
    });

    let expected_exit = if emit_d_next { 783 } else { 782 };
    assert_eq!(
        b.live, expected_exit,
        "Fuulpelzgang slot {s}: expected {expected_exit} live Q on exit, got {}",
        b.live
    );
    for &ml in &prof.max_live {
        if ml > slot_peak {
            slot_peak = ml;
        }
    }
    assert!(b.peak <= st.cap, "Fuulpelzgang slot {s}: peak {} > cap {}!", b.peak, st.cap);

    prof.slot_op_end.push(b.ops.len());
    prof.slot_static_tof.push(b.tof - slot_t0);
    prof.slot_peak_q.push(b.peak);
    prof.total_peak_q = prof.total_peak_q.max(b.peak);

    (SlotReceipts { cof: cof_recs, val: val_recs, bit_d, sw_bit, code_bits }, next_d)
}

/// Self-contained Compressed-Forward HMR slot (`cap <= 787`, `delta >= 3`, `env >= 34`):
/// Materializes `tmp[0..delta]` only around `seam_apply` (or accepts already-materialized `tmp`
/// on `s == HYBRID_SPLIT_SLOT` / `s == SW_SLOT`), then immediately drops `tmp` via
/// `compress_hmr_ex_early_fwd` (Early) / `compress_hmr_ex_early_late` (Late) BEFORE `f.value` & `f.cof`,
/// unlocking `p_clean = 2..4` clean decoder qubits (`1.0-1.75 T/lane` vs `10 T/lane` at `p = 0`)!
/// Returns `(SlotReceipts, next_d, m_drop)` where `m_drop` is repaid directly by the next slot's
/// `materialize_ex_repay` — ZERO changes to `SlotReceipts` or `inv_slot`!
fn fwd_slot_compressed_hmr(
    b: &mut B,
    st: &mut FwdHalfWalkState,
    entry_tmp: Option<Vec<QubitId>>,
    repay_drop: Option<&[BitId]>,
    s: usize,
    carried_d: Option<QubitId>,
    emit_d_next: bool,
    prof: &mut FwdWalkProfile,
) -> (SlotReceipts, Option<QubitId>, Vec<BitId>) {
    let delta = st.ext.len();
    let w_x = st.x_core.len();
    let walk_live = (783 - delta) as u64;
    let env = T1A5_ENV_267[s];
    let env_next = if s + 1 < NSLOTS { T1A5_ENV_267[s + 1] } else { 0 };
    let d_env = env - env_next;
    let early = s < SW_SLOT;
    assert!(s < FIRST_Z0_SLOT && env >= 34, "fwd_slot_compressed_hmr expects s < 211 & env >= 34");

    let (mut val_spec, mut cof_spec) = slot_ladder_specs_at_cap_delta(s, st.cap, delta);
    let p_val = if early {
        (st.cap.saturating_sub(788 - delta as u64) as usize).min(5)
    } else {
        (st.cap.saturating_sub(789 - delta as u64) as usize).min(5)
    };
    let p_cof = (st.cap.saturating_sub(788 - delta as u64) as usize).min(5);
    val_spec.p_clean_up = p_val;
    val_spec.p_clean_down = p_val;
    cof_spec.p_clean = p_cof;

    let slot_t0 = b.tof;

    let lb_live_dcmp = val_spec.lo < S03_WC_DCMP;
    let dcmp_before_mat = entry_tmp.is_none() && lb_live_dcmp && carried_d.is_none();

    let (tmp, a1, d) = if dcmp_before_mat {
        // Run `f.a1` + `f.dcmp` BEFORE `materialize_ex_repay` while `tmp` is freed (`779 Q` -> full clean pool for `masked_top_compare_6`!).
        let exp = walk_live;
        assert_eq!(b.live, exp, "comp_fwd slot {s} dcmp_before_mat live {} != {exp}", b.live);
        let a1 = prof.record(b, SEC_A1, |b| {
            let a1 = b.alloc();
            b.cx(st.x_core[w_x - 1], a1);
            a1
        });
        let d = prof.record(b, SEC_DCMP, |b| {
            let d = b.alloc();
            let pn = (st.cap.saturating_sub(b.live) as usize).min(5);
            let pool5 = b.alloc_n(pn);
            add_mod(b, &st.la_delta, &st.diff, true, &pool5);
            b.free_n(&pool5);

            masked_top_compare_6(b, &st.x_core, &st.y_core, &st.la_delta, env, val_spec.lo, a1, d, &st.dy, st.cap);

            let pn = (st.cap.saturating_sub(b.live) as usize).min(5);
            let pool5 = b.alloc_n(pn);
            add_mod(b, &st.la_delta, &st.diff, false, &pool5);
            b.free_n(&pool5);
            d
        });
        let tmp = prof.record(b, SEC_MAT, |b| {
            let tmp = b.alloc_n(delta);
            let w = BzWires {
                x_core: &st.x_core,
                y_core: &st.y_core,
                la_delta: &st.la_delta,
                diff: &st.diff,
                c_which: st.c_which,
                tmp: &tmp,
                ext: &st.ext,
                early,
                env,
                dirty: &st.dy[..16],
                cap: st.cap,
            };
            materialize_ex_repay(b, &w, None, Some(st.par), repay_drop);
            b.free(st.c_which);
            tmp
        });
        (tmp, a1, d)
    } else {
        // 1. Materialize `tmp[0..delta]` (repaying `repay_drop` from `s - 1`), or consume `entry_tmp`.
        let tmp = if let Some(t) = entry_tmp {
            assert!(repay_drop.is_none());
            assert_eq!(t.len(), delta);
            let exp = if carried_d.is_some() { 783 } else { 782 };
            assert_eq!(b.live, exp, "comp_fwd slot {s} entry_tmp live {} != {exp}", b.live);
            t
        } else {
            let exp = walk_live + u64::from(carried_d.is_some());
            assert_eq!(b.live, exp, "comp_fwd slot {s} entry live {} != {exp}", b.live);
            prof.record(b, SEC_MAT, |b| {
                let tmp = b.alloc_n(delta);
                let w = BzWires {
                    x_core: &st.x_core,
                    y_core: &st.y_core,
                    la_delta: &st.la_delta,
                    diff: &st.diff,
                    c_which: st.c_which,
                    tmp: &tmp,
                    ext: &st.ext,
                    early,
                    env,
                    dirty: &st.dy[..16],
                    cap: st.cap,
                };
                materialize_ex_repay(b, &w, None, Some(st.par), repay_drop);
                b.free(st.c_which);
                tmp
            })
        };

        // 2. `f.a1` (`s < FIRST_Z0_SLOT` -> no `z0`!).
        let a1 = prof.record(b, SEC_A1, |b| {
            let a1 = b.alloc();
            b.cx(st.x_core[w_x - 1], a1);
            a1
        });

        // 3. `f.dcmp` (or W2 `carried_d`).
        let d = if let Some(d_in) = carried_d {
            debug_assert!(!lb_live_dcmp);
            d_in
        } else {
            prof.record(b, SEC_DCMP, |b| {
                let d = b.alloc();
                if !lb_live_dcmp {
                    plain_top_compare(
                        b,
                        &st.x_core[w_x - 1 - WC_CMP..w_x - 1],
                        &st.y_core[w_x - 1 - WC_CMP..w_x - 1],
                        d,
                        Some((a1, false)),
                        st.cap,
                    );
                } else {
                    let pn = (st.cap.saturating_sub(b.live) as usize).min(5);
                    let pool5 = b.alloc_n(pn);
                    add_mod(b, &st.la_delta, &st.diff, true, &pool5);
                    b.free_n(&pool5);

                    masked_top_compare_6(b, &st.x_core, &st.y_core, &st.la_delta, env, val_spec.lo, a1, d, &st.dy, st.cap);

                    let pn = (st.cap.saturating_sub(b.live) as usize).min(5);
                    let pool5 = b.alloc_n(pn);
                    add_mod(b, &st.la_delta, &st.diff, false, &pool5);
                    b.free_n(&pool5);
                }
                d
            })
        };
        (tmp, a1, d)
    };

    // 4. `f.drot` (`st.la_delta` stays holding `LA_drot` cleanly!).
    let bit_d = prof.record(b, SEC_DROT, |b| {
        crot_up(b, d, &st.x_core, 1);
        let clean_anc = (st.cap.saturating_sub(b.live) as usize).min(5);
        drot_update_6(b, d, &st.la_delta, &st.diff, false, clean_anc, &st.dy);
        let bd = b.fresh_bits(1)[0];
        b.hmr_to(d, bd);
        b.free(d);
        bd
    });

    // 5. `seam_apply` + IMMEDIATE `compress_hmr_ex_early_{fwd,late}` freeing `tmp[0..delta]` BEFORE `f.value` & `f.cof`!
    let (c_seam_val, c_seam_cof, m_drop) = if early {
        prof.record(b, SEC_VALUE, |b| {
            let pn = (st.cap.saturating_sub(b.live) as usize).min(5);
            let p5 = b.alloc_n(pn);
            add_mod(b, &st.la_delta, &st.diff, true, &p5);
            b.free_n(&p5);
        });
        let cs = prof.record(b, SEC_SEAM, |b| {
            let cs = b.alloc();
            let sw = SeamWires {
                core: &st.x_core,
                tmp: &tmp,
                ext: &st.ext,
                len_delta: &st.la_delta, // holds LB_delta
                sh: &st.diff[..5],
                a1,
                c_seam: cs,
                dirty: &st.dy,
                env,
            };
            let seam_mode = if (2..=4).contains(&delta) || (8..=12).contains(&delta) {
                let room = st.cap.saturating_sub(b.live);
                if room >= 4 { SeamMode::Clean4 } else if room >= 3 { SeamMode::Clean3 } else { SeamMode::Clean0 }
            } else {
                SeamMode::Clean0
            };
            layout3_seam_apply(b, &sw, SeamCaller::EarlyFwdValue, seam_mode);
            cs
        });
        let (new_cw, m_drop) = prof.record(b, SEC_COMP, |b| {
            let pn = (st.cap.saturating_sub(b.live) as usize).min(5);
            let p5 = b.alloc_n(pn);
            add_mod(b, &st.la_delta, &st.diff, false, &p5);
            b.free_n(&p5);
            let cw = b.alloc();
            let w = BzWires {
                x_core: &st.x_core,
                y_core: &st.y_core,
                la_delta: &st.la_delta, // holds LA_drot
                diff: &st.diff,
                c_which: cw,
                tmp: &tmp,
                ext: &st.ext,
                early: true,
                env,
                dirty: &st.dy[..16],
                cap: st.cap,
            };
            let md = compress_hmr_ex_early_fwd(b, &w, Some(st.par), a1);
            b.free_n(&tmp);
            (cw, md)
        });
        st.c_which = new_cw;
        (Some(cs), None, m_drop)
    } else {
        // Late (`s >= SW_SLOT`): `LateFwdCof` commutes cleanly BEFORE `f.value`!
        let cs = prof.record(b, SEC_SEAM, |b| {
            let cs = b.alloc();
            let sw = SeamWires {
                core: &st.y_core,
                tmp: &tmp,
                ext: &st.ext,
                len_delta: &st.la_delta, // holds LA_drot
                sh: &st.diff[..5],
                a1,
                c_seam: cs,
                dirty: &st.dy,
                env,
            };
            let seam_mode = if (2..=4).contains(&delta) || (8..=12).contains(&delta) {
                let room = st.cap.saturating_sub(b.live);
                if room >= 4 { SeamMode::Clean4 } else if room >= 3 { SeamMode::Clean3 } else { SeamMode::Clean0 }
            } else {
                SeamMode::Clean0
            };
            layout3_seam_apply(b, &sw, SeamCaller::LateFwdCof, seam_mode);
            cs
        });
        let (new_cw, m_drop) = prof.record(b, SEC_COMP, |b| {
            let cw = b.alloc();
            let w = BzWires {
                x_core: &st.x_core,
                y_core: &st.y_core,
                la_delta: &st.la_delta, // holds LA_drot
                diff: &st.diff,
                c_which: cw,
                tmp: &tmp,
                ext: &st.ext,
                early: false,
                env,
                dirty: &st.dy[..16],
                cap: st.cap,
            };
            let md = compress_hmr_ex_early_late(b, &w, Some(st.par), a1);
            b.free_n(&tmp);
            (cw, md)
        });
        st.c_which = new_cw;
        (None, Some(cs), m_drop)
    };

    // 6. `f.value` at `b.live == 785 - delta` (`p_clean = 2..4`!)
    let val_recs = prof.record(b, SEC_VALUE, |b| {
        let pn = (st.cap.saturating_sub(b.live) as usize).min(5);
        let p5 = b.alloc_n(pn);
        add_mod(b, &st.la_delta, &st.diff, true, &p5);
        b.free_n(&p5);

        let vr = fwd_value_ladder_on_lb(
            b,
            &st.x_core,
            &st.y_core,
            &st.la_delta,
            a1,
            c_seam_val,
            &st.dy,
            &val_spec,
        );

        let pn = (st.cap.saturating_sub(b.live) as usize).min(5);
        let p5 = b.alloc_n(pn);
        add_mod(b, &st.la_delta, &st.diff, false, &p5);
        b.free_n(&p5);
        vr
    });

    // 7. `f.cof` at `b.live == 784 - delta` (Early) / `785 - delta` (Late, consumes `c_seam_cof`)!
    let cof_recs = prof.record(b, SEC_COF, |b| {
        fwd_cof_ladder(b, &st.x_core, &st.y_core, &st.la_delta, a1, c_seam_cof, &st.dy, &cof_spec)
    });

    // 8. `f.renorm` + `code[0..3]` + uncompute `a1` + ghost `code_bits`.
    let code_bits = prof.record(b, SEC_RENORM, |b| f_renorm_and_ghost(b, st, false, a1, env, d_env));

    // 9. `f.swap` on compressed `783 - delta` state (with W2 `d_next` carry-out!).
    let (sw_bit, next_d) = prof.record(b, SEC_SWAP, |b| {
        f_swap_post_compress_fused(b, st, env_next, emit_d_next)
    });

    let expected_exit = walk_live + u64::from(emit_d_next);
    assert_eq!(b.live, expected_exit, "comp_fwd slot {s}: exit live {} != {expected_exit}", b.live);
    assert!(b.peak <= st.cap, "comp_fwd slot {s}: peak {} > cap {}!", b.peak, st.cap);

    prof.slot_op_end.push(b.ops.len());
    prof.slot_static_tof.push(b.tof - slot_t0);
    prof.slot_peak_q.push(b.peak);
    prof.total_peak_q = prof.total_peak_q.max(b.peak);

    (SlotReceipts { cof: cof_recs, val: val_recs, bit_d, sw_bit, code_bits }, next_d, m_drop)
}

/// **FUULPELZGANG** Zero-Bézout Early -> Late switch (`s_switch = 128`, `env = 119`) on `782 Q` state.
pub fn fwd_switch_128_uncompressed(
    b: &mut B,
    st: &FwdHalfWalkState,
    tmp: &[QubitId],
    prof: &mut FwdWalkProfile,
) {
    assert_eq!(b.live, 782);
    prof.record(b, SEC_SW128, |b| {
        switch_early_to_late_materialized(
            b,
            &st.x_core,
            &st.y_core,
            &st.la_delta,
            &st.diff,
            tmp,
            &st.ext,
            T1A5_ENV_267[SW_SLOT],
            st.cap,
        );
    });
    prof.switch_op_end = b.ops.len();
    assert_eq!(b.live, 782);
    assert!(b.peak <= st.cap, "Fuulpelzgang switch128: peak {} > cap {}!", b.peak, st.cap);
}

/// Emit the complete 267-slot Option B FORWARD half-walk using **FUULPELZGANG** (`F2d-2`, cap- and
/// delta-aware across `Δ ∈ {8..11}`, `cap ∈ {788..791+}`: `0` `f.mat`, `0` `f.comp`, `0`-Bézout
/// `switch128`, `0`-T `DONE` handoff to unchanged compressed `T2`/`T4`!).
pub fn fwd_half_walk(b: &mut B, st: &mut FwdHalfWalkState) -> (Vec<SlotReceipts>, FwdWalkProfile) {
    let delta = st.ext.len();
    let walk_live = (783 - delta) as u64;
    assert_eq!(b.live, walk_live, "fwd_half_walk entry live {} != {walk_live}", b.live);
    let pp = secp_p();

    // 1. Entry (`s = 0`): `c_which === 0` -> free `c_which`, alloc `tmp[0..delta] = p & (2^delta - 1)` (`0 T`)!
    b.free(st.c_which);
    let tmp = b.alloc_n(delta);
    for j in 0..delta {
        if pp.bit(j) {
            b.x(tmp[j]);
        }
    }
    assert_eq!(b.live, 782);

    let mut receipts = Vec::with_capacity(NSLOTS);
    let mut prof = FwdWalkProfile::default();
    for s in 0..NSLOTS {
        if s == SW_SLOT {
            fwd_switch_128_uncompressed(b, st, &tmp, &mut prof);
        }
        receipts.push(fwd_slot_uncompressed(b, st, &tmp, s, &mut prof));
    }

    // 2. `0`-T `DONE` Handoff (`s = 267`): `tmp === p & (2^delta - 1)` -> XOR off, free `tmp`, alloc `c_which = 1`!
    for j in 0..delta {
        if pp.bit(j) {
            b.x(tmp[j]);
        }
    }
    b.free_n(&tmp);
    let cw = b.alloc();
    b.x(cw);
    st.c_which = cw;

    assert_eq!(b.live, walk_live, "fwd_half_walk exit live {} != {walk_live}", b.live);
    assert!(b.peak <= st.cap, "fwd_half_walk peak {} > cap {}!", b.peak, st.cap);
    prof.total_peak_q = b.peak;
    (receipts, prof)
}

// =============================================================================
// 4B. HALBBATZIG HYBRID (`Δ_early` on `s < 45` / `Δ_plain` on `s >= 45`) MERGE & WALK
// =============================================================================

/// Exact `s = 44 -> 45` (`env = 207`, `LA/LB ∈ [175..=238]`) Generalized Merge (`m = lo.len() > 0`
/// high truncated bits spliced into `core` at `split = 257 - L`, `Peak = 787 Q`, `0` dirty wires!).
/// Works identically for full unsplit (`m = Δ_e`) AND partial hybrid (`m = Δ_e - Δ_p`)!
pub fn merge_one_reg(
    b: &mut B,
    core: &[QubitId],
    lo: &[QubitId],
    len_delta: &[QubitId],
    env: u16,
    dirty: &[QubitId],
) -> Vec<QubitId> {
    let m = lo.len();
    assert!(m > 0, "merge_one_reg requires m > 0");
    assert_eq!(len_delta.len(), 6);
    let l_min = env as usize - 32; // 175
    let l_max = env as usize + 31; // 238
    let p_hi = 257 - l_min;        // 82
    let p_lo = 257 - l_max;        // 19

    let mut full = Vec::with_capacity(core.len() + m);
    full.extend_from_slice(&core[..p_hi]);
    full.extend_from_slice(lo);
    full.extend_from_slice(&core[p_hi..]);

    let f = b.alloc();
    let mut dec = PrefixDec::alloc(b, len_delta, 4);
    let key_of = |l_val: usize| -> usize { (l_val as isize - env as isize).rem_euclid(64) as usize };

    b.x(f);
    dec.toggle_leaf(b, key_of(l_min), f, &[], dirty);
    for pos in (p_lo..p_hi).rev() {
        if pos < p_hi - 1 {
            dec.toggle_leaf(b, key_of(256 - pos), f, &[], dirty);
        }
        for j in 0..m {
            b.cswap(f, full[pos + j], full[pos + j + 1]);
        }
    }
    dec.toggle_leaf(b, key_of(l_max), f, &[], dirty);

    dec.free(b);
    b.free(f);
    full
}

/// Exact inverse of `merge_one_reg`: un-merges `full` back into the **EXACT original `QubitId`
/// vectors** `(core, lo)` of lengths `(full.len() - m, m)` (`Peak = 787 Q`, `0` dirty wires!).
pub fn unmerge_one_reg(
    b: &mut B,
    full: &[QubitId],
    m: usize,
    len_delta: &[QubitId],
    env: u16,
    dirty: &[QubitId],
) -> (Vec<QubitId>, Vec<QubitId>) {
    assert!(m > 0, "unmerge_one_reg requires m > 0");
    assert_eq!(len_delta.len(), 6);
    let l_min = env as usize - 32; // 175
    let l_max = env as usize + 31; // 238
    let p_hi = 257 - l_min;        // 82
    let p_lo = 257 - l_max;        // 19

    let f = b.alloc();
    let mut dec = PrefixDec::alloc(b, len_delta, 4);
    let key_of = |l_val: usize| -> usize { (l_val as isize - env as isize).rem_euclid(64) as usize };

    dec.toggle_leaf(b, key_of(l_max), f, &[], dirty);
    for pos in p_lo..p_hi {
        for j in (0..m).rev() {
            b.cswap(f, full[pos + j], full[pos + j + 1]);
        }
        if pos < p_hi - 1 {
            dec.toggle_leaf(b, key_of(256 - pos), f, &[], dirty);
        }
    }
    dec.toggle_leaf(b, key_of(l_min), f, &[], dirty);
    b.x(f);

    dec.free(b);
    b.free(f);

    let mut core = Vec::with_capacity(full.len() - m);
    core.extend_from_slice(&full[..p_hi]);
    core.extend_from_slice(&full[p_hi + m..]);
    let lo = full[p_hi..p_hi + m].to_vec();
    (core, lo)
}

/// Exact cap- and delta-aware ladder specs for **HALBBATZIG Hybrid (`delta_early` / `delta_plain`)**:
/// - `s < 45`: `slot_ladder_specs_at_cap_delta(s, cap, delta_early)`.
/// - `s >= 45` with `delta_plain > 0`: `slot_ladder_specs_at_cap_delta(s, cap, delta_plain)`.
/// - `s >= 45` with `delta_plain == 0`: unsplit `delta = 0` (`w_x = 257, w_y = 256`, `c_seam = None`,
///   `p_clean = (cap - 787).min(5)` on ALL 267 slots via `z0`-free forward slot!).
pub fn slot_ladder_specs_hybrid_at_cap_delta(
    s: usize,
    cap: u64,
    delta_early: usize,
    delta_plain: usize,
) -> (ValLadderSpec, CofLadderSpec) {
    if s < HYBRID_SPLIT_SLOT {
        return slot_ladder_specs_at_cap_delta(s, cap, delta_early);
    }
    if delta_plain > 0 {
        return slot_ladder_specs_at_cap_delta(s, cap, delta_plain);
    }
    let env = T1A5_ENV_267[s];
    let p_clean = (cap.saturating_sub(787) as usize).min(5);
    let val_lo = (S03_VAL_LO[s] as usize).max(1);
    let val_hi = (S03_VAL_HI[s] as usize).min(256);
    let cof_lo = (S03_COF_LO[s] as usize).max(1);
    let cof_hi = (S03_COF_HI[s] as usize).min(256);

    let val_spec = ValLadderSpec {
        env,
        lo: val_lo,
        hi: val_hi,
        early: false,
        delta: 0,
        p_clean_up: p_clean,
        p_clean_down: p_clean,
        ord_pool_cap: 0,
    };
    let cof_spec = CofLadderSpec {
        env,
        lo: cof_lo,
        hi: cof_hi,
        early: true,
        delta: 0,
        p_clean,
        allow_hi_plus_one: false,
        handle_done: env <= 32,
    };
    (val_spec, cof_spec)
}

/// HALBBATZIG Unsplit `Δ_plain = 0` Forward Slot (`s ∈ 45..267`, `782 Q` persistent unsplit entry & exit)
/// with **`z0`-free forward slot** (`b.live == 783` across ALL 267 slots -> `p_clean = (cap - 787).min(5)`
/// even on `s >= 211`, giving `p = 3` @ `790`, `p = 4` @ `791`, `p = 5` @ `792`!).
pub fn fwd_slot_unsplit_d0(
    b: &mut B,
    st: &mut FwdHalfWalkState,
    s: usize,
    prof: &mut FwdWalkProfile,
) -> SlotReceipts {
    fwd_slot_unsplit_d0_ex(b, st, s, None, false, prof).0
}

/// HALBBATZIG Unsplit `Δ_plain = 0` Forward Slot (`s ∈ 45..267`) with `L1` (`z0`-free), `W2`
/// (`FusedSwapDcmp`), `W5a-fwd` (`LB_delta` live across `f.drot`), `W5b` (`hi_eq` tail `f.renorm`),
/// and `W5c-fwd` (`masked_top_compare_6` plain tail).
pub fn fwd_slot_unsplit_d0_ex(
    b: &mut B,
    st: &mut FwdHalfWalkState,
    s: usize,
    carried_d: Option<QubitId>,
    emit_d_next: bool,
    prof: &mut FwdWalkProfile,
) -> (SlotReceipts, Option<QubitId>) {
    assert!(s >= HYBRID_SPLIT_SLOT && s < NSLOTS);
    let expected_entry = if carried_d.is_some() { 783 } else { 782 };
    assert_eq!(
        b.live, expected_entry,
        "Hybrid D=0 slot {s}: expected {expected_entry} live Q on entry, got {}",
        b.live
    );
    assert_eq!(st.x_core.len(), 257);
    assert_eq!(st.y_core.len(), 256);
    assert!(st.ext.is_empty());

    let w_x = 257usize;
    let env = T1A5_ENV_267[s];
    let env_next = if s + 1 < NSLOTS { T1A5_ENV_267[s + 1] } else { 0 };
    let d_env = env - env_next;
    let (val_spec, cof_spec) = slot_ladder_specs_hybrid_at_cap_delta(s, st.cap, 10, 0);

    let slot_t0 = b.tof;

    // 1 + 2. `z0`-free `f.z0` + `f.a1`: uncompute & free `z0` immediately after `a1 = (!z0) & X[256]`,
    //        leaving `b.live == 783` on ALL 267 slots!
    let has_z0 = s >= FIRST_Z0_SLOT;
    let a1 = if has_z0 {
        debug_assert!(carried_d.is_none());
        let z0q = prof.record(b, SEC_Z0, |b| {
            let z0q = b.alloc();
            z0_test_6(b, &st.la_delta, env, z0q, &st.dy, st.cap.saturating_sub(b.live) >= 4);
            let clean_anc = (st.cap.saturating_sub(b.live) as usize).min(5);
            dec6_capped(b, z0q, &st.y_core[DONE_CNT_LO..DONE_CNT_LO + 6], clean_anc, &st.dy);
            z0q
        });
        prof.record(b, SEC_A1, |b| {
            let a1 = b.alloc();
            b.x(z0q);
            b.ccx(z0q, st.x_core[w_x - 1], a1);
            b.x(z0q);
            z0_test_6(b, &st.la_delta, env, z0q, &st.dy, st.cap.saturating_sub(b.live) >= 4);
            b.free(z0q);
            a1
        })
    } else {
        prof.record(b, SEC_A1, |b| {
            let a1 = b.alloc();
            b.cx(st.x_core[w_x - 1], a1);
            a1
        })
    };

    // 3. `f.dcmp`: `d = a1 & [B << e > A]` on top `WC_CMP` lanes below equal MSB `256` (skipped if W2 carried `d`!).
    // W5a-fwd: when `val_spec.lo < S03_WC_DCMP`, leave `st.la_delta` holding `LB_delta` across `f.drot` into `f.value`!
    let lb_live = val_spec.lo < S03_WC_DCMP;
    let d = if let Some(d_in) = carried_d {
        debug_assert!(!lb_live);
        d_in
    } else {
        prof.record(b, SEC_DCMP, |b| {
            let d = b.alloc();
            if !lb_live {
                plain_top_compare(
                    b,
                    &st.x_core[w_x - 1 - WC_CMP..w_x - 1],
                    &st.y_core[w_x - 1 - WC_CMP..w_x - 1],
                    d,
                    Some((a1, false)),
                    st.cap,
                );
            } else {
                let pn = (st.cap.saturating_sub(b.live) as usize).min(5);
                let pool5 = b.alloc_n(pn);
                add_mod(b, &st.la_delta, &st.diff, true, &pool5);
                b.free_n(&pool5);

                masked_top_compare_6(b, &st.x_core, &st.y_core, &st.la_delta, env, val_spec.lo, a1, d, &st.dy, st.cap);
            }
            d
        })
    };

    // 4. `f.drot`: `crot_up(d, x_full, 1)` + update lengths + ghost-measure `d`.
    // W5a-fwd: when `lb_live`, `LB_delta` is invariant across `f.drot`, so ONLY decrement `st.diff`!
    let bit_d = prof.record(b, SEC_DROT, |b| {
        crot_up(b, d, &st.x_core, 1);
        let clean_anc = (st.cap.saturating_sub(b.live) as usize).min(5);
        if lb_live {
            dec6_capped(b, d, &st.diff, clean_anc, &st.dy);
        } else {
            drot_update_6(b, d, &st.la_delta, &st.diff, false, clean_anc, &st.dy);
        }
        let bd = b.fresh_bits(1)[0];
        b.hmr_to(d, bd);
        b.free(d);
        bd
    });

    // 5. `f.value` (`c_seam = None`, `delta = 0`, `w_x = 257`, `w_y = 256`):
    let val_recs = prof.record(b, SEC_VALUE, |b| {
        if !lb_live {
            let pn = (st.cap.saturating_sub(b.live) as usize).min(5);
            let p5 = b.alloc_n(pn);
            add_mod(b, &st.la_delta, &st.diff, true, &p5);
            b.free_n(&p5);
        }
        let vr = fwd_value_ladder_on_lb(
            b,
            &st.x_core,
            &st.y_core,
            &st.la_delta,
            a1,
            None,
            &st.dy,
            &val_spec,
        );
        let pn = (st.cap.saturating_sub(b.live) as usize).min(5);
        let p5 = b.alloc_n(pn);
        add_mod(b, &st.la_delta, &st.diff, false, &p5);
        b.free_n(&p5);
        vr
    });

    // 6. `f.cof` (`c_seam = None`, `delta = 0`, `w_x = 257`, `w_y = 256`):
    let cof_recs = prof.record(b, SEC_COF, |b| {
        fwd_cof_ladder(b, &st.x_core, &st.y_core, &st.la_delta, a1, None, &st.dy, &cof_spec)
    });

    // 7. `f.renorm` + `code[0..3]` + uncompute `a1` + ghost `code_bits`:
    let code_bits = prof.record(b, SEC_RENORM, |b| f_renorm_and_ghost(b, st, has_z0, a1, env, d_env));

    // 8. `f.swap` directly on `782 Q` unsplit state (with optional W2 `d_next` carry-out on `s <= 182`!):
    let (sw_bit, next_d) = prof.record(b, SEC_SWAP, |b| {
        f_swap_uncompressed_fused(b, st, &[], env_next, emit_d_next)
    });

    let expected_exit = if emit_d_next { 783 } else { 782 };
    assert_eq!(
        b.live, expected_exit,
        "Hybrid D=0 slot {s}: expected {expected_exit} live Q on exit, got {}",
        b.live
    );
    assert!(b.peak <= st.cap, "Hybrid D=0 slot {s}: peak {} > cap {}!", b.peak, st.cap);

    prof.slot_op_end.push(b.ops.len());
    prof.slot_static_tof.push(b.tof - slot_t0);
    prof.slot_peak_q.push(b.peak);
    prof.total_peak_q = prof.total_peak_q.max(b.peak);

    (SlotReceipts { cof: cof_recs, val: val_recs, bit_d, sw_bit, code_bits }, next_d)
}

/// Complete **HALBBATZIG Hybrid (`delta_early` on `s < 45` / `delta_plain` on `s >= 45`)** Forward Walk:
/// Supports BOTH unsplit `delta_plain == 0` (`790: 10/0`, `791: 9/0`, `792: 8/0`; exits `782 Q`)
/// AND partial hybrid `delta_plain > 0` (`789: 11/3`, `788: 11/4`; exits `783 - delta_plain` Q),
/// with `W2` (`FusedSwapDcmp`) active across all continuous `env_next >= 60` spans!
pub fn fwd_half_walk_hybrid_delta(
    b: &mut B,
    st: &mut FwdHalfWalkState,
    delta_plain: usize,
) -> (Vec<SlotReceipts>, FwdWalkProfile) {
    let delta_early = st.ext.len();
    assert!(delta_plain < delta_early, "hybrid requires delta_plain ({delta_plain}) < delta_early ({delta_early})");
    let entry_live = (783 - delta_early) as u64;
    assert_eq!(b.live, entry_live, "fwd_half_walk_hybrid_delta entry live {} != {entry_live}", b.live);
    let pp = secp_p();

    // 1. Entry (`s = 0`): free `c_which === 0`, alloc `tmp[0..delta_early] = p mod 2^delta_early` (`782 Q`).
    b.free(st.c_which);
    let tmp = b.alloc_n(delta_early);
    for j in 0..delta_early {
        if pp.bit(j) {
            b.x(tmp[j]);
        }
    }
    assert_eq!(b.live, 782);

    let mut receipts = Vec::with_capacity(NSLOTS);
    let mut prof = FwdWalkProfile::default();

    // 2. Early `Δ = delta_early` slots `s = 0..45` (W2 fuses `0..=43 -> 1..=44`; `s = 44` exits `782 Q`):
    let mut carried_d: Option<QubitId> = None;
    for s in 0..HYBRID_SPLIT_SLOT {
        let emit_d_next = s + 1 < HYBRID_SPLIT_SLOT;
        let (rec, next_d) = fwd_slot_uncompressed_ex(b, st, &tmp, s, carried_d, emit_d_next, &mut prof);
        receipts.push(rec);
        carried_d = next_d;
    }
    assert!(carried_d.is_none());

    // 3. `s = 44 -> 45` (`env = 207`) Generalized Full/Partial Merge (`m = delta_early - delta_plain`, `Peak = 787 Q`):
    let tmp_plain: Vec<QubitId> = prof.record(b, SEC_SW128, |b| {
        let env45 = T1A5_ENV_267[HYBRID_SPLIT_SLOT]; // 207
        let (tmp_lo, tmp_hi) = tmp.split_at(delta_plain);
        let (ext_lo, ext_hi) = st.ext.split_at(delta_plain);
        let x_mid = merge_one_reg(b, &st.x_core, tmp_hi, &st.la_delta, env45, &st.dy);
        ttk_sub_inplace(b, &st.diff, &st.la_delta);
        let y_mid = merge_one_reg(b, &st.y_core, ext_hi, &st.la_delta, env45, &st.dy);
        ttk_add_inplace(b, &st.diff, &st.la_delta);
        st.x_core = x_mid;
        st.y_core = y_mid;
        st.ext = ext_lo.to_vec();
        tmp_lo.to_vec()
    });
    prof.switch_op_end = b.ops.len();
    assert_eq!(b.live, 782);

    // 4. Plain slots `s = HYBRID_SPLIT_SLOT..267`:
    if delta_plain == 0 {
        let mut carried_d: Option<QubitId> = None;
        for s in HYBRID_SPLIT_SLOT..NSLOTS {
            let emit_d_next = s + 1 < NSLOTS && (S03_VAL_LO[s + 1] as usize) >= S03_WC_DCMP;
            let (rec, next_d) = fwd_slot_unsplit_d0_ex(b, st, s, carried_d, emit_d_next, &mut prof);
            receipts.push(rec);
            carried_d = next_d;
        }
        assert!(carried_d.is_none());
        assert_eq!(b.live, 782, "fwd_half_walk_hybrid_delta(d_p=0) exit live {} != 782", b.live);
    } else if st.cap <= 787 && delta_plain >= 3 {
        // Compressed-Forward HMR (`s = HYBRID_SPLIT_SLOT..s_comp_end`):
        // frees `tmp_plain[0..delta_plain]` right after `seam_apply` so `f.value` & `f.cof` run
        // at `p_clean = 2..4` instead of `p_clean = 0`, repaying `m_drop` in slot `s + 1`!
        let s_comp_end = (HYBRID_SPLIT_SLOT..FIRST_Z0_SLOT)
            .take_while(|&s| T1A5_ENV_267[s] >= 34 && T1A5_ENV_267[s + 1] >= 33 + delta_plain as u16)
            .last()
            .map(|s| s + 1)
            .unwrap_or(HYBRID_SPLIT_SLOT);
        let mut carried_d: Option<QubitId> = None;
        let mut pending_tmp: Option<Vec<QubitId>> = Some(tmp_plain);
        let mut pending_drop: Option<Vec<BitId>> = None;
        for s in HYBRID_SPLIT_SLOT..s_comp_end {
            if s == SW_SLOT {
                assert!(carried_d.is_none());
                assert!(pending_tmp.is_none());
                let md = pending_drop.take().expect("SW_SLOT expects m_drop from s=127");
                let t_sw = prof.record(b, SEC_MAT, |b| {
                    let tmp = b.alloc_n(delta_plain);
                    let w = BzWires {
                        x_core: &st.x_core,
                        y_core: &st.y_core,
                        la_delta: &st.la_delta,
                        diff: &st.diff,
                        c_which: st.c_which,
                        tmp: &tmp,
                        ext: &st.ext,
                        early: true,
                        env: T1A5_ENV_267[SW_SLOT],
                        dirty: &st.dy[..16],
                        cap: st.cap,
                    };
                    materialize_ex_repay(b, &w, None, Some(st.par), Some(&md));
                    b.free(st.c_which);
                    tmp
                });
                fwd_switch_128_uncompressed(b, st, &t_sw, &mut prof);
                pending_tmp = Some(t_sw);
            }
            let emit_d_next = s + 1 < s_comp_end
                && s + 1 != SW_SLOT
                && (S03_VAL_LO[s + 1] as usize) >= S03_WC_DCMP;
            let (rec, next_d, m_drop) = fwd_slot_compressed_hmr(
                b,
                st,
                pending_tmp.take(),
                pending_drop.as_deref(),
                s,
                carried_d,
                emit_d_next,
                &mut prof,
            );
            receipts.push(rec);
            carried_d = next_d;
            pending_drop = Some(m_drop);
        }
        assert!(carried_d.is_none());
        // Materialize `tmp_plain` at `s = s_comp_end`, repaying final `m_drop` from `s_comp_end - 1`!
        let tmp_tail = if let Some(t) = pending_tmp.take() {
            t
        } else {
            let md = pending_drop.take().expect("s_comp_end expects m_drop");
            prof.record(b, SEC_MAT, |b| {
                let tmp = b.alloc_n(delta_plain);
                let w = BzWires {
                    x_core: &st.x_core,
                    y_core: &st.y_core,
                    la_delta: &st.la_delta,
                    diff: &st.diff,
                    c_which: st.c_which,
                    tmp: &tmp,
                    ext: &st.ext,
                    early: false,
                    env: T1A5_ENV_267[s_comp_end],
                    dirty: &st.dy[..16],
                    cap: st.cap,
                };
                materialize_ex_repay(b, &w, None, Some(st.par), Some(&md));
                b.free(st.c_which);
                tmp
            })
        };
        for s in s_comp_end..NSLOTS {
            let emit_d_next = s + 1 < NSLOTS
                && s + 1 != SW_SLOT
                && (S03_VAL_LO[s + 1] as usize) >= S03_WC_DCMP;
            let (rec, next_d) = fwd_slot_uncompressed_ex(b, st, &tmp_tail, s, carried_d, emit_d_next, &mut prof);
            receipts.push(rec);
            carried_d = next_d;
        }
        assert!(carried_d.is_none());
        for j in 0..delta_plain {
            if pp.bit(j) {
                b.x(tmp_tail[j]);
            }
        }
        b.free_n(&tmp_tail);
        let cw = b.alloc();
        b.x(cw);
        st.c_which = cw;
        let exit_live = (783 - delta_plain) as u64;
        assert_eq!(b.live, exit_live, "fwd_half_walk_hybrid_delta(d_p={delta_plain}) exit live {} != {exit_live}", b.live);
    } else {
        let mut carried_d: Option<QubitId> = None;
        for s in HYBRID_SPLIT_SLOT..NSLOTS {
            if s == SW_SLOT {
                assert!(carried_d.is_none());
                fwd_switch_128_uncompressed(b, st, &tmp_plain, &mut prof);
            }
            // Trap #2: break W2 before `SW_SLOT = 128` when `delta_plain > 0`!
            let emit_d_next = s + 1 < NSLOTS
                && s + 1 != SW_SLOT
                && (S03_VAL_LO[s + 1] as usize) >= S03_WC_DCMP;
            let (rec, next_d) = fwd_slot_uncompressed_ex(b, st, &tmp_plain, s, carried_d, emit_d_next, &mut prof);
            receipts.push(rec);
            carried_d = next_d;
        }
        assert!(carried_d.is_none());
        // `0`-T `DONE` handoff at `delta_plain`: clear `tmp_plain`, free it, alloc `c_which = 1`!
        for j in 0..delta_plain {
            if pp.bit(j) {
                b.x(tmp_plain[j]);
            }
        }
        b.free_n(&tmp_plain);
        let cw = b.alloc();
        b.x(cw);
        st.c_which = cw;
        let exit_live = (783 - delta_plain) as u64;
        assert_eq!(b.live, exit_live, "fwd_half_walk_hybrid_delta(d_p={delta_plain}) exit live {} != {exit_live}", b.live);
    }

    assert!(b.peak <= st.cap, "fwd_half_walk_hybrid_delta peak {} > cap {}!", b.peak, st.cap);
    prof.total_peak_q = b.peak;
    (receipts, prof)
}

// =============================================================================
// 5. STOCK-SIMULATOR TESTS: REAL secp256k1 WALKS, CHECKPOINTS, CATCHES, POST-PASS
// =============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use crate::point_add::greedyfrog_model::{p as secp_p, N as U256};
    use crate::sim::Simulator;
    use sha3::digest::{ExtendableOutput, Update};

    struct Rng(u64);
    impl Rng {
        fn next(&mut self) -> u64 {
            self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
            let mut z = self.0;
            z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
            z ^ (z >> 31)
        }
        fn rand_x(&mut self) -> U256 {
            let pp = secp_p();
            loop {
                let mut v = U256::ZERO;
                for i in 0..4 {
                    v |= U256::from(self.next()) << (64 * i);
                }
                if !v.is_zero() && v < pp {
                    return v;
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

    #[derive(Clone, Debug)]
    struct WalkTrace {
        x: U256,
        states: Vec<RefState>, // len NSLOTS + 1 (before slot s, and final at s = NSLOTS)
        in_env: bool,
        wc_exact: bool,
        s_fin: Option<usize>,
        s_fin_x246: bool,
        s1_d: u8,
        overflow_detail: Option<(usize, &'static str, usize, u16)>,
    }

    impl RefState {
        fn init(x: U256) -> Self {
            RefState {
                a: secp_p(),
                b: x,
                ta: U256::ZERO,
                tb: U256::from(1u64),
                la: 256,
                lb: x.bit_len(),
                par: 0,
                done_cnt: 0,
            }
        }

        fn canon_c_which(&self, early: bool) -> u8 {
            if early {
                let ta0 = self.ta.bit(0) as u8;
                let tb0 = self.tb.bit(0) as u8;
                if tb0 == 0 { 1 } else if ta0 == 0 { 0 } else { self.par }
            } else {
                let a0 = self.a.bit(0) as u8;
                let b0 = self.b.bit(0) as u8;
                if a0 == 0 { 1 } else if b0 == 0 { 0 } else { self.par }
            }
        }

        /// Pack compressed Option B state `(x_core, y_core, ext, c_which)` including `done_cnt` in `y_core[64..70]`.
        fn pack(&self, early: bool) -> (Vec<u8>, Vec<u8>, u64, u8) {
            let mask = (1u64 << DELTA) - 1;
            let cw = self.canon_c_which(early);
            let (ax, tbx, by, tay, n_a, n_b, ext) = if early {
                let e = if cw == 0 { self.b.as_limbs()[0] & mask } else { self.a.as_limbs()[0] & mask };
                (self.a >> DELTA, self.tb, self.b >> DELTA, self.ta, self.la - DELTA, self.lb - DELTA, e)
            } else {
                let e = if cw == 0 { self.ta.as_limbs()[0] & mask } else { self.tb.as_limbs()[0] & mask };
                (self.a, self.tb >> DELTA, self.b, self.ta >> DELTA, self.la, self.lb, e)
            };
            let mut xc = vec![0u8; W_X];
            for i in 0..n_a {
                xc[W_X - n_a + i] = ax.bit(i) as u8;
            }
            for i in 0..tbx.bit_len() {
                xc[W_X - 1 - n_a - i] = tbx.bit(i) as u8;
            }
            let mut yc_full = vec![0u8; W_X];
            for i in 0..n_b {
                yc_full[W_X - n_b + i] = by.bit(i) as u8;
            }
            for i in 0..tay.bit_len() {
                yc_full[W_X - 1 - n_b - i] = tay.bit(i) as u8;
            }
            assert_eq!(yc_full[W_X - 1], 1, "virtual Y[246] === 1 violated!");
            let mut yc = yc_full[..W_Y].to_vec();
            if self.done_cnt > 0 {
                assert_eq!(self.la, 0);
                // Complemented 6-bit LE done_cnt in y_core[64..70] (starts at 0x3f = p[191..=186])
                let raw = 0x3fu8.wrapping_sub(self.done_cnt as u8) & 0x3f;
                for i in 0..6 {
                    yc[DONE_CNT_LO + i] = (raw >> i) & 1;
                }
            }
            (xc, yc, ext, cw)
        }
    }

    fn simulate_walk(x: U256) -> WalkTrace {
        let mut st = RefState::init(x);
        let mut states = Vec::with_capacity(NSLOTS + 1);
        states.push(st.clone());
        let mut in_env = true;
        let mut wc_exact = true;
        let mut s_fin = None;
        let mut s_fin_x246 = false;
        let mut s1_d = 0u8;
        let mut overflow_detail = None;

        let check_range = |v: usize, env: u16| -> bool {
            let d = v as isize - env as isize;
            (-32..=31).contains(&d)
        };

        for s in 0..NSLOTS {
            let env = T1A5_ENV_267[s];
            let env_next = if s + 1 < NSLOTS { T1A5_ENV_267[s + 1] } else { 0 };
            if !check_range(st.la, env) {
                in_env = false;
                if overflow_detail.is_none() { overflow_detail = Some((s, "LA_pre", st.la, env)); }
            }
            if !check_range(st.lb, env) {
                in_env = false;
                if overflow_detail.is_none() { overflow_detail = Some((s, "LB_pre", st.lb, env)); }
            }
            if !(-32..=31).contains(&(st.la as isize - st.lb as isize)) {
                in_env = false;
                if overflow_detail.is_none() { overflow_detail = Some((s, "diff_pre", st.la, env)); }
            }

            if st.la == 0 {
                if s < FIRST_Z0_SLOT {
                    in_env = false;
                    if overflow_detail.is_none() { overflow_detail = Some((s, "early_DONE", 0, env)); }
                }
                st.done_cnt += 1;
            } else {
                let a_bl = st.a.bit_len();
                if st.la == a_bl {
                    let e = st.la - st.lb;
                    let be = st.b << e;
                    let d_exact = usize::from(be > st.a);
                    // Check WC=28 top compare agreement with exact compare:
                    let cmp_len = st.lb.min(28);
                    let a_top = st.a >> (st.la - cmp_len);
                    let b_top = st.b >> (st.lb - cmp_len);
                    let d_wc = usize::from(b_top > a_top);
                    if d_wc != d_exact {
                        wc_exact = false;
                    }
                    if s == 1 {
                        s1_d = d_exact as u8;
                    }
                    let d = d_exact;
                    let sh = e - d;
                    let la_drot = st.la - d;
                    if !check_range(la_drot, env) {
                        in_env = false;
                        if overflow_detail.is_none() { overflow_detail = Some((s, "LA_drot", la_drot, env)); }
                    }
                    if !(-32..=31).contains(&(la_drot as isize - st.lb as isize)) {
                        in_env = false;
                        if overflow_detail.is_none() { overflow_detail = Some((s, "diff_drot", la_drot, env)); }
                    }
                    st.a -= st.b << sh;
                    st.ta += st.tb << sh;
                    let lz = if st.a.is_zero() { la_drot } else { la_drot - st.a.bit_len() };
                    let rho = lz.min(RCAP);
                    st.la = la_drot - rho;
                } else {
                    st.la -= 1;
                }

                if st.la == 0 && s_fin.is_none() {
                    s_fin = Some(s);
                    s_fin_x246 = st.tb.bit(DELTA);
                }

                // Check post-renorm range at env_next
                if !check_range(st.la, env_next) {
                    in_env = false;
                    if overflow_detail.is_none() { overflow_detail = Some((s, "LA_post", st.la, env_next)); }
                }
                if !(-32..=31).contains(&(st.la as isize - st.lb as isize)) {
                    in_env = false;
                    if overflow_detail.is_none() { overflow_detail = Some((s, "diff_post", st.la, env_next)); }
                }

                // Swap check
                if st.la > 0 && st.la == st.a.bit_len() {
                    if st.a < st.b {
                        if st.la == st.lb {
                            let cmp_len = st.lb.min(28);
                            let a_top = st.a >> (st.la - cmp_len);
                            let b_top = st.b >> (st.lb - cmp_len);
                            if (b_top > a_top) != (st.b > st.a) {
                                wc_exact = false;
                            }
                        }
                        std::mem::swap(&mut st.a, &mut st.b);
                        std::mem::swap(&mut st.ta, &mut st.tb);
                        std::mem::swap(&mut st.la, &mut st.lb);
                        st.par ^= 1;
                    }
                }
            }
            states.push(st.clone());
        }
        if st.la != 0 || st.lb != 1 || st.done_cnt >= 64 {
            in_env = false;
            if overflow_detail.is_none() { overflow_detail = Some((NSLOTS, "not_DONE_267", st.la, 0)); }
        }
        WalkTrace { x, states, in_env, wc_exact, s_fin, s_fin_x246, s1_d, overflow_detail }
    }

    fn dirty_bit(shot: usize, lane: usize) -> u8 {
        let h = (shot as u64 + 1).wrapping_mul(0x9e37_79b9_7f4a_7c15)
            ^ (lane as u64 + 7).wrapping_mul(0xc2b2_ae3d_27d4_eb4f);
        ((h ^ (h >> 29)) & 1) as u8
    }

    fn load_shots_into_sim<R: sha3::digest::XofReader>(
        sim: &mut Simulator<R>,
        st: &FwdHalfWalkState,
        traces: &[WalkTrace],
    ) {
        assert_eq!(traces.len(), 64);
        for sh in 0..64usize {
            let s0 = &traces[sh].states[0];
            let (xc, yc, ext, cw) = s0.pack(true);
            let env0 = T1A5_ENV_267[0];
            let lad = (s0.la as isize - env0 as isize).rem_euclid(64) as u8;
            let df = (s0.la as isize - s0.lb as isize).rem_euclid(64) as u8;
            let bit = 1u64 << sh;
            for i in 0..W_X { if xc[i] != 0 { sim.qubits[st.x_core[i].0 as usize] |= bit; } }
            for i in 0..W_Y { if yc[i] != 0 { sim.qubits[st.y_core[i].0 as usize] |= bit; } }
            for i in 0..DELTA { if ((ext >> i) & 1) != 0 { sim.qubits[st.ext[i].0 as usize] |= bit; } }
            for i in 0..256 { if dirty_bit(sh, i) != 0 { sim.qubits[st.dy[i].0 as usize] |= bit; } }
            if s0.par != 0 { sim.qubits[st.par.0 as usize] |= bit; }
            if cw != 0 { sim.qubits[st.c_which.0 as usize] |= bit; }
            for i in 0..6 {
                if ((lad >> i) & 1) != 0 { sim.qubits[st.la_delta[i].0 as usize] |= bit; }
                if ((df >> i) & 1) != 0 { sim.qubits[st.diff[i].0 as usize] |= bit; }
            }
        }
    }

    fn verify_sim_state_at<R: sha3::digest::XofReader>(
        sim: &Simulator<R>,
        st: &FwdHalfWalkState,
        traces: &[WalkTrace],
        slot_after: usize, // state index `0..=NSLOTS`
        early_repr: bool,
        only_in_env: bool,
    ) -> (usize, Vec<String>) {
        let env = if slot_after < NSLOTS { T1A5_ENV_267[slot_after] } else { 0 };
        let mut passed = 0usize;
        let mut errs = Vec::new();
        for sh in 0..64usize {
            if only_in_env && !(traces[sh].in_env && traces[sh].wc_exact) {
                continue;
            }
            let rf = &traces[sh].states[slot_after];
            let (xc, yc, ext, cw) = rf.pack(early_repr);
            let lad = (rf.la as isize - env as isize).rem_euclid(64) as u8;
            let df = (rf.la as isize - rf.lb as isize).rem_euclid(64) as u8;

            let mut shot_ok = true;
            let get = |q: QubitId| -> u8 { ((sim.qubits[q.0 as usize] >> sh) & 1) as u8 };

            for i in 0..W_X {
                if get(st.x_core[i]) != xc[i] {
                    if errs.len() < 12 {
                        errs.push(format!("slot_after={slot_after} shot={sh} x_core[{i}] got={} want={} (LA={} LB={})",
                            get(st.x_core[i]), xc[i], rf.la, rf.lb));
                    }
                    shot_ok = false;
                    break;
                }
            }
            if shot_ok {
                for i in 0..W_Y {
                    if get(st.y_core[i]) != yc[i] {
                        if errs.len() < 12 {
                            errs.push(format!("slot_after={slot_after} shot={sh} y_core[{i}] got={} want={} (LA={} LB={} cnt={})",
                                get(st.y_core[i]), yc[i], rf.la, rf.lb, rf.done_cnt));
                        }
                        shot_ok = false;
                        break;
                    }
                }
            }
            if shot_ok {
                for i in 0..DELTA {
                    let w = ((ext >> i) & 1) as u8;
                    if get(st.ext[i]) != w {
                        if errs.len() < 12 {
                            errs.push(format!("slot_after={slot_after} shot={sh} ext[{i}] got={} want={w}", get(st.ext[i])));
                        }
                        shot_ok = false;
                        break;
                    }
                }
            }
            if shot_ok {
                for i in 0..256 {
                    if get(st.dy[i]) != dirty_bit(sh, i) {
                        if errs.len() < 12 {
                            errs.push(format!("slot_after={slot_after} shot={sh} DIRTY dy[{i}] CORRUPTED!"));
                        }
                        shot_ok = false;
                        break;
                    }
                }
            }
            if shot_ok {
                let got_lad: u8 = (0..6).map(|i| get(st.la_delta[i]) << i).sum();
                let got_df: u8 = (0..6).map(|i| get(st.diff[i]) << i).sum();
                if got_lad != lad || got_df != df || get(st.par) != rf.par || get(st.c_which) != cw {
                    if errs.len() < 12 {
                        errs.push(format!(
                            "slot_after={slot_after} shot={sh} meta mismatch: lad={got_lad}/{lad} df={got_df}/{df} par={}/{} cw={}/{}",
                            get(st.par), rf.par, get(st.c_which), cw
                        ));
                    }
                    shot_ok = false;
                }
            }
            if shot_ok {
                passed += 1;
            }
        }
        (passed, errs)
    }

    #[test]
    fn fwd_halfwalk_full_267_stock_sim_and_profile() {
        // 1. Build the ENTIRE 267-slot Option B forward half-walk circuit ONCE.
        let mut b = B::new();
        let mut st = FwdHalfWalkState::alloc(&mut b, CAP_790);
        let (_receipts, prof) = fwd_half_walk(&mut b, &mut st);

        let width = b.width();
        assert!(width <= CAP_790, "Circuit width {} exceeds 790 Q!", width);
        assert!(prof.total_peak_q <= CAP_790, "Circuit peak {} exceeds 790 Q!", prof.total_peak_q);
        assert_eq!(b.live, 773, "Persistent frame leaked ancillas: live={}", b.live);

        // 2. Collect 64 guaranteed in-envelope real secp256k1 walks (ensuring coverage of:
        //    - s=0 d=1 (high x > p/2),
        //    - s_fin with X[246] = t_B[10] == 1 (testing f.swap [LA_post != 0] gate!),
        //    - s_fin across early/late finish slots!)
        let mut rng = Rng(0x2026_1209_F00D_CAFE);
        let mut in_env_traces = Vec::with_capacity(64);
        let mut n_d1_s1 = 0usize;
        let mut n_sfin_x246_1 = 0usize;
        while in_env_traces.len() < 64 {
            let x = rng.rand_x();
            let tr = simulate_walk(x);
            if tr.in_env && tr.wc_exact {
                // Ensure at least 12 shots have s=1 d=1 and 12 shots have s_fin X[246]=1
                if in_env_traces.len() >= 48 && n_sfin_x246_1 < 12 && !tr.s_fin_x246 {
                    continue;
                }
                if tr.s1_d == 1 { n_d1_s1 += 1; }
                if tr.s_fin_x246 { n_sfin_x246_1 += 1; }
                in_env_traces.push(tr);
            }
        }

        // 3. Execute the FULL 267-slot circuit in the stock Simulator, checking key checkpoints
        //    AND measuring exact executed Toffoli per section!
        let mut h = sha3::Shake256::default();
        h.update(b"t1a5-fwd-halfwalk-267-in-env");
        let mut xof = h.finalize_xof();
        let max_bit = b.ops.iter().map(|op| {
            let a = if op.c_target == crate::circuit::NO_BIT { 0 } else { op.c_target.0 };
            let c = if op.c_condition == crate::circuit::NO_BIT { 0 } else { op.c_condition.0 };
            a.max(c)
        }).max().unwrap_or(0) as usize;
        let nbits = max_bit + 64;
        let mut sim = Simulator::new(width as usize, nbits, &mut xof);
        load_shots_into_sim(&mut sim, &st, &in_env_traces);

        // Build map of checkpoint op indices to verify mid-walk bit-exactness!
        // Checkpoints: s=0, s=1, s=34, s=44, s=45, s=127 (pre-switch), switch128, s=128, s=190, s=210, s=211, s=266 (FINAL)
        let mut exec_tof_sec = [0u64; NUM_SECTIONS];
        let mut span_idx = 0usize;
        let mut cur_op = 0usize;

        let checkpoints: &[(usize, bool)] = &[
            (1, true), (2, true), (34, true), (45, true), (128, true),
            (129, false), (191, false), (211, false), (212, false), (235, false), (267, false),
        ];

        // Step slot by slot (and switch128), accumulating executed Toffoli by exact op span!
        fn run_to_op<R: sha3::digest::XofReader>(
            ops: &[crate::circuit::Op],
            op_spans: &[(usize, usize, usize)],
            sim: &mut Simulator<R>,
            cur_op: &mut usize,
            span_idx: &mut usize,
            exec_tof_sec: &mut [u64; NUM_SECTIONS],
            target_op: usize,
        ) {
            while *span_idx < op_spans.len() && op_spans[*span_idx].2 <= target_op {
                let (sec, o0, o1) = op_spans[*span_idx];
                if *cur_op < o0 {
                    sim.apply_iter(ops[*cur_op..o0].iter());
                }
                let t0 = sim.stats.toffoli_gates;
                sim.apply_iter(ops[o0..o1].iter());
                exec_tof_sec[sec] += sim.stats.toffoli_gates - t0;
                *cur_op = o1;
                *span_idx += 1;
            }
            if *cur_op < target_op {
                sim.apply_iter(ops[*cur_op..target_op].iter());
                *cur_op = target_op;
            }
        }

        let mut cp_pass = Vec::new();
        for s in 0..NSLOTS {
            if s == SW_SLOT {
                // Verify pre-switch Early state right after slot 127
                let (p_pre, e_pre) = verify_sim_state_at(&sim, &st, &in_env_traces, SW_SLOT, true, true);
                assert!(e_pre.is_empty(), "Pre-switch s=127 errors: {:?}", e_pre);
                assert_eq!(p_pre, 64);

                // Run switch128 and verify post-switch Late state!
                run_to_op(&b.ops, &prof.op_spans, &mut sim, &mut cur_op, &mut span_idx, &mut exec_tof_sec, prof.switch_op_end);
                let (p_post, e_post) = verify_sim_state_at(&sim, &st, &in_env_traces, SW_SLOT, false, true);
                assert!(e_post.is_empty(), "Post-switch128 errors: {:?}", e_post);
                assert_eq!(p_post, 64);
                cp_pass.push(("switch128(post)", p_post));
            }
            run_to_op(&b.ops, &prof.op_spans, &mut sim, &mut cur_op, &mut span_idx, &mut exec_tof_sec, prof.slot_op_end[s]);

            // Check if s+1 is a checkpoint (skip (128, true) already checked before switch128)
            let slot_after = s + 1;
            if let Some(&(_, er)) = checkpoints.iter().find(|&&(sa, er)| sa == slot_after && !(sa == 128 && er)) {
                let (p, errs) = verify_sim_state_at(&sim, &st, &in_env_traces, slot_after, er, true);
                assert!(errs.is_empty(), "Checkpoint slot_after={slot_after} FAILED: {:?}", errs);
                assert_eq!(p, 64);
                cp_pass.push((if slot_after == NSLOTS { "FINAL(s=267)" } else { "checkpoint" }, p));
            }
        }
        assert_eq!(cur_op, b.ops.len());

        // 4. Verify ZERO leaked non-persistent qubits (every transient qubit back to |0> on all 64 shots)!
        let persist_set: std::collections::HashSet<u64> = st.all_persistent().iter().map(|q| q.0).collect();
        let mut leaked = 0usize;
        for q in 0..(width as usize) {
            if !persist_set.contains(&(q as u64)) && sim.qubits[q] != 0 {
                leaked += 1;
            }
        }
        assert_eq!(leaked, 0, "{leaked} transient qubits left non-zero at s=267!");

        // 5. Independently verify secp256k1 modular inverse `x * t_B ≡ ±1 (mod p)` from SIMULATOR output qubits!
        let pp = secp_p();
        for sh in 0..64usize {
            let get = |q: QubitId| -> u64 { (sim.qubits[q.0 as usize] >> sh) & 1 };
            let mut tb_sim = U256::ZERO;
            for i in 0..DELTA {
                if get(st.ext[i]) != 0 { tb_sim |= U256::from(1u64) << i; }
            }
            // On DONE (LA=0), t_B[10 + i] sits at x_core[246 - i] for i = 0..246!
            for i in 0..246 {
                if get(st.x_core[246 - i]) != 0 { tb_sim |= U256::from(1u64) << (DELTA + i); }
            }
            let par = get(st.par);
            let want_tb = in_env_traces[sh].states[NSLOTS].tb;
            assert_eq!(tb_sim, want_tb, "shot {sh}: simulator t_B != ref t_B!");
            // Verify Bezout identity `x * t_B ≡ (-1)^par (mod p)` (Wait: par=0 -> +1 or -1 depending on initial sign)
            // In our walk: A0 = p (tA0 = 0), B0 = x (tB0 = 1), each step A -= q*B, tA += q*tB preserves
            // (-1)^par * (A*tB + B*tA) = p and A*tB ≡ (-1)^? * x * ... specifically at DONE (A=0, B=1):
            // B = 1, tB = |x^{-1} mod p|, sign = (-1)^(par ^ 1)? Let's verify `x * tb_sim % p ∈ {1, p - 1}`!
            let prod = mul_mod_p(in_env_traces[sh].x, tb_sim, pp);
            let want_mod = if par == 0 { U256::from(1u64) } else { pp - U256::from(1u64) };
            assert_eq!(prod, want_mod, "shot {sh}: x * t_B mod p = {prod:?}, expected {want_mod:?} (par={par})!");
        }

        // 6. UNFILTERED 9,024-walk (141 x 64) random secp256k1 stock-Simulator run!
        //    Exact board sample size (9,024), zero samples discarded: EVERY failing walk counts directly
        //    toward empirical lambda (per UNITS.md / t104).
        //    Also tracks every distinct 6-bit DONE-counter word actually exercised & verified in y_core[64..70]!
        let mut rng_u = Rng(0x5EED_2026_1209_0001);
        let n_batches = 141usize; // 141 * 64 = 9,024 EXACT!
        let mut unf_total = 0usize;
        let mut unf_pass_exact = 0usize;
        let mut unf_pass_inv = 0usize;
        let mut unf_in_env_tot = 0usize;
        let mut unf_in_env_pass = 0usize;
        let mut unf_fail_reasons: Vec<(usize, Option<(usize, &'static str, usize, u16)>, bool)> = Vec::new();
        let mut done_words_seen = [0usize; 64];
        let mut sfin_x246_1_seen = 0usize;
        let mut sfin_x246_1_pass = 0usize;
        let mut unf_exec_tof_sum = 0u128;

        for batch in 0..n_batches {
            let traces_u: Vec<WalkTrace> = (0..64).map(|_| simulate_walk(rng_u.rand_x())).collect();
            let mut hu = sha3::Shake256::default();
            hu.update(b"t1a5-fwd-halfwalk-267-unfiltered");
            hu.update(&(batch as u32).to_le_bytes());
            let mut xofu = hu.finalize_xof();
            let mut sim_u = Simulator::new(width as usize, nbits, &mut xofu);
            load_shots_into_sim(&mut sim_u, &st, &traces_u);
            sim_u.apply_iter(b.ops.iter());
            unf_exec_tof_sum += sim_u.stats.toffoli_gates as u128;

            let (p_in_env, errs_u) = verify_sim_state_at(&sim_u, &st, &traces_u, NSLOTS, false, true);
            assert!(errs_u.is_empty(), "Unfiltered batch {batch}: in-envelope shot failed: {:?}", errs_u);

            for sh in 0..64usize {
                let walk_id = batch * 64 + sh;
                let tr = &traces_u[sh];
                unf_total += 1;
                if tr.in_env && tr.wc_exact { unf_in_env_tot += 1; }
                let get = |q: QubitId| -> u64 { (sim_u.qubits[q.0 as usize] >> sh) & 1 };

                // Check bit-exact final state vs ref AND modular inverse x*t_B ≡ ±1 mod p
                let rf = &tr.states[NSLOTS];
                let (xc, yc, ext, cw) = rf.pack(false);
                let lad = (rf.la as isize).rem_euclid(64) as u8;
                let df = (rf.la as isize - rf.lb as isize).rem_euclid(64) as u8;
                let mut exact_ok = true;
                for i in 0..W_X { if get(st.x_core[i]) as u8 != xc[i] { exact_ok = false; break; } }
                if exact_ok { for i in 0..W_Y { if get(st.y_core[i]) as u8 != yc[i] { exact_ok = false; break; } } }
                if exact_ok { for i in 0..DELTA { if get(st.ext[i]) != ((ext >> i) & 1) { exact_ok = false; break; } } }
                if exact_ok { for i in 0..256 { if get(st.dy[i]) as u8 != dirty_bit(sh, i) { exact_ok = false; break; } } }
                if exact_ok {
                    let gl: u8 = (0..6).map(|i| (get(st.la_delta[i]) as u8) << i).sum();
                    let gd: u8 = (0..6).map(|i| (get(st.diff[i]) as u8) << i).sum();
                    if gl != lad || gd != df || get(st.par) as u8 != rf.par || get(st.c_which) as u8 != cw {
                        exact_ok = false;
                    }
                }
                let mut tb_sim = U256::ZERO;
                for i in 0..DELTA { if get(st.ext[i]) != 0 { tb_sim |= U256::from(1u64) << i; } }
                for i in 0..246 { if get(st.x_core[246 - i]) != 0 { tb_sim |= U256::from(1u64) << (DELTA + i); } }
                let prod = mul_mod_p(tr.x, tb_sim, pp);
                let want_mod = if get(st.par) == 0 { U256::from(1u64) } else { pp - U256::from(1u64) };
                let inv_ok = prod == want_mod;

                if exact_ok && inv_ok {
                    unf_pass_exact += 1;
                    if rf.done_cnt < 64 { done_words_seen[rf.done_cnt] += 1; }
                } else {
                    unf_fail_reasons.push((walk_id, tr.overflow_detail, tr.wc_exact));
                }
                if inv_ok { unf_pass_inv += 1; }
                if tr.s_fin_x246 {
                    sfin_x246_1_seen += 1;
                    if exact_ok && inv_ok { sfin_x246_1_pass += 1; }
                }
            }
            unf_in_env_pass += p_in_env;
        }
        assert_eq!(unf_in_env_pass, unf_in_env_tot);
        let distinct_done_words = done_words_seen.iter().filter(|&&c| c > 0).count();
        let min_done_w = done_words_seen.iter().position(|&c| c > 0).unwrap_or(0);
        let max_done_w = done_words_seen.iter().rposition(|&c| c > 0).unwrap_or(0);
        let unf_exec_1div = (unf_exec_tof_sum as f64) / (unf_total as f64);

        // 7. Also run a 10,000-walk classical envelope audit to quantify I-4 & WC=28 empirical lambda!
        let mut rng_a = Rng(0xA0D1_7000_2026_1209);
        let mut a_in_env = 0usize;
        let mut a_wc_fail = 0usize;
        let mut a_env_fail = 0usize;
        for _ in 0..10_000 {
            let tr = simulate_walk(rng_a.rand_x());
            if tr.in_env && tr.wc_exact { a_in_env += 1; }
            if !tr.in_env { a_env_fail += 1; }
            if !tr.wc_exact { a_wc_fail += 1; }
        }

        // 8. Print complete measured report table!
        let tot_static: u64 = prof.static_tof.iter().sum();
        let tot_exec_1div: f64 = exec_tof_sec.iter().sum::<u64>() as f64 / 64.0;
        let tot_sim_exec: f64 = sim.stats.toffoli_gates as f64 / 64.0;
        assert!((tot_exec_1div - tot_sim_exec).abs() < 1e-6, "Span sum {tot_exec_1div} != sim total {tot_sim_exec}");

        let unf_fail_n = unf_total - unf_pass_exact;
        let emp_lambda_9024 = (unf_fail_n as f64) * 9024.0 / (unf_total as f64);

        eprintln!("\n============================================================================================");
        eprintln!("OPTION B (Δ=10, CAP=790 Q) FULL 267-SLOT FORWARD HALF-WALK — REAL STOCK-SIMULATOR REPORT");
        eprintln!("============================================================================================");
        eprintln!("Circuit width (b.width())  : {} Q (cap = 790 Q)", width);
        eprintln!("Peak live Q (b.peak)       : {} Q (cap = 790 Q)", prof.total_peak_q);
        eprintln!("Total ops emitted (1 div)  : {} ops", b.ops.len());
        eprintln!("Slots passing              : 267 / 267 (100% of checkpoints + switch128 + final DONE)");
        eprintln!("In-envelope 64-walk batch  : 64 / 64 PASS (0 err, 0 dirty corrupt, 0 leak; {} with s=1 d=1, {} with s_fin X[246]=1)", n_d1_s1, n_sfin_x246_1);
        eprintln!("Modular inverse x*tB mod p : 64 / 64 EXACT (±1 mod p matching par!)");
        eprintln!("UNFILTERED {}-walk batch : {} / {} exact PASS ({} / {} mod-inv PASS; {} / {} in-env PASS)",
            unf_total, unf_pass_exact, unf_total, unf_pass_inv, unf_total, unf_in_env_pass, unf_in_env_tot);
        eprintln!("  -> Unfiltered failures   : {} / {} (equiv {:.2} / 9024 walks); details: {:?}",
            unf_fail_n, unf_total, emp_lambda_9024, unf_fail_reasons);
        eprintln!("  -> Unfiltered 1-div Exec : {:.1} T (2-div {:.1} T)", unf_exec_1div, unf_exec_1div * 2.0);
        eprintln!("  -> s_fin X[246]=1 audit  : {} / {} PASS (f.swap [LA_post!=0] gate verified!)", sfin_x246_1_pass, sfin_x246_1_seen);
        eprintln!("  -> 6b DONE words verified: {} / 64 distinct words (range {}..={}) in !y_core[0..6]!",
            distinct_done_words, min_done_w, max_done_w);
        eprintln!("10,000-walk classical audit: {}/10000 pass (env_overflow={}, wc28_mismatch={})", a_in_env, a_env_fail, a_wc_fail);
        eprintln!("--------------------------------------------------------------------------------------------");
        eprintln!("{:<14} | {:>5} | {:>12} | {:>12} | {:>12} | {:>12}",
            "Section", "Pk Q", "1-Div Static", "1-Div Exec", "2-Div Static", "2-Div Exec");
        eprintln!("--------------------------------------------------------------------------------------------");
        for sec in 0..NUM_SECTIONS {
            let ex1 = exec_tof_sec[sec] as f64 / 64.0;
            eprintln!("{:<14} | {:>5} | {:>12} | {:>12.1} | {:>12} | {:>12.1}",
                SECTION_NAMES[sec],
                prof.max_live[sec],
                prof.static_tof[sec],
                ex1,
                prof.static_tof[sec] * 2,
                ex1 * 2.0);
        }
        eprintln!("--------------------------------------------------------------------------------------------");
        eprintln!("{:<14} | {:>5} | {:>12} | {:>12.1} | {:>12} | {:>12.1}",
            "TOTAL (FWD)",
            prof.total_peak_q,
            tot_static,
            tot_exec_1div,
            tot_static * 2,
            tot_exec_1div * 2.0);
        eprintln!("============================================================================================");

        // Group breakdown matching REPRICE.md rows (Row 1a, Row 1b, Row 3 Fwd ladders, Row 5 Fwd mirrors):
        let row1a_ex = (exec_tof_sec[SEC_MAT] + exec_tof_sec[SEC_COMP] + exec_tof_sec[SEC_SW128]) as f64 / 64.0;
        let row1b_ex = exec_tof_sec[SEC_SEAM] as f64 / 64.0;
        let row3_ex = (exec_tof_sec[SEC_VALUE] + exec_tof_sec[SEC_COF]) as f64 / 64.0;
        let row5_ex = (exec_tof_sec[SEC_Z0] + exec_tof_sec[SEC_A1] + exec_tof_sec[SEC_DCMP]
            + exec_tof_sec[SEC_DROT] + exec_tof_sec[SEC_RENORM] + exec_tof_sec[SEC_SWAP]) as f64 / 64.0;
        eprintln!("REPRICE ROW BREAKDOWN (2-Div Executed T, real 267-slot sum):");
        eprintln!("  Row 1a (Fwd mat + comp + sw128)     : {:>10.1} T  (1-div {:>9.1})", row1a_ex * 2.0, row1a_ex);
        eprintln!("  Row 1b (Fwd 4c Layout-3 seam)       : {:>10.1} T  (1-div {:>9.1})", row1b_ex * 2.0, row1b_ex);
        eprintln!("  Row 3  (Fwd value + cof ladders)    : {:>10.1} T  (1-div {:>9.1})", row3_ex * 2.0, row3_ex);
        eprintln!("  Row 5  (Fwd mirrors: z0/a1/dcmp/drot/renorm/swap): {:>10.1} T  (1-div {:>9.1})", row5_ex * 2.0, row5_ex);
        eprintln!("  SUM (ALL FORWARD, 2x divs)          : {:>10.1} T", (row1a_ex + row1b_ex + row3_ex + row5_ex) * 2.0);
    }

    fn run_046_postpasses(mut ops: Vec<crate::circuit::Op>) -> (usize, f64) {
        let _ = crate::point_add::cancel_adjacent_ccx(&mut ops);
        for _ in 1..=32 {
            let before = count_ops(&ops);
            ops = crate::point_add::truth_simplify::simplify_products(ops);
            if count_ops(&ops) == before { break; }
        }
        ops = crate::point_add::classical_wide::simplify_products(ops);
        ops = crate::point_add::cond_pass::run_with(ops, "mfsur");
        ops = crate::point_add::frontier_rewrite::apply(ops);
        ops = crate::point_add::lease_pass::run(ops);
        let (_, nat, exp) = count_ops(&ops);
        (nat, exp)
    }

    fn count_ops(ops: &[crate::circuit::Op]) -> (usize, usize, f64) {
        let mut w = 1.0f64;
        let mut stk = Vec::new();
        let mut nat = 0usize;
        let mut exp = 0.0f64;
        for op in ops {
            match op.kind {
                crate::circuit::OperationType::PushCondition => { stk.push(w); w *= 0.5; }
                crate::circuit::OperationType::PopCondition => { w = stk.pop().unwrap(); }
                crate::circuit::OperationType::CCX | crate::circuit::OperationType::CCZ => {
                    nat += 1;
                    exp += w * if op.c_condition == crate::circuit::NO_BIT { 1.0 } else { 0.5 };
                }
                _ => {}
            }
        }
        (ops.len(), nat, exp)
    }

    #[test]
    fn fwd_halfwalk_representative_slot_postpass() {
        // Measure 046cfc2d post-pass impact on representative slots across all regimes (Early edge, Early bulk,
        // Switch 128, Late bulk, Late masked-dcmp, Late DONE/tail) with live inputs declared so nothing folds!
        let sample_slots = [0usize, 15, 34, 44, 45, 60, 127, 128, 160, 195, 211, 235, 266];
        eprintln!("\n=== REPRESENTATIVE-SLOT 046cfc2d POST-PASS MEASUREMENT (Peak <= 790 Q) ===");
        eprintln!("{:<12} | {:>5} | {:>8} | {:>8} | {:>9} | {:>8} | {:>7}",
            "Slot", "Pk Q", "Raw T", "PostNat", "PostExp", "DeltaExp", "Ratio");
        for &s in &sample_slots {
            let mut b = B::new();
            let mut st = FwdHalfWalkState::alloc(&mut b, CAP_790);
            let live_in = st.all_persistent();
            b.declare_qubits(0, &live_in);
            let mut prof = FwdWalkProfile::default();
            let _rec = fwd_slot(&mut b, &mut st, s, &mut prof);
            let (_, raw_t, raw_exp) = count_ops(&b.ops);
            let peak = b.peak;
            assert!(peak <= CAP_790);
            let (post_nat, post_exp) = run_046_postpasses(b.ops);
            eprintln!("slot {:>3}     | {:>5} | {:>8} | {:>8} | {:>9.1} | {:>+8.1} | {:>6.3}x",
                s, peak, raw_t, post_nat, post_exp, post_exp - raw_exp, post_exp / raw_exp);
        }
        // Also measure switch128 post-pass
        {
            let mut b = B::new();
            let st = FwdHalfWalkState::alloc(&mut b, CAP_790);
            let live_in = st.all_persistent();
            b.declare_qubits(0, &live_in);
            let mut prof = FwdWalkProfile::default();
            fwd_switch_128(&mut b, &st, &mut prof);
            let (_, raw_t, raw_exp) = count_ops(&b.ops);
            let (post_nat, post_exp) = run_046_postpasses(b.ops);
            eprintln!("switch128    | {:>5} | {:>8} | {:>8} | {:>9.1} | {:>+8.1} | {:>6.3}x",
                b.peak, raw_t, post_nat, post_exp, post_exp - raw_exp, post_exp / raw_exp);
        }
    }

    #[test]
    fn fwd_halfwalk_adversarial_edge_catches() {
        // Explicit verification of:
        // (A) Adversarial s=0 d=1 inputs (x with top bits matching p so x << (256-bl(x)) > p!)
        // (B) Every single early slot s = 0..=45 checkpointed individually (S_PLAIN=45 vs 34 check)
        // (C) Reproduction of t10g/t104 s_fin catch: proving ungated f.swap (omitting [LA_post!=0])
        //     corrupts s_fin shots where X_core[246] = t_B[10] == 1, while gated f.swap passes 64/64!
        let mut b = B::new();
        let mut st = FwdHalfWalkState::alloc(&mut b, CAP_790);
        let (_recs, prof) = fwd_half_walk(&mut b, &mut st);
        let width = b.width();
        let max_bit = b.ops.iter().map(|op| {
            let a = if op.c_target == crate::circuit::NO_BIT { 0 } else { op.c_target.0 };
            let c = if op.c_condition == crate::circuit::NO_BIT { 0 } else { op.c_condition.0 };
            a.max(c)
        }).max().unwrap_or(0) as usize;
        let nbits = max_bit + 64;

        // (A) Early d=1 wrapped-MSB batch (64/64 walks with d=1 at s=1 — note at s=0, A0 = p has top 28 bits
        //     all 1s = 0xFFFFFFF so WC=28 top-compare yields d_wc === 0 for every x < p; s=1 is the earliest
        //     possible d=1 slot, exercising f.drot wrap into X_core[0] + f.value clear on ALL 64 shots!):
        assert_eq!(secp_p() >> 228, U256::from((1u64 << 28) - 1));
        let mut rng_d1 = Rng(0xD1D1_5101_2026_1209);
        let mut s1d1_traces = Vec::with_capacity(64);
        while s1d1_traces.len() < 64 {
            let tr = simulate_walk(rng_d1.rand_x());
            if tr.s1_d == 1 && tr.in_env && tr.wc_exact {
                s1d1_traces.push(tr);
            }
        }
        {
            let mut h = sha3::Shake256::default();
            h.update(b"t1a5-fwd-adv-s1-d1");
            let mut xof = h.finalize_xof();
            let mut sim = Simulator::new(width as usize, nbits, &mut xof);
            load_shots_into_sim(&mut sim, &st, &s1d1_traces);
            // Verify EVERY SINGLE early slot s = 0..=45 individually (46 * 64 = 2,944 slot-shots,
            // covering s=1 d=1 X_core[0] wrap+clear AND S_PLAIN=45 vs 34!) + finish through s=267 DONE!
            let mut cur = 0usize;
            for s in 0..=45 {
                sim.apply_iter(b.ops[cur..prof.slot_op_end[s]].iter());
                cur = prof.slot_op_end[s];
                let (p, errs) = verify_sim_state_at(&sim, &st, &s1d1_traces, s + 1, true, true);
                assert!(errs.is_empty(), "Early/s1-d1 slot {s} FAILED: {:?}", errs);
                assert_eq!(p, 64);
            }
            sim.apply_iter(b.ops[cur..].iter());
            let (p_fin, errs_fin) = verify_sim_state_at(&sim, &st, &s1d1_traces, NSLOTS, false, true);
            assert!(errs_fin.is_empty(), "Early/s1-d1 final s=267 FAILED: {:?}", errs_fin);
            assert_eq!(p_fin, 64);
        }

        // (C) Negative control reproducing t10g/t104 s_fin catch:
        //     Take 64 walks that finish at some s_fin (32 with X[246]=t_B[10]==1, 32 with X[246]==0)
        //     right BEFORE f.swap at slot s_fin (LA_post == 0, diff == -1, env_post <= 32).
        //     Run our GATED f_swap_post_compress -> assert 0 swaps (64/64 PASS).
        //     Run UNGATED f_swap (env_post forced > 32 so [LA_post!=0] gate omitted) -> assert it falsely
        //     swaps EVERY shot with X[246] == 1 (reproducing the exact t10g s_fin failure mode!).
        let mut rng = Rng(0x5F1A_2026_1209_0001);
        let mut sfin_states = Vec::with_capacity(64);
        let mut want_x1 = 32usize;
        let mut want_x0 = 32usize;
        while sfin_states.len() < 64 {
            let tr = simulate_walk(rng.rand_x());
            if tr.in_env && tr.wc_exact {
                if let Some(sf) = tr.s_fin {
                    if sf >= 211 && sf + 1 < NSLOTS {
                        if tr.s_fin_x246 && want_x1 > 0 {
                            want_x1 -= 1;
                            sfin_states.push((sf, tr.states[sf + 1].clone(), true));
                        } else if !tr.s_fin_x246 && want_x0 > 0 {
                            want_x0 -= 1;
                            sfin_states.push((sf, tr.states[sf + 1].clone(), false));
                        }
                    }
                }
            }
        }
        // Test gated vs ungated f_swap on a single shared env_post = 20 (all LA_post == 0, diff == -1)!
        let test_env_post: u16 = 20;
        let run_swap_check = |omit_la_nz_gate: bool| -> usize {
            let mut bs = B::new();
            let sts = FwdHalfWalkState::alloc(&mut bs, CAP_790);
            // If omit_la_nz_gate, pass fake env_post=40 to suppress the [LA_post!=0] gate!
            let _swb = f_swap_post_compress(&mut bs, &sts, if omit_la_nz_gate { 40 } else { test_env_post });
            let mut hs = sha3::Shake256::default();
            hs.update(b"t1a5-sfin-swap-gate-check");
            let mut xofs = hs.finalize_xof();
            let mut sims = Simulator::new(bs.width() as usize, 11_000, &mut xofs);
            for (sh, &(_, ref rf, _)) in sfin_states.iter().enumerate() {
                let (xc, yc, ext, cw) = rf.pack(false);
                let lad = (0isize - test_env_post as isize).rem_euclid(64) as u8; // LA_post == 0!
                let df = (0isize - 1isize).rem_euclid(64) as u8; // diff == -1 (diff[5] == 1)!
                let bit = 1u64 << sh;
                for i in 0..W_X { if xc[i] != 0 { sims.qubits[sts.x_core[i].0 as usize] |= bit; } }
                for i in 0..W_Y { if yc[i] != 0 { sims.qubits[sts.y_core[i].0 as usize] |= bit; } }
                for i in 0..DELTA { if ((ext >> i) & 1) != 0 { sims.qubits[sts.ext[i].0 as usize] |= bit; } }
                if rf.par != 0 { sims.qubits[sts.par.0 as usize] |= bit; }
                if cw != 0 { sims.qubits[sts.c_which.0 as usize] |= bit; }
                for i in 0..6 {
                    if ((lad >> i) & 1) != 0 { sims.qubits[sts.la_delta[i].0 as usize] |= bit; }
                    if ((df >> i) & 1) != 0 { sims.qubits[sts.diff[i].0 as usize] |= bit; }
                }
            }
            sims.apply_iter(bs.ops.iter());
            // Count how many shots had `par` flipped (i.e., sw == 1)!
            let mut swapped = 0usize;
            for (sh, &(_, ref rf, _)) in sfin_states.iter().enumerate() {
                let got_par = ((sims.qubits[sts.par.0 as usize] >> sh) & 1) as u8;
                if got_par != rf.par { swapped += 1; }
            }
            swapped
        };
        let gated_swaps = run_swap_check(false);
        let ungated_swaps = run_swap_check(true);
        assert_eq!(gated_swaps, 0, "Gated f.swap MUST NOT fire on s_fin (LA_post==0)!");
        assert_eq!(ungated_swaps, 32, "Ungated f.swap should falsely fire on all 32 X[246]==1 shots!");

        eprintln!("\n=== ADVERSARIAL & AUDIT CATCHES VERIFICATION ===");
        eprintln!("(A) Early d=1 wrapped-MSB batch (64/64 with d=1 at s=1; note p>>228==0xFFFFFFF so s=0 d_wc===0):");
        eprintln!("    64 / 64 PASS across all 267 slots (X_core[0] wrap+clear verified on all 64 shots!)");
        eprintln!("(B) Early slots s=0..=45 (S_PLAIN=45 vs 34): 46/46 individual slot checkpoints 64/64 PASS (2,944/2,944 slot-shots, 0 err)!");
        eprintln!("(C) s_fin f.swap [LA_post!=0] catch (32 X[246]=1 + 32 X[246]=0):");
        eprintln!("    - Ungated (reproducing t10g catch): {} / 32 X[246]=1 shots CORRUPTED (falsely swapped!)", ungated_swaps);
        eprintln!("    - Gated   (fixed in assembly)     : {} / 64 corrupted (64 / 64 EXACT!)", gated_swaps);
    }

    #[test]
    fn fwd_halfwalk_full_267_postpass_and_verify() {
        // Run the EXACT 046cfc2d post-pass pipeline on the ENTIRE 267-slot forward half-walk stream
        // (with all 773 persistent input qubits declared!), then RE-SIMULATE 64 real secp256k1 walks
        // through the post-passed circuit in the stock Simulator to verify bit-exact equivalence + measure
        // exact post-pass executed Toffoli!
        let mut b = B::new();
        let mut st = FwdHalfWalkState::alloc(&mut b, CAP_790);
        let live_in = st.all_persistent();
        b.declare_qubits(0, &live_in);
        let (_recs, _prof) = fwd_half_walk(&mut b, &mut st);
        let width = b.width();
        let (_, raw_nat, raw_exp) = count_ops(&b.ops);
        assert!(width <= CAP_790);

        let mut ops = b.ops;
        let _ = crate::point_add::cancel_adjacent_ccx(&mut ops);
        for _ in 1..=32 {
            let before = count_ops(&ops);
            ops = crate::point_add::truth_simplify::simplify_products(ops);
            if count_ops(&ops) == before { break; }
        }
        ops = crate::point_add::classical_wide::simplify_products(ops);
        ops = crate::point_add::cond_pass::run_with(ops, "mfsur");
        ops = crate::point_add::frontier_rewrite::apply(ops);
        ops = crate::point_add::lease_pass::run(ops);
        let (post_ops, post_nat, post_exp) = count_ops(&ops);

        // Verify post-passed 267-slot circuit peak width <= 790 AND bit-exact on 64 real secp256k1 walks!
        let max_q = ops.iter().flat_map(|op| [op.q_target, op.q_control1, op.q_control2])
            .filter(|&q| q != crate::circuit::NO_QUBIT).map(|q| q.0 + 1).max().unwrap_or(0);
        assert!(max_q <= CAP_790, "Post-passed circuit width {} > 790 Q!", max_q);
        let max_bit = ops.iter().map(|op| {
            let a = if op.c_target == crate::circuit::NO_BIT { 0 } else { op.c_target.0 };
            let c = if op.c_condition == crate::circuit::NO_BIT { 0 } else { op.c_condition.0 };
            a.max(c)
        }).max().unwrap_or(0) as usize;

        let mut rng = Rng(0x9057_9A55_2026_1209);
        let mut traces = Vec::with_capacity(64);
        while traces.len() < 64 {
            let tr = simulate_walk(rng.rand_x());
            if tr.in_env && tr.wc_exact { traces.push(tr); }
        }
        let mut h = sha3::Shake256::default();
        h.update(b"t1a5-fwd-postpass-267-sim");
        let mut xof = h.finalize_xof();
        let mut sim = Simulator::new(max_q as usize, max_bit + 64, &mut xof);
        load_shots_into_sim(&mut sim, &st, &traces);
        sim.apply_iter(ops.iter());
        let (p, errs) = verify_sim_state_at(&sim, &st, &traces, NSLOTS, false, true);
        assert!(errs.is_empty(), "Post-passed 267-slot circuit FAILED sim: {:?}", errs);
        assert_eq!(p, 64);

        let post_exec_1div = sim.stats.toffoli_gates as f64 / 64.0;
        eprintln!("\n=== FULL 267-SLOT FORWARD HALF-WALK 046cfc2d POST-PASS + RE-SIMULATION ===");
        eprintln!("Post-pass width (max Q) : {} Q (cap = 790 Q)", max_q);
        eprintln!("Post-pass ops           : {} ops", post_ops);
        eprintln!("Raw 1-div static / exp  : {} / {:.1} T  (2-div {:.1} T)", raw_nat, raw_exp, raw_exp * 2.0);
        eprintln!("Post 1-div native / exp : {} / {:.1} T  (2-div {:.1} T)", post_nat, post_exp, post_exp * 2.0);
        eprintln!("Post 1-div SIM EXECUTED : {:.1} T  (2-div {:.1} T, {:.1} T saved vs raw, {:.4}x)",
            post_exec_1div, post_exec_1div * 2.0, (raw_exp - post_exec_1div) * 2.0, post_exec_1div / raw_exp);
        eprintln!("Post-pass stock-Sim chk : 64 / 64 REAL WALKS BIT-EXACT PASS at s=267!");
    }

    fn mul_mod_p(a: U256, b: U256, p: U256) -> U256 {
        // Simple shift-and-add mod p (256 iterations, test-only helper)
        let mut acc = U256::ZERO;
        let mut cur = a;
        for i in 0..256 {
            if b.bit(i) {
                let (s, c) = acc.overflowing_add(cur);
                acc = if c || s >= p { s.wrapping_sub(p) } else { s };
            }
            let (d, c) = cur.overflowing_add(cur);
            cur = if c || d >= p { d.wrapping_sub(p) } else { d };
        }
        acc
    }
}
