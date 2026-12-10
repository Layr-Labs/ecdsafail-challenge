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
    add_mod, compress_ex, ge6_clean3, materialize_ex, switch_early_to_late_ex,
    switch_early_to_late_materialized, BzWires,
};
use super::greedyfrog_model::p as secp_p;
use super::builder::B;
use super::greedyfrog::{and_into, crot_up, zero_into};
use super::layout3_seam::{layout3_seam_apply, SeamCaller, SeamMode, SeamWires};
use super::len6::{
    dec_dirty, drot_update_6, renorm_update_6, renorm_update_6_capped, shift_env_6, swap_update_6,
    toggle_lb_delta, z0_test_6,
};
use super::mask::{ge_const_dirty, mup, top_carry, Lad, Mscr};
use super::t1a5_fwd_ival::{
    fwd_cof_ladder, fwd_cof_ladder_cdkm_785, fwd_cof_ladder_ex, fwd_value_ladder_on_lb,
    fwd_value_ladder_cdkm_785, fwd_value_ladder_on_lb_ex, mc_xor_hybrid, ttk_add_inplace,
    ttk_sub_inplace, CofLadderSpec, CofReceipts, PrefixDec, ValLadderSpec, ValReceipts,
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
        let x_core = b.alloc_n(W_X);
        let y_core = b.alloc_n(W_Y);
        let ext = b.alloc_n(DELTA);
        let dy = b.alloc_n(256);
        let par = b.alloc();
        let c_which = b.alloc();
        let la_delta = b.alloc_n(6);
        let diff = b.alloc_n(6);
        assert_eq!(b.live, 773, "Option B Δ=10 persistent frame must be exactly 773 Q");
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
/// Exact 0-clean-ancilla `out ^= gate & [s > t]` (`2n + 3` CCX gated / `2n - 1` ungated, `0` clean ancillas).
fn plain_top_compare_0anc(
    b: &mut B,
    t: &[QubitId],
    s: &[QubitId],
    out: QubitId,
    gate: Option<(QubitId, bool)>,
    dirty: &[QubitId],
) {
    let n = t.len();
    assert_eq!(n, s.len());
    assert!(n >= 2);
    for &q in t {
        b.x(q);
    }
    for i in 1..n {
        b.cx(s[i], t[i]);
    }
    match gate {
        Some((g, neg)) => {
            if neg { b.x(g); }
            b.ccx(g, s[n - 1], out);
            if neg { b.x(g); }
        }
        None => b.cx(s[n - 1], out),
    }
    for i in (1..(n - 1)).rev() {
        b.cx(s[i], s[i + 1]);
    }
    for i in 0..(n - 1) {
        b.ccx(s[i], t[i], s[i + 1]);
    }
    match gate {
        Some((g, neg)) => {
            super::arith::and_dirty(b, &[(g, neg), (s[n - 1], false), (t[n - 1], false)], out, dirty);
        }
        None => b.ccx(s[n - 1], t[n - 1], out),
    }
    for i in (0..(n - 1)).rev() {
        b.ccx(s[i], t[i], s[i + 1]);
    }
    for i in 1..(n - 1) {
        b.cx(s[i], s[i + 1]);
    }
    for i in 1..n {
        b.cx(s[i], t[i]);
    }
    for &q in t {
        b.x(q);
    }
}

fn plain_top_compare(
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
            } else {
                ge_const_dirty(b, lb_delta, thresh, f_q, dirty);
            }
            b.x(lb_delta[5]);
        }
    };
    toggle_big(b, f);

    // Choose `p_clean` to fit cap exact: live now = b.live; need c0(1) + optional t_cell(1) + dec(p_clean).
    let c0 = b.alloc();
    let t_cell_opt = if cap.saturating_sub(b.live) >= 1 { Some(b.alloc()) } else { None };
    let p_clean = (cap.saturating_sub(b.live) as usize).min(5);
    let mut dec = PrefixDec::alloc(b, lb_delta, p_clean);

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
            if let Some(tc) = t_cell_opt {
                dec.toggle_leaf(b, key, f, &[tc], dirty);
            } else {
                dec.toggle_leaf(b, key, f, &[], dirty);
            }
        }
        let (tl, sl) = (t_lanes[l], s_lanes[l]);
        if let Some(t_cell) = t_cell_opt {
            b.cx(c, sl);
            b.and_c(f, sl, t_cell);
            b.cx(c, tl);
            b.ccx(t_cell, tl, c);
            b.and_u(f, sl, t_cell);
        } else {
            b.cx(c, sl);
            b.cx(c, tl);
            super::arith::and_dirty(b, &[(f, false), (sl, false), (tl, false)], c, dirty);
        }
    }

    if split_l < WC_CMP {
        let sc = Mscr { f: c0, t: c0, gf: c0, chain: vec![] };
        let g_slice: &[QubitId] = match &t_cell_opt {
            Some(tc) => std::slice::from_ref(tc),
            None => &[],
        };
        let ld = Lad {
            t: &t_lanes[split_l..],
            s: &s_lanes[split_l..],
            c0: c,
            srcs: &[],
            f0: false,
            cmpl: true,
            sc: &sc,
            g: g_slice,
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
        if let Some(t_cell) = t_cell_opt {
            b.and_c(f, sl, t_cell);
            b.ccx(t_cell, tl, c);
            b.cx(c, tl);
            b.and_u(f, sl, t_cell);
            b.cx(c, sl);
        } else {
            super::arith::and_dirty(b, &[(f, false), (sl, false), (tl, false)], c, dirty);
            b.cx(c, tl);
            b.cx(c, sl);
        }
        let lb_here = wc - l;
        if lb_here >= lb_min && lb_here <= lb_max {
            let key = (lb_here as isize - env as isize).rem_euclid(64) as usize;
            if let Some(tc) = t_cell_opt {
                dec.toggle_leaf(b, key, f, &[tc], dirty);
            } else {
                dec.toggle_leaf(b, key, f, &[], dirty);
            }
        }
    }
    for &tl in &t_lanes[..split_l] {
        b.x(tl);
    }

    dec.free(b);
    if let Some(t_cell) = t_cell_opt {
        b.free(t_cell);
    }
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
    z0: Option<QubitId>,
    a1: QubitId,
    env: u16,
    d_env: u16,
) -> [BitId; 3] {
    let r = b.alloc_n(3);
    let x = &st.x_core;
    let w_x = x.len();

    if env > 36 {
        // Fast path (`s < 207`, `z0 = None` classically, `LA_drot >= 5` always):
        // Exact 5-Toffoli `r[0..3]` computation using 4 clean ancillas (`786 + 4 = 790 Q` exact!).
        debug_assert!(z0.is_none());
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
    } else if z0.is_none() && st.cap.saturating_sub(b.live) >= 4 {
        // W5b + L1 tail path (`env <= 36`, `z0` already freed => `b.live == 786 Q`, `room = 4 Q`):
        // Cache the 4-bit upper prefix `hi_eq = [la_delta[2..6] == hi]` (changes at most once across
        // `k = 0..=4`), eliminating ALL dirty borrows and reducing each clamp test from ~20 T to 2-3 T!
        let z = b.alloc();
        let t0 = b.alloc();
        let t1 = b.alloc();
        let hi_eq = b.alloc(); // 786 + 4 = 790 Q exact!
        let mut cur_hi: Option<usize> = None;

        let set_hi = |b: &mut B,
                      cur: &mut Option<usize>,
                      want: Option<usize>| {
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
        if env <= 31 {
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

        // Step k = 4: r[0] ^= r[2] & (!x[w_x-5]) & [LA_drot != 4]  (`z` idle -> keep `t0` live, 0-T uncompute!)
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
    } else {
        // Tail path (`s >= 207`, `env <= 36`, `z0` may be live => `room = 3 Q` -> `790 Q` exact!):
        // Sequential unary-to-binary build of `r[0..3]` with exact `[LA_drot != k]` clamps (`k = 1..4`).
        let z = b.alloc();
        let t0 = b.alloc();
        let t1 = b.alloc();

        // Step k = 0: r[0] ^= (!z0) & (!x[w_x-1])  [LA_drot >= 1 whenever z0 == 0!]
        b.x(x[w_x - 1]);
        match z0 {
            None => b.cx(x[w_x - 1], r[0]),
            Some(z0q) => {
                b.x(z0q);
                b.ccx(z0q, x[w_x - 1], r[0]);
                b.x(z0q);
            }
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
        // env <= 36 is always true in this branch
        toggle_eq_la(b, &st.la_delta, env, 4, t1, &[t0, z], &st.dy);
        b.and_c(r[2], x[w_x - 5], t0);
        b.x(t1);
        b.ccx(t0, t1, r[0]);
        b.x(t1);
        b.and_u(r[2], x[w_x - 5], t0);
        toggle_eq_la(b, &st.la_delta, env, 4, t1, &[t0, z], &st.dy);
        b.x(x[w_x - 5]);

        b.free_n(&[t1, t0, z]);
    }

    // 4-reflection upward barrel rotation by r (`492 T`, `0` ancillas!)
    rotate_three(b, &st.x_core, &r, false);

    // Update `(la_delta, diff)` with `d_env` fold (`14..18 T`, `<= 3 Q` -> `<= 790 Q`!)
    renorm_update_6(b, &st.la_delta, &st.diff, &r, d_env, false);

    // Convert `r[0..3]` -> `code[0..3]` in-place (`0 T`!):
    //   a1 = 1 (DIGIT):  code = r ∈ 0..=5
    //   a1 = 0, z0 = 0 (STALL, r=1): code = 1 ^ 7 = 6
    //   a1 = 0, z0 = 1 (DONE,  r=0): code = 0 ^ 7 = 7
    b.x(a1);
    for &rq in &r {
        b.cx(a1, rq);
    }
    b.x(a1);

    // Uncompute `a1` (`a1 === !(code[2] & code[1])`) -> `1 T`, `0` ancillas!
    b.x(a1);
    b.ccx(r[2], r[1], a1);
    b.free(a1);

    // Uncompute `z0` (`z0 === code[0] & code[1] & code[2]`) -> `2 T`, `1` clean ancilla!
    if let Some(z0q) = z0 {
        let t = b.alloc();
        b.and_c(r[0], r[1], t);
        b.ccx(t, r[2], z0q);
        b.and_u(r[0], r[1], t);
        b.free(t);
        b.free(z0q);
    }

    // Ghost-measure `code[0..3]` into `code_bits: [BitId; 3]` and free `r`.
    let bits = b.fresh_bits(3);
    for i in 0..3 {
        b.hmr_to(r[i], bits[i]);
    }
    b.free_n(&r);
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
    let sw = b.alloc(); // live = 774 Q (16 clean ancillas available up to 790 Q!)

    // Compute `gate = [LA_post != 0] & x_core[246]` (when `env_post <= 32`, i.e., `s >= 210`).
    // Also compute `eq_gate = gate & [diff == 0] & [LA_post != 1]` (when `env_post <= 33`, `s >= 209`).
    let gate_is_alloc = env_post <= 32;
    let gate_q = if gate_is_alloc { b.alloc() } else { st.x_core[W_X - 1] };
    let lz_opt = if gate_is_alloc { Some(b.alloc()) } else { None };
    if let Some(lz) = lz_opt {
        // Compute `gate_q = [LA_post != 0] & x_core[246]` cleanly (and uncompute symmetrically below).
        z0_test_6(b, &st.la_delta, env_post, lz, &st.dy, true);
        b.x(lz);
        b.and_c(lz, st.x_core[W_X - 1], gate_q);
        b.x(lz);
    }

    // Term 1: `sw ^= gate & diff[5]` (`1 T`; note `diff[5]` and `diff == 0` are disjoint!)
    b.ccx(gate_q, st.diff[5], sw);

    // Term 2: `sw ^= gate & [diff == 0] & [LA_post != 1] & [y_core[219..246] > x_core[219..246]]`
    // Unmasked `plain_top_compare` is 100% exact for all `LA == LB >= 2` because `gcd(A, B) = 1`
    // forces `A != B` inside their top `LB` lanes (`046cfc2d` `greedyfrog.rs:750-752`)!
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

    plain_top_compare(
        b,
        &st.x_core[W_X - 1 - WC_CMP..W_X - 1],
        &st.y_core[W_X - 1 - WC_CMP..W_X - 1],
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
        b.and_u(lz, st.x_core[W_X - 1], gate_q);
        b.x(lz);
        z0_test_6(b, &st.la_delta, env_post, lz, &st.dy, true);
        b.free(lz);
        b.free(gate_q);
    }

    // Controlled swap on `(x_core[..246], y_core[..246])`, `(la_delta, diff)`, `par`, `c_which`.
    cswap_regs(b, sw, &st.x_core[..W_Y], &st.y_core[..W_Y]);
    swap_update_6(b, sw, &st.la_delta, &st.diff, 5, &st.dy);
    b.cx(sw, st.par);
    b.cx(sw, st.c_which);

    let sw_bit = b.fresh_bits(1)[0];
    b.hmr_to(sw, sw_bit);
    b.free(sw);
    sw_bit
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
/// (`env_post <= 33`) at `782 Q` F2d-2 materialized base:
/// - Allocates ONLY `ne1` (`+1 Q` -> peak live `786 Q` floor!), then runs ONE folded 8-literal
///   cap-aware `mc_xor_hybrid` directly into `eq_gate`!
/// - Exact floor: **`786 Q`** (serves ALL caps `786..=791+` cleanly; saves `-232 T` at `790 Q` vs split 4+4!).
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
    if cap <= b.live {
        // 0-clean-ancilla `785 Q` tail path (`P & [LA != 1] = P ^ (P & [LA == 1])`):
        let bulk_lits: [(QubitId, bool); 7] = [
            (gate_q, false),
            (diff[0], true),
            (diff[1], true),
            (diff[2], true),
            (diff[3], true),
            (diff[4], true),
            (diff[5], true),
        ];
        mc_xor_capped(b, &bulk_lits, eq_gate, cap, dirty);
        let mut full_lits = Vec::with_capacity(13);
        full_lits.extend_from_slice(&bulk_lits);
        full_lits.extend_from_slice(&la1_lits);
        mc_xor_capped(b, &full_lits, eq_gate, cap, dirty);
        return;
    }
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

/// F2d-2 (**FUULPELZGANG**) cap-aware Uncompressed `f.swap` running at `782 Q` materialized base
/// (`tmp[0..Δ]` live, `0` `c_which`), **`Peak <= cap` down to `786 Q` EXACT** (serves ALL rungs
/// `786..=791+ Q` and any `Δ` via dynamic `x_core`/`y_core`/`ext` slices!):
/// - Uses explicit `target_0 = (-env_post).rem_euclid(64)` for `env_post <= 32` (fixes `s = 210, env_post = 32`).
/// - Uses `mc_xor_capped` + folded 8-literal tail `eq_gate` + cap-aware `plain_top_compare` & `swap_update_6`.
/// - `cswap_regs(sw, x_core[..w_y], y_core[..w_y])` + `cswap_regs(sw, tmp, &st.ext)` + `par ^= sw` + `Hmr(sw)`.
fn f_swap_uncompressed(b: &mut B, st: &FwdHalfWalkState, tmp: &[QubitId], env_post: u16) -> BitId {
    let z_drop = st.ext.len() - tmp.len();
    assert!(z_drop <= 2, "f_swap_uncompressed unexpected z_drop={z_drop}");
    let base_b: u64 = 782 - z_drop as u64;
    assert_eq!(b.live, base_b, "f_swap_uncompressed expects {base_b} Q materialized base, got {}", b.live);
    let ext_swap = &st.ext[z_drop..];
    let w_x = st.x_core.len();
    let w_y = st.y_core.len();
    let sw = b.alloc(); // 783 Q

    // Compute `gate_q = [LA_post != 0] & x_core[w_x - 1]` when `env_post <= 32` (`s >= 210`).
    // Identity: `gate_q = x_msb ^ (x_msb & [LA_post == 0])` — ZERO persistent `lz` qubit!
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
    if st.cap <= b.live {
        plain_top_compare_0anc(
            b,
            &st.x_core[w_x - 1 - S03_WC_SWAP_CMP..w_x - 1],
            &st.y_core[w_x - 1 - S03_WC_SWAP_CMP..w_x - 1],
            sw,
            Some((eq_gate, false)),
            &st.dy,
        );
    } else {
        plain_top_compare(
            b,
            &st.x_core[w_x - 1 - S03_WC_SWAP_CMP..w_x - 1],
            &st.y_core[w_x - 1 - S03_WC_SWAP_CMP..w_x - 1],
            sw,
            Some((eq_gate, false)),
            st.cap,
        );
    }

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

    // Controlled swap on `(x_core[..w_y], y_core[..w_y])`, `(tmp, ext_swap)`, `(la_delta, diff)`, `par`.
    cswap_regs(b, sw, &st.x_core[..w_y], &st.y_core[..w_y]);
    cswap_regs(b, sw, tmp, ext_swap);
    let upd_pool = (st.cap.saturating_sub(b.live) as usize).min(5);
    swap_update_6(b, sw, &st.la_delta, &st.diff, upd_pool, &st.dy);
    b.cx(sw, st.par);

    let sw_bit = b.fresh_bits(1)[0];
    b.hmr_to(sw, sw_bit);
    b.free(sw);
    assert_eq!(b.live, base_b);
    sw_bit
}

/// W2 (`FusedSwapDcmp`): fused uncompressed `f.swap` that computes `d_next = x_msb & [Y_top > X_top]`
/// ONCE before `sw` (at `783 Q`, full `6p` pool in `plain_top_compare` -> `790 Q` exact!), reuses
/// `d_next` for `sw ^= [diff == 0] & d_next` (`6 T` clean `and_c`/`and_u` at `789 Q`), then flips
/// `d_next ^= sw` (`0 T`) so `d_next === d_{s+1}` on exit (`783 Q`), eliminating `f.dcmp` on `s + 1`!
///
/// Only valid when `env_post >= 60` (`s <= 43` Early, `45 <= s <= 182` Plain; NEVER across `s = 44->45`
/// merge or `s = 183->184` plain->masked cutoff).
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
    let z_drop = st.ext.len() - tmp.len();
    assert!(z_drop <= 2, "f_swap_uncompressed_fused unexpected z_drop={z_drop}");
    let base_b: u64 = 782 - z_drop as u64;
    assert_eq!(b.live, base_b, "f_swap_uncompressed_fused expects {base_b} Q base, got {}", b.live);
    let ext_swap = &st.ext[z_drop..];
    assert!(env_post >= 54, "W2 FusedSwapDcmp (S03) requires env_post >= 54, got {env_post}");
    let w_x = st.x_core.len();
    let w_y = st.y_core.len();

    // 1. Allocate `d_next` BEFORE `sw` (`783 Q` -> `plain_top_compare` gets 6p pool -> `790 Q` exact!).
    let d_next = b.alloc();
    plain_top_compare(
        b,
        &st.x_core[w_x - 1 - WC_CMP..w_x - 1],
        &st.y_core[w_x - 1 - WC_CMP..w_x - 1],
        d_next,
        Some((st.x_core[w_x - 1], false)),
        st.cap,
    );

    // 2. Compute `sw = x_msb & diff[5] ^ ([diff == 0] & d_next)` (`1 + 6 = 7 T`, `Peak <= 789 Q`).
    let sw = b.alloc(); // 784 Q
    b.ccx(st.x_core[w_x - 1], st.diff[5], sw);
    if st.cap.saturating_sub(b.live) >= 5 {
        for &q in &st.diff {
            b.x(q);
        }
        let t = b.alloc_n(5); // 789 Q <= 790 Q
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

    // 3. Controlled swap + `swap_update_6` (5p pool at `784 + 5 = 789 Q`!) + `par ^= sw` + `d_next ^= sw`.
    cswap_regs(b, sw, &st.x_core[..w_y], &st.y_core[..w_y]);
    cswap_regs(b, sw, tmp, ext_swap);
    let upd_pool = (st.cap.saturating_sub(b.live) as usize).min(5);
    swap_update_6(b, sw, &st.la_delta, &st.diff, upd_pool, &st.dy);
    b.cx(sw, st.par);
    b.cx(sw, d_next);

    let sw_bit = b.fresh_bits(1)[0];
    b.hmr_to(sw, sw_bit);
    b.free(sw);
    assert_eq!(b.live, base_b + 1);
    (sw_bit, Some(d_next))
}

// =============================================================================
// 4. SINGLE FORWARD SLOT & FULL 267-SLOT FORWARD HALF-WALK
// =============================================================================

/// Build exact `ValLadderSpec` and `CofLadderSpec` for slot `s` (`0..267`).
pub fn slot_ladder_specs(s: usize) -> (ValLadderSpec, CofLadderSpec) {
    let env = T1A5_ENV_267[s];
    let early = s < SW_SLOT;
    // With `d` ghosted before `f.value`/`f.cof`:
    //   s < 211 (no z0): `783 Q` -> `p_clean = 3` (`790 Q` EXACT!)
    //   s >= 211 (z0 live): `784 Q` -> `p_clean = 2` (`790 Q` EXACT!)
    let p_clean = if s < FIRST_Z0_SLOT { 3 } else { 2 };

    let (val_lo, val_hi, cof_lo, cof_hi) = if early {
        (
            (S03_VAL_LO[s] as usize).max(DELTA + 1),
            (S03_VAL_HI[s] as usize).min(256),
            (S03_COF_LO[s] as usize).max(DELTA + 1),
            (S03_COF_HI[s] as usize).min(256),
        )
    } else {
        (
            (S03_VAL_LO[s] as usize).max(1),
            (S03_VAL_HI[s] as usize).min(W_Y),
            (S03_COF_LO[s] as usize).max(1),
            (S03_COF_HI[s] as usize).min(W_Y),
        )
    };

    let val_spec = ValLadderSpec {
        env,
        lo: val_lo,
        hi: val_hi,
        early,
        delta: DELTA,
        p_clean_up: p_clean,
        p_clean_down: p_clean,
        ord_pool_cap: 0,
    };
    let cof_spec = CofLadderSpec {
        env,
        lo: cof_lo,
        hi: cof_hi,
        early,
        delta: DELTA,
        p_clean,
        allow_hi_plus_one: false,
        handle_done: !early && env <= 32,
    };
    (val_spec, cof_spec)
}

/// Emit one complete Option B forward slot `s ∈ 0..267` on `st` (compressed `773 Q` entry & exit).
pub fn fwd_slot(
    b: &mut B,
    st: &mut FwdHalfWalkState,
    s: usize,
    prof: &mut FwdWalkProfile,
) -> SlotReceipts {
    assert_eq!(b.live, 773, "slot {s}: expected 773 live Q on entry, got {}", b.live);
    let env = T1A5_ENV_267[s];
    let env_next = if s + 1 < NSLOTS { T1A5_ENV_267[s + 1] } else { 0 };
    let d_env = env - env_next;
    let early = s < SW_SLOT;
    let (val_spec, cof_spec) = slot_ladder_specs(s);

    let slot_t0 = b.tof;
    let mut slot_peak = b.live;

    // 1. `f.mat`: allocate `tmp[0..10]`, call `materialize_ex(..., par)` at `783 Q -> 7p` pool on ALL 267 slots!
    //    Running `f.mat` BEFORE `f.z0` gives all 56 tail slots (`s >= 211`) full 7-qubit carry pool (`c=4`
    //    chunked Hensel instead of `c=3`) at ZERO extra qubits (`f.mat` never reads `z0` or `y_core[64..70]`).
    let tmp = prof.record(b, SEC_MAT, |b| {
        let tmp = b.alloc_n(DELTA);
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

    // 2. `f.z0`: on `s >= 211`, compute `z0 = [LA == 0]` and increment complemented `done_cnt` in `y_core[64..70]`
    //    (`782 + z0(1) + anc(5) = 788 Q <= 790 Q`, BEFORE `f.cof` so both `f.cof` and `i.cof` see post-inc cnt!).
    let z0: Option<QubitId> = if s >= FIRST_Z0_SLOT {
        prof.record(b, SEC_Z0, |b| {
            let z0q = b.alloc();
            z0_test_6(b, &st.la_delta, env, z0q, &st.dy, true);
            let anc = b.alloc_n(5);
            dec(b, z0q, &st.y_core[DONE_CNT_LO..DONE_CNT_LO + 6], &anc);
            b.free_n(&anc);
            Some(z0q)
        })
    } else {
        None
    };

    // 3. `f.a1`: `a1 = (!z0) & x_core[246]`.
    let a1 = prof.record(b, SEC_A1, |b| {
        let a1 = b.alloc();
        match z0 {
            None => b.cx(st.x_core[W_X - 1], a1),
            Some(z0q) => {
                b.x(z0q);
                b.ccx(z0q, st.x_core[W_X - 1], a1);
                b.x(z0q);
            }
        }
        a1
    });

    // 4. `f.dcmp`: `d = a1 & [B << e > A]` on top 27 lanes below equal MSB `246`.
    let d = prof.record(b, SEC_DCMP, |b| {
        let d = b.alloc();
        if env >= 60 {
            plain_top_compare(
                b,
                &st.x_core[W_X - 1 - WC_CMP..W_X - 1],
                &st.y_core[W_X - 1 - WC_CMP..W_X - 1],
                d,
                Some((a1, false)),
                st.cap,
            );
        } else {
            // Convert `la_delta` -> `lb_delta = la_delta - diff` (`5 T` using clean pool `5 Q` <= 790 Q!)
            let pool5 = b.alloc_n(5);
            add_mod(b, &st.la_delta, &st.diff, true, &pool5);
            b.free_n(&pool5);

            masked_top_compare_6(b, &st.x_core, &st.y_core, &st.la_delta, env, val_spec.lo, a1, d, &st.dy, st.cap);

            let pool5 = b.alloc_n(5);
            add_mod(b, &st.la_delta, &st.diff, false, &pool5);
            b.free_n(&pool5);
        }
        d
    });

    // 5. `f.drot`: `crot_up(d, x_core, 1)` + `LA_delta -= d; diff -= d` + ghost-measure `d`!
    //    (DO NOT touch `x_core[0]`: `fwd_value_ladder_on_lb` clears `x_core[0] ^= a1 & borrow_out`!)
    let bit_d = prof.record(b, SEC_DROT, |b| {
        crot_up(b, d, &st.x_core, 1);
        drot_update_6(b, d, &st.la_delta, &st.diff, false, 5, &st.dy);
        let bd = b.fresh_bits(1)[0];
        b.hmr_to(d, bd);
        b.free(d);
        bd
    });

    // 6. `f.value` (runs BEFORE `f.cof` so `x_core[0]` is cleared before `f.cof` reads it!):
    //    Amortize `la_delta -> lb_delta` ONCE across seam (Early) + `fwd_value_ladder_on_lb`!
    let val_recs = {
        let pool5 = prof.record(b, SEC_VALUE, |b| {
            let p5 = b.alloc_n(5);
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
                layout3_seam_apply(b, &sw, SeamCaller::EarlyFwdValue, SeamMode::Clean4);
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
            let p5 = b.alloc_n(5);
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
                layout3_seam_apply(b, &sw, SeamCaller::LateFwdCof, SeamMode::Clean4);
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

    // 8. `f.renorm` + `code[0..3]` conversion + uncompute `a1, z0` + ghost `code_bits`.
    let code_bits = prof.record(b, SEC_RENORM, |b| f_renorm_and_ghost(b, st, z0, a1, env, d_env));

    // 9. `f.comp`: re-alloc `c_which`, call `compress_ex(..., par)` at `env_next`, free `tmp[0..10]`.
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

    assert_eq!(b.live, 773, "slot {s}: expected 773 live Q on exit, got {}", b.live);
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

/// Emit the Early -> Late switch funnel (`s_switch = 128`, `env = 119`) on compressed `773 Q` state.
pub fn fwd_switch_128(b: &mut B, st: &FwdHalfWalkState, prof: &mut FwdWalkProfile) {
    assert_eq!(b.live, 773);
    prof.record(b, SEC_SW128, |b| {
        let tmp = b.alloc_n(DELTA);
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
    assert_eq!(b.live, 773);
    assert!(b.peak <= st.cap, "switch128: peak {} > cap {}!", b.peak, st.cap);
}

/// F2d-2 Uncompressed Forward Slot (`s ∈ 0..267`, `782 Q` persistent materialized entry & exit):
/// ZERO `f.mat`, ZERO `f.comp`, ZERO `c_which`; steps `f.z0..f.renorm` are 100% bit-for-bit identical
/// to stock `fwd_slot`, producing bit-for-bit identical `SlotReceipts` for unchanged compressed `T2`/`T4`!
pub fn fwd_slot_uncompressed(
    b: &mut B,
    st: &mut FwdHalfWalkState,
    tmp: &[QubitId],
    s: usize,
    prof: &mut FwdWalkProfile,
) -> SlotReceipts {
    fwd_slot_uncompressed_ex(b, st, tmp, s, None, false, prof).0
}

/// F2d-2 Uncompressed Forward Slot with optional `W2` (`FusedSwapDcmp`) carry-in `carried_d` and
/// carry-out `emit_d_next` (`s = 0..45` Early hybrid path).
pub fn fwd_slot_uncompressed_ex(
    b: &mut B,
    st: &mut FwdHalfWalkState,
    tmp: &[QubitId],
    s: usize,
    carried_d: Option<QubitId>,
    emit_d_next: bool,
    prof: &mut FwdWalkProfile,
) -> (SlotReceipts, Option<QubitId>) {
    let expected_entry = if carried_d.is_some() { 783 } else { 782 };
    assert_eq!(
        b.live, expected_entry,
        "F2d-2 slot {s}: expected {expected_entry} live Q on entry, got {}",
        b.live
    );
    let env = T1A5_ENV_267[s];
    let env_next = if s + 1 < NSLOTS { T1A5_ENV_267[s + 1] } else { 0 };
    let d_env = env - env_next;
    let early = s < SW_SLOT;
    let (val_spec, cof_spec) = slot_ladder_specs(s);

    let slot_t0 = b.tof;
    let mut slot_peak = b.live;

    // 2. `f.z0`: on `s >= 211`, compute `z0 = [LA == 0]` and increment complemented `done_cnt` in `y_core[0..6]`.
    let z0: Option<QubitId> = if s >= FIRST_Z0_SLOT {
        debug_assert!(carried_d.is_none());
        prof.record(b, SEC_Z0, |b| {
            let z0q = b.alloc();
            z0_test_6(b, &st.la_delta, env, z0q, &st.dy, true);
            let anc = b.alloc_n(5);
            dec(b, z0q, &st.y_core[DONE_CNT_LO..DONE_CNT_LO + 6], &anc);
            b.free_n(&anc);
            Some(z0q)
        })
    } else {
        None
    };

    // 3. `f.a1`: `a1 = (!z0) & x_core[246]`.
    let a1 = prof.record(b, SEC_A1, |b| {
        let a1 = b.alloc();
        match z0 {
            None => b.cx(st.x_core[W_X - 1], a1),
            Some(z0q) => {
                b.x(z0q);
                b.ccx(z0q, st.x_core[W_X - 1], a1);
                b.x(z0q);
            }
        }
        a1
    });

    // 4. `f.dcmp`: `d = a1 & [B << e > A]` on top 27 lanes below equal MSB `246` (skipped if W2 carried `d`!).
    let d = if let Some(d_in) = carried_d {
        debug_assert!(env >= 60);
        d_in
    } else {
        prof.record(b, SEC_DCMP, |b| {
            let d = b.alloc();
            if env >= 60 {
                plain_top_compare(
                    b,
                    &st.x_core[W_X - 1 - WC_CMP..W_X - 1],
                    &st.y_core[W_X - 1 - WC_CMP..W_X - 1],
                    d,
                    Some((a1, false)),
                    st.cap,
                );
            } else {
                let pool5 = b.alloc_n(5);
                add_mod(b, &st.la_delta, &st.diff, true, &pool5);
                b.free_n(&pool5);

                masked_top_compare_6(b, &st.x_core, &st.y_core, &st.la_delta, env, val_spec.lo, a1, d, &st.dy, st.cap);

                let pool5 = b.alloc_n(5);
                add_mod(b, &st.la_delta, &st.diff, false, &pool5);
                b.free_n(&pool5);
            }
            d
        })
    };

    // 5. `f.drot`: `crot_up(d, x_core, 1)` + `LA_delta -= d; diff -= d` + ghost-measure `d`!
    let bit_d = prof.record(b, SEC_DROT, |b| {
        crot_up(b, d, &st.x_core, 1);
        drot_update_6(b, d, &st.la_delta, &st.diff, false, 5, &st.dy);
        let bd = b.fresh_bits(1)[0];
        b.hmr_to(d, bd);
        b.free(d);
        bd
    });

    // 6. `f.value` (+ Early `Layout-3` seam consuming `tmp`/`ext` directly!)
    let val_recs = {
        prof.record(b, SEC_VALUE, |b| {
            let p5 = b.alloc_n(5);
            add_mod(b, &st.la_delta, &st.diff, true, &p5);
            b.free_n(&p5);
        });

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
                layout3_seam_apply(b, &sw, SeamCaller::EarlyFwdValue, SeamMode::Clean4);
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
            let p5 = b.alloc_n(5);
            add_mod(b, &st.la_delta, &st.diff, false, &p5);
            b.free_n(&p5);
            vr
        })
    };

    // 7. `f.cof` (+ Late `Layout-3` seam consuming `tmp`/`ext` directly!)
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
                layout3_seam_apply(b, &sw, SeamCaller::LateFwdCof, SeamMode::Clean4);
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

    // 8. `f.renorm` + `code[0..3]` + uncompute `a1, z0` + ghost `code_bits`.
    let code_bits = prof.record(b, SEC_RENORM, |b| f_renorm_and_ghost(b, st, z0, a1, env, d_env));

    // 10. `f.swap`: directly on `782 Q` materialized state (with optional W2 `d_next` carry-out!).
    let (sw_bit, next_d) = prof.record(b, SEC_SWAP, |b| {
        f_swap_uncompressed_fused(b, st, tmp, env_next, emit_d_next)
    });

    let expected_exit = if emit_d_next { 783 } else { 782 };
    assert_eq!(
        b.live, expected_exit,
        "F2d-2 slot {s}: expected {expected_exit} live Q on exit, got {}",
        b.live
    );
    for &ml in &prof.max_live {
        if ml > slot_peak {
            slot_peak = ml;
        }
    }
    assert!(b.peak <= st.cap, "F2d-2 slot {s}: peak {} > cap {}!", b.peak, st.cap);

    prof.slot_op_end.push(b.ops.len());
    prof.slot_static_tof.push(b.tof - slot_t0);
    prof.slot_peak_q.push(b.peak);
    prof.total_peak_q = prof.total_peak_q.max(b.peak);

    (SlotReceipts { cof: cof_recs, val: val_recs, bit_d, sw_bit, code_bits }, next_d)
}

/// F2d-2 Zero-Bézout Early -> Late switch (`s_switch = 128`, `env = 119`) on `782 Q` materialized state.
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
    assert!(b.peak <= st.cap, "F2d-2 switch128: peak {} > cap {}!", b.peak, st.cap);
}

/// Emit the complete 267-slot Option B FORWARD half-walk using **F2d-2 Uncompressed-Forward**
/// (`0` `f.mat`, `0` `f.comp`, `0`-Bézout `switch128`, `0`-T `DONE` handoff to unchanged compressed `T2`/`T4`!).
pub fn fwd_half_walk(b: &mut B, st: &mut FwdHalfWalkState) -> (Vec<SlotReceipts>, FwdWalkProfile) {
    assert_eq!(b.live, 773, "fwd_half_walk entry live {} != 773", b.live);
    let pp = secp_p();

    // 1. Entry (`s = 0`): `c_which === 0` -> free `c_which`, allocate `tmp[0..DELTA] = p & (2^DELTA - 1)` (`0 T`)!
    b.free(st.c_which);
    let tmp = b.alloc_n(DELTA);
    for j in 0..DELTA {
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

    // 2. `0`-T `DONE` Handoff (`s = 267`): `tmp === p & (2^DELTA - 1)` -> XOR off, free `tmp`, alloc `c_which = 1`!
    for j in 0..DELTA {
        if pp.bit(j) {
            b.x(tmp[j]);
        }
    }
    b.free_n(&tmp);
    let cw = b.alloc();
    b.x(cw);
    st.c_which = cw;

    assert_eq!(b.live, 773, "fwd_half_walk exit live {} != 773", b.live);
    assert!(b.peak <= st.cap, "fwd_half_walk peak {} > cap {}!", b.peak, st.cap);
    prof.total_peak_q = b.peak;
    (receipts, prof)
}

// =============================================================================
// 4B. HYBRID `Δ = 10 (s < 45) / Δ = 0 (s >= 45)` MERGE & UNSPLIT FORWARD WALK
// =============================================================================

/// Exact `s = 44 <-> 45` (`env = 207`, `LA/LB ∈ [175..=238]`) Split-Low-10 -> Unsplit merge (`Peak = 787 Q`)!
/// Splices `lo[0..10]` (`A[0..10]` or `B[0..10]`) into `core` at `split = 257 - L` with `0-T` wire relabel
/// `[core[0..82], lo[0..10], core[82..]]` + `PrefixDec(4)` controlled slide (`~725 T`, `0` dirty wires!).
pub fn merge_one_reg(
    b: &mut B,
    core: &[QubitId],
    lo: &[QubitId],
    len_delta: &[QubitId],
    env: u16,
    dirty: &[QubitId],
) -> Vec<QubitId> {
    merge_one_reg_cap(b, core, lo, len_delta, env, dirty, 790)
}

pub fn merge_one_reg_cap(
    b: &mut B,
    core: &[QubitId],
    lo: &[QubitId],
    len_delta: &[QubitId],
    env: u16,
    dirty: &[QubitId],
    cap: u64,
) -> Vec<QubitId> {
    let m = lo.len();
    assert!(m > 0);
    assert_eq!(len_delta.len(), 6);
    let l_min = env as usize - 32;
    let l_max = env as usize + 31;
    let p_hi = 257 - l_min;
    let p_lo = 257 - l_max;

    let mut full = Vec::with_capacity(core.len() + m);
    full.extend_from_slice(&core[..p_hi]);
    full.extend_from_slice(lo);
    full.extend_from_slice(&core[p_hi..]);

    let f = b.alloc();
    let p_dec = (cap.saturating_sub(b.live) as usize).min(4);
    let mut dec = PrefixDec::alloc(b, len_delta, p_dec);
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

/// Exact inverse of `merge_one_reg`: un-merges `full` back into exact original `(core, lo_hi)`
/// for arbitrary splice width `m = Δ_e - Δ_p` (`Peak = 787 Q`, `0` dirty wires!).
pub fn unmerge_one_reg_m(
    b: &mut B,
    full: &[QubitId],
    m: usize,
    len_delta: &[QubitId],
    env: u16,
    dirty: &[QubitId],
) -> (Vec<QubitId>, Vec<QubitId>) {
    unmerge_one_reg_m_cap(b, full, m, len_delta, env, dirty, 790)
}

pub fn unmerge_one_reg_m_cap(
    b: &mut B,
    full: &[QubitId],
    m: usize,
    len_delta: &[QubitId],
    env: u16,
    dirty: &[QubitId],
    cap: u64,
) -> (Vec<QubitId>, Vec<QubitId>) {
    assert!(m > 0);
    assert_eq!(len_delta.len(), 6);
    let l_min = env as usize - 32;
    let l_max = env as usize + 31;
    let p_hi = 257 - l_min;
    let p_lo = 257 - l_max;

    let f = b.alloc();
    let p_dec = (cap.saturating_sub(b.live) as usize).min(4);
    let mut dec = PrefixDec::alloc(b, len_delta, p_dec);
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

/// Exact inverse of `merge_one_reg` for `m = DELTA = 10` (preserves 790 Q callers).
pub fn unmerge_one_reg(
    b: &mut B,
    full: &[QubitId],
    len_delta: &[QubitId],
    env: u16,
    dirty: &[QubitId],
) -> (Vec<QubitId>, Vec<QubitId>) {
    unmerge_one_reg_m(b, full, DELTA, len_delta, env, dirty)
}

/// Exact ladder specs for **Hybrid `Δ = 10 (s < 45) / Δ = 0 (s >= 45)`**:
/// - `s < 45`: identical to `slot_ladder_specs(s)` (`early = true, delta = 10`).
/// - `s >= 45`: unsplit `delta = 0` (`w_x = 257, w_y = 256`, `c_seam = None` on BOTH value & cof!).
///   Uses `ValLadderSpec { early: false, delta: 0 }` and `CofLadderSpec { early: true, delta: 0, handle_done: env <= 32 }`,
///   passing every existing ladder assertion with ZERO edits to `t1a5_fwd_ival.rs` or `t1a5_inv_cof.rs`!
pub fn slot_ladder_specs_hybrid(s: usize) -> (ValLadderSpec, CofLadderSpec) {
    if s < HYBRID_SPLIT_SLOT {
        return slot_ladder_specs(s);
    }
    let env = T1A5_ENV_267[s];
    // L1 (`z0`-free forward slot on s >= 211): `b.live == 783` across ALL `s >= HYBRID_SPLIT_SLOT` => `p_clean = 3`!
    let p_clean = 3;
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

/// Hybrid `Δ = 0` Unsplit Forward Slot (`s ∈ 45..267`, `782 Q` persistent unsplit entry & exit):
/// `st.x_core` len `257`, `st.y_core` len `256`, `st.ext` empty; ZERO `f.mat`, ZERO `f.comp`,
/// ZERO `f.seam`, ZERO `f.switch128`, ZERO `c_which`, `Peak <= 790 Q` EXACT!
pub fn fwd_slot_unsplit_d0(
    b: &mut B,
    st: &mut FwdHalfWalkState,
    s: usize,
    prof: &mut FwdWalkProfile,
) -> SlotReceipts {
    fwd_slot_unsplit_d0_ex(b, st, s, None, false, prof).0
}

/// Hybrid `Δ = 0` Unsplit Forward Slot (`s ∈ 45..267`) with:
/// - `L1` (`z0` uncomputed & freed immediately after `f.a1` -> `b.live == 783` -> `p_clean = 3` on `s >= 211`!)
/// - `W2` (`FusedSwapDcmp`: `carried_d` skips `f.dcmp`, `emit_d_next` carries `d_{s+1}` out on `s <= 182`)
/// - `W5a-fwd` (`LB_delta` kept live across `f.drot` on `env < 60`: skip `2x add_mod` + `dec(la_delta)`)
/// - `W5b` & `W5c-fwd` (inside `f_renorm_and_ghost` & `masked_top_compare_6`)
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
    let (val_spec, cof_spec) = slot_ladder_specs_hybrid(s);

    let slot_t0 = b.tof;

    // 1. `f.z0`: on `s >= 211`, compute `z0 = [LA == 0]` and dec `!done_cnt` in `y_core[0..6]`.
    let z0_tmp: Option<QubitId> = if s >= FIRST_Z0_SLOT {
        debug_assert!(carried_d.is_none());
        prof.record(b, SEC_Z0, |b| {
            let z0q = b.alloc();
            z0_test_6(b, &st.la_delta, env, z0q, &st.dy, true);
            let anc = b.alloc_n(5);
            dec(b, z0q, &st.y_core[DONE_CNT_LO..DONE_CNT_LO + 6], &anc);
            b.free_n(&anc);
            Some(z0q)
        })
    } else {
        None
    };

    // 2. `f.a1`: `a1 = (!z0) & x_full[256]`, then L1 immediately uncomputes & frees `z0` (`783 Q`!).
    let a1 = prof.record(b, SEC_A1, |b| {
        let a1 = b.alloc();
        match z0_tmp {
            None => b.cx(st.x_core[w_x - 1], a1),
            Some(z0q) => {
                b.x(z0q);
                b.ccx(z0q, st.x_core[w_x - 1], a1);
                b.x(z0q);
                z0_test_6(b, &st.la_delta, env, z0q, &st.dy, true);
                b.free(z0q);
            }
        }
        a1
    });

    // 3. `f.dcmp`: `d = a1 & [B << e > A]` on top `WC_CMP` lanes below equal MSB `256`.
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
                let pool5 = b.alloc_n(5);
                add_mod(b, &st.la_delta, &st.diff, true, &pool5);
                b.free_n(&pool5);

                masked_top_compare_6(b, &st.x_core, &st.y_core, &st.la_delta, env, val_spec.lo, a1, d, &st.dy, st.cap);
            }
            d
        })
    };

    // 4. `f.drot`: `crot_up(d, x_full, 1)` + update lengths + ghost-measure `d`!
    // W5a-fwd: when `lb_live` (`st.la_delta` holds `LB_delta`), `LB_delta` is invariant across `f.drot`,
    // so ONLY decrement `st.diff` (`5 T` vs `10 T`)!
    let bit_d = prof.record(b, SEC_DROT, |b| {
        crot_up(b, d, &st.x_core, 1);
        if lb_live {
            let anc = b.alloc_n(5);
            dec(b, d, &st.diff, &anc);
            b.free_n(&anc);
        } else {
            drot_update_6(b, d, &st.la_delta, &st.diff, false, 5, &st.dy);
        }
        let bd = b.fresh_bits(1)[0];
        b.hmr_to(d, bd);
        b.free(d);
        bd
    });

    // 5. `f.value` (`c_seam = None`, `delta = 0`, `w_x = 257`, `w_y = 256`):
    let val_recs = prof.record(b, SEC_VALUE, |b| {
        if !lb_live {
            let p5 = b.alloc_n(5);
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
        let p5 = b.alloc_n(5);
        add_mod(b, &st.la_delta, &st.diff, false, &p5);
        b.free_n(&p5);
        vr
    });

    // 6. `f.cof` (`c_seam = None`, `delta = 0`, `w_x = 257`, `w_y = 256`):
    let cof_recs = prof.record(b, SEC_COF, |b| {
        fwd_cof_ladder(b, &st.x_core, &st.y_core, &st.la_delta, a1, None, &st.dy, &cof_spec)
    });

    // 7. `f.renorm` + `code[0..3]` + uncompute `a1` + ghost `code_bits` (`z0` already freed by L1!):
    let code_bits = prof.record(b, SEC_RENORM, |b| f_renorm_and_ghost(b, st, None, a1, env, d_env));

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

/// Complete **Hybrid `Δ = 10 (s < 45) / Δ = 0 (s >= 45)`** 267-slot Forward Half-Walk:
/// - Entry: compressed `773 Q` `Δ = 10` frame from unchanged `optb_shell::div_enter`.
/// - `s = 0..44`: unchanged `Fuulpelzgang` `Δ = 10` (`782 Q`).
/// - `s = 44 -> 45` (`env = 207`): `merge_one_reg` merges `(x_core, tmp) -> X[257]` and
///   `(y_core, ext) -> Y[256]` (`Peak = 787 Q`, `0` dirty wires).
/// - `s = 45..266`: unsplit `Δ = 0` (`782 Q`, ZERO `seam`, ZERO `switch128`, ZERO `c_which`).
/// - Exit (`s = 267`): unsplit `782 Q` frame (`st.x_core` len `257`, `st.y_core` len `256`, `st.ext` empty).
pub fn fwd_half_walk_hybrid(b: &mut B, st: &mut FwdHalfWalkState) -> (Vec<SlotReceipts>, FwdWalkProfile) {
    assert_eq!(b.live, 773, "fwd_half_walk_hybrid entry live {} != 773", b.live);
    let pp = secp_p();

    // 1. Entry (`s = 0`): free `c_which === 0`, alloc `tmp[0..10] = p & 0x3ff` (`0 T`, `782 Q`).
    b.free(st.c_which);
    let tmp = b.alloc_n(DELTA);
    for j in 0..DELTA {
        if pp.bit(j) {
            b.x(tmp[j]);
        }
    }
    assert_eq!(b.live, 782);

    let mut receipts = Vec::with_capacity(NSLOTS);
    let mut prof = FwdWalkProfile::default();

    // 2. Early `Δ = 10` slots `s = 0..45` (W2 fuses `s = 0..=43 -> 1..=44`; `s = 44` exits at `782 Q`):
    let mut carried_d: Option<QubitId> = None;
    for s in 0..HYBRID_SPLIT_SLOT {
        let emit_d_next = s + 1 < HYBRID_SPLIT_SLOT;
        let (rec, next_d) = fwd_slot_uncompressed_ex(b, st, &tmp, s, carried_d, emit_d_next, &mut prof);
        receipts.push(rec);
        carried_d = next_d;
    }
    assert!(carried_d.is_none());

    // 3. `s = 44 -> 45` (`env = 207`) Split-Low-10 -> Unsplit merge (`Peak = 787 Q`, `782 Q` out):
    prof.record(b, SEC_SW128, |b| {
        let env45 = T1A5_ENV_267[HYBRID_SPLIT_SLOT]; // 207
        let x_full = merge_one_reg(b, &st.x_core, &tmp, &st.la_delta, env45, &st.dy);
        ttk_sub_inplace(b, &st.diff, &st.la_delta);
        let y_full = merge_one_reg(b, &st.y_core, &st.ext, &st.la_delta, env45, &st.dy);
        ttk_add_inplace(b, &st.diff, &st.la_delta);
        st.x_core = x_full;
        st.y_core = y_full;
        st.ext.clear();
    });
    prof.switch_op_end = b.ops.len();
    assert_eq!(b.live, 782);

    // 4. Plain unsplit `Δ = 0` slots `s = HYBRID_SPLIT_SLOT..267` (W2 fuses while `S03_VAL_LO[s+1] >= S03_WC_DCMP`):
    let mut carried_d: Option<QubitId> = None;
    for s in HYBRID_SPLIT_SLOT..NSLOTS {
        let emit_d_next = s + 1 < NSLOTS && (S03_VAL_LO[s + 1] as usize) >= S03_WC_DCMP;
        let (rec, next_d) = fwd_slot_unsplit_d0_ex(b, st, s, carried_d, emit_d_next, &mut prof);
        receipts.push(rec);
        carried_d = next_d;
    }
    assert!(carried_d.is_none());

    assert_eq!(b.live, 782, "fwd_half_walk_hybrid exit live {} != 782", b.live);
    assert!(b.peak <= st.cap, "fwd_half_walk_hybrid peak {} > cap {}!", b.peak, st.cap);
    prof.total_peak_q = b.peak;
    (receipts, prof)
}

// =============================================================================
// 4C. CAP-AWARE `787 Q` ROUND 2+3 HYBRID PARTIAL-MERGE (`Δ_e = 12 / Δ_p = 4`) FORWARD WALK
//     (`z0`-free + `t10p` 4x1Q adapters + `S03` Cal+2 + `W2` w/ s=127 break + `W5a/c` + `L3` + `L4`)
// =============================================================================

/// Exact cap- and delta-aware S03 ladder specs (fits down to `cap = 787 Q` where `p_clean = 0`!).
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

/// Cap-aware `z0`-free `f.renorm` + ghost `code_bits[0..3]`, supporting `cap = 787 Q` exact
/// (`b.live = 783` on entry -> `786 Q` with `r[0..3]` -> `1`-ancilla `t0`-only path `787 Q` exact
/// + `renorm_update_6_capped` `787 Q` exact + `shift_env_6` after `free(a1, r)` at `782 Q`!).
fn f_renorm_and_ghost_z0free(
    b: &mut B,
    st: &FwdHalfWalkState,
    has_z0: bool,
    a1: QubitId,
    env: u16,
    d_env: u16,
) -> [BitId; 3] {
    let x = &st.x_core;
    let w_x = x.len();
    if st.cap <= 785 {
        // Exact `785 Q` split `f.renorm` (`Base_B(782) + a1 + r1 + r2 = 785 Q`, then free `a1` -> `784 Q`,
        // alloc `r0` -> `785 Q` EXACT; 0 `SlotReceipts` change, 100% exact across all 8 cases 0..5/STALL/DONE!):
        let r1 = b.alloc(); // 784 Q
        let r2 = b.alloc(); // 785 Q
        let eq_la_lits = |k_val: usize| -> [(QubitId, bool); 6] {
            let key = (k_val as isize - env as isize).rem_euclid(64) as usize;
            [
                (st.la_delta[0], (key & 1) == 0),
                (st.la_delta[1], ((key >> 1) & 1) == 0),
                (st.la_delta[2], ((key >> 2) & 1) == 0),
                (st.la_delta[3], ((key >> 3) & 1) == 0),
                (st.la_delta[4], ((key >> 4) & 1) == 0),
                (st.la_delta[5], ((key >> 5) & 1) == 0),
            ]
        };

        // 1. r1 = [r >= 2] = a1 & !x[top] & !x[top-1] & (env > 33 || LA_drot != 1)
        mc_xor_hybrid(b, &[(a1, false), (x[w_x - 1], true), (x[w_x - 2], true)], r1, &[], &st.dy);
        if env <= 33 {
            let mut lits = Vec::with_capacity(9);
            lits.extend_from_slice(&eq_la_lits(1));
            lits.push((a1, false));
            lits.push((x[w_x - 1], true));
            lits.push((x[w_x - 2], true));
            mc_xor_hybrid(b, &lits, r1, &[], &st.dy);
        }

        // 2. r2 = [r >= 4] = r1 & !x[top-2] & !x[top-3] & (LA_drot != 2) & (LA_drot != 3)
        mc_xor_hybrid(b, &[(r1, false), (x[w_x - 3], true), (x[w_x - 4], true)], r2, &[], &st.dy);
        if env <= 34 {
            let mut lits = Vec::with_capacity(9);
            lits.extend_from_slice(&eq_la_lits(2));
            lits.push((r1, false));
            lits.push((x[w_x - 3], true));
            lits.push((x[w_x - 4], true));
            mc_xor_hybrid(b, &lits, r2, &[], &st.dy);
        }
        if env <= 35 {
            let mut lits = Vec::with_capacity(9);
            lits.extend_from_slice(&eq_la_lits(3));
            lits.push((r1, false));
            lits.push((x[w_x - 3], true));
            lits.push((x[w_x - 4], true));
            mc_xor_hybrid(b, &lits, r2, &[], &st.dy);
        }
        // Now r1 = [r in {2, 3}], r2 = [r >= 4] (mutually exclusive!).
        b.cx(r2, r1);

        // 3. Apply 4*r2 + 2*r1 shifts via exact 3-stage reflection (`3*floor(n/2)` CSWAPs vs `2*n`,
        //    `-125` CSWAPs/slot!) & length decrements (`b.live = 785 Q`, 0 clean ancillas!).
        {
            let nn = x.len() as isize;
            // Mutually exclusive (r2, r1) ∈ {(0,0),(0,1),(1,0)}:
            // Stage A: ctrl = r1 ^ r2, axis = 0; Stage B: ctrl = r1, axis = -2; Stage C: ctrl = r2, axis = -4!
            b.cx(r2, r1);
            for i in 0..nn {
                let j = (-i).rem_euclid(nn);
                if i < j {
                    b.cswap(r1, x[(nn - 1 - i) as usize], x[(nn - 1 - j) as usize]);
                }
            }
            b.cx(r2, r1);
            for i in 0..nn {
                let j = (-2 - i).rem_euclid(nn);
                if i < j {
                    b.cswap(r1, x[(nn - 1 - i) as usize], x[(nn - 1 - j) as usize]);
                }
            }
            for i in 0..nn {
                let j = (-4 - i).rem_euclid(nn);
                if i < j {
                    b.cswap(r2, x[(nn - 1 - i) as usize], x[(nn - 1 - j) as usize]);
                }
            }
        }
        dec_dirty(b, r2, &st.la_delta[2..6], &st.dy);
        dec_dirty(b, r1, &st.la_delta[1..6], &st.dy);
        dec_dirty(b, r2, &st.diff[2..6], &st.dy);
        dec_dirty(b, r1, &st.diff[1..6], &st.dy);

        // 4. XOR !a1 into (r1, r2) so r1 = code[1], r2 = code[2], r2 & r1 === !a1; erase & free `a1` (`784 Q`)!
        b.x(a1);
        b.cx(a1, r1);
        b.cx(a1, r2);
        b.ccx(r2, r1, a1);
        b.free(a1);

        // 5. Alloc `r0` (`785 Q` EXACT!), compute `r0 = (!x[top]) & !(true LA_cur == 0)`,
        //    apply 1-bit shift + dec, then XOR `!a1 = r2 & r1` into `r0` -> `code[0]`!
        //    CRITICAL ALIAS GUARD (`env in 33..=36`, caught by t10y): after Step 3 decrements `la_delta`
        //    by `sh24 = 4*r2_orig + 2*r1_orig`, in-envelope `LA_drot == 64 + sh24 <= env + 31` aliases
        //    `LA_cur == 0 (mod 64)` iff `sh24 <= env - 33`:
        //      - `env <= 32`: `64 + sh24 >= 64 > env + 31` -> 0 alias; un-gated `eq_la_lits(0)` handles DONE & `sh24 in {2,4}`.
        //      - `env in 33..=34`: `sh24 == 0` (`LA_drot == 64`) aliases; true `LA_cur == 0` requires `LA_drot >= 1`
        //        so `sh24 in {2, 4}` <=> `(r1 ^ r2) == 1` (also excludes STALL `r1=r2=1`).
        //      - `env in 35..=36`: `sh24 in {0, 2}` (`LA_drot in {64, 66}`) alias; true `LA_cur == 0` requires `LA_drot >= 3`
        //        so `sh24 == 4` <=> `r2 == 1 && r1 == 0` (also excludes STALL `r1=r2=1`).
        let r0 = b.alloc();
        b.x(x[w_x - 1]);
        b.cx(x[w_x - 1], r0);
        if env <= 32 {
            let mut lits = Vec::with_capacity(7);
            lits.extend_from_slice(&eq_la_lits(0));
            lits.push((x[w_x - 1], false));
            mc_xor_hybrid(b, &lits, r0, &[], &st.dy);
        } else if env <= 34 {
            b.cx(r2, r1);
            let mut lits = Vec::with_capacity(8);
            lits.extend_from_slice(&eq_la_lits(0));
            lits.push((x[w_x - 1], false));
            lits.push((r1, false));
            mc_xor_hybrid(b, &lits, r0, &[], &st.dy);
            b.cx(r2, r1);
        } else if env <= 36 {
            let mut lits = Vec::with_capacity(9);
            lits.extend_from_slice(&eq_la_lits(0));
            lits.push((x[w_x - 1], false));
            lits.push((r2, false));
            lits.push((r1, true));
            mc_xor_hybrid(b, &lits, r0, &[], &st.dy);
        }
        b.x(x[w_x - 1]);

        crot_up(b, r0, x, 1);
        dec_dirty(b, r0, &st.la_delta, &st.dy);
        dec_dirty(b, r0, &st.diff, &st.dy);
        b.ccx(r2, r1, r0);

        let bits = b.fresh_bits(3);
        b.hmr_to(r0, bits[0]);
        b.hmr_to(r1, bits[1]);
        b.hmr_to(r2, bits[2]);
        b.free(r0);
        b.free(r1);
        b.free(r2);
        shift_env_6(b, &st.la_delta, d_env, false);
        return [bits[0], bits[1], bits[2]];
    }
    let r = b.alloc_n(3); // 786 Q live (`cap = 787` => room = 1 Q!)

    let room_after_r = st.cap.saturating_sub(b.live) as usize;
    if env > 36 && room_after_r >= 4 {
        debug_assert!(!has_z0);
        let p = b.alloc_n(4);
        b.x(x[w_x - 1]);
        b.cx(x[w_x - 1], r[0]);
        b.x(x[w_x - 1]);

        b.x(x[w_x - 2]);
        b.and_c(r[0], a1, p[0]);
        b.and_c(p[0], x[w_x - 2], p[1]);
        b.x(x[w_x - 2]);

        b.x(x[w_x - 3]);
        b.and_c(p[1], x[w_x - 3], p[2]);
        b.x(x[w_x - 3]);

        b.x(x[w_x - 4]);
        b.and_c(p[2], x[w_x - 4], p[3]);
        b.x(x[w_x - 4]);

        b.x(x[w_x - 5]);
        b.ccx(p[3], x[w_x - 5], r[0]);
        b.x(x[w_x - 5]);

        b.cx(p[3], r[2]);
        b.cx(p[3], r[1]);
        b.cx(p[3], r[0]);
        b.cx(p[2], r[0]);
        b.cx(p[1], r[1]);
        b.cx(p[1], r[0]);

        b.x(x[w_x - 4]); b.and_u(p[2], x[w_x - 4], p[3]); b.x(x[w_x - 4]);
        b.x(x[w_x - 3]); b.and_u(p[1], x[w_x - 3], p[2]); b.x(x[w_x - 3]);
        b.x(x[w_x - 2]); b.and_u(p[0], x[w_x - 2], p[1]); b.x(x[w_x - 2]);
        b.x(x[w_x - 1]); b.and_u(x[w_x - 1], a1, p[0]); b.x(x[w_x - 1]);
        b.free_n(&p);
    } else if room_after_r >= 2 {
        let z = b.alloc();
        let t0 = b.alloc();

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

        if env <= 33 {
            toggle_eq_la(b, &st.la_delta, env, 1, t0, &[z], &st.dy);
            mc_xor_hybrid(b, &[(r[0], false), (a1, false), (x[w_x - 2], true), (t0, true)], r[1], &[z], &st.dy);
            toggle_eq_la(b, &st.la_delta, env, 1, t0, &[z], &st.dy);
        } else {
            b.x(x[w_x - 2]);
            b.and_c(r[0], a1, t0);
            b.ccx(t0, x[w_x - 2], r[1]);
            b.and_u(r[0], a1, t0);
            b.x(x[w_x - 2]);
        }
        b.cx(r[1], r[0]);

        if env <= 34 {
            toggle_eq_la(b, &st.la_delta, env, 2, t0, &[z], &st.dy);
            mc_xor_hybrid(b, &[(r[1], false), (x[w_x - 3], true), (t0, true)], z, &[], &st.dy);
            toggle_eq_la(b, &st.la_delta, env, 2, t0, &[], &st.dy);
        } else {
            b.x(x[w_x - 3]);
            b.and_c(r[1], x[w_x - 3], z);
            b.x(x[w_x - 3]);
        }
        b.cx(z, r[0]);
        b.and_u(r[0], r[1], z);

        if env <= 35 {
            toggle_eq_la(b, &st.la_delta, env, 3, t0, &[z], &st.dy);
            mc_xor_hybrid(b, &[(r[0], false), (r[1], false), (x[w_x - 4], true), (t0, true)], r[2], &[z], &st.dy);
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

        if env <= 36 {
            toggle_eq_la(b, &st.la_delta, env, 4, t0, &[z], &st.dy);
            mc_xor_hybrid(b, &[(r[2], false), (x[w_x - 5], true), (t0, true)], r[0], &[z], &st.dy);
            toggle_eq_la(b, &st.la_delta, env, 4, t0, &[z], &st.dy);
        } else {
            b.x(x[w_x - 5]);
            b.ccx(r[2], x[w_x - 5], r[0]);
            b.x(x[w_x - 5]);
        }

        b.free_n(&[t0, z]);
    } else if room_after_r >= 1 {
        // 1-ancilla `787 Q` path (`t0` ONLY -> `786 + 1 = 787 Q` EXACT for ALL 267 slots!)
        let t0 = b.alloc();

        // Step k = 0: r[0] ^= (!has_z0 || LA_drot != 0) & (!x[w_x - 1])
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

        // Step k = 1: r[1] ^= r[0] & a1 & (!x[w_x - 2]) & (env > 33 || LA_drot != 1); r[0] ^= r[1]
        if env <= 33 {
            toggle_eq_la(b, &st.la_delta, env, 1, t0, &[], &st.dy);
            mc_xor_hybrid(b, &[(r[0], false), (a1, false), (x[w_x - 2], true), (t0, true)], r[1], &[], &st.dy);
            toggle_eq_la(b, &st.la_delta, env, 1, t0, &[], &st.dy);
        } else {
            b.x(x[w_x - 2]);
            b.and_c(r[0], a1, t0);
            b.ccx(t0, x[w_x - 2], r[1]);
            b.and_u(r[0], a1, t0);
            b.x(x[w_x - 2]);
        }
        b.cx(r[1], r[0]);

        // Step k = 2: r[0] ^= r[1] & (!x[w_x - 3]) & (env > 34 || LA_drot != 2) (r[1]=1 => r[0]=0!)
        if env <= 34 {
            toggle_eq_la(b, &st.la_delta, env, 2, t0, &[], &st.dy);
            mc_xor_hybrid(b, &[(r[1], false), (x[w_x - 3], true), (t0, true)], r[0], &[], &st.dy);
            toggle_eq_la(b, &st.la_delta, env, 2, t0, &[], &st.dy);
        } else {
            b.x(x[w_x - 3]);
            b.ccx(r[1], x[w_x - 3], r[0]);
            b.x(x[w_x - 3]);
        }

        // Step k = 3: r[2] ^= r[0] & r[1] & (!x[w_x - 4]) & (env > 35 || LA_drot != 3); r[1]^=r[2]; r[0]^=r[2]
        if env <= 35 {
            toggle_eq_la(b, &st.la_delta, env, 3, t0, &[], &st.dy);
            mc_xor_hybrid(b, &[(r[0], false), (r[1], false), (x[w_x - 4], true), (t0, true)], r[2], &[], &st.dy);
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

        // Step k = 4: r[0] ^= r[2] & (!x[w_x - 5]) & (env > 36 || LA_drot != 4)
        if env <= 36 {
            toggle_eq_la(b, &st.la_delta, env, 4, t0, &[], &st.dy);
            mc_xor_hybrid(b, &[(r[2], false), (x[w_x - 5], true), (t0, true)], r[0], &[], &st.dy);
            toggle_eq_la(b, &st.la_delta, env, 4, t0, &[], &st.dy);
        } else {
            b.x(x[w_x - 5]);
            b.ccx(r[2], x[w_x - 5], r[0]);
            b.x(x[w_x - 5]);
        }

        b.free(t0);
    } else {
        // 0-ancilla `786 Q` path (`782 + a1 + r[0..3] = 786 Q` EXACT, using `(!eq_k) & P = P ^ (eq_k & P)`!)
        let eq_la_lits = |k_val: usize| -> [(QubitId, bool); 6] {
            let key = (k_val as isize - env as isize).rem_euclid(64) as usize;
            [
                (st.la_delta[0], (key & 1) == 0),
                (st.la_delta[1], ((key >> 1) & 1) == 0),
                (st.la_delta[2], ((key >> 2) & 1) == 0),
                (st.la_delta[3], ((key >> 3) & 1) == 0),
                (st.la_delta[4], ((key >> 4) & 1) == 0),
                (st.la_delta[5], ((key >> 5) & 1) == 0),
            ]
        };
        // k = 0: r[0] ^= (!has_z0 || LA_drot != 0) & (!x[w_x - 1])
        b.x(x[w_x - 1]);
        b.cx(x[w_x - 1], r[0]);
        if has_z0 {
            let mut lits = Vec::with_capacity(7);
            lits.extend_from_slice(&eq_la_lits(0));
            lits.push((x[w_x - 1], false));
            mc_xor_hybrid(b, &lits, r[0], &[], &st.dy);
        }
        b.x(x[w_x - 1]);

        // k = 1: r[1] ^= r[0] & a1 & (!x[w_x - 2]) & (env > 33 || LA_drot != 1); r[0] ^= r[1]
        mc_xor_hybrid(b, &[(r[0], false), (a1, false), (x[w_x - 2], true)], r[1], &[], &st.dy);
        if env <= 33 {
            let mut lits = Vec::with_capacity(9);
            lits.extend_from_slice(&eq_la_lits(1));
            lits.push((r[0], false));
            lits.push((a1, false));
            lits.push((x[w_x - 2], true));
            mc_xor_hybrid(b, &lits, r[1], &[], &st.dy);
        }
        b.cx(r[1], r[0]);

        // k = 2: r[0] ^= r[1] & (!x[w_x - 3]) & (env > 34 || LA_drot != 2)
        b.x(x[w_x - 3]);
        b.ccx(r[1], x[w_x - 3], r[0]);
        if env <= 34 {
            let mut lits = Vec::with_capacity(8);
            lits.extend_from_slice(&eq_la_lits(2));
            lits.push((r[1], false));
            lits.push((x[w_x - 3], false));
            mc_xor_hybrid(b, &lits, r[0], &[], &st.dy);
        }
        b.x(x[w_x - 3]);

        // k = 3: r[2] ^= r[0] & r[1] & (!x[w_x - 4]) & (env > 35 || LA_drot != 3); r[1]^=r[2]; r[0]^=r[2]
        mc_xor_hybrid(b, &[(r[0], false), (r[1], false), (x[w_x - 4], true)], r[2], &[], &st.dy);
        if env <= 35 {
            let mut lits = Vec::with_capacity(9);
            lits.extend_from_slice(&eq_la_lits(3));
            lits.push((r[0], false));
            lits.push((r[1], false));
            lits.push((x[w_x - 4], true));
            mc_xor_hybrid(b, &lits, r[2], &[], &st.dy);
        }
        b.cx(r[2], r[1]);
        b.cx(r[2], r[0]);

        // k = 4: r[0] ^= r[2] & (!x[w_x - 5]) & (env > 36 || LA_drot != 4)
        b.x(x[w_x - 5]);
        b.ccx(r[2], x[w_x - 5], r[0]);
        if env <= 36 {
            let mut lits = Vec::with_capacity(8);
            lits.extend_from_slice(&eq_la_lits(4));
            lits.push((r[2], false));
            lits.push((x[w_x - 5], false));
            mc_xor_hybrid(b, &lits, r[0], &[], &st.dy);
        }
        b.x(x[w_x - 5]);
    }

    rotate_three(b, &st.x_core, &r, false);
    let ru_room = st.cap.saturating_sub(b.live) as usize;
    renorm_update_6_capped(b, &st.la_delta, &st.diff, &r, 0, false, ru_room, &st.dy);

    b.x(a1);
    for &rq in &r {
        b.cx(a1, rq);
    }
    b.x(a1);

    b.x(a1);
    b.ccx(r[2], r[1], a1);
    b.free(a1);

    let bits = b.fresh_bits(3);
    for i in 0..3 {
        b.hmr_to(r[i], bits[i]);
    }
    b.free_n(&r);
    // Now `b.live == 782` -> `shift_env_6` uses <= 3 ancillas (`785 Q <= 787 Q`)!
    shift_env_6(b, &st.la_delta, d_env, false);
    [bits[0], bits[1], bits[2]]
}

/// Cap- and delta-aware Round 2 + Round 3 `z0`-free Uncompressed Forward Slot (`Peak <= 787 Q` exact!)
/// with `W2 FusedSwapDcmp`, `W5a-fwd`, `W5c-fwd`, `L3`, `L4 toggle_lb_delta(pool=4/3)`, `SeamMode::Clean0`,
/// and `t10p` 4x1Q adapters.
pub fn fwd_slot_uncompressed_capped_ex(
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
    let z2_mode = st.cap <= 783 && tmp.len() + 2 == delta;
    let z1_mode = !z2_mode && st.cap <= 784 && tmp.len() + 1 == delta;
    let base_b: u64 = if z2_mode {
        780
    } else if z1_mode {
        781
    } else {
        782
    };
    if z2_mode {
        assert_eq!(tmp.len(), delta - 2);
    } else if z1_mode {
        assert_eq!(tmp.len(), delta - 1);
    } else {
        assert_eq!(tmp.len(), delta);
    }
    let expected_entry = if carried_d.is_some() { base_b + 1 } else { base_b };
    assert_eq!(
        b.live, expected_entry,
        "fwd_slot_uncompressed_capped_ex slot {s}: live {} != {expected_entry}",
        b.live
    );
    let env = T1A5_ENV_267[s];
    let env_next = if s + 1 < NSLOTS { T1A5_ENV_267[s + 1] } else { 0 };
    let d_env = env - env_next;
    let early = s < SW_SLOT;
    let has_z0 = s >= FIRST_Z0_SLOT;
    let (val_spec, cof_spec) = slot_ladder_specs_at_cap_delta(s, st.cap, delta);
    let seam_mode = if st.cap <= 787 {
        SeamMode::Clean0
    } else if (2..=4).contains(&delta) || (8..=12).contains(&delta) {
        SeamMode::Clean4
    } else {
        SeamMode::Clean0
    };
    let slot_t0 = b.tof;

    // 1 + 2 + 3. `f.z0` + `f.a1` + `f.dcmp`!
    // At `cap <= 785`, commute `f.dcmp` BEFORE `f.z0 + f.a1` (`b.live = 782 -> d(783) -> f(784)+c0(785) = 785 Q`
    // EXACT, `0` extra T!) using `gate = st.x_core[w_x - 1]` (exact on `DONE` too since `LB == 1 => c0 === 0`!).
    let lb_live = val_spec.lo < S03_WC_DCMP;
    let (a1, d, lb_already_loaded_for_val) = if st.cap <= 785 && carried_d.is_none() {
        let d = prof.record(b, SEC_DCMP, |b| {
            let d = b.alloc(); // 783 Q
            if !lb_live {
                plain_top_compare(
                    b,
                    &st.x_core[w_x - 1 - WC_CMP..w_x - 1],
                    &st.y_core[w_x - 1 - WC_CMP..w_x - 1],
                    d,
                    Some((st.x_core[w_x - 1], false)),
                    st.cap,
                );
            } else {
                let p_lb = (st.cap.saturating_sub(b.live) as usize).min(5); // 2 at 785 Q!
                toggle_lb_delta(b, &st.la_delta, &st.diff, true, p_lb);
                masked_top_compare_6(
                    b,
                    &st.x_core,
                    &st.y_core,
                    &st.la_delta,
                    env,
                    val_spec.lo,
                    st.x_core[w_x - 1],
                    d,
                    &st.dy,
                    st.cap,
                );
                if has_z0 {
                    // Restore `LA_delta` so `f.z0` can test `LA == 0`!
                    toggle_lb_delta(b, &st.la_delta, &st.diff, false, p_lb);
                }
            }
            d
        });
        assert_eq!(b.live, base_b + 1);
        let a1 = if has_z0 {
            let z0q = prof.record(b, SEC_Z0, |b| {
                let z0q = b.alloc(); // 784 Q
                z0_test_6(b, &st.la_delta, env, z0q, &st.dy, false);
                dec_dirty(b, z0q, &st.y_core[DONE_CNT_LO..DONE_CNT_LO + 6], &st.dy);
                z0q
            });
            prof.record(b, SEC_A1, |b| {
                let a1 = b.alloc(); // 785 Q exact!
                b.x(z0q);
                b.ccx(z0q, st.x_core[w_x - 1], a1);
                b.x(z0q);
                z0_test_6(b, &st.la_delta, env, z0q, &st.dy, false);
                b.free(z0q); // back to 784 Q (`d + a1`)!
                a1
            })
        } else {
            prof.record(b, SEC_A1, |b| {
                let a1 = b.alloc(); // 784 Q (`d + a1`)
                b.cx(st.x_core[w_x - 1], a1);
                a1
            })
        };
        (a1, d, lb_live && !has_z0)
    } else {
        let a1 = if has_z0 {
            debug_assert!(carried_d.is_none());
            let z0q = prof.record(b, SEC_Z0, |b| {
                let z0q = b.alloc(); // 783 Q
                let z0_clean_ok = st.cap.saturating_sub(b.live) >= 4;
                z0_test_6(b, &st.la_delta, env, z0q, &st.dy, z0_clean_ok); // +4 Q @ >=787, +0 Q dirty @ <=786!
                if st.cap.saturating_sub(b.live) >= 5 {
                    let anc = b.alloc_n(5);
                    dec(b, z0q, &st.y_core[DONE_CNT_LO..DONE_CNT_LO + 6], &anc);
                    b.free_n(&anc);
                } else {
                    dec_dirty(b, z0q, &st.y_core[DONE_CNT_LO..DONE_CNT_LO + 6], &st.dy);
                }
                z0q
            });
            prof.record(b, SEC_A1, |b| {
                let a1 = b.alloc(); // 784 Q
                b.x(z0q);
                b.ccx(z0q, st.x_core[w_x - 1], a1);
                b.x(z0q);
                let clean_ok = st.cap.saturating_sub(b.live) >= 4;
                z0_test_6(b, &st.la_delta, env, z0q, &st.dy, clean_ok);
                b.free(z0q); // back to 783 Q!
                a1
            })
        } else {
            prof.record(b, SEC_A1, |b| {
                let a1 = b.alloc(); // 783 Q (or 784 Q if carried_d)
                b.cx(st.x_core[w_x - 1], a1);
                a1
            })
        };
        let d = if let Some(d_in) = carried_d {
            debug_assert!(!lb_live);
            d_in
        } else {
            prof.record(b, SEC_DCMP, |b| {
                let d = b.alloc(); // 784 Q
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
                    let p_lb = (st.cap.saturating_sub(b.live) as usize).min(5); // 3 at 787 Q (784 + 3 = 787!)
                    toggle_lb_delta(b, &st.la_delta, &st.diff, true, p_lb);
                    masked_top_compare_6(
                        b,
                        &st.x_core,
                        &st.y_core,
                        &st.la_delta,
                        env,
                        val_spec.lo,
                        a1,
                        d,
                        &st.dy,
                        st.cap,
                    );
                }
                d
            })
        };
        (a1, d, lb_live)
    };
    assert_eq!(b.live, base_b + 2);

    // 4. `f.drot` (`b.live = base_b+2 -> base_b+1`; W5a-fwd only decrements `st.diff` when `lb_already_loaded_for_val`!):
    let bit_d = prof.record(b, SEC_DROT, |b| {
        crot_up(b, d, &st.x_core, 1);
        if lb_already_loaded_for_val {
            if st.cap.saturating_sub(b.live) >= 5 {
                let anc = b.alloc_n(5);
                dec(b, d, &st.diff, &anc);
                b.free_n(&anc);
            } else {
                dec_dirty(b, d, &st.diff, &st.dy);
            }
        } else {
            let drot_anc = (st.cap.saturating_sub(b.live) as usize).min(5); // 3 at 787 Q, 1 at 785/784 Q
            drot_update_6(b, d, &st.la_delta, &st.diff, false, drot_anc, &st.dy);
        }
        let bd = b.fresh_bits(1)[0];
        b.hmr_to(d, bd);
        b.free(d);
        bd
    });
    assert_eq!(b.live, base_b + 1);

    // 5. `f.value` (`b.live = base_b+1`, `c_seam` in Early, coherent CDKM at `cap <= 785`, `Z1_sym` at `cap <= 784`!):
    let val_recs = if early {
        debug_assert!(!lb_already_loaded_for_val);
        let cs = prof.record(b, SEC_SEAM, |b| {
            if z2_mode {
                let tmp0 = b.alloc(); // 782 Q
                let tmp1 = b.alloc(); // 783 Q exact!
                super::z2_sym::with_z2_sym_around_seam(
                    b,
                    true,
                    env,
                    delta,
                    &st.x_core,
                    &st.y_core,
                    &st.la_delta,
                    &st.diff,
                    st.par,
                    tmp0,
                    tmp1,
                    st.ext[0],
                    st.ext[1],
                    &st.dy,
                    a1,
                    false,
                    true,
                    false,
                    true,
                    Some(a1),
                    |b| {
                        let mut full_tmp = Vec::with_capacity(delta);
                        full_tmp.push(tmp0);
                        full_tmp.push(tmp1);
                        full_tmp.extend_from_slice(tmp);
                        let sw = SeamWires {
                            core: &st.x_core,
                            tmp: &full_tmp,
                            ext: &st.ext,
                            len_delta: &st.la_delta,
                            sh: &st.diff[..5],
                            a1,
                            c_seam: st.diff[5],
                            dirty: &st.dy,
                            env,
                        };
                        layout3_seam_apply(b, &sw, SeamCaller::EarlyFwdValue, SeamMode::Clean0);
                    },
                );
                b.free(tmp1); // 782 Q
                b.free(tmp0); // 781 Q
                let cs = b.alloc(); // 782 Q (base_b + a1 + cs), la_delta == LB_delta!
                super::z2_sym::extract_c_seam_from_diff5(b, a1, st.diff[5], cs);
                cs
            } else if z1_mode {
                let tmp0 = b.alloc(); // 783 Q
                let cs = super::z1_sym::with_z1_sym_around_seam(
                    b,
                    true,
                    env,
                    delta,
                    &st.x_core,
                    &st.y_core,
                    &st.la_delta,
                    &st.diff,
                    st.par,
                    tmp0,
                    st.ext[0],
                    &st.dy,
                    a1,
                    false,
                    true,
                    false,
                    true,
                    |b| {
                        let cs = b.alloc(); // 784 Q exact!
                        let mut full_tmp = Vec::with_capacity(delta);
                        full_tmp.push(tmp0);
                        full_tmp.extend_from_slice(tmp);
                        let sw = SeamWires {
                            core: &st.x_core,
                            tmp: &full_tmp,
                            ext: &st.ext,
                            len_delta: &st.la_delta,
                            sh: &st.diff[..5],
                            a1,
                            c_seam: cs,
                            dirty: &st.dy,
                            env,
                        };
                        layout3_seam_apply(b, &sw, SeamCaller::EarlyFwdValue, SeamMode::Clean0);
                        cs
                    },
                );
                b.free(tmp0); // 783 Q (base_b + a1 + cs), la_delta == LB_delta!
                cs
            } else {
                let p_lb = (st.cap.saturating_sub(b.live) as usize).min(5);
                toggle_lb_delta(b, &st.la_delta, &st.diff, true, p_lb);
                let cs = b.alloc(); // 784 Q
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
                layout3_seam_apply(b, &sw, SeamCaller::EarlyFwdValue, seam_mode);
                cs
            }
        });
        prof.record(b, SEC_VALUE, |b| {
            let vr = if st.cap <= 785 {
                fwd_value_ladder_cdkm_785(
                    b, &st.x_core, &st.y_core, &st.la_delta, a1, Some(cs), &st.dy, &val_spec,
                )
            } else {
                fwd_value_ladder_on_lb_ex(
                    b, &st.x_core, &st.y_core, &st.la_delta, a1, Some(cs), &st.dy, &val_spec, st.cap >= 787,
                )
            };
            let p_lb = (st.cap.saturating_sub(b.live) as usize).min(5);
            toggle_lb_delta(b, &st.la_delta, &st.diff, false, p_lb);
            vr
        })
    } else {
        prof.record(b, SEC_VALUE, |b| {
            let p_lb = (st.cap.saturating_sub(b.live) as usize).min(5);
            if !lb_already_loaded_for_val {
                toggle_lb_delta(b, &st.la_delta, &st.diff, true, p_lb);
            }
            let vr = if st.cap <= 785 {
                fwd_value_ladder_cdkm_785(
                    b, &st.x_core, &st.y_core, &st.la_delta, a1, None, &st.dy, &val_spec,
                )
            } else {
                fwd_value_ladder_on_lb_ex(
                    b, &st.x_core, &st.y_core, &st.la_delta, a1, None, &st.dy, &val_spec, st.cap >= 787,
                )
            };
            toggle_lb_delta(b, &st.la_delta, &st.diff, false, p_lb);
            vr
        })
    };
    assert_eq!(b.live, base_b + 1);

    // 6. `f.cof` (`b.live = base_b+1`, `c_seam` in Late, coherent CDKM at `cap <= 785`, `Z1_sym` at `cap <= 784`!):
    let cof_recs = {
        let c_seam = if !early {
            let cs = prof.record(b, SEC_SEAM, |b| {
                if z2_mode {
                    let tmp0 = b.alloc(); // 782 Q
                    let tmp1 = b.alloc(); // 783 Q exact!
                    super::z2_sym::with_z2_sym_around_seam(
                        b,
                        false,
                        env,
                        delta,
                        &st.x_core,
                        &st.y_core,
                        &st.la_delta,
                        &st.diff,
                        st.par,
                        tmp0,
                        tmp1,
                        st.ext[0],
                        st.ext[1],
                        &st.dy,
                        a1,
                        true,
                        false,
                        false,
                        false,
                        Some(a1),
                        |b| {
                            let mut full_tmp = Vec::with_capacity(delta);
                            full_tmp.push(tmp0);
                            full_tmp.push(tmp1);
                            full_tmp.extend_from_slice(tmp);
                            let sw = SeamWires {
                                core: &st.y_core,
                                tmp: &full_tmp,
                                ext: &st.ext,
                                len_delta: &st.la_delta,
                                sh: &st.diff[..5],
                                a1,
                                c_seam: st.diff[5],
                                dirty: &st.dy,
                                env,
                            };
                            layout3_seam_apply(b, &sw, SeamCaller::LateFwdCof, SeamMode::Clean0);
                        },
                    );
                    b.free(tmp1); // 782 Q
                    b.free(tmp0); // 781 Q
                    let cs = b.alloc(); // 782 Q (base_b + a1 + cs), la_delta == LA_delta!
                    super::z2_sym::extract_c_seam_from_diff5(b, a1, st.diff[5], cs);
                    cs
                } else if z1_mode {
                    let tmp0 = b.alloc(); // 783 Q
                    let cs = super::z1_sym::with_z1_sym_around_seam(
                        b,
                        false,
                        env,
                        delta,
                        &st.x_core,
                        &st.y_core,
                        &st.la_delta,
                        &st.diff,
                        st.par,
                        tmp0,
                        st.ext[0],
                        &st.dy,
                        a1,
                        true,
                        false,
                        false,
                        false,
                        |b| {
                            let cs = b.alloc(); // 784 Q exact!
                            let mut full_tmp = Vec::with_capacity(delta);
                            full_tmp.push(tmp0);
                            full_tmp.extend_from_slice(tmp);
                            let sw = SeamWires {
                                core: &st.y_core,
                                tmp: &full_tmp,
                                ext: &st.ext,
                                len_delta: &st.la_delta,
                                sh: &st.diff[..5],
                                a1,
                                c_seam: cs,
                                dirty: &st.dy,
                                env,
                            };
                            layout3_seam_apply(b, &sw, SeamCaller::LateFwdCof, SeamMode::Clean0);
                            cs
                        },
                    );
                    b.free(tmp0); // 783 Q (base_b + a1 + cs), la_delta == LA_delta!
                    cs
                } else {
                    let cs = b.alloc(); // 784 Q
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
                    layout3_seam_apply(b, &sw, SeamCaller::LateFwdCof, seam_mode);
                    cs
                }
            });
            Some(cs)
        } else {
            None
        };
        prof.record(b, SEC_COF, |b| {
            if st.cap <= 785 {
                fwd_cof_ladder_cdkm_785(
                    b, &st.x_core, &st.y_core, &st.la_delta, a1, c_seam, &st.dy, &cof_spec,
                )
            } else {
                fwd_cof_ladder_ex(
                    b, &st.x_core, &st.y_core, &st.la_delta, a1, c_seam, &st.dy, &cof_spec, st.cap >= 787,
                )
            }
        })
    };
    assert_eq!(b.live, base_b + 1);

    // 7. `f.renorm` (`b.live = base_b+1 -> base_b`, split path fits `785/784 Q` exact!):
    let code_bits = prof.record(b, SEC_RENORM, |b| {
        f_renorm_and_ghost_z0free(b, st, has_z0, a1, env, d_env)
    });
    assert_eq!(b.live, base_b);

    // 8. `f.swap` with optional W2 `d_next` carry-out (fits `784..790 Q` exact!):
    let (sw_bit, next_d) = prof.record(b, SEC_SWAP, |b| {
        f_swap_uncompressed_fused(b, st, tmp, env_next, emit_d_next)
    });

    let expected_exit = if emit_d_next { base_b + 1 } else { base_b };
    assert_eq!(
        b.live, expected_exit,
        "fwd_slot_uncompressed_capped_ex slot {s}: live {} != {expected_exit}",
        b.live
    );
    assert!(
        b.peak <= st.cap,
        "fwd_slot_uncompressed_capped_ex slot {s}: peak {} > cap {}!",
        b.peak,
        st.cap
    );

    prof.slot_op_end.push(b.ops.len());
    prof.slot_static_tof.push(b.tof - slot_t0);
    prof.slot_peak_q.push(b.peak);
    prof.total_peak_q = prof.total_peak_q.max(b.peak);

    (SlotReceipts { cof: cof_recs, val: val_recs, bit_d, sw_bit, code_bits }, next_d)
}

/// Complete **Round 2 + Round 3 Hybrid Partial-Merge (`Δ_e -> Δ_p > 0` at `s = HYBRID_SPLIT_SLOT`)**
/// 267-slot Forward Half-Walk (`787 Q` `Δ_e = 12, Δ_p = 4`, `S03` `HYBRID_SPLIT_SLOT = 36`, `W2` w/ Trap #2
/// `s = 127` break before `SW_SLOT = 128`, `W5a/c`, `L3`, `L4`, `Peak == 787 Q` exact!).
pub fn fwd_half_walk_hybrid_partial(
    b: &mut B,
    st: &mut FwdHalfWalkState,
    delta_e: usize,
    delta_p: usize,
) -> (Vec<SlotReceipts>, FwdWalkProfile) {
    assert!(delta_e > delta_p && delta_p >= 2 && delta_e <= 16);
    let walk_live_e = (783 - delta_e) as u64;
    let walk_live_p = (783 - delta_p) as u64;
    assert_eq!(b.live, walk_live_e, "fwd_half_walk_hybrid_partial entry live {} != {walk_live_e}", b.live);
    assert_eq!(st.ext.len(), delta_e);
    let pp = secp_p();
    let z2_mode = st.cap <= 783;
    let z1_mode = !z2_mode && st.cap <= 784;
    let base_b: u64 = if z2_mode {
        780
    } else if z1_mode {
        781
    } else {
        782
    };

    // 1. Entry (`s = 0`): free `c_which === 0`, alloc `tmp`:
    //    - `>= 785 Q`: `tmp[0..delta_e] = p[0..delta_e]` (`0 T`, `782 Q`).
    //    - `== 784 Q` (`Z1_sym` `Base_B = 781`): alloc ONLY `tmp[1..delta_e]` (`0 T`, `781 Q`).
    //    - `<= 783 Q` (`Z2_sym` `Base_B = 780`): at `s = 0` (`A=p, t_A=0, t_B=1`), `sw_bit === 0` &
    //      `tmp[0..2] === p[0..2] = 0b11` erased directly to `|00>`, so alloc ONLY `tmp[2..delta_e]` (`0 T`, `780 Q`)!
    b.free(st.c_which);
    let tmp_e = if z2_mode {
        let t_z2 = b.alloc_n(delta_e - 2);
        for j in 2..delta_e {
            if pp.bit(j) {
                b.x(t_z2[j - 2]);
            }
        }
        t_z2
    } else if z1_mode {
        let t_hi = b.alloc_n(delta_e - 1);
        for j in 1..delta_e {
            if pp.bit(j) {
                b.x(t_hi[j - 1]);
            }
        }
        t_hi
    } else {
        let t_all = b.alloc_n(delta_e);
        for j in 0..delta_e {
            if pp.bit(j) {
                b.x(t_all[j]);
            }
        }
        t_all
    };
    assert_eq!(b.live, base_b);

    let mut receipts = Vec::with_capacity(NSLOTS);
    let mut prof = FwdWalkProfile::default();

    // 2. Early `Δ_e` slots `s = 0..HYBRID_SPLIT_SLOT` (W2 fuses `0..34 -> 1..35`, breaks before merge!):
    let mut carried_d: Option<QubitId> = None;
    for s in 0..HYBRID_SPLIT_SLOT {
        let emit_d_next = s + 1 < HYBRID_SPLIT_SLOT;
        let (rec, next_d) = fwd_slot_uncompressed_capped_ex(b, st, &tmp_e, s, carried_d, emit_d_next, &mut prof);
        receipts.push(rec);
        carried_d = next_d;
    }
    assert!(carried_d.is_none());

    // 3. `s = HYBRID_SPLIT_SLOT - 1 -> HYBRID_SPLIT_SLOT` (`env = 217`) Partial Merge `Δ_e -> Δ_p`!
    //    In `z1_mode`, `tmp_e` holds `tmp[1..delta_e]`, so splitting at `delta_p - 1` yields
    //    `tmp_lo = tmp[1..delta_p]` and `tmp_hi = tmp[delta_p..delta_e]` (0 `Z1_sym` calls!).
    let split_idx = if z2_mode {
        delta_p - 2
    } else if z1_mode {
        delta_p - 1
    } else {
        delta_p
    };
    let (tmp_lo, tmp_hi) = tmp_e.split_at(split_idx);
    let tmp_p: Vec<QubitId> = tmp_lo.to_vec();
    prof.record(b, SEC_SW128, |b| {
        let env_split = T1A5_ENV_267[HYBRID_SPLIT_SLOT]; // 217 under S03
        let x_mid = merge_one_reg_cap(b, &st.x_core, tmp_hi, &st.la_delta, env_split, &st.dy, st.cap);
        let lb_pool = (st.cap.saturating_sub(b.live) as usize).min(5);
        toggle_lb_delta(b, &st.la_delta, &st.diff, true, lb_pool);
        let (ext_lo, ext_hi) = st.ext.split_at(delta_p);
        let y_mid = merge_one_reg_cap(b, &st.y_core, ext_hi, &st.la_delta, env_split, &st.dy, st.cap);
        let ext_p: Vec<QubitId> = ext_lo.to_vec();
        toggle_lb_delta(b, &st.la_delta, &st.diff, false, lb_pool);
        st.x_core = x_mid;
        st.y_core = y_mid;
        st.ext = ext_p;
    });
    assert_eq!(b.live, base_b);
    assert_eq!(st.x_core.len(), 257 - delta_p);
    assert_eq!(st.y_core.len(), 256 - delta_p);
    assert_eq!(st.ext.len(), delta_p);

    // 4. Plain `Δ_p` slots `s = HYBRID_SPLIT_SLOT..267` (Trap #2: break W2 at `s = 127` before `SW_SLOT = 128`!):
    let mut carried_d: Option<QubitId> = None;
    for s in HYBRID_SPLIT_SLOT..NSLOTS {
        if s == SW_SLOT {
            assert!(carried_d.is_none(), "W2 must break before SW_SLOT = 128 on Δ_p > 0");
            prof.record(b, SEC_SW128, |b| {
                let env_sw = T1A5_ENV_267[SW_SLOT]; // 119
                if z2_mode {
                    let tmp0 = b.alloc(); // 781 Q
                    let tmp1 = b.alloc(); // 782 Q
                    super::z2_sym::z2_sym_packed_ring(
                        b, true, env_sw, delta_p, &st.x_core, &st.y_core, &st.la_delta, &st.diff,
                        st.par, tmp0, tmp1, st.ext[0], st.ext[1], &st.dy, false, None,
                    );
                    let mut full_tmp = Vec::with_capacity(delta_p);
                    full_tmp.push(tmp0);
                    full_tmp.push(tmp1);
                    full_tmp.extend_from_slice(&tmp_p);
                    switch_early_to_late_materialized(
                        b, &st.x_core, &st.y_core, &st.la_delta, &st.diff, &full_tmp, &st.ext, env_sw, st.cap,
                    );
                    super::z2_sym::z2_sym_packed_ring(
                        b, false, env_sw, delta_p, &st.x_core, &st.y_core, &st.la_delta, &st.diff,
                        st.par, tmp0, tmp1, st.ext[0], st.ext[1], &st.dy, true, None,
                    );
                    b.free(tmp1); // 781 Q
                    b.free(tmp0); // back to 780 Q!
                } else if z1_mode {
                    let tmp0 = b.alloc(); // 782 Q
                    super::z1_sym::z1_sym_packed_ring(
                        b, true, env_sw, delta_p, &st.x_core, &st.y_core, &st.la_delta, &st.diff,
                        st.par, tmp0, st.ext[0], &st.dy, false, None,
                    );
                    let mut full_tmp = Vec::with_capacity(delta_p);
                    full_tmp.push(tmp0);
                    full_tmp.extend_from_slice(&tmp_p);
                    switch_early_to_late_materialized(
                        b, &st.x_core, &st.y_core, &st.la_delta, &st.diff, &full_tmp, &st.ext, env_sw, st.cap,
                    );
                    super::z1_sym::z1_sym_packed_ring(
                        b, false, env_sw, delta_p, &st.x_core, &st.y_core, &st.la_delta, &st.diff,
                        st.par, tmp0, st.ext[0], &st.dy, true, None,
                    );
                    b.free(tmp0); // back to 781 Q!
                } else {
                    switch_early_to_late_materialized(
                        b,
                        &st.x_core,
                        &st.y_core,
                        &st.la_delta,
                        &st.diff,
                        &tmp_p,
                        &st.ext,
                        env_sw,
                        st.cap,
                    );
                }
            });
            prof.switch_op_end = b.ops.len();
        }
        let emit_d_next = s + 1 < NSLOTS
            && s + 1 != SW_SLOT
            && (S03_VAL_LO[s + 1] as usize) >= S03_WC_DCMP;
        let (rec, next_d) = fwd_slot_uncompressed_capped_ex(b, st, &tmp_p, s, carried_d, emit_d_next, &mut prof);
        receipts.push(rec);
        carried_d = next_d;
    }
    assert!(carried_d.is_none());

    // 5. `0`-T `DONE` Handoff (`s = 267`): clear `tmp_p` with `p`, free `tmp_p`, alloc `c_which = 1`!
    //    In `z2_mode`/`z1_mode`, at `DONE` (`A=0, B=1, t_A=p`), `sw_bit_late === 0` regardless of `par`,
    //    so `ext[0..2] === inv[0..2]` untouched and `tmp_p` holds `p[2..delta_p]` (`p[1..delta_p]`)!
    if z2_mode {
        for j in 2..delta_p {
            if pp.bit(j) {
                b.x(tmp_p[j - 2]);
            }
        }
    } else if z1_mode {
        for j in 1..delta_p {
            if pp.bit(j) {
                b.x(tmp_p[j - 1]);
            }
        }
    } else {
        for j in 0..delta_p {
            if pp.bit(j) {
                b.x(tmp_p[j]);
            }
        }
    }
    b.free_n(&tmp_p);
    let cw = b.alloc();
    b.x(cw);
    st.c_which = cw;

    assert_eq!(b.live, walk_live_p, "fwd_half_walk_hybrid_partial exit live {} != {walk_live_p}", b.live);
    assert!(b.peak <= st.cap, "fwd_half_walk_hybrid_partial peak {} > cap {}!", b.peak, st.cap);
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

    /// Verify cap-aware `f_swap_uncompressed` fits EVERY cap `786..=791` (floor `786 Q` EXACT!)
    /// with 64/64 exact state & zero ancilla/dirty corruption on bulk (`env_post = 180`) AND all
    /// tail boundary regimes (`env_post = 33, 32, 16, 0`, covering `LA = 0`, `LA = 1`, `diff < 0`,
    /// `diff == 0` ties, `diff > 0`, and `x_msb ∈ {0, 1}`).
    #[test]
    fn fuulpelzgang_swap_cap_floor_786_to_791() {
        for cap in 786u64..=791 {
            let mut max_pk = 0u64;
            let mut bulk_tof = 0u64;
            let mut tail_tof = 0u64;
            for &env_post in &[180u16, 33, 32, 16, 0] {
                let mut b = B::new();
                let st = FwdHalfWalkState::alloc(&mut b, cap);
                b.free(st.c_which);
                let tmp = b.alloc_n(DELTA);
                assert_eq!(b.live, 782);

                let t0 = b.tof;
                let _sw_bit = f_swap_uncompressed(&mut b, &st, &tmp, env_post);
                let dt = b.tof - t0;
                if env_post == 180 { bulk_tof = dt; }
                if env_post == 16 { tail_tof = dt; }
                assert!(b.peak <= cap, "cap={cap} env_post={env_post}: b.peak {} > {cap}!", b.peak);
                assert!(b.width() <= cap, "cap={cap} env_post={env_post}: width {} > {cap}!", b.width());
                max_pk = max_pk.max(b.peak);

                let mut h = sha3::Shake256::default();
                h.update(b"fuulpelzgang-swap-cap-floor-");
                h.update(&cap.to_le_bytes());
                h.update(&env_post.to_le_bytes());
                let mut xof = h.finalize_xof();
                let mut sim = Simulator::new(cap as usize, 20_000, &mut xof);
                let mut rng = Rng(0x7860_7910 ^ (cap << 16) ^ (env_post as u64));

                let mut exp_sw = [0u8; 64];
                let mut init_xc = [[0u8; W_X]; 64];
                let mut init_yc = [[0u8; W_Y]; 64];
                let mut init_ext = [[0u8; DELTA]; 64];
                let mut init_tmp = [[0u8; DELTA]; 64];
                let mut init_lad = [0u8; 64];
                let mut init_df = [0u8; 64];
                let mut init_par = [0u8; 64];
                let mut init_dy = [[0u64; 4]; 64];

                for shot in 0..64 {
                    let bit = 1u64 << shot;
                    // Cover LA=0, LA=1, LA>=2, diff in {-3,-1,0,+1,+3}, x_msb in {0,1}
                    let la: isize = match shot % 8 {
                        0 => 0,
                        1 => 1,
                        _ => (env_post as isize + ((shot as isize % 7) - 3)).max(2),
                    };
                    let df_s: isize = match (shot / 8) % 4 {
                        0 => -((shot % 5) as isize + 1),
                        1 => 0,
                        2 => 0,
                        _ => (shot % 5) as isize + 1,
                    };
                    let lad = (la - env_post as isize).rem_euclid(64) as u8;
                    let df = df_s.rem_euclid(64) as u8;
                    let x_msb = ((shot / 32) ^ (shot & 1)) as u8;
                    init_lad[shot] = lad;
                    init_df[shot] = df;
                    init_par[shot] = (rng.next() & 1) as u8;
                    for i in 0..W_Y {
                        init_xc[shot][i] = (rng.next() & 1) as u8;
                        init_yc[shot][i] = (rng.next() & 1) as u8;
                    }
                    init_xc[shot][W_X - 1] = x_msb;
                    for i in 0..DELTA {
                        init_ext[shot][i] = (rng.next() & 1) as u8;
                        init_tmp[shot][i] = (rng.next() & 1) as u8;
                    }
                    // Compare top 27 lanes `W_X - 1 - WC_CMP .. W_X - 1` (MSB at W_X - 2)
                    let mut b_gt_a = false;
                    for i in (W_X - 1 - WC_CMP..W_X - 1).rev() {
                        if init_yc[shot][i] != init_xc[shot][i] {
                            b_gt_a = init_yc[shot][i] > init_xc[shot][i];
                            break;
                        }
                    }
                    let la_nz = if env_post <= 32 { la != 0 } else { true };
                    let la_ne1 = if env_post <= 33 { la != 1 } else { true };
                    let sw = la_nz && x_msb == 1 && (df_s < 0 || (df_s == 0 && la_ne1 && b_gt_a));
                    exp_sw[shot] = u8::from(sw);

                    for i in 0..W_X { if init_xc[shot][i] != 0 { sim.qubits[st.x_core[i].0 as usize] |= bit; } }
                    for i in 0..W_Y { if init_yc[shot][i] != 0 { sim.qubits[st.y_core[i].0 as usize] |= bit; } }
                    for i in 0..DELTA {
                        if init_ext[shot][i] != 0 { sim.qubits[st.ext[i].0 as usize] |= bit; }
                        if init_tmp[shot][i] != 0 { sim.qubits[tmp[i].0 as usize] |= bit; }
                    }
                    for w in 0..4 {
                        let r = rng.next();
                        init_dy[shot][w] = r;
                        for j in 0..64 { if ((r >> j) & 1) != 0 { sim.qubits[st.dy[w * 64 + j].0 as usize] |= bit; } }
                    }
                    if init_par[shot] != 0 { sim.qubits[st.par.0 as usize] |= bit; }
                    for i in 0..6 {
                        if ((lad >> i) & 1) != 0 { sim.qubits[st.la_delta[i].0 as usize] |= bit; }
                        if ((df >> i) & 1) != 0 { sim.qubits[st.diff[i].0 as usize] |= bit; }
                    }
                }

                sim.apply_iter(b.ops.iter());

                let live_set: std::collections::BTreeSet<usize> = st.x_core.iter()
                    .chain(st.y_core.iter()).chain(st.ext.iter()).chain(tmp.iter())
                    .chain(st.dy.iter()).chain(st.la_delta.iter()).chain(st.diff.iter())
                    .copied().chain([st.par]).map(|q| q.0 as usize).collect();
                for q in 0..cap as usize {
                    if !live_set.contains(&q) {
                        assert_eq!(sim.qubits[q], 0, "cap={cap} env_post={env_post} ancilla q{q} leaked!");
                    }
                }
                for shot in 0..64 {
                    let sw = exp_sw[shot] == 1;
                    let get = |q: QubitId| ((sim.qubits[q.0 as usize] >> shot) & 1) as u8;
                    for i in 0..W_Y {
                        let ex = if sw { init_yc[shot][i] } else { init_xc[shot][i] };
                        let ey = if sw { init_xc[shot][i] } else { init_yc[shot][i] };
                        assert_eq!(get(st.x_core[i]), ex, "cap={cap} env={env_post} shot={shot} x[{i}]");
                        assert_eq!(get(st.y_core[i]), ey, "cap={cap} env={env_post} shot={shot} y[{i}]");
                    }
                    assert_eq!(get(st.x_core[W_X - 1]), init_xc[shot][W_X - 1]);
                    for i in 0..DELTA {
                        let ee = if sw { init_tmp[shot][i] } else { init_ext[shot][i] };
                        let et = if sw { init_ext[shot][i] } else { init_tmp[shot][i] };
                        assert_eq!(get(st.ext[i]), ee, "cap={cap} env={env_post} shot={shot} ext[{i}]");
                        assert_eq!(get(tmp[i]), et, "cap={cap} env={env_post} shot={shot} tmp[{i}]");
                    }
                    for w in 0..4 {
                        for j in 0..64 {
                            assert_eq!(get(st.dy[w * 64 + j]), ((init_dy[shot][w] >> j) & 1) as u8);
                        }
                    }
                    assert_eq!(get(st.par), init_par[shot] ^ exp_sw[shot]);
                    let mut got_lad = 0u8;
                    let mut got_df = 0u8;
                    for i in 0..6 {
                        got_lad |= get(st.la_delta[i]) << i;
                        got_df |= get(st.diff[i]) << i;
                    }
                    let want_lad = if sw { init_lad[shot].wrapping_sub(init_df[shot]) & 0x3f } else { init_lad[shot] };
                    let want_df = if sw { (0u8.wrapping_sub(init_df[shot])) & 0x3f } else { init_df[shot] };
                    assert_eq!(got_lad, want_lad, "cap={cap} env={env_post} shot={shot} la_delta");
                    assert_eq!(got_df, want_df, "cap={cap} env={env_post} shot={shot} diff");
                }
            }
            eprintln!("  FUULPELZGANG f_swap_uncompressed cap={cap} Q: peak={max_pk} Q (<= {cap}) | bulk={bulk_tof} T | tail={tail_tof} T | 320/320 shots PASS!");
        }
    }

    /// Standing Shot-6618 phase-only regression (`t106` private point pair, 64 fresh salt-2 coins)
    /// on complete `pointadd_t1a5::point_add` (`790 Q` exact): must pass `64/64` (`0` cls, `0` anc, `0` phase).
    #[test]
    fn test_shot_6618_regression_64_coins_builder_a() {
        use alloy_primitives::U256 as AlloyU256;
        let tx = AlloyU256::from_str_radix("5dd8bda3e557e3da852ac319d606e1026a911905ad70ad34955c5dc829617d60", 16).unwrap();
        let ty = AlloyU256::from_str_radix("61a4299b1551ce097b2a7e2cd5d296d093034e7b00a69699c23aa669c91cd79d", 16).unwrap();
        let ox = AlloyU256::from_str_radix("e411f3fed6a7dfe8a2219897ceb7d6cd5b9fee593b2dfb0cf76dd48c1d6ecd10", 16).unwrap();
        let oy = AlloyU256::from_str_radix("5d06c420848b340a15f1c8245588412b7ff59b308c6d6c4efe9137d7290f9b5f", 16).unwrap();
        let ex = AlloyU256::from_str_radix("012cfa9ed6e59b74d8a685e8bb985cb788f398d6f19319b3afcee75a3c00a012", 16).unwrap();
        let ey = AlloyU256::from_str_radix("86ffa1c715decb5dfef03020a73c11e5d3fa91ab5da1a5a942d778b82833e089", 16).unwrap();

        let mut b = B::new();
        let _ = crate::point_add::pointadd_t1a5::point_add(&mut b);
        let (nq, nb, _, regs) = crate::circuit::analyze_ops(b.ops.iter());
        assert_eq!(nq, 790, "shot 6618 regression: width {} != 790", nq);
        let mut is_out = vec![false; nq as usize];
        for reg in &regs[0..2] {
            for qb in reg {
                if let crate::circuit::QubitOrBit::Qubit(q) = *qb {
                    is_out[q.0 as usize] = true;
                }
            }
        }
        let mut h = sha3::Shake256::default();
        h.update(b"ecdsa-spacetime/t106/rolled-rows/phase-6618/salt-2");
        let mut xof = h.finalize_xof();
        let mut sim = Simulator::new(nq as usize, nb as usize + 16, &mut xof);
        for sh in 0..64 {
            sim.set_register(&regs[0], tx, sh);
            sim.set_register(&regs[1], ty, sh);
            sim.set_register(&regs[2], ox, sh);
            sim.set_register(&regs[3], oy, sh);
        }
        sim.apply_iter(b.ops.iter());
        let mut cls_bad = 0u64;
        for sh in 0..64 {
            if sim.get_register(&regs[0], sh) != ex || sim.get_register(&regs[1], sh) != ey {
                cls_bad |= 1u64 << sh;
            }
        }
        let mut anc_bad = 0u64;
        for q in 0..nq as usize {
            if !is_out[q] { anc_bad |= sim.qubits[q]; }
        }
        eprintln!(
            "PASS SHOT 6618 REGRESSION BUILDER A (64 fresh salt-2 coins, width={nq} Q): cls_bad={} anc_bad={} phase_bad={}/64",
            cls_bad.count_ones(), anc_bad.count_ones(), sim.phase.count_ones()
        );
        assert_eq!(cls_bad, 0, "shot 6618 classical fail");
        assert_eq!(anc_bad, 0, "shot 6618 ancilla leak");
        assert_eq!(sim.phase, 0, "shot 6618 phase fail {:#x}", sim.phase);
    }

    /// Exhaustive gate-level Simulator proof of `cap = 785` split `f_renorm_and_ghost_z0free`
    /// across EVERY `env in 31..=37` x EVERY in-envelope `LA_drot in [max(0, env-32), env+31]`
    /// x EVERY valid `(a1, x_top5)` (including `LA_cur == 64` at `env in 33..=36`, `r = 0..5`,
    /// STALL `a1 = 0, LA > 0`, and DONE `a1 = 0, LA = 0`): verifies exact match to reference
    /// `(shift, code, la_out, diff_out, x_out)`, arbitrary dirty `dy` restored, `anc == 0`,
    /// exact Hmr phase, and `b.peak <= 785`!
    #[test]
    fn test_f_renorm_785_exhaustive_env31_37() {
        fn ref_f_renorm(env: u16, la_drot: usize, a1: u8, x_top5: u8) -> (usize, u8) {
            let has_z0 = env <= 32;
            let la_d = (la_drot as isize - env as isize).rem_euclid(64);
            let eq = |k: isize| la_d == (k - env as isize).rem_euclid(64);
            let xt = |i: u8| (x_top5 >> i) & 1;
            let mut r0 = (1 - xt(0)) ^ if has_z0 && eq(0) { 1 - xt(0) } else { 0 };
            let mut r1 = r0 & a1 & (1 - xt(1));
            if env <= 33 && eq(1) { r1 ^= r0 & a1 & (1 - xt(1)); }
            r0 ^= r1;
            r0 ^= r1 & (1 - xt(2));
            if env <= 34 && eq(2) { r0 ^= r1 & (1 - xt(2)); }
            let mut r2 = r0 & r1 & (1 - xt(3));
            if env <= 35 && eq(3) { r2 ^= r0 & r1 & (1 - xt(3)); }
            r1 ^= r2;
            r0 ^= r2;
            r0 ^= r2 & (1 - xt(4));
            if env <= 36 && eq(4) { r0 ^= r2 & (1 - xt(4)); }
            let sh = (r0 + 2 * r1 + 4 * r2) as usize;
            let code = (r0 ^ (1 - a1)) | ((r1 ^ (1 - a1)) << 1) | ((r2 ^ (1 - a1)) << 2);
            (sh, code)
        }

        let mut total_states = 0usize;
        for env in 31u16..=37 {
            let d_env: u16 = 1;
            let has_z0 = env <= 32;
            let mut b = B::new();
            let st = FwdHalfWalkState {
                x_core: b.alloc_n(257 - 6),
                y_core: b.alloc_n(256 - 6),
                ext: b.alloc_n(6),
                dy: b.alloc_n(256),
                par: b.alloc(),
                c_which: b.alloc(),
                la_delta: b.alloc_n(6),
                diff: b.alloc_n(6),
                cap: 785,
            };
            b.free(st.c_which);
            let tmp = b.alloc_n(6);
            assert_eq!(b.live, 782);
            let a1 = b.alloc(); // 783 Q
            let bits = f_renorm_and_ghost_z0free(&mut b, &st, has_z0, a1, env, d_env);
            assert_eq!(b.live, 782);
            assert!(b.peak <= 785, "env={env}: f.renorm peak {} > 785!", b.peak);

            let live_set: std::collections::BTreeSet<usize> = st.x_core.iter()
                .chain(st.y_core.iter()).chain(st.ext.iter()).chain(tmp.iter())
                .chain(st.dy.iter()).chain(st.la_delta.iter()).chain(st.diff.iter())
                .copied().chain([st.par]).map(|q| q.0 as usize).collect();

            // Enumerate EVERY in-envelope (LA_drot, a1, x_top5):
            let lo_la = (env as usize).saturating_sub(32);
            let hi_la = env as usize + 31;
            let mut cases: Vec<(usize, u8, u8)> = Vec::new();
            for la_drot in lo_la..=hi_la {
                for a1v in 0..=1u8 {
                    if la_drot == 0 && a1v == 1 { continue; }
                    for x5 in 0..32u8 {
                        if la_drot == 0 && x5 != 0 { continue; }
                        cases.push((la_drot, a1v, x5));
                    }
                }
            }
            let w_x = st.x_core.len();
            let mut rng = Rng(0x7850_f900 ^ ((env as u64) << 16));
            for (ci, chunk) in cases.chunks(64).enumerate() {
                let mut h = sha3::Shake256::default();
                h.update(b"t111-frenorm-785-exhaustive-");
                h.update(&env.to_le_bytes());
                h.update(&(ci as u64).to_le_bytes());
                let mut xof = h.finalize_xof();
                let mut sim = Simulator::new(785, 20_000, &mut xof);

                let mut init_x = vec![vec![0u8; w_x]; chunk.len()];
                let mut init_lad = vec![0u8; chunk.len()];
                let mut init_df = vec![0u8; chunk.len()];
                let mut init_dy = vec![[0u64; 4]; chunk.len()];
                let mut exp_sh = vec![0usize; chunk.len()];
                let mut exp_code = vec![0u8; chunk.len()];

                for (shot, &(la_drot, a1v, x5)) in chunk.iter().enumerate() {
                    let bit = 1u64 << shot;
                    let (sh, code) = ref_f_renorm(env, la_drot, a1v, x5);
                    exp_sh[shot] = sh;
                    exp_code[shot] = code;
                    let lad = (la_drot as isize - env as isize).rem_euclid(64) as u8;
                    let df = (rng.next() & 0x3f) as u8;
                    init_lad[shot] = lad;
                    init_df[shot] = df;
                    for i in 0..w_x {
                        init_x[shot][i] = (rng.next() & 1) as u8;
                    }
                    for k in 0..5 {
                        init_x[shot][w_x - 1 - k] = (x5 >> k) & 1;
                    }
                    for i in 0..w_x {
                        if init_x[shot][i] != 0 { sim.qubits[st.x_core[i].0 as usize] |= bit; }
                    }
                    if a1v != 0 { sim.qubits[a1.0 as usize] |= bit; }
                    for i in 0..6 {
                        if ((lad >> i) & 1) != 0 { sim.qubits[st.la_delta[i].0 as usize] |= bit; }
                        if ((df >> i) & 1) != 0 { sim.qubits[st.diff[i].0 as usize] |= bit; }
                    }
                    for w in 0..4 {
                        let r = rng.next();
                        init_dy[shot][w] = r;
                        for j in 0..64 {
                            if ((r >> j) & 1) != 0 { sim.qubits[st.dy[w * 64 + j].0 as usize] |= bit; }
                        }
                    }
                }
                sim.apply_iter(b.ops.iter());

                let mask = if chunk.len() == 64 { u64::MAX } else { (1u64 << chunk.len()) - 1 };
                for q in 0..785usize {
                    if !live_set.contains(&q) {
                        assert_eq!(sim.qubits[q] & mask, 0, "env={env} ci={ci} ancilla q{q} leaked!");
                    }
                }
                for (shot, &(la_drot, a1v, x5)) in chunk.iter().enumerate() {
                    let get = |q: QubitId| ((sim.qubits[q.0 as usize] >> shot) & 1) as u8;
                    let sh = exp_sh[shot];
                    let code = exp_code[shot];
                    // Check rotated x_core (crot_up by sh): new x[(i + sh) % w_x] == old x[i]
                    for i in 0..w_x {
                        let got = get(st.x_core[(i + sh) % w_x]);
                        assert_eq!(got, init_x[shot][i], "env={env} la={la_drot} a1={a1v} x5={x5:05b} x[{i}] sh={sh}");
                    }
                    let mut got_lad = 0u8;
                    let mut got_df = 0u8;
                    for i in 0..6 {
                        got_lad |= get(st.la_delta[i]) << i;
                        got_df |= get(st.diff[i]) << i;
                    }
                    let want_lad = init_lad[shot].wrapping_sub(sh as u8).wrapping_add(d_env as u8) & 0x3f;
                    let want_df = init_df[shot].wrapping_sub(sh as u8) & 0x3f;
                    assert_eq!(got_lad, want_lad, "env={env} la={la_drot} a1={a1v} x5={x5:05b} la_delta");
                    assert_eq!(got_df, want_df, "env={env} la={la_drot} a1={a1v} x5={x5:05b} diff");
                    for w in 0..4 {
                        for j in 0..64 {
                            assert_eq!(
                                get(st.dy[w * 64 + j]),
                                ((init_dy[shot][w] >> j) & 1) as u8,
                                "env={env} la={la_drot} dy corrupted!"
                            );
                        }
                    }
                    // Check exact Hmr phase = dot(code, m[0..3])!
                    let m0 = ((sim.bits[bits[0].0 as usize] >> shot) & 1) as u8;
                    let m1 = ((sim.bits[bits[1].0 as usize] >> shot) & 1) as u8;
                    let m2 = ((sim.bits[bits[2].0 as usize] >> shot) & 1) as u8;
                    let exp_ph = ((code & 1) & m0) ^ (((code >> 1) & 1) & m1) ^ (((code >> 2) & 1) & m2);
                    let got_ph = ((sim.phase >> shot) & 1) as u8;
                    assert_eq!(got_ph, exp_ph, "env={env} la={la_drot} a1={a1v} x5={x5:05b} phase mismatch (code={code})");
                }
                total_states += chunk.len();
            }
            eprintln!("  f.renorm 785 EXHAUSTIVE env={env}: peak={} Q | {} states PASS 100%!", b.peak, cases.len());
        }
        eprintln!("PASS test_f_renorm_785_exhaustive_env31_37: {total_states} total states 100% EXACT!");
    }

    #[test]
    fn test_fwd_783q_14_8_z2_sym_64_real() {
        let delta_e = 14usize;
        let delta_p = 8usize;
        let p256 = ruint::aliases::U256::from_str_radix("FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F", 16).unwrap();

        for cap in [784u64, 783u64] {
            let mut b = B::new();
            let x = b.alloc_n(256);
            let dy = b.alloc_n(256);
            let refl = b.alloc();
            let mut frame = crate::point_add::optb_shell::div_enter_delta(&mut b, &x, refl, &dy, cap, delta_e);
            let mut st = FwdHalfWalkState {
                x_core: frame.x_core.clone(),
                y_core: frame.y_core.clone(),
                ext: frame.ext.clone(),
                dy: frame.dy.clone(),
                par: frame.par,
                c_which: frame.c_which,
                la_delta: frame.la_delta.clone(),
                diff: frame.diff.clone(),
                cap,
            };
            let (_recs, prof) = fwd_half_walk_hybrid_partial(&mut b, &mut st, delta_e, delta_p);
            frame.x_core = st.x_core;
            frame.y_core = st.y_core;
            frame.ext = st.ext;
            frame.dy = st.dy;
            frame.par = st.par;
            frame.c_which = st.c_which;
            frame.la_delta = st.la_delta;
            frame.diff = st.diff;
            let (inv, _park) = crate::point_add::optb_shell::div_exit_to_shell(&mut b, &frame);
            let (nq, nb, _, _) = crate::circuit::analyze_ops(b.ops.iter());
            eprintln!(
                "=== {cap} Q (14/8) FULL 267-SLOT FWD WALK: b.peak={} analyze_ops={} ops={} stat_T={} ===",
                b.peak, nq, b.ops.len(), prof.slot_static_tof.iter().sum::<u64>()
            );
            assert!(b.peak <= cap && nq <= cap, "{cap} Q fwd peak {} / {} > {cap}!", b.peak, nq);

            let mut rng = Rng(0x7830_1408_20261210);
            let mut h = sha3::Shake256::default();
            h.update(b"t11f-fwd-783q-14-8-real-64");
            let mut xof = h.finalize_xof();
            let mut sim = Simulator::new(nq as usize, (nb as usize).max(64), &mut xof);
            let mut xs = Vec::with_capacity(64);
            let mut dys = Vec::with_capacity(64);
            for shot in 0..64 {
                let xv = rng.rand_x();
                let mut xv256 = ruint::aliases::U256::ZERO;
                for i in 0..256 { if xv.bit(i) { xv256.set_bit(i, true); } }
                if xv256 > (p256 >> 1) { xv256 = p256 - xv256; }
                let dv = rng.rand_x();
                let mut dv256 = ruint::aliases::U256::ZERO;
                for i in 0..256 { if dv.bit(i) { dv256.set_bit(i, true); } }
                xs.push(xv256);
                dys.push(dv256);
                let bit = 1u64 << shot;
                for i in 0..256 {
                    if xv256.bit(i) { sim.qubits[x[i].0 as usize] |= bit; }
                    if dv256.bit(i) { sim.qubits[dy[i].0 as usize] |= bit; }
                }
            }
            sim.apply_iter(b.ops.iter());

            let mut pass = 0usize;
            for shot in 0..64 {
                let mut got_inv = ruint::aliases::U256::ZERO;
                let mut got_dy = ruint::aliases::U256::ZERO;
                for i in 0..256 {
                    if ((sim.qubits[inv[i].0 as usize] >> shot) & 1) != 0 {
                        got_inv.set_bit(i, true);
                    }
                    if ((sim.qubits[frame.dy[i].0 as usize] >> shot) & 1) != 0 {
                        got_dy.set_bit(i, true);
                    }
                }
                assert_eq!(got_dy, dys[shot], "cap={cap} shot {shot}: dy corrupted!");
                let prod = xs[shot].widening_mul::<256, 4, 512, 8>(got_inv);
                let p512 = ruint::aliases::U512::from(p256);
                let rem = prod % p512;
                if rem == ruint::aliases::U512::from(1u64) || rem == p512 - ruint::aliases::U512::from(1u64) {
                    pass += 1;
                }
            }
            eprintln!("  cap={cap} Q (14/8): PASS={pass}/64 (peak={nq} Q)");
        }
    }
}
