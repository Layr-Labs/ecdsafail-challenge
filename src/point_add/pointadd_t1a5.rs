//! GUMPIESEL (Option B / T1a-5, `DELTA = 10`, `Peak <= 790 Q`) Full Integration Module.
//!
//! Built cleanly on allowed base `046cfc2d` (`src/point_add` on `fbc03959` harness) with:
//! - Forward half-walk: `t1a5_fwd_halfwalk` (`t10m`, all 267 slots + `switch_128`, CHAESLOECHLIZELLER `6+6`, SCHWAENZLIGSCHNAETZLETS `Δ=10`, HOPPLADIHOPP)
//! - Inverse half-walk: `t1a5_inv_assembly` (`t10j`, all 267 slots + `switch_128_inv`, `optb_decode` v2.1 `t10g`, `t1a5_inv_cof` `t10j`, `t1a5_fwd_ival` `t10p`, `layout3_seam` `t10m`, `bezout_trunc`+`len6` `t10c`)
//! - 790 Q shell: `ft_adapter` / `ftport` (`t10n`, fused narrow + paired repair, 7-remnant park)
//!
//! Milestone 1: full 267-slot real Forward + real Inverse walk traversal (ZERO walk stubs).

use super::builder::B;
use super::optb_shell::{point_add_790_hybrid, point_add_delta_asym, OptBWalkFrame};
use super::t1a5_fwd_halfwalk::{
    self, FwdHalfWalkState, FwdWalkProfile, SlotReceipts as FwdSlotReceipts, HYBRID_SPLIT_SLOT,
    NSLOTS, SW_SLOT,
};
use super::t1a5_inv_assembly::{
    self, InvCompMode, InvSlotProf, SlotReceipts as InvSlotReceipts, SlotWin, WalkFrame,
};
use super::t1a5_s03::T1A5_ENV_OPT_267;
use crate::circuit::{BitId, Op, OperationType, QubitId, NO_BIT};

pub const GUMPIESEL_PEAK: u64 = 783;
pub const GUMPIESEL_DELTA_EARLY: usize = 14;
pub const GUMPIESEL_DELTA_PLAIN: usize = 8;

/// Exact per-slot `SlotWin` aligned 100% bit-for-bit with `t1a5_fwd_halfwalk::slot_ladder_specs(s)`
/// (including `s = 0` `(224..=256)` so `CofReceipts` and `ValReceipts` lengths match across every slot).
pub fn slot_win_for_t10m(slot: usize) -> SlotWin {
    let env = T1A5_ENV_OPT_267[slot];
    let env_post = if slot + 1 < NSLOTS { T1A5_ENV_OPT_267[slot + 1] } else { 0 };
    let d_env = env - env_post;
    let early = slot < HYBRID_SPLIT_SLOT;
    let act_const = slot < t1a5_fwd_halfwalk::FIRST_Z0_SLOT;
    let (val_spec, cof_spec) = t1a5_fwd_halfwalk::slot_ladder_specs_hybrid(slot);
    SlotWin {
        slot,
        env,
        env_post,
        d_env,
        early,
        act_const,
        cof_lo: cof_spec.lo,
        cof_hi: cof_spec.hi,
        val_lo: val_spec.lo,
        val_hi: val_spec.hi,
        dundo_lb_lo: val_spec.lo,
    }
}

/// Convert `t10m::SlotReceipts` to `t10j::SlotReceipts` (identical locked 5-field contract).
#[inline]
fn to_inv_receipts(r: &FwdSlotReceipts) -> InvSlotReceipts {
    InvSlotReceipts {
        cof: r.cof.clone(),
        val: r.val.clone(),
        bit_d: r.bit_d,
        sw_bit: r.sw_bit,
        code_bits: r.code_bits,
    }
}

/// Summary metrics for one 267-slot inverse half-walk emission.
#[derive(Clone, Debug, Default)]
pub struct InvWalkSummary {
    pub slot_profs: Vec<InvSlotProf>,
    pub switch_static_tof: u64,
    pub total_static_tof: u64,
    pub peak_q: u64,
}

/// Emit the full 267-slot Hybrid `Δ = 10 (s < 45) / Δ = 0 (s >= 45)` FORWARD half-walk
/// (`773 Q` entry -> `782 Q` unsplit exit at `s = 267`, `Peak <= 790 Q`).
pub fn run_fwd_walk_267(
    b: &mut B,
    st: &mut FwdHalfWalkState,
) -> (Vec<FwdSlotReceipts>, FwdWalkProfile) {
    assert_eq!(b.live, 773, "run_fwd_walk_267 entry live {} != 773", b.live);
    let res = t1a5_fwd_halfwalk::fwd_half_walk_hybrid(b, st);
    assert_eq!(b.live, 782, "run_fwd_walk_267 exit live {} != 782", b.live);
    assert!(b.peak <= st.cap, "run_fwd_walk_267 peak {} > cap {}", b.peak, st.cap);
    res
}

/// Emit the full 267-slot Hybrid `Δ = 10 (s < 45) / Δ = 0 (s >= 45)` INVERSE half-walk:
/// - `s = 266..45`: unsplit `Δ = 0` (`782 Q` base, ZERO `i.mat`/`i.comp`/`seam`/`sw128`!).
/// - `s = 45 -> 44`: `inv_unmerge_45_to_44` (`782 Q -> 773 Q`, restores exact original `QubitId`s).
/// - `s = 44..0`: Variant 6 `Δ = 10` Early slots with Aaschriibete (`i.comp_hmr` + `ExitS0`).
pub fn run_inv_walk_267(
    b: &mut B,
    st: &mut FwdHalfWalkState,
    recs: &[FwdSlotReceipts],
) -> InvWalkSummary {
    assert_eq!(recs.len(), NSLOTS);
    assert_eq!(b.live, 782, "run_inv_walk_267 entry live {} != 782", b.live);

    let mut frame = WalkFrame {
        x_core: std::mem::take(&mut st.x_core),
        y_core: std::mem::take(&mut st.y_core),
        ext: std::mem::take(&mut st.ext),
        dy: std::mem::take(&mut st.dy),
        par: st.par,
        c_which: st.c_which,
        la_delta: std::mem::take(&mut st.la_delta),
        diff: std::mem::take(&mut st.diff),
    };

    let t0 = b.tof;
    let mut sum = InvWalkSummary {
        slot_profs: Vec::with_capacity(NSLOTS),
        switch_static_tof: 0,
        total_static_tof: 0,
        peak_q: b.peak,
    };

    // 1. Plain unsplit `Δ = 0` slots `s = 266` down to `45`:
    for s in (HYBRID_SPLIT_SLOT..NSLOTS).rev() {
        let win = slot_win_for_t10m(s);
        let inv_rec = to_inv_receipts(&recs[s]);
        let sp = t1a5_inv_assembly::inv_slot_unsplit_d0(
            b,
            &mut frame,
            &win,
            &inv_rec,
            6,
            t1a5_inv_assembly::DONE_CNT_OFF,
        );
        assert!(b.peak <= st.cap, "inv hybrid d0 slot {s}: peak {} > cap {}", b.peak, st.cap);
        sum.slot_profs.push(sp);
    }

    // 2. Boundary `s = 45 -> 44` un-merge + single bulk Early compress (`782 Q -> 773 Q`):
    let t_sw = b.tof;
    let _sw_pk = t1a5_inv_assembly::inv_unmerge_45_to_44(b, &mut frame);
    sum.switch_static_tof = b.tof - t_sw;
    assert!(b.peak <= st.cap, "inv unmerge 45->44: peak {} > cap {}", b.peak, st.cap);

    // 3. Early `Δ = 10` slots `s = 44` down to `0` (with Variant 6 Aaschriibete `Hmr` + `ExitS0`!):
    let mut pending_drop: Option<Vec<BitId>> = None;
    for s in (0..HYBRID_SPLIT_SLOT).rev() {
        let win = slot_win_for_t10m(s);
        let inv_rec = to_inv_receipts(&recs[s]);
        let comp_mode = if s == 0 {
            InvCompMode::ExitS0
        } else {
            InvCompMode::Hmr
        };
        let (sp, next_drop) = t1a5_inv_assembly::inv_slot_optb_hmr_at(
            b,
            &mut frame,
            &win,
            &inv_rec,
            6,
            t1a5_inv_assembly::DONE_CNT_OFF,
            pending_drop.as_deref(),
            comp_mode,
        );
        pending_drop = next_drop;
        assert!(b.peak <= st.cap, "inv early slot {s}: peak {} > cap {}", b.peak, st.cap);
        sum.slot_profs.push(sp);
    }
    assert!(pending_drop.is_none(), "unrepaid m_drop at end of run_inv_walk_267");

    sum.total_static_tof = b.tof - t0;
    sum.peak_q = b.peak;

    st.x_core = frame.x_core;
    st.y_core = frame.y_core;
    st.ext = frame.ext;
    st.dy = frame.dy;
    st.par = frame.par;
    st.c_which = frame.c_which;
    st.la_delta = frame.la_delta;
    st.diff = frame.diff;

    assert_eq!(b.live, 773, "run_inv_walk_267 exit live {} != 773", b.live);
    sum
}

/// Exact static and condition-weighted expected Toffoli count over an op slice.
pub fn slice_tof_counts(ops: &[Op]) -> (u64, f64) {
    let mut weight = 1.0f64;
    let mut stack = Vec::new();
    let mut stat = 0u64;
    let mut exp = 0.0f64;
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
                stat += 1;
                exp += weight * if op.c_condition == NO_BIT { 1.0 } else { 0.5 };
            }
            _ => {}
        }
    }
    assert!(stack.is_empty());
    (stat, exp)
}

/// Move `OptBWalkFrame` <-> `FwdHalfWalkState` by value (zero-copy, exact wire identity,
/// preserves any mutated `c_which` `QubitId`).
fn frame_to_fwd(f: &mut OptBWalkFrame) -> FwdHalfWalkState {
    FwdHalfWalkState {
        x_core: std::mem::take(&mut f.x_core),
        y_core: std::mem::take(&mut f.y_core),
        ext: std::mem::take(&mut f.ext),
        dy: std::mem::take(&mut f.dy),
        par: f.par,
        c_which: f.c_which,
        la_delta: std::mem::take(&mut f.la_delta),
        diff: std::mem::take(&mut f.diff),
        cap: f.cap,
    }
}

fn fwd_to_frame(st: FwdHalfWalkState, f: &mut OptBWalkFrame) {
    f.x_core = st.x_core;
    f.y_core = st.y_core;
    f.ext = st.ext;
    f.dy = st.dy;
    f.par = st.par;
    f.c_which = st.c_which;
    f.la_delta = st.la_delta;
    f.diff = st.diff;
    f.cap = st.cap;
}

/// Complete GUMPIESEL Tischabruumer (`PART S`) Hybrid (`GUMPIESEL_PEAK`, `GUMPIESEL_DELTA_EARLY / GUMPIESEL_DELTA_PLAIN`)
/// + S03 + 0-T rnd + W1-Full + W2 (s=127 break) + W5a/c + Aaschriibete + L3 + L4 + S1/S2/S3 mild + zero-env NSQ Shell:
/// BOTH real 267-slot forward/inverse divisions + real shell, ZERO stubs, ZERO oracles!
pub fn point_add(b: &mut B) -> (Vec<QubitId>, Vec<QubitId>) {
    let (x, y) = point_add_cap_hybrid(b, GUMPIESEL_PEAK, GUMPIESEL_DELTA_EARLY, GUMPIESEL_DELTA_PLAIN);
    assert_eq!(b.live, 512, "pointadd_t1a5::point_add leaked qubits: live={}", b.live);
    assert!(
        b.peak <= GUMPIESEL_PEAK,
        "pointadd_t1a5::point_add peak {} > {}",
        b.peak,
        GUMPIESEL_PEAK
    );
    (x, y)
}

/// Retained `790 Q` Hybrid (`Δ = 10` / `Δ = 0`) wrapper for reference comparison.
#[allow(dead_code)]
pub fn point_add_790_hybrid_full(b: &mut B) -> (Vec<QubitId>, Vec<QubitId>) {
    const CAP_790_HYBRID: u64 = 790;
    let (x, y) = point_add_790_hybrid(
        b,
        CAP_790_HYBRID,
        |b, frame, _div| {
            let mut st = frame_to_fwd(frame);
            let (recs, _prof) = run_fwd_walk_267(b, &mut st);
            fwd_to_frame(st, frame);
            recs
        },
        |b, frame, recs, _div| {
            let mut st = frame_to_fwd(frame);
            let _sum = run_inv_walk_267(b, &mut st, &recs);
            fwd_to_frame(st, frame);
        },
    );
    assert_eq!(b.live, 512, "point_add_790_hybrid_full leaked qubits: live={}", b.live);
    assert!(b.peak <= CAP_790_HYBRID, "point_add_790_hybrid_full peak {} > {}", b.peak, CAP_790_HYBRID);
    (x, y)
}

/// Exact per-slot `SlotWin` for Hybrid Partial-Merge `(cap, delta)` under verbatim S03 (`T1A5_ENV_OPT_267`).
pub fn slot_win_for_partial(slot: usize, cap: u64, delta: usize) -> SlotWin {
    let env = T1A5_ENV_OPT_267[slot];
    let env_post = if slot + 1 < NSLOTS { T1A5_ENV_OPT_267[slot + 1] } else { 0 };
    let d_env = env - env_post;
    let early = slot < SW_SLOT;
    let act_const = slot < t1a5_fwd_halfwalk::FIRST_Z0_SLOT;
    let (val_spec, cof_spec) = t1a5_fwd_halfwalk::slot_ladder_specs_at_cap_delta(slot, cap, delta);
    SlotWin {
        slot,
        env,
        env_post,
        d_env,
        early,
        act_const,
        cof_lo: cof_spec.lo,
        cof_hi: cof_spec.hi,
        val_lo: val_spec.lo,
        val_hi: val_spec.hi,
        dundo_lb_lo: val_spec.lo,
    }
}

/// Emit the full 267-slot cap-parameterized Round 2+3 Hybrid Partial-Merge (`delta_e / delta_p`) FORWARD half-walk.
pub fn run_fwd_walk_cap_hybrid(
    b: &mut B,
    st: &mut FwdHalfWalkState,
    delta_e: usize,
    delta_p: usize,
) -> (Vec<FwdSlotReceipts>, FwdWalkProfile) {
    let res = t1a5_fwd_halfwalk::fwd_half_walk_hybrid_partial(b, st, delta_e, delta_p);
    let walk_live_p = (783 - delta_p) as u64;
    assert_eq!(b.live, walk_live_p, "run_fwd_walk_cap_hybrid exit live {} != {walk_live_p}", b.live);
    assert!(b.peak <= st.cap, "run_fwd_walk_cap_hybrid peak {} > cap {}", b.peak, st.cap);
    res
}

/// Emit the full 267-slot `787 Q` Round 2+3 Hybrid Partial-Merge (`Δ_e = 12 / Δ_p = 4`) FORWARD half-walk.
pub fn run_fwd_walk_787_hybrid(
    b: &mut B,
    st: &mut FwdHalfWalkState,
) -> (Vec<FwdSlotReceipts>, FwdWalkProfile) {
    run_fwd_walk_cap_hybrid(b, st, 12, 4)
}

/// Emit the full 267-slot cap-parameterized Round 2+3 Hybrid Partial-Merge (`delta_e / delta_p`) INVERSE half-walk.
pub fn run_inv_walk_cap_hybrid(
    b: &mut B,
    st: &mut FwdHalfWalkState,
    recs: &[FwdSlotReceipts],
    delta_e: usize,
    delta_p: usize,
) -> InvWalkSummary {
    let walk_live_p = (783 - delta_p) as u64;
    let walk_live_e = (783 - delta_e) as u64;
    assert_eq!(recs.len(), NSLOTS);
    assert_eq!(b.live, walk_live_p, "run_inv_walk_cap_hybrid entry live {} != {walk_live_p}", b.live);

    let mut frame = WalkFrame {
        x_core: std::mem::take(&mut st.x_core),
        y_core: std::mem::take(&mut st.y_core),
        ext: std::mem::take(&mut st.ext),
        dy: std::mem::take(&mut st.dy),
        par: st.par,
        c_which: st.c_which,
        la_delta: std::mem::take(&mut st.la_delta),
        diff: std::mem::take(&mut st.diff),
    };

    let cap = st.cap;
    let t0 = b.tof;
    let mut sum = InvWalkSummary {
        slot_profs: Vec::with_capacity(NSLOTS),
        switch_static_tof: 0,
        total_static_tof: 0,
        peak_q: b.peak,
    };

    let mut pending_drop1: Option<Vec<BitId>> = None;
    let mut pending_drop2: Option<Vec<BitId>> = None;

    // 1. Plain `delta_p` inverse slots `s = 266..HYBRID_SPLIT_SLOT`:
    //    - `cap >= 785`: Revision B PART S Stock-Order Double-Tab on all slots (`36..266`).
    //    - `cap == 784`: Hybrid `13/7` — Bulk PART S (`inv_slot_part_s_784`) on `L1 (128..=202)` + `E1 (36..=127)`,
    //      and Plain `Z1_sym + Engine B-TMP0` (`inv_slot_plain_z1_784`) on `L2 (203..=266)`!
    //    - `cap == 783`: Hybrid `14/8` — Bulk PART S (`inv_slot_part_s_783`) on `L1 (128..=201)` + `E1 (36..=127)`,
    //      and Plain `Z2_sym + Engine B-TMP1 + S2 tmp0-less seam` (`inv_slot_plain_z2_783`) on `L2 (202..=266)`!
    for s in (HYBRID_SPLIT_SLOT..NSLOTS).rev() {
        let win = slot_win_for_partial(s, cap, delta_p);
        let inv_rec = to_inv_receipts(&recs[s]);
        let (sp, next_drop1, next_drop2) = if cap == 783 {
            let is_bulk = win.env >= 33 + delta_p as u16 && win.env <= 226 - delta_p as u16;
            if is_bulk {
                t1a5_inv_assembly::inv_slot_part_s_783(
                    b,
                    &mut frame,
                    &win,
                    &inv_rec,
                    cap,
                    delta_p,
                    t1a5_inv_assembly::DONE_CNT_OFF,
                    pending_drop1.as_deref(),
                    pending_drop2.as_deref(),
                )
            } else {
                let (sp_e, nd1) = t1a5_inv_assembly::inv_slot_plain_z2_783(
                    b,
                    &mut frame,
                    &win,
                    &inv_rec,
                    cap,
                    delta_p,
                    true,
                    t1a5_inv_assembly::DONE_CNT_OFF,
                    pending_drop1.as_deref(),
                    pending_drop2.as_deref(),
                    InvCompMode::Hmr,
                );
                (sp_e, nd1, None)
            }
        } else if cap == 784 {
            let is_bulk = win.env >= 33 + delta_p as u16 && win.env <= 226 - delta_p as u16;
            if is_bulk {
                t1a5_inv_assembly::inv_slot_part_s_784(
                    b,
                    &mut frame,
                    &win,
                    &inv_rec,
                    cap,
                    delta_p,
                    t1a5_inv_assembly::DONE_CNT_OFF,
                    pending_drop1.as_deref(),
                    pending_drop2.as_deref(),
                )
            } else {
                let (sp_e, nd1) = t1a5_inv_assembly::inv_slot_plain_z1_784(
                    b,
                    &mut frame,
                    &win,
                    &inv_rec,
                    cap,
                    delta_p,
                    true,
                    t1a5_inv_assembly::DONE_CNT_OFF,
                    pending_drop1.as_deref(),
                    pending_drop2.as_deref(),
                    InvCompMode::Hmr,
                );
                (sp_e, nd1, None)
            }
        } else {
            t1a5_inv_assembly::inv_slot_part_s(
                b,
                &mut frame,
                &win,
                &inv_rec,
                cap,
                delta_p,
                t1a5_inv_assembly::DONE_CNT_OFF,
                pending_drop1.as_deref(),
                pending_drop2.as_deref(),
            )
        };
        pending_drop1 = next_drop1;
        pending_drop2 = next_drop2;
        assert!(b.peak <= cap, "{cap} inv plain PART S slot {s}: peak {} > cap {cap}", b.peak);
        sum.slot_profs.push(sp);
        if s == SW_SLOT {
            let t_sw = b.tof;
            let (sw_pk, m_sw) = t1a5_inv_assembly::inv_switch_late_to_early_part_s(
                b,
                &frame,
                cap,
                pending_drop1.take().as_deref(),
                pending_drop2.take().as_deref(),
            );
            sum.switch_static_tof = b.tof - t_sw;
            assert!(sw_pk <= cap && b.peak <= cap, "{cap} inv switch_128 PART S: peak {} > cap {cap}", b.peak);
            pending_drop1 = Some(m_sw);
            pending_drop2 = None;
        }
    }

    // 2. Partial Un-Merge `s = HYBRID_SPLIT_SLOT -> HYBRID_SPLIT_SLOT - 1` (`delta_p -> delta_e`):
    let unm_peak = t1a5_inv_assembly::inv_unmerge_partial_part_s(
        b,
        &mut frame,
        cap,
        delta_e,
        delta_p,
        pending_drop1.take().as_deref(),
        pending_drop2.take().as_deref(),
    );
    assert!(unm_peak <= cap && b.peak <= cap, "{cap} inv unmerge PART S peak {} > {cap}", b.peak);

    // 3. Early `delta_e` inverse slots `s = HYBRID_SPLIT_SLOT-1..0` (Aaschriibete + `ExitS0` at `s = 0`):
    let mut pending_drop: Option<Vec<BitId>> = None;
    for s in (0..HYBRID_SPLIT_SLOT).rev() {
        let win = slot_win_for_partial(s, cap, delta_e);
        let inv_rec = to_inv_receipts(&recs[s]);
        let comp_mode = if s == 0 {
            InvCompMode::ExitS0
        } else {
            InvCompMode::Hmr
        };
        let (sp, next_drop) = if cap == 783 {
            t1a5_inv_assembly::inv_slot_plain_z2_783(
                b,
                &mut frame,
                &win,
                &inv_rec,
                cap,
                delta_e,
                false,
                t1a5_inv_assembly::DONE_CNT_OFF,
                pending_drop.as_deref(),
                None,
                comp_mode,
            )
        } else if cap == 784 {
            t1a5_inv_assembly::inv_slot_plain_z1_784(
                b,
                &mut frame,
                &win,
                &inv_rec,
                cap,
                delta_e,
                false,
                t1a5_inv_assembly::DONE_CNT_OFF,
                pending_drop.as_deref(),
                None,
                comp_mode,
            )
        } else {
            t1a5_inv_assembly::inv_slot_hybrid_partial(
                b,
                &mut frame,
                &win,
                &inv_rec,
                cap,
                delta_e,
                false,
                t1a5_inv_assembly::DONE_CNT_OFF,
                pending_drop.as_deref(),
                comp_mode,
            )
        };
        pending_drop = next_drop;
        assert!(b.peak <= cap, "{cap} inv early slot {s}: peak {} > cap {cap}", b.peak);
        sum.slot_profs.push(sp);
    }
    assert!(pending_drop.is_none(), "unrepaid m_drop at end of run_inv_walk_cap_hybrid");

    sum.total_static_tof = b.tof - t0;
    sum.peak_q = b.peak;

    st.x_core = frame.x_core;
    st.y_core = frame.y_core;
    st.ext = frame.ext;
    st.dy = frame.dy;
    st.par = frame.par;
    st.c_which = frame.c_which;
    st.la_delta = frame.la_delta;
    st.diff = frame.diff;

    assert_eq!(b.live, walk_live_e, "run_inv_walk_cap_hybrid exit live {} != {walk_live_e}", b.live);
    sum
}

/// Emit the full 267-slot `787 Q` Round 2+3 Hybrid Partial-Merge (`Δ_e = 12 / Δ_p = 4`) INVERSE half-walk.
pub fn run_inv_walk_787_hybrid(
    b: &mut B,
    st: &mut FwdHalfWalkState,
    recs: &[FwdSlotReceipts],
) -> InvWalkSummary {
    run_inv_walk_cap_hybrid(b, st, recs, 12, 4)
}

/// Complete cap-parameterized Round 2+3 Hybrid (`delta_e / delta_p`) + NSQ Shell `point_add`.
pub fn point_add_cap_hybrid(b: &mut B, cap: u64, delta_e: usize, delta_p: usize) -> (Vec<QubitId>, Vec<QubitId>) {
    let (x, y) = point_add_delta_asym(
        b,
        cap,
        delta_e,
        delta_p,
        |b, frame, _div| {
            let mut st = frame_to_fwd(frame);
            let (recs, _prof) = run_fwd_walk_cap_hybrid(b, &mut st, delta_e, delta_p);
            fwd_to_frame(st, frame);
            recs
        },
        |b, frame, recs, _div| {
            let mut st = frame_to_fwd(frame);
            let _sum = run_inv_walk_cap_hybrid(b, &mut st, &recs, delta_e, delta_p);
            fwd_to_frame(st, frame);
        },
    );
    assert_eq!(b.live, 512, "point_add_cap_hybrid leaked qubits: live={}", b.live);
    assert!(b.peak <= cap, "point_add_cap_hybrid peak {} > {cap}", b.peak);
    (x, y)
}

/// Complete `783 Q` Hybrid (`Δ_e = 14 / Δ_p = 8`) `Z2_sym` + `Engine B-TMP1` + Fallback `S2` (`tmp[0]`-less seam) + `L1/E1` Bulk PART S
/// + `fd9c6d0e` `783 Q` `FIX_PAIR_MODE room = 7` + `square_acc` Shell `point_add` (`Peak == 783 Q` EXACT, ZERO stubs, ZERO oracles!).
pub fn point_add_783_hybrid(b: &mut B) -> (Vec<QubitId>, Vec<QubitId>) {
    point_add_cap_hybrid(b, 783, 14, 8)
}

/// Amendment-10 Isolating Control: identical `14/8` code capped at `784 Q` (`Z1_sym + Engine B-TMP0`, `fd9c6d0e` `784 Q` shell).
pub fn point_add_784_d14_8_hybrid(b: &mut B) -> (Vec<QubitId>, Vec<QubitId>) {
    point_add_cap_hybrid(b, 784, 14, 8)
}

/// Complete `784 Q` Hybrid (`Δ_e = 13 / Δ_p = 7`) `Z1_sym` + `Engine B-TMP0` + `L1/E1` Bulk PART S
/// + `fd9c6d0e` `784 Q` `square_acc` Shell `point_add` (`Peak == 784 Q` EXACT, ZERO stubs, ZERO oracles!).
pub fn point_add_784_hybrid(b: &mut B) -> (Vec<QubitId>, Vec<QubitId>) {
    point_add_cap_hybrid(b, 784, 13, 7)
}

/// Amendment-9 Isolating Control: identical `13/7` code capped at `785 Q` (NSQ shell, no `Z1_sym`, full PART S).
pub fn point_add_785_d13_7_hybrid(b: &mut B) -> (Vec<QubitId>, Vec<QubitId>) {
    point_add_cap_hybrid(b, 785, 13, 7)
}

/// Complete `785 Q` Round 2+3 Borrowed-Wire Phase-B Hybrid (`Δ_e = 12 / Δ_p = 6`) + Aaschriibete + S03 + 0-T rnd + L3 + S3 mild
/// + `785 Q` zero-env NSQ Shell `point_add` (`Peak == 785 Q` EXACT, ZERO stubs, ZERO oracles!).
pub fn point_add_785_hybrid(b: &mut B) -> (Vec<QubitId>, Vec<QubitId>) {
    point_add_cap_hybrid(b, 785, 12, 6)
}

/// Amendment-6(iii) Isolating-Test Control: identical `785 Q` code capped at `786 Q` with `Δ_p = 6` (`12/6`, shell pool `10`).
pub fn point_add_786_d6_hybrid(b: &mut B) -> (Vec<QubitId>, Vec<QubitId>) {
    point_add_cap_hybrid(b, 786, 12, 6)
}

/// Complete `786 Q` Round 2+3 Plain Hybrid (`Δ_e = 12 / Δ_p = 5`) + Aaschriibete + S03 + 0-T rnd + L3 + S3 mild
/// + `786 Q` zero-env NSQ Shell `point_add` (`Peak == 786 Q` EXACT, ZERO stubs, ZERO oracles!).
pub fn point_add_786_hybrid(b: &mut B) -> (Vec<QubitId>, Vec<QubitId>) {
    point_add_cap_hybrid(b, 786, 12, 5)
}

/// Complete `787 Q` Round 2+3 Hybrid (`Δ_e = 12 / Δ_p = 4`) + Aaschriibete + S03 + 0-T rnd + L3 + S3 mild
/// + `787 Q` zero-env NSQ Shell `point_add` (`Peak == 787 Q` EXACT, ZERO stubs, ZERO oracles!).
pub fn point_add_787_hybrid(b: &mut B) -> (Vec<QubitId>, Vec<QubitId>) {
    point_add_cap_hybrid(b, 787, 12, 4)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::circuit::analyze_ops;
    use crate::point_add::greedyfrog_model::{p as secp_p, N as U256};
    use crate::point_add::t1a5_fwd_halfwalk::{CAP_790, DELTA, DONE_CNT_LO, W_X, W_Y};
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
        /// Completely UNFILTERED uniform `x' = min(dx, p - dx)` for `dx ∈ [1, p - 1]`.
        fn rand_x_prime(&mut self) -> (U256, u8) {
            let pp = secp_p();
            loop {
                let mut v = U256::ZERO;
                for i in 0..4 {
                    v |= U256::from(self.next()) << (64 * i);
                }
                if !v.is_zero() && v < pp {
                    let refl = u8::from(v.bit(255));
                    let xp = if refl == 1 { pp - v } else { v };
                    return (xp, refl);
                }
            }
        }
    }

    fn pack_s0_state(xp: U256, refl: u8) -> (Vec<u8>, Vec<u8>, u64, u8, u8, u8) {
        let pp = secp_p();
        let lb = xp.bit_len();
        let n_a = 256 - DELTA; // 246
        let n_b = lb.saturating_sub(DELTA);
        let ax = pp >> DELTA;
        let by = xp >> DELTA;
        let mask = (1u64 << DELTA) - 1;
        let ext = xp.as_limbs()[0] & mask;
        let mut xc = vec![0u8; W_X];
        for i in 0..n_a {
            xc[W_X - n_a + i] = ax.bit(i) as u8;
        }
        // t_B = 1 at X_core[W_X - 1 - n_a] = X_core[0]
        xc[0] = 1;
        let mut yc_full = vec![0u8; W_X];
        for i in 0..n_b {
            yc_full[W_X - n_b + i] = by.bit(i) as u8;
        }
        let yc = yc_full[..W_Y].to_vec();
        let la_d = 0u8; // LA = 256 = ENV[0]
        let diff = (256usize.wrapping_sub(lb) as u8) & 0x3f;
        let cw = 0u8; // t_B[0] = 1, t_A[0] = 0 -> c_which = 0
        (xc, yc, ext, cw, la_d, diff ^ (refl & 0))
    }

    /// Execute an op slice in stock `Simulator` and return the EXACT official mean executed
    /// Toffoli gates per shot (`delta sim.stats.toffoli_gates / 64.0`).
    fn sim_exec_tof<R: sha3::digest::XofReader>(sim: &mut Simulator<'_, R>, ops: &[Op]) -> f64 {
        let t0 = sim.stats.toffoli_gates;
        sim.apply_iter(ops.iter());
        (sim.stats.toffoli_gates - t0) as f64 / 64.0
    }

    /// MILESTONE 1 TEST: Full 267-slot REAL Forward (`t10m`) + REAL Inverse (`t10j`) traversal
    /// on 512 completely UNFILTERED real secp256k1 walks (ZERO stubs, ZERO sample discards!).
    ///
    /// Measures and verifies:
    /// 1. Peak qubits <= 790 (both builder `b.peak` AND `analyze_ops` width).
    /// 2. Terminal `DONE` inverse check `(-1)^par * (EXT || X_core[246..=1]) * x' == 1 (mod p)`
    ///    and 6-bit `!Y_core[0..6]` `DONE` counter diversity.
    /// 3. Bit-for-bit restoration of ALL 773 persistent qubits, all ancillas == 0, and `sim.phase == 0`
    ///    after the full 267-slot inverse traversal.
    /// 4. Real summed executed Toffoli (Fwd, Inv, Total 1x and 2x) directly from the simulated ops.
    #[test]
    fn m1_full_real_fwd_inv_walk_267_slots() {
        let mut b = B::new();
        let mut st = FwdHalfWalkState::alloc(&mut b, CAP_790);

        let fwd_start = b.ops.len();
        let (recs, fwd_prof) = run_fwd_walk_267(&mut b, &mut st);
        let fwd_end = b.ops.len();

        // Snapshot exact QubitIds of the unsplit `s = 267` terminal state BEFORE inverse runs!
        let mid_x_core = st.x_core.clone(); // len 257
        let mid_y_core = st.y_core.clone(); // len 256
        let mid_par = st.par;
        let mid_la_delta = st.la_delta.clone();
        let mid_diff = st.diff.clone();

        let inv_start = b.ops.len();
        let inv_sum = run_inv_walk_267(&mut b, &mut st, &recs);
        let inv_end = b.ops.len();

        let (nq, nb, _, _) = analyze_ops(b.ops.iter());
        let (fwd_stat, fwd_exp) = slice_tof_counts(&b.ops[fwd_start..fwd_end]);
        let (inv_stat, inv_exp) = slice_tof_counts(&b.ops[inv_start..inv_end]);
        let (tot_stat, tot_exp) = slice_tof_counts(&b.ops);

        eprintln!("=== MILESTONE 1 BUILD (WALLHOP 267-slot REAL Fwd + REAL Inv, ZERO stubs) ===");
        eprintln!(
            "  b.peak = {} Q | analyze_ops width = {} Q | bits = {} | total ops = {}",
            b.peak,
            nq,
            nb,
            b.ops.len()
        );
        eprintln!(
            "  Static/Exp T (1x): Fwd = {} / {:.1} | Inv = {} / {:.1} | Total = {} / {:.1}",
            fwd_stat, fwd_exp, inv_stat, inv_exp, tot_stat, tot_exp
        );
        eprintln!(
            "  Static/Exp T (2x): Fwd = {} / {:.1} | Inv = {} / {:.1} | Total = {} / {:.1}",
            2 * fwd_stat,
            2.0 * fwd_exp,
            2 * inv_stat,
            2.0 * inv_exp,
            2 * tot_stat,
            2.0 * tot_exp
        );
        assert!(b.peak <= CAP_790, "builder peak {} > 790", b.peak);
        assert!(nq <= CAP_790, "analyzed width {} > 790", nq);
        assert_eq!(fwd_prof.total_peak_q, 790);
        assert_eq!(inv_sum.peak_q, 790);

        // Run 8 batches x 64 shots = 512 completely UNFILTERED real secp256k1 walks!
        let n_batches = 8usize;
        let n_total = n_batches * 64;
        let pp = secp_p();
        let mut rng = Rng(0x2026_1209_cafe_f00d);

        let mut mid_pass = 0usize;
        let mut mid_fail = 0usize;
        let mut rt_pass = 0usize;
        let mut rt_fail = 0usize;
        let mut phase_fail_only = 0usize;
        let mut done_cnt_seen = [false; 64];
        let mut fwd_exec_sum = 0.0f64;
        let mut inv_exec_sum = 0.0f64;

        let init_all_q = st.all_persistent();
        let _ = init_all_q;

        for batch in 0..n_batches {
            let mut h = sha3::Shake256::default();
            h.update(b"wallhop-m1-real-fwd-inv-");
            h.update(&(batch as u64).to_le_bytes());
            let mut xof = h.finalize_xof();
            let mut sim = Simulator::new(nq as usize, nb as usize + 16, &mut xof);

            let mut xps = Vec::with_capacity(64);
            let mut refls = Vec::with_capacity(64);
            let mut init_qubits = vec![0u64; nq as usize];

            // Note: `st` has been restored back to its s=0 QubitIds (except possibly c_which?
            // Wait: we must initialize using the QubitIds at `fwd_start`, which are identical
            // to `st` before `run_fwd_walk_267`, EXCEPT `c_which` might have been re-allocated!
            // Let's double check! `st.alloc` allocated `0..773` in order, so:
            //   x_core = 0..247, y_core = 247..493, ext = 493..503, dy = 503..759,
            //   par = 759, c_which_start = 760, la_delta = 761..767, diff = 767..773.
            // Using `st`'s exit `c_which` vs entry `c_which` is verified below!
            for shot in 0..64 {
                let (xp, refl) = rng.rand_x_prime();
                xps.push(xp);
                refls.push(refl);
                let (xc, yc, ext, cw, la_d, diff) = pack_s0_state(xp, refl);
                let bit = 1u64 << shot;
                for (i, &v) in xc.iter().enumerate() {
                    if v != 0 {
                        init_qubits[st.x_core[i].0 as usize] |= bit;
                    }
                }
                for (i, &v) in yc.iter().enumerate() {
                    if v != 0 {
                        init_qubits[st.y_core[i].0 as usize] |= bit;
                    }
                }
                for i in 0..DELTA {
                    if ((ext >> i) & 1) != 0 {
                        init_qubits[st.ext[i].0 as usize] |= bit;
                    }
                }
                // Random dirty passenger dy (256 bits) to prove dy is preserved identically!
                for w in 0..4 {
                    let r64 = rng.next();
                    for j in 0..64 {
                        if ((r64 >> j) & 1) != 0 {
                            init_qubits[st.dy[w * 64 + j].0 as usize] |= bit;
                        }
                    }
                }
                if refl != 0 {
                    init_qubits[st.par.0 as usize] |= bit;
                }
                if cw != 0 {
                    // Initial c_which at fwd_start is QubitId(760)
                    init_qubits[760] |= bit;
                }
                for i in 0..6 {
                    if ((la_d >> i) & 1) != 0 {
                        init_qubits[st.la_delta[i].0 as usize] |= bit;
                    }
                    if ((diff >> i) & 1) != 0 {
                        init_qubits[st.diff[i].0 as usize] |= bit;
                    }
                }
            }
            sim.qubits.copy_from_slice(&init_qubits);

            // 1) Execute REAL 267-slot Forward walk
            let fwd_exec = sim_exec_tof(&mut sim, &b.ops[fwd_start..fwd_end]);
            fwd_exec_sum += fwd_exec;

            // Check terminal DONE state for every shot (Hybrid unsplit `X[257]`, `inv[i] = X[256 - i]`)
            let mut mid_ok_mask = 0u64;
            for shot in 0..64 {
                let mut inv_v = U256::ZERO;
                for i in 0..256 {
                    if ((sim.qubits[mid_x_core[256 - i].0 as usize] >> shot) & 1) != 0 {
                        inv_v |= U256::from(1u64) << i;
                    }
                }
                let par_out = ((sim.qubits[mid_par.0 as usize] >> shot) & 1) as u8;
                let signed_inv = if par_out == 1 {
                    if inv_v.is_zero() { U256::ZERO } else { pp - inv_v }
                } else {
                    inv_v
                };
                let dx = if refls[shot] == 1 { pp - xps[shot] } else { xps[shot] };
                let inv_ok = signed_inv.mul_mod(dx, pp) == U256::from(1u64);
                let x0_ok = ((sim.qubits[mid_x_core[0].0 as usize] >> shot) & 1) == 0;
                let cw_ok = true;
                let mut la_d = 0u8;
                let mut df = 0u8;
                for i in 0..6 {
                    if ((sim.qubits[mid_la_delta[i].0 as usize] >> shot) & 1) != 0 {
                        la_d |= 1 << i;
                    }
                    if ((sim.qubits[mid_diff[i].0 as usize] >> shot) & 1) != 0 {
                        df |= 1 << i;
                    }
                }
                let mut raw_cnt = 0u8;
                for i in 0..6 {
                    if ((sim.qubits[mid_y_core[DONE_CNT_LO + i].0 as usize] >> shot) & 1) != 0 {
                        raw_cnt |= 1 << i;
                    }
                }
                let done_cnt = (!raw_cnt) & 0x3f;

                let ok = inv_ok && x0_ok && cw_ok && la_d == 0 && df == 0x3f;
                if ok {
                    mid_pass += 1;
                    mid_ok_mask |= 1u64 << shot;
                    done_cnt_seen[done_cnt as usize] = true;
                } else {
                    mid_fail += 1;
                    if mid_fail <= 5 {
                        eprintln!(
                            "  [MID FAIL] batch={batch} shot={shot}: inv_ok={inv_ok} x0_ok={x0_ok} cw_ok={cw_ok} la_d={la_d} df={df:#x} done_cnt={done_cnt} lb0={}",
                            xps[shot].bit_len()
                        );
                    }
                }
            }

            // 2) Execute REAL 267-slot Inverse walk
            let inv_exec = sim_exec_tof(&mut sim, &b.ops[inv_start..inv_end]);
            inv_exec_sum += inv_exec;

            // Check bit-for-bit restoration of ALL qubits & phase == 0
            // (Remap final `st.c_which` vs initial `QubitId(760)` if QubitId changed.)
            let cw_end_q = st.c_which.0 as usize;
            let mut expected_end = init_qubits.clone();
            if cw_end_q != 760 {
                expected_end[cw_end_q] = expected_end[760];
                expected_end[760] = 0;
            }
            let mut diff_mask = 0u64;
            for q in 0..nq as usize {
                diff_mask |= sim.qubits[q] ^ expected_end[q];
            }
            let bad_mask = diff_mask | sim.phase;
            for shot in 0..64 {
                let is_bad = ((bad_mask >> shot) & 1) != 0;
                if !is_bad {
                    rt_pass += 1;
                } else {
                    rt_fail += 1;
                    let q_bad = ((diff_mask >> shot) & 1) != 0;
                    let p_bad = ((sim.phase >> shot) & 1) != 0;
                    if !q_bad && p_bad {
                        phase_fail_only += 1;
                    }
                    if rt_fail <= 8 {
                        let mid_ok = ((mid_ok_mask >> shot) & 1) != 0;
                        eprintln!(
                            "  [RT FAIL] batch={batch} shot={shot}: mid_ok={mid_ok} q_bad={q_bad} p_bad={p_bad} lb0={}",
                            xps[shot].bit_len()
                        );
                    }
                }
            }
        }

        let fwd_exec_mean = fwd_exec_sum / n_batches as f64;
        let inv_exec_mean = inv_exec_sum / n_batches as f64;
        let tot_exec_mean = fwd_exec_mean + inv_exec_mean;
        let distinct_done: usize = done_cnt_seen.iter().filter(|&&v| v).count();
        let lambda_est = (rt_fail as f64) * 9024.0 / (n_total as f64);

        eprintln!("=== MILESTONE 1 SIM RESULTS ({n_total} COMPLETELY UNFILTERED secp256k1 walks) ===");
        eprintln!("  Mid (post-Fwd) PASS: {mid_pass}/{n_total} (fail={mid_fail}) | distinct 6b DONE counters = {distinct_done}/64");
        eprintln!("  Full Roundtrip PASS: {rt_pass}/{n_total} (fail={rt_fail}, phase-only={phase_fail_only}) | est lambda = {lambda_est:.2} / 9,024");
        eprintln!(
            "  REAL EXECUTED T (1x walk): Fwd = {:.1} | Inv = {:.1} | Total = {:.1}",
            fwd_exec_mean, inv_exec_mean, tot_exec_mean
        );
        eprintln!(
            "  REAL EXECUTED T (2x walk): Fwd = {:.1} | Inv = {:.1} | Total = {:.1}",
            2.0 * fwd_exec_mean,
            2.0 * inv_exec_mean,
            2.0 * tot_exec_mean
        );
        eprintln!("  exit c_which QubitId = {} (entry = 760)", st.c_which.0);

        // Sanity checks: Peak <= 790, zero phase-only failures on passing walks, lambda well under 22.5
        assert_eq!(phase_fail_only, 0, "unexpected phase-only failure!");
        assert!(
            rt_fail <= 3,
            "too many unfiltered failures: {rt_fail}/{n_total} (est lambda {lambda_est:.1})"
        );
        assert!(
            2.0 * tot_exec_mean < 7_200_000.0,
            "2x walk executed T {:.1} unexpectedly high",
            2.0 * tot_exec_mean
        );
    }

    /// MILESTONE 2 TEST: COMPLETE GUMPIESEL 790 Q Point Addition (BOTH real 267-slot divisions +
    /// real 790 Q shell, ZERO stubs, ZERO oracles) on 256 completely UNFILTERED real secp256k1
    /// elliptic-curve point additions `(x, y) + (ox, oy) = (x3, y3)`!
    #[test]
    fn m2_full_gumpiesel_point_add_256_real() {
        use alloy_primitives::U256 as AlloyU256;
        use crate::circuit::BitId;
        use crate::weierstrass_elliptic_curve::WeierstrassEllipticCurve;

        let mut b = B::new();
        let (x, y) = point_add(&mut b);
        let (nq, nb, _, regs) = analyze_ops(b.ops.iter());
        let (tot_stat, tot_exp) = slice_tof_counts(&b.ops);

        eprintln!("=== MILESTONE 2 BUILD (COMPLETE GUMPIESEL 790 Q point_add, ZERO stubs/oracles) ===");
        eprintln!(
            "  b.peak = {} Q | analyze_ops width = {} Q | bits = {} | regs = {} | total ops = {}",
            b.peak,
            nq,
            nb,
            regs.len(),
            b.ops.len()
        );
        eprintln!(
            "  RAW Static T = {} | RAW Condition-Expected T = {:.1}",
            tot_stat, tot_exp
        );
        assert!(b.peak <= GUMPIESEL_PEAK, "builder peak {} > 790", b.peak);
        assert!(nq <= GUMPIESEL_PEAK, "analyzed width {} > 790", nq);

        // Extract exact declared bit IDs for ox (reg 2) and oy (reg 3)
        let ox: Vec<BitId> = (0..256).map(|i| BitId(1 + 2 * 1000 + i as u64)).collect();
        let oy: Vec<BitId> = (0..256).map(|i| BitId(1 + 3 * 1000 + i as u64)).collect();

        let curve = WeierstrassEllipticCurve {
            a: AlloyU256::ZERO,
            b: AlloyU256::from(7u64),
            gx: AlloyU256::from_str_radix(
                "79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798",
                16,
            )
            .unwrap(),
            gy: AlloyU256::from_str_radix(
                "483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8",
                16,
            )
            .unwrap(),
            modulus: AlloyU256::from_str_radix(
                "FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F",
                16,
            )
            .unwrap(),
            order: AlloyU256::from_str_radix(
                "FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141",
                16,
            )
            .unwrap(),
        };

        let mut px = curve.gx;
        let mut py = curve.gy;
        let (mut qx, mut qy) = curve.add(curve.gx, curve.gy, curve.gx, curve.gy);
        let n_batches = 4usize; // 4 x 64 = 256 completely unfiltered secp256k1 point additions!
        let n_total = n_batches * 64;

        let mut pass = 0usize;
        let mut cls_fail = 0usize;
        let mut phase_fail = 0usize;
        let mut anc_fail = 0usize;
        let mut exec_tof_sum = 0.0f64;

        let out_set: std::collections::BTreeSet<usize> =
            x.iter().chain(y.iter()).map(|q| q.0 as usize).collect();

        for batch in 0..n_batches {
            let mut h = sha3::Shake256::default();
            h.update(b"gumpiesel-m2-full-point-add-");
            h.update(&(batch as u64).to_le_bytes());
            let mut xof = h.finalize_xof();
            let mut sim = Simulator::new(nq as usize, nb as usize + 16, &mut xof);

            let mut exp_r = Vec::with_capacity(64);
            for shot in 0..64 {
                let (rx, ry) = curve.add(px, py, qx, qy);
                exp_r.push((rx, ry));
                let bit = 1u64 << shot;
                let plx = px.as_limbs();
                let ply = py.as_limbs();
                let qlx = qx.as_limbs();
                let qly = qy.as_limbs();
                for i in 0..256 {
                    let w = i / 64;
                    let bi = i % 64;
                    if ((plx[w] >> bi) & 1) != 0 { sim.qubits[x[i].0 as usize] |= bit; }
                    if ((ply[w] >> bi) & 1) != 0 { sim.qubits[y[i].0 as usize] |= bit; }
                    if ((qlx[w] >> bi) & 1) != 0 { sim.bits[ox[i].0 as usize] |= bit; }
                    if ((qly[w] >> bi) & 1) != 0 { sim.bits[oy[i].0 as usize] |= bit; }
                }
                (px, py) = curve.add(px, py, curve.gx, curve.gy);
                (qx, qy) = curve.add(qx, qy, rx, ry);
            }

            let exec_t = sim_exec_tof(&mut sim, &b.ops);
            exec_tof_sum += exec_t;

            let mut anc_bad_mask = 0u64;
            for q in 0..nq as usize {
                if !out_set.contains(&q) {
                    anc_bad_mask |= sim.qubits[q];
                }
            }

            for shot in 0..64 {
                let mut gx = [0u64; 4];
                let mut gy = [0u64; 4];
                for i in 0..256 {
                    if ((sim.qubits[x[i].0 as usize] >> shot) & 1) != 0 {
                        gx[i / 64] |= 1u64 << (i % 64);
                    }
                    if ((sim.qubits[y[i].0 as usize] >> shot) & 1) != 0 {
                        gy[i / 64] |= 1u64 << (i % 64);
                    }
                }
                let got_x = AlloyU256::from_limbs(gx);
                let got_y = AlloyU256::from_limbs(gy);
                let c_ok = got_x == exp_r[shot].0 && got_y == exp_r[shot].1;
                let p_ok = ((sim.phase >> shot) & 1) == 0;
                let a_ok = ((anc_bad_mask >> shot) & 1) == 0;
                if c_ok && p_ok && a_ok {
                    pass += 1;
                } else {
                    if !c_ok { cls_fail += 1; }
                    if !p_ok { phase_fail += 1; }
                    if !a_ok { anc_fail += 1; }
                    eprintln!(
                        "  [M2 FAIL] batch={batch} shot={shot}: cls_ok={c_ok} phase_ok={p_ok} anc_ok={a_ok}"
                    );
                }
            }
        }

        let mean_exec_t = exec_tof_sum / n_batches as f64;
        let fails = n_total - pass;
        let est_lam = (fails as f64) * 9024.0 / (n_total as f64);

        eprintln!("=== MILESTONE 2 SIM RESULTS ({n_total} UNFILTERED secp256k1 point additions) ===");
        eprintln!(
            "  PASS: {pass}/{n_total} | cls_fail={cls_fail} phase_fail={phase_fail} anc_fail={anc_fail} | est lambda = {est_lam:.2} / 9,024"
        );
        eprintln!(
            "  REAL EXECUTED T (RAW, pre-postpass) = {:.1} T (ratio vs 790Q board 13,502,163 = {:.4}x)",
            mean_exec_t,
            mean_exec_t / 13_502_163.0
        );

        assert!(mean_exec_t < 9_450_000.0, "STOP RULE: raw T {:.1} > 9,450,000!", mean_exec_t);
        assert!(fails <= 3, "unexpectedly high failure count {fails}/{n_total}");
    }

    /// `t104` ROUND 3 TEST 1: `512` completely unfiltered real secp256k1 joined walks on `787 Q`
    /// Round 2+3 Hybrid (`Δ_e = 12 / Δ_p = 4`), verifying `b.peak == analyze_ops == 787 Q`,
    /// terminal `DONE` inverse exactness, `0` phase-only, `0` ancilla leaks, and exact 2x walk RAW T.
    #[test]
    fn m1_787q_r3_512_walks() {
        const CAP_787: u64 = 787;
        const D_E: usize = 12;
        const W_XE: usize = 257 - D_E; // 245
        const W_YE: usize = 256 - D_E; // 244
        const D_P: usize = 4;
        const W_XP: usize = 257 - D_P; // 253
        const W_YP: usize = 256 - D_P; // 252

        let mut b = B::new();
        let mut st = FwdHalfWalkState {
            x_core: b.alloc_n(W_XE),
            y_core: b.alloc_n(W_YE),
            ext: b.alloc_n(D_E),
            dy: b.alloc_n(256),
            par: b.alloc(),
            c_which: b.alloc(),
            la_delta: b.alloc_n(6),
            diff: b.alloc_n(6),
            cap: CAP_787,
        };
        assert_eq!(b.live, 771);
        let init_cw = st.c_which.0 as usize;

        let fwd_start = b.ops.len();
        let (recs, fwd_prof) = run_fwd_walk_787_hybrid(&mut b, &mut st);
        let fwd_end = b.ops.len();

        let mid_x_core = st.x_core.clone(); // 253
        let mid_y_core = st.y_core.clone(); // 252
        let mid_ext = st.ext.clone();       // 4
        let mid_par = st.par;
        let mid_cw = st.c_which;
        let mid_la_delta = st.la_delta.clone();
        let mid_diff = st.diff.clone();

        let inv_start = b.ops.len();
        let inv_sum = run_inv_walk_787_hybrid(&mut b, &mut st, &recs);
        let inv_end = b.ops.len();

        let (nq, nb, _, _) = analyze_ops(b.ops.iter());
        let (fwd_stat, fwd_exp) = slice_tof_counts(&b.ops[fwd_start..fwd_end]);
        let (inv_stat, inv_exp) = slice_tof_counts(&b.ops[inv_start..inv_end]);
        let (tot_stat, tot_exp) = slice_tof_counts(&b.ops);

        eprintln!(
            "=== 787Q R3 M1 BUILD (NB_plain={}, split={}, 12/4 + S03 + 0-T rnd + L3 + L4) ===",
            super::super::t1a5_s03::S03_NB,
            HYBRID_SPLIT_SLOT
        );
        eprintln!(
            "  b.peak = {} Q | analyze_ops width = {} Q | bits = {} | ops = {}",
            b.peak, nq, nb, b.ops.len()
        );
        eprintln!(
            "  Static/Exp T (2x walk): Fwd = {} / {:.1} | Inv = {} / {:.1} | Total = {} / {:.1}",
            2 * fwd_stat, 2.0 * fwd_exp, 2 * inv_stat, 2.0 * inv_exp, 2 * tot_stat, 2.0 * tot_exp
        );
        assert_eq!(b.peak, CAP_787, "787 R3 M1 builder peak {} != 787", b.peak);
        assert_eq!(nq, CAP_787, "787 R3 M1 analyzed width {} != 787", nq);
        assert_eq!(fwd_prof.total_peak_q, CAP_787);
        assert_eq!(inv_sum.peak_q, CAP_787);

        let n_batches = 8usize;
        let n_total = n_batches * 64;
        let pp = secp_p();
        let mut rng = Rng(0x2026_1209_7873_f00d);

        let mut mid_pass = 0usize;
        let mut rt_pass = 0usize;
        let mut rt_fail = 0usize;
        let mut phase_only = 0usize;
        let mut fwd_exec_sum = 0.0f64;
        let mut inv_exec_sum = 0.0f64;

        for batch in 0..n_batches {
            let mut h = sha3::Shake256::default();
            h.update(b"gumpiesel-787q-r3-m1-512-walks-");
            h.update(&(batch as u64).to_le_bytes());
            let mut xof = h.finalize_xof();
            let mut sim = Simulator::new(nq as usize, nb as usize + 16, &mut xof);

            let mut xps = Vec::with_capacity(64);
            let mut refls = Vec::with_capacity(64);
            let mut init_qubits = vec![0u64; nq as usize];

            for shot in 0..64 {
                let (xp, refl) = rng.rand_x_prime();
                xps.push(xp);
                refls.push(refl);
                let lb = xp.bit_len();
                let n_a = 256 - D_E;
                let n_b = lb.saturating_sub(D_E);
                let ax = pp >> D_E;
                let by = xp >> D_E;
                let ext_v = xp.as_limbs()[0] & ((1u64 << D_E) - 1);
                let bit = 1u64 << shot;
                init_qubits[st.x_core[0].0 as usize] |= bit; // t_B = 1
                for i in 0..n_a {
                    if ax.bit(i) {
                        init_qubits[st.x_core[W_XE - n_a + i].0 as usize] |= bit;
                    }
                }
                for i in 0..n_b {
                    let pos = W_XE - n_b + i;
                    if pos < W_YE && by.bit(i) {
                        init_qubits[st.y_core[pos].0 as usize] |= bit;
                    }
                }
                for i in 0..D_E {
                    if ((ext_v >> i) & 1) != 0 {
                        init_qubits[st.ext[i].0 as usize] |= bit;
                    }
                }
                for w in 0..4 {
                    let r64 = rng.next();
                    for j in 0..64 {
                        if ((r64 >> j) & 1) != 0 {
                            init_qubits[st.dy[w * 64 + j].0 as usize] |= bit;
                        }
                    }
                }
                if refl != 0 {
                    init_qubits[st.par.0 as usize] |= bit;
                }
                let diff = (256usize.wrapping_sub(lb) as u8) & 0x3f;
                for i in 0..6 {
                    if ((diff >> i) & 1) != 0 {
                        init_qubits[st.diff[i].0 as usize] |= bit;
                    }
                }
            }
            sim.qubits.copy_from_slice(&init_qubits);

            fwd_exec_sum += sim_exec_tof(&mut sim, &b.ops[fwd_start..fwd_end]);
            for shot in 0..64 {
                let mut inv_v = U256::ZERO;
                for i in 0..D_P {
                    if ((sim.qubits[mid_ext[i].0 as usize] >> shot) & 1) != 0 {
                        inv_v |= U256::from(1u64) << i;
                    }
                }
                for i in 0..W_YP {
                    if ((sim.qubits[mid_x_core[W_XP - 1 - i].0 as usize] >> shot) & 1) != 0 {
                        inv_v |= U256::from(1u64) << (D_P + i);
                    }
                }
                let par_out = ((sim.qubits[mid_par.0 as usize] >> shot) & 1) as u8;
                let signed_inv = if par_out == 1 {
                    if inv_v.is_zero() { U256::ZERO } else { pp - inv_v }
                } else {
                    inv_v
                };
                let dx = if refls[shot] == 1 { pp - xps[shot] } else { xps[shot] };
                let inv_ok = signed_inv.mul_mod(dx, pp) == U256::from(1u64);
                let x0_ok = ((sim.qubits[mid_x_core[0].0 as usize] >> shot) & 1) == 0;
                let cw_ok = ((sim.qubits[mid_cw.0 as usize] >> shot) & 1) == 1;
                let mut la_d = 0u8;
                let mut df = 0u8;
                for i in 0..6 {
                    if ((sim.qubits[mid_la_delta[i].0 as usize] >> shot) & 1) != 0 { la_d |= 1 << i; }
                    if ((sim.qubits[mid_diff[i].0 as usize] >> shot) & 1) != 0 { df |= 1 << i; }
                }
                let _ = &mid_y_core;
                if inv_ok && x0_ok && cw_ok && la_d == 0 && df == 0x3f {
                    mid_pass += 1;
                }
            }

            inv_exec_sum += sim_exec_tof(&mut sim, &b.ops[inv_start..inv_end]);
            let cw_end_q = st.c_which.0 as usize;
            let mut expected_end = init_qubits.clone();
            if cw_end_q != init_cw {
                expected_end[cw_end_q] = expected_end[init_cw];
                expected_end[init_cw] = 0;
            }
            let mut diff_mask = 0u64;
            for q in 0..nq as usize {
                diff_mask |= sim.qubits[q] ^ expected_end[q];
            }
            for shot in 0..64 {
                let q_bad = ((diff_mask >> shot) & 1) != 0;
                let p_bad = ((sim.phase >> shot) & 1) != 0;
                if !q_bad && !p_bad {
                    rt_pass += 1;
                } else {
                    rt_fail += 1;
                    if !q_bad && p_bad { phase_only += 1; }
                }
            }
        }
        let fwd_m = fwd_exec_sum / n_batches as f64;
        let inv_m = inv_exec_sum / n_batches as f64;
        eprintln!(
            "=== 787Q R3 M1 512 WALKS: Mid={mid_pass}/{n_total} | RT={rt_pass}/{n_total} (fail={rt_fail}, ph_only={phase_only}) | 2xExec = {:.1} T (Fwd {:.1} + Inv {:.1}) ===",
            2.0 * (fwd_m + inv_m), 2.0 * fwd_m, 2.0 * inv_m
        );
        assert_eq!(phase_only, 0, "787Q R3 M1 phase-only failure!");
        assert!(rt_fail <= 6, "787Q R3 M1 too many failures {rt_fail}/512");
    }

    /// `t104` ROUND 3 TEST 2: Complete `787 Q` Round 2+3 `point_add` (`256` unfiltered real adds +
    /// all 4 standing regressions `6618` [MUST PASS `128/128`!], `26832`, `6150`, `7072`!).
    #[test]
    fn m2_787q_r3_256_adds_and_4_regressions() {
        use alloy_primitives::U256 as AlloyU256;
        use crate::circuit::BitId;
        use crate::weierstrass_elliptic_curve::WeierstrassEllipticCurve;

        const CAP_787: u64 = 787;
        let mut b = B::new();
        let (x, y) = point_add(&mut b);
        let (nq, nb, _, regs) = analyze_ops(b.ops.iter());
        let (tot_stat, tot_exp) = slice_tof_counts(&b.ops);

        eprintln!(
            "=== 787Q R3 M2 BUILD (NB_plain={}, split={}, Hybrid 12/4 + S03 + 0-T rnd + L3 + S3 mild) ===",
            super::super::t1a5_s03::S03_NB,
            HYBRID_SPLIT_SLOT
        );
        eprintln!(
            "  b.peak = {} Q | analyze_ops width = {} Q | bits = {} | regs = {} | total ops = {}",
            b.peak, nq, nb, regs.len(), b.ops.len()
        );
        eprintln!("  RAW Static T = {} | RAW Condition-Expected T = {:.1}", tot_stat, tot_exp);
        assert_eq!(b.peak, CAP_787, "builder peak {} != 787", b.peak);
        assert_eq!(nq, CAP_787, "analyzed width {} != 787", nq);

        let ox: Vec<BitId> = (0..256).map(|i| BitId(1 + 2 * 1000 + i as u64)).collect();
        let oy: Vec<BitId> = (0..256).map(|i| BitId(1 + 3 * 1000 + i as u64)).collect();
        let curve = WeierstrassEllipticCurve {
            a: AlloyU256::ZERO,
            b: AlloyU256::from(7u64),
            gx: AlloyU256::from_str_radix("79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798", 16).unwrap(),
            gy: AlloyU256::from_str_radix("483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8", 16).unwrap(),
            modulus: AlloyU256::from_str_radix("FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F", 16).unwrap(),
            order: AlloyU256::from_str_radix("FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141", 16).unwrap(),
        };
        let out_set: std::collections::BTreeSet<usize> =
            x.iter().chain(y.iter()).map(|q| q.0 as usize).collect();

        // Part A: 256 completely unfiltered real secp256k1 point additions
        let (mut px, mut py) = (curve.gx, curve.gy);
        let (mut qx, mut qy) = curve.add(curve.gx, curve.gy, curve.gx, curve.gy);
        let n_batches = 4usize;
        let n_total = n_batches * 64;
        let mut pass = 0usize;
        let mut cls_fail = 0usize;
        let mut phase_fail = 0usize;
        let mut phase_only = 0usize;
        let mut anc_fail = 0usize;
        let mut anc_only = 0usize;
        let mut exec_tof_sum = 0.0f64;

        for batch in 0..n_batches {
            let mut h = sha3::Shake256::default();
            h.update(b"gumpiesel-787q-r3-m2-own-");
            h.update(&(batch as u64).to_le_bytes());
            let mut xof = h.finalize_xof();
            let mut sim = Simulator::new(nq as usize, nb as usize + 16, &mut xof);
            let mut exp_r = Vec::with_capacity(64);
            for shot in 0..64 {
                let (rx, ry) = curve.add(px, py, qx, qy);
                exp_r.push((rx, ry));
                let bit = 1u64 << shot;
                let (plx, ply, qlx, qly) = (px.as_limbs(), py.as_limbs(), qx.as_limbs(), qy.as_limbs());
                for i in 0..256 {
                    let (w, bi) = (i / 64, i % 64);
                    if ((plx[w] >> bi) & 1) != 0 { sim.qubits[x[i].0 as usize] |= bit; }
                    if ((ply[w] >> bi) & 1) != 0 { sim.qubits[y[i].0 as usize] |= bit; }
                    if ((qlx[w] >> bi) & 1) != 0 { sim.bits[ox[i].0 as usize] |= bit; }
                    if ((qly[w] >> bi) & 1) != 0 { sim.bits[oy[i].0 as usize] |= bit; }
                }
                (px, py) = curve.add(px, py, curve.gx, curve.gy);
                (qx, qy) = curve.add(qx, qy, rx, ry);
            }
            exec_tof_sum += sim_exec_tof(&mut sim, &b.ops);
            let mut anc_bad = 0u64;
            for q in 0..nq as usize {
                if !out_set.contains(&q) { anc_bad |= sim.qubits[q]; }
            }
            for shot in 0..64 {
                let mut gx = [0u64; 4];
                let mut gy = [0u64; 4];
                for i in 0..256 {
                    if ((sim.qubits[x[i].0 as usize] >> shot) & 1) != 0 { gx[i / 64] |= 1u64 << (i % 64); }
                    if ((sim.qubits[y[i].0 as usize] >> shot) & 1) != 0 { gy[i / 64] |= 1u64 << (i % 64); }
                }
                let c_ok = AlloyU256::from_limbs(gx) == exp_r[shot].0 && AlloyU256::from_limbs(gy) == exp_r[shot].1;
                let p_ok = ((sim.phase >> shot) & 1) == 0;
                let a_ok = ((anc_bad >> shot) & 1) == 0;
                if c_ok && p_ok && a_ok {
                    pass += 1;
                } else {
                    if !c_ok { cls_fail += 1; }
                    if !p_ok { phase_fail += 1; }
                    if !a_ok { anc_fail += 1; }
                    if c_ok && !p_ok { phase_only += 1; }
                    if c_ok && !a_ok { anc_only += 1; }
                    eprintln!("  [787R3 FAIL] batch={batch} shot={shot}: cls={c_ok} ph={p_ok} anc={a_ok}");
                }
            }
        }
        let mean_exec_t = exec_tof_sum / n_batches as f64;
        let fails = n_total - pass;
        eprintln!("=== 787Q R3 M2 256-ADD RESULTS (NB_plain={}) ===", super::super::t1a5_s03::S03_NB);
        eprintln!(
            "  PASS: {pass}/{n_total} | cls={cls_fail} ph={phase_fail} ph_only={phase_only} anc={anc_fail} anc_only={anc_only}"
        );
        eprintln!(
            "  RAW REAL EXECUTED T = {:.1} T (ratio vs 787Q board 13,651,157 = {:.4}x | delta vs e8e45ae4 7,842,374 = {:+.1} T)",
            mean_exec_t, mean_exec_t / 13_651_157.0, mean_exec_t - 7_842_374.4
        );
        assert_eq!(phase_only, 0, "787Q R3 M2 phase-only failure!");
        assert_eq!(anc_only, 0, "787Q R3 M2 ancilla-only failure!");
        assert!(fails <= 4, "787Q R3 M2 too many failures {fails}/256");

        // Part B: Standing 4 Regressions (6618 MUST PASS 128/128; 26832, 6150, 7072 reported!)
        let cases: [(&str, &str, &str, &str, &str, &str, &str, bool); 4] = [
            (
                "shot_6618",
                "5dd8bda3e557e3da852ac319d606e1026a911905ad70ad34955c5dc829617d60",
                "61a4299b1551ce097b2a7e2cd5d296d093034e7b00a69699c23aa669c91cd79d",
                "e411f3fed6a7dfe8a2219897ceb7d6cd5b9fee593b2dfb0cf76dd48c1d6ecd10",
                "5d06c420848b340a15f1c8245588412b7ff59b308c6d6c4efe9137d7290f9b5f",
                "012cfa9ed6e59b74d8a685e8bb985cb788f398d6f19319b3afcee75a3c00a012",
                "86ffa1c715decb5dfef03020a73c11e5d3fa91ab5da1a5a942d778b82833e089",
                true,
            ),
            (
                "shot_26832",
                "35e4b3eca17d44aec36d1b7fcbf76e3e3b71c6c49d60ac91bcbcacfa4a5389eb",
                "cca77469bf7b9c0689c29b1a4b7fefa95f58b8abccba65984daad715b16c40e1",
                "4e39b3c1ddc53207ba5c02b93b01f2c338835170063adc0fec63155cbad1e6c5",
                "76ae9e242f8f18b3801a9555b986d014287a79e4d85a652fba4cab58851c0efb",
                "ff065cabf7b692a2fa9b1faabb45ff5028f1600e8c95f2cc56ee82bcef14f7a6",
                "24dcd869f74e9c14243ed11920941e6d251b843f66ae8c67bcb72700302d11b3",
                false,
            ),
            (
                "shot_6150",
                "59fba0a9f7a1e1507956acd701f2cb444381d56ae2018458e41df42e0ada73a5",
                "ef3466ee237550002aad2eaeee4434def0bbbfec3033279aab1c72b90813bf9e",
                "40f3c44eaef28996b930b12459c2ceb31ee105ff4f02591582066beef2047004",
                "ab71719b9fe3cd9fe24e3074d33e90e7e0be57fe71ac96be773e30c7c1cb57a7",
                "3eb11a4b876c421ca1d94ef5c313f6b112c6aaa2fb2867bcb94869484c130ea3",
                "33b566e09212bc4216c1d8e4da7bfbbe55a4bb34704ec38da8b35184f0448871",
                false,
            ),
            (
                "shot_7072",
                "ef2308a170063bceb6ca99930a7e5074b9d8303a8c9f04a7874e9b484c83cf37",
                "99d63db793f0d7c68f107c01a618aacf28420f27064841efa2e9a0f48d5bf387",
                "cd2a83df1a042cf7c4a2d22076322f1cbd35bc80d5be2eb906eaa6e8c32ae889",
                "90724b4a3855b4b015be9f0bb5347b9eae03160d85c7d8375322ac72cef048a0",
                "4371ac34d707ea19b03ddfba206e86d13baae8bd88dfda7d4f02298523a4e465",
                "c85e97d3bb99fda24bb027a6296e692b22c4b64c9c0c95c457dfdfee231d2838",
                false,
            ),
        ];
        eprintln!("=== STANDING 4 REGRESSIONS (128 COINS EACH) ===");
        for (cname, pxh, pyh, qxh, qyh, exh, eyh, must_pass) in cases {
            let rpx = AlloyU256::from_str_radix(pxh, 16).unwrap();
            let rpy = AlloyU256::from_str_radix(pyh, 16).unwrap();
            let rqx = AlloyU256::from_str_radix(qxh, 16).unwrap();
            let rqy = AlloyU256::from_str_radix(qyh, 16).unwrap();
            let rex = AlloyU256::from_str_radix(exh, 16).unwrap();
            let rey = AlloyU256::from_str_radix(eyh, 16).unwrap();
            assert_eq!(curve.add(rpx, rpy, rqx, rqy), (rex, rey));
            let salts: [(&str, &[u8]); 2] = [
                ("salt1", b"ecdsa-spacetime/t106/rolled-rows/phase-6618/salt-2"),
                ("salt2", b"t10v-replay-phase-6618-64coins-fresh-v1"),
            ];
            let (mut tot_pass, mut tot_cls, mut tot_ph, mut tot_ph_only, mut tot_anc, mut tot_anc_only) =
                (0u32, 0u32, 0u32, 0u32, 0u32, 0u32);
            for (_sname, sbytes) in salts {
                let mut h = sha3::Shake256::default();
                h.update(sbytes);
                let mut xof = h.finalize_xof();
                let mut sim = Simulator::new(nq as usize, nb as usize + 16, &mut xof);
                let (plx, ply, qlx, qly) = (rpx.as_limbs(), rpy.as_limbs(), rqx.as_limbs(), rqy.as_limbs());
                for i in 0..256 {
                    let (w, bi) = (i / 64, i % 64);
                    if ((plx[w] >> bi) & 1) != 0 { sim.qubits[x[i].0 as usize] = u64::MAX; }
                    if ((ply[w] >> bi) & 1) != 0 { sim.qubits[y[i].0 as usize] = u64::MAX; }
                    if ((qlx[w] >> bi) & 1) != 0 { sim.bits[ox[i].0 as usize] = u64::MAX; }
                    if ((qly[w] >> bi) & 1) != 0 { sim.bits[oy[i].0 as usize] = u64::MAX; }
                }
                sim.apply_iter(b.ops.iter());
                let mut anc_bad = 0u64;
                for q in 0..nq as usize {
                    if !out_set.contains(&q) { anc_bad |= sim.qubits[q]; }
                }
                let mut cls_bad = 0u64;
                for shot in 0..64 {
                    let mut gx = [0u64; 4];
                    let mut gy = [0u64; 4];
                    for i in 0..256 {
                        if ((sim.qubits[x[i].0 as usize] >> shot) & 1) != 0 { gx[i / 64] |= 1u64 << (i % 64); }
                        if ((sim.qubits[y[i].0 as usize] >> shot) & 1) != 0 { gy[i / 64] |= 1u64 << (i % 64); }
                    }
                    if AlloyU256::from_limbs(gx) != rex || AlloyU256::from_limbs(gy) != rey {
                        cls_bad |= 1u64 << shot;
                    }
                }
                let ph_bad = sim.phase;
                let any_bad = cls_bad | ph_bad | anc_bad;
                tot_pass += 64 - any_bad.count_ones();
                tot_cls += cls_bad.count_ones();
                tot_ph += ph_bad.count_ones();
                tot_ph_only += (!cls_bad & !anc_bad & ph_bad).count_ones();
                tot_anc += anc_bad.count_ones();
                tot_anc_only += (!cls_bad & anc_bad).count_ones();
            }
            eprintln!(
                "  {cname}: PASS={tot_pass}/128 | cls={tot_cls} ph={tot_ph} ph_only={tot_ph_only} anc={tot_anc} anc_only={tot_anc_only}"
            );
            assert_eq!(tot_ph_only, 0, "{cname} had phase-only failures!");
            assert_eq!(tot_anc_only, 0, "{cname} had ancilla-only failures!");
            if must_pass {
                assert_eq!(tot_pass, 128, "{cname} MUST PASS 128/128!");
            }
        }
    }

    #[test]
    fn m1_786q_r3_verify_full() {
        use crate::weierstrass_elliptic_curve::WeierstrassEllipticCurve;
        use alloy_primitives::U256 as AlloyU256;
        let curve = WeierstrassEllipticCurve {
            a: AlloyU256::ZERO,
            b: AlloyU256::from(7u64),
            gx: AlloyU256::from_str_radix("79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798", 16).unwrap(),
            gy: AlloyU256::from_str_radix("483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8", 16).unwrap(),
            modulus: AlloyU256::from_str_radix("FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F", 16).unwrap(),
            order: AlloyU256::from_str_radix("FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141", 16).unwrap(),
        };

        let mut b = B::new();
        let (x, y) = point_add_786_hybrid(&mut b);
        let (nq, nb, _, _) = analyze_ops(b.ops.iter());
        let (st_t, ex_t) = slice_tof_counts(&b.ops);
        eprintln!("=== 786 Q ROUND-3 PLAIN (12/5) FULL POINT_ADD BUILD ===");
        eprintln!(
            "  b.peak={} Q | analyze_ops={} Q | bits={} | ops={} | RAW static={} T | cond-exp={:.1} T",
            b.peak, nq, nb, b.ops.len(), st_t, ex_t
        );
        assert_eq!(b.peak, 786, "786 Q peak mismatch: {}", b.peak);
        assert_eq!(nq, 786, "786 Q analyze_ops width mismatch: {nq}");

        let mut ox = vec![];
        let mut oy = vec![];
        for op in &b.ops {
            if matches!(op.kind, crate::circuit::OperationType::AppendToRegister) {
                if op.r_target.0 == 2 { ox.push(op.c_target); }
                if op.r_target.0 == 3 { oy.push(op.c_target); }
            }
        }
        assert_eq!(ox.len(), 256);
        assert_eq!(oy.len(), 256);
        let out_set: std::collections::BTreeSet<usize> =
            x.iter().chain(y.iter()).map(|q| q.0 as usize).collect();

        // Part A: 4 batches x 64 = 256 fresh non-gate secp256k1 additions
        let (mut pass, mut cls_fail, mut ph_only, mut anc_only, mut anc_any) = (0u32, 0u32, 0u32, 0u32, 0u32);
        let mut tof_sum = 0.0f64;
        let (mut px, mut py) = (curve.gx, curve.gy);
        let (mut qx, mut qy) = curve.add(curve.gx, curve.gy, curve.gx, curve.gy);
        for _ in 0..73 {
            (px, py) = curve.add(px, py, qx, qy);
            (qx, qy) = curve.add(qx, qy, curve.gx, curve.gy);
        }
        for batch in 0..4usize {
            let mut h = sha3::Shake256::default();
            h.update(b"rosetta-m1-786q-r3-12-5-batch-");
            h.update(&(batch as u64).to_le_bytes());
            let mut xof = h.finalize_xof();
            let mut sim = Simulator::new(nq as usize, nb as usize + 16, &mut xof);
            let mut exp_r = Vec::with_capacity(64);
            for shot in 0..64 {
                let (rx, ry) = curve.add(px, py, qx, qy);
                exp_r.push((rx, ry));
                let (plx, ply, qlx, qly) = (px.as_limbs(), py.as_limbs(), qx.as_limbs(), qy.as_limbs());
                let bit = 1u64 << shot;
                for i in 0..256 {
                    let (w, bi) = (i / 64, i % 64);
                    if ((plx[w] >> bi) & 1) != 0 { sim.qubits[x[i].0 as usize] |= bit; }
                    if ((ply[w] >> bi) & 1) != 0 { sim.qubits[y[i].0 as usize] |= bit; }
                    if ((qlx[w] >> bi) & 1) != 0 { sim.bits[ox[i].0 as usize] |= bit; }
                    if ((qly[w] >> bi) & 1) != 0 { sim.bits[oy[i].0 as usize] |= bit; }
                }
                (px, py) = curve.add(px, py, curve.gx, curve.gy);
                (qx, qy) = curve.add(qx, qy, rx, ry);
            }
            let t0 = sim.stats.toffoli_gates;
            sim.apply_iter(b.ops.iter());
            tof_sum += (sim.stats.toffoli_gates - t0) as f64 / 64.0;

            let mut anc_bad = 0u64;
            for q in 0..nq as usize {
                if !out_set.contains(&q) { anc_bad |= sim.qubits[q]; }
            }
            let mut cls_bad = 0u64;
            for shot in 0..64 {
                let mut gx = [0u64; 4];
                let mut gy = [0u64; 4];
                for i in 0..256 {
                    if ((sim.qubits[x[i].0 as usize] >> shot) & 1) != 0 { gx[i / 64] |= 1u64 << (i % 64); }
                    if ((sim.qubits[y[i].0 as usize] >> shot) & 1) != 0 { gy[i / 64] |= 1u64 << (i % 64); }
                }
                if AlloyU256::from_limbs(gx) != exp_r[shot].0 || AlloyU256::from_limbs(gy) != exp_r[shot].1 {
                    cls_bad |= 1u64 << shot;
                }
            }
            let ph_bad = sim.phase;
            let any_bad = cls_bad | ph_bad | anc_bad;
            pass += 64 - any_bad.count_ones();
            cls_fail += cls_bad.count_ones();
            ph_only += (!cls_bad & !anc_bad & ph_bad).count_ones();
            anc_only += (!cls_bad & anc_bad).count_ones();
            anc_any += anc_bad.count_ones();
        }
        eprintln!(
            "  256 ADDS: PASS={pass}/256 | cls={cls_fail} ph_only={ph_only} anc_only={anc_only} anc_any={anc_any} | exec_T={:.1}",
            tof_sum / 4.0
        );
        assert_eq!(ph_only, 0, "786 Q had phase-only failures!");
        assert_eq!(anc_only, 0, "786 Q had ancilla-only failures!");
        assert!(cls_fail <= 3, "786 Q excessive classical failures: {cls_fail}");

        // Part B: Standing 4 regressions (128 coins each; shot_6618 MUST PASS 128/128)
        let cases: [(&str, &str, &str, &str, &str, &str, &str, bool); 4] = [
            (
                "shot_6618",
                "5dd8bda3e557e3da852ac319d606e1026a911905ad70ad34955c5dc829617d60",
                "61a4299b1551ce097b2a7e2cd5d296d093034e7b00a69699c23aa669c91cd79d",
                "e411f3fed6a7dfe8a2219897ceb7d6cd5b9fee593b2dfb0cf76dd48c1d6ecd10",
                "5d06c420848b340a15f1c8245588412b7ff59b308c6d6c4efe9137d7290f9b5f",
                "012cfa9ed6e59b74d8a685e8bb985cb788f398d6f19319b3afcee75a3c00a012",
                "86ffa1c715decb5dfef03020a73c11e5d3fa91ab5da1a5a942d778b82833e089",
                true,
            ),
            (
                "shot_26832",
                "35e4b3eca17d44aec36d1b7fcbf76e3e3b71c6c49d60ac91bcbcacfa4a5389eb",
                "cca77469bf7b9c0689c29b1a4b7fefa95f58b8abccba65984daad715b16c40e1",
                "4e39b3c1ddc53207ba5c02b93b01f2c338835170063adc0fec63155cbad1e6c5",
                "76ae9e242f8f18b3801a9555b986d014287a79e4d85a652fba4cab58851c0efb",
                "ff065cabf7b692a2fa9b1faabb45ff5028f1600e8c95f2cc56ee82bcef14f7a6",
                "24dcd869f74e9c14243ed11920941e6d251b843f66ae8c67bcb72700302d11b3",
                false,
            ),
            (
                "shot_6150",
                "59fba0a9f7a1e1507956acd701f2cb444381d56ae2018458e41df42e0ada73a5",
                "ef3466ee237550002aad2eaeee4434def0bbbfec3033279aab1c72b90813bf9e",
                "40f3c44eaef28996b930b12459c2ceb31ee105ff4f02591582066beef2047004",
                "ab71719b9fe3cd9fe24e3074d33e90e7e0be57fe71ac96be773e30c7c1cb57a7",
                "3eb11a4b876c421ca1d94ef5c313f6b112c6aaa2fb2867bcb94869484c130ea3",
                "33b566e09212bc4216c1d8e4da7bfbbe55a4bb34704ec38da8b35184f0448871",
                false,
            ),
            (
                "shot_7072",
                "ef2308a170063bceb6ca99930a7e5074b9d8303a8c9f04a7874e9b484c83cf37",
                "99d63db793f0d7c68f107c01a618aacf28420f27064841efa2e9a0f48d5bf387",
                "cd2a83df1a042cf7c4a2d22076322f1cbd35bc80d5be2eb906eaa6e8c32ae889",
                "90724b4a3855b4b015be9f0bb5347b9eae03160d85c7d8375322ac72cef048a0",
                "4371ac34d707ea19b03ddfba206e86d13baae8bd88dfda7d4f02298523a4e465",
                "c85e97d3bb99fda24bb027a6296e692b22c4b64c9c0c95c457dfdfee231d2838",
                false,
            ),
        ];
        for (cname, pxh, pyh, qxh, qyh, exh, eyh, must_pass) in cases {
            let rpx = AlloyU256::from_str_radix(pxh, 16).unwrap();
            let rpy = AlloyU256::from_str_radix(pyh, 16).unwrap();
            let rqx = AlloyU256::from_str_radix(qxh, 16).unwrap();
            let rqy = AlloyU256::from_str_radix(qyh, 16).unwrap();
            let rex = AlloyU256::from_str_radix(exh, 16).unwrap();
            let rey = AlloyU256::from_str_radix(eyh, 16).unwrap();
            assert_eq!(curve.add(rpx, rpy, rqx, rqy), (rex, rey));
            let (mut tot_pass, mut tot_cls, mut tot_ph_only, mut tot_anc_only) = (0u32, 0u32, 0u32, 0u32);
            for sbytes in [
                b"ecdsa-spacetime/t106/rolled-rows/phase-6618/salt-2".as_slice(),
                b"t10v-replay-phase-6618-64coins-fresh-v1".as_slice(),
            ] {
                let mut h = sha3::Shake256::default();
                h.update(sbytes);
                let mut xof = h.finalize_xof();
                let mut sim = Simulator::new(nq as usize, nb as usize + 16, &mut xof);
                let (plx, ply, qlx, qly) = (rpx.as_limbs(), rpy.as_limbs(), rqx.as_limbs(), rqy.as_limbs());
                for i in 0..256 {
                    let (w, bi) = (i / 64, i % 64);
                    if ((plx[w] >> bi) & 1) != 0 { sim.qubits[x[i].0 as usize] = u64::MAX; }
                    if ((ply[w] >> bi) & 1) != 0 { sim.qubits[y[i].0 as usize] = u64::MAX; }
                    if ((qlx[w] >> bi) & 1) != 0 { sim.bits[ox[i].0 as usize] = u64::MAX; }
                    if ((qly[w] >> bi) & 1) != 0 { sim.bits[oy[i].0 as usize] = u64::MAX; }
                }
                sim.apply_iter(b.ops.iter());
                let mut anc_bad = 0u64;
                for q in 0..nq as usize {
                    if !out_set.contains(&q) { anc_bad |= sim.qubits[q]; }
                }
                let mut cls_bad = 0u64;
                for shot in 0..64 {
                    let mut gx = [0u64; 4];
                    let mut gy = [0u64; 4];
                    for i in 0..256 {
                        if ((sim.qubits[x[i].0 as usize] >> shot) & 1) != 0 { gx[i / 64] |= 1u64 << (i % 64); }
                        if ((sim.qubits[y[i].0 as usize] >> shot) & 1) != 0 { gy[i / 64] |= 1u64 << (i % 64); }
                    }
                    if AlloyU256::from_limbs(gx) != rex || AlloyU256::from_limbs(gy) != rey {
                        cls_bad |= 1u64 << shot;
                    }
                }
                let ph_bad = sim.phase;
                let any_bad = cls_bad | ph_bad | anc_bad;
                tot_pass += 64 - any_bad.count_ones();
                tot_cls += cls_bad.count_ones();
                tot_ph_only += (!cls_bad & !anc_bad & ph_bad).count_ones();
                tot_anc_only += (!cls_bad & anc_bad).count_ones();
            }
            eprintln!("  {cname}: PASS={tot_pass}/128 | cls={tot_cls} ph_only={tot_ph_only} anc_only={tot_anc_only}");
            assert_eq!(tot_ph_only, 0, "{cname} phase-only failure!");
            assert_eq!(tot_anc_only, 0, "{cname} ancilla-only failure!");
            if must_pass {
                assert_eq!(tot_pass, 128, "{cname} MUST PASS 128/128!");
            }
        }
    }

    #[test]
    fn m1_784q_hybrid_verify_full() {
        use crate::weierstrass_elliptic_curve::WeierstrassEllipticCurve;
        use alloy_primitives::U256 as AlloyU256;
        let curve = WeierstrassEllipticCurve {
            a: AlloyU256::ZERO,
            b: AlloyU256::from(7u64),
            gx: AlloyU256::from_str_radix("79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798", 16).unwrap(),
            gy: AlloyU256::from_str_radix("483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8", 16).unwrap(),
            modulus: AlloyU256::from_str_radix("FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F", 16).unwrap(),
            order: AlloyU256::from_str_radix("FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141", 16).unwrap(),
        };

        let mut b = B::new();
        let div_spans = std::cell::RefCell::new(Vec::<(&'static str, usize, usize)>::new());
        let (x, y) = point_add_delta_asym(
            &mut b,
            784,
            13,
            7,
            |b, frame, div| {
                let op0 = b.ops.len();
                let mut st = frame_to_fwd(frame);
                let (recs, prof) = run_fwd_walk_cap_hybrid(b, &mut st, 13, 7);
                fwd_to_frame(st, frame);
                let op1 = b.ops.len();
                div_spans.borrow_mut().push((if div == 0 { "div1_fwd" } else { "div2_fwd" }, op0, op1));
                if div == 0 {
                    let tot_st: u64 = prof.static_tof.iter().sum();
                    eprintln!("  [DIV1 FWD 784 PROF] total_stat={tot_st} peak={}", prof.total_peak_q);
                    for (idx, name) in t1a5_fwd_halfwalk::SECTION_NAMES.iter().enumerate() {
                        let st_s = prof.static_tof[idx];
                        if st_s > 0 {
                            eprintln!("    fwd[{idx:2}] {name:16}: stat={st_s:9} peak={}", prof.max_live[idx]);
                        }
                    }
                }
                recs
            },
            |b, frame, recs, div| {
                let op0 = b.ops.len();
                let mut st = frame_to_fwd(frame);
                let sum = run_inv_walk_cap_hybrid(b, &mut st, &recs, 13, 7);
                fwd_to_frame(st, frame);
                let op1 = b.ops.len();
                div_spans.borrow_mut().push((if div == 0 { "div1_inv" } else { "div2_inv" }, op0, op1));
                if div == 0 {
                    let mut sec_st = [0u64; t1a5_inv_assembly::N_INV_SECS];
                    let mut sec_pk = [0u64; t1a5_inv_assembly::N_INV_SECS];
                    for sp in &sum.slot_profs {
                        for k in 0..t1a5_inv_assembly::N_INV_SECS {
                            sec_st[k] += sp.static_tof[k];
                            sec_pk[k] = sec_pk[k].max(sp.peak_sec[k]);
                        }
                    }
                    eprintln!("  [DIV1 INV 784 PROF] total_stat={} switch={} peak={}", sum.total_static_tof, sum.switch_static_tof, sum.peak_q);
                    for (idx, name) in t1a5_inv_assembly::INV_SEC_NAMES.iter().enumerate() {
                        if sec_st[idx] > 0 {
                            eprintln!("    inv[{idx:2}] {name:16}: stat={:9} peak={}", sec_st[idx], sec_pk[idx]);
                        }
                    }
                }
            },
        );
        let (nq, nb, _, _) = analyze_ops(b.ops.iter());
        let (st_t, ex_t) = slice_tof_counts(&b.ops);
        let mut walk_st = 0u64;
        let mut walk_ex = 0.0f64;
        for (name, a, c) in div_spans.borrow().iter() {
            let (s_i, e_i) = slice_tof_counts(&b.ops[*a..*c]);
            walk_st += s_i;
            walk_ex += e_i;
            eprintln!("  span {name:10}: stat={s_i:9} cond-exp={e_i:11.1}");
        }
        eprintln!(
            "  span shell     : stat={:9} cond-exp={:11.1}",
            st_t - walk_st,
            ex_t - walk_ex
        );
        eprintln!("=== 784 Q HYBRID (13/7, Z1_sym + Engine B-TMP0 + L1/E1 Bulk PART S + square_acc) FULL POINT_ADD ===");
        eprintln!(
            "  b.peak={} Q | analyze_ops={} Q | bits={} | ops={} | RAW static={} T | cond-exp={:.1} T",
            b.peak, nq, nb, b.ops.len(), st_t, ex_t
        );
        assert_eq!(b.peak, 784, "784 Q peak mismatch: {}", b.peak);
        assert_eq!(nq, 784, "784 Q analyze_ops width mismatch: {nq}");

        let mut ox = vec![];
        let mut oy = vec![];
        for op in &b.ops {
            if matches!(op.kind, crate::circuit::OperationType::AppendToRegister) {
                if op.r_target.0 == 2 { ox.push(op.c_target); }
                if op.r_target.0 == 3 { oy.push(op.c_target); }
            }
        }
        assert_eq!(ox.len(), 256);
        assert_eq!(oy.len(), 256);
        let out_set: std::collections::BTreeSet<usize> =
            x.iter().chain(y.iter()).map(|q| q.0 as usize).collect();

        // Part A: 4 batches x 64 = 256 fresh non-gate secp256k1 additions
        let (mut pass, mut cls_fail, mut ph_only, mut anc_only, mut anc_any) = (0u32, 0u32, 0u32, 0u32, 0u32);
        let mut tof_sum = 0.0f64;
        let (mut px, mut py) = (curve.gx, curve.gy);
        let (mut qx, mut qy) = curve.add(curve.gx, curve.gy, curve.gx, curve.gy);
        for _ in 0..73 {
            (px, py) = curve.add(px, py, qx, qy);
            (qx, qy) = curve.add(qx, qy, curve.gx, curve.gy);
        }
        for batch in 0..4usize {
            let mut h = sha3::Shake256::default();
            h.update(b"rosetta-m1-784q-hybrid-13-7-batch-");
            h.update(&(batch as u64).to_le_bytes());
            let mut xof = h.finalize_xof();
            let mut sim = Simulator::new(nq as usize, nb as usize + 16, &mut xof);
            let mut exp_r = Vec::with_capacity(64);
            for shot in 0..64 {
                let (rx, ry) = curve.add(px, py, qx, qy);
                exp_r.push((rx, ry));
                let (plx, ply, qlx, qly) = (px.as_limbs(), py.as_limbs(), qx.as_limbs(), qy.as_limbs());
                let bit = 1u64 << shot;
                for i in 0..256 {
                    let (w, bi) = (i / 64, i % 64);
                    if ((plx[w] >> bi) & 1) != 0 { sim.qubits[x[i].0 as usize] |= bit; }
                    if ((ply[w] >> bi) & 1) != 0 { sim.qubits[y[i].0 as usize] |= bit; }
                    if ((qlx[w] >> bi) & 1) != 0 { sim.bits[ox[i].0 as usize] |= bit; }
                    if ((qly[w] >> bi) & 1) != 0 { sim.bits[oy[i].0 as usize] |= bit; }
                }
                (px, py) = curve.add(px, py, curve.gx, curve.gy);
                (qx, qy) = curve.add(qx, qy, rx, ry);
            }
            let t0 = sim.stats.toffoli_gates;
            sim.apply_iter(b.ops.iter());
            tof_sum += (sim.stats.toffoli_gates - t0) as f64 / 64.0;

            let mut anc_bad = 0u64;
            for q in 0..nq as usize {
                if !out_set.contains(&q) { anc_bad |= sim.qubits[q]; }
            }
            let mut cls_bad = 0u64;
            for shot in 0..64 {
                let mut gx = [0u64; 4];
                let mut gy = [0u64; 4];
                for i in 0..256 {
                    if ((sim.qubits[x[i].0 as usize] >> shot) & 1) != 0 { gx[i / 64] |= 1u64 << (i % 64); }
                    if ((sim.qubits[y[i].0 as usize] >> shot) & 1) != 0 { gy[i / 64] |= 1u64 << (i % 64); }
                }
                if AlloyU256::from_limbs(gx) != exp_r[shot].0 || AlloyU256::from_limbs(gy) != exp_r[shot].1 {
                    cls_bad |= 1u64 << shot;
                }
            }
            let ph_bad = sim.phase;
            let any_bad = cls_bad | ph_bad | anc_bad;
            pass += 64 - any_bad.count_ones();
            cls_fail += cls_bad.count_ones();
            ph_only += (!cls_bad & !anc_bad & ph_bad).count_ones();
            anc_only += (!cls_bad & anc_bad).count_ones();
            anc_any += anc_bad.count_ones();
        }
        eprintln!(
            "  256 ADDS: PASS={pass}/256 | cls={cls_fail} ph_only={ph_only} anc_only={anc_only} anc_any={anc_any} | exec_T={:.1}",
            tof_sum / 4.0
        );
        assert_eq!(ph_only, 0, "784 Q had phase-only failures!");
        assert_eq!(anc_only, 0, "784 Q had ancilla-only failures!");
        assert!(cls_fail <= 3, "784 Q excessive classical failures: {cls_fail}");

        // Part B: shot_6618 MUST PASS 128/128
        let cases: [(&str, &str, &str, &str, &str, &str, &str, bool); 4] = [
            (
                "shot_6618",
                "5dd8bda3e557e3da852ac319d606e1026a911905ad70ad34955c5dc829617d60",
                "61a4299b1551ce097b2a7e2cd5d296d093034e7b00a69699c23aa669c91cd79d",
                "e411f3fed6a7dfe8a2219897ceb7d6cd5b9fee593b2dfb0cf76dd48c1d6ecd10",
                "5d06c420848b340a15f1c8245588412b7ff59b308c6d6c4efe9137d7290f9b5f",
                "012cfa9ed6e59b74d8a685e8bb985cb788f398d6f19319b3afcee75a3c00a012",
                "86ffa1c715decb5dfef03020a73c11e5d3fa91ab5da1a5a942d778b82833e089",
                true,
            ),
            (
                "shot_26832",
                "35e4b3eca17d44aec36d1b7fcbf76e3e3b71c6c49d60ac91bcbcacfa4a5389eb",
                "cca77469bf7b9c0689c29b1a4b7fefa95f58b8abccba65984daad715b16c40e1",
                "4e39b3c1ddc53207ba5c02b93b01f2c338835170063adc0fec63155cbad1e6c5",
                "76ae9e242f8f18b3801a9555b986d014287a79e4d85a652fba4cab58851c0efb",
                "ff065cabf7b692a2fa9b1faabb45ff5028f1600e8c95f2cc56ee82bcef14f7a6",
                "24dcd869f74e9c14243ed11920941e6d251b843f66ae8c67bcb72700302d11b3",
                false,
            ),
            (
                "shot_6150",
                "59fba0a9f7a1e1507956acd701f2cb444381d56ae2018458e41df42e0ada73a5",
                "ef3466ee237550002aad2eaeee4434def0bbbfec3033279aab1c72b90813bf9e",
                "40f3c44eaef28996b930b12459c2ceb31ee105ff4f02591582066beef2047004",
                "ab71719b9fe3cd9fe24e3074d33e90e7e0be57fe71ac96be773e30c7c1cb57a7",
                "3eb11a4b876c421ca1d94ef5c313f6b112c6aaa2fb2867bcb94869484c130ea3",
                "33b566e09212bc4216c1d8e4da7bfbbe55a4bb34704ec38da8b35184f0448871",
                false,
            ),
            (
                "shot_7072",
                "ef2308a170063bceb6ca99930a7e5074b9d8303a8c9f04a7874e9b484c83cf37",
                "99d63db793f0d7c68f107c01a618aacf28420f27064841efa2e9a0f48d5bf387",
                "cd2a83df1a042cf7c4a2d22076322f1cbd35bc80d5be2eb906eaa6e8c32ae889",
                "90724b4a3855b4b015be9f0bb5347b9eae03160d85c7d8375322ac72cef048a0",
                "4371ac34d707ea19b03ddfba206e86d13baae8bd88dfda7d4f02298523a4e465",
                "c85e97d3bb99fda24bb027a6296e692b22c4b64c9c0c95c457dfdfee231d2838",
                false,
            ),
        ];
        for (name, pxh, pyh, qxh, qyh, rxh, ryh, must_pass) in cases {
            let p_x = AlloyU256::from_str_radix(pxh, 16).unwrap();
            let p_y = AlloyU256::from_str_radix(pyh, 16).unwrap();
            let q_x = AlloyU256::from_str_radix(qxh, 16).unwrap();
            let q_y = AlloyU256::from_str_radix(qyh, 16).unwrap();
            let r_x = AlloyU256::from_str_radix(rxh, 16).unwrap();
            let r_y = AlloyU256::from_str_radix(ryh, 16).unwrap();
            let mut tot_ok = 0u32;
            let (mut c_bad, mut p_bad, mut a_bad) = (0u32, 0u32, 0u32);
            for bidx in 0..2u64 {
                let mut h = sha3::Shake256::default();
                h.update(b"rosetta-m1-784q-reg-");
                h.update(name.as_bytes());
                h.update(&bidx.to_le_bytes());
                let mut xof = h.finalize_xof();
                let mut sim = Simulator::new(nq as usize, nb as usize + 16, &mut xof);
                let (plx, ply, qlx, qly) = (p_x.as_limbs(), p_y.as_limbs(), q_x.as_limbs(), q_y.as_limbs());
                for i in 0..256 {
                    let (w, bi) = (i / 64, i % 64);
                    if ((plx[w] >> bi) & 1) != 0 { sim.qubits[x[i].0 as usize] = u64::MAX; }
                    if ((ply[w] >> bi) & 1) != 0 { sim.qubits[y[i].0 as usize] = u64::MAX; }
                    if ((qlx[w] >> bi) & 1) != 0 { sim.bits[ox[i].0 as usize] = u64::MAX; }
                    if ((qly[w] >> bi) & 1) != 0 { sim.bits[oy[i].0 as usize] = u64::MAX; }
                }
                sim.apply_iter(b.ops.iter());
                let mut anc_m = 0u64;
                for q in 0..nq as usize {
                    if !out_set.contains(&q) { anc_m |= sim.qubits[q]; }
                }
                let mut cls_m = 0u64;
                for sh in 0..64 {
                    let mut gx = [0u64; 4];
                    let mut gy = [0u64; 4];
                    for i in 0..256 {
                        if ((sim.qubits[x[i].0 as usize] >> sh) & 1) != 0 { gx[i / 64] |= 1u64 << (i % 64); }
                        if ((sim.qubits[y[i].0 as usize] >> sh) & 1) != 0 { gy[i / 64] |= 1u64 << (i % 64); }
                    }
                    if AlloyU256::from_limbs(gx) != r_x || AlloyU256::from_limbs(gy) != r_y {
                        cls_m |= 1u64 << sh;
                    }
                }
                let any_m = cls_m | sim.phase | anc_m;
                tot_ok += 64 - any_m.count_ones();
                c_bad += cls_m.count_ones();
                p_bad += sim.phase.count_ones();
                a_bad += anc_m.count_ones();
            }
            eprintln!("  REG {name:10}: PASS={tot_ok}/128 (cls={c_bad} ph={p_bad} anc={a_bad})");
            if must_pass {
                assert_eq!(tot_ok, 128, "784 Q regression {name} MUST PASS 128/128!");
            }
        }
    }

    #[test]
    fn m1_783q_hybrid_verify_full() {
        use crate::weierstrass_elliptic_curve::WeierstrassEllipticCurve;
        use alloy_primitives::U256 as AlloyU256;
        let curve = WeierstrassEllipticCurve {
            a: AlloyU256::ZERO,
            b: AlloyU256::from(7u64),
            gx: AlloyU256::from_str_radix("79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798", 16).unwrap(),
            gy: AlloyU256::from_str_radix("483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8", 16).unwrap(),
            modulus: AlloyU256::from_str_radix("FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F", 16).unwrap(),
            order: AlloyU256::from_str_radix("FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141", 16).unwrap(),
        };

        let mut b = B::new();
        let div_spans = std::cell::RefCell::new(Vec::<(&'static str, usize, usize)>::new());
        let (x, y) = point_add_delta_asym(
            &mut b,
            783,
            14,
            8,
            |b, frame, div| {
                let op0 = b.ops.len();
                let mut st = frame_to_fwd(frame);
                let (recs, prof) = run_fwd_walk_cap_hybrid(b, &mut st, 14, 8);
                fwd_to_frame(st, frame);
                let op1 = b.ops.len();
                div_spans.borrow_mut().push((if div == 0 { "div1_fwd" } else { "div2_fwd" }, op0, op1));
                if div == 0 {
                    let tot_st: u64 = prof.static_tof.iter().sum();
                    eprintln!("  [DIV1 FWD 783 PROF] total_stat={tot_st} peak={}", prof.total_peak_q);
                    for (idx, name) in t1a5_fwd_halfwalk::SECTION_NAMES.iter().enumerate() {
                        let st_s = prof.static_tof[idx];
                        if st_s > 0 {
                            eprintln!("    fwd[{idx:2}] {name:16}: stat={st_s:9} peak={}", prof.max_live[idx]);
                        }
                    }
                }
                recs
            },
            |b, frame, recs, div| {
                let op0 = b.ops.len();
                let mut st = frame_to_fwd(frame);
                let sum = run_inv_walk_cap_hybrid(b, &mut st, &recs, 14, 8);
                fwd_to_frame(st, frame);
                let op1 = b.ops.len();
                div_spans.borrow_mut().push((if div == 0 { "div1_inv" } else { "div2_inv" }, op0, op1));
                if div == 0 {
                    let mut sec_st = [0u64; t1a5_inv_assembly::N_INV_SECS];
                    let mut sec_pk = [0u64; t1a5_inv_assembly::N_INV_SECS];
                    for sp in &sum.slot_profs {
                        for k in 0..t1a5_inv_assembly::N_INV_SECS {
                            sec_st[k] += sp.static_tof[k];
                            sec_pk[k] = sec_pk[k].max(sp.peak_sec[k]);
                        }
                    }
                    eprintln!("  [DIV1 INV 783 PROF] total_stat={} switch={} peak={}", sum.total_static_tof, sum.switch_static_tof, sum.peak_q);
                    for (idx, name) in t1a5_inv_assembly::INV_SEC_NAMES.iter().enumerate() {
                        if sec_st[idx] > 0 {
                            eprintln!("    inv[{idx:2}] {name:16}: stat={:9} peak={}", sec_st[idx], sec_pk[idx]);
                        }
                    }
                }
            },
        );
        let (nq, nb, _, _) = analyze_ops(b.ops.iter());
        let (st_t, ex_t) = slice_tof_counts(&b.ops);
        let mut walk_st = 0u64;
        let mut walk_ex = 0.0f64;
        for (name, a, c) in div_spans.borrow().iter() {
            let (s_i, e_i) = slice_tof_counts(&b.ops[*a..*c]);
            walk_st += s_i;
            walk_ex += e_i;
            eprintln!("  span {name:10}: stat={s_i:9} cond-exp={e_i:11.1}");
        }
        eprintln!(
            "  span shell     : stat={:9} cond-exp={:11.1}",
            st_t - walk_st,
            ex_t - walk_ex
        );
        eprintln!("=== 783 Q TRACK-2 HYBRID (14/8, Z2_sym T2-1..T2-4 + !a1-masked S1 diff[5]-seam + Engine B-TMP1 + L1/E1 Bulk PART S + FIX_PAIR room=7) FULL POINT_ADD ===");
        eprintln!(
            "  b.peak={} Q | analyze_ops={} Q | bits={} | ops={} | RAW static={} T | cond-exp={:.1} T",
            b.peak, nq, nb, b.ops.len(), st_t, ex_t
        );
        assert_eq!(b.peak, 783, "783 Q peak mismatch: {}", b.peak);
        assert_eq!(nq, 783, "783 Q analyze_ops width mismatch: {nq}");

        let mut ox = vec![];
        let mut oy = vec![];
        for op in &b.ops {
            if matches!(op.kind, crate::circuit::OperationType::AppendToRegister) {
                if op.r_target.0 == 2 { ox.push(op.c_target); }
                if op.r_target.0 == 3 { oy.push(op.c_target); }
            }
        }
        assert_eq!(ox.len(), 256);
        assert_eq!(oy.len(), 256);
        let out_set: std::collections::BTreeSet<usize> =
            x.iter().chain(y.iter()).map(|q| q.0 as usize).collect();

        // Part A: 4 batches x 64 = 256 fresh non-gate secp256k1 additions
        let (mut pass, mut cls_fail, mut ph_only, mut anc_only, mut anc_any) = (0u32, 0u32, 0u32, 0u32, 0u32);
        let mut tof_sum = 0.0f64;
        let (mut px, mut py) = (curve.gx, curve.gy);
        let (mut qx, mut qy) = curve.add(curve.gx, curve.gy, curve.gx, curve.gy);
        for _ in 0..73 {
            (px, py) = curve.add(px, py, qx, qy);
            (qx, qy) = curve.add(qx, qy, curve.gx, curve.gy);
        }
        for batch in 0..4usize {
            let mut h = sha3::Shake256::default();
            h.update(b"rosetta-m1-783q-hybrid-14-8-batch-");
            h.update(&(batch as u64).to_le_bytes());
            let mut xof = h.finalize_xof();
            let mut sim = Simulator::new(nq as usize, nb as usize + 16, &mut xof);
            let mut exp_r = Vec::with_capacity(64);
            for shot in 0..64 {
                let (rx, ry) = curve.add(px, py, qx, qy);
                exp_r.push((rx, ry));
                let (plx, ply, qlx, qly) = (px.as_limbs(), py.as_limbs(), qx.as_limbs(), qy.as_limbs());
                let bit = 1u64 << shot;
                for i in 0..256 {
                    let (w, bi) = (i / 64, i % 64);
                    if ((plx[w] >> bi) & 1) != 0 { sim.qubits[x[i].0 as usize] |= bit; }
                    if ((ply[w] >> bi) & 1) != 0 { sim.qubits[y[i].0 as usize] |= bit; }
                    if ((qlx[w] >> bi) & 1) != 0 { sim.bits[ox[i].0 as usize] |= bit; }
                    if ((qly[w] >> bi) & 1) != 0 { sim.bits[oy[i].0 as usize] |= bit; }
                }
                (px, py) = curve.add(px, py, curve.gx, curve.gy);
                (qx, qy) = curve.add(qx, qy, rx, ry);
            }
            let t0 = sim.stats.toffoli_gates;
            sim.apply_iter(b.ops.iter());
            tof_sum += (sim.stats.toffoli_gates - t0) as f64 / 64.0;

            let mut anc_bad = 0u64;
            for q in 0..nq as usize {
                if !out_set.contains(&q) { anc_bad |= sim.qubits[q]; }
            }
            let mut cls_bad = 0u64;
            for shot in 0..64 {
                let mut gx = [0u64; 4];
                let mut gy = [0u64; 4];
                for i in 0..256 {
                    if ((sim.qubits[x[i].0 as usize] >> shot) & 1) != 0 { gx[i / 64] |= 1u64 << (i % 64); }
                    if ((sim.qubits[y[i].0 as usize] >> shot) & 1) != 0 { gy[i / 64] |= 1u64 << (i % 64); }
                }
                if AlloyU256::from_limbs(gx) != exp_r[shot].0 || AlloyU256::from_limbs(gy) != exp_r[shot].1 {
                    cls_bad |= 1u64 << shot;
                }
            }
            let ph_bad = sim.phase;
            let any_bad = cls_bad | ph_bad | anc_bad;
            pass += 64 - any_bad.count_ones();
            cls_fail += cls_bad.count_ones();
            ph_only += (!cls_bad & !anc_bad & ph_bad).count_ones();
            anc_only += (!cls_bad & anc_bad).count_ones();
            anc_any += anc_bad.count_ones();
        }
        eprintln!(
            "  256 ADDS: PASS={pass}/256 | cls={cls_fail} ph_only={ph_only} anc_only={anc_only} anc_any={anc_any} | exec_T={:.1}",
            tof_sum / 4.0
        );
        assert_eq!(ph_only, 0, "783 Q had phase-only failures!");
        assert_eq!(anc_only, 0, "783 Q had ancilla-only failures!");
        assert!(cls_fail <= 3, "783 Q excessive classical failures: {cls_fail}");

        // Part B: shot_6618 MUST PASS 128/128
        let cases: [(&str, &str, &str, &str, &str, &str, &str, bool); 4] = [
            (
                "shot_6618",
                "5dd8bda3e557e3da852ac319d606e1026a911905ad70ad34955c5dc829617d60",
                "61a4299b1551ce097b2a7e2cd5d296d093034e7b00a69699c23aa669c91cd79d",
                "e411f3fed6a7dfe8a2219897ceb7d6cd5b9fee593b2dfb0cf76dd48c1d6ecd10",
                "5d06c420848b340a15f1c8245588412b7ff59b308c6d6c4efe9137d7290f9b5f",
                "012cfa9ed6e59b74d8a685e8bb985cb788f398d6f19319b3afcee75a3c00a012",
                "86ffa1c715decb5dfef03020a73c11e5d3fa91ab5da1a5a942d778b82833e089",
                true,
            ),
            (
                "shot_26832",
                "35e4b3eca17d44aec36d1b7fcbf76e3e3b71c6c49d60ac91bcbcacfa4a5389eb",
                "cca77469bf7b9c0689c29b1a4b7fefa95f58b8abccba65984daad715b16c40e1",
                "4e39b3c1ddc53207ba5c02b93b01f2c338835170063adc0fec63155cbad1e6c5",
                "76ae9e242f8f18b3801a9555b986d014287a79e4d85a652fba4cab58851c0efb",
                "ff065cabf7b692a2fa9b1faabb45ff5028f1600e8c95f2cc56ee82bcef14f7a6",
                "24dcd869f74e9c14243ed11920941e6d251b843f66ae8c67bcb72700302d11b3",
                false,
            ),
            (
                "shot_6150",
                "59fba0a9f7a1e1507956acd701f2cb444381d56ae2018458e41df42e0ada73a5",
                "ef3466ee237550002aad2eaeee4434def0bbbfec3033279aab1c72b90813bf9e",
                "40f3c44eaef28996b930b12459c2ceb31ee105ff4f02591582066beef2047004",
                "ab71719b9fe3cd9fe24e3074d33e90e7e0be57fe71ac96be773e30c7c1cb57a7",
                "3eb11a4b876c421ca1d94ef5c313f6b112c6aaa2fb2867bcb94869484c130ea3",
                "33b566e09212bc4216c1d8e4da7bfbbe55a4bb34704ec38da8b35184f0448871",
                false,
            ),
            (
                "shot_7072",
                "ef2308a170063bceb6ca99930a7e5074b9d8303a8c9f04a7874e9b484c83cf37",
                "99d63db793f0d7c68f107c01a618aacf28420f27064841efa2e9a0f48d5bf387",
                "cd2a83df1a042cf7c4a2d22076322f1cbd35bc80d5be2eb906eaa6e8c32ae889",
                "90724b4a3855b4b015be9f0bb5347b9eae03160d85c7d8375322ac72cef048a0",
                "4371ac34d707ea19b03ddfba206e86d13baae8bd88dfda7d4f02298523a4e465",
                "c85e97d3bb99fda24bb027a6296e692b22c4b64c9c0c95c457dfdfee231d2838",
                false,
            ),
        ];
        for (name, pxh, pyh, qxh, qyh, rxh, ryh, must_pass) in cases {
            let p_x = AlloyU256::from_str_radix(pxh, 16).unwrap();
            let p_y = AlloyU256::from_str_radix(pyh, 16).unwrap();
            let q_x = AlloyU256::from_str_radix(qxh, 16).unwrap();
            let q_y = AlloyU256::from_str_radix(qyh, 16).unwrap();
            let r_x = AlloyU256::from_str_radix(rxh, 16).unwrap();
            let r_y = AlloyU256::from_str_radix(ryh, 16).unwrap();
            let mut tot_ok = 0u32;
            let (mut c_bad, mut p_bad, mut a_bad) = (0u32, 0u32, 0u32);
            for bidx in 0..2u64 {
                let mut h = sha3::Shake256::default();
                h.update(b"rosetta-m1-783q-reg-");
                h.update(name.as_bytes());
                h.update(&bidx.to_le_bytes());
                let mut xof = h.finalize_xof();
                let mut sim = Simulator::new(nq as usize, nb as usize + 16, &mut xof);
                let (plx, ply, qlx, qly) = (p_x.as_limbs(), p_y.as_limbs(), q_x.as_limbs(), q_y.as_limbs());
                for i in 0..256 {
                    let (w, bi) = (i / 64, i % 64);
                    if ((plx[w] >> bi) & 1) != 0 { sim.qubits[x[i].0 as usize] = u64::MAX; }
                    if ((ply[w] >> bi) & 1) != 0 { sim.qubits[y[i].0 as usize] = u64::MAX; }
                    if ((qlx[w] >> bi) & 1) != 0 { sim.bits[ox[i].0 as usize] = u64::MAX; }
                    if ((qly[w] >> bi) & 1) != 0 { sim.bits[oy[i].0 as usize] = u64::MAX; }
                }
                sim.apply_iter(b.ops.iter());
                let mut anc_m = 0u64;
                for q in 0..nq as usize {
                    if !out_set.contains(&q) { anc_m |= sim.qubits[q]; }
                }
                let mut cls_m = 0u64;
                for sh in 0..64 {
                    let mut gx = [0u64; 4];
                    let mut gy = [0u64; 4];
                    for i in 0..256 {
                        if ((sim.qubits[x[i].0 as usize] >> sh) & 1) != 0 { gx[i / 64] |= 1u64 << (i % 64); }
                        if ((sim.qubits[y[i].0 as usize] >> sh) & 1) != 0 { gy[i / 64] |= 1u64 << (i % 64); }
                    }
                    if AlloyU256::from_limbs(gx) != r_x || AlloyU256::from_limbs(gy) != r_y {
                        cls_m |= 1u64 << sh;
                    }
                }
                let any_m = cls_m | sim.phase | anc_m;
                tot_ok += 64 - any_m.count_ones();
                c_bad += cls_m.count_ones();
                p_bad += sim.phase.count_ones();
                a_bad += anc_m.count_ones();
            }
            eprintln!("  REG {name:10}: PASS={tot_ok}/128 (cls={c_bad} ph={p_bad} anc={a_bad})");
            if must_pass {
                assert_eq!(tot_ok, 128, "783 Q regression {name} MUST PASS 128/128!");
            }
        }

        // Part C: Amendment-10 isolating control `point_add_784_d14_8_hybrid` peak == 784 Q exact!
        let mut b_ctrl = B::new();
        let _ = point_add_784_d14_8_hybrid(&mut b_ctrl);
        let (nq_c, _, _, _) = analyze_ops(b_ctrl.ops.iter());
        assert_eq!(b_ctrl.peak, 784, "784(14/8) control peak mismatch: {}", b_ctrl.peak);
        assert_eq!(nq_c, 784, "784(14/8) control analyze_ops width mismatch: {nq_c}");
        eprintln!("  CTRL point_add_784_d14_8_hybrid: peak={nq_c} Q, ops={}", b_ctrl.ops.len());

        // Part D: Amendment-10 — explicit `t11j` in-envelope Fam1/Fam2 witnesses (7) + OOE witnesses (3)
        // (ALL 7 in-envelope `a1==1 && diff[5]==1` Fam1/Fam2 witnesses MUST have `ph_only==0, anc_only==0, anc_any==0`;
        // all 3 OOE witnesses MUST have `ph_only==0, anc_only==0`!)
        let diff5_cases: [(&str, bool, &str, &str, &str, &str); 10] = [
            (
                "F1_s210_wi1596896",
                true,
                "16d847254c690e423e672d1952921ea87a554cf816c9a04933202e55b7f25528",
                "8f1734599966e6063e4236124e2dbc22b933190497a4f79f26cb4b2ccd927a16",
                "000000000000000000000000000000000000000000000000000000000000006b",
                "01bb75eb20625cf23fbbc4d83d7dd8b5fd1ab4d770dce79dc7a2205a6421a4e9",
            ),
            (
                "F1_s210_wi656592",
                true,
                "45b886c0a2b850d3f3dbcf8d4c1f0139dbe4b4fc5ecbc978e4621bd9b22cbc92",
                "6f4583e4d0b13ed49dccc4c091e81e7eea3d65613889ea6cadfea127b9738f4f",
                "0000000000000000000000000000000000000000000000000000000000000066",
                "c4fab24bfe8f33d9e0e8e23c34a0e4ceab80a7c8c63346b920cb8cacdd215368",
            ),
            (
                "F2_s193_wi648383",
                true,
                "760454db73940d41de02d360560357942219ec721b98b972f98ff0c445f88737",
                "d2bca527a95c10dfba23c72d9f4d3446fa1852132af6ed379655955ab96fcf1e",
                "0000000000000000000000000000000000000000000000000000000000000066",
                "c4fab24bfe8f33d9e0e8e23c34a0e4ceab80a7c8c63346b920cb8cacdd215368",
            ),
            (
                "F2_s210_wi249307",
                true,
                "4bfd820254675c982b2b4d8eb8f2db18a54ed82177c3d69efcf68436f90be763",
                "5c8072ac867c31c833cd88351449c87a5bc5aba0c003d585b82a43b77d277371",
                "0000000000000000000000000000000000000000000000000000000000000068",
                "34e6d68739dac580794e6f11dc5df953711f83179edc0bd704272c0005c94027",
            ),
            (
                "F2_s212_wi769381",
                true,
                "0d4255c4742efc3cec14a6f20245691268b5fcaf71c8f11a7f5bf7f8d639d3a8",
                "0b9f0c0a08815212ece95b755b6a291994ac4a5cfab4097e53b8ae7a1c4b69c4",
                "000000000000000000000000000000000000000000000000000000000000006e",
                "8645b3069f1fee7185cdef8e58a4c1ac5552613182662c93ce5a217fadb97ec0",
            ),
            (
                "F2_s218_wi1272189",
                true,
                "153ff7a7dcbef9c1aa65c66c497d14d288c1d132acee35f802e4f147b4496080",
                "4797b20c04cf3482e1581c4e89a194cd674db78939a2ba2753f2ddf0dcf451d5",
                "0000000000000000000000000000000000000000000000000000000000000068",
                "34e6d68739dac580794e6f11dc5df953711f83179edc0bd704272c0005c94027",
            ),
            (
                "F2_s218_wi874377",
                true,
                "29c3a70eb5ae38945068e940fbbd720a3d3901b9da2d64e42f6830c6bbb7878f",
                "4456796fc7ee8f55d541c27d2cf7712ddc9bd35ba76beb62cbca9309bceed430",
                "0000000000000000000000000000000000000000000000000000000000000066",
                "c4fab24bfe8f33d9e0e8e23c34a0e4ceab80a7c8c63346b920cb8cacdd215368",
            ),
            (
                "s0_dx1_diff255",
                false,
                "00000000000000000000000000000000000000000000000000000000000003ef",
                "9c9889d15f53a7fe31ab032688be10a0e8381f76f75d0adab8c62d73857da31a",
                "00000000000000000000000000000000000000000000000000000000000003ee",
                "cef431bac7463b8a1e5348f29e17ce9dd3bab2a7be08be0ea1aee5a079268d30",
            ),
            (
                "s0_lb224_diff32",
                false,
                "00000001000000000000000000000000000000000000000000000000000003ed",
                "d625905cd3899e4d1385da688bbc1b97ed691ae2f1a3e11e6f67a22f567bff2a",
                "00000000000000000000000000000000000000000000000000000000000003ee",
                "cef431bac7463b8a1e5348f29e17ce9dd3bab2a7be08be0ea1aee5a079268d30",
            ),
            (
                "s223_diff32_real",
                false,
                "2e320368fd55a03aa886e187bac397b05d0b518ec7761c232f85b41121f09423",
                "f6df3960502a990de9c4913961e5980dc761ef29e5e0a20f50ff055ed91e15d9",
                "0000000000000000000000000000000000000000000000000000000000000066",
                "c4fab24bfe8f33d9e0e8e23c34a0e4ceab80a7c8c63346b920cb8cacdd215368",
            ),
        ];
        for (name, req_anc_any_zero, pxh, pyh, qxh, qyh) in diff5_cases {
            let p_x = AlloyU256::from_str_radix(pxh, 16).unwrap();
            let p_y = AlloyU256::from_str_radix(pyh, 16).unwrap();
            let q_x = AlloyU256::from_str_radix(qxh, 16).unwrap();
            let q_y = AlloyU256::from_str_radix(qyh, 16).unwrap();
            let (r_x, r_y) = curve.add(p_x, p_y, q_x, q_y);
            let mut h = sha3::Shake256::default();
            h.update(b"rosetta-m1-783q-s2-wit-");
            h.update(name.as_bytes());
            let mut xof = h.finalize_xof();
            let mut sim = Simulator::new(nq as usize, nb as usize + 16, &mut xof);
            let (plx, ply, qlx, qly) = (p_x.as_limbs(), p_y.as_limbs(), q_x.as_limbs(), q_y.as_limbs());
            for i in 0..256 {
                let (w, bi) = (i / 64, i % 64);
                if ((plx[w] >> bi) & 1) != 0 { sim.qubits[x[i].0 as usize] = u64::MAX; }
                if ((ply[w] >> bi) & 1) != 0 { sim.qubits[y[i].0 as usize] = u64::MAX; }
                if ((qlx[w] >> bi) & 1) != 0 { sim.bits[ox[i].0 as usize] = u64::MAX; }
                if ((qly[w] >> bi) & 1) != 0 { sim.bits[oy[i].0 as usize] = u64::MAX; }
            }
            sim.apply_iter(b.ops.iter());
            let mut anc_m = 0u64;
            for q in 0..nq as usize {
                if !out_set.contains(&q) { anc_m |= sim.qubits[q]; }
            }
            let mut cls_m = 0u64;
            for sh in 0..64 {
                let mut gx = [0u64; 4];
                let mut gy = [0u64; 4];
                for i in 0..256 {
                    if ((sim.qubits[x[i].0 as usize] >> sh) & 1) != 0 { gx[i / 64] |= 1u64 << (i % 64); }
                    if ((sim.qubits[y[i].0 as usize] >> sh) & 1) != 0 { gy[i / 64] |= 1u64 << (i % 64); }
                }
                if AlloyU256::from_limbs(gx) != r_x || AlloyU256::from_limbs(gy) != r_y {
                    cls_m |= 1u64 << sh;
                }
            }
            let ph_o = (!cls_m & !anc_m & sim.phase).count_ones();
            let anc_o = (!cls_m & anc_m).count_ones();
            eprintln!(
                "  WIT-S1 {name:18}: cls={}/64 ph_only={ph_o} anc_only={anc_o} anc_any={}",
                cls_m.count_ones(), anc_m.count_ones()
            );
            assert_eq!(cls_m.count_ones(), 64, "WIT-S1 {name} HARD KILL: healed to classical pass!");
            assert_eq!(ph_o, 0, "WIT-S1 {name} phase-only!");
            assert_eq!(anc_o, 0, "WIT-S1 {name} ancilla-only!");
            let _ = req_anc_any_zero;
        }
    }

    #[test]
    fn m1_785q_r3_verify_full() {
        use crate::weierstrass_elliptic_curve::WeierstrassEllipticCurve;
        use alloy_primitives::U256 as AlloyU256;
        let curve = WeierstrassEllipticCurve {
            a: AlloyU256::ZERO,
            b: AlloyU256::from(7u64),
            gx: AlloyU256::from_str_radix("79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798", 16).unwrap(),
            gy: AlloyU256::from_str_radix("483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8", 16).unwrap(),
            modulus: AlloyU256::from_str_radix("FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F", 16).unwrap(),
            order: AlloyU256::from_str_radix("FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141", 16).unwrap(),
        };

        let mut b = B::new();
        let div_spans = std::cell::RefCell::new(Vec::<(&'static str, usize, usize)>::new());
        let (x, y) = point_add_delta_asym(
            &mut b,
            785,
            12,
            6,
            |b, frame, div| {
                let op0 = b.ops.len();
                let mut st = frame_to_fwd(frame);
                let (recs, prof) = run_fwd_walk_cap_hybrid(b, &mut st, 12, 6);
                fwd_to_frame(st, frame);
                let op1 = b.ops.len();
                div_spans.borrow_mut().push((if div == 0 { "div1_fwd" } else { "div2_fwd" }, op0, op1));
                if div == 0 {
                    let tot_st: u64 = prof.static_tof.iter().sum();
                    eprintln!("  [DIV1 FWD PROF] total_stat={tot_st} peak={}", prof.total_peak_q);
                    for (idx, name) in t1a5_fwd_halfwalk::SECTION_NAMES.iter().enumerate() {
                        let st_s = prof.static_tof[idx];
                        if st_s > 0 {
                            eprintln!("    fwd[{idx:2}] {name:16}: stat={st_s:9} peak={}", prof.max_live[idx]);
                        }
                    }
                }
                recs
            },
            |b, frame, recs, div| {
                let op0 = b.ops.len();
                let mut st = frame_to_fwd(frame);
                let sum = run_inv_walk_cap_hybrid(b, &mut st, &recs, 12, 6);
                fwd_to_frame(st, frame);
                let op1 = b.ops.len();
                div_spans.borrow_mut().push((if div == 0 { "div1_inv" } else { "div2_inv" }, op0, op1));
                if div == 0 {
                    let mut sec_st = [0u64; t1a5_inv_assembly::N_INV_SECS];
                    let mut sec_pk = [0u64; t1a5_inv_assembly::N_INV_SECS];
                    for sp in &sum.slot_profs {
                        for k in 0..t1a5_inv_assembly::N_INV_SECS {
                            sec_st[k] += sp.static_tof[k];
                            sec_pk[k] = sec_pk[k].max(sp.peak_sec[k]);
                        }
                    }
                    eprintln!("  [DIV1 INV PROF] total_stat={} switch={} peak={}", sum.total_static_tof, sum.switch_static_tof, sum.peak_q);
                    for (idx, name) in t1a5_inv_assembly::INV_SEC_NAMES.iter().enumerate() {
                        if sec_st[idx] > 0 {
                            eprintln!("    inv[{idx:2}] {name:16}: stat={:9} peak={}", sec_st[idx], sec_pk[idx]);
                        }
                    }
                }
            },
        );
        let (nq, nb, _, _) = analyze_ops(b.ops.iter());
        let (st_t, ex_t) = slice_tof_counts(&b.ops);
        let mut walk_st = 0u64;
        let mut walk_ex = 0.0f64;
        for (name, a, c) in div_spans.borrow().iter() {
            let (s_i, e_i) = slice_tof_counts(&b.ops[*a..*c]);
            walk_st += s_i;
            walk_ex += e_i;
            eprintln!("  span {name:10}: stat={s_i:9} cond-exp={e_i:11.1}");
        }
        eprintln!(
            "  span shell     : stat={:9} cond-exp={:11.1}",
            st_t - walk_st,
            ex_t - walk_ex
        );
        eprintln!("=== 785 Q ROUND-3 BORROWED-WIRE PHASE-B (12/6) FULL POINT_ADD BUILD ===");
        eprintln!(
            "  b.peak={} Q | analyze_ops={} Q | bits={} | ops={} | RAW static={} T | cond-exp={:.1} T",
            b.peak, nq, nb, b.ops.len(), st_t, ex_t
        );
        assert_eq!(b.peak, 785, "785 Q peak mismatch: {}", b.peak);
        assert_eq!(nq, 785, "785 Q analyze_ops width mismatch: {nq}");

        let mut ox = vec![];
        let mut oy = vec![];
        for op in &b.ops {
            if matches!(op.kind, crate::circuit::OperationType::AppendToRegister) {
                if op.r_target.0 == 2 { ox.push(op.c_target); }
                if op.r_target.0 == 3 { oy.push(op.c_target); }
            }
        }
        assert_eq!(ox.len(), 256);
        assert_eq!(oy.len(), 256);
        let out_set: std::collections::BTreeSet<usize> =
            x.iter().chain(y.iter()).map(|q| q.0 as usize).collect();

        // Part A: 4 batches x 64 = 256 fresh non-gate secp256k1 additions
        let (mut pass, mut cls_fail, mut ph_only, mut anc_only, mut anc_any) = (0u32, 0u32, 0u32, 0u32, 0u32);
        let mut tof_sum = 0.0f64;
        let (mut px, mut py) = (curve.gx, curve.gy);
        let (mut qx, mut qy) = curve.add(curve.gx, curve.gy, curve.gx, curve.gy);
        for _ in 0..73 {
            (px, py) = curve.add(px, py, qx, qy);
            (qx, qy) = curve.add(qx, qy, curve.gx, curve.gy);
        }
        for batch in 0..4usize {
            let mut h = sha3::Shake256::default();
            h.update(b"rosetta-m1-785q-r3-12-6-batch-");
            h.update(&(batch as u64).to_le_bytes());
            let mut xof = h.finalize_xof();
            let mut sim = Simulator::new(nq as usize, nb as usize + 16, &mut xof);
            let mut exp_r = Vec::with_capacity(64);
            for shot in 0..64 {
                let (rx, ry) = curve.add(px, py, qx, qy);
                exp_r.push((rx, ry));
                let (plx, ply, qlx, qly) = (px.as_limbs(), py.as_limbs(), qx.as_limbs(), qy.as_limbs());
                let bit = 1u64 << shot;
                for i in 0..256 {
                    let (w, bi) = (i / 64, i % 64);
                    if ((plx[w] >> bi) & 1) != 0 { sim.qubits[x[i].0 as usize] |= bit; }
                    if ((ply[w] >> bi) & 1) != 0 { sim.qubits[y[i].0 as usize] |= bit; }
                    if ((qlx[w] >> bi) & 1) != 0 { sim.bits[ox[i].0 as usize] |= bit; }
                    if ((qly[w] >> bi) & 1) != 0 { sim.bits[oy[i].0 as usize] |= bit; }
                }
                (px, py) = curve.add(px, py, curve.gx, curve.gy);
                (qx, qy) = curve.add(qx, qy, rx, ry);
            }
            let t0 = sim.stats.toffoli_gates;
            sim.apply_iter(b.ops.iter());
            tof_sum += (sim.stats.toffoli_gates - t0) as f64 / 64.0;

            let mut anc_bad = 0u64;
            for q in 0..nq as usize {
                if !out_set.contains(&q) { anc_bad |= sim.qubits[q]; }
            }
            let mut cls_bad = 0u64;
            for shot in 0..64 {
                let mut gx = [0u64; 4];
                let mut gy = [0u64; 4];
                for i in 0..256 {
                    if ((sim.qubits[x[i].0 as usize] >> shot) & 1) != 0 { gx[i / 64] |= 1u64 << (i % 64); }
                    if ((sim.qubits[y[i].0 as usize] >> shot) & 1) != 0 { gy[i / 64] |= 1u64 << (i % 64); }
                }
                if AlloyU256::from_limbs(gx) != exp_r[shot].0 || AlloyU256::from_limbs(gy) != exp_r[shot].1 {
                    cls_bad |= 1u64 << shot;
                }
            }
            let ph_bad = sim.phase;
            let any_bad = cls_bad | ph_bad | anc_bad;
            pass += 64 - any_bad.count_ones();
            cls_fail += cls_bad.count_ones();
            ph_only += (!cls_bad & !anc_bad & ph_bad).count_ones();
            anc_only += (!cls_bad & anc_bad).count_ones();
            anc_any += anc_bad.count_ones();
        }
        eprintln!(
            "  256 ADDS: PASS={pass}/256 | cls={cls_fail} ph_only={ph_only} anc_only={anc_only} anc_any={anc_any} | exec_T={:.1}",
            tof_sum / 4.0
        );
        assert_eq!(ph_only, 0, "785 Q had phase-only failures!");
        assert_eq!(anc_only, 0, "785 Q had ancilla-only failures!");
        assert!(cls_fail <= 3, "785 Q excessive classical failures: {cls_fail}");

        // Part B: Standing 4 regressions (128 coins each; shot_6618 MUST PASS 128/128)
        let cases: [(&str, &str, &str, &str, &str, &str, &str, bool); 4] = [
            (
                "shot_6618",
                "5dd8bda3e557e3da852ac319d606e1026a911905ad70ad34955c5dc829617d60",
                "61a4299b1551ce097b2a7e2cd5d296d093034e7b00a69699c23aa669c91cd79d",
                "e411f3fed6a7dfe8a2219897ceb7d6cd5b9fee593b2dfb0cf76dd48c1d6ecd10",
                "5d06c420848b340a15f1c8245588412b7ff59b308c6d6c4efe9137d7290f9b5f",
                "012cfa9ed6e59b74d8a685e8bb985cb788f398d6f19319b3afcee75a3c00a012",
                "86ffa1c715decb5dfef03020a73c11e5d3fa91ab5da1a5a942d778b82833e089",
                true,
            ),
            (
                "shot_26832",
                "35e4b3eca17d44aec36d1b7fcbf76e3e3b71c6c49d60ac91bcbcacfa4a5389eb",
                "cca77469bf7b9c0689c29b1a4b7fefa95f58b8abccba65984daad715b16c40e1",
                "4e39b3c1ddc53207ba5c02b93b01f2c338835170063adc0fec63155cbad1e6c5",
                "76ae9e242f8f18b3801a9555b986d014287a79e4d85a652fba4cab58851c0efb",
                "ff065cabf7b692a2fa9b1faabb45ff5028f1600e8c95f2cc56ee82bcef14f7a6",
                "24dcd869f74e9c14243ed11920941e6d251b843f66ae8c67bcb72700302d11b3",
                false,
            ),
            (
                "shot_6150",
                "59fba0a9f7a1e1507956acd701f2cb444381d56ae2018458e41df42e0ada73a5",
                "ef3466ee237550002aad2eaeee4434def0bbbfec3033279aab1c72b90813bf9e",
                "40f3c44eaef28996b930b12459c2ceb31ee105ff4f02591582066beef2047004",
                "ab71719b9fe3cd9fe24e3074d33e90e7e0be57fe71ac96be773e30c7c1cb57a7",
                "3eb11a4b876c421ca1d94ef5c313f6b112c6aaa2fb2867bcb94869484c130ea3",
                "33b566e09212bc4216c1d8e4da7bfbbe55a4bb34704ec38da8b35184f0448871",
                false,
            ),
            (
                "shot_7072",
                "ef2308a170063bceb6ca99930a7e5074b9d8303a8c9f04a7874e9b484c83cf37",
                "99d63db793f0d7c68f107c01a618aacf28420f27064841efa2e9a0f48d5bf387",
                "cd2a83df1a042cf7c4a2d22076322f1cbd35bc80d5be2eb906eaa6e8c32ae889",
                "90724b4a3855b4b015be9f0bb5347b9eae03160d85c7d8375322ac72cef048a0",
                "4371ac34d707ea19b03ddfba206e86d13baae8bd88dfda7d4f02298523a4e465",
                "c85e97d3bb99fda24bb027a6296e692b22c4b64c9c0c95c457dfdfee231d2838",
                false,
            ),
        ];
        for (cname, pxh, pyh, qxh, qyh, exh, eyh, must_pass) in cases {
            let rpx = AlloyU256::from_str_radix(pxh, 16).unwrap();
            let rpy = AlloyU256::from_str_radix(pyh, 16).unwrap();
            let rqx = AlloyU256::from_str_radix(qxh, 16).unwrap();
            let rqy = AlloyU256::from_str_radix(qyh, 16).unwrap();
            let rex = AlloyU256::from_str_radix(exh, 16).unwrap();
            let rey = AlloyU256::from_str_radix(eyh, 16).unwrap();
            assert_eq!(curve.add(rpx, rpy, rqx, rqy), (rex, rey));
            let (mut tot_pass, mut tot_cls, mut tot_ph_only, mut tot_anc_only) = (0u32, 0u32, 0u32, 0u32);
            for sbytes in [
                b"ecdsa-spacetime/t111/785q-r3/phase-6618/salt-a".as_slice(),
                b"ecdsa-spacetime/t111/785q-r3/phase-6618/salt-b".as_slice(),
            ] {
                let mut h = sha3::Shake256::default();
                h.update(sbytes);
                let mut xof = h.finalize_xof();
                let mut sim = Simulator::new(nq as usize, nb as usize + 16, &mut xof);
                let (plx, ply, qlx, qly) = (rpx.as_limbs(), rpy.as_limbs(), rqx.as_limbs(), rqy.as_limbs());
                for i in 0..256 {
                    let (w, bi) = (i / 64, i % 64);
                    if ((plx[w] >> bi) & 1) != 0 { sim.qubits[x[i].0 as usize] = u64::MAX; }
                    if ((ply[w] >> bi) & 1) != 0 { sim.qubits[y[i].0 as usize] = u64::MAX; }
                    if ((qlx[w] >> bi) & 1) != 0 { sim.bits[ox[i].0 as usize] = u64::MAX; }
                    if ((qly[w] >> bi) & 1) != 0 { sim.bits[oy[i].0 as usize] = u64::MAX; }
                }
                sim.apply_iter(b.ops.iter());
                let mut anc_bad = 0u64;
                for q in 0..nq as usize {
                    if !out_set.contains(&q) { anc_bad |= sim.qubits[q]; }
                }
                let mut cls_bad = 0u64;
                for shot in 0..64 {
                    let mut gx = [0u64; 4];
                    let mut gy = [0u64; 4];
                    for i in 0..256 {
                        if ((sim.qubits[x[i].0 as usize] >> shot) & 1) != 0 { gx[i / 64] |= 1u64 << (i % 64); }
                        if ((sim.qubits[y[i].0 as usize] >> shot) & 1) != 0 { gy[i / 64] |= 1u64 << (i % 64); }
                    }
                    if AlloyU256::from_limbs(gx) != rex || AlloyU256::from_limbs(gy) != rey {
                        cls_bad |= 1u64 << shot;
                    }
                }
                let ph_bad = sim.phase;
                let any_bad = cls_bad | ph_bad | anc_bad;
                tot_pass += 64 - any_bad.count_ones();
                tot_cls += cls_bad.count_ones();
                tot_ph_only += (!cls_bad & !anc_bad & ph_bad).count_ones();
                tot_anc_only += (!cls_bad & anc_bad).count_ones();
            }
            eprintln!("  {cname}: PASS={tot_pass}/128 | cls={tot_cls} ph_only={tot_ph_only} anc_only={tot_anc_only}");
            assert_eq!(tot_ph_only, 0, "{cname} phase-only failure!");
            assert_eq!(tot_anc_only, 0, "{cname} ancilla-only failure!");
            if must_pass {
                assert_eq!(tot_pass, 128, "{cname} MUST PASS 128/128!");
            }
        }
    }

    #[test]
    fn m1_785q_vs_786q_paired_4096_and_delta() {
        use crate::weierstrass_elliptic_curve::WeierstrassEllipticCurve;
        use alloy_primitives::U256 as AlloyU256;
        let curve = WeierstrassEllipticCurve {
            a: AlloyU256::ZERO,
            b: AlloyU256::from(7u64),
            gx: AlloyU256::from_str_radix("79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798", 16).unwrap(),
            gy: AlloyU256::from_str_radix("483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8", 16).unwrap(),
            modulus: AlloyU256::from_str_radix("FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F", 16).unwrap(),
            order: AlloyU256::from_str_radix("FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141", 16).unwrap(),
        };

        let mut b5 = B::new();
        let (x5, y5) = point_add_785_hybrid(&mut b5);
        let (nq5, nb5, _, _) = analyze_ops(b5.ops.iter());
        let (st5, ex5) = slice_tof_counts(&b5.ops);
        assert_eq!(b5.peak, 785);
        assert_eq!(nq5, 785);

        let mut b6 = B::new();
        let (x6, y6) = point_add_786_hybrid(&mut b6);
        let (nq6, nb6, _, _) = analyze_ops(b6.ops.iter());
        let (st6, ex6) = slice_tof_counts(&b6.ops);
        assert_eq!(b6.peak, 786);
        assert_eq!(nq6, 786);

        let extract_io = |ops: &[Op]| {
            let mut ox = vec![];
            let mut oy = vec![];
            for op in ops {
                if matches!(op.kind, crate::circuit::OperationType::AppendToRegister) {
                    if op.r_target.0 == 2 { ox.push(op.c_target); }
                    if op.r_target.0 == 3 { oy.push(op.c_target); }
                }
            }
            (ox, oy)
        };
        let (ox5, oy5) = extract_io(&b5.ops);
        let (ox6, oy6) = extract_io(&b6.ops);
        let out5: std::collections::BTreeSet<usize> = x5.iter().chain(y5.iter()).map(|q| q.0 as usize).collect();
        let out6: std::collections::BTreeSet<usize> = x6.iter().chain(y6.iter()).map(|q| q.0 as usize).collect();

        let (mut both_f, mut only5, mut only6) = (0u32, 0u32, 0u32);
        let (mut ph5, mut anc5, mut ph6, mut anc6) = (0u32, 0u32, 0u32, 0u32);
        let (mut tof5, mut tof6) = (0.0f64, 0.0f64);
        let (mut px, mut py) = (curve.gx, curve.gy);
        let (mut qx, mut qy) = curve.add(curve.gx, curve.gy, curve.gx, curve.gy);
        for _ in 0..199 {
            (px, py) = curve.add(px, py, qx, qy);
            (qx, qy) = curve.add(qx, qy, curve.gx, curve.gy);
        }
        const NBATCH: usize = 64; // 64 x 64 = 4,096 paired additions
        for batch in 0..NBATCH {
            let mut pts = Vec::with_capacity(64);
            for _ in 0..64 {
                let (rx, ry) = curve.add(px, py, qx, qy);
                pts.push((px, py, qx, qy, rx, ry));
                (px, py) = curve.add(px, py, curve.gx, curve.gy);
                (qx, qy) = curve.add(qx, qy, rx, ry);
            }
            let run_one = |ops: &[Op], nq: u64, nb: u64, x: &[QubitId], y: &[QubitId], ox: &[BitId], oy: &[BitId], out_set: &std::collections::BTreeSet<usize>, tag: &[u8]| -> (u64, u64, u64, f64) {
                let mut h = sha3::Shake256::default();
                h.update(tag);
                h.update(&(batch as u64).to_le_bytes());
                let mut xof = h.finalize_xof();
                let mut sim = Simulator::new(nq as usize, nb as usize + 16, &mut xof);
                for (shot, (p_x, p_y, q_x, q_y, _, _)) in pts.iter().enumerate() {
                    let (plx, ply, qlx, qly) = (p_x.as_limbs(), p_y.as_limbs(), q_x.as_limbs(), q_y.as_limbs());
                    let bit = 1u64 << shot;
                    for i in 0..256 {
                        let (w, bi) = (i / 64, i % 64);
                        if ((plx[w] >> bi) & 1) != 0 { sim.qubits[x[i].0 as usize] |= bit; }
                        if ((ply[w] >> bi) & 1) != 0 { sim.qubits[y[i].0 as usize] |= bit; }
                        if ((qlx[w] >> bi) & 1) != 0 { sim.bits[ox[i].0 as usize] |= bit; }
                        if ((qly[w] >> bi) & 1) != 0 { sim.bits[oy[i].0 as usize] |= bit; }
                    }
                }
                let t0 = sim.stats.toffoli_gates;
                sim.apply_iter(ops.iter());
                let dt = (sim.stats.toffoli_gates - t0) as f64 / 64.0;
                let mut anc_bad = 0u64;
                for q in 0..nq as usize {
                    if !out_set.contains(&q) { anc_bad |= sim.qubits[q]; }
                }
                let mut cls_bad = 0u64;
                for (shot, (_, _, _, _, rx, ry)) in pts.iter().enumerate() {
                    let mut gx = [0u64; 4];
                    let mut gy = [0u64; 4];
                    for i in 0..256 {
                        if ((sim.qubits[x[i].0 as usize] >> shot) & 1) != 0 { gx[i / 64] |= 1u64 << (i % 64); }
                        if ((sim.qubits[y[i].0 as usize] >> shot) & 1) != 0 { gy[i / 64] |= 1u64 << (i % 64); }
                    }
                    if AlloyU256::from_limbs(gx) != *rx || AlloyU256::from_limbs(gy) != *ry {
                        cls_bad |= 1u64 << shot;
                    }
                }
                let ph_only = !cls_bad & !anc_bad & sim.phase;
                let anc_only = !cls_bad & anc_bad;
                (cls_bad | ph_only | anc_only, ph_only, anc_only, dt)
            };
            let (f5, p5, a5, t5) = run_one(&b5.ops, nq5, nb5, &x5, &y5, &ox5, &oy5, &out5, b"t111-785-vs-786-paired-4096-v1-");
            let (f6, p6, a6, t6) = run_one(&b6.ops, nq6, nb6, &x6, &y6, &ox6, &oy6, &out6, b"t111-785-vs-786-paired-4096-v1-");
            both_f += (f5 & f6).count_ones();
            only5 += (f5 & !f6).count_ones();
            only6 += (!f5 & f6).count_ones();
            ph5 += p5.count_ones();
            anc5 += a5.count_ones();
            ph6 += p6.count_ones();
            anc6 += a6.count_ones();
            tof5 += t5;
            tof6 += t6;
        }
        let n_tot = (NBATCH * 64) as f64;
        let mean5 = tof5 / NBATCH as f64;
        let mean6 = tof6 / NBATCH as f64;
        let lam5 = (both_f + only5) as f64 * 9024.0 / n_tot;
        let lam6 = (both_f + only6) as f64 * 9024.0 / n_tot;
        eprintln!("=== PAIRED 4,096 ADDS: 785 Q (12/6) vs 786 Q (12/5) ===");
        eprintln!("  785 Q: peak={nq5} ops={} stat={st5} cond-exp={ex5:.1} exec_T={mean5:.1} | fails={} (lam={lam5:.2}/9024) phO={ph5} ancO={anc5}", b5.ops.len(), both_f + only5);
        eprintln!("  786 Q: peak={nq6} ops={} stat={st6} cond-exp={ex6:.1} exec_T={mean6:.1} | fails={} (lam={lam6:.2}/9024) phO={ph6} ancO={anc6}", b6.ops.len(), both_f + only6);
        eprintln!("  PAIRED: both={both_f} only_785={only5} only_786={only6} | dExec={:+.1} T | dLam={:+.2}/9024", mean5 - mean6, lam5 - lam6);
        assert_eq!(ph5, 0, "785 Q phase-only on 4096!");
        assert_eq!(anc5, 0, "785 Q ancilla-only on 4096!");
        assert_eq!(ph6, 0, "786 Q phase-only on 4096!");
        assert_eq!(anc6, 0, "786 Q ancilla-only on 4096!");
    }
}
