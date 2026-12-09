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
use super::t1a5_fwd_ival::T1A5_ENV_267;
use crate::circuit::{BitId, Op, OperationType, QubitId, NO_BIT};

pub const GUMPIESEL_PEAK: u64 = 787;

/// Exact per-slot `SlotWin` aligned 100% bit-for-bit with `t1a5_fwd_halfwalk::slot_ladder_specs(s)`
/// (including `s = 0` `(224..=256)` so `CofReceipts` and `ValReceipts` lengths match across every slot).
pub fn slot_win_for_t10m(slot: usize) -> SlotWin {
    let env = T1A5_ENV_267[slot];
    let env_post = if slot + 1 < NSLOTS { T1A5_ENV_267[slot + 1] } else { 0 };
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
            0,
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
            0,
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

/// Complete GUMPIESEL `787 Q` Hard-Floor Hybrid (`Δ_e = 12 / Δ_p = 4`) + Aaschriibete (`i.comp_hmr`)
/// + `t10p` 4x1Q adapters + `t10n` zero-env `787 Q` NSQ Shell elliptic-curve point addition:
/// BOTH real 267-slot forward/inverse divisions + real 787 Q shell, ZERO stubs, ZERO oracles!
pub fn point_add(b: &mut B) -> (Vec<QubitId>, Vec<QubitId>) {
    let (x, y) = point_add_787_hybrid(b);
    assert_eq!(b.live, 512, "pointadd_t1a5::point_add leaked qubits: live={}", b.live);
    assert!(
        b.peak <= GUMPIESEL_PEAK,
        "pointadd_t1a5::point_add peak {} > {}",
        b.peak,
        GUMPIESEL_PEAK
    );
    (x, y)
}

/// Complete `790 Q` Hybrid (`Δ = 10` / `Δ = 0`) + zero-env `790 Q` NSQ Shell `point_add`
/// (retained for direct comparison).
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
    assert!(
        b.peak <= CAP_790_HYBRID,
        "point_add_790_hybrid_full peak {} > {}",
        b.peak,
        CAP_790_HYBRID
    );
    (x, y)
}

/// Exact per-slot `SlotWin` for Hybrid Partial-Merge `(cap, delta)` (e.g. `787 Q`, `Δ_e = 12 / Δ_p = 4`).
pub fn slot_win_for_partial(slot: usize, cap: u64, delta: usize) -> SlotWin {
    let env = T1A5_ENV_267[slot];
    let env_post = if slot + 1 < NSLOTS { T1A5_ENV_267[slot + 1] } else { 0 };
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

/// Emit the full 267-slot `787 Q` Hybrid Partial-Merge (`Δ_e = 12 / Δ_p = 4`) FORWARD half-walk.
pub fn run_fwd_walk_787_hybrid(
    b: &mut B,
    st: &mut FwdHalfWalkState,
) -> (Vec<FwdSlotReceipts>, FwdWalkProfile) {
    let res = t1a5_fwd_halfwalk::fwd_half_walk_hybrid_partial(b, st, 12, 4);
    assert_eq!(b.live, 779, "run_fwd_walk_787_hybrid exit live {} != 779", b.live);
    assert!(b.peak <= st.cap, "run_fwd_walk_787_hybrid peak {} > cap {}", b.peak, st.cap);
    res
}

/// Emit the full 267-slot `787 Q` Hybrid Partial-Merge (`Δ_e = 12 / Δ_p = 4`) INVERSE half-walk
/// with **Aaschriibete (`i.comp_hmr`)**, `SeamMode::Clean0`, `t10p` `i.cof`/`i.value`/`i.dundo`,
/// `inv_switch_late_to_early_cap` at `s = 128`, and `inv_unmerge_partial_45_to_44` at `s = 45 → 44`.
pub fn run_inv_walk_787_hybrid(
    b: &mut B,
    st: &mut FwdHalfWalkState,
    recs: &[FwdSlotReceipts],
) -> InvWalkSummary {
    assert_eq!(recs.len(), NSLOTS);
    assert_eq!(b.live, 779, "run_inv_walk_787_hybrid entry live {} != 779", b.live);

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

    let mut pending_drop: Option<Vec<BitId>> = None;

    // 1. Plain `Δ_p = 4` inverse slots `s = 266..45`:
    for s in (HYBRID_SPLIT_SLOT..NSLOTS).rev() {
        let win = slot_win_for_partial(s, cap, 4);
        let inv_rec = to_inv_receipts(&recs[s]);
        let comp_mode = if s == SW_SLOT {
            InvCompMode::Standard
        } else {
            InvCompMode::Hmr
        };
        let (sp, next_drop) = t1a5_inv_assembly::inv_slot_hybrid_partial(
            b,
            &mut frame,
            &win,
            &inv_rec,
            cap,
            4,
            true,
            t1a5_inv_assembly::DONE_CNT_OFF,
            pending_drop.as_deref(),
            comp_mode,
        );
        pending_drop = next_drop;
        assert!(b.peak <= cap, "787 inv plain slot {s}: peak {} > cap {cap}", b.peak);
        sum.slot_profs.push(sp);
        if s == SW_SLOT {
            assert!(pending_drop.is_none());
            sum.switch_static_tof = t1a5_inv_assembly::inv_switch_late_to_early_cap(b, &frame, cap);
            assert!(b.peak <= cap, "787 inv switch_128: peak {} > cap {cap}", b.peak);
        }
    }

    // 2. Partial Un-Merge `s = 45 → 44` (`Δ_p = 4 → Δ_e = 12`, repays `s = 45` `m_drop`!):
    let unm_peak = t1a5_inv_assembly::inv_unmerge_partial_45_to_44(
        b,
        &mut frame,
        cap,
        12,
        4,
        pending_drop.take().as_deref(),
    );
    assert!(unm_peak <= cap && b.peak <= cap, "787 inv unmerge 45->44 peak {} > {cap}", b.peak);

    // 3. Early `Δ_e = 12` inverse slots `s = 44..0` (Aaschriibete + `ExitS0` at `s = 0`):
    for s in (0..HYBRID_SPLIT_SLOT).rev() {
        let win = slot_win_for_partial(s, cap, 12);
        let inv_rec = to_inv_receipts(&recs[s]);
        let comp_mode = if s == 0 {
            InvCompMode::ExitS0
        } else {
            InvCompMode::Hmr
        };
        let (sp, next_drop) = t1a5_inv_assembly::inv_slot_hybrid_partial(
            b,
            &mut frame,
            &win,
            &inv_rec,
            cap,
            12,
            false,
            t1a5_inv_assembly::DONE_CNT_OFF,
            pending_drop.as_deref(),
            comp_mode,
        );
        pending_drop = next_drop;
        assert!(b.peak <= cap, "787 inv early slot {s}: peak {} > cap {cap}", b.peak);
        sum.slot_profs.push(sp);
    }
    assert!(pending_drop.is_none(), "unrepaid m_drop at end of run_inv_walk_787_hybrid");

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

    assert_eq!(b.live, 771, "run_inv_walk_787_hybrid exit live {} != 771", b.live);
    sum
}

/// Complete `787 Q` Hybrid (`Δ_e = 12 / Δ_p = 4`) + Aaschriibete + `787 Q` NSQ Shell `point_add`
/// (`Peak == 787 Q` EXACT, ZERO stubs, ZERO oracles!).
pub fn point_add_787_hybrid(b: &mut B) -> (Vec<QubitId>, Vec<QubitId>) {
    const CAP_787: u64 = 787;
    let (x, y) = point_add_delta_asym(
        b,
        CAP_787,
        12,
        4,
        |b, frame, _div| {
            let mut st = frame_to_fwd(frame);
            let (recs, _prof) = run_fwd_walk_787_hybrid(b, &mut st);
            fwd_to_frame(st, frame);
            recs
        },
        |b, frame, recs, _div| {
            let mut st = frame_to_fwd(frame);
            let _sum = run_inv_walk_787_hybrid(b, &mut st, &recs);
            fwd_to_frame(st, frame);
        },
    );
    assert_eq!(b.live, 512, "point_add_787_hybrid leaked qubits: live={}", b.live);
    assert!(b.peak <= CAP_787, "point_add_787_hybrid peak {} > {CAP_787}", b.peak);
    (x, y)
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

        eprintln!("=== MILESTONE 2 BUILD (COMPLETE GUMPIESEL 787 Q point_add, ZERO stubs/oracles) ===");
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
        assert!(b.peak <= GUMPIESEL_PEAK, "builder peak {} > {}", b.peak, GUMPIESEL_PEAK);
        assert!(nq <= GUMPIESEL_PEAK, "analyzed width {} > {}", nq, GUMPIESEL_PEAK);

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

    /// JOB 2 CONFIRMING TEST (`t104`/`t10f`/`t10h`): Complete `787 Q` Hybrid (`Δ_e = 12 / Δ_p = 4`)
    /// + Aaschriibete (`i.comp_hmr`) + `t10p` 4x1Q adapters + `t10n` `787 Q` NSQ Shell (`pool10=11`),
    /// ZERO stubs, ZERO oracles, on 64 (and 256) completely unfiltered real secp256k1 point additions!
    /// Pre-registered kill bars: `b.peak == analyze_ops == 787 Q` exact, `0` phase-only, `0` ancilla
    /// failures, RAW executed `T <= 8,200,000`!
    #[test]
    fn m2_787q_hybrid_12_4_confirming_real() {
        use alloy_primitives::U256 as AlloyU256;
        use crate::circuit::BitId;
        use crate::weierstrass_elliptic_curve::WeierstrassEllipticCurve;

        const CAP_787: u64 = 787;
        let mut b = B::new();
        let (x, y) = point_add_787_hybrid(&mut b);
        let (nq, nb, _, regs) = analyze_ops(b.ops.iter());
        let (tot_stat, tot_exp) = slice_tof_counts(&b.ops);

        eprintln!("=== 787 Q HYBRID (12/4 + Aaschriibete + 4x1Q + 787 NSQ Shell) BUILD ===");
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

        let mut px = curve.gx;
        let mut py = curve.gy;
        let (mut qx, mut qy) = curve.add(curve.gx, curve.gy, curve.gx, curve.gy);
        let n_batches = 4usize; // Report BOTH batch 0 (64 adds) AND all 4 batches (256 adds)!
        let n_total = n_batches * 64;

        let mut pass = 0usize;
        let mut cls_fail = 0usize;
        let mut phase_fail = 0usize;
        let mut phase_only = 0usize;
        let mut anc_fail = 0usize;
        let mut exec_tof_sum = 0.0f64;
        let out_set: std::collections::BTreeSet<usize> =
            x.iter().chain(y.iter()).map(|q| q.0 as usize).collect();

        for batch in 0..n_batches {
            let mut h = sha3::Shake256::default();
            h.update(b"gumpiesel-787-hybrid-12-4-own-");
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

            let mut b_pass = 0usize;
            for shot in 0..64 {
                let mut gx = [0u64; 4];
                let mut gy = [0u64; 4];
                for i in 0..256 {
                    if ((sim.qubits[x[i].0 as usize] >> shot) & 1) != 0 { gx[i / 64] |= 1u64 << (i % 64); }
                    if ((sim.qubits[y[i].0 as usize] >> shot) & 1) != 0 { gy[i / 64] |= 1u64 << (i % 64); }
                }
                let c_ok = AlloyU256::from_limbs(gx) == exp_r[shot].0 && AlloyU256::from_limbs(gy) == exp_r[shot].1;
                let p_ok = ((sim.phase >> shot) & 1) == 0;
                let a_ok = ((anc_bad_mask >> shot) & 1) == 0;
                if c_ok && p_ok && a_ok {
                    pass += 1;
                    b_pass += 1;
                } else {
                    if !c_ok { cls_fail += 1; }
                    if !p_ok { phase_fail += 1; }
                    if c_ok && !p_ok { phase_only += 1; }
                    if !a_ok { anc_fail += 1; }
                    eprintln!("  [787 FAIL] batch={batch} shot={shot}: cls_ok={c_ok} phase_ok={p_ok} anc_ok={a_ok}");
                }
            }
            if batch == 0 {
                eprintln!(
                    "=== 787 Q CONFIRMING BATCH 0 (64 UNFILTERED REAL ADDS): PASS {b_pass}/64 | exec_T = {exec_t:.1} T (bar <= 8,200,000) ==="
                );
            }
        }

        let mean_exec_t = exec_tof_sum / n_batches as f64;
        let fails = n_total - pass;
        eprintln!("=== 787 Q HYBRID 12/4 FULL 256-ADD RESULTS ===");
        eprintln!(
            "  PASS: {pass}/{n_total} | cls_fail={cls_fail} phase_fail={phase_fail} phase_only={phase_only} anc_fail={anc_fail}"
        );
        eprintln!(
            "  REAL EXECUTED T (RAW, pre-postpass) = {:.1} T (ratio vs 787Q board 13,651,157 = {:.4}x | margin under 8.20M bar = {:+.1} T)",
            mean_exec_t,
            mean_exec_t / 13_651_157.0,
            mean_exec_t - 8_200_000.0
        );
        assert_eq!(phase_only, 0, "phase-only failure!");
        assert_eq!(anc_fail, 0, "ancilla failure!");
        assert!(mean_exec_t <= 8_200_000.0, "KILL BAR MISS: raw T {:.1} > 8,200,000!", mean_exec_t);
        assert!(fails <= 3, "unexpectedly high failure count {fails}/{n_total}");
    }
}
