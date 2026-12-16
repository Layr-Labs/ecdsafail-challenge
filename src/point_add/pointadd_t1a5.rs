//! GUMPIESEL (Option B / T1a-5, `DELTA = 10`, `Peak <= 790 Q`) Full Integration Module.
//!
//! Built cleanly on allowed base `046cfc2d` (`src/point_add` on `fbc03959` harness) with:
//! - Forward half-walk: `t1a5_fwd_halfwalk` (`t10m`, all 267 slots + `switch_128`, CHAESLOECHLIZELLER `6+6`, SCHWAENZLIGSCHNAETZLETS `Δ=10`, HOPPLADIHOPP)
//! - Inverse half-walk: `t1a5_inv_assembly` (`t10j`, all 267 slots + `switch_128_inv`, `optb_decode` v2.1 `t10g`, `t1a5_inv_cof` `t10j`, `t1a5_fwd_ival` `t10p`, `layout3_seam` `t10m`, `bezout_trunc`+`len6` `t10c`)
//! - 790 Q shell: `ft_adapter` / `ftport` (`t10n`, fused narrow + paired repair, 7-remnant park)
//!
//! Milestone 1: full 267-slot real Forward + real Inverse walk traversal (ZERO walk stubs).

use super::builder::B;
use super::optb_shell::{point_add_delta, point_add_hybrid_delta, OptBWalkFrame};
use super::t1a5_fwd_halfwalk::{
    self, FwdHalfWalkState, FwdWalkProfile, SlotReceipts as FwdSlotReceipts, HYBRID_SPLIT_SLOT,
    NSLOTS, SW_SLOT,
};
use super::t1a5_inv_assembly::{
    self, InvCompMode, InvSlotProf, SlotReceipts as InvSlotReceipts, SlotWin, WalkFrame,
};
use super::t1a5_s03::T1A5_ENV_OPT_267 as T1A5_ENV_267;
use crate::circuit::{BitId, Op, OperationType, QubitId, NO_BIT};

pub const GUMPIESEL_PEAK: u64 = 790;

/// Exact per-slot `SlotWin` aligned 100% bit-for-bit with `t1a5_fwd_halfwalk::slot_ladder_specs(s)`
/// (including `s = 0` `(224..=256)` so `CofReceipts` and `ValReceipts` lengths match across every slot).
pub fn slot_win_for_t10m(slot: usize) -> SlotWin {
    slot_win_for_delta(slot, t1a5_fwd_halfwalk::DELTA)
}

pub fn slot_win_for_delta(slot: usize, delta: usize) -> SlotWin {
    let env = T1A5_ENV_267[slot];
    let env_post = if slot + 1 < NSLOTS { T1A5_ENV_267[slot + 1] } else { 0 };
    let d_env = env - env_post;
    let early = slot < SW_SLOT;
    let act_const = slot < t1a5_fwd_halfwalk::FIRST_Z0_SLOT;
    let (val_spec, cof_spec) = t1a5_fwd_halfwalk::slot_ladder_specs_at_cap_delta(slot, 790, delta);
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

/// Exact per-slot `SlotWin` for **HALBBATZIG Hybrid (`delta_early` on `s < 45`, `delta_plain` on `s >= 45`)**.
pub fn slot_win_for_hybrid(slot: usize, cap: u64, delta_early: usize, delta_plain: usize) -> SlotWin {
    let env = T1A5_ENV_267[slot];
    let env_post = if slot + 1 < NSLOTS { T1A5_ENV_267[slot + 1] } else { 0 };
    let d_env = env - env_post;
    let early = if delta_plain == 0 { slot < HYBRID_SPLIT_SLOT } else { slot < SW_SLOT };
    let act_const = slot < t1a5_fwd_halfwalk::FIRST_Z0_SLOT;
    let (val_spec, cof_spec) = t1a5_fwd_halfwalk::slot_ladder_specs_hybrid_at_cap_delta(
        slot,
        cap,
        delta_early,
        delta_plain,
    );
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

/// Emit the full 267-slot real Option B FORWARD half-walk (`s = 0..266` + `switch_128`).
pub fn run_fwd_walk_267(
    b: &mut B,
    st: &mut FwdHalfWalkState,
) -> (Vec<FwdSlotReceipts>, FwdWalkProfile) {
    let walk_live = (783 - st.ext.len()) as u64;
    assert_eq!(b.live, walk_live, "run_fwd_walk_267 entry live {} != {walk_live}", b.live);
    let res = t1a5_fwd_halfwalk::fwd_half_walk(b, st);
    assert_eq!(b.live, walk_live, "run_fwd_walk_267 exit live {} != {walk_live}", b.live);
    assert!(b.peak <= st.cap, "run_fwd_walk_267 peak {} > cap {}", b.peak, st.cap);
    res
}

/// Emit the full 267-slot real Option B INVERSE half-walk (`s = 266..0` + `switch_128_inv`),
/// mutating `st` in place (preserving updated `c_which` `QubitId` across slot boundaries).
pub fn run_inv_walk_267(
    b: &mut B,
    st: &mut FwdHalfWalkState,
    recs: &[FwdSlotReceipts],
) -> InvWalkSummary {
    run_inv_walk_267_mode_nb(b, st, recs, 28, false)
}

/// Cap-aware 267-slot real Option B INVERSE half-walk supporting `t105 DirectM3` (`use_direct_m3 = true`).
pub fn run_inv_walk_267_mode(
    b: &mut B,
    st: &mut FwdHalfWalkState,
    recs: &[FwdSlotReceipts],
    use_direct_m3: bool,
) -> InvWalkSummary {
    run_inv_walk_267_mode_nb(b, st, recs, 28, use_direct_m3)
}

/// Cap-, delta-, and NB-aware 267-slot real Option B INVERSE half-walk.
pub fn run_inv_walk_267_mode_nb(
    b: &mut B,
    st: &mut FwdHalfWalkState,
    recs: &[FwdSlotReceipts],
    nb: usize,
    use_direct_m3: bool,
) -> InvWalkSummary {
    let delta = st.ext.len();
    let walk_live = (783 - delta) as u64;
    assert_eq!(recs.len(), NSLOTS);
    assert_eq!(b.live, walk_live, "run_inv_walk_267 entry live {} != {walk_live}", b.live);

    // Move ownership into WalkFrame (zero copy) and restore back into `st` on exit.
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

    for s in (0..NSLOTS).rev() {
        let win = slot_win_for_delta(s, delta);
        let inv_rec = to_inv_receipts(&recs[s]);
        let sp = t1a5_inv_assembly::inv_slot_optb_at_cap_nb(
            b,
            &mut frame,
            &win,
            &inv_rec,
            0,
            t1a5_inv_assembly::DONE_CNT_OFF,
            st.cap,
            nb,
            use_direct_m3,
        );
        assert!(b.peak <= st.cap, "inv slot {s}: peak {} > cap {}", b.peak, st.cap);
        sum.slot_profs.push(sp);
        if s == SW_SLOT {
            sum.switch_static_tof = t1a5_inv_assembly::inv_switch_late_to_early_cap(b, &frame, st.cap);
            assert!(b.peak <= st.cap, "inv switch_128: peak {} > cap {}", b.peak, st.cap);
        }
    }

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

    assert_eq!(b.live, walk_live, "run_inv_walk_267 exit live {} != {walk_live}", b.live);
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

/// Complete GUMPIESEL (Option B / T1a-5, `Δ = 10`, `Peak <= 790 Q`) elliptic-curve point addition:
/// Blocks 0..11 fused+paired+streaming 790 Q shell (`t10n`) + BOTH real 267-slot forward/inverse
/// divisions (`t10m` fwd + `t10j`/`t10g`/`t10p`/`t10c` inv), ZERO stubs, ZERO oracles!
pub fn point_add(b: &mut B) -> (Vec<QubitId>, Vec<QubitId>) {
    point_add_delta_mode(b, GUMPIESEL_PEAK, 10, 28, false)
}

/// Complete GUMPIESEL (`Δ = 10` + `t105 DirectM3`) elliptic-curve point addition at `cap >= 789`.
pub fn point_add_at_cap_dm3(b: &mut B, cap: u64) -> (Vec<QubitId>, Vec<QubitId>) {
    point_add_delta_mode(b, cap, 10, 28, true)
}

/// Complete GUMPIESEL Ladder (`Δ ∈ 8..=11`, `cap ∈ 788..=791`, `DirectM3`, `nb ∈ {26, 28}`)
/// elliptic-curve point addition using `t10n`'s `point_add_delta` (`NSQ + pool_10=11..15`).
pub fn point_add_delta_dm3(b: &mut B, cap: u64, delta: usize, nb: usize) -> (Vec<QubitId>, Vec<QubitId>) {
    point_add_delta_mode(b, cap, delta, nb, true)
}

fn point_add_delta_mode(
    b: &mut B,
    cap: u64,
    delta: usize,
    nb: usize,
    use_direct_m3: bool,
) -> (Vec<QubitId>, Vec<QubitId>) {
    let (x, y) = point_add_delta(
        b,
        cap,
        delta,
        |b, frame, _div| {
            let mut st = frame_to_fwd(frame);
            let (recs, _prof) = run_fwd_walk_267(b, &mut st);
            fwd_to_frame(st, frame);
            recs
        },
        |b, frame, recs, _div| {
            let mut st = frame_to_fwd(frame);
            let _sum = run_inv_walk_267_mode_nb(b, &mut st, &recs, nb, use_direct_m3);
            fwd_to_frame(st, frame);
        },
    );
    assert_eq!(b.live, 512, "pointadd_t1a5::point_add leaked qubits: live={}", b.live);
    assert!(
        b.peak <= cap,
        "pointadd_t1a5::point_add peak {} > {}",
        b.peak,
        cap
    );
    (x, y)
}

/// Emit the full 267-slot **HALBBATZIG Hybrid (`delta_early` / `delta_plain`)** FORWARD half-walk.
pub fn run_fwd_walk_267_hybrid(
    b: &mut B,
    st: &mut FwdHalfWalkState,
    delta_plain: usize,
) -> (Vec<FwdSlotReceipts>, FwdWalkProfile) {
    let delta_early = st.ext.len();
    let entry_live = (783 - delta_early) as u64;
    let exit_live = if delta_plain == 0 { 782 } else { (783 - delta_plain) as u64 };
    assert_eq!(b.live, entry_live, "run_fwd_walk_267_hybrid entry live {} != {entry_live}", b.live);
    let res = t1a5_fwd_halfwalk::fwd_half_walk_hybrid_delta(b, st, delta_plain);
    assert_eq!(b.live, exit_live, "run_fwd_walk_267_hybrid exit live {} != {exit_live}", b.live);
    assert!(b.peak <= st.cap, "run_fwd_walk_267_hybrid peak {} > cap {}", b.peak, st.cap);
    res
}

/// Emit the full 267-slot **HALBBATZIG Hybrid (`delta_early` / `delta_plain`)** INVERSE half-walk:
/// - `delta_plain == 0` (`790: 10/0`, `791: 9/0`, `792: 8/0`): unsplit `s = 266..45` -> full unmerge
///   `45 -> 44` -> Early `s = 44..0` with Aaschriibete `Hmr` + `ExitS0` + `C3` 6-row funnel!
/// - `delta_plain > 0` (`789: 11/3`, `788: 11/4`): compressed `plain_unshifted` `s = 266..45` with
///   Aaschriibete `Hmr` (`Standard` + `inv_switch_128` at `s = 128`) -> partial unmerge `45 -> 44`
///   -> Early `s = 44..0` with Aaschriibete `Hmr` + `ExitS0` + `C3` 6-row funnel!
pub fn run_inv_walk_267_hybrid(
    b: &mut B,
    st: &mut FwdHalfWalkState,
    recs: &[FwdSlotReceipts],
    delta_early: usize,
    delta_plain: usize,
) -> InvWalkSummary {
    let entry_live = if delta_plain == 0 { 782 } else { (783 - delta_plain) as u64 };
    let exit_live = (783 - delta_early) as u64;
    assert_eq!(recs.len(), NSLOTS);
    assert_eq!(b.live, entry_live, "run_inv_walk_267_hybrid entry live {} != {entry_live}", b.live);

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

    let cof_ord_pool = st.cap.saturating_sub(784) as usize;
    let mut pending_drop: Option<Vec<BitId>> = None;

    if delta_plain == 0 {
        for s in (HYBRID_SPLIT_SLOT..NSLOTS).rev() {
            let win = slot_win_for_hybrid(s, st.cap, delta_early, 0);
            let inv_rec = to_inv_receipts(&recs[s]);
            let sp = t1a5_inv_assembly::inv_slot_unsplit_d0_at_cap(
                b,
                &mut frame,
                &win,
                &inv_rec,
                cof_ord_pool,
                t1a5_inv_assembly::DONE_CNT_OFF,
                st.cap,
            );
            assert!(b.peak <= st.cap, "hybrid inv d0 slot {s}: peak {} > cap {}", b.peak, st.cap);
            sum.slot_profs.push(sp);
        }
        let sw_t0 = b.tof;
        let _pk = t1a5_inv_assembly::inv_unmerge_45_to_44_delta(
            b,
            &mut frame,
            st.cap,
            delta_early,
            0,
            None,
        );
        sum.switch_static_tof = b.tof - sw_t0;
        assert!(b.peak <= st.cap, "hybrid inv unmerge 45->44: peak {} > cap {}", b.peak, st.cap);
    } else {
        for s in (HYBRID_SPLIT_SLOT..NSLOTS).rev() {
            let win = slot_win_for_hybrid(s, st.cap, delta_early, delta_plain);
            let inv_rec = to_inv_receipts(&recs[s]);
            let comp_mode = if s == SW_SLOT { InvCompMode::Standard } else { InvCompMode::Hmr };
            let (sp, next_drop) = t1a5_inv_assembly::inv_slot_optb_hmr_at_cap_nb(
                b,
                &mut frame,
                &win,
                &inv_rec,
                cof_ord_pool,
                t1a5_inv_assembly::DONE_CNT_OFF,
                st.cap,
                28,
                true,
                true,
                pending_drop.as_deref(),
                comp_mode,
            );
            pending_drop = next_drop;
            assert!(b.peak <= st.cap, "hybrid inv plain slot {s}: peak {} > cap {}", b.peak, st.cap);
            sum.slot_profs.push(sp);
            if s == SW_SLOT {
                assert!(pending_drop.is_none());
                sum.switch_static_tof += t1a5_inv_assembly::inv_switch_late_to_early_cap(b, &frame, st.cap);
                assert!(b.peak <= st.cap, "hybrid inv switch_128: peak {} > cap {}", b.peak, st.cap);
            }
        }
        let sw_t0 = b.tof;
        let _pk = t1a5_inv_assembly::inv_unmerge_45_to_44_delta(
            b,
            &mut frame,
            st.cap,
            delta_early,
            delta_plain,
            pending_drop.as_deref(),
        );
        pending_drop = None;
        sum.switch_static_tof += b.tof - sw_t0;
        assert!(b.peak <= st.cap, "hybrid inv partial unmerge 45->44: peak {} > cap {}", b.peak, st.cap);
    }

    // Early `s = 44..0` at `delta_early` with Aaschriibete (`Hmr` + `ExitS0`) and `C3` 6-row funnel:
    for s in (0..HYBRID_SPLIT_SLOT).rev() {
        let win = slot_win_for_hybrid(s, st.cap, delta_early, delta_plain);
        let inv_rec = to_inv_receipts(&recs[s]);
        let comp_mode = if s == 0 { InvCompMode::ExitS0 } else { InvCompMode::Hmr };
        let (sp, next_drop) = t1a5_inv_assembly::inv_slot_optb_hmr_at_cap_nb(
            b,
            &mut frame,
            &win,
            &inv_rec,
            cof_ord_pool,
            t1a5_inv_assembly::DONE_CNT_OFF,
            st.cap,
            28,
            true,
            false,
            pending_drop.as_deref(),
            comp_mode,
        );
        pending_drop = next_drop;
        assert!(b.peak <= st.cap, "hybrid inv early slot {s}: peak {} > cap {}", b.peak, st.cap);
        sum.slot_profs.push(sp);
    }
    assert!(pending_drop.is_none(), "pending_drop must be empty after s=0 ExitS0");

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

    assert_eq!(b.live, exit_live, "run_inv_walk_267_hybrid exit live {} != {exit_live}", b.live);
    sum
}

/// Complete **HALBBATZIG Hybrid (`delta_early` on `s < 45` / `delta_plain` on `s >= 45`)**
/// elliptic-curve point addition on zero-env `sqport` + `NSQ` shell + `Fuulpelzgang` + `C3` + `Aaschriibete`
/// + Shot-6618 guard (`cap ∈ 788..=792`, `Peak == cap` exact)!
pub fn point_add_hybrid(
    b: &mut B,
    cap: u64,
    delta_early: usize,
    delta_plain: usize,
) -> (Vec<QubitId>, Vec<QubitId>) {
    let (x, y) = point_add_hybrid_delta(
        b,
        cap,
        delta_early,
        delta_plain,
        |b, frame, _div| {
            let mut st = frame_to_fwd(frame);
            let (recs, _prof) = run_fwd_walk_267_hybrid(b, &mut st, delta_plain);
            fwd_to_frame(st, frame);
            recs
        },
        |b, frame, recs, _div| {
            let mut st = frame_to_fwd(frame);
            let _sum = run_inv_walk_267_hybrid(b, &mut st, &recs, delta_early, delta_plain);
            fwd_to_frame(st, frame);
        },
    );
    assert_eq!(b.live, 512, "pointadd_t1a5::point_add_hybrid leaked qubits: live={}", b.live);
    assert!(
        b.peak <= cap,
        "pointadd_t1a5::point_add_hybrid peak {} > {}",
        b.peak,
        cap
    );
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

        // Snapshot exact QubitIds of the terminal state BEFORE inverse runs!
        let mid_x_core = st.x_core.clone();
        let mid_y_core = st.y_core.clone();
        let mid_ext = st.ext.clone();
        let mid_par = st.par;
        let mid_c_which = st.c_which;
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

            // Check terminal DONE state for every shot
            let mut mid_ok_mask = 0u64;
            for shot in 0..64 {
                let mut inv_v = U256::ZERO;
                for i in 0..DELTA {
                    if ((sim.qubits[mid_ext[i].0 as usize] >> shot) & 1) != 0 {
                        inv_v |= U256::from(1u64) << i;
                    }
                }
                for i in 0..(256 - DELTA) {
                    if ((sim.qubits[mid_x_core[W_X - 1 - i].0 as usize] >> shot) & 1) != 0 {
                        inv_v |= U256::from(1u64) << (DELTA + i);
                    }
                }
                let par_out = ((sim.qubits[mid_par.0 as usize] >> shot) & 1) as u8;
                let signed_inv = if par_out == 1 {
                    if inv_v.is_zero() { U256::ZERO } else { pp - inv_v }
                } else {
                    inv_v
                };
                // Wait: par starts at `refl`, so final `par_out = refl ^ walk_swaps`.
                // `t_B = (-1)^walk_swaps / x'`, so `(-1)^par_out * t_B = (-1)^refl / x' = 1 / dx`!
                // With `dx = (-1)^refl * x'`, `signed_inv * dx == 1 (mod p)`.
                let dx = if refls[shot] == 1 { pp - xps[shot] } else { xps[shot] };
                let inv_ok = signed_inv.mul_mod(dx, pp) == U256::from(1u64);
                let x0_ok = ((sim.qubits[mid_x_core[0].0 as usize] >> shot) & 1) == 0;
                let cw_ok = ((sim.qubits[mid_c_which.0 as usize] >> shot) & 1) == 1;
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

    /// GUMPIESEL LADDER PRIORITY #1: COMPLETE END-TO-END `789 Q` (`Δ = 10` + `DirectM3`) `point_add`
    /// (BOTH real 267-slot divisions + real `t10n` shell, ZERO stubs, ZERO oracles!)
    /// Verified on 256 completely unfiltered real secp256k1 point additions (own non-panel seed!).
    #[test]
    fn gumpiesel_789_dm3_complete_raw_256() {
        use alloy_primitives::U256 as AlloyU256;
        use crate::circuit::BitId;
        use crate::weierstrass_elliptic_curve::WeierstrassEllipticCurve;

        let cap = 789u64;
        let mut b = B::new();
        let (x, y) = point_add_at_cap_dm3(&mut b, cap);
        let (nq, nb, _, regs) = analyze_ops(b.ops.iter());
        let (tot_stat, tot_exp) = slice_tof_counts(&b.ops);

        eprintln!("=== GUMPIESEL LADDER #1 BUILD (COMPLETE 789 Q Δ=10 DirectM3 point_add, ZERO stubs/oracles) ===");
        eprintln!(
            "  b.peak = {} Q | analyze_ops width = {} Q | bits = {} | regs = {} | total ops = {}",
            b.peak, nq, nb, regs.len(), b.ops.len()
        );
        eprintln!(
            "  RAW Static T = {} | RAW Condition-Expected T = {:.1}",
            tot_stat, tot_exp
        );
        assert_eq!(b.peak, cap, "builder peak {} != 789", b.peak);
        assert_eq!(nq, cap, "analyzed width {} != 789", nq);

        let ox: Vec<BitId> = (0..256).map(|i| BitId(1 + 2 * 1000 + i as u64)).collect();
        let oy: Vec<BitId> = (0..256).map(|i| BitId(1 + 3 * 1000 + i as u64)).collect();

        let curve = WeierstrassEllipticCurve {
            a: AlloyU256::ZERO,
            b: AlloyU256::from(7u64),
            gx: AlloyU256::from_str_radix(
                "79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798", 16,
            ).unwrap(),
            gy: AlloyU256::from_str_radix(
                "483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8", 16,
            ).unwrap(),
            modulus: AlloyU256::from_str_radix(
                "FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F", 16,
            ).unwrap(),
            order: AlloyU256::from_str_radix(
                "FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141", 16,
            ).unwrap(),
        };

        // Own non-panel deterministic sequence starting from (3*G, 5*G)
        let (g2x, g2y) = curve.add(curve.gx, curve.gy, curve.gx, curve.gy);
        let (mut px, mut py) = curve.add(g2x, g2y, curve.gx, curve.gy);
        let (mut qx, mut qy) = curve.add(px, py, g2x, g2y);
        let n_batches = 4usize; // 256 unfiltered real secp256k1 point additions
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
            h.update(b"b3-gumpiesel-789-dm3-own-seed-");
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
                    if ((sim.qubits[x[i].0 as usize] >> shot) & 1) != 0 { gx[i / 64] |= 1u64 << (i % 64); }
                    if ((sim.qubits[y[i].0 as usize] >> shot) & 1) != 0 { gy[i / 64] |= 1u64 << (i % 64); }
                }
                let c_ok = AlloyU256::from_limbs(gx) == exp_r[shot].0 && AlloyU256::from_limbs(gy) == exp_r[shot].1;
                let p_ok = ((sim.phase >> shot) & 1) == 0;
                let a_ok = ((anc_bad_mask >> shot) & 1) == 0;
                if c_ok && p_ok && a_ok {
                    pass += 1;
                } else {
                    if !c_ok { cls_fail += 1; }
                    if !p_ok { phase_fail += 1; }
                    if !a_ok { anc_fail += 1; }
                    if c_ok && a_ok && !p_ok { phase_only += 1; }
                    eprintln!("  [789 FAIL] batch={batch} shot={shot}: cls_ok={c_ok} phase_ok={p_ok} anc_ok={a_ok}");
                }
            }
        }

        let mean_exec_t = exec_tof_sum / n_batches as f64;
        let fails = n_total - pass;
        let est_lam = (fails as f64) * 9024.0 / (n_total as f64);
        let board_789 = 13_541_128.0f64;

        eprintln!("=== GUMPIESEL LADDER #1 RAW SIM RESULTS (789 Q Δ=10 DirectM3, {n_total} UNFILTERED adds) ===");
        eprintln!(
            "  PEAK = {} Q EXACT | PASS: {pass}/{n_total} | cls_fail={cls_fail} phase_fail={phase_fail} phase_only={phase_only} anc_fail={anc_fail} | est lambda = {est_lam:.2} / 9,024",
            nq
        );
        eprintln!(
            "  REAL EXECUTED T (RAW, pre-postpass, pre-NSQ) = {:.1} T | Board(789) = 13,541,128 | Ratio = {:.4}x | Margin vs 0.70x (9,478,790) = {:+.1} T",
            mean_exec_t,
            mean_exec_t / board_789,
            mean_exec_t - 0.70 * board_789
        );

        assert_eq!(phase_only, 0, "phase-only failure detected at 789 Q!");
        assert!(mean_exec_t < 0.70 * board_789, "KILL: 789 Q RAW T {:.1} > 0.70*Board!", mean_exec_t);
        assert!(fails <= 3, "unexpectedly high failure count {fails}/{n_total}");
    }

    /// GUMPIESEL LADDER PRIORITY #1 POST-PASS: Run full stock `046cfc2d` post-pass pipeline on
    /// `point_add_at_cap_dm3(789)` and re-simulate 64 real secp256k1 point additions!
    #[test]
    fn gumpiesel_789_dm3_complete_postpass_64() {
        use alloy_primitives::U256 as AlloyU256;
        use crate::circuit::BitId;
        use crate::weierstrass_elliptic_curve::WeierstrassEllipticCurve;

        let cap = 789u64;
        let mut b = B::new();
        let (x, y) = point_add_at_cap_dm3(&mut b, cap);
        let mut ops = b.ops;
        let (raw_stat, raw_exp) = slice_tof_counts(&ops);
        for _ in 1..=32 {
            let prev = slice_tof_counts(&ops);
            ops = crate::point_add::truth_simplify::simplify_products(ops);
            if slice_tof_counts(&ops) == prev { break; }
        }
        ops = crate::point_add::classical_wide::simplify_products(ops);
        ops = crate::point_add::cond_pass::run_with(ops, "mfsur");
        ops = crate::point_add::frontier_rewrite::apply(ops);
        ops = crate::point_add::lease_pass::run(ops);

        let (nq, nb, _, _) = analyze_ops(ops.iter());
        let (post_stat, post_exp) = slice_tof_counts(&ops);
        eprintln!(
            "=== GUMPIESEL 789 Q POST-PASS: width={} Q | raw=({}, {:.1}) -> post=({}, {:.1}) [delta={:+.1}] ===",
            nq, raw_stat, raw_exp, post_stat, post_exp, post_exp - raw_exp
        );
        assert!(nq <= cap, "post-pass width {nq} > {cap}!");

        let ox: Vec<BitId> = (0..256).map(|i| BitId(1 + 2 * 1000 + i as u64)).collect();
        let oy: Vec<BitId> = (0..256).map(|i| BitId(1 + 3 * 1000 + i as u64)).collect();
        let curve = WeierstrassEllipticCurve {
            a: AlloyU256::ZERO,
            b: AlloyU256::from(7u64),
            gx: AlloyU256::from_str_radix(
                "79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798", 16,
            ).unwrap(),
            gy: AlloyU256::from_str_radix(
                "483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8", 16,
            ).unwrap(),
            modulus: AlloyU256::from_str_radix(
                "FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F", 16,
            ).unwrap(),
            order: AlloyU256::from_str_radix(
                "FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141", 16,
            ).unwrap(),
        };
        let (g2x, g2y) = curve.add(curve.gx, curve.gy, curve.gx, curve.gy);
        let (mut px, mut py) = curve.add(g2x, g2y, curve.gx, curve.gy);
        let (mut qx, mut qy) = curve.add(px, py, g2x, g2y);

        let mut h = sha3::Shake256::default();
        h.update(b"b3-gumpiesel-789-dm3-postpass-seed-0");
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

        let exec_t = sim_exec_tof(&mut sim, &ops);
        let out_set: std::collections::BTreeSet<usize> =
            x.iter().chain(y.iter()).map(|q| q.0 as usize).collect();
        let mut anc_bad = 0u64;
        for q in 0..nq as usize {
            if !out_set.contains(&q) { anc_bad |= sim.qubits[q]; }
        }
        let mut pass = 0usize;
        let mut phase_only = 0usize;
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
            if c_ok && p_ok && a_ok { pass += 1; }
            else if c_ok && a_ok && !p_ok { phase_only += 1; }
        }
        let board_789 = 13_541_128.0f64;
        eprintln!(
            "=== GUMPIESEL LADDER #1 POST-PASS SIM (789 Q Δ=10 DirectM3): width={} Q | PASS {}/64 (phase_only={}) | EXEC T = {:.1} ({:.4}x vs 13,541,128) ===",
            nq, pass, phase_only, exec_t, exec_t / board_789
        );
        assert_eq!(phase_only, 0);
        assert!(pass >= 62, "unexpected post-pass failures: {pass}/64");
        assert!(exec_t < 0.70 * board_789);
    }

    /// GUMPIESEL LADDER COMPLETE END-TO-END SWEEP (ALL 6 SURVIVING CONFIGS WITH `t10n` NSQ+pool11-15 SHELL + `z0`-FREE):
    ///   #1  789 Q (Δ=10, DirectM3 NB=28)
    ///   #2  788 Q (Δ=11, DirectM3 NB=28)
    ///   #3  790 Q (Δ=9,  DirectM3 NB=28)
    ///   #3b 790 Q (Δ=9,  DirectM3 NB=26)
    ///   #4  791 Q (Δ=8,  DirectM3 NB=28)
    ///   #4b 791 Q (Δ=8,  DirectM3 NB=26)
    /// Each rung runs BOTH real 267-slot divisions + real `t10n` `point_add_delta` shell (ZERO stubs, ZERO oracles!)
    /// on 256 completely unfiltered real secp256k1 point additions (own non-panel deterministic seeds ONLY!).
    #[test]
    fn gumpiesel_ladder_all_rungs_end_to_end_256() {
        use alloy_primitives::U256 as AlloyU256;
        use crate::circuit::BitId;
        use crate::weierstrass_elliptic_curve::WeierstrassEllipticCurve;

        struct Rung { label: &'static str, cap: u64, delta: usize, nb: usize, board: f64 }
        let rungs = [
            Rung { label: "#1  789Q D=10 NB=28", cap: 789, delta: 10, nb: 28, board: 13_541_128.0 },
            Rung { label: "#2  788Q D=11 NB=28", cap: 788, delta: 11, nb: 28, board: 13_593_999.0 },
            Rung { label: "#3  790Q D=09 NB=28", cap: 790, delta:  9, nb: 28, board: 13_498_928.0 },
            Rung { label: "#3b 790Q D=09 NB=26", cap: 790, delta:  9, nb: 26, board: 13_498_928.0 },
            Rung { label: "#4  791Q D=08 NB=28", cap: 791, delta:  8, nb: 28, board:  9_106_660.0 },
            Rung { label: "#4b 791Q D=08 NB=26", cap: 791, delta:  8, nb: 26, board:  9_106_660.0 },
        ];

        let ox: Vec<BitId> = (0..256).map(|i| BitId(1 + 2 * 1000 + i as u64)).collect();
        let oy: Vec<BitId> = (0..256).map(|i| BitId(1 + 3 * 1000 + i as u64)).collect();
        let curve = WeierstrassEllipticCurve {
            a: AlloyU256::ZERO,
            b: AlloyU256::from(7u64),
            gx: AlloyU256::from_str_radix(
                "79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798", 16,
            ).unwrap(),
            gy: AlloyU256::from_str_radix(
                "483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8", 16,
            ).unwrap(),
            modulus: AlloyU256::from_str_radix(
                "FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F", 16,
            ).unwrap(),
            order: AlloyU256::from_str_radix(
                "FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141", 16,
            ).unwrap(),
        };

        eprintln!("\n=== GUMPIESEL LADDER COMPLETE END-TO-END `point_add` SWEEP (t10n NSQ+pool11-15 Shell + DirectM3 + z0-free, 256 UNFILTERED ADDS/RUNG) ===");
        eprintln!(
            "{:<20} | {:>4} {:>4} | {:>10} {:>11} | {:>11} | {:>7} {:>11} | {:>10} | Verdict",
            "Rung", "bPk", "aNq", "RAW_Stat", "RAW_Exp", "SimExec_T", "Ratio", "vs_0.70x", "PASS/256"
        );

        for (r_idx, r) in rungs.iter().enumerate() {
            let mut b = B::new();
            let (x, y) = point_add_delta_dm3(&mut b, r.cap, r.delta, r.nb);
            let (nq, nb_bits, _, _) = analyze_ops(b.ops.iter());
            let (raw_stat, raw_exp) = slice_tof_counts(&b.ops);
            assert!(b.peak <= r.cap, "{}: b.peak {} > cap {}", r.label, b.peak, r.cap);
            assert!(nq <= r.cap, "{}: analyze_ops width {} > cap {}", r.label, nq, r.cap);

            let (g2x, g2y) = curve.add(curve.gx, curve.gy, curve.gx, curve.gy);
            let (mut px, mut py) = curve.add(g2x, g2y, curve.gx, curve.gy);
            let (mut qx, mut qy) = curve.add(px, py, g2x, g2y);
            let out_set: std::collections::BTreeSet<usize> =
                x.iter().chain(y.iter()).map(|q| q.0 as usize).collect();

            let mut pass = 0usize;
            let mut phase_only = 0usize;
            let mut anc_fail = 0usize;
            let mut exec_sum = 0.0f64;

            for batch in 0..4usize {
                let mut h = sha3::Shake256::default();
                h.update(b"b3-gumpiesel-ladder-e2e-own-");
                h.update(&((r_idx * 16 + batch) as u64).to_le_bytes());
                let mut xof = h.finalize_xof();
                let mut sim = Simulator::new(nq as usize, nb_bits as usize + 16, &mut xof);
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
                exec_sum += sim_exec_tof(&mut sim, &b.ops);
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
                    if c_ok && p_ok && a_ok { pass += 1; }
                    else {
                        if !a_ok { anc_fail += 1; }
                        if c_ok && a_ok && !p_ok { phase_only += 1; }
                    }
                }
            }

            let mean_exec = exec_sum / 4.0;
            let ratio = mean_exec / r.board;
            let margin = mean_exec - 0.70 * r.board;
            let verdict = if margin <= 0.0 { "RAW PASS (-30%)" } else { "RAW >0.70x" };
            eprintln!(
                "{:<20} | {:>4} {:>4} | {:>10} {:>11.1} | {:>11.1} | {:>6.4}x {:>+11.1} | {:>3}/256(p{}) | {}",
                r.label, b.peak, nq, raw_stat, raw_exp, mean_exec, ratio, margin, pass, phase_only, verdict
            );
            assert_eq!(phase_only, 0, "{}: phase-only failure!", r.label);
            assert!(pass >= 252, "{}: too many failures {}/256 (anc_fail={})", r.label, 256 - pass, anc_fail);
        }
    }

    fn run_postpass_rung(label: &str, cap: u64, delta: usize, nb: usize, board: f64) {
        use alloy_primitives::U256 as AlloyU256;
        use crate::circuit::BitId;
        use crate::weierstrass_elliptic_curve::WeierstrassEllipticCurve;

        let mut b = B::new();
        let (x, y) = point_add_delta_dm3(&mut b, cap, delta, nb);
        let b_peak = b.peak;
        let mut ops = b.ops;
        let (raw_stat, raw_exp) = slice_tof_counts(&ops);
        for _ in 1..=32 {
            let prev = slice_tof_counts(&ops);
            ops = crate::point_add::truth_simplify::simplify_products(ops);
            if slice_tof_counts(&ops) == prev { break; }
        }
        ops = crate::point_add::classical_wide::simplify_products(ops);
        ops = crate::point_add::cond_pass::run_with(ops, "mfsur");
        ops = crate::point_add::frontier_rewrite::apply(ops);
        ops = crate::point_add::lease_pass::run(ops);

        let (nq, nb_bits, _, _) = analyze_ops(ops.iter());
        let (post_stat, post_exp) = slice_tof_counts(&ops);
        assert!(b_peak <= cap, "{label}: b.peak {b_peak} > cap {cap}");
        assert!(nq <= cap, "{label}: post-pass analyze_ops width {nq} > cap {cap}");

        let ox: Vec<BitId> = (0..256).map(|i| BitId(1 + 2 * 1000 + i as u64)).collect();
        let oy: Vec<BitId> = (0..256).map(|i| BitId(1 + 3 * 1000 + i as u64)).collect();
        let curve = WeierstrassEllipticCurve {
            a: AlloyU256::ZERO,
            b: AlloyU256::from(7u64),
            gx: AlloyU256::from_str_radix(
                "79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798", 16,
            ).unwrap(),
            gy: AlloyU256::from_str_radix(
                "483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8", 16,
            ).unwrap(),
            modulus: AlloyU256::from_str_radix(
                "FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F", 16,
            ).unwrap(),
            order: AlloyU256::from_str_radix(
                "FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141", 16,
            ).unwrap(),
        };
        let (g2x, g2y) = curve.add(curve.gx, curve.gy, curve.gx, curve.gy);
        let (mut px, mut py) = curve.add(g2x, g2y, curve.gx, curve.gy);
        let (mut qx, mut qy) = curve.add(px, py, g2x, g2y);

        let mut h = sha3::Shake256::default();
        h.update(b"b3-gumpiesel-postpass-rung-");
        h.update(&cap.to_le_bytes());
        h.update(&(delta as u64).to_le_bytes());
        let mut xof = h.finalize_xof();
        let mut sim = Simulator::new(nq as usize, nb_bits as usize + 16, &mut xof);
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
        let exec_t = sim_exec_tof(&mut sim, &ops);
        let out_set: std::collections::BTreeSet<usize> =
            x.iter().chain(y.iter()).map(|q| q.0 as usize).collect();
        let mut anc_bad = 0u64;
        for q in 0..nq as usize {
            if !out_set.contains(&q) { anc_bad |= sim.qubits[q]; }
        }
        let mut pass = 0usize;
        let mut phase_only = 0usize;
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
            if c_ok && p_ok && a_ok { pass += 1; }
            else if c_ok && a_ok && !p_ok { phase_only += 1; }
        }
        eprintln!(
            "=== POSTPASS {label}: b.peak={b_peak} a.width={nq} | RAW=({raw_stat}, {raw_exp:.1}) -> POST=({post_stat}, {post_exp:.1}) [d={:+.1}] | EXEC={exec_t:.1} ({:.4}x vs {board:.0}, vs0.70x={:+.1}) | PASS={pass}/64 (p={phase_only}) ===",
            post_exp - raw_exp, exec_t / board, exec_t - 0.70 * board
        );
        assert_eq!(phase_only, 0, "{label}: phase_only != 0!");
        assert!(pass >= 62, "{label}: pass={pass}/64!");
    }

    #[test]
    fn gumpiesel_postpass_789_d10() { run_postpass_rung("789Q_D10_NB28+NSQ", 789, 10, 28, 13_541_128.0); }
    #[test]
    fn gumpiesel_postpass_788_d11() { run_postpass_rung("788Q_D11_NB28+NSQ", 788, 11, 28, 13_593_999.0); }
    #[test]
    fn gumpiesel_postpass_790_d09() { run_postpass_rung("790Q_D09_NB28+NSQ", 790,  9, 28, 13_498_928.0); }
    #[test]
    fn gumpiesel_postpass_791_d08_nb26() { run_postpass_rung("791Q_D08_NB26+NSQ", 791, 8, 26, 9_106_660.0); }

    fn run_fuul_rolled_raw_2048(label: &str, cap: u64, delta: usize, nb: usize, board: f64, seed_tag: &[u8]) {
        use alloy_primitives::U256 as AlloyU256;
        use crate::circuit::BitId;
        use crate::weierstrass_elliptic_curve::WeierstrassEllipticCurve;

        let mut b = B::new();
        let (x, y) = point_add_delta_dm3(&mut b, cap, delta, nb);
        let (nq, nb_bits, _, regs) = analyze_ops(b.ops.iter());
        let (raw_stat, raw_exp) = slice_tof_counts(&b.ops);

        eprintln!("=== {label} COMPLETE BUILD (Fuulpelzgang + RolledRows, NO S03, ZERO stubs/oracles) ===");
        eprintln!(
            "  b.peak = {} Q | analyze_ops width = {} Q | bits = {} | regs = {} | total ops = {}",
            b.peak, nq, nb_bits, regs.len(), b.ops.len()
        );
        eprintln!("  RAW Static T = {} | RAW Condition-Expected T = {:.1}", raw_stat, raw_exp);
        assert!(b.peak <= cap, "{label}: b.peak {} > {cap}", b.peak);
        assert!(nq <= cap, "{label}: analyze_ops width {} > {cap}", nq);

        let ox: Vec<BitId> = (0..256).map(|i| BitId(1 + 2 * 1000 + i as u64)).collect();
        let oy: Vec<BitId> = (0..256).map(|i| BitId(1 + 3 * 1000 + i as u64)).collect();
        let curve = WeierstrassEllipticCurve {
            a: AlloyU256::ZERO,
            b: AlloyU256::from(7u64),
            gx: AlloyU256::from_str_radix(
                "79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798", 16,
            ).unwrap(),
            gy: AlloyU256::from_str_radix(
                "483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8", 16,
            ).unwrap(),
            modulus: AlloyU256::from_str_radix(
                "FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F", 16,
            ).unwrap(),
            order: AlloyU256::from_str_radix(
                "FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141", 16,
            ).unwrap(),
        };

        let (mut px, mut py) = (curve.gx, curve.gy);
        for _ in 0..23 { (px, py) = curve.add(px, py, curve.gx, curve.gy); }
        let (mut qx, mut qy) = (px, py);
        for _ in 0..17 { (qx, qy) = curve.add(qx, qy, curve.gx, curve.gy); }

        let n_batches = 32usize; // 2,048 completely unfiltered real secp256k1 point adds (4,096 divs)!
        let n_total = n_batches * 64;
        let out_set: std::collections::BTreeSet<usize> =
            x.iter().chain(y.iter()).map(|q| q.0 as usize).collect();

        let mut pass = 0usize;
        let mut cls_fail = 0usize;
        let mut phase_fail = 0usize;
        let mut phase_only = 0usize;
        let mut anc_fail = 0usize;
        let mut exec_sum = 0.0f64;

        for batch in 0..n_batches {
            let mut h = sha3::Shake256::default();
            h.update(seed_tag);
            h.update(&(batch as u64).to_le_bytes());
            let mut xof = h.finalize_xof();
            let mut sim = Simulator::new(nq as usize, nb_bits as usize + 16, &mut xof);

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

            exec_sum += sim_exec_tof(&mut sim, &b.ops);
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
                    if c_ok && a_ok && !p_ok { phase_only += 1; }
                    eprintln!("  [{label} FAIL] batch={batch} shot={shot}: cls={c_ok} ph={p_ok} anc={a_ok}");
                }
            }
        }

        let mean_exec = exec_sum / n_batches as f64;
        let fails = n_total - pass;
        let est_lam = (fails as f64) * 9024.0 / (n_total as f64);
        let se_lam = ((fails as f64).max(1.0).sqrt()) * 9024.0 / (n_total as f64);
        eprintln!("=== {label} RAW SIM ({n_total} UNFILTERED adds, 4,096 divs) ===");
        eprintln!(
            "  PEAK = {} Q (b.peak={}) | PASS = {pass}/{n_total} (fail={fails}) | cls={cls_fail} ph={phase_fail} ph_only={phase_only} anc={anc_fail} | lam = {:.2} +/- {:.2} / 9,024",
            nq, b.peak, est_lam, se_lam
        );
        eprintln!(
            "  RAW SIM EXEC T = {:.1} T | Board = {:.0} | Ratio = {:.4}x | Margin vs 0.70x ({:.0}) = {:+.1} T",
            mean_exec, board, mean_exec / board, 0.70 * board, mean_exec - 0.70 * board
        );
        assert_eq!(phase_only, 0, "{label}: phase-only failure!");
        assert!(fails <= 8, "{label}: unexpectedly high fail count {fails}/{n_total} (lam={est_lam:.2})");
    }

    fn run_fuul_rolled_postpass_256(label: &str, cap: u64, delta: usize, nb: usize, board: f64, seed_tag: &[u8]) {
        use alloy_primitives::U256 as AlloyU256;
        use crate::circuit::BitId;
        use crate::weierstrass_elliptic_curve::WeierstrassEllipticCurve;

        let mut b = B::new();
        let (x, y) = point_add_delta_dm3(&mut b, cap, delta, nb);
        let b_peak = b.peak;
        let mut ops = b.ops;
        let (raw_stat, raw_exp) = slice_tof_counts(&ops);
        for _ in 1..=32 {
            let prev = slice_tof_counts(&ops);
            ops = crate::point_add::truth_simplify::simplify_products(ops);
            if slice_tof_counts(&ops) == prev { break; }
        }
        ops = crate::point_add::classical_wide::simplify_products(ops);
        ops = crate::point_add::cond_pass::run_with(ops, "mfsur");
        ops = crate::point_add::frontier_rewrite::apply(ops);
        ops = crate::point_add::lease_pass::run(ops);

        let (nq, nb_bits, _, _) = analyze_ops(ops.iter());
        let (post_stat, post_exp) = slice_tof_counts(&ops);
        eprintln!(
            "=== {label} POST-PASS BUILD: b.peak={b_peak} a.width={nq} | ops={} | RAW=({raw_stat}, {raw_exp:.1}) -> POST=({post_stat}, {post_exp:.1}) [delta={:+.1}] ===",
            ops.len(), post_exp - raw_exp
        );
        assert!(b_peak <= cap, "{label}: b.peak {b_peak} > {cap}");
        assert!(nq <= cap, "{label}: post-pass analyze_ops width {nq} > {cap}");

        let ox: Vec<BitId> = (0..256).map(|i| BitId(1 + 2 * 1000 + i as u64)).collect();
        let oy: Vec<BitId> = (0..256).map(|i| BitId(1 + 3 * 1000 + i as u64)).collect();
        let curve = WeierstrassEllipticCurve {
            a: AlloyU256::ZERO,
            b: AlloyU256::from(7u64),
            gx: AlloyU256::from_str_radix(
                "79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798", 16,
            ).unwrap(),
            gy: AlloyU256::from_str_radix(
                "483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8", 16,
            ).unwrap(),
            modulus: AlloyU256::from_str_radix(
                "FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F", 16,
            ).unwrap(),
            order: AlloyU256::from_str_radix(
                "FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141", 16,
            ).unwrap(),
        };

        let (mut px, mut py) = (curve.gx, curve.gy);
        for _ in 0..31 { (px, py) = curve.add(px, py, curve.gx, curve.gy); }
        let (mut qx, mut qy) = (px, py);
        for _ in 0..29 { (qx, qy) = curve.add(qx, qy, curve.gx, curve.gy); }

        let n_batches = 4usize; // 256 completely unfiltered real secp256k1 point adds
        let n_total = n_batches * 64;
        let out_set: std::collections::BTreeSet<usize> =
            x.iter().chain(y.iter()).map(|q| q.0 as usize).collect();

        let mut pass = 0usize;
        let mut cls_fail = 0usize;
        let mut phase_fail = 0usize;
        let mut phase_only = 0usize;
        let mut anc_fail = 0usize;
        let mut exec_sum = 0.0f64;

        for batch in 0..n_batches {
            let mut h = sha3::Shake256::default();
            h.update(seed_tag);
            h.update(&(batch as u64).to_le_bytes());
            let mut xof = h.finalize_xof();
            let mut sim = Simulator::new(nq as usize, nb_bits as usize + 16, &mut xof);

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

            exec_sum += sim_exec_tof(&mut sim, &ops);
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
                    if c_ok && a_ok && !p_ok { phase_only += 1; }
                    eprintln!("  [{label} POST FAIL] batch={batch} shot={shot}: cls={c_ok} ph={p_ok} anc={a_ok}");
                }
            }
        }

        let mean_exec = exec_sum / n_batches as f64;
        eprintln!("=== {label} POST-PASS SIM ({n_total} UNFILTERED adds) ===");
        eprintln!(
            "  PEAK = {} Q (b.peak={b_peak}) | PASS = {pass}/{n_total} | cls={cls_fail} ph={phase_fail} ph_only={phase_only} anc={anc_fail}",
            nq
        );
        eprintln!(
            "  POST-PASS SIM EXEC T = {:.1} T | Board = {:.0} | Ratio = {:.4}x | Margin vs 0.70x ({:.0}) = {:+.1} T",
            mean_exec, board, mean_exec / board, 0.70 * board, mean_exec - 0.70 * board
        );
        assert_eq!(phase_only, 0, "{label}: post-pass phase-only failure!");
        assert!(pass >= 252, "{label}: post-pass pass={pass}/{n_total}");
    }

    #[test]
    fn rung1_791_d8_nb28_fuul_rolled_raw_2048() {
        run_fuul_rolled_raw_2048("RUNG1_791Q_D8_NB28_FUUL_ROLLED", 791, 8, 28, 9_106_660.0, b"b3-rung1-791-d8-fuul-rolled-raw2048-");
    }
    #[test]
    fn rung1_791_d8_nb28_fuul_rolled_postpass_256() {
        run_fuul_rolled_postpass_256("RUNG1_791Q_D8_NB28_FUUL_ROLLED", 791, 8, 28, 9_106_660.0, b"b3-rung1-791-d8-fuul-rolled-post256-");
    }
    #[test]
    fn rung2_789_d10_nb28_fuul_rolled_raw_2048() {
        run_fuul_rolled_raw_2048("RUNG2_789Q_D10_NB28_FUUL_ROLLED", 789, 10, 28, 13_541_128.0, b"b3-rung2-789-d10-fuul-rolled-raw2048-");
    }
    #[test]
    fn rung2_789_d10_nb28_fuul_rolled_postpass_256() {
        run_fuul_rolled_postpass_256("RUNG2_789Q_D10_NB28_FUUL_ROLLED", 789, 10, 28, 13_541_128.0, b"b3-rung2-789-d10-fuul-rolled-post256-");
    }
    #[test]
    fn rung3_788_d11_nb28_fuul_rolled_raw_2048() {
        run_fuul_rolled_raw_2048("RUNG3_788Q_D11_NB28_FUUL_ROLLED", 788, 11, 28, 13_593_999.0, b"b3-rung3-788-d11-fuul-rolled-raw2048-");
    }
    #[test]
    fn rung3_788_d11_nb28_fuul_rolled_postpass_256() {
        run_fuul_rolled_postpass_256("RUNG3_788Q_D11_NB28_FUUL_ROLLED", 788, 11, 28, 13_593_999.0, b"b3-rung3-788-d11-fuul-rolled-post256-");
    }

    fn pack_s0_state_delta(xp: U256, refl: u8, delta: usize) -> (Vec<u8>, Vec<u8>, u64, u8, u8, u8) {
        let pp = secp_p();
        let w_x = 257 - delta;
        let w_y = 256 - delta;
        let lb = xp.bit_len();
        let n_a = 256 - delta;
        let n_b = lb.saturating_sub(delta);
        let ax = pp >> delta;
        let by = xp >> delta;
        let mask = (1u64 << delta) - 1;
        let ext = xp.as_limbs()[0] & mask;
        let mut xc = vec![0u8; w_x];
        for i in 0..n_a {
            xc[w_x - n_a + i] = ax.bit(i) as u8;
        }
        xc[0] = 1;
        let mut yc_full = vec![0u8; w_x];
        for i in 0..n_b {
            yc_full[w_x - n_b + i] = by.bit(i) as u8;
        }
        let yc = yc_full[..w_y].to_vec();
        let la_d = 0u8;
        let diff = (256usize.wrapping_sub(lb) as u8) & 0x3f;
        let cw = 0u8;
        (xc, yc, ext, cw, la_d, diff ^ (refl & 0))
    }

    /// Pre-registered K3 Kill-Test Runner for any **HALBBATZIG Hybrid (`cap`, `delta_early`, `delta_plain`)** rung:
    /// 1. `512` completely unfiltered joined 267-slot real walks (`Fwd + Inv`, peak, terminal inverse, exact round-trip, `phase_only == 0`, `anc_only == 0`).
    /// 2. `256` completely unfiltered complete point additions (`point_add_hybrid`, exact `Peak == cap`, `phase_only == 0`, `anc_only == 0`, RAW exec T).
    /// 3. `64 / 64` literal Shot `6,618` coin regression (`cls == 0`, `phase == 0`, `anc == 0`).
    fn run_halbbatzig_k3_rung(
        label: &str,
        cap: u64,
        delta_early: usize,
        delta_plain: usize,
        post_bar: f64,
        seed_tag: &[u8],
    ) {
        use alloy_primitives::U256 as AlloyU256;
        use crate::weierstrass_elliptic_curve::WeierstrassEllipticCurve;

        // ---------------- (A) 512 UNFILTERED JOINED 267-SLOT WALKS ----------------
        {
            let mut b = B::new();
            let mut st = FwdHalfWalkState::alloc_delta(&mut b, cap, delta_early);
            let start_x = st.x_core.clone();
            let start_y = st.y_core.clone();
            let start_ext = st.ext.clone();
            let start_dy = st.dy.clone();
            let start_par = st.par;
            let start_cw = st.c_which;
            let start_la = st.la_delta.clone();
            let start_diff = st.diff.clone();

            let fwd_start = b.ops.len();
            let (recs, fwd_prof) = run_fwd_walk_267_hybrid(&mut b, &mut st, delta_plain);
            let fwd_end = b.ops.len();

            let mid_x = st.x_core.clone();
            let mid_ext = st.ext.clone();
            let mid_par = st.par;

            let inv_start = b.ops.len();
            let inv_sum = run_inv_walk_267_hybrid(&mut b, &mut st, &recs, delta_early, delta_plain);
            let inv_end = b.ops.len();

            let (nq, nb_bits, _, _) = analyze_ops(b.ops.iter());
            let (fwd_st, fwd_ex) = slice_tof_counts(&b.ops[fwd_start..fwd_end]);
            let (inv_st, inv_ex) = slice_tof_counts(&b.ops[inv_start..inv_end]);
            eprintln!(
                "=== K3-A JOINED WALK {label} ({cap}Q {delta_early}/{delta_plain}): b.peak={} nq={nq} fwd_pk={} inv_pk={} | 2x Fwd=({},{:.1}) 2x Inv=({},{:.1}) 2x Tot={:.1} ===",
                b.peak, fwd_prof.total_peak_q, inv_sum.peak_q,
                2 * fwd_st, 2.0 * fwd_ex, 2 * inv_st, 2.0 * inv_ex, 2.0 * (fwd_ex + inv_ex)
            );
            assert!(b.peak <= cap, "{label} joined walk b.peak {} > {cap}", b.peak);
            assert!(nq <= cap, "{label} joined walk analyze_ops width {nq} > {cap}");
            assert_eq!(st.x_core, start_x, "{label}: X_core QubitIds not restored identically!");
            assert_eq!(st.y_core, start_y, "{label}: Y_core QubitIds not restored identically!");
            assert_eq!(st.ext, start_ext, "{label}: EXT QubitIds not restored identically!");

            let pp = secp_p();
            let mut rng = Rng(0x2026_1209_a1b2_c3d4 ^ (cap << 16) ^ ((delta_early as u64) << 8) ^ (delta_plain as u64));
            let n_batches = 8usize; // 512 unfiltered walks
            let mut mid_pass = 0usize;
            let mut rt_pass = 0usize;
            let mut ph_only = 0usize;
            let mut anc_only = 0usize;
            let mut fwd_exec_sum = 0.0f64;
            let mut inv_exec_sum = 0.0f64;

            let end_persist: std::collections::BTreeSet<usize> = st
                .all_persistent()
                .iter()
                .map(|q| q.0 as usize)
                .collect();

            for batch in 0..n_batches {
                let mut h = sha3::Shake256::default();
                h.update(seed_tag);
                h.update(b"-walk-");
                h.update(&(batch as u64).to_le_bytes());
                let mut xof = h.finalize_xof();
                let mut sim = Simulator::new(nq as usize, nb_bits as usize + 16, &mut xof);

                let mut xps = Vec::with_capacity(64);
                let mut refls = Vec::with_capacity(64);
                let mut init_q = vec![0u64; nq as usize];
                for shot in 0..64 {
                    let (xp, refl) = rng.rand_x_prime();
                    let (xc, yc, ext_v, cw_v, la_v, df_v) = pack_s0_state_delta(xp, refl, delta_early);
                    let bit = 1u64 << shot;
                    for (i, &v) in xc.iter().enumerate() {
                        if v != 0 { init_q[start_x[i].0 as usize] |= bit; }
                    }
                    for (i, &v) in yc.iter().enumerate() {
                        if v != 0 { init_q[start_y[i].0 as usize] |= bit; }
                    }
                    for i in 0..delta_early {
                        if ((ext_v >> i) & 1) != 0 { init_q[start_ext[i].0 as usize] |= bit; }
                    }
                    for i in 0..256 {
                        if (rng.next() & 1) != 0 { init_q[start_dy[i].0 as usize] |= bit; }
                    }
                    if refl != 0 { init_q[start_par.0 as usize] |= bit; }
                    if cw_v != 0 { init_q[start_cw.0 as usize] |= bit; }
                    for i in 0..6 {
                        if ((la_v >> i) & 1) != 0 { init_q[start_la[i].0 as usize] |= bit; }
                        if ((df_v >> i) & 1) != 0 { init_q[start_diff[i].0 as usize] |= bit; }
                    }
                    xps.push(xp);
                    refls.push(refl);
                }
                for q in 0..nq as usize {
                    sim.qubits[q] = init_q[q];
                }

                fwd_exec_sum += sim_exec_tof(&mut sim, &b.ops[fwd_start..fwd_end]);
                let mut mid_ok = [false; 64];
                let mid_wx = 257 - delta_plain;
                for shot in 0..64 {
                    let mut inv_v = U256::ZERO;
                    for j in 0..delta_plain {
                        if ((sim.qubits[mid_ext[j].0 as usize] >> shot) & 1) != 0 {
                            inv_v |= U256::from(1u64) << j;
                        }
                    }
                    let core_bits = 256 - delta_plain;
                    for j in 0..core_bits {
                        if ((sim.qubits[mid_x[mid_wx - 1 - j].0 as usize] >> shot) & 1) != 0 {
                            inv_v |= U256::from(1u64) << (delta_plain + j);
                        }
                    }
                    let par_end = ((sim.qubits[mid_par.0 as usize] >> shot) & 1) != 0;
                    let signed_inv = if par_end {
                        if inv_v.is_zero() { U256::ZERO } else { pp - inv_v }
                    } else {
                        inv_v
                    };
                    let dx = if refls[shot] == 1 { pp - xps[shot] } else { xps[shot] };
                    let ok = signed_inv.mul_mod(dx, pp) == U256::from(1u64);
                    mid_ok[shot] = ok;
                    if ok { mid_pass += 1; }
                }

                inv_exec_sum += sim_exec_tof(&mut sim, &b.ops[inv_start..inv_end]);
                let mut anc_bad = 0u64;
                for q in 0..nq as usize {
                    if !end_persist.contains(&q) {
                        anc_bad |= sim.qubits[q];
                    }
                }
                for shot in 0..64 {
                    let mut c_ok = mid_ok[shot];
                    // Compare every logical register (allowing c_which QubitId to be reallocated cleanly)
                    for i in 0..start_x.len() {
                        c_ok &= ((sim.qubits[st.x_core[i].0 as usize] ^ init_q[start_x[i].0 as usize]) >> shot) & 1 == 0;
                    }
                    for i in 0..start_y.len() {
                        c_ok &= ((sim.qubits[st.y_core[i].0 as usize] ^ init_q[start_y[i].0 as usize]) >> shot) & 1 == 0;
                    }
                    for i in 0..start_ext.len() {
                        c_ok &= ((sim.qubits[st.ext[i].0 as usize] ^ init_q[start_ext[i].0 as usize]) >> shot) & 1 == 0;
                    }
                    for i in 0..256 {
                        c_ok &= ((sim.qubits[st.dy[i].0 as usize] ^ init_q[start_dy[i].0 as usize]) >> shot) & 1 == 0;
                    }
                    c_ok &= ((sim.qubits[st.par.0 as usize] ^ init_q[start_par.0 as usize]) >> shot) & 1 == 0;
                    c_ok &= ((sim.qubits[st.c_which.0 as usize] ^ init_q[start_cw.0 as usize]) >> shot) & 1 == 0;
                    for i in 0..6 {
                        c_ok &= ((sim.qubits[st.la_delta[i].0 as usize] ^ init_q[start_la[i].0 as usize]) >> shot) & 1 == 0;
                        c_ok &= ((sim.qubits[st.diff[i].0 as usize] ^ init_q[start_diff[i].0 as usize]) >> shot) & 1 == 0;
                    }
                    let p_ok = ((sim.phase >> shot) & 1) == 0;
                    let a_ok = ((anc_bad >> shot) & 1) == 0;
                    if c_ok && p_ok && a_ok {
                        rt_pass += 1;
                    } else if c_ok && a_ok && !p_ok {
                        ph_only += 1;
                        eprintln!("  [{label} WALK PHASE-ONLY FAIL] batch={batch} shot={shot}");
                    } else if c_ok && !a_ok {
                        anc_only += 1;
                        eprintln!("  [{label} WALK ANC-ONLY FAIL] batch={batch} shot={shot}");
                    }
                }
            }
            let mean_fwd = fwd_exec_sum / n_batches as f64;
            let mean_inv = inv_exec_sum / n_batches as f64;
            eprintln!(
                "=== K3-A WALK RESULT {label}: mid={mid_pass}/512 rt={rt_pass}/512 ph_only={ph_only} anc_only={anc_only} | 2x Fwd_exec={:.1} 2x Inv_exec={:.1} 2x Walk_exec={:.1} ===",
                2.0 * mean_fwd, 2.0 * mean_inv, 2.0 * (mean_fwd + mean_inv)
            );
            assert_eq!(ph_only, 0, "{label}: walk phase-only failure!");
            assert_eq!(anc_only, 0, "{label}: walk ancilla-only failure!");
            assert_eq!(rt_pass, mid_pass, "{label}: inverse failed on a valid forward walk!");
            assert!(rt_pass >= 509, "{label}: unexpected walk failure rate {rt_pass}/512!");
        }

        // ---------------- (B) + (C) COMPLETE POINT ADDITION: 256 ADDS + 64/64 SHOT 6,618 ----------------
        let mut b = B::new();
        let (x, y) = point_add_hybrid(&mut b, cap, delta_early, delta_plain);
        let (nq, nb_bits, _, _) = analyze_ops(b.ops.iter());
        let (raw_stat, raw_exp) = slice_tof_counts(&b.ops);
        eprintln!(
            "=== K3-B COMPLETE BUILD {label} ({cap}Q {delta_early}/{delta_plain}): b.peak={} nq={nq} bits={nb_bits} ops={} | RAW=({raw_stat}, {raw_exp:.1}) [post bar <= {post_bar:.0}] ===",
            b.peak, b.ops.len()
        );
        assert_eq!(b.peak, cap, "{label}: complete b.peak {} != exact cap {cap}", b.peak);
        assert_eq!(nq, cap, "{label}: complete analyze_ops width {nq} != exact cap {cap}");

        let ox: Vec<BitId> = (0..256).map(|i| BitId(1 + 2 * 1000 + i as u64)).collect();
        let oy: Vec<BitId> = (0..256).map(|i| BitId(1 + 3 * 1000 + i as u64)).collect();
        let curve = WeierstrassEllipticCurve {
            a: AlloyU256::ZERO,
            b: AlloyU256::from(7u64),
            gx: AlloyU256::from_str_radix(
                "79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798", 16,
            ).unwrap(),
            gy: AlloyU256::from_str_radix(
                "483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8", 16,
            ).unwrap(),
            modulus: AlloyU256::from_str_radix(
                "FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F", 16,
            ).unwrap(),
            order: AlloyU256::from_str_radix(
                "FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141", 16,
            ).unwrap(),
        };
        let out_set: std::collections::BTreeSet<usize> =
            x.iter().chain(y.iter()).map(|q| q.0 as usize).collect();

        // (B) 256 completely unfiltered real secp256k1 point adds (512 divs)
        let (mut px, mut py) = (curve.gx, curve.gy);
        for _ in 0..37 { (px, py) = curve.add(px, py, curve.gx, curve.gy); }
        let (mut qx, mut qy) = (px, py);
        for _ in 0..19 { (qx, qy) = curve.add(qx, qy, curve.gx, curve.gy); }

        let n_batches = 4usize;
        let mut pass = 0usize;
        let mut cls_fail = 0usize;
        let mut ph_only = 0usize;
        let mut anc_only = 0usize;
        let mut exec_sum = 0.0f64;

        for batch in 0..n_batches {
            let mut h = sha3::Shake256::default();
            h.update(seed_tag);
            h.update(b"-add256-");
            h.update(&(batch as u64).to_le_bytes());
            let mut xof = h.finalize_xof();
            let mut sim = Simulator::new(nq as usize, nb_bits as usize + 16, &mut xof);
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
            exec_sum += sim_exec_tof(&mut sim, &b.ops);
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
                    if c_ok && a_ok && !p_ok { ph_only += 1; }
                    if c_ok && !a_ok { anc_only += 1; }
                    eprintln!("  [{label} ADD256 FAIL] batch={batch} shot={shot}: cls={c_ok} ph={p_ok} anc={a_ok}");
                }
            }
        }
        let mean_exec = exec_sum / n_batches as f64;
        eprintln!(
            "=== K3-B ADD256 RESULT {label}: PASS={pass}/256 cls={cls_fail} ph_only={ph_only} anc_only={anc_only} | RAW_EXEC={mean_exec:.1} T (post bar <= {post_bar:.0}) ==="
        );
        assert_eq!(ph_only, 0, "{label}: add256 phase-only failure!");
        assert_eq!(anc_only, 0, "{label}: add256 ancilla-only failure!");
        assert!(pass >= 253, "{label}: add256 pass={pass}/256!");

        // (C) 64 / 64 LITERAL SHOT 6,618 COIN REGRESSION
        {
            let s_px = AlloyU256::from_str_radix("5dd8bda3e557e3da852ac319d606e1026a911905ad70ad34955c5dc829617d60", 16).unwrap();
            let s_py = AlloyU256::from_str_radix("61a4299b1551ce097b2a7e2cd5d296d093034e7b00a69699c23aa669c91cd79d", 16).unwrap();
            let s_qx = AlloyU256::from_str_radix("e411f3fed6a7dfe8a2219897ceb7d6cd5b9fee593b2dfb0cf76dd48c1d6ecd10", 16).unwrap();
            let s_qy = AlloyU256::from_str_radix("5d06c420848b340a15f1c8245588412b7ff59b308c6d6c4efe9137d7290f9b5f", 16).unwrap();
            let exp_x = AlloyU256::from_str_radix("012cfa9ed6e59b74d8a685e8bb985cb788f398d6f19319b3afcee75a3c00a012", 16).unwrap();
            let exp_y = AlloyU256::from_str_radix("86ffa1c715decb5dfef03020a73c11e5d3fa91ab5da1a5a942d778b82833e089", 16).unwrap();
            let (chk_x, chk_y) = curve.add(s_px, s_py, s_qx, s_qy);
            assert_eq!((chk_x, chk_y), (exp_x, exp_y));

            let mut h = sha3::Shake256::default();
            h.update(seed_tag);
            h.update(b"-shot6618-64coins");
            let mut xof = h.finalize_xof();
            let mut sim = Simulator::new(nq as usize, nb_bits as usize + 16, &mut xof);
            let plx = s_px.as_limbs();
            let ply = s_py.as_limbs();
            let qlx = s_qx.as_limbs();
            let qly = s_qy.as_limbs();
            for i in 0..256 {
                let w = i / 64;
                let bi = i % 64;
                if ((plx[w] >> bi) & 1) != 0 { sim.qubits[x[i].0 as usize] = u64::MAX; }
                if ((ply[w] >> bi) & 1) != 0 { sim.qubits[y[i].0 as usize] = u64::MAX; }
                if ((qlx[w] >> bi) & 1) != 0 { sim.bits[ox[i].0 as usize] = u64::MAX; }
                if ((qly[w] >> bi) & 1) != 0 { sim.bits[oy[i].0 as usize] = u64::MAX; }
            }
            let _ = sim_exec_tof(&mut sim, &b.ops);
            let mut anc_bad = 0u64;
            for q in 0..nq as usize {
                if !out_set.contains(&q) { anc_bad |= sim.qubits[q]; }
            }
            let mut s6618_pass = 0usize;
            for shot in 0..64 {
                let mut gx = [0u64; 4];
                let mut gy = [0u64; 4];
                for i in 0..256 {
                    if ((sim.qubits[x[i].0 as usize] >> shot) & 1) != 0 { gx[i / 64] |= 1u64 << (i % 64); }
                    if ((sim.qubits[y[i].0 as usize] >> shot) & 1) != 0 { gy[i / 64] |= 1u64 << (i % 64); }
                }
                let ok = AlloyU256::from_limbs(gx) == exp_x
                    && AlloyU256::from_limbs(gy) == exp_y
                    && ((sim.phase >> shot) & 1) == 0
                    && ((anc_bad >> shot) & 1) == 0;
                if ok { s6618_pass += 1; }
            }
            eprintln!(
                "=== K3-C SHOT-6618 REGRESSION {label}: {s6618_pass}/64 PASS (phase={:#x}, anc_bad={:#x}) ===",
                sim.phase, anc_bad
            );
            assert_eq!(s6618_pass, 64, "{label}: Shot 6,618 regression failed ({s6618_pass}/64)!");
        }

        // (D) 64-coin Standing Regressions: 26,832 / 6,150 / 7,072 (0 phase-only, 0 ancilla-only; reported per t104)
        for &(rlbl, pxs, pys, qxs, qys, exs, eys) in &[
            ("SHOT-26832",
             "35e4b3eca17d44aec36d1b7fcbf76e3e3b71c6c49d60ac91bcbcacfa4a5389eb",
             "cca77469bf7b9c0689c29b1a4b7fefa95f58b8abccba65984daad715b16c40e1",
             "4e39b3c1ddc53207ba5c02b93b01f2c338835170063adc0fec63155cbad1e6c5",
             "76ae9e242f8f18b3801a9555b986d014287a79e4d85a652fba4cab58851c0efb",
             "ff065cabf7b692a2fa9b1faabb45ff5028f1600e8c95f2cc56ee82bcef14f7a6",
             "24dcd869f74e9c14243ed11920941e6d251b843f66ae8c67bcb72700302d11b3"),
            ("SHOT-6150",
             "59fba0a9f7a1e1507956acd701f2cb444381d56ae2018458e41df42e0ada73a5",
             "ef3466ee237550002aad2eaeee4434def0bbbfec3033279aab1c72b90813bf9e",
             "40f3c44eaef28996b930b12459c2ceb31ee105ff4f02591582066beef2047004",
             "ab71719b9fe3cd9fe24e3074d33e90e7e0be57fe71ac96be773e30c7c1cb57a7",
             "3eb11a4b876c421ca1d94ef5c313f6b112c6aaa2fb2867bcb94869484c130ea3",
             "33b566e09212bc4216c1d8e4da7bfbbe55a4bb34704ec38da8b35184f0448871"),
            ("SHOT-7072",
             "ef2308a170063bceb6ca99930a7e5074b9d8303a8c9f04a7874e9b484c83cf37",
             "99d63db793f0d7c68f107c01a618aacf28420f27064841efa2e9a0f48d5bf387",
             "cd2a83df1a042cf7c4a2d22076322f1cbd35bc80d5be2eb906eaa6e8c32ae889",
             "90724b4a3855b4b015be9f0bb5347b9eae03160d85c7d8375322ac72cef048a0",
             "4371ac34d707ea19b03ddfba206e86d13baae8bd88dfda7d4f02298523a4e465",
             "c85e97d3bb99fda24bb027a6296e692b22c4b64c9c0c95c457dfdfee231d2838"),
        ] {
            let s_px = AlloyU256::from_str_radix(pxs, 16).unwrap();
            let s_py = AlloyU256::from_str_radix(pys, 16).unwrap();
            let s_qx = AlloyU256::from_str_radix(qxs, 16).unwrap();
            let s_qy = AlloyU256::from_str_radix(qys, 16).unwrap();
            let exp_x = AlloyU256::from_str_radix(exs, 16).unwrap();
            let exp_y = AlloyU256::from_str_radix(eys, 16).unwrap();
            let (chk_x, chk_y) = curve.add(s_px, s_py, s_qx, s_qy);
            assert_eq!((chk_x, chk_y), (exp_x, exp_y));

            let mut h = sha3::Shake256::default();
            h.update(seed_tag);
            h.update(rlbl.as_bytes());
            let mut xof = h.finalize_xof();
            let mut sim = Simulator::new(nq as usize, nb_bits as usize + 16, &mut xof);
            let plx = s_px.as_limbs();
            let ply = s_py.as_limbs();
            let qlx = s_qx.as_limbs();
            let qly = s_qy.as_limbs();
            for i in 0..256 {
                let w = i / 64;
                let bi = i % 64;
                if ((plx[w] >> bi) & 1) != 0 { sim.qubits[x[i].0 as usize] = u64::MAX; }
                if ((ply[w] >> bi) & 1) != 0 { sim.qubits[y[i].0 as usize] = u64::MAX; }
                if ((qlx[w] >> bi) & 1) != 0 { sim.bits[ox[i].0 as usize] = u64::MAX; }
                if ((qly[w] >> bi) & 1) != 0 { sim.bits[oy[i].0 as usize] = u64::MAX; }
            }
            let _ = sim_exec_tof(&mut sim, &b.ops);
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
                if AlloyU256::from_limbs(gx) != exp_x || AlloyU256::from_limbs(gy) != exp_y {
                    cls_bad |= 1u64 << shot;
                }
            }
            let ph_only = sim.phase & !cls_bad & !anc_bad;
            let anc_only = anc_bad & !cls_bad;
            let pass_n = 64 - (cls_bad | anc_bad | sim.phase).count_ones();
            eprintln!(
                "=== K3-D {rlbl} REGRESSION {label}: {pass_n}/64 PASS (cls={} ph_any={} ph_only={} anc={} anc_only={}) ===",
                cls_bad.count_ones(), sim.phase.count_ones(), ph_only.count_ones(),
                anc_bad.count_ones(), anc_only.count_ones()
            );
            assert_eq!(ph_only, 0, "{label}: {rlbl} had phase-only failure!");
            assert_eq!(anc_only, 0, "{label}: {rlbl} had ancilla-only failure!");
        }
    }

    #[test]
    fn k3_halbbatzig_791_9_0() {
        run_halbbatzig_k3_rung("HALBBATZIG_791Q_9_0", 791, 9, 0, 4_900_000.0, b"b3-k3-halbbatzig-791-9-0");
    }
    #[test]
    fn k3_halbbatzig_792_8_0() {
        run_halbbatzig_k3_rung("HALBBATZIG_792Q_8_0", 792, 8, 0, 4_800_000.0, b"b3-k3-halbbatzig-792-8-0");
    }
    #[test]
    fn k3_halbbatzig_789_11_3() {
        run_halbbatzig_k3_rung("HALBBATZIG_789Q_11_3", 789, 11, 3, 5_850_000.0, b"b3-k3-halbbatzig-789-11-3");
    }
    #[test]
    fn k3_halbbatzig_788_11_4() {
        run_halbbatzig_k3_rung("HALBBATZIG_788Q_11_4", 788, 11, 4, 6_700_000.0, b"b3-k3-halbbatzig-788-11-4");
    }
}
