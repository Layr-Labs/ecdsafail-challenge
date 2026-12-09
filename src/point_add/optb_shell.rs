//! Complete Option B (`Δ = 10`, `I-4 6+6`, `Peak = 790 Q`) Point-Addition Shell Driver (`t10n`).
//!
//! Connects any Option B 267-slot forward/inverse half-walk pair (`t10m` `t1a5_fwd_halfwalk` +
//! `t10j` `t1a5_inv_assembly`) directly to the verified 790 Q fused+paired+streaming Shell
//! (`ft_adapter.rs`), including:
//! - `div_enter`: Option B `DELTA = 10` `start_consts` + 5-stage in-place `norm_input`
//!   (`EXT[0..10] = x'[0..10]`, `Y_core[0..246]` normalized with virtual `Y[246] === 1`,
//!   `diff = 256 - bl(x') = clz(x')`, `LA_delta = 0`, `c_which = 0`, `X_core = pack_x(p>>10, 1, 246)`).
//! - `div_exit_to_shell`: `end_consts` flipping `Y_core[0..6]` from `!done_cnt` to plain 6-bit
//!   unsigned `done_cnt` (`046cfc2d` / `INTERFACES.md` locked convention), freeing 254 `|0>` qubits
//!   so exactly **7 walk remnants** (`Y_core[0..6] + par`) stay live (`pool_10 = 14 Q`), assembling
//!   `inv[0..256] = EXT[0..10] || X_core[246..1]` with `0` gates, and applying sign fix `(-1)^par`.
//! - `div_reenter_from_shell` and `div_leave_to_x`: exact inverses restoring all 256 `QubitId`s of `x`.
//! - `point_add_790`: complete `point_add` wrapper emitting Blocks 0..11 + both divisions at `CAP = 790 Q`.

use super::builder::B;
use super::ft_adapter::{
    ft_call_capped, ft_call_classical, ft_call_ctrl_neg_capped, ft_call_repair_capped,
    ft_call_stream_capped, Kind,
};
use super::greedyfrog::{and_into, crot_down, crot_up};
use super::greedyfrog_model::p;
use crate::circuit::{BitId, QubitId};

pub const DELTA: usize = 10;
pub const W_X: usize = 257 - DELTA; // 247
pub const W_Y: usize = 256 - DELTA; // 246
pub const DONE_BITS: usize = 6;
pub const LEN_BITS: usize = 6;
pub const CAP_790: u64 = 790;

/// Compressed `773 Q` Option B (`Δ = 10`) persistent walk frame matching `t10m::FwdHalfWalkState`,
/// `t10j::WalkFrame`, and `optb_mirrors::OptBMirrors` wire-for-wire.
#[derive(Clone, Debug)]
pub struct OptBWalkFrame {
    pub x_core: Vec<QubitId>,   // 247 Q
    pub y_core: Vec<QubitId>,   // 246 Q (virtual Y[246] === 1; y_core[0..6] = !done_cnt on DONE)
    pub ext: Vec<QubitId>,      // 10 Q persistent Split-Low-10
    pub dy: Vec<QubitId>,       // 256 Q passenger + dirty borrow bank
    pub par: QubitId,           // 1 Q swap parity (starts as reflection bit `refl`)
    pub c_which: QubitId,       // 1 Q par-symmetric canonical ownership bit
    pub la_delta: Vec<QubitId>, // 6 Q signed (LA - ENV[s]) mod 64
    pub diff: Vec<QubitId>,     // 6 Q signed (LA - LB) mod 64
    pub cap: u64,
}

/// Constants of Option B `s = 0` start state on `x_core`: `A >> 10 = p >> 10` at `[1..247]`, `t_B = 1` at `[0]`.
/// Self-inverse pure `X` gates (`0 T`).
pub fn start_consts_optb(b: &mut B, x_core: &[QubitId]) {
    assert_eq!(x_core.len(), W_X);
    let pp = p();
    for i in 0..W_Y {
        if pp.bit(i + DELTA) {
            b.x(x_core[1 + i]);
        }
    }
    b.x(x_core[0]); // t_B[0] = 1 at lane W_X - 1 - (256 - DELTA) = 0
}

/// Constants of Option B `s = 267` terminal `DONE` state (`A = 0, B = 1, t_A = p, LA_delta = 0, diff = -1, c_which = 1`):
/// - XORs `p >> 10` bit-reversed onto `y_core[0..246]`, turning `y_core[0..6]` from `!done_cnt` into
///   plain uncomplemented 6-bit unsigned `done_cnt` (LSB at lane 0) and zeroing `y_core[6..246]`.
/// - Flips `diff` from `-1` (`0b111111`) to `0` and `c_which` from `1` to `0`.
/// Self-inverse pure `X` gates (`0 T`).
pub fn end_consts_optb(b: &mut B, frame: &OptBWalkFrame) {
    let pp = p();
    for i in 0..W_Y {
        if pp.bit(i + DELTA) {
            b.x(frame.y_core[W_Y - 1 - i]);
        }
    }
    for &q in &frame.diff {
        b.x(q);
    }
    b.x(frame.c_which);
}

/// Enter an Option B division from `xq[0..256]` (`x' = min(dx, p - dx) < 2^255`, so `xq[255] === 0`),
/// reflection bit `refl`, and passenger `dy[0..256]`.
///
/// Performs 5-stage binary-search normalization of `x' >> 10` into `Y_core[0..246]` + virtual `Y[246] === 1`
/// (leaving `diff = clz(x') = 256 - bl(x') in [1..=31]` directly with zero `to_lb` adder),
/// keeps `EXT[0..10] = xq[0..10]` in place, and initializes `X_core`, `LA_delta = 0`, `c_which = 0`.
/// Total live qubits on exit: `773 Q` exact (peak during init `~534 Q << 790 Q`).
pub fn div_enter(
    b: &mut B,
    xq: &[QubitId],
    refl: QubitId,
    dy: &[QubitId],
    cap: u64,
) -> OptBWalkFrame {
    assert_eq!(xq.len(), 256);
    assert_eq!(dy.len(), 256);
    let ext = xq[..DELTA].to_vec();
    let y_raw = &xq[DELTA..]; // 246 lanes holding x' >> 10; y_raw[245] = x'[255] === 0
    let diff = b.alloc_n(LEN_BITS);
    let y_msb = b.alloc(); // clean |0> receiving virtual Y[246] === 1 after normalization

    // Pure wire relabel: place guaranteed-zero y_raw[245] at lane 0 so shifting UP by diff = clz(x') in [1..=31]
    // moves bit (LB - 11) of x'>>10 directly into y_full[246] = y_msb!
    let mut y_full = Vec::with_capacity(W_X);
    y_full.push(y_raw[W_Y - 1]);
    y_full.extend_from_slice(&y_raw[..W_Y - 1]);
    y_full.push(y_msb);

    for k in (0..5).rev() {
        let n = 1usize << k;
        let lits: Vec<(QubitId, bool)> = (0..n).map(|i| (y_full[W_X - 1 - i], true)).collect();
        and_into(b, &lits, diff[k]);
        crot_up(b, diff[k], &y_full, n);
    }
    // Now y_full[246] === 1 on every shot with diff <= 31 -> clear and free!
    b.x(y_full[W_X - 1]);
    b.free(y_full[W_X - 1]);
    let y_core = y_full[..W_Y].to_vec();

    let x_core = b.alloc_n(W_X);
    let la_delta = b.alloc_n(LEN_BITS);
    let c_which = b.alloc();
    start_consts_optb(b, &x_core);
    assert_eq!(b.live, 773, "div_enter must leave exact 773 Q Option B frame");

    OptBWalkFrame {
        x_core,
        y_core,
        ext,
        dy: dy.to_vec(),
        par: refl,
        c_which,
        la_delta,
        diff,
        cap,
    }
}

/// Exit an Option B forward walk (`s = 267`, `DONE`) into the 790 Q Shell:
/// applies `end_consts_optb`, parks & frees `254` `|0>` qubits (leaving `519 Q` = `inv[256] + dy[256] +
/// 6b plain done_cnt + 1b par`), assembles `inv[0..256] = ext[0..10] || x_core[246..1]` with `0` gates,
/// and applies sign fix `inv <- (-1)^par * inv`.
/// Returns `(inv, parked)`.
pub fn div_exit_to_shell(
    b: &mut B,
    frame: &OptBWalkFrame,
) -> (Vec<QubitId>, Vec<QubitId>) {
    end_consts_optb(b, frame);
    let mut inv = Vec::with_capacity(256);
    inv.extend_from_slice(&frame.ext); // t_B[0..10]
    for i in 0..W_Y {
        inv.push(frame.x_core[W_X - 1 - i]); // t_B[10 + i] at x_core[246 - i]
    }
    let mut parked = Vec::with_capacity(254);
    parked.extend_from_slice(&frame.y_core[DONE_BITS..]); // 240 lanes
    parked.extend_from_slice(&frame.la_delta);            // 6 lanes
    parked.extend_from_slice(&frame.diff);                // 6 lanes
    parked.push(frame.c_which);                           // 1 lane
    parked.push(frame.x_core[0]);                         // 1 lane (bit 256 of t_B === 0)
    b.free_n(&parked);
    assert_eq!(b.live, 512 + DONE_BITS as u64 + 1, "div_exit_to_shell must leave 519 Q (7 remnants)");

    ft_call_ctrl_neg_capped(b, &inv, Some(frame.par), frame.cap);
    (inv, parked)
}

/// Exact inverse of `div_exit_to_shell`: undoes sign fix, re-acquires all `254` parked qubits (`773 Q`),
/// and restores `end_consts_optb` ready for the 267-slot inverse traversal.
pub fn div_reenter_from_shell(
    b: &mut B,
    frame: &OptBWalkFrame,
    inv: &[QubitId],
    parked: &[QubitId],
) {
    ft_call_ctrl_neg_capped(b, inv, Some(frame.par), frame.cap);
    for &q in parked {
        b.acquire(q);
    }
    assert_eq!(b.live, 773, "div_reenter_from_shell must restore 773 Q");
    end_consts_optb(b, frame);
}

/// Exact inverse of `div_enter`: undoes `start_consts_optb`, frees `x_core`/`la_delta`/`c_which`,
/// reverses 5-stage `norm_input`, frees `diff`, and returns the exact original 256 `QubitId`s of `x`.
pub fn div_leave_to_x(b: &mut B, frame: OptBWalkFrame) -> Vec<QubitId> {
    start_consts_optb(b, &frame.x_core);
    b.free_n(&frame.x_core);
    b.free_n(&frame.la_delta);
    b.free(frame.c_which);

    let y_msb = b.alloc();
    b.x(y_msb); // virtual Y[246] === 1
    let mut y_full = frame.y_core;
    y_full.push(y_msb);
    for k in 0..5 {
        let n = 1usize << k;
        crot_down(b, frame.diff[k], &y_full, n);
        let lits: Vec<(QubitId, bool)> = (0..n).map(|i| (y_full[W_X - 1 - i], true)).collect();
        and_into(b, &lits, frame.diff[k]);
    }
    b.free(y_full[W_X - 1]); // y_msb is |0> again
    b.free_n(&frame.diff);

    // Undo the 1-lane wire relabel: y_raw = [y_full[1..246], y_full[0]]
    let mut xq = Vec::with_capacity(256);
    xq.extend_from_slice(&frame.ext);
    xq.extend_from_slice(&y_full[1..W_Y]);
    xq.push(y_full[0]);
    assert_eq!(b.live, 513, "div_leave_to_x must leave 513 Q (x + dy + refl)");
    xq
}

/// Constants of Hybrid unsplit `Δ = 0` `s = 267` terminal `DONE` state (`A = 0, B = 1, t_A = p,
/// LA_delta = 0, diff = -1`, NO `c_which`): XORs full 256-bit `p` bit-reversed onto `y_full[0..256]`
/// (flipping `!done_cnt` -> plain `done_cnt` in `y_full[0..6]` and zeroing `y_full[6..256]`) and flips `diff`.
pub fn end_consts_unsplit(b: &mut B, y_full: &[QubitId], diff: &[QubitId]) {
    assert_eq!(y_full.len(), 256);
    let pp = p();
    for i in 0..256 {
        if pp.bit(i) {
            b.x(y_full[255 - i]);
        }
    }
    for &q in diff {
        b.x(q);
    }
}

/// Exit a Hybrid unsplit `Δ = 0` forward walk (`s = 267`, `782 Q`) into the unchanged 790 Q Shell:
/// parks `263` `|0>` qubits (`y_full[6..256]` + `la_delta[6]` + `diff[6]` + `x_full[0]`), leaving
/// exact `519 Q` (`7` remnants: `y_full[0..6] + par`), assembles `inv[i] = x_full[256 - i]` (`0` gates),
/// and applies sign fix `(-1)^par`.
pub fn div_exit_to_shell_unsplit(
    b: &mut B,
    frame: &OptBWalkFrame,
) -> (Vec<QubitId>, Vec<QubitId>) {
    assert_eq!(b.live, 782, "div_exit_to_shell_unsplit expects 782 Q unsplit frame");
    assert_eq!(frame.x_core.len(), 257);
    assert_eq!(frame.y_core.len(), 256);
    assert!(frame.ext.is_empty());

    end_consts_unsplit(b, &frame.y_core, &frame.diff);
    let inv: Vec<QubitId> = (0..256).map(|i| frame.x_core[256 - i]).collect();
    let mut parked = Vec::with_capacity(263);
    parked.extend_from_slice(&frame.y_core[DONE_BITS..]); // 250 lanes
    parked.extend_from_slice(&frame.la_delta);            // 6 lanes
    parked.extend_from_slice(&frame.diff);                // 6 lanes
    parked.push(frame.x_core[0]);                         // 1 lane (`t_B[256] === 0`)
    b.free_n(&parked);
    assert_eq!(b.live, 512 + DONE_BITS as u64 + 1, "div_exit_to_shell_unsplit must leave 519 Q (7 remnants)");

    ft_call_ctrl_neg_capped(b, &inv, Some(frame.par), frame.cap);
    (inv, parked)
}

/// Exact inverse of `div_exit_to_shell_unsplit`: undoes sign fix, re-acquires all `263` parked qubits
/// (`782 Q`), and restores `end_consts_unsplit` ready for Hybrid inverse `s = 266`.
pub fn div_reenter_from_shell_unsplit(
    b: &mut B,
    frame: &OptBWalkFrame,
    inv: &[QubitId],
    parked: &[QubitId],
) {
    ft_call_ctrl_neg_capped(b, inv, Some(frame.par), frame.cap);
    for &q in parked {
        b.acquire(q);
    }
    assert_eq!(b.live, 782, "div_reenter_from_shell_unsplit must restore 782 Q");
    end_consts_unsplit(b, &frame.y_core, &frame.diff);
}

/// Complete Hybrid `Δ = 10 (s < 45) / Δ = 0 (s >= 45)` 790 Q elliptic-curve point addition:
/// unchanged `Δ = 10` `div_enter`/`div_leave_to_x` and unchanged 790 Q Shell `B0..B11`,
/// with unsplit `782 Q` turnaround at `s = 267` (`519 Q` / `7` remnants during Shell).
pub fn point_add_790_hybrid<R, F, I>(
    b: &mut B,
    cap: u64,
    mut fwd_walk: F,
    mut inv_walk: I,
) -> (Vec<QubitId>, Vec<QubitId>)
where
    F: FnMut(&mut B, &mut OptBWalkFrame, usize) -> R,
    I: FnMut(&mut B, &mut OptBWalkFrame, R, usize),
{
    let x = b.alloc_n(256);
    let y = b.alloc_n(256);
    b.declare_qubits(0, &x);
    b.declare_qubits(1, &y);
    let ox: Vec<BitId> = b.declare_bits(2, 256);
    let oy: Vec<BitId> = b.declare_bits(3, 256);

    ft_call_classical(b, &x, &ox, true);
    ft_call_classical(b, &y, &oy, true);

    // ---------------- Division 1: inv = 1 / dx ----------------
    let refl1 = b.alloc();
    b.cx(x[255], refl1);
    ft_call_ctrl_neg_capped(b, &x, Some(refl1), cap);

    let mut frame1 = div_enter(b, &x, refl1, &y, cap);
    let rec1 = fwd_walk(b, &mut frame1, 0);
    assert_eq!(b.live, 782, "div 1 hybrid fwd_walk must exit with 782 Q live");
    assert_eq!(frame1.par, refl1);
    assert_eq!(frame1.dy, y);
    let (inv1, parked1) = div_exit_to_shell_unsplit(b, &frame1);

    let m1 = b.fresh_bits(256);
    {
        let z = b.alloc_n(256);
        ft_call_stream_capped(b, &z, &y, &inv1, &m1, cap);
        for i in 0..256 {
            b.swap(z[i], y[i]);
        }
        b.free_n(&z);
    }

    div_reenter_from_shell_unsplit(b, &frame1, &inv1, &parked1);
    inv_walk(b, &mut frame1, rec1, 0);
    assert_eq!(b.live, 773, "div 1 hybrid inv_walk must exit with 773 Q live");
    assert_eq!(frame1.par, refl1);
    assert_eq!(frame1.dy, y);
    let x_back1 = div_leave_to_x(b, frame1);
    assert_eq!(x_back1, x, "div 1 leave must return exact x QubitIds");

    ft_call_ctrl_neg_capped(b, &x, Some(refl1), cap);
    b.cx(x[255], refl1);
    b.free(refl1);

    {
        let z = b.alloc_n(256);
        ft_call_repair_capped(b, &z, &y, &x, &m1, false, cap);
        b.free_n(&z);
    }

    ft_call_ctrl_neg_capped(b, &x, None, cap);
    ft_call_capped(b, Kind::SquareAcc, &x, &[], &y, cap);
    for _ in 0..3 {
        ft_call_classical(b, &x, &ox, true);
    }

    let m2 = b.fresh_bits(256);
    {
        let z = b.alloc_n(256);
        ft_call_stream_capped(b, &z, &y, &x, &m2, cap);
        for i in 0..256 {
            b.swap(z[i], y[i]);
        }
        b.free_n(&z);
    }
    ft_call_ctrl_neg_capped(b, &y, None, cap);

    // ---------------- Division 2: inv' = 1 / dx' ----------------
    let refl2 = b.alloc();
    b.cx(x[255], refl2);
    ft_call_ctrl_neg_capped(b, &x, Some(refl2), cap);

    let mut frame2 = div_enter(b, &x, refl2, &y, cap);
    let rec2 = fwd_walk(b, &mut frame2, 1);
    assert_eq!(b.live, 782, "div 2 hybrid fwd_walk must exit with 782 Q live");
    assert_eq!(frame2.par, refl2);
    assert_eq!(frame2.dy, y);
    let (inv2, parked2) = div_exit_to_shell_unsplit(b, &frame2);

    {
        let z = b.alloc_n(256);
        ft_call_repair_capped(b, &z, &inv2, &y, &m2, true, cap);
        b.free_n(&z);
    }

    div_reenter_from_shell_unsplit(b, &frame2, &inv2, &parked2);
    inv_walk(b, &mut frame2, rec2, 1);
    assert_eq!(b.live, 773, "div 2 hybrid inv_walk must exit with 773 Q live");
    assert_eq!(frame2.par, refl2);
    assert_eq!(frame2.dy, y);
    let x_back2 = div_leave_to_x(b, frame2);
    assert_eq!(x_back2, x, "div 2 leave must return exact x QubitIds");

    ft_call_ctrl_neg_capped(b, &x, Some(refl2), cap);
    b.cx(x[255], refl2);
    b.free(refl2);

    ft_call_classical(b, &x, &ox, false);
    ft_call_classical(b, &y, &oy, true);

    assert_eq!(b.live, 512, "point_add_790_hybrid leaked qubits: live={}", b.live);
    assert!(b.peak <= cap, "point_add_790_hybrid peak {} > cap {cap}", b.peak);
    (x, y)
}

/// Complete Option B 790 Q elliptic-curve point addition `(x, y) <- (x, y) + (ox, oy)` using
/// caller-supplied `fwd_walk` and `inv_walk` closures over `&mut OptBWalkFrame` (`Peak <= cap`, `790 Q`).
///
/// Passing `&mut OptBWalkFrame` safely tracks any in-place `QubitId` reallocation of `frame.c_which`
/// (or `x_core`/`la_delta`/`diff`) across `fwd_walk` -> `div_exit_to_shell` -> `div_reenter_from_shell`
/// -> `inv_walk` -> `div_leave_to_x`, while also remaining zero-cost for walks that keep `c_which`
/// pinned via `b.acquire(frame.c_which)`.
pub fn point_add_790<R, F, I>(
    b: &mut B,
    cap: u64,
    mut fwd_walk: F,
    mut inv_walk: I,
) -> (Vec<QubitId>, Vec<QubitId>)
where
    F: FnMut(&mut B, &mut OptBWalkFrame, usize) -> R,
    I: FnMut(&mut B, &mut OptBWalkFrame, R, usize),
{
    let x = b.alloc_n(256);
    let y = b.alloc_n(256);
    b.declare_qubits(0, &x);
    b.declare_qubits(1, &y);
    let ox: Vec<BitId> = b.declare_bits(2, 256);
    let oy: Vec<BitId> = b.declare_bits(3, 256);

    // Block 0: dx = x - ox, dy = y - oy (classical modsub, peak = 769 Q)
    ft_call_classical(b, &x, &ox, true);
    ft_call_classical(b, &y, &oy, true);

    // ---------------- Division 1: inv = 1 / dx ----------------
    let refl1 = b.alloc();
    b.cx(x[255], refl1);
    ft_call_ctrl_neg_capped(b, &x, Some(refl1), cap);

    let mut frame1 = div_enter(b, &x, refl1, &y, cap);
    let rec1 = fwd_walk(b, &mut frame1, 0);
    assert_eq!(b.live, 773, "div 1 fwd_walk must exit with 773 Q live");
    assert_eq!(frame1.par, refl1, "div 1 fwd_walk must preserve frame.par == refl");
    assert_eq!(frame1.dy, y, "div 1 fwd_walk must preserve frame.dy == y");
    let (inv1, parked1) = div_exit_to_shell(b, &frame1);

    // Block 4: lambda = inv1 * dy (streaming dy into m1, pool starts at 14 and grows to 256!)
    let m1 = b.fresh_bits(256);
    {
        let z = b.alloc_n(256);
        ft_call_stream_capped(b, &z, &y, &inv1, &m1, cap);
        for i in 0..256 {
            b.swap(z[i], y[i]);
        }
        b.free_n(&z);
    }

    div_reenter_from_shell(b, &frame1, &inv1, &parked1);
    inv_walk(b, &mut frame1, rec1, 0);
    assert_eq!(b.live, 773, "div 1 inv_walk must exit with 773 Q live");
    assert_eq!(frame1.par, refl1, "div 1 inv_walk must preserve frame.par == refl");
    assert_eq!(frame1.dy, y, "div 1 inv_walk must preserve frame.dy == y");
    let x_back1 = div_leave_to_x(b, frame1);
    assert_eq!(x_back1, x, "div 1 leave must return exact x QubitIds");

    ft_call_ctrl_neg_capped(b, &x, Some(refl1), cap);
    b.cx(x[255], refl1);
    b.free(refl1);

    // Block 7: dy = lambda * dx phase repair (fused + paired FIX_PAIR_MODE, pool_7 = 21)
    {
        let z = b.alloc_n(256);
        ft_call_repair_capped(b, &z, &y, &x, &m1, false, cap);
        b.free_n(&z);
    }

    // Block 8: dx' = lambda^2 - dx - 3 * ox (modp_ft::square_acc + 3x classical modsub)
    ft_call_ctrl_neg_capped(b, &x, None, cap);
    ft_call_capped(b, Kind::SquareAcc, &x, &[], &y, cap);
    for _ in 0..3 {
        ft_call_classical(b, &x, &ox, true);
    }

    // Block 9: ndy = -lambda * dx' (streaming lambda into m2, then negate y after freeing z!)
    let m2 = b.fresh_bits(256);
    {
        let z = b.alloc_n(256);
        ft_call_stream_capped(b, &z, &y, &x, &m2, cap);
        for i in 0..256 {
            b.swap(z[i], y[i]);
        }
        b.free_n(&z);
    }
    ft_call_ctrl_neg_capped(b, &y, None, cap);

    // ---------------- Division 2: inv' = 1 / dx' ----------------
    let refl2 = b.alloc();
    b.cx(x[255], refl2);
    ft_call_ctrl_neg_capped(b, &x, Some(refl2), cap);

    let mut frame2 = div_enter(b, &x, refl2, &y, cap);
    let rec2 = fwd_walk(b, &mut frame2, 1);
    assert_eq!(b.live, 773, "div 2 fwd_walk must exit with 773 Q live");
    assert_eq!(frame2.par, refl2, "div 2 fwd_walk must preserve frame.par == refl");
    assert_eq!(frame2.dy, y, "div 2 fwd_walk must preserve frame.dy == y");
    let (inv2, parked2) = div_exit_to_shell(b, &frame2);

    // Block 10: lambda = -inv' * ndy phase repair (fused + paired FIX_PAIR_MODE, pool_10 = 14!)
    {
        let z = b.alloc_n(256);
        ft_call_repair_capped(b, &z, &inv2, &y, &m2, true, cap);
        b.free_n(&z);
    }

    div_reenter_from_shell(b, &frame2, &inv2, &parked2);
    inv_walk(b, &mut frame2, rec2, 1);
    assert_eq!(b.live, 773, "div 2 inv_walk must exit with 773 Q live");
    assert_eq!(frame2.par, refl2, "div 2 inv_walk must preserve frame.par == refl");
    assert_eq!(frame2.dy, y, "div 2 inv_walk must preserve frame.dy == y");
    let x_back2 = div_leave_to_x(b, frame2);
    assert_eq!(x_back2, x, "div 2 leave must return exact x QubitIds");

    ft_call_ctrl_neg_capped(b, &x, Some(refl2), cap);
    b.cx(x[255], refl2);
    b.free(refl2);

    // Block 11: x3 = dx' + ox, y3 = ndy - oy (classical modadd/modsub)
    ft_call_classical(b, &x, &ox, false);
    ft_call_classical(b, &y, &oy, true);

    assert_eq!(b.live, 512, "point_add_790 leaked qubits: live={}", b.live);
    assert!(b.peak <= cap, "point_add_790 peak {} > cap {cap}", b.peak);
    (x, y)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::circuit::{analyze_ops, Op, OperationType, NO_BIT};
    use crate::sim::Simulator;
    use alloy_primitives::U256;
    use crate::weierstrass_elliptic_curve::WeierstrassEllipticCurve;
    use sha3::digest::{ExtendableOutput, Update};

    type N512 = ruint::Uint<512, 8>;

    fn p512() -> N512 {
        (N512::from(1u64) << 256) - (N512::from(1u64) << 32) - N512::from(977u64)
    }

    fn u256_to_n(u: U256) -> N512 {
        let l = u.as_limbs();
        let mut v = N512::ZERO;
        for i in 0..4 { v |= N512::from(l[i]) << (64 * i); }
        v
    }

    fn read_reg(qs: &[u64], reg: &[QubitId], shot: usize) -> N512 {
        let mut v = N512::ZERO;
        for (i, &q) in reg.iter().enumerate() {
            if (qs[q.0 as usize] >> shot) & 1 == 1 { v |= N512::from(1u64) << i; }
        }
        v
    }

    fn set_reg(qs: &mut [u64], reg: &[QubitId], shot: usize, val: N512) {
        let bit = 1u64 << shot;
        for (i, &q) in reg.iter().enumerate() {
            if val.bit(i) { qs[q.0 as usize] |= bit; } else { qs[q.0 as usize] &= !bit; }
        }
    }

    fn op_tof_counts(ops: &[Op]) -> (u64, f64) {
        let mut w = 1.0f64;
        let mut st = vec![];
        let mut nat = 0u64;
        let mut exp = 0.0f64;
        for op in ops {
            match op.kind {
                OperationType::PushCondition => { st.push(w); w *= 0.5; }
                OperationType::PopCondition => w = st.pop().unwrap(),
                OperationType::CCX | OperationType::CCZ => {
                    nat += 1;
                    exp += w * if op.c_condition == NO_BIT { 1.0 } else { 0.5 };
                }
                _ => {}
            }
        }
        (nat, exp)
    }

    /// Full gate-level verification of `point_add_790` + real `div_enter` (`start_consts` + 5-stage `norm_input`)
    /// + real `div_exit_to_shell` / `div_reenter_from_shell` / `div_leave_to_x` on 64 real secp256k1 point adds,
    /// checking exact `s = 0` Option B start state (`X_core, Y_core, EXT, LA_delta, diff, c_which`), exact `s = 267`
    /// terminal `DONE` state with non-zero `!Y_core[0..6]` counters, exact `(x3, y3)`, `phase == 0`, `scratch == 0`,
    /// and `Peak == 790 Q`!
    #[test]
    fn optb_shell_driver_64_real_adds_with_div_init_end() {
        let pp = p512();
        let curve = WeierstrassEllipticCurve {
            a: U256::ZERO,
            b: U256::from(7u64),
            gx: U256::from_str_radix("79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798", 16).unwrap(),
            gy: U256::from_str_radix("483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8", 16).unwrap(),
            modulus: U256::from_str_radix("FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F", 16).unwrap(),
            order: U256::from_str_radix("FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141", 16).unwrap(),
        };
        let mut pts_p = vec![];
        let mut pts_q = vec![];
        let mut pts_r = vec![];
        let (mut px, mut py) = (curve.gx, curve.gy);
        let (mut qx, mut qy) = curve.add(curve.gx, curve.gy, curve.gx, curve.gy);
        for _ in 0..64 {
            let (rx, ry) = curve.add(px, py, qx, qy);
            pts_p.push((px, py));
            pts_q.push((qx, qy));
            pts_r.push((rx, ry));
            (px, py) = curve.add(px, py, curve.gx, curve.gy);
            (qx, qy) = curve.add(qx, qy, rx, ry);
        }

        let mut b = B::new();
        let mut fwd_marks: Vec<(usize, OptBWalkFrame)> = vec![];
        let mut inv_marks: Vec<(usize, OptBWalkFrame)> = vec![];
        let (x, y) = point_add_790(
            &mut b,
            CAP_790,
            |b, frame, _div| {
                // Intentionally drift `frame.c_which` to a DIFFERENT QubitId (simulating `b.free(c_which)`
                // at `f.mat` + `c_which = b.alloc()` at `f.comp` as flagged by `t10m`!) to prove
                // `div_exit_to_shell` -> `div_reenter_from_shell` tracks mutated `c_which` cleanly.
                let old_cw = frame.c_which;
                let new_cw = b.alloc();
                b.free(old_cw);
                assert_ne!(new_cw, old_cw, "test must exercise actual c_which QubitId drift");
                frame.c_which = new_cw;
                fwd_marks.push((b.ops.len(), frame.clone()));
            },
            |b, frame, (), _div| {
                inv_marks.push((b.ops.len(), frame.clone()));
                // Drift `frame.c_which` a SECOND time during `inv_walk` (back to another QubitId)
                // to prove `div_leave_to_x` frees the final updated `frame.c_which` without leaking!
                let old_cw = frame.c_which;
                let tmp = b.alloc_n(2);
                b.free(old_cw);
                b.free(tmp[0]);
                assert_ne!(tmp[1], old_cw, "test must exercise inverse c_which QubitId drift");
                frame.c_which = tmp[1];
            },
        );
        let (st, ex) = op_tof_counts(&b.ops);
        let (nq, nb, _, _) = analyze_ops(b.ops.iter());
        assert_eq!(b.peak, CAP_790, "expected exact 790 Q peak, got {}", b.peak);
        assert!(nq <= CAP_790, "analyzed qubits {nq} > 790");
        eprintln!(
            "OPTB_SHELL_DRIVER (incl. 4x div_enter/leave norm_input): static={st} exp={ex:.1} peak={nq} <= 790"
        );

        let ox: Vec<BitId> = (0..256).map(|i| BitId(1 + 2 * 1000 + i as u64)).collect();
        let oy: Vec<BitId> = (0..256).map(|i| BitId(1 + 3 * 1000 + i as u64)).collect();
        let mut h = sha3::Shake256::default();
        h.update(b"optb-shell-driver-64");
        let mut xof = h.finalize_xof();
        let mut sim = Simulator::new(nq as usize, nb as usize + 16, &mut xof);
        for s in 0..64 {
            set_reg(&mut sim.qubits, &x, s, u256_to_n(pts_p[s].0));
            set_reg(&mut sim.qubits, &y, s, u256_to_n(pts_p[s].1));
            let qx_n = u256_to_n(pts_q[s].0);
            let qy_n = u256_to_n(pts_q[s].1);
            for i in 0..256 {
                if qx_n.bit(i) { sim.bits[ox[i].0 as usize] |= 1u64 << s; }
                if qy_n.bit(i) { sim.bits[oy[i].0 as usize] |= 1u64 << s; }
            }
        }

        let inv_mod_p = |a: N512| -> N512 { a.pow_mod(pp - N512::from(2u64), pp) };
        let bit_len = |v: N512| -> usize { if v == N512::ZERO { 0 } else { 512 - v.leading_zeros() } };

        // Helper: verify s=0 start frame produced by `div_enter`, then transition oracle to s=267 DONE frame!
        let run_walk_oracle_fwd = |sim: &mut Simulator<'_, _>, frame: &OptBWalkFrame, div_id: usize| -> Vec<Vec<u8>> {
            let mut saved_frame = vec![vec![0u8; 773]; 64];
            let all_qs = [
                frame.x_core.as_slice(), frame.y_core.as_slice(), frame.ext.as_slice(),
                frame.la_delta.as_slice(), frame.diff.as_slice(),
            ];
            for s in 0..64 {
                // Save exact s=0 walk state (excluding dy passenger) so inv oracle restores it cleanly
                let mut idx = 0;
                for sl in &all_qs {
                    for &q in *sl {
                        saved_frame[s][idx] = ((sim.qubits[q.0 as usize] >> s) & 1) as u8;
                        idx += 1;
                    }
                }
                saved_frame[s][idx] = ((sim.qubits[frame.par.0 as usize] >> s) & 1) as u8;
                saved_frame[s][idx + 1] = ((sim.qubits[frame.c_which.0 as usize] >> s) & 1) as u8;

                // Independently verify s=0 start invariants of `div_enter`!
                assert_eq!(read_reg(&sim.qubits, &frame.la_delta, s), N512::ZERO, "div{div_id} s{s}: LA_delta != 0");
                assert_eq!((sim.qubits[frame.c_which.0 as usize] >> s) & 1, 0, "div{div_id} s{s}: c_which != 0");
                let df = read_reg(&sim.qubits, &frame.diff, s).as_limbs()[0] as usize;
                assert!((1..=31).contains(&df), "div{div_id} s{s}: diff={df} out of 1..=31");
                let lb = 256 - df;
                // Reconstruct x' from Y_core + virtual Y[246]=1 + EXT[0..10]
                let mut x_hi = N512::from(1u64) << (lb - DELTA - 1); // virtual MSB
                for i in 0..(lb - DELTA - 1) {
                    let lane = W_X - (lb - DELTA) + i;
                    if (sim.qubits[frame.y_core[lane].0 as usize] >> s) & 1 == 1 {
                        x_hi |= N512::from(1u64) << i;
                    }
                }
                // Zero bits below x_hi in Y_core
                for lane in 0..(W_X - (lb - DELTA)) {
                    assert_eq!((sim.qubits[frame.y_core[lane].0 as usize] >> s) & 1, 0, "div{div_id} s{s}: Y_core[{lane}] non-zero");
                }
                let x_lo = read_reg(&sim.qubits, &frame.ext, s);
                let x_prime = (x_hi << DELTA) | x_lo;
                assert_eq!(bit_len(x_prime), lb, "div{div_id} s{s}: reconstructed x' bitlen mismatch");
                // Verify X_core == pack_x(p >> 10, 1, 246)
                assert_eq!((sim.qubits[frame.x_core[0].0 as usize] >> s) & 1, 1, "div{div_id} s{s}: t_B[0] != 1");
                for i in 0..W_Y {
                    assert_eq!(((sim.qubits[frame.x_core[1 + i].0 as usize] >> s) & 1) == 1, pp.bit(i + DELTA), "div{div_id} s{s}: A_hi bit {i}");
                }

                // Compute real Euclid output: t_B = |1/x'| mod p with swap parity flip (test BOTH par_flip=0 and 1!)
                let inv_pos = inv_mod_p(x_prime);
                let par_flip = ((s + div_id) & 1) as u64;
                let tb = if par_flip == 1 { pp - inv_pos } else { inv_pos };
                let done_cnt = ((s * 7 + div_id * 13) % 57) + 1; // real non-zero done_cnt in 1..=57!
                let bit = 1u64 << s;

                // Load terminal s=267 DONE state onto frame!
                // X_core[0] = 0, X_core[246 - i] = tb[10 + i]
                sim.qubits[frame.x_core[0].0 as usize] &= !bit;
                for i in 0..W_Y {
                    let q = frame.x_core[W_X - 1 - i];
                    if tb.bit(i + DELTA) { sim.qubits[q.0 as usize] |= bit; } else { sim.qubits[q.0 as usize] &= !bit; }
                }
                // EXT = tb[0..10]
                set_reg(&mut sim.qubits, &frame.ext, s, tb & N512::from((1u64 << DELTA) - 1));
                // Y_core = (p >> 10) bit-reversed XOR done_cnt in Y_core[0..6]
                for i in 0..W_Y {
                    let lane = W_Y - 1 - i;
                    let mut val = pp.bit(i + DELTA);
                    if lane < DONE_BITS && ((done_cnt >> lane) & 1 == 1) { val = !val; }
                    let q = frame.y_core[lane];
                    if val { sim.qubits[q.0 as usize] |= bit; } else { sim.qubits[q.0 as usize] &= !bit; }
                }
                // LA_delta = 0, diff = -1 (0b111111), c_which = 1, par ^= par_flip
                set_reg(&mut sim.qubits, &frame.la_delta, s, N512::ZERO);
                set_reg(&mut sim.qubits, &frame.diff, s, N512::from(0x3fu64));
                sim.qubits[frame.c_which.0 as usize] |= bit;
                if par_flip == 1 { sim.qubits[frame.par.0 as usize] ^= bit; }
            }
            saved_frame
        };

        let run_walk_oracle_inv = |sim: &mut Simulator<'_, _>, frame: &OptBWalkFrame, saved: &[Vec<u8>]| {
            let all_qs = [
                frame.x_core.as_slice(), frame.y_core.as_slice(), frame.ext.as_slice(),
                frame.la_delta.as_slice(), frame.diff.as_slice(),
            ];
            for s in 0..64 {
                let bit = 1u64 << s;
                let mut idx = 0;
                for sl in &all_qs {
                    for &q in *sl {
                        if saved[s][idx] == 1 { sim.qubits[q.0 as usize] |= bit; } else { sim.qubits[q.0 as usize] &= !bit; }
                        idx += 1;
                    }
                }
                if saved[s][idx] == 1 { sim.qubits[frame.par.0 as usize] |= bit; } else { sim.qubits[frame.par.0 as usize] &= !bit; }
                if saved[s][idx + 1] == 1 { sim.qubits[frame.c_which.0 as usize] |= bit; } else { sim.qubits[frame.c_which.0 as usize] &= !bit; }
            }
        };

        // Execute the 5 real segments interleaved with the 4 walk oracles!
        let (p_f1, f1) = (&fwd_marks[0].0, &fwd_marks[0].1);
        let (p_i1, i1) = (&inv_marks[0].0, &inv_marks[0].1);
        let (p_f2, f2) = (&fwd_marks[1].0, &fwd_marks[1].1);
        let (p_i2, i2) = (&inv_marks[1].0, &inv_marks[1].1);

        sim.apply_iter(b.ops[..*p_f1].iter());
        let saved1 = run_walk_oracle_fwd(&mut sim, f1, 0);
        sim.apply_iter(b.ops[*p_f1..*p_i1].iter());
        run_walk_oracle_inv(&mut sim, i1, &saved1);
        sim.apply_iter(b.ops[*p_i1..*p_f2].iter());
        let saved2 = run_walk_oracle_fwd(&mut sim, f2, 1);
        sim.apply_iter(b.ops[*p_f2..*p_i2].iter());
        run_walk_oracle_inv(&mut sim, i2, &saved2);
        sim.apply_iter(b.ops[*p_i2..].iter());

        for s in 0..64 {
            assert_eq!(read_reg(&sim.qubits, &x, s), u256_to_n(pts_r[s].0), "shot {s}: x3 wrong");
            assert_eq!(read_reg(&sim.qubits, &y, s), u256_to_n(pts_r[s].1), "shot {s}: y3 wrong");
        }
        assert_eq!(sim.phase, 0, "phase garbage {:016x}", sim.phase);
        let xy_set: std::collections::BTreeSet<u64> = x.iter().chain(&y).map(|q| q.0).collect();
        for q in 0..nq {
            if !xy_set.contains(&q) {
                assert_eq!(sim.qubits[q as usize], 0, "scratch q{q} dirty");
            }
        }
        eprintln!("OPTB_SHELL_DRIVER: 64/64 real secp256k1 point adds PASS (real div_enter/exit/reenter/leave + 790Q shell), phase=0, scratch=0, peak={nq} Q!");
    }
}
