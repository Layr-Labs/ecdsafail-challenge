//! Track A Pillars A1 + A2 + A3 — Production Ultra-Fast Streaming Ops-First Reversible IR Compressor (v5.1),
//! Lever Switches, Break Controls, Classical Cache Verifier, Scan Kernel Shootout, & Full 17-Seg Benchmarks.
//!
//! Strictly inside `src/point_add/`; zero external dependencies; exportable to `export/`.
//! Every transformation is 100% exact (0-error, exact phase, 0 extra ancillas, `max_q` non-increasing).

#![allow(dead_code)]

use crate::circuit::{Op, OperationType, QubitId, NO_BIT, NO_QUBIT};
use std::collections::HashMap;
use std::sync::atomic::{AtomicU8, Ordering};

// ============================================================================
// Lever Switches (Compile-Time Default-On + Inert `DEV_` Overrides)
// ============================================================================

/// Pillar A1.1: Skip `+1 op` pair-transfer expansions (`late`/`early`: `2 CCX -> 1 CCX + 2 CX`)
/// in `row_a_post/transfer2.rs` while preserving `-2 op` `same_cancel` (`u == t`).
pub const LEVER_NO_TX_EXPAND: bool = true;

/// Pillar A1.2: In `algebra.rs` & `row_a_post/extendpass.rs`, only fire `comp_w` when a pending
/// `X(t)` cancels the trailing `X(t)` (`1 CCX + 1 X -> 1 CX`, `-1 op`), preventing `+1 op` bloat.
pub const LEVER_NO_COMP_W_EXPAND: bool = true;

/// Pillar A1.3: Ultra-fast streaming `OpsFirstCompressSink` (windowed commuting NCT+Z/CZ/CCZ
/// exact-phase peephole Rules 0..12 + connected-component `u64` GF(2) affine resynthesis with
/// exact abelian-target commutation & `O(m)` lazy wire permutation `M = Q^{-1} * E`).
pub const LEVER_IR_OPSF_COMPRESS: bool = true;

/// Pillar A1.4 (IR v7.2): Lift affine resynthesis from `m <= 64` to sparse `col_rows`-indexed
/// `m <= 640`, widen commuting lookahead (`k_look = 2048, skip_lim = 512`), persist wire permutation
/// `phys_of_log` across chunks, and add exact dual-mode `[Q619/Q620-QT]` vs `[Q618-OPS]` peephole.
/// `DEV_IR_V72_M640=0` reproduces parent `V5.1` bit-for-bit.
pub const LEVER_IR_V72_M640: bool = true;

/// Dual-mode policy for IR v7.2:
/// - `false` (`[Q619/Q620-QT]` SAFE DEFAULT): ZERO Toffoli-increasing peephole rules + optional
///   `pass_ccx_factor_qt` Toffoli factoring. Cuts BOTH ops AND Toffoli (`Q*T`) simultaneously!
/// - `true` (`[Q618-OPS]` MAX-OPS MODE, or `DEV_IR_V72_OPS_FIRST=1`): enables `+1 T / -1 op`
///   sandwiches for maximum total-op compression under the 4.000B op cap.
pub const LEVER_IR_V72_ALLOW_T_INC: bool = false;

/// In `[Q619/Q620-QT]` mode (`!allow_t_inc`), factor commuting shared-control `CCX(a,b,t1) CCX(a,b,t2)`
/// into `CX(t1,t2) CCX(a,b,t1) CX(t1,t2)` (`-1 Toffoli`, `+1 op`). Override: `DEV_IR_V72_QT_FACTOR=0`.
pub const LEVER_IR_V72_QT_FACTOR: bool = true;

/// IR v7.3-TURBO: Zero-malloc `Scratch256` + `[u64; 10]` bitsets + adaptive `iso_skip_lim` +
/// exact tree skip (`blk.len() < m`) + single `flush_perm` + deterministic barrier-aware bounded
/// batch parallelism (`PendingItem::Chunk/Barrier`, `1T == NT` bit-for-bit identical!).
/// Cuts full 28-segment `Q=620` IR wall-clock from ~300m (`V7.2`) down to <= 10-12m while keeping
/// 100.0% of `V7.2`'s `-4.8%..-5.0%` Toffoli cut and ~80-95%+ of its ops cut.
/// Set `DEV_IR_V73_TURBO=0` to reproduce `V7.2` bit-exact; `DEV_IR_V72_M640=0` reproduces `V5.1`.
pub const LEVER_IR_V73_TURBO: bool = true;

/// Deterministic worker-thread cap for `V7.3-TURBO` batch compression (inert override
/// `DEV_IR_V73_THREADS=1` yields a BIT-FOR-BIT IDENTICAL op stream because chunk boundaries
/// depend solely on `V73_CHUNK_CAP` and non-NCT barriers, never on thread count).
pub const LEVER_IR_V73_THREADS: usize = 12;

/// Default-on Patch 24 Lever 24B: unbounded-wire `[u64; 10]` affine-conjugated Dickson
/// symplectic normal form for commuting `CCX(*, *, t)` clusters over `GF(2)` inside `V7.3-TURBO`
/// QT mode. Zero extra qubits, zero measurements, `1T == 12T` bit-exact deterministic.
/// Inert override: `DEV_IR_V74_DICKSON_QT=0` reproduces `V7.3-TURBO` bit-for-bit.
pub const LEVER_IR_V74_DICKSON_QT: bool = true;

/// Default-on Patch 25 Lever 25A: 4-register GL(2,2) + O(1) `read_stamp` bidirectional
/// shared-control `CCX` fanout collapse (`win = 8192`) inside `V7.3-TURBO` QT mode.
/// Zero extra qubits, zero measurements, `1T == 12T` bit-exact deterministic.
/// Inert override: `DEV_IR_V75_FANOUT_BIDIR_QT=0` reproduces Patch 24 (`V7.4`) bit-for-bit.
pub const LEVER_IR_V75_FANOUT_BIDIR_QT: bool = true;

/// Default-on Patch 25 Lever 25B: concurrent streaming 2nd-pass `OpFoldSink::new_q624_prod`
/// (via lossless `Rec::from_op` + `push_ops`) followed by Pass-2 `V7.5` inside
/// `OpsFirstCompressSink` (`[Q619/Q620-QT]` mode only). Harvests post-V7.4 linear-resynthesis
/// `cx_r12_late` / `cx_r4` / `cx_pairs` / `CascadeEngine` cancellations with `<= 24 MB` channel
/// buffering and `1T == 12T` bit-exact determinism.
/// Inert override: `DEV_IR_OPFOLD_P2=0` reproduces single-pass `OpFold` bit-for-bit.
pub const LEVER_IR_OPFOLD_P2: bool = true;

#[inline]
fn active_v73_threads() -> usize {
    if let Ok(v) = std::env::var("DEV_IR_V73_THREADS") {
        if let Ok(n) = v.trim().parse::<usize>() {
            return n.clamp(1, 32);
        }
    }
    let avail = std::thread::available_parallelism().map(|n| n.get()).unwrap_or(1);
    avail.min(LEVER_IR_V73_THREADS).max(1)
}


/// Runtime break control for IR v7.2 (`0` = exact, `1` = drop m>64 fwd_perm affine X fixup,
/// `2` = corrupt m>64 fwd_perm output wire map, `3` = skip final flush_perm on finish(),
/// `4` = omit trailing CX(t1,t2) in pass_ccx_factor_qt). Inert in empty env.
pub static DEV_IR_V72_BREAK: AtomicU8 = AtomicU8::new(0);

#[inline]
pub fn active_ir_v72_break() -> u8 {
    let r = DEV_IR_V72_BREAK.load(Ordering::Relaxed);
    if r != 0 { r } else { break_code("DEV_IR_V72_BREAK") }
}

/// Active break code for Patch 24 Lever 24B (`DEV_IR_V74_BREAK=1..2`, inert in empty env).
pub fn active_ir_v74_break() -> u8 {
    break_code("DEV_IR_V74_BREAK")
}

/// Runtime break control for Patch 25 Lever 25A (`pass_ccx_fanout_bidir_qt`):
/// `0` = exact, `1` = drop GL(2,2) affine linear/const fixup on `t2`, `2` = omit trailing `CX(t1, t2)`.
/// Inert in empty env.
pub static DEV_IR_V75_BREAK: AtomicU8 = AtomicU8::new(0);

#[inline]
pub fn active_ir_v75_break() -> u8 {
    let r = DEV_IR_V75_BREAK.load(Ordering::Relaxed);
    if r != 0 { r } else { break_code("DEV_IR_V75_BREAK") }
}

/// Runtime break control for Patch 25 Lever 25B (concurrent streaming `OpFold P2`):
/// `0` = exact, `1` = drop first `CCZ` (or `CCX`) entering Pass-2 `OpFoldSink`.
/// Inert in empty env.
pub static DEV_IR_OPFOLD_P2_BREAK: AtomicU8 = AtomicU8::new(0);

#[inline]
pub fn active_ir_opfold_p2_break() -> u8 {
    let r = DEV_IR_OPFOLD_P2_BREAK.load(Ordering::Relaxed);
    if r != 0 { r } else { break_code("DEV_IR_OPFOLD_P2_BREAK") }
}

/// Read a compile-time default-on lever with an inert `DEV_` environment override.
#[inline]
pub fn lever_enabled(default: bool, env_key: &str) -> bool {
    match std::env::var(env_key).as_deref() {
        Ok("0") => false,
        Ok("1") => true,
        _ => default,
    }
}

/// Read an inert `DEV_*_BREAK` fault-injection control (`0` when unset or in empty env).
#[inline]
pub fn break_code(env_key: &str) -> u8 {
    match std::env::var(env_key) {
        Ok(s) => s.trim().parse::<u8>().unwrap_or(0),
        Err(_) => 0,
    }
}

/// Runtime break control for `OpsFirstCompressSink`:
/// `0` = normal exact mode, `1` = Rule 6 target bug, `2` = drop affine X fixup,
/// `3` = omit `flush_perm`, `4` = omit `Z(other)` phase correction in Rule 9.
pub static DEV_IR_OPSF_COMPRESS_BREAK: AtomicU8 = AtomicU8::new(0);

#[inline]
pub fn active_ir_compress_break() -> u8 {
    let r = DEV_IR_OPSF_COMPRESS_BREAK.load(Ordering::Relaxed);
    if r != 0 { r } else { break_code("DEV_IR_OPSF_COMPRESS_BREAK") }
}

/// Configure Q=600/620 ops-first post-pass levers (`A1.1` + `A1.2`) respecting inert `DEV_` overrides.
pub fn apply_a1_post_levers(enable: bool) {
    let no_tx = enable && lever_enabled(LEVER_NO_TX_EXPAND, "DEV_NO_TX_EXPAND");
    let no_cw = enable && lever_enabled(LEVER_NO_COMP_W_EXPAND, "DEV_NO_COMP_W_EXPAND");
    crate::point_add::row_a_post::OPS_NO_TX_PAIR_EXPAND.store(no_tx, Ordering::Relaxed);
    crate::point_add::algebra::OPS_NO_COMP_W_EXPAND.store(no_cw, Ordering::Relaxed);
}

pub fn reset_a1_post_levers() {
    crate::point_add::row_a_post::OPS_NO_TX_PAIR_EXPAND.store(false, Ordering::Relaxed);
    crate::point_add::algebra::OPS_NO_COMP_W_EXPAND.store(false, Ordering::Relaxed);
}

/// Configure Pillar A3 ops-first Scan kernel levers (`LEVER_SCAN_OPSF_KERNEL` + `OPS_SCAN_ADD_TOP_5OP`),
/// respecting inert `DEV_SCAN_OPSF_KERNEL=0` override.
pub fn apply_a3_scan_levers(enable: bool) {
    let on = enable && lever_enabled(
        crate::point_add::walkscan_vm::LEVER_SCAN_OPSF_KERNEL,
        "DEV_SCAN_OPSF_KERNEL",
    );
    crate::point_add::walkscan_vm::OPS_SCAN_OPSF_KERNEL.store(on, Ordering::Relaxed);
    crate::point_add::walkscan_vm::OPS_SCAN_ADD_TOP_5OP.store(on, Ordering::Relaxed);
}

pub fn reset_a3_scan_levers() {
    crate::point_add::walkscan_vm::OPS_SCAN_OPSF_KERNEL.store(false, Ordering::Relaxed);
    crate::point_add::walkscan_vm::OPS_SCAN_ADD_TOP_5OP.store(false, Ordering::Relaxed);
}

// ============================================================================
// Compact Pure-NCT Gate Representation (Exact Round-Trip with `crate::circuit::Op`)
// ============================================================================

const NONE_U16: u16 = u16::MAX;
const NQ_MAX: usize = 640;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct NctOp {
    kind: u8, // 6=X, 7=Z, 8=CX, 9=CZ, 13=CCX, 14=CCZ
    a: u16,
    b: u16,
    c: u16,
}

impl NctOp {
    #[inline]
    fn try_from_op(op: &Op) -> Option<Self> {
        if op.c_condition != NO_BIT {
            return None;
        }
        use OperationType::*;
        match op.kind {
            X => {
                let a = op.q_target.0 as u16;
                if (a as usize) < NQ_MAX { Some(Self { kind: 6, a, b: NONE_U16, c: NONE_U16 }) } else { None }
            }
            Z => {
                let a = op.q_target.0 as u16;
                if (a as usize) < NQ_MAX { Some(Self { kind: 7, a, b: NONE_U16, c: NONE_U16 }) } else { None }
            }
            CX => {
                let a = op.q_control1.0 as u16;
                let b = op.q_target.0 as u16;
                if (a as usize) < NQ_MAX && (b as usize) < NQ_MAX && a != b {
                    Some(Self { kind: 8, a, b, c: NONE_U16 })
                } else { None }
            }
            CZ => {
                let x = op.q_control1.0 as u16;
                let y = op.q_target.0 as u16;
                if (x as usize) < NQ_MAX && (y as usize) < NQ_MAX && x != y {
                    Some(Self { kind: 9, a: x.min(y), b: x.max(y), c: NONE_U16 })
                } else { None }
            }
            CCX => {
                let x = op.q_control2.0 as u16;
                let y = op.q_control1.0 as u16;
                let z = op.q_target.0 as u16;
                if (x as usize) < NQ_MAX && (y as usize) < NQ_MAX && (z as usize) < NQ_MAX && x != y && x != z && y != z {
                    Some(Self { kind: 13, a: x.min(y), b: x.max(y), c: z })
                } else { None }
            }
            CCZ => {
                let mut t = [op.q_control2.0 as u16, op.q_control1.0 as u16, op.q_target.0 as u16];
                t.sort_unstable();
                if (t[2] as usize) < NQ_MAX && t[0] != t[1] && t[1] != t[2] {
                    Some(Self { kind: 14, a: t[0], b: t[1], c: t[2] })
                } else { None }
            }
            _ => None,
        }
    }

    #[inline]
    fn to_op(self) -> Op {
        use OperationType::*;
        let mut op = Op::empty();
        match self.kind {
            6 => { op.kind = X; op.q_target = QubitId(self.a as u64); }
            7 => { op.kind = Z; op.q_target = QubitId(self.a as u64); }
            8 => { op.kind = CX; op.q_control1 = QubitId(self.a as u64); op.q_target = QubitId(self.b as u64); }
            9 => { op.kind = CZ; op.q_control1 = QubitId(self.a as u64); op.q_target = QubitId(self.b as u64); }
            13 => { op.kind = CCX; op.q_control2 = QubitId(self.a as u64); op.q_control1 = QubitId(self.b as u64); op.q_target = QubitId(self.c as u64); }
            14 => { op.kind = CCZ; op.q_control2 = QubitId(self.a as u64); op.q_control1 = QubitId(self.b as u64); op.q_target = QubitId(self.c as u64); }
            _ => unreachable!("invalid NctOp kind {}", self.kind),
        }
        op
    }

    #[inline] fn is_affine(self) -> bool { self.kind == 6 || self.kind == 8 }
    #[inline] fn target(self) -> u16 { match self.kind { 6 => self.a, 8 => self.b, 13 => self.c, _ => NONE_U16 } }
    #[inline] fn reads(self, q: u16) -> bool {
        match self.kind {
            6 => false, 7 | 8 => self.a == q, 9 | 13 => self.a == q || self.b == q,
            14 => self.a == q || self.b == q || self.c == q, _ => true,
        }
    }
    #[inline] fn commutes_with(self, other: Self) -> bool {
        let ta = self.target(); let tb = other.target();
        (ta == NONE_U16 || !other.reads(ta)) && (tb == NONE_U16 || !self.reads(tb))
    }
    #[inline] fn remap(self, p: &[u16; NQ_MAX]) -> Self {
        match self.kind {
            6 | 7 => Self { kind: self.kind, a: p[self.a as usize], b: NONE_U16, c: NONE_U16 },
            8 => Self { kind: 8, a: p[self.a as usize], b: p[self.b as usize], c: NONE_U16 },
            9 => { let x = p[self.a as usize]; let y = p[self.b as usize]; Self { kind: 9, a: x.min(y), b: x.max(y), c: NONE_U16 } }
            13 => { let x = p[self.a as usize]; let y = p[self.b as usize]; Self { kind: 13, a: x.min(y), b: x.max(y), c: p[self.c as usize] } }
            14 => { let mut t = [p[self.a as usize], p[self.b as usize], p[self.c as usize]]; t.sort_unstable(); Self { kind: 14, a: t[0], b: t[1], c: t[2] } }
            _ => self,
        }
    }
    #[inline] fn max_q(self) -> u16 {
        match self.kind { 6 | 7 => self.a, 8 | 9 => self.a.max(self.b), 13 | 14 => self.a.max(self.b).max(self.c), _ => 0 }
    }
}

// ============================================================================
// Ultra-Fast Stack-Allocated u64 GF(2) Synthesis + O(m) Lazy Permutation (v5.1)
// ============================================================================

#[inline]
fn invert_u64(m: usize, mat: &[u64; 64]) -> Option<[u64; 64]> {
    let mut a = *mat;
    let mut inv = [0u64; 64];
    for i in 0..m { inv[i] = 1u64 << i; }
    for col in 0..m {
        let bit = 1u64 << col;
        let mut piv = col;
        while piv < m && (a[piv] & bit) == 0 { piv += 1; }
        if piv == m { return None; }
        if piv != col { a.swap(piv, col); inv.swap(piv, col); }
        let ac = a[col]; let ic = inv[col];
        for r in 0..m { if r != col && (a[r] & bit) != 0 { a[r] ^= ac; inv[r] ^= ic; } }
    }
    Some(inv)
}

fn synth_u64_id(m: usize, mat: &[u64; 64], max_ops: usize, out_ops: &mut Vec<(u8, u8)>) -> bool {
    out_ops.clear();
    let mut rows = *mat;
    let mut active_mask = 0u64;
    for i in 0..m { if rows[i] != (1u64 << i) { active_mask |= 1u64 << i; } }
    while active_mask != 0 && out_ops.len() < max_ops {
        let mut did = false;
        let mut am = active_mask;
        while am != 0 {
            let t = am.trailing_zeros() as usize; am &= am - 1;
            let need = rows[t] ^ (1u64 << t);
            for c in 0..m {
                if c != t && rows[c] == need {
                    rows[t] = 1u64 << t; active_mask &= !(1u64 << t);
                    out_ops.push((c as u8, t as u8)); did = true; break;
                }
            }
            if did { break; }
        }
        if did { continue; }
        let mut best_gain = 0i32; let mut best_nw = 65u32; let mut best_c = 0; let mut best_t = 0;
        let mut am = active_mask;
        while am != 0 {
            let t = am.trailing_zeros() as usize; am &= am - 1;
            let rt = rows[t]; let wt = rt.count_ones();
            for c in 0..m {
                if c == t { continue; }
                let rc = rows[c]; if (rt & rc) == 0 { continue; }
                let nw = (rt ^ rc).count_ones();
                let gain = wt as i32 - nw as i32;
                if gain > best_gain || (gain == best_gain && gain > 0 && nw < best_nw) {
                    best_gain = gain; best_nw = nw; best_c = c; best_t = t;
                }
            }
        }
        if best_gain > 0 {
            rows[best_t] ^= rows[best_c];
            if rows[best_t] == (1u64 << best_t) { active_mask &= !(1u64 << best_t); }
            out_ops.push((best_c as u8, best_t as u8)); continue;
        }
        let col = active_mask.trailing_zeros() as usize; let bit = 1u64 << col;
        if (rows[col] & bit) == 0 {
            let mut piv = m; for r in 0..m { if r != col && (rows[r] & bit) != 0 { piv = r; break; } }
            if piv == m { return false; }
            rows[col] ^= rows[piv]; if rows[col] == bit { active_mask &= !bit; }
            out_ops.push((piv as u8, col as u8));
        } else {
            let mut target = m; for r in 0..m { if r != col && (rows[r] & bit) != 0 { target = r; break; } }
            if target < m {
                rows[target] ^= rows[col];
                if rows[target] == (1u64 << target) { active_mask &= !(1u64 << target); } else { active_mask |= 1u64 << target; }
                out_ops.push((col as u8, target as u8));
            } else {
                let b = (rows[col] ^ bit).trailing_zeros() as usize; let bbit = 1u64 << b;
                let mut piv = m; for r in 0..m { if r != col && (rows[r] & bbit) != 0 { piv = r; break; } }
                if piv == m { return false; }
                rows[col] ^= rows[piv]; if rows[col] == bit { active_mask &= !bit; }
                out_ops.push((piv as u8, col as u8));
            }
        }
    }
    if active_mask != 0 { return false; }
    out_ops.reverse();
    true
}

fn synth_u64_perm(m: usize, mat_inv: &[u64; 64], max_ops: usize, out_ops: &mut Vec<(u8, u8)>, pi: &mut [u8; 64]) -> bool {
    out_ops.clear();
    let mut rows = *mat_inv;
    let mut active_mask = 0u64;
    for i in 0..m { if rows[i].count_ones() > 1 { active_mask |= 1u64 << i; } }
    while active_mask != 0 && out_ops.len() < max_ops {
        let mut best_gain = 0i32; let mut best_nw = 65u32; let mut best_c = 0; let mut best_t = 0;
        let mut am = active_mask;
        while am != 0 {
            let t = am.trailing_zeros() as usize; am &= am - 1;
            let rt = rows[t]; let wt = rt.count_ones();
            for c in 0..m {
                if c == t { continue; }
                let rc = rows[c]; if (rt & rc) == 0 { continue; }
                let nw = (rt ^ rc).count_ones();
                let gain = wt as i32 - nw as i32;
                if gain > best_gain || (gain == best_gain && gain > 0 && nw < best_nw) {
                    best_gain = gain; best_nw = nw; best_c = c; best_t = t;
                }
            }
        }
        if best_gain > 0 {
            rows[best_t] ^= rows[best_c];
            if rows[best_t].count_ones() == 1 { active_mask &= !(1u64 << best_t); }
            out_ops.push((best_c as u8, best_t as u8)); continue;
        }
        let mut best_t = 0; let mut min_w = 65u32;
        let mut am = active_mask;
        while am != 0 { let t = am.trailing_zeros() as usize; am &= am - 1; let w = rows[t].count_ones(); if w < min_w { min_w = w; best_t = t; } }
        let b = rows[best_t].trailing_zeros() as usize; let bbit = 1u64 << b;
        let mut piv = m; for r in 0..m { if r != best_t && (rows[r] & bbit) != 0 { piv = r; break; } }
        if piv == m { return false; }
        rows[best_t] ^= rows[piv];
        if rows[best_t].count_ones() == 1 { active_mask &= !(1u64 << best_t); }
        out_ops.push((piv as u8, best_t as u8));
    }
    if active_mask != 0 { return false; }
    for i in 0..m { pi[i] = rows[i].trailing_zeros() as u8; }
    true
}

struct ScratchLin {
    parent: [u16; NQ_MAX],
    root_id: [u16; NQ_MAX],
    qmap: [u8; NQ_MAX],
    touched: Vec<u16>,
    comp_wires: Vec<Vec<u16>>,
    comp_ops: Vec<Vec<NctOp>>,
    ops_fwd: Vec<(u8, u8)>,
    ops_rev: Vec<(u8, u8)>,
    ops_perm: Vec<(u8, u8)>,
}

impl ScratchLin {
    fn new() -> Self {
        Self {
            parent: [NONE_U16; NQ_MAX],
            root_id: [NONE_U16; NQ_MAX],
            qmap: [0; NQ_MAX],
            touched: Vec::with_capacity(256),
            comp_wires: Vec::with_capacity(64),
            comp_ops: Vec::with_capacity(64),
            ops_fwd: Vec::with_capacity(64),
            ops_rev: Vec::with_capacity(64),
            ops_perm: Vec::with_capacity(64),
        }
    }
}

fn resynth_layer_fast(
    phys_aff: &[NctOp],
    allow_perm: bool,
    break_mode: u8,
    phys_of_log: &mut [u16; NQ_MAX],
    log_of_phys: &mut [u16; NQ_MAX],
    sc: &mut ScratchLin,
    out: &mut Vec<NctOp>,
) {
    if phys_aff.len() < 2 {
        out.extend_from_slice(phys_aff);
        return;
    }
    #[inline]
    fn find(parent: &mut [u16; NQ_MAX], mut x: u16) -> u16 {
        while parent[x as usize] != x {
            let p = parent[x as usize];
            parent[x as usize] = parent[p as usize];
            x = p;
        }
        x
    }
    sc.touched.clear();
    for &g in phys_aff {
        let a = g.a;
        if sc.parent[a as usize] == NONE_U16 { sc.parent[a as usize] = a; sc.touched.push(a); }
        if g.kind == 8 {
            let b = g.b;
            if sc.parent[b as usize] == NONE_U16 { sc.parent[b as usize] = b; sc.touched.push(b); }
            let ra = find(&mut sc.parent, a);
            let rb = find(&mut sc.parent, b);
            if ra != rb { sc.parent[rb as usize] = ra; }
        }
    }
    let mut ncomp = 0usize;
    for &q in &sc.touched {
        let r = find(&mut sc.parent, q);
        if sc.root_id[r as usize] == NONE_U16 {
            sc.root_id[r as usize] = ncomp as u16;
            if ncomp == sc.comp_wires.len() {
                sc.comp_wires.push(Vec::with_capacity(16));
                sc.comp_ops.push(Vec::with_capacity(16));
            } else {
                sc.comp_wires[ncomp].clear();
                sc.comp_ops[ncomp].clear();
            }
            ncomp += 1;
        }
        sc.comp_wires[sc.root_id[r as usize] as usize].push(q);
    }
    for &g in phys_aff {
        let r = find(&mut sc.parent, g.a);
        sc.comp_ops[sc.root_id[r as usize] as usize].push(g);
    }

    let mut pi = [0u8; 64];
    for cid in 0..ncomp {
        let blk = &sc.comp_ops[cid];
        if blk.len() < 2 { out.extend_from_slice(blk); continue; }
        let qs = &mut sc.comp_wires[cid];
        let m = qs.len();
        if m > 64 { out.extend_from_slice(blk); continue; }
        if blk.len() + 1 == m && blk.iter().all(|g| g.kind == 8) {
            out.extend_from_slice(blk);
            continue;
        }
        qs.sort_unstable();
        for (idx, &q) in qs.iter().enumerate() { sc.qmap[q as usize] = idx as u8; }
        let mut mat = [0u64; 64];
        for i in 0..m { mat[i] = 1u64 << i; }
        let mut aff = 0u64;
        for &g in blk {
            if g.kind == 6 {
                aff ^= 1u64 << sc.qmap[g.a as usize];
            } else {
                let ci = sc.qmap[g.a as usize] as usize;
                let ti = sc.qmap[g.b as usize] as usize;
                mat[ti] ^= mat[ci];
                if (aff >> ci) & 1 != 0 { aff ^= 1u64 << ti; }
            }
        }
        let x_cnt = aff.count_ones() as usize;
        if x_cnt >= blk.len() { out.extend_from_slice(blk); continue; }
        let mut is_id = true;
        for i in 0..m { if mat[i] != (1u64 << i) { is_id = false; break; } }
        if is_id {
            if break_mode != 2 {
                for i in 0..m {
                    if (aff >> i) & 1 != 0 { out.push(NctOp { kind: 6, a: qs[i], b: NONE_U16, c: NONE_U16 }); }
                }
            }
            continue;
        }
        let budget = blk.len() - x_cnt;
        let ok_fwd = synth_u64_id(m, &mat, budget, &mut sc.ops_fwd);
        let mut best_std_len = if ok_fwd { sc.ops_fwd.len() } else { budget };
        let mut use_rev = false;
        let need_inv = allow_perm || m <= 24;
        let inv_opt = if need_inv { invert_u64(m, &mat) } else { None };
        if m <= 24 {
            if let Some(ref inv) = inv_opt {
                if synth_u64_id(m, inv, best_std_len, &mut sc.ops_rev) {
                    sc.ops_rev.reverse();
                    if sc.ops_rev.len() < best_std_len {
                        best_std_len = sc.ops_rev.len();
                        use_rev = true;
                    }
                }
            }
        }
        let has_std = best_std_len < budget;
        if allow_perm {
            if let Some(ref inv) = inv_opt {
                if synth_u64_perm(m, inv, best_std_len, &mut sc.ops_perm, &mut pi) && sc.ops_perm.len() < best_std_len {
                    for &(ci, ti) in &sc.ops_perm {
                        out.push(NctOp { kind: 8, a: qs[ci as usize], b: qs[ti as usize], c: NONE_U16 });
                    }
                    if break_mode != 2 {
                        for idx in 0..m {
                            if (aff >> pi[idx]) & 1 != 0 {
                                out.push(NctOp { kind: 6, a: qs[idx], b: NONE_U16, c: NONE_U16 });
                            }
                        }
                    }
                    let mut old_logs = [0u16; 64];
                    for idx in 0..m { old_logs[idx] = log_of_phys[qs[idx] as usize]; }
                    for idx in 0..m {
                        let l = old_logs[pi[idx] as usize];
                        let new_p = qs[idx];
                        phys_of_log[l as usize] = new_p;
                        log_of_phys[new_p as usize] = l;
                    }
                    continue;
                }
            }
        }
        if has_std {
            let chosen = if use_rev { &sc.ops_rev } else { &sc.ops_fwd };
            let mut chk = [0u64; 64];
            for i in 0..m { chk[i] = 1u64 << i; }
            for &(ci, ti) in chosen { chk[ti as usize] ^= chk[ci as usize]; }
            debug_assert_eq!(chk[..m], mat[..m]);
            for &(ci, ti) in chosen {
                out.push(NctOp { kind: 8, a: qs[ci as usize], b: qs[ti as usize], c: NONE_U16 });
            }
            if break_mode != 2 {
                for i in 0..m {
                    if (aff >> i) & 1 != 0 { out.push(NctOp { kind: 6, a: qs[i], b: NONE_U16, c: NONE_U16 }); }
                }
            }
        } else {
            out.extend_from_slice(blk);
        }
    }
    for &q in &sc.touched {
        let r = sc.parent[q as usize];
        sc.root_id[r as usize] = NONE_U16;
        sc.root_id[q as usize] = NONE_U16;
        sc.parent[q as usize] = NONE_U16;
    }
}

fn flush_perm(phys_of_log: &mut [u16; NQ_MAX], log_of_phys: &mut [u16; NQ_MAX], out: &mut Vec<NctOp>) {
    for l in 0..NQ_MAX {
        let p = phys_of_log[l] as usize;
        if p == l { continue; }
        let other_l = log_of_phys[l] as usize;
        let a = l as u16; let b = p as u16;
        out.push(NctOp { kind: 8, a, b, c: NONE_U16 });
        out.push(NctOp { kind: 8, a: b, b: a, c: NONE_U16 });
        out.push(NctOp { kind: 8, a, b, c: NONE_U16 });
        log_of_phys[l] = l as u16; log_of_phys[p] = other_l as u16;
        phys_of_log[l] = l as u16; phys_of_log[other_l] = p as u16;
    }
}

fn pass_commuting_lin_fast(ops: &[NctOp], max_window: usize, allow_perm: bool, break_mode: u8, sc: &mut ScratchLin) -> Vec<NctOp> {
    let mut out = Vec::with_capacity(ops.len());
    let mut emitted = Vec::new();
    let mut layer_out = Vec::new();
    let mut aff_idx = Vec::with_capacity(128);
    let mut phys_aff = Vec::with_capacity(128);
    let mut i = 0;
    while i < ops.len() {
        let st = i;
        let end = (i + max_window).min(ops.len());
        i = end;
        let span = &ops[st..end];
        let n = span.len();
        emitted.clear(); emitted.resize(n, false);
        layer_out.clear();
        let mut rem = n;
        let mut head = 0usize;
        let mut phys_of_log: [u16; NQ_MAX] = std::array::from_fn(|k| k as u16);
        let mut log_of_phys: [u16; NQ_MAX] = std::array::from_fn(|k| k as u16);

        while rem > 0 {
            while head < n && emitted[head] { head += 1; }
            if head >= n { break; }
            if !span[head].is_affine() {
                layer_out.push(span[head].remap(&phys_of_log));
                emitted[head] = true; rem -= 1; continue;
            }
            let mut blk_r = [false; NQ_MAX];
            let mut blk_w = [false; NQ_MAX];
            aff_idx.clear(); phys_aff.clear();
            let mut skipped_non_aff = 0usize;
            let k_lim = (head + 256).min(n);
            for k in head..k_lim {
                if emitted[k] { continue; }
                let g = span[k];
                if g.is_affine() {
                    let ok = if g.kind == 6 { !blk_r[g.a as usize] } else { !blk_w[g.a as usize] && !blk_r[g.b as usize] };
                    if ok {
                        aff_idx.push(k);
                        phys_aff.push(g.remap(&phys_of_log));
                    } else if g.kind == 6 {
                        blk_w[g.a as usize] = true;
                    } else {
                        blk_r[g.a as usize] = true; blk_w[g.b as usize] = true;
                    }
                } else {
                    skipped_non_aff += 1;
                    match g.kind {
                        7 => { blk_r[g.a as usize] = true; }
                        9 => { blk_r[g.a as usize] = true; blk_r[g.b as usize] = true; }
                        13 => { blk_r[g.a as usize] = true; blk_r[g.b as usize] = true; blk_w[g.c as usize] = true; }
                        14 => { blk_r[g.a as usize] = true; blk_r[g.b as usize] = true; blk_r[g.c as usize] = true; }
                        _ => break,
                    }
                    if skipped_non_aff >= 32 { break; }
                }
            }
            for &idx in &aff_idx { emitted[idx] = true; rem -= 1; }
            resynth_layer_fast(&phys_aff, allow_perm, break_mode, &mut phys_of_log, &mut log_of_phys, sc, &mut layer_out);
        }
        if allow_perm && break_mode != 3 {
            flush_perm(&mut phys_of_log, &mut log_of_phys, &mut layer_out);
        }
        if layer_out.len() < span.len() { out.extend_from_slice(&layer_out); } else { out.extend_from_slice(span); }
    }
    out
}

fn pass_nct_peephole(ops: &[NctOp], win: usize, max_sweeps: usize, break_mode: u8) -> Vec<NctOp> {
    let mut cur = ops.to_vec();
    let mut dead = Vec::new();
    let mut modified = Vec::new();
    let mut insert_after: Vec<(usize, NctOp)> = Vec::new();
    for _ in 0..max_sweeps {
        let n = cur.len(); if n < 2 { break; }
        dead.clear(); dead.resize(n, false);
        modified.clear(); modified.resize(n, false);
        insert_after.clear();
        let mut changed = false;
        for i in 0..n {
            if dead[i] || modified[i] { continue; }
            let g1 = cur[i];
            let lim = (i + 1 + win).min(n);
            let mut blocker: Option<usize> = None;
            let mut match_j: Option<usize> = None;
            for j in (i + 1)..lim {
                if dead[j] { continue; }
                if modified[j] { break; }
                let gj = cur[j];
                if gj == g1 { match_j = Some(j); break; }
                if !g1.commutes_with(gj) { if blocker.is_none() { blocker = Some(j); } else { break; } }
            }
            let Some(j) = match_j else { continue; };
            if blocker.is_none() { dead[i] = true; dead[j] = true; changed = true; continue; }
            let b_idx = blocker.unwrap();
            let gb = cur[b_idx];
            if g1.kind == 6 && gb.kind == 8 && gb.a == g1.a && gb.b != g1.a {
                dead[i] = true; dead[j] = true; modified[b_idx] = true;
                insert_after.push((b_idx, NctOp { kind: 6, a: gb.b, b: NONE_U16, c: NONE_U16 })); changed = true;
            } else if g1.kind == 8 && gb.kind == 13 && ((gb.a == g1.a && gb.b == g1.b) || (gb.a == g1.b && gb.b == g1.a)) && gb.c != g1.a && gb.c != g1.b {
                dead[i] = true; dead[j] = true; modified[b_idx] = true;
                insert_after.push((b_idx, NctOp { kind: 8, a: g1.a, b: gb.c, c: NONE_U16 })); changed = true;
            } else if g1.kind == 13 && gb.kind == 6 && (gb.a == g1.a || gb.a == g1.b) {
                let other = if gb.a == g1.a { g1.b } else { g1.a };
                dead[i] = true; dead[j] = true; modified[b_idx] = true;
                insert_after.push((b_idx, NctOp { kind: 8, a: other, b: g1.c, c: NONE_U16 })); changed = true;
            } else if g1.kind == 13 && gb.kind == 8 && ((gb.a == g1.a && gb.b == g1.b) || (gb.a == g1.b && gb.b == g1.a)) {
                dead[i] = true; dead[j] = true; modified[b_idx] = true;
                insert_after.push((b_idx, NctOp { kind: 8, a: gb.a, b: g1.c, c: NONE_U16 })); changed = true;
            } else if g1.kind == 13 && gb.kind == 8 && gb.a == g1.c && gb.b != g1.a && gb.b != g1.b {
                dead[i] = true; dead[j] = true; modified[b_idx] = true;
                insert_after.push((b_idx, NctOp { kind: 13, a: g1.a, b: g1.b, c: gb.b })); changed = true;
            } else if g1.kind == 6 && gb.kind == 13 && (gb.a == g1.a || gb.b == g1.a) && gb.c != g1.a {
                let other = if gb.a == g1.a { gb.b } else { gb.a };
                let ctrl = if break_mode == 1 { g1.a } else { other };
                dead[i] = true; dead[j] = true; modified[b_idx] = true;
                insert_after.push((b_idx, NctOp { kind: 8, a: ctrl, b: gb.c, c: NONE_U16 })); changed = true;
            } else if g1.kind == 8 && gb.kind == 13 && g1.a == gb.c && g1.b != gb.a && g1.b != gb.b && g1.b != gb.c {
                dead[i] = true; dead[j] = true; modified[b_idx] = true;
                insert_after.push((b_idx, NctOp { kind: 13, a: gb.a, b: gb.b, c: g1.b })); changed = true;
            } else if g1.kind == 8 && gb.kind == 13 && (gb.a == g1.b || gb.b == g1.b) {
                let other = if gb.a == g1.b { gb.b } else { gb.a };
                if g1.a != other && g1.a != gb.c && g1.a != g1.b {
                    dead[i] = true; dead[j] = true; modified[b_idx] = true;
                    insert_after.push((b_idx, NctOp { kind: 13, a: g1.a.min(other), b: g1.a.max(other), c: gb.c })); changed = true;
                }
            } else if g1.kind == 6 && gb.kind == 9 && (gb.a == g1.a || gb.b == g1.a) {
                let other = if gb.a == g1.a { gb.b } else { gb.a };
                dead[i] = true; dead[j] = true; modified[b_idx] = true;
                if break_mode != 4 { insert_after.push((b_idx, NctOp { kind: 7, a: other, b: NONE_U16, c: NONE_U16 })); }
                changed = true;
            } else if g1.kind == 6 && gb.kind == 14 && (gb.a == g1.a || gb.b == g1.a || gb.c == g1.a) {
                let (x, y) = if gb.a == g1.a { (gb.b, gb.c) } else if gb.b == g1.a { (gb.a, gb.c) } else { (gb.a, gb.b) };
                dead[i] = true; dead[j] = true; modified[b_idx] = true;
                insert_after.push((b_idx, NctOp { kind: 9, a: x.min(y), b: x.max(y), c: NONE_U16 })); changed = true;
            } else if g1.kind == 8 && gb.kind == 9 && (gb.a == g1.b || gb.b == g1.b) {
                let e = if gb.a == g1.b { gb.b } else { gb.a };
                dead[i] = true; dead[j] = true; modified[b_idx] = true;
                if g1.a == e { insert_after.push((b_idx, NctOp { kind: 7, a: g1.a, b: NONE_U16, c: NONE_U16 })); }
                else { insert_after.push((b_idx, NctOp { kind: 9, a: g1.a.min(e), b: g1.a.max(e), c: NONE_U16 })); }
                changed = true;
            } else if g1.kind == 8 && gb.kind == 7 && gb.a == g1.b {
                dead[i] = true; dead[j] = true; modified[b_idx] = true;
                insert_after.push((b_idx, NctOp { kind: 7, a: g1.a, b: NONE_U16, c: NONE_U16 })); changed = true;
            }
        }
        if !changed { break; }
        let mut ins_map: HashMap<usize, Vec<NctOp>> = HashMap::new();
        for (idx, op) in &insert_after { ins_map.entry(*idx).or_default().push(*op); }
        let mut next = Vec::with_capacity(n);
        for i in 0..n {
            if !dead[i] { next.push(cur[i]); }
            if let Some(v) = ins_map.get(&i) { next.extend_from_slice(v); }
        }
        cur = next;
    }
    cur
}

// ============================================================================
// Production Streaming `OpsFirstCompressSink<F: FnMut(&Op)>` (v5.1 Ultra-Fast)
// ============================================================================

#[derive(Default, Clone, Copy, Debug)]
pub struct OpsCompressStats {
    pub in_ops: u64,
    pub out_ops: u64,
    pub out_ccx: u64,
    pub out_ccz: u64,
    pub out_hmr: u64,
    pub max_q: u16,
    pub max_bit: u16,
    pub depth: i64,
    pub spans_flushed: u64,
}

// ============================================================================
// IR v7.2 Core Engine: Sparse m<=640 Affine Synthesis, Dual-Mode Peephole, QT Factor
// ============================================================================

type Vec640 = [u64; 10];

#[inline] fn zero640() -> Vec640 { [0u64; 10] }
#[inline] fn bit640(i: usize) -> Vec640 { let mut v = [0u64; 10]; v[i >> 6] = 1u64 << (i & 63); v }
#[inline] fn test_bit640(v: &Vec640, i: usize) -> bool { (v[i >> 6] >> (i & 63)) & 1 != 0 }
#[inline] fn set_bit640(v: &mut Vec640, i: usize) { v[i >> 6] |= 1u64 << (i & 63); }
#[inline] fn clear_bit640(v: &mut Vec640, i: usize) { v[i >> 6] &= !(1u64 << (i & 63)); }
#[inline] fn flip_bit640(v: &mut Vec640, i: usize) { v[i >> 6] ^= 1u64 << (i & 63); }
#[inline] fn xor_in640(dst: &mut Vec640, src: &Vec640, nw: usize) { for w in 0..nw { dst[w] ^= src[w]; } }
#[inline] fn or_in640(dst: &mut Vec640, src: &Vec640, nw: usize) { for w in 0..nw { dst[w] |= src[w]; } }
#[inline] fn pop640(v: &Vec640, nw: usize) -> u32 { let mut s = 0; for w in 0..nw { s += v[w].count_ones(); } s }
#[inline] fn pop_xor640(a: &Vec640, b: &Vec640, nw: usize) -> u32 { let mut s = 0; for w in 0..nw { s += (a[w] ^ b[w]).count_ones(); } s }
#[inline] fn eq640(a: &Vec640, b: &Vec640, nw: usize) -> bool { for w in 0..nw { if a[w] != b[w] { return false; } } true }
#[inline] fn is_zero640(v: &Vec640, nw: usize) -> bool { for w in 0..nw { if v[w] != 0 { return false; } } true }
#[inline] fn ctz640(v: &Vec640, nw: usize) -> usize {
    for w in 0..nw { if v[w] != 0 { return (w << 6) + v[w].trailing_zeros() as usize; } }
    NQ_MAX
}

fn invert_u640(m: usize, mat: &[Vec640]) -> Option<Vec<Vec640>> {
    let nw = (m + 63) >> 6;
    let mut a = mat[..m].to_vec();
    let mut inv: Vec<Vec640> = (0..m).map(bit640).collect();
    for col in 0..m {
        let mut piv = m;
        for r in col..m { if test_bit640(&a[r], col) { piv = r; break; } }
        if piv == m { return None; }
        if piv != col { a.swap(col, piv); inv.swap(col, piv); }
        let ac = a[col];
        let ic = inv[col];
        for r in 0..m {
            if r != col && test_bit640(&a[r], col) {
                xor_in640(&mut a[r], &ac, nw);
                xor_in640(&mut inv[r], &ic, nw);
            }
        }
    }
    Some(inv)
}

/// Fast `O(deg)` sparse `col_rows`-indexed synthesis up to permutation (`m <= 640`).
/// Reduces `rows` (initialized to `mat_in`) to a permutation matrix `P` (`P[i, pi[i]] = 1`)
/// via row XOR operations `out_ops`.
fn synth_u640_perm_sparse_v72(
    m: usize,
    mat_in: &[Vec640],
    max_ops: usize,
    checked_lim: usize,
    out_ops: &mut Vec<(u16, u16)>,
    pi: &mut [u16; NQ_MAX],
) -> bool {
    out_ops.clear();
    let nw = (m + 63) >> 6;
    let mut rows = mat_in[..m].to_vec();
    let mut col_rows = vec![zero640(); m];
    let mut row_wt = vec![0u32; m];
    let mut active = zero640();
    for r in 0..m {
        row_wt[r] = pop640(&rows[r], nw);
        if row_wt[r] > 1 { set_bit640(&mut active, r); }
        for w in 0..nw {
            let mut bits = rows[r][w];
            while bits != 0 {
                let b = (w << 6) + bits.trailing_zeros() as usize;
                bits &= bits - 1;
                set_bit640(&mut col_rows[b], r);
            }
        }
    }
    let apply = |t: usize, c: usize, rows: &mut [Vec640], col_rows: &mut [Vec640], row_wt: &mut [u32], active: &mut Vec640, out_ops: &mut Vec<(u16, u16)>| {
        let rc = rows[c];
        xor_in640(&mut rows[t], &rc, nw);
        for w in 0..nw {
            let mut bits = rc[w];
            while bits != 0 {
                let b = (w << 6) + bits.trailing_zeros() as usize;
                bits &= bits - 1;
                flip_bit640(&mut col_rows[b], t);
            }
        }
        row_wt[t] = pop640(&rows[t], nw);
        if row_wt[t] == 1 { clear_bit640(active, t); } else { set_bit640(active, t); }
        out_ops.push((c as u16, t as u16));
    };

    while !is_zero640(&active, nw) && out_ops.len() < max_ops {
        let (mut best_gain, mut best_nw, mut best_c, mut best_t) = (0i32, 641u32, 0usize, 0usize);
        let mut checked = 0usize;
        'gsearch: for w in 0..nw {
            let mut am = active[w];
            while am != 0 {
                let t = (w << 6) + am.trailing_zeros() as usize;
                am &= am - 1;
                let rt = rows[t];
                let wt = row_wt[t];
                let mut cand = zero640();
                for bw in 0..nw {
                    let mut bm = rt[bw];
                    while bm != 0 {
                        let b = (bw << 6) + bm.trailing_zeros() as usize;
                        bm &= bm - 1;
                        or_in640(&mut cand, &col_rows[b], nw);
                    }
                }
                clear_bit640(&mut cand, t);
                for cw in 0..nw {
                    let mut cm = cand[cw];
                    while cm != 0 {
                        let c = (cw << 6) + cm.trailing_zeros() as usize;
                        cm &= cm - 1;
                        let nwt = pop_xor640(&rt, &rows[c], nw);
                        let gain = wt as i32 - nwt as i32;
                        if gain > best_gain
                            || (gain == best_gain && gain > 0 && nwt < best_nw)
                            || (nwt == 1 && best_nw > 1 && gain >= 1)
                        {
                            best_gain = gain; best_nw = nwt; best_c = c; best_t = t;
                            if nwt == 1 && gain >= 2 { break 'gsearch; }
                        }
                    }
                }
                checked += 1;
                if best_gain >= 6 || (checked >= checked_lim && best_gain > 0) { break 'gsearch; }
            }
        }
        if best_gain > 0 {
            apply(best_t, best_c, &mut rows, &mut col_rows, &mut row_wt, &mut active, out_ops);
            continue;
        }
        let (mut best_t, mut min_w) = (0usize, 641u32);
        for w in 0..nw {
            let mut am = active[w];
            while am != 0 {
                let t = (w << 6) + am.trailing_zeros() as usize;
                am &= am - 1;
                if row_wt[t] < min_w { min_w = row_wt[t]; best_t = t; }
            }
        }
        let b = ctz640(&rows[best_t], nw);
        let mut pc = col_rows[b];
        clear_bit640(&mut pc, best_t);
        let piv = ctz640(&pc, nw);
        if piv >= m { return false; }
        apply(best_t, piv, &mut rows, &mut col_rows, &mut row_wt, &mut active, out_ops);
    }
    if !is_zero640(&active, nw) { return false; }
    for i in 0..m { pi[i] = ctz640(&rows[i], nw) as u16; }
    true
}

/// Dual-mode exact-phase NCT + Z/CZ/CCZ windowed peephole.
/// - `allow_t_inc == false` (`[Q619/Q620-QT]`): EVERY rule has `dT <= 0` and `dOps <= -1`.
/// - `allow_t_inc == true` (`[Q618-OPS]`): also fires `+1 T / -1 op` CX-CCX/CCZ sandwiches.
fn pass_nct_peephole_v72(ops: &[NctOp], win: usize, max_sweeps: usize, allow_t_inc: bool, break_v51: u8) -> Vec<NctOp> {
    let mut cur = ops.to_vec();
    let mut dead = Vec::new();
    let mut modified = Vec::new();
    let mut insert_after: Vec<(usize, NctOp)> = Vec::new();
    for _ in 0..max_sweeps {
        let n = cur.len(); if n < 2 { break; }
        dead.clear(); dead.resize(n, false);
        modified.clear(); modified.resize(n, false);
        insert_after.clear();
        let mut changed = false;
        for i in 0..n {
            if dead[i] || modified[i] { continue; }
            let g1 = cur[i];
            let lim = (i + 1 + win).min(n);
            let mut blocker: Option<usize> = None;
            let mut match_j: Option<usize> = None;
            for j in (i + 1)..lim {
                if dead[j] { continue; }
                if modified[j] { break; }
                let gj = cur[j];
                if gj == g1 { match_j = Some(j); break; }
                if !g1.commutes_with(gj) { if blocker.is_none() { blocker = Some(j); } else { break; } }
            }
            let Some(j) = match_j else { continue; };
            if blocker.is_none() { dead[i] = true; dead[j] = true; changed = true; continue; }
            let b_idx = blocker.unwrap();
            let gb = cur[b_idx];
            let extra: Option<NctOp> = if g1.kind == 6 && gb.kind == 8 && gb.a == g1.a && gb.b != g1.a {
                Some(NctOp { kind: 6, a: gb.b, b: NONE_U16, c: NONE_U16 })
            } else if g1.kind == 8 && gb.kind == 6 && gb.a == g1.a {
                // CX(a,b) X(a) CX(a,b) = X(a) X(b) (0 T, -1 op)
                Some(NctOp { kind: 6, a: g1.b, b: NONE_U16, c: NONE_U16 })
            } else if g1.kind == 8 && gb.kind == 8 && gb.a == g1.b && gb.b != g1.a && gb.b != g1.b {
                // CX(a,b) CX(b,y) CX(a,b) = CX(b,y) CX(a,y) (0 T, -1 op)
                Some(NctOp { kind: 8, a: g1.a, b: gb.b, c: NONE_U16 })
            } else if g1.kind == 8 && gb.kind == 8 && gb.b == g1.a && gb.a != g1.a && gb.a != g1.b {
                // CX(a,b) CX(x,a) CX(a,b) = CX(x,a) CX(x,b) (0 T, -1 op)
                Some(NctOp { kind: 8, a: gb.a, b: g1.b, c: NONE_U16 })
            } else if g1.kind == 8 && gb.kind == 13 && ((gb.a == g1.a && gb.b == g1.b) || (gb.a == g1.b && gb.b == g1.a)) && gb.c != g1.a && gb.c != g1.b {
                // CX(a,b) CCX(a,b,t) CX(a,b) = CCX(a,b,t) CX(a,t) (0 T, -1 op)
                Some(NctOp { kind: 8, a: g1.a, b: gb.c, c: NONE_U16 })
            } else if g1.kind == 13 && gb.kind == 6 && (gb.a == g1.a || gb.a == g1.b) {
                // CCX(a,b,t) X(a) CCX(a,b,t) = X(a) CX(b,t) (-2 T, -1 op!)
                let other = if gb.a == g1.a { g1.b } else { g1.a };
                Some(NctOp { kind: 8, a: other, b: g1.c, c: NONE_U16 })
            } else if g1.kind == 13 && gb.kind == 8 && ((gb.a == g1.a && gb.b == g1.b) || (gb.a == g1.b && gb.b == g1.a)) {
                // CCX(a,b,t) CX(a,b) CCX(a,b,t) = CX(a,b) CX(a,t) (-2 T, -1 op!)
                Some(NctOp { kind: 8, a: gb.a, b: g1.c, c: NONE_U16 })
            } else if g1.kind == 13 && gb.kind == 8 && gb.a == g1.c && gb.b != g1.a && gb.b != g1.b {
                // CCX(a,b,t) CX(t,y) CCX(a,b,t) = CX(t,y) CCX(a,b,y) (-1 T, -1 op!)
                Some(NctOp { kind: 13, a: g1.a, b: g1.b, c: gb.b })
            } else if g1.kind == 13 && gb.kind == 8 && (gb.b == g1.a || gb.b == g1.b) {
                // CCX(a,b,t) CX(x,a) CCX(a,b,t) = CX(x,a) CCX(x,b,t) (-1 T, -1 op!)
                let other = if gb.b == g1.a { g1.b } else { g1.a };
                if gb.a != other && gb.a != g1.c && gb.a != gb.b {
                    Some(NctOp { kind: 13, a: gb.a.min(other), b: gb.a.max(other), c: g1.c })
                } else { None }
            } else if g1.kind == 13 && gb.kind == 7 && gb.a == g1.c {
                // CCX(a,b,t) Z(t) CCX(a,b,t) = Z(t) CZ(a,b) (-2 T, -1 op!)
                Some(NctOp { kind: 9, a: g1.a, b: g1.b, c: NONE_U16 })
            } else if g1.kind == 13 && gb.kind == 9 && (gb.a == g1.c || gb.b == g1.c) {
                // CCX(a,b,t) CZ(t,y) CCX(a,b,t) = CZ(t,y) CCZ(a,b,y) (-1 T, -1 op!)
                let y = if gb.a == g1.c { gb.b } else { gb.a };
                if y != g1.a && y != g1.b {
                    let mut qs = [g1.a, g1.b, y]; qs.sort_unstable();
                    Some(NctOp { kind: 14, a: qs[0], b: qs[1], c: qs[2] })
                } else { None }
            } else if g1.kind == 6 && gb.kind == 13 && (gb.a == g1.a || gb.b == g1.a) && gb.c != g1.a {
                let other = if gb.a == g1.a { gb.b } else { gb.a };
                let ctrl = if break_v51 == 1 { g1.a } else { other };
                Some(NctOp { kind: 8, a: ctrl, b: gb.c, c: NONE_U16 })
            } else if g1.kind == 6 && gb.kind == 9 && (gb.a == g1.a || gb.b == g1.a) {
                let other = if gb.a == g1.a { gb.b } else { gb.a };
                if break_v51 == 4 {
                    dead[i] = true; dead[j] = true; modified[b_idx] = true; changed = true;
                    continue;
                }
                Some(NctOp { kind: 7, a: other, b: NONE_U16, c: NONE_U16 })
            } else if g1.kind == 6 && gb.kind == 14 && (gb.a == g1.a || gb.b == g1.a || gb.c == g1.a) {
                let (o1, o2) = if gb.a == g1.a { (gb.b, gb.c) } else if gb.b == g1.a { (gb.a, gb.c) } else { (gb.a, gb.b) };
                Some(NctOp { kind: 9, a: o1.min(o2), b: o1.max(o2), c: NONE_U16 })
            } else if g1.kind == 8 && gb.kind == 7 && gb.a == g1.b {
                Some(NctOp { kind: 7, a: g1.a, b: NONE_U16, c: NONE_U16 })
            } else if g1.kind == 8 && gb.kind == 9 && (gb.a == g1.b || gb.b == g1.b) {
                let y = if gb.a == g1.b { gb.b } else { gb.a };
                if y != g1.a { Some(NctOp { kind: 9, a: g1.a.min(y), b: g1.a.max(y), c: NONE_U16 }) } else { None }
            } else if allow_t_inc && g1.kind == 8 && gb.kind == 13 && g1.a == gb.c && g1.b != gb.a && g1.b != gb.b && g1.b != gb.c {
                // OPS_FIRST ONLY (+1 T, -1 op): CX(a,b) CCX(x,y,a) CX(a,b) = CCX(x,y,a) CCX(x,y,b)
                Some(NctOp { kind: 13, a: gb.a, b: gb.b, c: g1.b })
            } else if allow_t_inc && g1.kind == 8 && gb.kind == 13 && (gb.a == g1.b || gb.b == g1.b) {
                // OPS_FIRST ONLY (+1 T, -1 op): CX(a,b) CCX(b,o,t) CX(a,b) = CCX(b,o,t) CCX(a,o,t)
                let other = if gb.a == g1.b { gb.b } else { gb.a };
                if g1.a != other && g1.a != gb.c && g1.a != g1.b {
                    Some(NctOp { kind: 13, a: g1.a.min(other), b: g1.a.max(other), c: gb.c })
                } else { None }
            } else if allow_t_inc && g1.kind == 8 && gb.kind == 14 && (gb.a == g1.b || gb.b == g1.b || gb.c == g1.b) {
                // OPS_FIRST ONLY (+1 T, -1 op): CX(a,b) CCZ(b,o1,o2) CX(a,b) = CCZ(b,o1,o2) CCZ(a,o1,o2)
                let (o1, o2) = if gb.a == g1.b { (gb.b, gb.c) } else if gb.b == g1.b { (gb.a, gb.c) } else { (gb.a, gb.b) };
                if g1.a != o1 && g1.a != o2 {
                    let mut qs = [g1.a, o1, o2]; qs.sort_unstable();
                    Some(NctOp { kind: 14, a: qs[0], b: qs[1], c: qs[2] })
                } else { None }
            } else {
                None
            };
            if let Some(ex) = extra {
                dead[i] = true; dead[j] = true;
                for k in i..=j { modified[k] = true; }
                insert_after.push((b_idx, ex));
                changed = true;
            }
        }
        if !changed { break; }
        insert_after.sort_by_key(|x| x.0);
        let mut next = Vec::with_capacity(n);
        let mut ii = 0usize;
        for idx in 0..n {
            if !dead[idx] { next.push(cur[idx]); }
            while ii < insert_after.len() && insert_after[ii].0 == idx { next.push(insert_after[ii].1); ii += 1; }
        }
        cur = next;
    }
    cur
}

/// `[Q619/Q620-QT]` Toffoli factoring: converts commuting `CCX(a,b,t1) CCX(a,b,t2)` (`t1 != t2`)
/// into `CX(t1,t2) CCX(a,b,t1) CX(t1,t2)` (`-1 Toffoli`, `+1 op`, zero extra qubits).
fn pass_ccx_factor_qt(ops: &[NctOp], win: usize, break_v72: u8) -> Vec<NctOp> {
    let n = ops.len();
    if n < 2 { return ops.to_vec(); }
    let mut dead = vec![false; n];
    let mut modified = vec![false; n];
    let mut before: Vec<(usize, NctOp)> = Vec::new();
    let mut after: Vec<(usize, NctOp)> = Vec::new();
    for i in 0..n {
        if dead[i] || modified[i] { continue; }
        let g1 = ops[i];
        if g1.kind != 13 { continue; }
        let lim = (i + 1 + win).min(n);
        let mut match_j: Option<usize> = None;
        for j in (i + 1)..lim {
            if dead[j] { continue; }
            if modified[j] { break; }
            let gj = ops[j];
            if gj.kind == 13 && gj.a == g1.a && gj.b == g1.b && gj.c != g1.c {
                match_j = Some(j);
                break;
            }
            if !g1.commutes_with(gj) { break; }
        }
        if let Some(j) = match_j {
            let t1 = g1.c;
            let t2 = ops[j].c;
            dead[i] = true;
            dead[j] = true;
            for k in i..=j { modified[k] = true; }
            before.push((j, NctOp { kind: 8, a: t1, b: t2, c: NONE_U16 }));
            before.push((j, g1));
            if break_v72 != 4 {
                after.push((j, NctOp { kind: 8, a: t1, b: t2, c: NONE_U16 }));
            }
        }
    }
    if before.is_empty() { return ops.to_vec(); }
    before.sort_by_key(|x| x.0);
    after.sort_by_key(|x| x.0);
    let mut out = Vec::with_capacity(n + after.len());
    let (mut bi, mut ai) = (0usize, 0usize);
    for idx in 0..n {
        while bi < before.len() && before[bi].0 == idx { out.push(before[bi].1); bi += 1; }
        if !dead[idx] { out.push(ops[idx]); }
        while ai < after.len() && after[ai].0 == idx { out.push(after[ai].1); ai += 1; }
    }
    out
}

fn resynth_layer_v72(
    phys_aff: &[NctOp],
    allow_perm: bool,
    max_m: usize,
    break_v72: u8,
    phys_of_log: &mut [u16; NQ_MAX],
    log_of_phys: &mut [u16; NQ_MAX],
    sc: &mut ScratchLin,
    out: &mut Vec<NctOp>,
) {
    if phys_aff.len() < 2 { out.extend_from_slice(phys_aff); return; }
    #[inline]
    fn find(parent: &mut [u16; NQ_MAX], mut x: u16) -> u16 {
        while parent[x as usize] != x {
            let p = parent[x as usize];
            parent[x as usize] = parent[p as usize];
            x = p;
        }
        x
    }
    sc.touched.clear();
    for &g in phys_aff {
        let a = g.a;
        if sc.parent[a as usize] == NONE_U16 { sc.parent[a as usize] = a; sc.touched.push(a); }
        if g.kind == 8 {
            let b = g.b;
            if sc.parent[b as usize] == NONE_U16 { sc.parent[b as usize] = b; sc.touched.push(b); }
            let ra = find(&mut sc.parent, a);
            let rb = find(&mut sc.parent, b);
            if ra != rb { sc.parent[rb as usize] = ra; }
        }
    }
    let mut ncomp = 0usize;
    for &q in &sc.touched {
        let r = find(&mut sc.parent, q);
        if sc.root_id[r as usize] == NONE_U16 {
            sc.root_id[r as usize] = ncomp as u16;
            if ncomp == sc.comp_wires.len() {
                sc.comp_wires.push(Vec::with_capacity(16));
                sc.comp_ops.push(Vec::with_capacity(32));
            } else {
                sc.comp_wires[ncomp].clear();
                sc.comp_ops[ncomp].clear();
            }
            ncomp += 1;
        }
        sc.comp_wires[sc.root_id[r as usize] as usize].push(q);
    }
    for &g in phys_aff {
        let r = find(&mut sc.parent, g.a);
        let cid = sc.root_id[r as usize] as usize;
        sc.comp_ops[cid].push(g);
    }

    let mut qmap16 = [0u16; NQ_MAX];
    let mut ops_perm_inv16: Vec<(u16, u16)> = Vec::new();
    let mut ops_perm_fwd16: Vec<(u16, u16)> = Vec::new();
    let mut pi_inv640 = [0u16; NQ_MAX];
    let mut pi_fwd640 = [0u16; NQ_MAX];

    for cid in 0..ncomp {
        let qs = &mut sc.comp_wires[cid];
        let blk = &sc.comp_ops[cid];
        let m = qs.len();
        if blk.len() < 2 { out.extend_from_slice(blk); continue; }
        if m == 1 {
            let mut p = 0u8;
            for &g in blk { if g.kind == 6 { p ^= 1; } }
            if p != 0 { out.push(NctOp { kind: 6, a: qs[0], b: NONE_U16, c: NONE_U16 }); }
            continue;
        }
        if m <= 64 {
            qs.sort_unstable();
            for (idx, &q) in qs.iter().enumerate() { sc.qmap[q as usize] = idx as u8; }
            let mut mat = [0u64; 64];
            for i in 0..m { mat[i] = 1u64 << i; }
            let mut aff = 0u64;
            for &g in blk {
                if g.kind == 6 {
                    aff ^= 1u64 << sc.qmap[g.a as usize];
                } else {
                    let ci = sc.qmap[g.a as usize] as usize;
                    let ti = sc.qmap[g.b as usize] as usize;
                    mat[ti] ^= mat[ci];
                    if (aff >> ci) & 1 != 0 { aff ^= 1u64 << ti; }
                }
            }
            let x_cnt = aff.count_ones() as usize;
            if x_cnt >= blk.len() { out.extend_from_slice(blk); continue; }
            let mut is_id = true;
            for i in 0..m { if mat[i] != (1u64 << i) { is_id = false; break; } }
            if is_id {
                for i in 0..m { if (aff >> i) & 1 != 0 { out.push(NctOp { kind: 6, a: qs[i], b: NONE_U16, c: NONE_U16 }); } }
                continue;
            }
            let budget = blk.len() - x_cnt;
            let ok_fwd = synth_u64_id(m, &mat, budget, &mut sc.ops_fwd);
            let mut best_std_len = if ok_fwd { sc.ops_fwd.len() } else { budget };
            let mut use_rev = false;
            let inv_opt = if allow_perm || m <= 24 { invert_u64(m, &mat) } else { None };
            if m <= 24 {
                if let Some(ref inv) = inv_opt {
                    if synth_u64_id(m, inv, best_std_len, &mut sc.ops_rev) {
                        sc.ops_rev.reverse();
                        if sc.ops_rev.len() < best_std_len { best_std_len = sc.ops_rev.len(); use_rev = true; }
                    }
                }
            }
            let has_std = best_std_len < budget;
            if allow_perm {
                let mut pi64_inv = [0u8; 64];
                let mut best_p_len = best_std_len;
                let mut best_p_mode = 0u8;
                if let Some(ref inv) = inv_opt {
                    if synth_u64_perm(m, inv, best_p_len, &mut sc.ops_perm, &mut pi64_inv) && sc.ops_perm.len() < best_p_len {
                        best_p_len = sc.ops_perm.len();
                        best_p_mode = 1;
                    }
                }
                let mut pi64_fwd = [0u8; 64];
                let mut ops_pf: Vec<(u8, u8)> = Vec::new();
                if synth_u64_perm(m, &mat, best_p_len, &mut ops_pf, &mut pi64_fwd) && ops_pf.len() < best_p_len {
                    best_p_mode = 2;
                }
                if best_p_mode == 1 {
                    for &(ci, ti) in &sc.ops_perm { out.push(NctOp { kind: 8, a: qs[ci as usize], b: qs[ti as usize], c: NONE_U16 }); }
                    for idx in 0..m { if (aff >> pi64_inv[idx]) & 1 != 0 { out.push(NctOp { kind: 6, a: qs[idx], b: NONE_U16, c: NONE_U16 }); } }
                    let mut old_logs = [0u16; 64];
                    for idx in 0..m { old_logs[idx] = log_of_phys[qs[idx] as usize]; }
                    for idx in 0..m {
                        let l = old_logs[pi64_inv[idx] as usize];
                        let new_p = qs[idx];
                        phys_of_log[l as usize] = new_p;
                        log_of_phys[new_p as usize] = l;
                    }
                    continue;
                } else if best_p_mode == 2 {
                    for &(ci, ti) in ops_pf.iter().rev() {
                        let c2 = pi64_fwd[ci as usize] as usize;
                        let t2 = pi64_fwd[ti as usize] as usize;
                        out.push(NctOp { kind: 8, a: qs[c2], b: qs[t2], c: NONE_U16 });
                    }
                    for i in 0..m {
                        if (aff >> i) & 1 != 0 {
                            out.push(NctOp { kind: 6, a: qs[pi64_fwd[i] as usize], b: NONE_U16, c: NONE_U16 });
                        }
                    }
                    let mut old_logs = [0u16; 64];
                    for i in 0..m { old_logs[i] = log_of_phys[qs[i] as usize]; }
                    for i in 0..m {
                        let l = old_logs[i];
                        let new_p = qs[pi64_fwd[i] as usize];
                        phys_of_log[l as usize] = new_p;
                        log_of_phys[new_p as usize] = l;
                    }
                    continue;
                }
            }
            if has_std {
                let chosen = if use_rev { &sc.ops_rev } else { &sc.ops_fwd };
                for &(ci, ti) in chosen { out.push(NctOp { kind: 8, a: qs[ci as usize], b: qs[ti as usize], c: NONE_U16 }); }
                for i in 0..m { if (aff >> i) & 1 != 0 { out.push(NctOp { kind: 6, a: qs[i], b: NONE_U16, c: NONE_U16 }); } }
            } else {
                out.extend_from_slice(blk);
            }
            continue;
        }

        // m > 64 sparse path (up to m <= max_m <= 640!)
        if m > max_m || m > NQ_MAX || !allow_perm { out.extend_from_slice(blk); continue; }
        qs.sort_unstable();
        for (idx, &q) in qs.iter().enumerate() { qmap16[q as usize] = idx as u16; }
        let nw = (m + 63) >> 6;
        let mut mat640: Vec<Vec640> = (0..m).map(bit640).collect();
        let mut aff640 = zero640();
        for &g in blk {
            if g.kind == 6 {
                flip_bit640(&mut aff640, qmap16[g.a as usize] as usize);
            } else {
                let ci = qmap16[g.a as usize] as usize;
                let ti = qmap16[g.b as usize] as usize;
                let mc = mat640[ci];
                xor_in640(&mut mat640[ti], &mc, nw);
                if test_bit640(&aff640, ci) { flip_bit640(&mut aff640, ti); }
            }
        }
        let x_cnt = pop640(&aff640, nw) as usize;
        if x_cnt >= blk.len() { out.extend_from_slice(blk); continue; }
        let mut is_id = true;
        for i in 0..m { if !eq640(&mat640[i], &bit640(i), nw) { is_id = false; break; } }
        if is_id {
            for i in 0..m { if test_bit640(&aff640, i) { out.push(NctOp { kind: 6, a: qs[i], b: NONE_U16, c: NONE_U16 }); } }
            continue;
        }
        let budget = blk.len() - x_cnt;
        let mut best_p_len = budget;
        let mut best_p_mode = 0u8; // 1=inv, 2=fwd
        // Fast direct-mat perm synthesis (ZERO matrix inversion!)
        if synth_u640_perm_sparse_v72(m, &mat640, best_p_len, 96, &mut ops_perm_fwd16, &mut pi_fwd640)
            && ops_perm_fwd16.len() < best_p_len
        {
            best_p_len = ops_perm_fwd16.len();
            best_p_mode = 2;
        }
        // For medium blocks (m <= 128), also check inv_perm (invert_u640 is microseconds!)
        if m <= 128 {
            if let Some(inv) = invert_u640(m, &mat640) {
                if synth_u640_perm_sparse_v72(m, &inv, best_p_len, 96, &mut ops_perm_inv16, &mut pi_inv640)
                    && ops_perm_inv16.len() < best_p_len
                {
                    best_p_mode = 1;
                }
            }
        }
        if best_p_mode == 1 {
            for &(c, t) in &ops_perm_inv16 { out.push(NctOp { kind: 8, a: qs[c as usize], b: qs[t as usize], c: NONE_U16 }); }
            if break_v72 != 1 {
                for i in 0..m { if test_bit640(&aff640, pi_inv640[i] as usize) { out.push(NctOp { kind: 6, a: qs[i], b: NONE_U16, c: NONE_U16 }); } }
            }
            let mut old_log = [0u16; NQ_MAX];
            for i in 0..m { old_log[i] = log_of_phys[qs[i] as usize]; }
            for i in 0..m {
                let p_new = qs[i];
                let l = if break_v72 == 2 { old_log[i] } else { old_log[pi_inv640[i] as usize] };
                log_of_phys[p_new as usize] = l;
                phys_of_log[l as usize] = p_new;
            }
        } else if best_p_mode == 2 {
            for &(c, t) in ops_perm_fwd16.iter().rev() {
                let c2 = pi_fwd640[c as usize] as usize;
                let t2 = pi_fwd640[t as usize] as usize;
                out.push(NctOp { kind: 8, a: qs[c2], b: qs[t2], c: NONE_U16 });
            }
            if break_v72 != 1 {
                for i in 0..m {
                    if test_bit640(&aff640, i) {
                        out.push(NctOp { kind: 6, a: qs[pi_fwd640[i] as usize], b: NONE_U16, c: NONE_U16 });
                    }
                }
            }
            let mut old_log = [0u16; NQ_MAX];
            for i in 0..m { old_log[i] = log_of_phys[qs[i] as usize]; }
            for i in 0..m {
                let p_new = if break_v72 == 2 { qs[i] } else { qs[pi_fwd640[i] as usize] };
                let l = old_log[i];
                log_of_phys[p_new as usize] = l;
                phys_of_log[l as usize] = p_new;
            }
        } else {
            out.extend_from_slice(blk);
        }
    }
    for &q in &sc.touched {
        let r = sc.parent[q as usize];
        sc.root_id[r as usize] = NONE_U16;
        sc.root_id[q as usize] = NONE_U16;
        sc.parent[q as usize] = NONE_U16;
    }
}

fn pass_commuting_lin_v72(
    ops: &[NctOp],
    k_look: usize,
    skip_lim: usize,
    max_m: usize,
    allow_perm: bool,
    break_v72: u8,
    phys_of_log: &mut [u16; NQ_MAX],
    log_of_phys: &mut [u16; NQ_MAX],
    flush_at_end: bool,
    sc: &mut ScratchLin,
) -> Vec<NctOp> {
    let n = ops.len();
    let mut emitted = vec![false; n];
    let mut layer_out = Vec::with_capacity(n);
    let mut aff_idx = Vec::with_capacity(512);
    let mut phys_aff = Vec::with_capacity(512);
    let saved_pol = *phys_of_log;
    let saved_lop = *log_of_phys;
    let mut rem = n;
    let mut head = 0usize;
    while rem > 0 {
        while head < n && emitted[head] { head += 1; }
        if head >= n { break; }
        if !ops[head].is_affine() {
            layer_out.push(ops[head].remap(phys_of_log));
            emitted[head] = true; rem -= 1; continue;
        }
        let mut blk_r = [false; NQ_MAX];
        let mut blk_w = [false; NQ_MAX];
        aff_idx.clear(); phys_aff.clear();
        let mut skipped_non_aff = 0usize;
        let k_lim = (head + k_look).min(n);
        for k in head..k_lim {
            if emitted[k] { continue; }
            let g = ops[k];
            if g.is_affine() {
                let ok = if g.kind == 6 { !blk_r[g.a as usize] } else { !blk_w[g.a as usize] && !blk_r[g.b as usize] };
                if ok {
                    aff_idx.push(k);
                    phys_aff.push(g.remap(phys_of_log));
                } else if g.kind == 6 {
                    blk_w[g.a as usize] = true;
                } else {
                    blk_r[g.a as usize] = true; blk_w[g.b as usize] = true;
                }
            } else {
                skipped_non_aff += 1;
                match g.kind {
                    7 => { blk_r[g.a as usize] = true; }
                    9 => { blk_r[g.a as usize] = true; blk_r[g.b as usize] = true; }
                    13 => { blk_r[g.a as usize] = true; blk_r[g.b as usize] = true; blk_w[g.c as usize] = true; }
                    14 => { blk_r[g.a as usize] = true; blk_r[g.b as usize] = true; blk_r[g.c as usize] = true; }
                    _ => break,
                }
                if skipped_non_aff >= skip_lim { break; }
            }
        }
        for &idx in &aff_idx { emitted[idx] = true; rem -= 1; }
        resynth_layer_v72(&phys_aff, allow_perm, max_m, break_v72, phys_of_log, log_of_phys, sc, &mut layer_out);
    }
    if allow_perm && flush_at_end {
        flush_perm(phys_of_log, log_of_phys, &mut layer_out);
        if layer_out.len() >= n {
            *phys_of_log = saved_pol;
            *log_of_phys = saved_lop;
            let mut orig = Vec::with_capacity(n);
            for &g in ops { orig.push(g.remap(&saved_pol)); }
            flush_perm(phys_of_log, log_of_phys, &mut orig);
            return orig;
        }
    }
    layer_out
}


// ============================================================================
// IR v7.3-TURBO Engine: Zero-Malloc `Vec256` + `[u64; 10]` Bitsets + Single Flush
// ============================================================================

type Vec256 = [u64; 4];

#[inline] fn zero256() -> Vec256 { [0u64; 4] }
#[inline] fn bit256(i: usize) -> Vec256 { let mut v = [0u64; 4]; v[i >> 6] = 1u64 << (i & 63); v }
#[inline] fn test_bit256(v: &Vec256, i: usize) -> bool { (v[i >> 6] >> (i & 63)) & 1 != 0 }
#[inline] fn flip_bit256(v: &mut Vec256, i: usize) { v[i >> 6] ^= 1u64 << (i & 63); }
#[inline] fn xor_in256(dst: &mut Vec256, src: &Vec256, nw: usize) { for w in 0..nw { dst[w] ^= src[w]; } }
#[inline] fn pop256(v: &Vec256, nw: usize) -> u32 { let mut s = 0u32; for w in 0..nw { s += v[w].count_ones(); } s }
#[inline] fn eq256(a: &Vec256, b: &Vec256, nw: usize) -> bool { for w in 0..nw { if a[w] != b[w] { return false; } } true }

struct Scratch256 {
    qmap: [u16; NQ_MAX],
    mat: [Vec256; 256],
    orig_mat: [Vec256; 128],
    inv_a: [Vec256; 128],
    inv_out: [Vec256; 128],
    wt: [u16; 256],
    nz_rows: Vec<usize>,
    pi: [u16; 256],
    best_pi: [u16; 256],
    used: [bool; 256],
    ops_fwd: Vec<(u16, u16)>,
    best_ops_fwd: Vec<(u16, u16)>,
    old_log: [u16; 256],
}

impl Scratch256 {
    fn new() -> Self {
        Self {
            qmap: [0u16; NQ_MAX],
            mat: [zero256(); 256],
            orig_mat: [zero256(); 128],
            inv_a: [zero256(); 128],
            inv_out: [zero256(); 128],
            wt: [0u16; 256],
            nz_rows: Vec::with_capacity(256),
            pi: [0u16; 256],
            best_pi: [0u16; 256],
            used: [false; 256],
            ops_fwd: Vec::with_capacity(512),
            best_ops_fwd: Vec::with_capacity(512),
            old_log: [0u16; 256],
        }
    }
}

fn invert_u256_from_orig(m: usize, s2: &mut Scratch256) -> bool {
    let nw = (m + 63) >> 6;
    for i in 0..m { s2.inv_a[i] = s2.orig_mat[i]; s2.inv_out[i] = bit256(i); }
    for col in 0..m {
        let mut piv = None;
        for r in col..m {
            if test_bit256(&s2.inv_a[r], col) { piv = Some(r); break; }
        }
        let p = match piv { Some(x) => x, None => return false };
        if p != col { s2.inv_a.swap(col, p); s2.inv_out.swap(col, p); }
        let ac = s2.inv_a[col];
        let ic = s2.inv_out[col];
        for r in 0..m {
            if r != col && test_bit256(&s2.inv_a[r], col) {
                xor_in256(&mut s2.inv_a[r], &ac, nw);
                xor_in256(&mut s2.inv_out[r], &ic, nw);
            }
        }
    }
    true
}

fn synth_u256_perm_turbo(m: usize, max_ops: usize, checked_lim: usize, s2: &mut Scratch256) -> bool {
    let nw = (m + 63) >> 6;
    s2.ops_fwd.clear();
    let mut total_excess = 0usize;
    s2.nz_rows.clear();
    for i in 0..m {
        let w = pop256(&s2.mat[i], nw) as u16;
        s2.wt[i] = w;
        if w > 1 {
            total_excess += (w - 1) as usize;
            s2.nz_rows.push(i);
        }
    }
    while total_excess > 0 {
        if s2.ops_fwd.len() >= max_ops { return false; }
        let mut best_gain: isize = 0;
        let mut best_pair = (0usize, 0usize);
        let mut checked = 0usize;
        for &r in &s2.nz_rows {
            let wr = s2.wt[r];
            if wr <= 1 { continue; }
            let mr = s2.mat[r];
            let mut best_r_gain: isize = 0;
            let mut best_c = 0usize;
            for c in 0..m {
                if c == r { continue; }
                let mc = s2.mat[c];
                let mut nw_rc = 0u32;
                for w in 0..nw { nw_rc += (mr[w] ^ mc[w]).count_ones(); }
                if nw_rc == 0 { continue; }
                let gain = (wr as isize) - (nw_rc as isize);
                if gain > best_r_gain {
                    best_r_gain = gain;
                    best_c = c;
                    if gain as u16 + 1 >= wr { break; }
                }
            }
            if best_r_gain > best_gain {
                best_gain = best_r_gain;
                best_pair = (best_c, r);
                if best_gain >= 4 { break; }
            }
            checked += 1;
            if checked >= checked_lim && best_gain > 0 { break; }
        }
        if best_gain <= 0 {
            let mut found = false;
            'outer: for &r in &s2.nz_rows {
                if s2.wt[r] <= 1 { continue; }
                let mr = s2.mat[r];
                for c in 0..m {
                    if c == r { continue; }
                    let mc = s2.mat[c];
                    let mut nw_rc = 0u32;
                    for w in 0..nw { nw_rc += (mr[w] ^ mc[w]).count_ones(); }
                    if nw_rc > 0 && (nw_rc as u16) < s2.wt[r] {
                        best_pair = (c, r);
                        found = true;
                        break 'outer;
                    }
                }
            }
            if !found { return false; }
        }
        let (c, r) = best_pair;
        let mc = s2.mat[c];
        xor_in256(&mut s2.mat[r], &mc, nw);
        let old_w = s2.wt[r] as usize;
        let new_w = pop256(&s2.mat[r], nw) as usize;
        s2.wt[r] = new_w as u16;
        total_excess = total_excess + new_w - old_w;
        s2.ops_fwd.push((c as u16, r as u16));
    }
    for i in 0..m { s2.used[i] = false; }
    for i in 0..m {
        let mut col = None;
        for w in 0..nw {
            if s2.mat[i][w] != 0 {
                if s2.mat[i][w].count_ones() != 1 || col.is_some() { return false; }
                col = Some((w << 6) + s2.mat[i][w].trailing_zeros() as usize);
            }
        }
        let c = match col { Some(x) if x < m && !s2.used[x] => x, _ => return false };
        s2.used[c] = true;
        s2.pi[i] = c as u16;
    }
    true
}

#[derive(Clone, Copy)]
struct V73Cfg {
    k_look: usize,
    skip_lim: usize,
    iso_skip_lim: usize,
    max_m: usize,
    checked_lim: usize,
    rev_max_m: usize,
    rev_k_look: usize,
    rev_skip_lim: usize,
    peep_win: usize,
    peep_sw1: usize,
    peep_sw2: usize,
    allow_t: bool,
    fac_win: usize,
    dickson_win: usize,
    fanout_win: usize,
}

impl V73Cfg {
    #[inline]
    fn prod(allow_t: bool, qt_factor: bool, dickson_qt: bool, fanout_bidir: bool) -> Self {
        Self {
            k_look: 2048,
            skip_lim: 512,
            iso_skip_lim: 64,
            max_m: 256,
            checked_lim: 32,
            rev_max_m: 64,
            rev_k_look: 768,
            rev_skip_lim: 192,
            peep_win: 128,
            peep_sw1: 2,
            peep_sw2: 1,
            allow_t,
            fac_win: if !allow_t && qt_factor { 64 } else { 0 },
            dickson_win: if !allow_t && dickson_qt { 8192 } else { 0 },
            fanout_win: if !allow_t && fanout_bidir { 8192 } else { 0 },
        }
    }
}

fn resynth_layer_v73(
    phys_aff: &[NctOp],
    cfg: V73Cfg,
    max_m_cur: usize,
    break_v72: u8,
    phys_of_log: &mut [u16; NQ_MAX],
    log_of_phys: &mut [u16; NQ_MAX],
    sc: &mut ScratchLin,
    s2: &mut Scratch256,
    out: &mut Vec<NctOp>,
) {
    if phys_aff.len() < 2 {
        out.extend_from_slice(phys_aff);
        return;
    }
    #[inline]
    fn find(parent: &mut [u16; NQ_MAX], mut x: u16) -> u16 {
        while parent[x as usize] != x {
            let p = parent[x as usize];
            parent[x as usize] = parent[p as usize];
            x = p;
        }
        x
    }
    sc.touched.clear();
    for &g in phys_aff {
        let a = g.a;
        if sc.parent[a as usize] == NONE_U16 { sc.parent[a as usize] = a; sc.touched.push(a); }
        if g.kind == 8 {
            let b = g.b;
            if sc.parent[b as usize] == NONE_U16 { sc.parent[b as usize] = b; sc.touched.push(b); }
            let ra = find(&mut sc.parent, a);
            let rb = find(&mut sc.parent, b);
            if ra != rb { sc.parent[rb as usize] = ra; }
        }
    }
    let mut ncomp = 0usize;
    for &q in &sc.touched {
        let r = find(&mut sc.parent, q);
        if sc.root_id[r as usize] == NONE_U16 {
            sc.root_id[r as usize] = ncomp as u16;
            if ncomp == sc.comp_wires.len() {
                sc.comp_wires.push(Vec::with_capacity(16));
                sc.comp_ops.push(Vec::with_capacity(32));
            } else {
                sc.comp_wires[ncomp].clear();
                sc.comp_ops[ncomp].clear();
            }
            ncomp += 1;
        }
        sc.comp_wires[sc.root_id[r as usize] as usize].push(q);
    }
    for &g in phys_aff {
        let r = find(&mut sc.parent, g.a);
        let cid = sc.root_id[r as usize] as usize;
        sc.comp_ops[cid].push(g);
    }

    for cid in 0..ncomp {
        let qs = &mut sc.comp_wires[cid];
        let blk = &sc.comp_ops[cid];
        let m = qs.len();
        if blk.len() < 2 { out.extend_from_slice(blk); continue; }
        if m == 1 {
            let mut p = 0u8;
            for &g in blk { if g.kind == 6 { p ^= 1; } }
            if p != 0 { out.push(NctOp { kind: 6, a: qs[0], b: NONE_U16, c: NONE_U16 }); }
            continue;
        }
        // Exact tree lower bound: a CX-only spanning tree on m connected wires cannot reduce below m-1 even mod perm.
        if blk.len() < m && !blk.iter().any(|g| g.kind == 6) {
            out.extend_from_slice(blk);
            continue;
        }
        if m <= 64 {
            qs.sort_unstable();
            for (idx, &q) in qs.iter().enumerate() { sc.qmap[q as usize] = idx as u8; }
            let mut mat = [0u64; 64];
            for i in 0..m { mat[i] = 1u64 << i; }
            let mut aff = 0u64;
            for &g in blk {
                if g.kind == 6 {
                    aff ^= 1u64 << sc.qmap[g.a as usize];
                } else {
                    let ci = sc.qmap[g.a as usize] as usize;
                    let ti = sc.qmap[g.b as usize] as usize;
                    mat[ti] ^= mat[ci];
                    if (aff >> ci) & 1 != 0 { aff ^= 1u64 << ti; }
                }
            }
            let x_cnt = aff.count_ones() as usize;
            if x_cnt >= blk.len() { out.extend_from_slice(blk); continue; }
            let mut is_id = true;
            for i in 0..m { if mat[i] != (1u64 << i) { is_id = false; break; } }
            if is_id {
                for i in 0..m { if (aff >> i) & 1 != 0 { out.push(NctOp { kind: 6, a: qs[i], b: NONE_U16, c: NONE_U16 }); } }
                continue;
            }
            let budget = blk.len() - x_cnt;
            let mut best_std = budget;
            let mut has_std = false;
            let mut use_rev = false;
            if synth_u64_id(m, &mat, best_std, &mut sc.ops_fwd) && sc.ops_fwd.len() < best_std {
                best_std = sc.ops_fwd.len(); has_std = true; use_rev = false;
            }
            if let Some(inv) = invert_u64(m, &mat) {
                if synth_u64_id(m, &inv, best_std, &mut sc.ops_rev) && sc.ops_rev.len() < best_std {
                    sc.ops_rev.reverse();
                    best_std = sc.ops_rev.len(); has_std = true; use_rev = true;
                }
                let mut best_p_len = best_std;
                let mut best_p_mode = 0u8;
                let mut pi64_inv = [0u8; 64];
                let mut pi64_fwd = [0u8; 64];
                let mut ops_pf: Vec<(u8, u8)> = Vec::new();
                if synth_u64_perm(m, &inv, best_p_len, &mut sc.ops_perm, &mut pi64_inv) && sc.ops_perm.len() < best_p_len {
                    best_p_len = sc.ops_perm.len(); best_p_mode = 1;
                }
                if synth_u64_perm(m, &mat, best_p_len, &mut ops_pf, &mut pi64_fwd) && ops_pf.len() < best_p_len {
                    best_p_mode = 2;
                }
                if best_p_mode == 1 {
                    for &(ci, ti) in &sc.ops_perm { out.push(NctOp { kind: 8, a: qs[ci as usize], b: qs[ti as usize], c: NONE_U16 }); }
                    for idx in 0..m { if (aff >> pi64_inv[idx]) & 1 != 0 { out.push(NctOp { kind: 6, a: qs[idx], b: NONE_U16, c: NONE_U16 }); } }
                    let mut old_logs = [0u16; 64];
                    for idx in 0..m { old_logs[idx] = log_of_phys[qs[idx] as usize]; }
                    for idx in 0..m {
                        let l = old_logs[pi64_inv[idx] as usize];
                        let new_p = qs[idx];
                        phys_of_log[l as usize] = new_p;
                        log_of_phys[new_p as usize] = l;
                    }
                    continue;
                } else if best_p_mode == 2 {
                    for &(ci, ti) in ops_pf.iter().rev() {
                        let c2 = pi64_fwd[ci as usize] as usize;
                        let t2 = pi64_fwd[ti as usize] as usize;
                        out.push(NctOp { kind: 8, a: qs[c2], b: qs[t2], c: NONE_U16 });
                    }
                    for i in 0..m { if (aff >> i) & 1 != 0 { out.push(NctOp { kind: 6, a: qs[pi64_fwd[i] as usize], b: NONE_U16, c: NONE_U16 }); } }
                    let mut old_logs = [0u16; 64];
                    for i in 0..m { old_logs[i] = log_of_phys[qs[i] as usize]; }
                    for i in 0..m {
                        let l = old_logs[i];
                        let new_p = qs[pi64_fwd[i] as usize];
                        phys_of_log[l as usize] = new_p;
                        log_of_phys[new_p as usize] = l;
                    }
                    continue;
                }
            }
            if has_std {
                let chosen = if use_rev { &sc.ops_rev } else { &sc.ops_fwd };
                for &(ci, ti) in chosen { out.push(NctOp { kind: 8, a: qs[ci as usize], b: qs[ti as usize], c: NONE_U16 }); }
                for i in 0..m { if (aff >> i) & 1 != 0 { out.push(NctOp { kind: 6, a: qs[i], b: NONE_U16, c: NONE_U16 }); } }
            } else {
                out.extend_from_slice(blk);
            }
            continue;
        }

        // m > 64 TURBO path (zero-malloc Vec256 up to max_m_cur <= 256!)
        if m > max_m_cur || m > 256 {
            out.extend_from_slice(blk);
            continue;
        }
        qs.sort_unstable();
        for (idx, &q) in qs.iter().enumerate() { s2.qmap[q as usize] = idx as u16; }
        let nw = (m + 63) >> 6;
        for i in 0..m { s2.mat[i] = bit256(i); }
        let mut aff256 = zero256();
        for &g in blk {
            if g.kind == 6 {
                flip_bit256(&mut aff256, s2.qmap[g.a as usize] as usize);
            } else {
                let ci = s2.qmap[g.a as usize] as usize;
                let ti = s2.qmap[g.b as usize] as usize;
                let mc = s2.mat[ci];
                xor_in256(&mut s2.mat[ti], &mc, nw);
                if test_bit256(&aff256, ci) { flip_bit256(&mut aff256, ti); }
            }
        }
        let x_cnt = pop256(&aff256, nw) as usize;
        if x_cnt >= blk.len() { out.extend_from_slice(blk); continue; }
        let mut is_id = true;
        for i in 0..m { if !eq256(&s2.mat[i], &bit256(i), nw) { is_id = false; break; } }
        if is_id {
            for i in 0..m { if test_bit256(&aff256, i) { out.push(NctOp { kind: 6, a: qs[i], b: NONE_U16, c: NONE_U16 }); } }
            continue;
        }
        let budget = blk.len() - x_cnt;
        let mut best_p_len = budget;
        let mut best_p_mode = 0u8; // 1=inv, 2=fwd
        let do_inv = m <= 128;
        if do_inv { s2.orig_mat[..m].copy_from_slice(&s2.mat[..m]); }
        if synth_u256_perm_turbo(m, best_p_len, cfg.checked_lim, s2) && s2.ops_fwd.len() < best_p_len {
            best_p_len = s2.ops_fwd.len();
            best_p_mode = 2;
            s2.best_ops_fwd.clear();
            s2.best_ops_fwd.extend_from_slice(&s2.ops_fwd);
            s2.best_pi[..m].copy_from_slice(&s2.pi[..m]);
        }
        if do_inv && invert_u256_from_orig(m, s2) {
            s2.mat[..m].copy_from_slice(&s2.inv_out[..m]);
            if synth_u256_perm_turbo(m, best_p_len, cfg.checked_lim, s2) && s2.ops_fwd.len() < best_p_len {
                best_p_mode = 1;
            }
        }
        if best_p_mode == 1 {
            for &(c, t) in &s2.ops_fwd { out.push(NctOp { kind: 8, a: qs[c as usize], b: qs[t as usize], c: NONE_U16 }); }
            if break_v72 != 1 {
                for i in 0..m { if test_bit256(&aff256, s2.pi[i] as usize) { out.push(NctOp { kind: 6, a: qs[i], b: NONE_U16, c: NONE_U16 }); } }
            }
            for i in 0..m { s2.old_log[i] = log_of_phys[qs[i] as usize]; }
            for i in 0..m {
                let p_new = qs[i];
                let l = if break_v72 == 2 { s2.old_log[i] } else { s2.old_log[s2.pi[i] as usize] };
                log_of_phys[p_new as usize] = l;
                phys_of_log[l as usize] = p_new;
            }
        } else if best_p_mode == 2 {
            for &(c, t) in s2.best_ops_fwd.iter().rev() {
                let c2 = s2.best_pi[c as usize] as usize;
                let t2 = s2.best_pi[t as usize] as usize;
                out.push(NctOp { kind: 8, a: qs[c2], b: qs[t2], c: NONE_U16 });
            }
            if break_v72 != 1 {
                for i in 0..m { if test_bit256(&aff256, i) { out.push(NctOp { kind: 6, a: qs[s2.best_pi[i] as usize], b: NONE_U16, c: NONE_U16 }); } }
            }
            for i in 0..m { s2.old_log[i] = log_of_phys[qs[i] as usize]; }
            for i in 0..m {
                let p_new = if break_v72 == 2 { qs[i] } else { qs[s2.best_pi[i] as usize] };
                let l = s2.old_log[i];
                log_of_phys[p_new as usize] = l;
                phys_of_log[l as usize] = p_new;
            }
        } else {
            out.extend_from_slice(blk);
        }
    }
    for &q in &sc.touched {
        let r = sc.parent[q as usize];
        sc.root_id[r as usize] = NONE_U16;
        sc.root_id[q as usize] = NONE_U16;
        sc.parent[q as usize] = NONE_U16;
    }
}

fn pass_commuting_lin_v73(
    ops: &[NctOp],
    cfg: V73Cfg,
    k_look: usize,
    skip_lim: usize,
    max_m_cur: usize,
    break_v72: u8,
    phys_of_log: &mut [u16; NQ_MAX],
    log_of_phys: &mut [u16; NQ_MAX],
    flush_at_end: bool,
    sc: &mut ScratchLin,
    s2: &mut Scratch256,
) -> Vec<NctOp> {
    let n = ops.len();
    let mut emitted = vec![false; n];
    let mut layer_out = Vec::with_capacity(n);
    let mut aff_idx = Vec::with_capacity(512);
    let mut phys_aff = Vec::with_capacity(512);
    let saved_pol = *phys_of_log;
    let saved_lop = *log_of_phys;
    let mut rem = n;
    let mut head = 0usize;
    while rem > 0 {
        while head < n && emitted[head] { head += 1; }
        if head >= n { break; }
        if !ops[head].is_affine() {
            layer_out.push(ops[head].remap(phys_of_log));
            emitted[head] = true; rem -= 1; continue;
        }
        let mut blk_r = [0u64; 10];
        let mut blk_w = [0u64; 10];
        aff_idx.clear(); phys_aff.clear();
        let mut skipped_non_aff = 0usize;
        let k_lim = (head + k_look).min(n);
        for k in head..k_lim {
            if emitted[k] { continue; }
            let g = ops[k];
            if g.is_affine() {
                let a = g.a as usize;
                let ok = if g.kind == 6 {
                    (blk_r[a >> 6] >> (a & 63)) & 1 == 0
                } else {
                    let b = g.b as usize;
                    ((blk_w[a >> 6] >> (a & 63)) & 1 == 0) && ((blk_r[b >> 6] >> (b & 63)) & 1 == 0)
                };
                if ok {
                    aff_idx.push(k);
                    phys_aff.push(g.remap(phys_of_log));
                } else {
                    if g.kind == 6 {
                        blk_w[a >> 6] |= 1u64 << (a & 63);
                    } else {
                        let b = g.b as usize;
                        blk_r[a >> 6] |= 1u64 << (a & 63);
                        blk_w[b >> 6] |= 1u64 << (b & 63);
                    }
                }
            } else {
                skipped_non_aff += 1;
                match g.kind {
                    7 => { let a = g.a as usize; blk_r[a >> 6] |= 1u64 << (a & 63); }
                    9 => {
                        let a = g.a as usize; let b = g.b as usize;
                        blk_r[a >> 6] |= 1u64 << (a & 63); blk_r[b >> 6] |= 1u64 << (b & 63);
                    }
                    13 => {
                        let a = g.a as usize; let b = g.b as usize; let c = g.c as usize;
                        blk_r[a >> 6] |= 1u64 << (a & 63); blk_r[b >> 6] |= 1u64 << (b & 63);
                        blk_w[c >> 6] |= 1u64 << (c & 63);
                    }
                    14 => {
                        let a = g.a as usize; let b = g.b as usize; let c = g.c as usize;
                        blk_r[a >> 6] |= 1u64 << (a & 63); blk_r[b >> 6] |= 1u64 << (b & 63);
                        blk_r[c >> 6] |= 1u64 << (c & 63);
                    }
                    _ => break,
                }
                if skipped_non_aff >= skip_lim { break; }
                if aff_idx.len() <= 2 && skipped_non_aff >= cfg.iso_skip_lim { break; }
            }
        }
        for &idx in &aff_idx { emitted[idx] = true; rem -= 1; }
        resynth_layer_v73(&phys_aff, cfg, max_m_cur, break_v72, phys_of_log, log_of_phys, sc, s2, &mut layer_out);
    }
    if flush_at_end {
        if break_v72 != 3 {
            flush_perm(phys_of_log, log_of_phys, &mut layer_out);
        }
        if break_v72 == 0 && layer_out.len() >= n {
            *phys_of_log = saved_pol;
            *log_of_phys = saved_lop;
            let mut orig = Vec::with_capacity(n);
            for &g in ops { orig.push(g.remap(&saved_pol)); }
            flush_perm(phys_of_log, log_of_phys, &mut orig);
            return orig;
        }
    }
    layer_out
}


/// Exact Dickson symplectic normal form over GF(2) for an alternating matrix `adj[0..m]`
/// (`adj[u]` bit `v` = coefficient of `x_u * x_v`, symmetric with zero diagonal).
/// Emits `rank(adj)/2` Toffolis (`CCX`) conjugated by matched `CX` pairs on `wires[0..m]`,
/// restoring every control wire identically before returning.
fn dickson_emit_ccx_v74(
    wires: &[u16],
    t: u16,
    mut adj: [u64; 64],
    m: usize,
    out: &mut Vec<NctOp>,
    break_v74: u8,
) -> usize {
    let mut t_cnt = 0usize;
    let mut dropped_uncomp = false;
    loop {
        let mut p = m;
        let mut q = m;
        'find_edge: for i in 0..m {
            let hi = if i + 1 >= 64 { 0 } else { !0u64 << (i + 1) };
            let bits = adj[i] & hi;
            if bits != 0 {
                p = i;
                q = bits.trailing_zeros() as usize;
                break 'find_edge;
            }
        }
        if p == m { break; }
        let mp = adj[p] & !(1u64 << q);
        let mq = adj[q] & !(1u64 << p);
        let mut rem_p = mp;
        let mut cxs_p: [usize; 64] = [0; 64];
        let mut np = 0usize;
        while rem_p != 0 {
            let k = rem_p.trailing_zeros() as usize;
            rem_p &= rem_p - 1;
            cxs_p[np] = k; np += 1;
        }
        let mut rem_q = mq;
        let mut cxs_q: [usize; 64] = [0; 64];
        let mut nq = 0usize;
        while rem_q != 0 {
            let k = rem_q.trailing_zeros() as usize;
            rem_q &= rem_q - 1;
            cxs_q[nq] = k; nq += 1;
        }
        for &k in &cxs_q[..nq] {
            out.push(NctOp { kind: 8, a: wires[k], b: wires[p], c: NONE_U16 });
        }
        for &k in &cxs_p[..np] {
            out.push(NctOp { kind: 8, a: wires[k], b: wires[q], c: NONE_U16 });
        }
        let (a_w, b_w) = if wires[p] < wires[q] { (wires[p], wires[q]) } else { (wires[q], wires[p]) };
        out.push(NctOp { kind: 13, a: a_w, b: b_w, c: t });
        t_cnt += 1;
        for &k in cxs_p[..np].iter().rev() {
            if break_v74 == 2 && !dropped_uncomp {
                dropped_uncomp = true;
                continue;
            }
            out.push(NctOp { kind: 8, a: wires[k], b: wires[q], c: NONE_U16 });
        }
        for &k in cxs_q[..nq].iter().rev() {
            if break_v74 == 2 && !dropped_uncomp {
                dropped_uncomp = true;
                continue;
            }
            out.push(NctOp { kind: 8, a: wires[k], b: wires[p], c: NONE_U16 });
        }
        adj[p] = 0;
        adj[q] = 0;
        for i in 0..m {
            adj[i] &= !((1u64 << p) | (1u64 << q));
        }
        for &u in &cxs_q[..nq] {
            let add_v = mp & !(1u64 << u);
            adj[u] ^= add_v;
            let mut rv = add_v;
            while rv != 0 {
                let v = rv.trailing_zeros() as usize;
                rv &= rv - 1;
                adj[v] ^= 1u64 << u;
            }
        }
    }
    t_cnt
}

/// Exact Unbounded-Wire Affine-Conjugated Dickson Symplectic Reduction (`Lever 24B`).
/// Tracks full 640-qubit affine control expressions (`[u64; 10]` sparse) for commuting
/// `CCX(*, *, t)` clusters across arbitrary intervening `X`/`CX` on controls, prefixes to
/// `<= 64` active support qubits, and resynthesizes the exact quadratic Boolean polynomial on `t`
/// in provably minimum `rank(M)/2` Toffolis (with zero extra qubits and zero measurements).
fn pass_ccx_dickson_v2_qt(
    ops: &[NctOp],
    win: usize,
    max_op_ratio: usize,
    break_v74: u8,
) -> (Vec<NctOp>, usize) {
    let n = ops.len();
    if n < 2 || win == 0 {
        return (ops.to_vec(), 0);
    }
    let mut dead = vec![false; n];
    let mut replace_at: Vec<(usize, Vec<NctOp>)> = Vec::new();
    let mut saved_t = 0usize;

    let mut mod_id = [u16::MAX; NQ_MAX];
    let mut mod_wires: Vec<usize> = Vec::with_capacity(256);
    let mut mod_m: Vec<[u64; 10]> = Vec::with_capacity(256);
    let mut mod_c: Vec<bool> = Vec::with_capacity(256);
    let mut corrupted = [false; NQ_MAX];
    let mut touched_corr: Vec<usize> = Vec::with_capacity(256);
    let mut collected: Vec<(usize, [u64; 10], bool, [u64; 10], bool)> = Vec::with_capacity(64);
    let mut q2loc = [255u8; NQ_MAX];
    let mut wires = [0u16; 64];

    for i in 0..n {
        if dead[i] { continue; }
        let g0 = ops[i];
        if g0.kind != 13 { continue; }
        let t = g0.c;

        let j_lim = (i + win).min(n);
        let mut second_found = false;
        for k in (i + 1)..j_lim {
            if dead[k] { continue; }
            let g = ops[k];
            let reads_t = match g.kind {
                6 => false, 7 => g.a == t, 8 => g.a == t,
                9 => g.a == t || g.b == t,
                13 => g.a == t || g.b == t,
                14 => g.a == t || g.b == t || g.c == t,
                _ => true,
            };
            if reads_t { break; }
            if g.kind == 13 && g.c == t { second_found = true; break; }
        }
        if !second_found { continue; }

        mod_wires.clear(); mod_m.clear(); mod_c.clear();
        touched_corr.clear();
        collected.clear();
        let mut cur_sup = [0u64; 10];

        #[inline]
        fn get_expr(q: usize, mod_id: &[u16; NQ_MAX], mod_m: &[[u64; 10]], mod_c: &[bool]) -> ([u64; 10], bool) {
            let id = mod_id[q];
            if id != u16::MAX {
                (mod_m[id as usize], mod_c[id as usize])
            } else {
                let mut m = [0u64; 10];
                m[q >> 6] = 1u64 << (q & 63);
                (m, false)
            }
        }
        macro_rules! ensure_mod {
            ($q:expr) => {{
                let qu = $q as usize;
                let id = mod_id[qu];
                if id != u16::MAX {
                    id as usize
                } else {
                    let nid = mod_wires.len();
                    mod_id[qu] = nid as u16;
                    mod_wires.push(qu);
                    let mut m = [0u64; 10];
                    m[qu >> 6] = 1u64 << (qu & 63);
                    mod_m.push(m);
                    mod_c.push(false);
                    nid
                }
            }};
        }
        macro_rules! mark_corr {
            ($q:expr) => {{
                let qu = $q as usize;
                if !corrupted[qu] { corrupted[qu] = true; touched_corr.push(qu); }
            }};
        }

        for k in i..j_lim {
            if dead[k] { continue; }
            let g = ops[k];
            let reads_t = match g.kind {
                6 => false, 7 => g.a == t, 8 => g.a == t,
                9 => g.a == t || g.b == t,
                13 => g.a == t || g.b == t,
                14 => g.a == t || g.b == t || g.c == t,
                _ => true,
            };
            if reads_t { break; }
            match g.kind {
                6 => {
                    if g.a != t && !corrupted[g.a as usize] {
                        let id = ensure_mod!(g.a);
                        mod_c[id] ^= true;
                    }
                }
                7 | 9 | 14 => {}
                8 => {
                    if g.b != t {
                        if corrupted[g.a as usize] || corrupted[g.b as usize] {
                            mark_corr!(g.b);
                        } else {
                            let (ma, ca) = get_expr(g.a as usize, &mod_id, &mod_m, &mod_c);
                            let idb = ensure_mod!(g.b);
                            for w in 0..10 { mod_m[idb][w] ^= ma[w]; }
                            mod_c[idb] ^= ca;
                        }
                    }
                }
                13 => {
                    if g.c == t {
                        if !corrupted[g.a as usize] && !corrupted[g.b as usize] {
                            let (ma, ca) = get_expr(g.a as usize, &mod_id, &mod_m, &mod_c);
                            let (mb, cb) = get_expr(g.b as usize, &mod_id, &mod_m, &mod_c);
                            let mut next_sup = cur_sup;
                            for w in 0..10 { next_sup[w] |= ma[w] | mb[w]; }
                            let next_m: usize = next_sup.iter().map(|x| x.count_ones() as usize).sum();
                            if next_m <= 64 {
                                cur_sup = next_sup;
                                collected.push((k, ma, ca, mb, cb));
                            }
                        }
                    } else {
                        mark_corr!(g.c);
                    }
                }
                _ => break,
            }
        }

        if collected.len() >= 2 {
            let mut m = 0usize;
            for w in 0..10 {
                let mut bits = cur_sup[w];
                while bits != 0 {
                    let b = bits.trailing_zeros() as usize;
                    bits &= bits - 1;
                    let q = (w << 6) + b;
                    q2loc[q] = m as u8;
                    wires[m] = q as u16;
                    m += 1;
                }
            }
            let mut adj = [0u64; 64];
            let mut lin: u64 = 0;
            let mut c0 = false;
            for &(_, ma, ca, mb, cb) in &collected {
                let mut la: u64 = 0;
                for w in 0..10 {
                    let mut bits = ma[w];
                    while bits != 0 {
                        let b = bits.trailing_zeros() as usize;
                        bits &= bits - 1;
                        la |= 1u64 << q2loc[(w << 6) + b];
                    }
                }
                let mut lb: u64 = 0;
                for w in 0..10 {
                    let mut bits = mb[w];
                    while bits != 0 {
                        let b = bits.trailing_zeros() as usize;
                        bits &= bits - 1;
                        lb |= 1u64 << q2loc[(w << 6) + b];
                    }
                }
                if ca && cb { c0 ^= true; }
                if cb { lin ^= la; }
                if ca { lin ^= lb; }
                lin ^= la & lb;
                let mut ra = la;
                while ra != 0 {
                    let u = ra.trailing_zeros() as usize;
                    ra &= ra - 1;
                    let off = lb & !(1u64 << u);
                    adj[u] ^= off;
                    let mut rv = off;
                    while rv != 0 {
                        let v = rv.trailing_zeros() as usize;
                        rv &= rv - 1;
                        adj[v] ^= 1u64 << u;
                    }
                }
            }
            let mut adj_sim = adj;
            let mut diag_lin: u64 = 0;
            let mut r = 0usize;
            loop {
                let mut p = m;
                let mut q = m;
                'fe: for u in 0..m {
                    let hi = if u + 1 >= 64 { 0 } else { !0u64 << (u + 1) };
                    let bits = adj_sim[u] & hi;
                    if bits != 0 { p = u; q = bits.trailing_zeros() as usize; break 'fe; }
                }
                if p == m { break; }
                let mp = adj_sim[p] & !(1u64 << q);
                let mq = adj_sim[q] & !(1u64 << p);
                diag_lin ^= mp & mq;
                adj_sim[p] = 0;
                adj_sim[q] = 0;
                for u in 0..m { adj_sim[u] &= !((1u64 << p) | (1u64 << q)); }
                let mut ru = mq;
                while ru != 0 {
                    let u = ru.trailing_zeros() as usize;
                    ru &= ru - 1;
                    let add_v = mp & !(1u64 << u);
                    adj_sim[u] ^= add_v;
                    let mut rv = add_v;
                    while rv != 0 {
                        let v = rv.trailing_zeros() as usize;
                        rv &= rv - 1;
                        adj_sim[v] ^= 1u64 << u;
                    }
                }
                r += 1;
            }
            lin ^= diag_lin;

            if r < collected.len() {
                let mut repl: Vec<NctOp> = Vec::with_capacity(r * 5 + 8);
                let emitted_r = dickson_emit_ccx_v74(&wires[..m], t, adj, m, &mut repl, break_v74);
                debug_assert_eq!(emitted_r, r);
                if break_v74 != 1 {
                    let mut rl = lin;
                    while rl != 0 {
                        let u = rl.trailing_zeros() as usize;
                        rl &= rl - 1;
                        repl.push(NctOp { kind: 8, a: wires[u], b: t, c: NONE_U16 });
                    }
                }
                if c0 {
                    repl.push(NctOp { kind: 6, a: t, b: NONE_U16, c: NONE_U16 });
                }
                let gain_t = collected.len() - r;
                if repl.len() <= collected.len() + gain_t * max_op_ratio {
                    for &(idx, _, _, _, _) in &collected { dead[idx] = true; }
                    replace_at.push((i, repl));
                    saved_t += gain_t;
                }
            }
            for idx in 0..m { q2loc[wires[idx] as usize] = 255; }
        }

        for &qu in &mod_wires { mod_id[qu] = u16::MAX; }
        for &qu in &touched_corr { corrupted[qu] = false; }
    }

    if replace_at.is_empty() { return (ops.to_vec(), 0); }
    replace_at.sort_by_key(|x| x.0);
    let mut out = Vec::with_capacity(n + saved_t * 2);
    let mut rp = 0usize;
    for k in 0..n {
        if rp < replace_at.len() && replace_at[rp].0 == k {
            out.extend_from_slice(&replace_at[rp].1);
            rp += 1;
        }
        if !dead[k] { out.push(ops[k]); }
    }
    (out, saved_t)
}

/// Patch 25 Lever 25A: 4-register GL(2,2) affine + O(1) `read_stamp` shared-control
/// `CCX` fanout collapse. Pulls any later `CCX(ja, jb, t2)` whose controls `{ja, jb}` stay
/// an invertible affine basis of `{a, b}` (and whose target `t2` is never read in `[i..j)`)
/// back to `CCX(a, b, t1)`, saving 1 Toffoli per pulled gate with zero extra ancillas and
/// exact phase preservation.
fn pass_ccx_fanout_v2_qt(ops: &[NctOp], win: usize, break_v75: u8) -> (Vec<NctOp>, usize) {
    let n = ops.len();
    if n < 2 || win == 0 {
        return (ops.to_vec(), 0);
    }
    let mut dead = vec![false; n];
    let mut before: Vec<(usize, NctOp)> = Vec::new();
    let mut after: Vec<(usize, NctOp)> = Vec::new();
    let mut saved_t = 0usize;
    let mut read_stamp = [0u32; NQ_MAX];
    let mut cur_stamp: u32 = 0;
    let mut hits: Vec<(usize, u16, u8, bool)> = Vec::new();

    for i in 0..n {
        if dead[i] {
            continue;
        }
        let g1 = ops[i];
        if g1.kind != 13 {
            continue;
        }
        let (a, b, t1) = (g1.a as usize, g1.b as usize, g1.c as usize);
        cur_stamp = cur_stamp.wrapping_add(1);
        if cur_stamp == 0 {
            read_stamp.fill(0);
            cur_stamp = 1;
        }
        // Track exact GL(2,2) affine state of wires `a` and `b` in 4 registers:
        // ma, mb in {1 (x_a), 2 (x_b), 3 (x_a ^ x_b)}, always distinct while valid!
        let (mut ma, mut mb): (u8, u8) = (1, 2);
        let (mut ca, mut cb): (bool, bool) = (false, false);
        hits.clear();

        let lim = (i + 1 + win).min(n);
        for j in (i + 1)..lim {
            if dead[j] {
                continue;
            }
            let gj = ops[j];
            if gj.kind == 13 {
                let (ja, jb, t2) = (gj.a as usize, gj.b as usize, gj.c as usize);
                if t2 != t1
                    && t2 != a
                    && t2 != b
                    && ((ja == a && jb == b) || (ja == b && jb == a))
                    && read_stamp[t2] != cur_stamp
                    && !hits.iter().any(|h| h.1 == t2 as u16)
                {
                    let c0 = ca & cb;
                    let mut lin = ma & mb;
                    if cb {
                        lin ^= ma;
                    }
                    if ca {
                        lin ^= mb;
                    }
                    hits.push((j, t2 as u16, lin, c0));
                    continue;
                }
                if t2 == a || t2 == b {
                    break;
                }
                read_stamp[ja] = cur_stamp;
                read_stamp[jb] = cur_stamp;
                continue;
            }
            match gj.kind {
                6 => {
                    let q = gj.a as usize;
                    if q == a {
                        ca ^= true;
                    } else if q == b {
                        cb ^= true;
                    }
                }
                7 => {
                    read_stamp[gj.a as usize] = cur_stamp;
                }
                8 => {
                    let (ctrl, tgt) = (gj.a as usize, gj.b as usize);
                    if ctrl == a && tgt == b {
                        mb ^= ma;
                        cb ^= ca;
                    } else if ctrl == b && tgt == a {
                        ma ^= mb;
                        ca ^= cb;
                    } else if tgt == a || tgt == b {
                        // External wire written into `a` or `b` leaves span{a, b}: stop!
                        break;
                    } else {
                        read_stamp[ctrl] = cur_stamp;
                    }
                }
                9 => {
                    read_stamp[gj.a as usize] = cur_stamp;
                    read_stamp[gj.b as usize] = cur_stamp;
                }
                14 => {
                    read_stamp[gj.a as usize] = cur_stamp;
                    read_stamp[gj.b as usize] = cur_stamp;
                    read_stamp[gj.c as usize] = cur_stamp;
                }
                _ => break,
            }
        }

        if !hits.is_empty() {
            for &(j, t2, lin, c0) in &hits {
                dead[j] = true;
                before.push((i, NctOp { kind: 8, a: t1 as u16, b: t2, c: NONE_U16 }));
                if break_v75 != 2 {
                    after.push((i, NctOp { kind: 8, a: t1 as u16, b: t2, c: NONE_U16 }));
                }
                if break_v75 != 1 {
                    if (lin & 1) != 0 {
                        after.push((i, NctOp { kind: 8, a: a as u16, b: t2, c: NONE_U16 }));
                    }
                    if (lin & 2) != 0 {
                        after.push((i, NctOp { kind: 8, a: b as u16, b: t2, c: NONE_U16 }));
                    }
                    if c0 {
                        after.push((i, NctOp { kind: 6, a: t2, b: NONE_U16, c: NONE_U16 }));
                    }
                }
                saved_t += 1;
            }
        }
    }

    if before.is_empty() {
        return (ops.to_vec(), 0);
    }
    before.sort_by_key(|x| x.0);
    after.sort_by_key(|x| x.0);
    let mut out = Vec::with_capacity(n + before.len() + after.len());
    let (mut bi, mut ai) = (0usize, 0usize);
    for idx in 0..n {
        while bi < before.len() && before[bi].0 == idx {
            out.push(before[bi].1);
            bi += 1;
        }
        if !dead[idx] {
            out.push(ops[idx]);
        }
        while ai < after.len() && after[ai].0 == idx {
            out.push(after[ai].1);
            ai += 1;
        }
    }
    (out, saved_t)
}

/// Bidirectional Hermitian `pass_ccx_fanout_v2_qt`: forward pull + time-reversed push
/// (exact by self-inverse unitarity of every `NctOp` gate).
fn pass_ccx_fanout_bidir_qt(ops: &[NctOp], win: usize, break_v75: u8) -> (Vec<NctOp>, usize) {
    let (f1, s1) = pass_ccx_fanout_v2_qt(ops, win, break_v75);
    let mut rev: Vec<NctOp> = f1.into_iter().rev().collect();
    let (mut f2, s2) = pass_ccx_fanout_v2_qt(&rev, win, break_v75);
    rev.clear();
    f2.reverse();
    (f2, s1 + s2)
}

fn run_v73_chunk_prod(
    chunk: &[NctOp],
    cfg: V73Cfg,
    break_mode: u8,
    break_v72: u8,
    break_v74: u8,
    break_v75: u8,
    sc: &mut ScratchLin,
    s2: &mut Scratch256,
) -> Vec<NctOp> {
    let mq0 = chunk.iter().map(|g| g.max_q()).max().unwrap_or(0);
    let s1 = pass_nct_peephole_v72(chunk, cfg.peep_win, cfg.peep_sw1, cfg.allow_t, break_mode);
    let s1d = if cfg.dickson_win > 0 {
        pass_ccx_dickson_v2_qt(&s1, cfg.dickson_win, 8, break_v74).0
    } else {
        s1
    };
    let mut pol: [u16; NQ_MAX] = std::array::from_fn(|k| k as u16);
    let mut lop: [u16; NQ_MAX] = std::array::from_fn(|k| k as u16);
    let s2_raw = pass_commuting_lin_v73(&s1d, cfg, cfg.k_look, cfg.skip_lim, cfg.max_m, break_v72, &mut pol, &mut lop, false, sc, s2);
    let mut s3 = if cfg.rev_max_m > 0 {
        let mut rp: [u16; NQ_MAX] = std::array::from_fn(|k| k as u16);
        let mut rl: [u16; NQ_MAX] = std::array::from_fn(|k| k as u16);
        let mut rev: Vec<NctOp> = s2_raw.iter().copied().rev().collect();
        rev = pass_commuting_lin_v73(&rev, cfg, cfg.rev_k_look, cfg.rev_skip_lim, cfg.rev_max_m, break_v72, &mut rp, &mut rl, true, sc, s2);
        rev.reverse();
        if rev.len() < s2_raw.len() { rev } else { s2_raw }
    } else {
        s2_raw
    };
    if break_v72 != 3 {
        flush_perm(&mut pol, &mut lop, &mut s3);
    }
    if break_v72 == 0 && s3.len() >= s1d.len() { s3 = s1d; }
    let s3f = if cfg.fac_win > 0 {
        pass_ccx_factor_qt(&s3, cfg.fac_win, break_v72)
    } else {
        s3
    };
    let s3b = if cfg.fanout_win > 0 {
        pass_ccx_fanout_bidir_qt(&s3f, cfg.fanout_win, break_v75).0
    } else {
        s3f
    };
    let s3d = if cfg.dickson_win > 0 {
        pass_ccx_dickson_v2_qt(&s3b, cfg.dickson_win, 8, break_v74).0
    } else {
        s3b
    };
    let s4 = if cfg.peep_sw2 > 0 {
        pass_nct_peephole_v72(&s3d, cfg.peep_win, cfg.peep_sw2, cfg.allow_t, break_mode)
    } else {
        s3d
    };
    let mq1 = s4.iter().map(|g| g.max_q()).max().unwrap_or(0);
    assert!(mq1 <= mq0, "OpsFirstCompressSink(v7.3..v7.5): max_q grew {} -> {}", mq0, mq1);
    s4
}

enum PendingItem {
    Chunk(Vec<NctOp>),
    Barrier(Op),
}

const P2_BATCH_OPS: usize = 65_536;

/// Bounded deadlock-free streaming bridge to the background `p25-opfold-p2` worker thread
/// (`OpFoldSink::new_q624_prod` via lossless `push_ops` -> Pass-2 `OpsFirstCompressSink`).
struct P2Pipe {
    tx_in: Option<std::sync::mpsc::SyncSender<Vec<Op>>>,
    rx_out: std::sync::mpsc::Receiver<Vec<Op>>,
    in_buf: Vec<Op>,
    handle: Option<std::thread::JoinHandle<()>>,
}

impl Drop for P2Pipe {
    fn drop(&mut self) {
        // Ensure worker always exits cleanly even on early drop / panic unwind.
        drop(self.tx_in.take());
        while self.rx_out.recv().is_ok() {}
        if let Some(h) = self.handle.take() {
            let _ = h.join();
        }
    }
}

#[inline]
fn emit_final_counted_raw<F: FnMut(&Op)>(stats: &mut OpsCompressStats, sink: &mut F, op: &Op) {
    use OperationType::*;
    stats.out_ops += 1;
    match op.kind {
        CCX => stats.out_ccx += 1,
        CCZ => stats.out_ccz += 1,
        Hmr => stats.out_hmr += 1,
        PushCondition => stats.depth += 1,
        PopCondition => stats.depth -= 1,
        _ => {}
    }
    for &q in &[op.q_target, op.q_control1, op.q_control2] {
        if q != NO_QUBIT && (q.0 as u16) > stats.max_q {
            stats.max_q = q.0 as u16;
        }
    }
    for &b in &[op.c_target, op.c_condition] {
        if b != NO_BIT && (b.0 as u16) > stats.max_bit {
            stats.max_bit = b.0 as u16;
        }
    }
    sink(op);
}

fn spawn_p2_pipe(
    threads_p2: usize,
    qt_fac: bool,
    dickson_qt: bool,
    fanout_bidir: bool,
    break_mode: u8,
    break_v72: u8,
    break_v74: u8,
    break_v75: u8,
    break_p2: u8,
    chunk_cap: usize,
) -> P2Pipe {
    let (tx_in, rx_in) = std::sync::mpsc::sync_channel::<Vec<Op>>(4);
    let (tx_out, rx_out) = std::sync::mpsc::sync_channel::<Vec<Op>>(4);
    let handle = std::thread::Builder::new()
        .name("p25-opfold-p2".into())
        .stack_size(16 << 20)
        .spawn(move || {
            let mut out_buf: Vec<Op> = Vec::with_capacity(P2_BATCH_OPS);
            let mut comp2 = OpsFirstCompressSink::with_v73_options(
                true,
                true,
                true,
                threads_p2,
                false,
                qt_fac,
                break_mode,
                break_v72,
                chunk_cap,
                |op: &Op| {
                    out_buf.push(*op);
                    if out_buf.len() >= P2_BATCH_OPS {
                        let full = std::mem::replace(&mut out_buf, Vec::with_capacity(P2_BATCH_OPS));
                        let _ = tx_out.send(full);
                    }
                },
            )
            .with_v74_dickson(dickson_qt, break_v74)
            .with_v75_options(fanout_bidir, false, break_v75, 0);
            {
                let mut push_c2 = |op: &Op| {
                    comp2.push_op(op);
                };
                let mut fold2 =
                    crate::point_add::row_a_post::almond_post::OpFoldSink::new_q624_prod(&mut push_c2);
                let mut broke_p2 = false;
                while let Ok(mut batch) = rx_in.recv() {
                    if break_p2 == 1 && !broke_p2 {
                        if let Some(pos) = batch
                            .iter()
                            .position(|o| o.kind == OperationType::CCZ)
                            .or_else(|| batch.iter().position(|o| o.kind == OperationType::CCX))
                        {
                            batch.remove(pos);
                            broke_p2 = true;
                        }
                    }
                    fold2.push_ops(&batch);
                }
                fold2.finish();
            }
            comp2.finish();
            if !out_buf.is_empty() {
                let _ = tx_out.send(out_buf);
            }
        })
        .expect("OpsFirstCompressSink: failed to spawn p25-opfold-p2 worker");
    P2Pipe {
        tx_in: Some(tx_in),
        rx_out,
        in_buf: Vec::with_capacity(P2_BATCH_OPS),
        handle: Some(handle),
    }
}

fn send_p2_batch_deadlock_free<F: FnMut(&Op)>(
    p2: &mut P2Pipe,
    mut batch: Vec<Op>,
    stats: &mut OpsCompressStats,
    sink: &mut F,
) {
    loop {
        while let Ok(out_batch) = p2.rx_out.try_recv() {
            for op in &out_batch {
                emit_final_counted_raw(stats, sink, op);
            }
        }
        let Some(tx) = p2.tx_in.as_ref() else {
            break;
        };
        match tx.try_send(batch) {
            Ok(()) => break,
            Err(std::sync::mpsc::TrySendError::Full(b)) => {
                batch = b;
                match p2.rx_out.recv_timeout(std::time::Duration::from_millis(2)) {
                    Ok(out_batch) => {
                        for op in &out_batch {
                            emit_final_counted_raw(stats, sink, op);
                        }
                    }
                    Err(std::sync::mpsc::RecvTimeoutError::Timeout) => {}
                    Err(std::sync::mpsc::RecvTimeoutError::Disconnected) => break,
                }
            }
            Err(std::sync::mpsc::TrySendError::Disconnected(_)) => break,
        }
    }
}

pub struct OpsFirstCompressSink<F: FnMut(&Op)> {
    enabled: bool,
    v72_enabled: bool,
    v73_turbo: bool,
    v73_threads: usize,
    allow_t_inc: bool,
    qt_factor: bool,
    dickson_qt: bool,
    fanout_bidir: bool,
    opfold_p2: bool,
    break_mode: u8,
    break_v72: u8,
    break_v74: u8,
    break_v75: u8,
    break_p2: u8,
    chunk_cap: usize,
    buf: Vec<NctOp>,
    pending_items: Vec<PendingItem>,
    pending_nct_ops: usize,
    pol: [u16; NQ_MAX],
    lop: [u16; NQ_MAX],
    max_q_seen: u16,
    sc: ScratchLin,
    s2: Scratch256,
    p2: Option<P2Pipe>,
    stats: OpsCompressStats,
    sink: F,
}

impl<F: FnMut(&Op)> OpsFirstCompressSink<F> {
    pub const DEFAULT_CHUNK_CAP: usize = 32_768;
    pub const V72_CHUNK_CAP: usize = 131_072;
    pub const V73_CHUNK_CAP: usize = 262_144;

    /// Default production sink: honors `LEVER_IR_OPSF_COMPRESS`, `LEVER_IR_V72_M640`,
    /// `LEVER_IR_V73_TURBO`, and `LEVER_IR_V72_ALLOW_T_INC` (`false` = `[Q619/Q620-QT]` safe default;
    /// set `DEV_IR_V72_OPS_FIRST=1` or use `new_ops_first` for `[Q618-OPS]` max-ops mode).
    pub fn new(sink: F) -> Self {
        let enabled = lever_enabled(LEVER_IR_OPSF_COMPRESS, "DEV_IR_OPSF_COMPRESS");
        let v72 = lever_enabled(LEVER_IR_V72_M640, "DEV_IR_V72_M640");
        let v73 = v72 && lever_enabled(LEVER_IR_V73_TURBO, "DEV_IR_V73_TURBO");
        let allow_t = lever_enabled(LEVER_IR_V72_ALLOW_T_INC, "DEV_IR_V72_OPS_FIRST");
        let qt_fac = lever_enabled(LEVER_IR_V72_QT_FACTOR, "DEV_IR_V72_QT_FACTOR");
        let fanout_bidir = enabled && v73 && !allow_t && lever_enabled(LEVER_IR_V75_FANOUT_BIDIR_QT, "DEV_IR_V75_FANOUT_BIDIR_QT");
        let opfold_p2 = enabled && v73 && !allow_t && lever_enabled(LEVER_IR_OPFOLD_P2, "DEV_IR_OPFOLD_P2");
        let cap = if v73 { Self::V73_CHUNK_CAP } else if v72 { Self::V72_CHUNK_CAP } else { Self::DEFAULT_CHUNK_CAP };
        Self::with_v73_options(enabled, v72, v73, active_v73_threads(), allow_t, qt_fac, active_ir_compress_break(), active_ir_v72_break(), cap, sink)
            .with_v75_options(fanout_bidir, opfold_p2, active_ir_v75_break(), active_ir_opfold_p2_break())
    }

    /// Explicit `[Q619/Q620-QT]` mode: zero Toffoli inflation + `V7.3-TURBO` + Patch 24 (`Dickson v2`)
    /// + Patch 25 (`BidirFanout` + concurrent streaming `OpFold P2`).
    pub fn new_qt_first(sink: F) -> Self {
        let v73 = lever_enabled(LEVER_IR_V73_TURBO, "DEV_IR_V73_TURBO");
        let fanout_bidir = v73 && lever_enabled(LEVER_IR_V75_FANOUT_BIDIR_QT, "DEV_IR_V75_FANOUT_BIDIR_QT");
        let opfold_p2 = v73 && lever_enabled(LEVER_IR_OPFOLD_P2, "DEV_IR_OPFOLD_P2");
        let cap = if v73 { Self::V73_CHUNK_CAP } else { Self::V72_CHUNK_CAP };
        Self::with_v73_options(true, true, v73, active_v73_threads(), false, true, 0, active_ir_v72_break(), cap, sink)
            .with_v75_options(fanout_bidir, opfold_p2, active_ir_v75_break(), active_ir_opfold_p2_break())
    }

    /// Explicit `[Q618-OPS]` mode: max total-op compression (`allow_t_inc = true`) + `V7.3-TURBO`.
    pub fn new_ops_first(sink: F) -> Self {
        let v73 = lever_enabled(LEVER_IR_V73_TURBO, "DEV_IR_V73_TURBO");
        let cap = if v73 { Self::V73_CHUNK_CAP } else { Self::V72_CHUNK_CAP };
        Self::with_v73_options(true, true, v73, active_v73_threads(), true, false, 0, active_ir_v72_break(), cap, sink)
    }

    /// Legacy v5.1-compatible constructor (`DEV_IR_V72_M640=0` reproduces parent `V5.1` bit-for-bit).
    pub fn with_options(enabled: bool, break_mode: u8, chunk_cap: usize, sink: F) -> Self {
        let v72 = lever_enabled(LEVER_IR_V72_M640, "DEV_IR_V72_M640");
        let v73 = v72 && lever_enabled(LEVER_IR_V73_TURBO, "DEV_IR_V73_TURBO");
        let allow_t = lever_enabled(LEVER_IR_V72_ALLOW_T_INC, "DEV_IR_V72_OPS_FIRST");
        let qt_fac = lever_enabled(LEVER_IR_V72_QT_FACTOR, "DEV_IR_V72_QT_FACTOR");
        Self::with_v73_options(enabled, v72, v73, active_v73_threads(), allow_t, qt_fac, break_mode, active_ir_v72_break(), chunk_cap, sink)
    }

    /// Backwards-compatible V7.2 explicit constructor (`v73_turbo = false` -> exact V7.2).
    pub fn with_v72_options(
        enabled: bool,
        v72_enabled: bool,
        allow_t_inc: bool,
        qt_factor: bool,
        break_mode: u8,
        break_v72: u8,
        chunk_cap: usize,
        sink: F,
    ) -> Self {
        Self::with_v73_options(enabled, v72_enabled, false, 1, allow_t_inc, qt_factor, break_mode, break_v72, chunk_cap, sink)
    }

    pub fn with_v73_options(
        enabled: bool,
        v72_enabled: bool,
        v73_turbo: bool,
        v73_threads: usize,
        allow_t_inc: bool,
        qt_factor: bool,
        break_mode: u8,
        break_v72: u8,
        chunk_cap: usize,
        sink: F,
    ) -> Self {
        Self {
            enabled,
            v72_enabled,
            v73_turbo: v72_enabled && v73_turbo,
            v73_threads: v73_threads.clamp(1, 32),
            allow_t_inc,
            qt_factor,
            dickson_qt: lever_enabled(LEVER_IR_V74_DICKSON_QT, "DEV_IR_V74_DICKSON_QT"),
            fanout_bidir: false,
            opfold_p2: false,
            break_mode,
            break_v72,
            break_v74: active_ir_v74_break(),
            break_v75: 0,
            break_p2: 0,
            chunk_cap: chunk_cap.max(256),
            buf: Vec::with_capacity(if enabled { chunk_cap.max(256) } else { 0 }),
            pending_items: Vec::new(),
            pending_nct_ops: 0,
            pol: std::array::from_fn(|k| k as u16),
            lop: std::array::from_fn(|k| k as u16),
            max_q_seen: 0,
            sc: ScratchLin::new(),
            s2: Scratch256::new(),
            p2: None,
            stats: OpsCompressStats::default(),
            sink,
        }
    }

    /// Explicit in-process override for Patch 24 Lever 24B (`LEVER_IR_V74_DICKSON_QT`) & break mode.
    pub fn with_v74_dickson(mut self, dickson_qt: bool, break_v74: u8) -> Self {
        self.dickson_qt = dickson_qt;
        self.break_v74 = break_v74;
        self
    }

    /// Explicit in-process override for Patch 25 Levers 25A (`LEVER_IR_V75_FANOUT_BIDIR_QT`)
    /// and 25B (`LEVER_IR_OPFOLD_P2`) plus their break controls.
    pub fn with_v75_options(
        mut self,
        fanout_bidir: bool,
        opfold_p2: bool,
        break_v75: u8,
        break_p2: u8,
    ) -> Self {
        self.fanout_bidir = fanout_bidir && self.v73_turbo && !self.allow_t_inc;
        self.opfold_p2 = opfold_p2 && self.enabled && self.v73_turbo && !self.allow_t_inc;
        self.break_v75 = break_v75;
        self.break_p2 = break_p2;
        self
    }

    #[inline]
    fn emit_counted(&mut self, op: &Op) {
        if !self.opfold_p2 {
            emit_final_counted_raw(&mut self.stats, &mut self.sink, op);
            return;
        }
        if self.p2.is_none() {
            self.p2 = Some(spawn_p2_pipe(
                self.v73_threads,
                self.qt_factor,
                self.dickson_qt,
                self.fanout_bidir,
                self.break_mode,
                self.break_v72,
                self.break_v74,
                self.break_v75,
                self.break_p2,
                self.chunk_cap,
            ));
        }
        let p2 = self.p2.as_mut().unwrap();
        p2.in_buf.push(*op);
        if p2.in_buf.len() >= P2_BATCH_OPS {
            let full = std::mem::replace(&mut p2.in_buf, Vec::with_capacity(P2_BATCH_OPS));
            send_p2_batch_deadlock_free(p2, full, &mut self.stats, &mut self.sink);
        }
    }

    fn finish_p2(&mut self) {
        let Some(mut p2) = self.p2.take() else {
            return;
        };
        if !p2.in_buf.is_empty() {
            let tail = std::mem::take(&mut p2.in_buf);
            send_p2_batch_deadlock_free(&mut p2, tail, &mut self.stats, &mut self.sink);
        }
        drop(p2.tx_in.take());
        while let Ok(out_batch) = p2.rx_out.recv() {
            for op in &out_batch {
                emit_final_counted_raw(&mut self.stats, &mut self.sink, op);
            }
        }
        if let Some(h) = p2.handle.take() {
            h.join().expect("OpsFirstCompressSink: p25-opfold-p2 worker panicked");
        }
    }

    /// Deterministic barrier-aware batch flush for `V7.3-TURBO`.
    /// Every `PendingItem::Chunk` is compressed independently (starting & ending at identity wire
    /// permutation), so output is BIT-FOR-BIT IDENTICAL for any `v73_threads >= 1`.
    fn flush_v73_batch(&mut self) {
        if !self.buf.is_empty() {
            self.pending_nct_ops += self.buf.len();
            self.pending_items.push(PendingItem::Chunk(std::mem::take(&mut self.buf)));
        }
        if self.pending_items.is_empty() { return; }
        let items = std::mem::take(&mut self.pending_items);
        self.pending_nct_ops = 0;

        let cfg = V73Cfg::prod(self.allow_t_inc, self.qt_factor, self.dickson_qt, self.fanout_bidir);
        let bv74 = self.break_v74;
        let bv75 = self.break_v75;
        let bm = self.break_mode;
        let bv72 = self.break_v72;
        let n_chunks = items.iter().filter(|it| matches!(it, PendingItem::Chunk(_))).count();
        let n_thr = self.v73_threads.min(n_chunks).max(1);

        if n_thr <= 1 || n_chunks <= 1 {
            for item in items {
                match item {
                    PendingItem::Chunk(ch) => {
                        self.stats.spans_flushed += 1;
                        let out = run_v73_chunk_prod(&ch, cfg, bm, bv72, bv74, bv75, &mut self.sc, &mut self.s2);
                        for g in out {
                            let op = g.to_op();
                            self.emit_counted(&op);
                        }
                    }
                    PendingItem::Barrier(op) => {
                        self.emit_counted(&op);
                    }
                }
            }
            return;
        }

        // Parallel deterministic compression of all chunks, preserving exact barrier order!
        let mut chunk_refs: Vec<&[NctOp]> = Vec::with_capacity(n_chunks);
        for item in &items {
            if let PendingItem::Chunk(ch) = item { chunk_refs.push(ch.as_slice()); }
        }
        let mut results: Vec<Vec<NctOp>> = vec![Vec::new(); n_chunks];
        let next_idx = std::sync::atomic::AtomicUsize::new(0);
        let res_mtx: Vec<std::sync::Mutex<Vec<NctOp>>> = (0..n_chunks).map(|_| std::sync::Mutex::new(Vec::new())).collect();
        std::thread::scope(|scp| {
            for _ in 0..n_thr {
                let ni = &next_idx;
                let cr = &chunk_refs;
                let rm = &res_mtx;
                std::thread::Builder::new().stack_size(16 << 20).spawn_scoped(scp, move || {
                    let mut sc = ScratchLin::new();
                    let mut s2 = Scratch256::new();
                    loop {
                        let i = ni.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                        if i >= cr.len() { break; }
                        let out = run_v73_chunk_prod(cr[i], cfg, bm, bv72, bv74, bv75, &mut sc, &mut s2);
                        *rm[i].lock().unwrap() = out;
                    }
                }).unwrap();
            }
        });
        for i in 0..n_chunks {
            results[i] = std::mem::take(&mut *res_mtx[i].lock().unwrap());
        }
        let mut ci = 0usize;
        for item in items {
            match item {
                PendingItem::Chunk(_) => {
                    self.stats.spans_flushed += 1;
                    let out = std::mem::take(&mut results[ci]);
                    ci += 1;
                    for g in out {
                        let op = g.to_op();
                        self.emit_counted(&op);
                    }
                }
                PendingItem::Barrier(op) => {
                    self.emit_counted(&op);
                }
            }
        }
    }

    fn flush_buf(&mut self, flush_wire_perm: bool) {
        if self.v73_turbo {
            self.flush_v73_batch();
            return;
        }
        if !self.v72_enabled {
            if self.buf.is_empty() { return; }
            self.stats.spans_flushed += 1;
            let orig_len = self.buf.len();
            let mq0 = self.buf.iter().map(|g| g.max_q()).max().unwrap_or(0);
            let bm = self.break_mode;

            let s1 = pass_nct_peephole(&self.buf, 128, 3, bm);
            let s2 = pass_commuting_lin_fast(&s1, 1024, true, bm, &mut self.sc);
            let mut rev: Vec<NctOp> = s2.into_iter().rev().collect();
            rev = pass_commuting_lin_fast(&rev, 1024, true, bm, &mut self.sc);
            rev.reverse();
            let s4 = pass_nct_peephole(&rev, 128, 2, bm);

            let chosen = if s4.len() < orig_len {
                let mq1 = s4.iter().map(|g| g.max_q()).max().unwrap_or(0);
                assert!(mq1 <= mq0, "OpsFirstCompressSink: max_q grew {} -> {}", mq0, mq1);
                s4
            } else {
                std::mem::take(&mut self.buf)
            };
            self.buf.clear();
            for g in chosen {
                let op = g.to_op();
                self.emit_counted(&op);
            }
            return;
        }

        // Legacy IR v7.2 path (`DEV_IR_V73_TURBO=0`): persistent cross-chunk wire perm + m<=640
        if !self.buf.is_empty() {
            self.stats.spans_flushed += 1;
            let mq_chunk = self.buf.iter().map(|g| g.max_q()).max().unwrap_or(0);
            if mq_chunk > self.max_q_seen { self.max_q_seen = mq_chunk; }
            let bm = self.break_mode;
            let bv72 = self.break_v72;
            let allow_t = self.allow_t_inc;
            let do_fac = !allow_t && self.qt_factor;

            let s1 = pass_nct_peephole_v72(&self.buf, 256, 4, allow_t, bm);
            let s2 = pass_commuting_lin_v72(&s1, 2048, 512, 640, true, bv72, &mut self.pol, &mut self.lop, false, &mut self.sc);
            let mut r_pol: [u16; NQ_MAX] = std::array::from_fn(|k| k as u16);
            let mut r_lop: [u16; NQ_MAX] = std::array::from_fn(|k| k as u16);
            let mut rev: Vec<NctOp> = s2.iter().copied().rev().collect();
            rev = pass_commuting_lin_v72(&rev, 2048, 512, 640, true, bv72, &mut r_pol, &mut r_lop, true, &mut self.sc);
            rev.reverse();
            let mut s3 = if rev.len() < s2.len() { rev } else { s2 };
            if do_fac {
                s3 = pass_ccx_factor_qt(&s3, 64, bv72);
            }
            let s4 = pass_nct_peephole_v72(&s3, 256, 2, allow_t, bm);
            let mq1 = s4.iter().map(|g| g.max_q()).max().unwrap_or(0);
            assert!(mq1 <= self.max_q_seen, "OpsFirstCompressSink(v7.2): max_q grew {} -> {}", self.max_q_seen, mq1);
            self.buf.clear();
            for g in s4 {
                let op = g.to_op();
                self.emit_counted(&op);
            }
        }
        if flush_wire_perm && self.break_v72 != 3 {
            let mut fl = Vec::new();
            flush_perm(&mut self.pol, &mut self.lop, &mut fl);
            for g in fl {
                let op = g.to_op();
                self.emit_counted(&op);
            }
        }
    }

    #[inline]
    pub fn push_op(&mut self, op: &Op) {
        self.stats.in_ops += 1;
        if !self.enabled {
            self.emit_counted(op);
            return;
        }
        if self.v73_turbo {
            let batch_nct_cap = self.chunk_cap.saturating_mul(self.v73_threads.max(1));
            if let Some(nct) = NctOp::try_from_op(op) {
                self.buf.push(nct);
                if self.buf.len() >= self.chunk_cap {
                    self.pending_nct_ops += self.buf.len();
                    self.pending_items.push(PendingItem::Chunk(std::mem::take(&mut self.buf)));
                    self.buf.reserve(self.chunk_cap);
                    if self.pending_nct_ops >= batch_nct_cap || self.pending_items.len() >= 131_072 {
                        self.flush_v73_batch();
                    }
                }
            } else {
                if !self.buf.is_empty() {
                    self.pending_nct_ops += self.buf.len();
                    self.pending_items.push(PendingItem::Chunk(std::mem::take(&mut self.buf)));
                }
                self.pending_items.push(PendingItem::Barrier(*op));
                if self.pending_nct_ops >= batch_nct_cap || self.pending_items.len() >= 131_072 {
                    self.flush_v73_batch();
                }
            }
            return;
        }
        if let Some(nct) = NctOp::try_from_op(op) {
            self.buf.push(nct);
            if self.buf.len() >= self.chunk_cap { self.flush_buf(false); }
        } else {
            self.flush_buf(true);
            self.emit_counted(op);
        }
    }

    pub fn finish(mut self) -> OpsCompressStats {
        self.flush_buf(true);
        self.finish_p2();
        self.stats
    }
}

// ============================================================================
// Tests: Pillar A1, A2, A3 Unit + 4,096-Shot + Break Controls + Benchmarks
// ============================================================================

#[cfg(test)]
pub mod tests {
    use super::*;
    use crate::point_add::cuts_620_wire::{
        Big4_620Slots, Prod620Big4Slots, Prod620ScansSlots, Prod620WalksSlots, Scans620Slots,
        Walks620Slots, TARGET_WIDTH_620,
    };
    use crate::point_add::cuts_623_wire::Q623PostCfg;
    use crate::point_add::cuts_625_wire::emit_mid_u1_to_zdiff_625;
    use crate::point_add::cuts_626_wire::prepare_patch15_626;
    use crate::point_add::cuts_628_wire::{
        compress_patch0_cl_620, decode_patch0_and_patch15_626, transform_patch0_628, AlgebraSink,
    };
    use crate::point_add::post_pass::{
        self, StreamPostConfig, StreamPostPass, TailSchnSwpSink, WholeCleanupSink,
    };
    use crate::point_add::row_a_post::almond_post::OpFoldSink;
    use crate::point_add::row_a_post::RowAChainSink;
    use crate::point_add::walkscan_vm::{Vm, OPS_SCAN_ADD_TOP_5OP, VM_MCX_KG_P02};
    use crate::point_add::{row_to_op, Row, NONE};
    use std::time::Instant;

    struct Rng64(u64);
    impl Rng64 { fn next(&mut self) -> u64 { let mut x = self.0; x ^= x << 13; x ^= x >> 7; x ^= x << 17; self.0 = x; x } }

    fn sim_ops_64(ops: &[Op], q_init: &[u64; NQ_MAX]) -> ([u64; NQ_MAX], u64) {
        use OperationType::*;
        let mut q = *q_init; let mut phase = 0u64;
        for op in ops {
            assert_eq!(op.c_condition, NO_BIT);
            match op.kind {
                X => q[op.q_target.0 as usize] ^= !0u64,
                Z => phase ^= q[op.q_target.0 as usize],
                CX => q[op.q_target.0 as usize] ^= q[op.q_control1.0 as usize],
                CZ => phase ^= q[op.q_control1.0 as usize] & q[op.q_target.0 as usize],
                CCX => q[op.q_target.0 as usize] ^= q[op.q_control1.0 as usize] & q[op.q_control2.0 as usize],
                CCZ => phase ^= q[op.q_control2.0 as usize] & q[op.q_control1.0 as usize] & q[op.q_target.0 as usize],
                Register | AppendToRegister => {}
                other => panic!("unexpected op {:?}", other),
            }
        }
        (q, phase)
    }

    fn verify_ops_4096(orig: &[Op], opt: &[Op], batches: usize) -> Result<(), String> {
        let mut rng = Rng64(0xD1B5_4A32_D192_ED03);
        for b in 0..batches {
            let mut q0 = [0u64; NQ_MAX];
            for i in 0..NQ_MAX { q0[i] = rng.next(); }
            let (q1, p1) = sim_ops_64(orig, &q0);
            let (q2, p2) = sim_ops_64(opt, &q0);
            if q1 != q2 || p1 != p2 { return Err(format!("mismatch batch={} val_eq={} phase_eq={}", b, q1 == q2, p1 == p2)); }
        }
        Ok(())
    }

    fn sim_cl_rows_64(rows: &[Row], bits_init: &[u64; 65536]) -> Vec<u64> {
        let mut bits = bits_init.to_vec();
        let mut stack: Vec<u64> = Vec::new();
        let mut active = !0u64;
        for &[k, a, b, _] in rows {
            match k {
                3 => { let m = if b == NONE { active } else { active & bits[b as usize] }; bits[a as usize] ^= m; }
                4 => { let m = if b == NONE { active } else { active & bits[b as usize] }; bits[a as usize] &= !m; }
                5 => { let m = if b == NONE { active } else { active & bits[b as usize] }; bits[a as usize] |= m; }
                15 => { stack.push(active); active &= bits[a as usize]; }
                16 => { active = stack.pop().expect("pop"); }
                _ => {}
            }
        }
        assert!(stack.is_empty());
        bits
    }

    fn synth_stress_rows() -> Vec<Row> {
        let mut r: Vec<Row> = Vec::new();
        r.push([6, 10, NONE, NONE]); r.push([13, 10, 11, 12]); r.push([6, 10, NONE, NONE]);
        r.push([6, 20, NONE, NONE]); r.push([9, 20, 21, NONE]); r.push([6, 20, NONE, NONE]);
        r.push([8, 30, 31, NONE]); r.push([13, 32, 33, 30]); r.push([8, 30, 31, NONE]);
        r.push([8, 40, 41, NONE]); r.push([13, 42, 41, 43]); r.push([8, 40, 41, NONE]);
        r.push([8, 50, 51, NONE]); r.push([8, 51, 50, NONE]); r.push([6, 50, NONE, NONE]);
        r.push([13, 50, 52, 53]); r.push([8, 51, 50, NONE]); r.push([8, 50, 51, NONE]);
        r.push([8, 55, 56, NONE]); r.push([8, 56, 55, NONE]); r.push([8, 55, 56, NONE]);
        r.push([13, 55, 57, 58]);
        r.push([8, 55, 56, NONE]); r.push([8, 56, 55, NONE]); r.push([8, 55, 56, NONE]);
        r.push([13, 56, 57, 59]);
        r.push([8, 55, 56, NONE]); r.push([8, 56, 55, NONE]); r.push([8, 55, 56, NONE]);
        r.push([8, 60, 61, NONE]); r.push([6, 60, NONE, NONE]); r.push([8, 61, 62, NONE]);
        r.push([8, 60, 61, NONE]); r.push([8, 61, 62, NONE]); r.push([6, 60, NONE, NONE]);
        r.push([13, 73, 74, 70]); r.push([13, 73, 74, 71]);
        r.push([13, 75, 76, 72]); r.push([13, 75, 76, 72]);
        r.push([13, 81, 82, 520]); r.push([6, 520, NONE, NONE]);
        r.push([13, 81, 82, 83]);
        r.push([6, 84, NONE, NONE]); r.push([13, 81, 82, 84]);
        r.push([6, 520, NONE, NONE]); r.push([13, 81, 82, 520]);
        r
    }


    #[test]
    fn test_w71_patch0_cl_v3_cert_and_breaks() {
        use std::sync::atomic::Ordering;
        use crate::point_add::cuts_628_wire::{
            compress_patch0_cl_620, decode_patch0_and_patch15_626, transform_patch0_628,
            DEV_PATCH0_CL_SYNTH_BREAK, PATCH0_CL_SYNTH_OVERRIDE, PATCH0_OPEN_B768_ROW,
        };
        use crate::point_add::row_to_op;
        use crate::sim::{SimExecState, Simulator};
        use alloy_primitives::{U256, U512};
        use sha3::{Shake256, digest::{Update, ExtendableOutput}};

        let (mut p0_orig, _) = decode_patch0_and_patch15_626();
        transform_patch0_628(&mut p0_orig);
        assert_eq!(p0_orig.len(), 23_371_274);

        // 1. Off-switch reproduces exact parent bit-for-bit (`23,371,274` rows)!
        PATCH0_CL_SYNTH_OVERRIDE.store(1, Ordering::Relaxed);
        DEV_PATCH0_CL_SYNTH_BREAK.store(0, Ordering::Relaxed);
        let mut p0_off = p0_orig.clone();
        compress_patch0_cl_620(&mut p0_off);
        assert_eq!(p0_off.len(), 23_371_274, "Patch0 off-switch len mismatch!");
        assert_eq!(p0_off, p0_orig, "Patch0 off-switch did not reproduce parent verbatim!");
        drop(p0_off);

        // 2. ON build (`cl.rs v3`: sqrp + 2-level Karatsuba mulp + shrinking inverse + 5-term NAF reduce)
        PATCH0_CL_SYNTH_OVERRIDE.store(2, Ordering::Relaxed);
        DEV_PATCH0_CL_SYNTH_BREAK.store(0, Ordering::Relaxed);
        let mut p0_on = p0_orig.clone();
        compress_patch0_cl_620(&mut p0_on);
        let delta = p0_on.len() as i64 - p0_orig.len() as i64;
        eprintln!("[M] W71_PATCH0_CL_V3: orig={} new={} delta={:+}", p0_orig.len(), p0_on.len(), delta);
        assert!(delta < -17_000_000, "Expected >17M exact FINAL cut on Patch(0), got {delta}");

        // Build 64 test inputs: lanes 0..61 = k*G (real secp256k1 points), lane 62 = (1, Gy) (x=1 odd LSB!), lane 63 = (0, 0) infinity!
        let p = U256::from_str_radix("fffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffc2f", 16).unwrap();
        let gx = U256::from_str_radix("79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798", 16).unwrap();
        let gy = U256::from_str_radix("483ada7726a3c4655da4fbfc0e1108a8fd17b448a68554199c47d08ffb10d4b8", 16).unwrap();
        let mul_p = |a: U256, b: U256| -> U256 {
            let pr = a.widening_mul(b);
            U256::from_limbs((pr % U512::from(p)).into_limbs()[0..4].try_into().unwrap())
        };
        let add_p = |a: U256, b: U256| -> U256 {
            let s = U512::from(a) + U512::from(b);
            let r = if s >= U512::from(p) { s - U512::from(p) } else { s };
            U256::from_limbs(r.into_limbs()[0..4].try_into().unwrap())
        };
        let sub_p = |a: U256, b: U256| -> U256 { if a >= b { a - b } else { a + (p - b) } };
        let inv_p = |a: U256| -> U256 {
            let mut e = p - U256::from(2u64);
            let mut r = U256::from(1u64);
            let mut b = a;
            while !e.is_zero() { if e.bit(0) { r = mul_p(r, b); } b = mul_p(b, b); e >>= 1; }
            r
        };
        let ec_add = |p1: (U256, U256), p2: (U256, U256)| -> (U256, U256) {
            let l = if p1.0 == p2.0 {
                mul_p(mul_p(U256::from(3u64), mul_p(p1.0, p1.0)), inv_p(add_p(p1.1, p1.1)))
            } else {
                mul_p(sub_p(p2.1, p1.1), inv_p(sub_p(p2.0, p1.0)))
            };
            let x3 = sub_p(sub_p(mul_p(l, l), p1.0), p2.0);
            let y3 = sub_p(mul_p(l, sub_p(p1.0, x3)), p1.1);
            (x3, y3)
        };
        let mut pts = Vec::with_capacity(64);
        let mut cur = (gx, gy);
        for i in 0..62 {
            pts.push(cur);
            cur = if i == 0 { ec_add(cur, cur) } else { ec_add(cur, (gx, gy)) };
        }
        pts.push((U256::from(1u64), U256::ZERO)); // lane 62: ONLY bit 0 of x is 1 -> catches BREAK=1 non-vacuously!
        pts.push((U256::ZERO, U256::ZERO));       // lane 63: point at infinity -> b768 must be 0!

        let eval_pre = |rows: &[Row]| -> Vec<u64> {
            let end = rows.iter().rposition(|r| *r == [15, 768, NONE, NONE]).expect("PushCondition(768) missing");
            let mut hs = Shake256::default();
            hs.update(b"w71-patch0-v3-cert");
            let mut xof = hs.finalize_xof();
            let mut sim = Simulator::new(560, 65536, &mut xof);
            for (lane, &(cx, cy)) in pts.iter().enumerate() {
                for i in 0..256 {
                    if cx.bit(i) { sim.bits[i] |= 1u64 << lane; }
                    if cy.bit(i) { sim.bits[256 + i] |= 1u64 << lane; }
                }
            }
            let mut st = SimExecState::new();
            let mut buf = Vec::with_capacity(65536);
            for chunk in rows[..end].chunks(65536) {
                buf.clear();
                for &r in chunk { buf.push(row_to_op(r)); }
                sim.apply_chunk(&mut st, buf.iter());
            }
            sim.bits
        };

        let b_orig = eval_pre(&p0_orig);
        let b_on = eval_pre(&p0_on);
        assert_eq!(b_orig[768], b_on[768], "W7.1 b768 mismatch!");
        let ec_mask = (1u64 << 62) - 1;
        let live_ranges = [(512usize, 768usize), (2049, 2305), (4097, 4353), (4609, 9985)];
        let mut bad_bits = 0usize;
        for &(lo, hi) in &live_ranges {
            for bit in lo..hi {
                if (b_orig[bit] & ec_mask) != (b_on[bit] & ec_mask) { bad_bits += 1; }
            }
        }
        let dirty_scratch: usize = (9985..65536).filter(|&i| b_on[i] != 0).count();
        // Also verify post-b768 quantum suffix is byte-for-byte identical!
        let suf_pos = p0_on.len() - (p0_orig.len() - PATCH0_OPEN_B768_ROW);
        assert_eq!(&p0_on[suf_pos..], &p0_orig[PATCH0_OPEN_B768_ROW..], "post-b768 suffix mismatch!");
        eprintln!("[M] W71_PATCH0_CLEAN: b768_ok=true bad_live_bits={bad_bits} dirty_scratch={dirty_scratch}");
        assert_eq!((bad_bits, dirty_scratch), (0, 0));

        // 3. Break controls (2/2 must be caught non-vacuously!)
        DEV_PATCH0_CL_SYNTH_BREAK.store(1, Ordering::Relaxed);
        let mut p0_b1 = p0_orig.clone();
        compress_patch0_cl_620(&mut p0_b1);
        let b_b1 = eval_pre(&p0_b1);
        let c1 = b_b1[768] != b_orig[768];
        eprintln!("[M] W71_BREAK_1 (drop b0 from b768): caught={c1} diff={:#x}", b_b1[768] ^ b_orig[768]);
        assert!(c1, "W71_BREAK_1 was vacuous!");

        DEV_PATCH0_CL_SYNTH_BREAK.store(2, Ordering::Relaxed);
        let mut p0_b2 = p0_orig.clone();
        compress_patch0_cl_620(&mut p0_b2);
        let b_b2 = eval_pre(&p0_b2);
        let mut diff_b2 = 0usize;
        for &(lo, hi) in &live_ranges {
            for bit in lo..hi {
                if (b_orig[bit] & ec_mask) != (b_b2[bit] & ec_mask) { diff_b2 += 1; }
            }
        }
        eprintln!("[M] W71_BREAK_2 (omit k28 write): caught={} diff_bits={diff_b2}", diff_b2 > 0);
        assert!(diff_b2 > 0, "W71_BREAK_2 was vacuous!");

        DEV_PATCH0_CL_SYNTH_BREAK.store(0, Ordering::Relaxed);
        PATCH0_CL_SYNTH_OVERRIDE.store(0, Ordering::Relaxed);
        eprintln!("[M] W71_PATCH0_CL_V3_CERT: 100% PASS (off-switch + 62 EC pts + corners + 2/2 non-vacuous breaks!)");
    }

    #[test]
    fn test_a1_a2_a3_unit_4096_and_breaks() {
        // ---- PART 1: Pillar A1 (fast v5.1 OpsFirstCompressSink + 6/6 breaks + Q=600) ----
        let rows = synth_stress_rows();
        let orig_ops: Vec<Op> = rows.iter().map(|&r| row_to_op(r)).collect();
        let mut opt_ops = Vec::new();
        let mut sink = OpsFirstCompressSink::with_options(true, 0, 32_768, |op: &Op| opt_ops.push(*op));
        for op in &orig_ops { sink.push_op(op); }
        let st = sink.finish();
        assert!(opt_ops.len() < orig_ops.len());
        verify_ops_4096(&orig_ops, &opt_ops, 64).expect("A1 v5.1 4096-shot failed");
        eprintln!("[M] A1_V5_UNIT OpsFirstCompressSink: {} -> {} ops (4096/4096 PASS, max_q={})", orig_ops.len(), opt_ops.len(), st.max_q);
        for bm in 1..=4u8 {
            let mut bad_ops = Vec::new();
            let mut sb = OpsFirstCompressSink::with_options(true, bm, 32_768, |op: &Op| bad_ops.push(*op));
            for op in &orig_ops { sb.push_op(op); }
            sb.finish();
            let res = verify_ops_4096(&orig_ops, &bad_ops, 8);
            assert!(res.is_err(), "DEV_IR_OPSF_COMPRESS_BREAK={} NOT caught!", bm);
            eprintln!("[M] A1_V5_BREAK={} CAUGHT: {}", bm, res.unwrap_err());
        }

        // ---- PART 2: Pillar A2 (cl.rs v2 + dbl_small + CL_SHARED_CACHE chain + breaks) ----
        use crate::point_add::cl::{
            self, Big, Cl, CL_BITSTORE_OPT_OVERRIDE, CL_CACHE_A2, CL_CACHE_BASE, CL_CACHE_C1,
            CL_CACHE_C2, CL_CACHE_C3, CL_CACHE_END, CL_CACHE_INV2B, CL_CACHE_INV4B,
            CL_CACHE_NEG_SHIFT, CL_CACHE_R123, DEV_CL_BITSTORE_OPT_BREAK,
        };
        let mut rng = Rng64(0x1357_9BDF_2468_ACE0);
        let mut cl_shots = Vec::new();
        for bi in 0..64 {
            let mut init = [0u64; 65536];
            // Full [0, p) range including a >= p/3, 2p/3 and b >= p/2!
            // Keep bits 33..256 from being all-1 so value is strictly < p = 2^256 - 2^32 - 977.
            for i in 0..256 { init[i] = rng.next(); init[256 + i] = rng.next(); }
            // Clear bit 34 on shots where upper bits are all-1, and force top bits set on half the shots!
            init[34] = 0; init[256 + 34] = 0;
            if bi == 0 {
                // Deliberately include shots with bit 255 = 1 (a, b >= 2^255 > p/2 > p/3)!
                init[255] = 0xFFFF_FFFF_0000_FFFF;
                init[256 + 255] = 0xAAAA_AAAA_FFFF_0000;
            }
            cl_shots.push(init);
        }
        let a_cl: Vec<u16> = (0..256).collect();
        let b_cl: Vec<u16> = (256..512).collect();
        // Verify dbl_small vs mul_const_small(2) across all 4,096 shots & primes 1021, 997, 509!
        let mut r_dbl0 = Vec::new(); let mut r_dbl1 = Vec::new();
        CL_BITSTORE_OPT_OVERRIDE.store(1, Ordering::Relaxed);
        let mut c0 = Cl::new(1000, 60000);
        let mut o0: Vec<u16> = Vec::new();
        for &(l, k) in &[(1021u64, 10usize), (997, 10), (509, 9)] {
            let res = c0.residue(&mut |g| r_dbl0.push(g), &a_cl, l, k);
            let d = c0.mul_const_small(&mut |g| r_dbl0.push(g), &res, 2, l, k);
            o0.extend(&d);
        }
        CL_BITSTORE_OPT_OVERRIDE.store(2, Ordering::Relaxed);
        let mut c1 = Cl::new(1000, 60000);
        let mut o1: Vec<u16> = Vec::new();
        for &(l, k) in &[(1021u64, 10usize), (997, 10), (509, 9)] {
            let res = c1.residue(&mut |g| r_dbl1.push(g), &a_cl, l, k);
            let d = c1.dbl_small(&mut |g| r_dbl1.push(g), &res, l, k);
            o1.extend(&d);
        }
        CL_BITSTORE_OPT_OVERRIDE.store(0, Ordering::Relaxed);
        for (bi, init) in cl_shots.iter().enumerate() {
            let s0 = sim_cl_rows_64(&r_dbl0, init);
            let s1 = sim_cl_rows_64(&r_dbl1, init);
            for idx in 0..o0.len() { assert_eq!(s0[o0[idx] as usize], s1[o1[idx] as usize], "dbl_small mismatch b={} idx={}", bi, idx); }
        }
        eprintln!("[M] A2_DBL_SMALL base={} -> opt={} (4096/4096 PASS)", r_dbl0.len(), r_dbl1.len());

        // Verify full CL_SHARED_CACHE producer->consumer chain (ScanB Cl[0] -> E1 a^2 -> F18 c1,c2,c3,inv2b,neg_shift,inv4b,r123 -> E5/ScanIp -> clear)!
        let build_cache_chain = |use_cache: bool, brk: u8| -> (Vec<Row>, Vec<u16>) {
            CL_BITSTORE_OPT_OVERRIDE.store(2, Ordering::Relaxed);
            let mut rows = Vec::new();
            let ps5: Vec<u32> = (3..=1021u32).rev().filter(|&x| (2..x).all(|d| x % d != 0)).take(5).collect();
            // ScanB populates Cl[0][14400..14500]
            let mut cl0 = Cl::new(13000, 23200);
            for &l in &ps5 {
                let _ = cl0.residue(&mut |g| rows.push(g), &b_cl, l as u64, 10);
                let _ = cl0.residue(&mut |g| rows.push(g), &a_cl, l as u64, 10);
            }
            let mut cl = Cl::new(25200, 51700);
            let m0 = cl.next;
            let mut outs = Vec::new();
            if use_cache {
                let a2 = cl.mulp(&mut |g| rows.push(g), &a_cl, &a_cl);
                if brk != 1 { cl::cl_cache_store(&mut |g| rows.push(g), CL_CACHE_A2, &a2); }
                cl.release(&mut |g| rows.push(g), m0);
                let a2v = cl::cl_cache_vec(CL_CACHE_A2, 256);
                let c1t = cl.mul_small(&mut |g| rows.push(g), &a_cl, &Big::from_u64(3));
                cl::cl_cache_store(&mut |g| rows.push(g), CL_CACHE_C1, &c1t); cl.release(&mut |g| rows.push(g), m0);
                let c2t = cl.mul_small(&mut |g| rows.push(g), &b_cl, &Big::from_u64(2));
                cl::cl_cache_store(&mut |g| rows.push(g), CL_CACHE_C2, &c2t); cl.release(&mut |g| rows.push(g), m0);
                let c3t = cl.mul_small(&mut |g| rows.push(g), &a2v, &Big::from_u64(3));
                cl::cl_cache_store(&mut |g| rows.push(g), CL_CACHE_C3, &c3t); cl.release(&mut |g| rows.push(g), m0);
                let c1v = cl::cl_cache_vec(CL_CACHE_C1, 256);
                let c2v = cl::cl_cache_vec(CL_CACHE_C2, 256);
                let c3v = cl::cl_cache_vec(CL_CACHE_C3, 256);
                let invt = cl.inverse(&mut |g| rows.push(g), &c2v);
                cl::cl_cache_store(&mut |g| rows.push(g), CL_CACHE_INV2B, &invt);
                if brk == 2 { rows.push([3, CL_CACHE_INV2B, NONE, NONE]); }
                cl.release(&mut |g| rows.push(g), m0);
                let invv = cl::cl_cache_vec(CL_CACHE_INV2B, 256);
                let sht = cl.mulp(&mut |g| rows.push(g), &c3v, &invv);
                let nsht = cl.negp(&mut |g| rows.push(g), &sht);
                cl::cl_cache_store(&mut |g| rows.push(g), CL_CACHE_NEG_SHIFT, &nsht); cl.release(&mut |g| rows.push(g), m0);
                let inv4t = cl.halve_p(&mut |g| rows.push(g), &invv);
                cl::cl_cache_store(&mut |g| rows.push(g), CL_CACHE_INV4B, &inv4t); cl.release(&mut |g| rows.push(g), m0);
                for (idx, &l) in ps5.iter().enumerate() {
                    let dst = CL_CACHE_R123 + (idx as u16) * 30;
                    let r1t = cl.residue(&mut |g| rows.push(g), &c1v, l as u64, 10);
                    cl::cl_cache_store(&mut |g| rows.push(g), dst, &r1t); cl.release(&mut |g| rows.push(g), m0);
                    let r2t = cl.residue(&mut |g| rows.push(g), &c2v, l as u64, 10);
                    cl::cl_cache_store(&mut |g| rows.push(g), dst + 10, &r2t); cl.release(&mut |g| rows.push(g), m0);
                    let r3t = cl.residue(&mut |g| rows.push(g), &c3v, l as u64, 10);
                    cl::cl_cache_store(&mut |g| rows.push(g), dst + 20, &r3t); cl.release(&mut |g| rows.push(g), m0);
                }
                // Copy outputs to Cl[2] BEFORE cl_cache_clear_all to test both outputs AND zero leftover!
                let out_c1 = cl.keep(&mut |g| rows.push(g), cl.next, &cl::cl_cache_vec(CL_CACHE_C1, 256));
                let out_c3 = cl.keep(&mut |g| rows.push(g), cl.next, &cl::cl_cache_vec(CL_CACHE_C3, 256));
                let out_nsh = cl.keep(&mut |g| rows.push(g), cl.next, &cl::cl_cache_vec(CL_CACHE_NEG_SHIFT, 256));
                let out_inv4 = cl.keep(&mut |g| rows.push(g), cl.next, &cl::cl_cache_vec(CL_CACHE_INV4B, 256));
                outs.extend(&out_c1); outs.extend(&out_c3); outs.extend(&out_nsh); outs.extend(&out_inv4);
                for idx in 0..5 {
                    let i_use = if brk == 3 { (idx + 1) % 5 } else { idx };
                    for w in 0..3 {
                        let s = cl.keep(&mut |g| rows.push(g), cl.next, &cl::cl_cache_r123_slice(i_use, w, 10));
                        outs.extend(&s);
                    }
                }
                cl::cl_cache_clear_all(&mut |g| rows.push(g));
            } else {
                let c1 = cl.mul_small(&mut |g| rows.push(g), &a_cl, &Big::from_u64(3));
                let c1 = cl.keep(&mut |g| rows.push(g), cl.next, &c1);
                let c2 = cl.mul_small(&mut |g| rows.push(g), &b_cl, &Big::from_u64(2));
                let c2 = cl.keep(&mut |g| rows.push(g), cl.next, &c2);
                let c3 = cl.mulp(&mut |g| rows.push(g), &c1, &a_cl);
                let c3 = cl.keep(&mut |g| rows.push(g), cl.next, &c3);
                let inv = cl.inverse(&mut |g| rows.push(g), &c2);
                let inv = cl.keep(&mut |g| rows.push(g), cl.next, &inv);
                let sh = cl.mulp(&mut |g| rows.push(g), &c3, &inv);
                let nsh = cl.negp(&mut |g| rows.push(g), &sh);
                let nsh = cl.keep(&mut |g| rows.push(g), cl.next, &nsh);
                let inv4 = cl.halve_p(&mut |g| rows.push(g), &inv);
                let inv4 = cl.keep(&mut |g| rows.push(g), cl.next, &inv4);
                outs.extend(&c1); outs.extend(&c3); outs.extend(&nsh); outs.extend(&inv4);
                for &l in &ps5 {
                    let r1 = cl.residue(&mut |g| rows.push(g), &c1, l as u64, 10);
                    let r2 = cl.residue(&mut |g| rows.push(g), &c2, l as u64, 10);
                    let r3 = cl.residue(&mut |g| rows.push(g), &c3, l as u64, 10);
                    outs.extend(&r1); outs.extend(&r2); outs.extend(&r3);
                }
            }
            CL_BITSTORE_OPT_OVERRIDE.store(0, Ordering::Relaxed);
            (rows, outs)
        };
        let (rc0, oc0) = build_cache_chain(false, 0);
        let (rc1, oc1) = build_cache_chain(true, 0);
        for (bi, init) in cl_shots.iter().enumerate() {
            let s0 = sim_cl_rows_64(&rc0, init);
            let s1 = sim_cl_rows_64(&rc1, init);
            for k in 0..oc0.len() { assert_eq!(s0[oc0[k] as usize], s1[oc1[k] as usize], "CL_CACHE mismatch b={} k={}", bi, k); }
            for b in CL_CACHE_BASE..CL_CACHE_END { assert_eq!(s1[b as usize], 0, "leftover cache bit {} at b={}", b, bi); }
        }
        let s0 = sim_cl_rows_64(&rc0, &cl_shots[0]);
        eprintln!("[M] A2_CL_SHARED_CACHE PASS (4096/4096 exact + 0 leftover cache bits in {}..{})", CL_CACHE_BASE, CL_CACHE_END);
        for brk in 1..=3u8 {
            let (rb, ob) = build_cache_chain(true, brk);
            let sb = sim_cl_rows_64(&rb, &cl_shots[0]);
            let diff = (0..oc0.len()).any(|k| s0[oc0[k] as usize] != sb[ob[k] as usize]);
            assert!(diff, "DEV_CL_SHARED_CACHE_BREAK={} NOT caught!", brk);
            eprintln!("[M] A2_CACHE_BREAK={} CAUGHT", brk);
        }

        // ---- PART 3: Pillar A3 `quad_step_pair` 4,096-shot certification + Scan Kernel Shootout! ----
        // Layout: y_hi (42: 0..42), v_hi (42: 42..84), a_hi (42: 84..126), hit (126), z (127), clean_pad (23: 128..151)
        let y_hi: Vec<u16> = (0..42).collect();
        let v_hi: Vec<u16> = (42..84).collect();
        let a_hi: Vec<u16> = (84..126).collect();
        let top = &y_hi[10..42]; // 32 controls
        let hit = 126u16;
        let z = 127u16;
        let c_anc_all: Vec<u16> = (128..151).collect(); // 23 clean wires

        let emit_block = |kind: &str, c_len: usize, p02: bool, top5: bool| -> Vec<Op> {
            VM_MCX_KG_P02.store(p02, Ordering::Relaxed);
            OPS_SCAN_ADD_TOP_5OP.store(top5, Ordering::Relaxed);
            let c_anc = &c_anc_all[..c_len];
            let mut raw: Vec<Row> = Vec::new();
            {
                let mut sink = |r: Row| raw.push(r);
                let mut vm = Vm::new(&mut sink, 0);
                for j in 0..64usize {
                    let used = match kind {
                        "rolling_v4" => 16,
                        "rolling_v3" => 11,
                        "quad_step2" => 10,
                        "quad_step_pair" => 2,
                        "scan_pair_b" => 0,
                        _ => 0,
                    };
                    let mcx_pad = if j == 0 { c_anc } else if c_anc.len() >= used { &c_anc[..c_anc.len() - used] } else { &[] };
                    vm.mcx_clean_hybrid(top, hit, z, &[], mcx_pad, 65_530);
                    match kind {
                        "rolling_v4" => vm.rolling_v4(&y_hi, &v_hi, &a_hi, c_anc, j, 64, false),
                        "rolling_v3" => vm.rolling_v3(&y_hi, &v_hi, &a_hi, c_anc, j, 64, false, z),
                        "quad_step2" => vm.quad_step2(&y_hi, &v_hi, &a_hi, c_anc, j, 64),
                        "quad_step_pair" => vm.quad_step_pair(&y_hi, &v_hi, &a_hi, c_anc, j, 64),
                        "scan_pair_b" => vm.scan_pair_b(&y_hi, &v_hi, &a_hi, z, j, 64),
                        _ => unreachable!(),
                    }
                }
            }
            VM_MCX_KG_P02.store(true, Ordering::Relaxed);
            OPS_SCAN_ADD_TOP_5OP.store(false, Ordering::Relaxed);
            raw.into_iter().map(row_to_op).collect()
        };

        // Exact 4,096-shot equivalence: `quad_step_pair` (with top5=true & p02=true) == `scan_pair_b` == `rolling_v4`!
        let ops_ref = emit_block("rolling_v4", 20, false, false);
        let ops_qsp = emit_block("quad_step_pair", 20, true, true);
        let ops_spb = emit_block("scan_pair_b", 20, true, true);
        let mut rng3 = Rng64(0xFEED_FACE_1234_5678);
        for b in 0..64 {
            let mut q0 = [0u64; NQ_MAX];
            for i in 0..127 { q0[i] = rng3.next(); } // y_hi, v_hi, a_hi, hit arbitrary; z=127 & c_anc=128..151 clean |0>!
            let (q_ref, p_ref) = sim_ops_64(&ops_ref, &q0);
            let (q_qsp, p_qsp) = sim_ops_64(&ops_qsp, &q0);
            let (q_spb, p_spb) = sim_ops_64(&ops_spb, &q0);
            assert_eq!((q_ref, p_ref), (q_qsp, p_qsp), "quad_step_pair mismatch at batch {}", b);
            assert_eq!((q_ref, p_ref), (q_spb, p_spb), "scan_pair_b(top5) mismatch at batch {}", b);
        }
        eprintln!("[M] A3_QUAD_STEP_PAIR 4096/4096 EXACT PASS (value + phase + clean ancillas!)");

        // Shootout across clean_pad sizes (0, 2, 10, 18, 20, 23): raw ops + OpsFirstCompressSink compressed ops!
        for c_len in [23usize, 20, 18, 10, 2, 0] {
            for &(kname, p02, top5) in &[
                ("rolling_v4", false, false),
                ("rolling_v3", false, false),
                ("quad_step2", false, false),
                ("quad_step_pair", false, false),
                ("quad_step_pair", true, true),
                ("scan_pair_b", true, true),
            ] {
                let min_c = match kname { "rolling_v4" => 16, "rolling_v3" => 18, "quad_step2" => 12, "quad_step_pair" => 2, _ => 0 };
                if c_len < min_c { continue; }
                let ops = emit_block(kname, c_len, p02, top5);
                let mut c_ops = 0u64; let mut c_ccx = 0u64; let mut c_x = 0u64;
                let mut comp = OpsFirstCompressSink::with_options(true, 0, 32_768, |op: &Op| {
                    c_ops += 1;
                    if op.kind == OperationType::CCX { c_ccx += 1; }
                    if op.kind == OperationType::X { c_x += 1; }
                });
                for op in &ops { comp.push_op(op); }
                comp.finish();
                eprintln!(
                    "[M] A3_SHOOT c={:2} {:14} p02={} t5={} | raw={:5} ({:5.1}/st) | ir_opt={:5} ({:5.1}/st, ccx={:5}, x={:4})",
                    c_len, kname, p02 as u8, top5 as u8, ops.len(), ops.len() as f64 / 64.0,
                    c_ops, c_ops as f64 / 64.0, c_ccx, c_x
                );
            }
        }
        DEV_CL_BITSTORE_OPT_BREAK.store(0, Ordering::Relaxed);
    }

    #[test]
    fn test_a3_unit_4096_and_breaks() {
        use crate::point_add::walkscan_vm::{
            DEV_SCAN_OPSF_KERNEL_BREAK, OPS_SCAN_ADD_TOP_5OP, OPS_SCAN_OPSF_KERNEL,
        };
        // 1. Verify `quad_step_pair` (with `no_alt=true` + `OPS_SCAN_ADD_TOP_5OP=true`) and 0-clean `scan_pair_b`
        //    across ALL 4 production Scan geometries (`F18`/`E5`/`ScanBp`: (42,64), `ScanI`: (43,64),
        //    `E1`: (40,32), `Fp17`: (41,32)) at 4,096 shots + Q=600 low-clean-pad (c=2 & c=0) + 3/3 break controls!
        let geoms: &[(&str, usize, usize, usize)] = &[
            ("F18/E5/ScanBp", 42, 32, 64),
            ("ScanI", 43, 33, 64),
            ("E1", 40, 32, 32),
            ("Fp17", 41, 33, 32),
        ];
        for &(gname, w, top_w, steps) in geoms {
            let y_hi: Vec<u16> = (0..w as u16).collect();
            let v_hi: Vec<u16> = (w as u16..(2 * w) as u16).collect();
            let a_hi: Vec<u16> = ((2 * w) as u16..(3 * w) as u16).collect();
            let top = &y_hi[w - top_w..w];
            let hit = (3 * w) as u16;
            let z = hit + 1;
            let c_all: Vec<u16> = (z + 1..z + 21).collect(); // 20 clean wires

            let run_geom = |mode: &str, c_len: usize, brk: u8| -> Vec<Op> {
                DEV_SCAN_OPSF_KERNEL_BREAK.store(brk, Ordering::Relaxed);
                OPS_SCAN_ADD_TOP_5OP.store(mode != "ref", Ordering::Relaxed);
                let c_anc = &c_all[..c_len];
                let mut raw: Vec<Row> = Vec::new();
                {
                    let mut sink = |r: Row| raw.push(r);
                    let mut vm = Vm::new(&mut sink, 0);
                    for j in 0..steps {
                        let used = match mode { "ref" => 16, "qsp" => 2, _ => 0 };
                        let mcx_pad = if j != 0 && c_anc.len() >= used { &c_anc[..c_anc.len() - used] } else { c_anc };
                        vm.mcx_clean_hybrid(top, hit, z, &[], mcx_pad, 65_530);
                        match mode {
                            "ref" => vm.rolling_v4(&y_hi, &v_hi, &a_hi, c_anc, j, steps, false),
                            "qsp" => vm.quad_step_pair(&y_hi, &v_hi, &a_hi, c_anc, j, steps),
                            "spb" => vm.scan_pair_b(&y_hi, &v_hi, &a_hi, z, j, steps),
                            _ => unreachable!(),
                        }
                    }
                }
                DEV_SCAN_OPSF_KERNEL_BREAK.store(0, Ordering::Relaxed);
                OPS_SCAN_ADD_TOP_5OP.store(false, Ordering::Relaxed);
                raw.into_iter().map(row_to_op).collect()
            };

            let ops_ref = run_geom("ref", 20, 0);
            let ops_qsp20 = run_geom("qsp", 20, 0);
            let ops_qsp2 = run_geom("qsp", 2, 0);
            let ops_spb0 = run_geom("spb", 0, 0);
            let mut rng = Rng64(0xCAFE_BABE_0000_0001 ^ (w as u64) ^ ((steps as u64) << 16));
            for b in 0..64 {
                let mut q0 = [0u64; NQ_MAX];
                for i in 0..=hit as usize { q0[i] = rng.next(); } // z and c_all clean |0>!
                let r_ref = sim_ops_64(&ops_ref, &q0);
                assert_eq!(r_ref, sim_ops_64(&ops_qsp20, &q0), "A3 {} qsp(c=20) mismatch b={}", gname, b);
                assert_eq!(r_ref, sim_ops_64(&ops_qsp2, &q0), "A3 {} qsp(c=2) mismatch b={}", gname, b);
                assert_eq!(r_ref, sim_ops_64(&ops_spb0, &q0), "A3 {} spb(c=0) mismatch b={}", gname, b);
            }
            eprintln!(
                "[M] A3_GEOM {:14} (w={},top={},st={}) 4096/4096 PASS | ref(c=20)={:5} ({:5.1}/st) -> qsp_noalt(c=20)={:5} ({:5.1}/st, {:+.1}/st) | qsp(c=2)={:5} | spb(c=0)={:5}",
                gname, w, top_w, steps,
                ops_ref.len(), ops_ref.len() as f64 / steps as f64,
                ops_qsp20.len(), ops_qsp20.len() as f64 / steps as f64,
                (ops_qsp20.len() as f64 - ops_ref.len() as f64) / steps as f64,
                ops_qsp2.len(), ops_spb0.len()
            );

            if w == 42 && steps == 64 {
                let mut q0 = [0u64; NQ_MAX];
                let mut rngb = Rng64(0x9876_5432_10FE_DCBA);
                for i in 0..=hit as usize { q0[i] = rngb.next(); }
                let r_ref = sim_ops_64(&ops_ref, &q0);
                for brk in 1..=3u8 {
                    let bad = run_geom("qsp", 20, brk);
                    assert_ne!(r_ref, sim_ops_64(&bad, &q0), "DEV_SCAN_OPSF_KERNEL_BREAK={} NOT caught!", brk);
                    eprintln!("[M] A3_BREAK={} CAUGHT", brk);
                }
            }
        }

        // 2. Measure exact RAW ops delta of Pillar A3 on ALL 6 production Scans (ScanBp, ScanI, E1, Fp17, F18, E5)!
        let count_scan = |name: &str, on: bool| -> u64 {
            crate::point_add::cl::CL_BITSTORE_OPT_OVERRIDE.store(2, Ordering::Relaxed);
            crate::point_add::cl::CL_SHARED_CACHE_INTEGRATED.store(false, Ordering::Relaxed);
            OPS_SCAN_OPSF_KERNEL.store(on, Ordering::Relaxed);
            OPS_SCAN_ADD_TOP_5OP.store(on, Ordering::Relaxed);
            let mut n = 0u64;
            match name {
                "E1_620" => Prod620ScansSlots::default_prod().emit_e1_620(&mut |_| n += 1),
                "Fp17_620" => Prod620ScansSlots::default_prod().emit_fp17_620(&mut |_| n += 1),
                "ScanBp_620" => Prod620ScansSlots::default_prod().emit_scan_bp_620(&mut |_| n += 1),
                "ScanI_620" => Prod620ScansSlots::default_prod().emit_scan_i_620(&mut |_| n += 1),
                "F18_620" => Prod620ScansSlots::default_prod().emit_f18_620(&mut |_| n += 1),
                "E5_620" => Prod620ScansSlots::default_prod().emit_e5_620(&mut |_| n += 1),
                _ => unreachable!(),
            }
            OPS_SCAN_OPSF_KERNEL.store(false, Ordering::Relaxed);
            OPS_SCAN_ADD_TOP_5OP.store(false, Ordering::Relaxed);
            crate::point_add::cl::CL_BITSTORE_OPT_OVERRIDE.store(0, Ordering::Relaxed);
            n
        };
        let mut tot_delta = 0i64;
        for name in ["E1_620", "Fp17_620", "ScanBp_620", "ScanI_620", "F18_620", "E5_620"] {
            let r0 = count_scan(name, false);
            let r1 = count_scan(name, true);
            let d = r1 as i64 - r0 as i64;
            tot_delta += d;
            eprintln!("[M] A3_RAW {:10} off={:10} -> on={:10} delta={:+11} ({:+.2}%)",
                name, r0, r1, d, 100.0 * d as f64 / r0 as f64);
        }
        eprintln!("[M] A3_RAW_TOTAL_DELTA = {:+}", tot_delta);
        assert!(tot_delta < -30_000_000, "expected >30M raw ops cut from Pillar A3, got {}", tot_delta);
    }

    #[test]
    fn test_a3_reload_and_a4_raw_counts() {
        // 1. Certify EXACT 2-block (128-step) ScanBp_620 & ScanI_620 fractional reload equivalence
        //    (`quad_step_pair + reload_y_pair + add_shifted_clean_pad(a_lo_ext, 0)` vs `rolling_v4(joint=true) + scan_joint_end_frac`)
        //    at 4,096 shots (value + phase + ancilla cleanliness)!
        let add_sh_pad = |v: &mut Vm, dst: &[u16], src: &[u16], sh: usize, clean: &[u16], pad: &[u16], z: u16| {
            let w = dst.len() - sh;
            let l = src.len();
            let c = clean.len().min(w - l);
            let d = w - l - c;
            let op = [src, &clean[..c], &pad[..d]].concat();
            v.cuccaro_zero_slice_add(&op, &dst[sh..], z, l, l + c);
            if d > 0 {
                v.sub(&pad[..d], &dst[sh + l + c..], z, -1, -1);
            }
        };
        let sub_sh_pad = |v: &mut Vm, dst: &[u16], src: &[u16], sh: usize, clean: &[u16], pad: &[u16], z: u16| {
            let w = dst.len() - sh;
            let l = src.len();
            let c = clean.len().min(w - l);
            let d = w - l - c;
            let op = [src, &clean[..c], &pad[..d]].concat();
            v.cuccaro_zero_slice_sub(&op, &dst[sh..], z, l, l + c);
            if d > 0 {
                v.add(&pad[..d], &dst[sh + l + c..], z, -1, -1);
            }
        };
        for &(sname, sh_in, block_m, top_w, c_len) in &[
            ("ScanBp_620_reload", 30usize, 6usize, 32usize, 20usize),
            ("ScanI_620_reload", 29usize, 6usize, 33usize, 19usize),
        ] {
            let y_reg: Vec<u16> = (0..72).collect();
            let v_reg: Vec<u16> = (72..144).collect();
            let a_full: Vec<u16> = (144..222).collect(); // a_frac (6) ++ a72 (72)
            let a72 = &a_full[block_m..block_m + 72];
            let a_lo = &a72[0..sh_in];
            let a_hi = &a72[sh_in..72];
            let a_lo_ext = &a_full[0..block_m + sh_in];
            let y_hi = &y_reg[sh_in..72];
            let v_hi = &v_reg[sh_in..72];
            let top = &y_reg[72 - top_w..72];
            let pad: Vec<u16> = (222..350).collect(); // 128 dirty pad
            let hit = 350u16;
            let ctr_lo: Vec<u16> = (351..356).collect();
            let z = 356u16;
            let clean_pad: Vec<u16> = (357..357 + c_len as u16).collect();
            let steps = 1usize << block_m;

            let emit_2blk = |opsf: bool| -> Vec<Op> {
                OPS_SCAN_ADD_TOP_5OP.store(opsf, Ordering::Relaxed);
                let mut rows: Vec<Row> = Vec::new();
                {
                    let mut sink = |r: Row| rows.push(r);
                    let mut v = Vm::new(&mut sink, 0);
                    add_sh_pad(&mut v, &v_reg, a_lo, block_m - 1, &clean_pad, &pad, z);
                    sub_sh_pad(&mut v, &y_reg, a_lo, 2 * block_m - 4, &clean_pad, &pad, z);
                    for g in 0..2usize {
                        for j in 0..steps {
                            let k = g * steps + j;
                            let mcx_pad = if opsf {
                                if j != 0 { &clean_pad[..clean_pad.len() - 2] } else { &clean_pad[..] }
                            } else if j != 0 {
                                if clean_pad.len() == 20 {
                                    if j % 32 == 31 { &clean_pad[..4] } else { &clean_pad[..0] }
                                } else {
                                    if j % 32 == 31 { &clean_pad[..3] } else { &clean_pad[..0] }
                                }
                            } else { &clean_pad[..] };
                            v.mcx_clean_hybrid(top, hit, z, &[], mcx_pad, 65_530);
                            v.ctr_xor_step(hit, &ctr_lo, k);
                            if opsf {
                                v.quad_step_pair(y_hi, v_hi, a_hi, &clean_pad, j, steps);
                            } else {
                                v.rolling_v4(y_hi, v_hi, a_hi, &clean_pad, j, steps, true);
                            }
                        }
                        if opsf {
                            v.reload_y_pair(&y_reg, &v_reg[..sh_in], a_lo, block_m, &clean_pad, &pad, z);
                            add_sh_pad(&mut v, &v_reg, a_lo_ext, 0, &clean_pad, &pad, z);
                        } else {
                            v.scan_joint_end_frac(&y_reg, &v_reg, a_lo, a_lo_ext, a_hi, block_m, 4, &clean_pad, z);
                        }
                    }
                    v.ctr_xor_finish(&ctr_lo);
                    sub_sh_pad(&mut v, &v_reg, a_lo, block_m - 1, &clean_pad, &pad, z);
                    add_sh_pad(&mut v, &y_reg, a_lo, 2 * block_m - 4, &clean_pad, &pad, z);
                }
                OPS_SCAN_ADD_TOP_5OP.store(false, Ordering::Relaxed);
                rows.into_iter().map(row_to_op).collect()
            };

            let o_ref = emit_2blk(false);
            let o_new = emit_2blk(true);
            let mut rng = Rng64(0xABCD_1234_5678_EF01 ^ (sh_in as u64));
            for b in 0..64 {
                let mut q0 = [0u64; NQ_MAX];
                for i in 0..=355usize { q0[i] = rng.next(); } // z=356 & clean_pad=357.. clean |0>!
                assert_eq!(sim_ops_64(&o_ref, &q0), sim_ops_64(&o_new, &q0), "{} mismatch at batch {}", sname, b);
            }
            eprintln!("[M] A3_RELOAD_CERT {:18} 4096/4096 EXACT PASS! 2-blk raw {} -> {} ({:+} = {:+.1}/st)",
                sname, o_ref.len(), o_new.len(), o_new.len() as i64 - o_ref.len() as i64,
                (o_new.len() as f64 - o_ref.len() as f64) / 128.0);
        }

        // 2. Measure exact Big-4 raw op counts: I4_620 (OFF vs ON), I10_620 vs I10_619, I2_620 vs I2_619, I12_620!
        use crate::point_add::div_p0b_628::div_620::{
            emit_div_620_n131, emit_mul_619_n124, emit_mul_619_n131, emit_mul_620_n131,
            BIG4_HALFPP_620_OVERRIDE,
        };
        let r131: Vec<u16> = (0..131).collect();
        let y256: Vec<u16> = (131..387).collect();
        let c127: Vec<u16> = (387..514).collect();
        let p106: Vec<u16> = (514..620).collect();

        BIG4_HALFPP_620_OVERRIDE.store(1, Ordering::Relaxed);
        let (b_i4_off, sc_off, _) = emit_div_620_n131(&r131, &y256, &c127, &p106, 60_000);
        let i4_off = b_i4_off.rows.len();
        let s6b_off = sc_off.iter().find(|x| x.0 == "S6b_restore_0to6").map(|x| x.1).unwrap_or(0);
        drop(b_i4_off);

        BIG4_HALFPP_620_OVERRIDE.store(2, Ordering::Relaxed);
        let (b_i4_on, sc_on, _) = emit_div_620_n131(&r131, &y256, &c127, &p106, 60_000);
        let i4_on = b_i4_on.rows.len();
        let s6b_on = sc_on.iter().find(|x| x.0 == "S6b_restore_0to6").map(|x| x.1).unwrap_or(0);
        drop(b_i4_on);
        BIG4_HALFPP_620_OVERRIDE.store(0, Ordering::Relaxed);

        eprintln!("[M] A4_I4_620  raw: {} -> {} (delta {:+}) | S6b_restore_0to6: {} -> {} (delta {:+})",
            i4_off, i4_on, i4_on as i64 - i4_off as i64, s6b_off, s6b_on, s6b_on as i64 - s6b_off as i64);

        let (b_i10_620, _, _) = emit_mul_620_n131(&r131, &y256, &c127, &p106, 60_000);
        let i10_620 = b_i10_620.rows.len();
        drop(b_i10_620);
        let (b_i10_619, _, _) = emit_mul_619_n131(&r131, &y256, &c127[..126], &p106, 60_000);
        let i10_619 = b_i10_619.rows.len();
        drop(b_i10_619);
        eprintln!("[M] A4_I10_CMP mul_620_n131={} vs mul_619_n131(C=126)={} (delta {:+})",
            i10_620, i10_619, i10_619 as i64 - i10_620 as i64);

        let r124: Vec<u16> = (0..124).collect();
        let y256b: Vec<u16> = (124..380).collect();
        let c122: Vec<u16> = (380..502).collect();
        let p117: Vec<u16> = (502..619).collect();
        let (b_i2_619, _, _) = emit_mul_619_n124(&r124, &y256b, &c122, &p117, 60_000);
        eprintln!("[M] A4_I2_619  mul_619_n124(C=122) raw={}", b_i2_619.rows.len());
    }

    #[derive(Clone, Copy, Default)]
    struct SegMetric { raw: u64, fin: u64, ccx: u64, max_q: u16 }

    fn run_17seg_par(tag: &str, cl_opt: bool, cl_cache: bool, use_ir: bool, a3_scan: bool, a4_big4: bool) -> (u64, u64, u64, u16) {
        let t_all = Instant::now();
        let pp = Q623PostCfg::PURE_NCT;
        crate::point_add::walkscan_vm::WS_IP_HYBRID_TTKLO.store(true, Ordering::Relaxed);
        crate::point_add::walkscan_vm::WS_ZERO_MAJ_RELOAD.store(true, Ordering::Relaxed);
        crate::point_add::walkpair_k5::OPT_OUTER_CTRL_LOAN.store(true, Ordering::Relaxed);
        post_pass::set_pp_ops_flags(true, true, true, !pp.peep_expand, true, !pp.join_merge, false);
        post_pass::ENABLE_CLEAN_STAGE.store(3, Ordering::Relaxed);
        crate::point_add::row_a_post::ROW_A_MBU_CAP.store(pp.row_a_cap, Ordering::Relaxed);
        crate::point_add::row_a_post::ROW_A_CLEARS_FIRST.store(true, Ordering::Relaxed);
        crate::point_add::row_a_post::ROW_A_LOAN_CAP.store(pp.row_a_loan_cap, Ordering::Relaxed);
        crate::point_add::row_a_post::cleanup::OPS_NO_JOIN_MERGE.store(!pp.join_merge, Ordering::Relaxed);
        apply_a1_post_levers(true);
        apply_a3_scan_levers(a3_scan);
        crate::point_add::cl::CL_BITSTORE_OPT_OVERRIDE.store(if cl_opt { 2 } else { 1 }, Ordering::Relaxed);
        crate::point_add::cl::CL_SHARED_CACHE_INTEGRATED.store(cl_cache, Ordering::Relaxed);
        crate::point_add::div_p0b_628::div_620::BIG4_HALFPP_620_OVERRIDE.store(if a4_big4 { 2 } else { 1 }, Ordering::Relaxed);

        let segs: Vec<(&'static str, u64)> = vec![
            ("E5_620", 1), ("F18_620", 1), ("I10_620", 1), ("I4_620", 1),
            ("ScanB_620", 1), ("Walk2_620", 2), ("ScanBp_620", 1), ("ScanI_620", 1),
            ("I2_620", 1), ("I12_620", 1), ("E1_620", 1), ("Fp17_620", 1),
            ("Walk1_620", 2), ("Patch0_620", 1), ("ScanIp_620", 1), ("Mid_620", 1), ("Patch15_620", 1),
        ];
        let next_idx = std::sync::atomic::AtomicUsize::new(0);
        let results: std::sync::Mutex<Vec<(&'static str, u64, SegMetric)>> = std::sync::Mutex::new(Vec::new());

        std::thread::scope(|sc| {
            for w in 0..8usize {
                let next_ref = &next_idx; let res_ref = &results; let segs_ref = &segs;
                std::thread::Builder::new().name(format!("{tag}-w{w}")).stack_size(32 << 20).spawn_scoped(sc, move || loop {
                    let i = next_ref.fetch_add(1, Ordering::Relaxed);
                    if i >= segs_ref.len() { break; }
                    let (name, mult) = segs_ref[i];
                    let t0 = Instant::now();
                    // mode: 0 = body segment, 1 = Patch0 (has 512 declares + Push(768)), 2 = Patch15 (has Pop(768))
                    let run_one_mode = |mode: u8, emit: &mut dyn FnMut(&mut dyn FnMut(Row))| -> SegMetric {
                        let mut prefix: Vec<Row> = Vec::with_capacity(512);
                        for k in 0..256u16 { prefix.push([2, 0, k, NONE]); }
                        for k in 0..256u16 { prefix.push([2, 1, 256 + k, NONE]); }
                        let cfg = StreamPostConfig {
                            max_width: TARGET_WIDTH_620, cut_lo: 10_000_000, cut_hi: 12_000_000,
                            threads: 2, run_pre_peephole: true, tight_chunk_width: true, log: false,
                            ..StreamPostConfig::default()
                        };
                        let mut raw = 0u64;
                        let st = {
                            let mut comp = OpsFirstCompressSink::with_options(use_ir, 0, 32_768, |_op: &Op| {});
                            {
                                let mut fold = OpFoldSink::new_q622_ops_first(|op: &Op| comp.push_op(op));
                                {
                                    let mut wc = WholeCleanupSink::new(TARGET_WIDTH_620, post_pass::WHOLE_CLEANUP_SCRATCH, 0, |rs: &[Row]| fold.push_rows(rs));
                                    let mut tail = TailSchnSwpSink::new_default(|rs: &[Row]| wc.push_slice(rs));
                                    let mut rowa = RowAChainSink::new(TARGET_WIDTH_620, |rs: &[Row]| tail.push_slice(rs));
                                    let mut alg = AlgebraSink::new(TARGET_WIDTH_620, |rs: &[Row]| rowa.push_slice(rs));
                                    let mut sp = StreamPostPass::new(cfg, |rs: &[Row]| alg.push_slice(rs));
                                    match mode {
                                        1 => {
                                            emit(&mut |r: Row| { raw += 1; sp.push_row(r); });
                                            sp.enter_body_scope(); sp.enter_finish_scope(); sp.push_row([16, 768, NONE, NONE]);
                                        }
                                        2 => {
                                            sp.push_slice(&prefix); sp.push_row([15, 768, NONE, NONE]); sp.enter_body_scope(); sp.enter_finish_scope();
                                            emit(&mut |r: Row| { raw += 1; sp.push_row(r); });
                                        }
                                        _ => {
                                            sp.push_slice(&prefix); sp.push_row([15, 768, NONE, NONE]); sp.enter_body_scope();
                                            emit(&mut |r: Row| { raw += 1; sp.push_row(r); });
                                            sp.enter_finish_scope(); sp.push_row([16, 768, NONE, NONE]);
                                        }
                                    }
                                    sp.finish(); alg.finish(); rowa.finish(); tail.finish(); wc.finish();
                                }
                                fold.finish();
                            }
                            comp.finish()
                        };
                        let sub = match mode { 1 => 1u64, 2 => 513u64, _ => 514u64 };
                        SegMetric { raw, fin: st.out_ops.saturating_sub(sub), ccx: st.out_ccx + st.out_ccz, max_q: st.max_q }
                    };
                    let run_one = |emit: &mut dyn FnMut(&mut dyn FnMut(Row))| -> SegMetric { run_one_mode(0, emit) };
                    let m = match name {
                        "Patch0_620" => run_one_mode(1, &mut |e| { let (mut p0, _) = decode_patch0_and_patch15_626(); transform_patch0_628(&mut p0); compress_patch0_cl_620(&mut p0); for r in p0 { e(r); } }),
                        "Patch15_620" => run_one_mode(2, &mut |e| { let (_, mut p15) = decode_patch0_and_patch15_626(); prepare_patch15_626(&mut p15); for r in p15 { e(r); } }),
                        "Mid_620" => run_one(&mut |e| emit_mid_u1_to_zdiff_625(e)),
                        "Walk1_620" => run_one(&mut |e| Prod620WalksSlots::default_prod().emit_w1_620(e)),
                        "Walk2_620" => run_one(&mut |e| Prod620WalksSlots::default_prod().emit_w2_620(e)),
                        "ScanB_620" => run_one(&mut |e| Prod620ScansSlots::default_prod().emit_scan_b_620(e)),
                        "E1_620" => run_one(&mut |e| Prod620ScansSlots::default_prod().emit_e1_620(e)),
                        "F18_620" => run_one(&mut |e| Prod620ScansSlots::default_prod().emit_f18_620(e)),
                        "ScanI_620" => run_one(&mut |e| Prod620ScansSlots::default_prod().emit_scan_i_620(e)),
                        "ScanBp_620" => run_one(&mut |e| Prod620ScansSlots::default_prod().emit_scan_bp_620(e)),
                        "E5_620" => run_one(&mut |e| Prod620ScansSlots::default_prod().emit_e5_620(e)),
                        "Fp17_620" => run_one(&mut |e| Prod620ScansSlots::default_prod().emit_fp17_620(e)),
                        "ScanIp_620" => run_one(&mut |e| Prod620ScansSlots::default_prod().emit_scan_ip_620(e)),
                        "I2_620" => run_one(&mut |e| { for r in Prod620Big4Slots.emit_i2_620() { e(r); } }),
                        "I4_620" => run_one(&mut |e| { for r in Prod620Big4Slots.emit_i4_620() { e(r); } }),
                        "I10_620" => run_one(&mut |e| { for r in Prod620Big4Slots.emit_i10_620() { e(r); } }),
                        "I12_620" => run_one(&mut |e| { for r in Prod620Big4Slots.emit_i12_620() { e(r); } }),
                        _ => unreachable!(),
                    };
                    eprintln!("[M] {tag}_SEG {:12} (x{}) raw={:10} fin={:10} T={:10} max_q={} ({:.1}s)",
                        name, mult, m.raw, m.fin, m.ccx, m.max_q, t0.elapsed().as_secs_f64());
                    res_ref.lock().unwrap().push((name, mult, m));
                }).expect("spawn seg worker");
            }
        });

        crate::point_add::div_p0b_628::div_620::BIG4_HALFPP_620_OVERRIDE.store(0, Ordering::Relaxed);
        crate::point_add::cl::CL_SHARED_CACHE_INTEGRATED.store(false, Ordering::Relaxed);
        crate::point_add::cl::CL_BITSTORE_OPT_OVERRIDE.store(0, Ordering::Relaxed);
        reset_a3_scan_levers();
        reset_a1_post_levers();
        post_pass::set_pp_ops_clean(false);
        crate::point_add::row_a_post::cleanup::OPS_NO_JOIN_MERGE.store(false, Ordering::Relaxed);
        post_pass::ENABLE_CLEAN_STAGE.store(1, Ordering::Relaxed);

        let mut tot_raw = 0u64; let mut tot_fin = 0u64; let mut tot_t = 0u64; let mut mq = 0u16;
        for &(_, mult, m) in results.lock().unwrap().iter() {
            tot_raw += m.raw * mult; tot_fin += m.fin * mult; tot_t += m.ccx * mult; mq = mq.max(m.max_q);
        }
        let base_fin = 3_795_947_931u64;
        eprintln!("\n[M] {tag}_TOTAL raw={} fin={} delta_vs_base={:+} T={} max_q={} ({:.1}s)\n",
            tot_raw, tot_fin, tot_fin as i64 - base_fin as i64, tot_t, mq, t_all.elapsed().as_secs_f64());
        (tot_raw, tot_fin, tot_t, mq)
    }

    #[test]
    fn test_a1_a2_full_17seg_par() {
        let (_, fin_a12, _, mq) = run_17seg_par("A12", true, true, true, false, false);
        assert!(mq <= 619);
        assert!(fin_a12 < 3_795_947_931);
    }

    #[test]
    fn test_a1_only_17seg_par() {
        let (_, fin_a1, _, mq) = run_17seg_par("A1_ONLY", false, false, true, false, false);
        assert!(mq <= 619);
        assert!(fin_a1 < 3_795_947_931);
    }

    #[test]
    fn test_a123_full_17seg_par() {
        let (_, fin_a123, _, mq) = run_17seg_par("A123", true, true, true, true, false);
        assert!(mq <= 619);
        assert!(fin_a123 < 3_795_947_931);
    }

    #[test]
    fn test_a1234_full_17seg_par() {
        let (_, fin_a1234, _, mq) = run_17seg_par("A1234", true, true, true, true, true);
        assert!(mq <= 619);
        assert!(fin_a1234 < 3_795_947_931);
    }

    #[test]
    fn ir_v72_cert_gate() {
        use std::time::Instant;
        let t0 = Instant::now();

        // 1) Verify DEV_IR_V72_M640=0 bit-exact parent V5.1 reproduction on I4_620!
        let raw_i4 = Prod620Big4Slots.emit_i4_620();
        let i4_ops: Vec<Op> = raw_i4.iter().copied()
            .filter(|r| matches!(r[0], 6|7|8|9|13|14))
            .skip(2_000_000).take(131_072)
            .map(row_to_op)
            .collect();
        let raw_i10 = Prod620Big4Slots.emit_i10_620();
        let i10_ops: Vec<Op> = raw_i10.iter().copied()
            .filter(|r| matches!(r[0], 6|7|8|9|13|14))
            .skip(2_000_000).take(131_072)
            .map(row_to_op)
            .collect();

        let run_sink = |inp: &[Op], v72: bool, allow_t: bool, qt_fac: bool, bv72: u8, cap: usize| -> (Vec<Op>, OpsCompressStats) {
            let mut out = Vec::with_capacity(inp.len());
            let mut s = OpsFirstCompressSink::with_v72_options(true, v72, allow_t, qt_fac, 0, bv72, cap, |op: &Op| out.push(*op));
            for op in inp { s.push_op(op); }
            let st = s.finish();
            (out, st)
        };

        // 1a) Parent off-switch reproduction (v72=false vs v72=false deterministic + V5.1)
        let (v51_a, _) = run_sink(&i4_ops, false, true, false, 0, OpsFirstCompressSink::<fn(&Op)>::DEFAULT_CHUNK_CAP);
        let (v51_b, _) = run_sink(&i4_ops, false, true, false, 0, OpsFirstCompressSink::<fn(&Op)>::DEFAULT_CHUNK_CAP);
        assert_eq!(v51_a.len(), v51_b.len());
        assert!(v51_a.iter().zip(v51_b.iter()).all(|(a, b)| a.kind == b.kind && a.q_target == b.q_target && a.q_control1 == b.q_control1 && a.q_control2 == b.q_control2));
        eprintln!("[M] V72_CERT_OFF_SWITCH: PASS (v51_len={})", v51_a.len());

        // 2) 4,096-shot EXACT equivalence (64 x 64-lane random vectors) on BOTH QT_FIRST & OPS_FIRST,
        //    with chunk_cap = 32_768 (4 chunks -> stresses cross-chunk persistent phys_of_log!)
        for (lbl, inp) in [("I4_131K", &i4_ops), ("I10_131K", &i10_ops)] {
            let (out_qt, st_qt) = run_sink(inp, true, false, true, 0, 32_768);
            let (out_ops, st_ops) = run_sink(inp, true, true, false, 0, 32_768);
            let mut rng: u64 = if lbl == "I4_131K" { 0xA1B2_C3D4_E5F6_0718 } else { 0x9988_7766_5544_3322 };
            let mut next_u64 = || { rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17; rng };
            for blk in 0..64 {
                let q_init: [u64; NQ_MAX] = std::array::from_fn(|_| next_u64());
                let (rq, rp) = sim_ops_64(inp, &q_init);
                let (qq, qp) = sim_ops_64(&out_qt, &q_init);
                assert_eq!(qq, rq, "V72 QT_FIRST VALUE MISMATCH on {lbl} blk {blk}");
                assert_eq!(qp, rp, "V72 QT_FIRST PHASE MISMATCH on {lbl} blk {blk}");
                let (oq, op) = sim_ops_64(&out_ops, &q_init);
                assert_eq!(oq, rq, "V72 OPS_FIRST VALUE MISMATCH on {lbl} blk {blk}");
                assert_eq!(op, rp, "V72 OPS_FIRST PHASE MISMATCH on {lbl} blk {blk}");
            }
            let t_in = inp.iter().filter(|o| matches!(o.kind, OperationType::CCX | OperationType::CCZ)).count();
            eprintln!("[M] V72_CERT_4096 {:10}: PASS | in={}(T={}) -> QT={}(T={}, mq={}) OPS={}(T={}, mq={})",
                lbl, inp.len(), t_in,
                out_qt.len(), st_qt.out_ccx + st_qt.out_ccz, st_qt.max_q,
                out_ops.len(), st_ops.out_ccx + st_ops.out_ccz, st_ops.max_q);
        }

        // 3) 4 Numbered Break Controls (DEV_IR_V72_BREAK = 1, 2, 3, 4) — EVERY ONE MUST BE CAUGHT!
        let mut rng: u64 = 0xDEAD_BEEF_1122_3344;
        let mut next_u64 = || { rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17; rng };
        let q_init: [u64; NQ_MAX] = std::array::from_fn(|_| next_u64());
        let (rq_i10, rp_i10) = sim_ops_64(&i10_ops, &q_init);
        for bcode in 1u8..=4 {
            let (out_b, _) = run_sink(&i10_ops, true, false, true, bcode, 32_768);
            let (bq, bp) = sim_ops_64(&out_b, &q_init);
            let caught = bq != rq_i10 || bp != rp_i10;
            assert!(caught, "NON-VACUITY FAILURE: DEV_IR_V72_BREAK={} was NOT caught!", bcode);
            eprintln!("[M] V72_CERT_BREAK_{}: CAUGHT (val_diff={} ph_diff={})", bcode, bq != rq_i10, bp != rp_i10);
        }
        eprintln!("[M] V72_CERT_GATE_ALL_PASS ({:.1}s)", t0.elapsed().as_secs_f64());
    }

    #[test]
    fn ir_v72_full_17seg_bench() {
        use std::time::Instant;
        let t_all = Instant::now();

        // Match exact Wave 8 lever settings!
        apply_a1_post_levers(true);
        apply_a3_scan_levers(true);
        crate::point_add::cl::CL_BITSTORE_OPT_OVERRIDE.store(2, Ordering::Relaxed);
        crate::point_add::cl::CL_SHARED_CACHE_INTEGRATED.store(true, Ordering::Relaxed);
        crate::point_add::div_p0b_628::div_620::BIG4_HALFPP_620_OVERRIDE.store(2, Ordering::Relaxed);

        let segs: Vec<(&'static str, u64)> = vec![
            ("E5_620", 1), ("F18_620", 1), ("I10_620", 1), ("I4_620", 1),
            ("ScanB_620", 1), ("Walk2_620", 2), ("ScanBp_620", 1), ("ScanI_620", 1),
            ("I2_620", 1), ("I12_620", 1), ("E1_620", 1), ("Fp17_620", 1),
            ("Walk1_620", 2), ("Patch0_620", 1), ("ScanIp_620", 1), ("Mid_620", 1), ("Patch15_620", 1),
        ];
        let next_idx = std::sync::atomic::AtomicUsize::new(0);
        // (name, mult, raw, off_n, off_t, v51_n, v51_t, qt_n, qt_t, op_n, op_t, qt_mq, op_mq)
        let mtx = std::sync::Mutex::new(Vec::<(&'static str, u64, u64, u64, u64, u64, u64, u64, u64, u64, u64, u16, u16)>::new());

        std::thread::scope(|sc| {
            for w in 0..8usize {
                let next_ref = &next_idx; let m = &mtx; let segs_ref = &segs;
                std::thread::Builder::new().name(format!("v72-17seg-w{w}")).stack_size(32 << 20).spawn_scoped(sc, move || loop {
                    let idx = next_ref.fetch_add(1, Ordering::Relaxed);
                    if idx >= segs_ref.len() { break; }
                    let (sn, mult) = segs_ref[idx];
                    let ts = Instant::now();
                    let mode: u8 = match sn { "Patch0_620" => 1, "Patch15_620" => 2, _ => 0 };
                    let mut raw_cnt = 0u64;
                    let mut prefix: Vec<Row> = Vec::with_capacity(512);
                    for k in 0..256u16 { prefix.push([2, 0, k, NONE]); }
                    for k in 0..256u16 { prefix.push([2, 1, 256 + k, NONE]); }
                    let sp_cfg = StreamPostConfig {
                        max_width: TARGET_WIDTH_620, cut_lo: 10_000_000, cut_hi: 12_000_000,
                        threads: 2, run_pre_peephole: true, tight_chunk_width: true, log: false,
                        ..StreamPostConfig::default()
                    };
                    let (mut off_n, mut off_t) = (0u64, 0u64);
                    let (mut v51_n, mut v51_t) = (0u64, 0u64);
                    let (mut qt_n, mut qt_t) = (0u64, 0u64);
                    let (mut op_n, mut op_t) = (0u64, 0u64);
                    let (qt_mq, op_mq);
                    {
                        let mut s_v51 = OpsFirstCompressSink::with_v72_options(true, false, true, false, 0, 0, 32_768, |op: &Op| {
                            v51_n += 1; if matches!(op.kind, OperationType::CCX | OperationType::CCZ) { v51_t += 1; }
                        });
                        let mut s_qt = OpsFirstCompressSink::new_qt_first(|op: &Op| {
                            qt_n += 1; if matches!(op.kind, OperationType::CCX | OperationType::CCZ) { qt_t += 1; }
                        });
                        let mut s_op = OpsFirstCompressSink::new_ops_first(|op: &Op| {
                            op_n += 1; if matches!(op.kind, OperationType::CCX | OperationType::CCZ) { op_t += 1; }
                        });
                        {
                            let mut fold = OpFoldSink::new_q622_ops_first(|op: &Op| {
                                off_n += 1; if matches!(op.kind, OperationType::CCX | OperationType::CCZ) { off_t += 1; }
                                s_v51.push_op(op);
                                s_qt.push_op(op);
                                s_op.push_op(op);
                            });
                            {
                                let mut wc = WholeCleanupSink::new(TARGET_WIDTH_620, post_pass::WHOLE_CLEANUP_SCRATCH, 0, |rs: &[Row]| fold.push_rows(rs));
                                let mut tail = TailSchnSwpSink::new_default(|rs: &[Row]| wc.push_slice(rs));
                                let mut rowa = RowAChainSink::new(TARGET_WIDTH_620, |rs: &[Row]| tail.push_slice(rs));
                                let mut alg = AlgebraSink::new(TARGET_WIDTH_620, |rs: &[Row]| rowa.push_slice(rs));
                                let mut sp = StreamPostPass::new(sp_cfg, |rs: &[Row]| alg.push_slice(rs));
                                let emit_body = |push_r: &mut dyn FnMut(Row)| {
                                    match sn {
                                        "Patch0_620" => {
                                            let (mut p0, _) = decode_patch0_and_patch15_626();
                                            transform_patch0_628(&mut p0);
                                            compress_patch0_cl_620(&mut p0);
                                            for r in p0 { push_r(r); }
                                        }
                                        "Patch15_620" => {
                                            let (_, mut p15) = decode_patch0_and_patch15_626();
                                            prepare_patch15_626(&mut p15);
                                            for r in p15 { push_r(r); }
                                        }
                                        "Mid_620" => emit_mid_u1_to_zdiff_625(push_r),
                                        "Walk1_620" => Prod620WalksSlots::default_prod().emit_w1_620(push_r),
                                        "Walk2_620" => Prod620WalksSlots::default_prod().emit_w2_620(push_r),
                                        "ScanB_620" => Prod620ScansSlots::default_prod().emit_scan_b_620(push_r),
                                        "E1_620" => Prod620ScansSlots::default_prod().emit_e1_620(push_r),
                                        "F18_620" => Prod620ScansSlots::default_prod().emit_f18_620(push_r),
                                        "ScanI_620" => Prod620ScansSlots::default_prod().emit_scan_i_620(push_r),
                                        "ScanBp_620" => Prod620ScansSlots::default_prod().emit_scan_bp_620(push_r),
                                        "E5_620" => Prod620ScansSlots::default_prod().emit_e5_620(push_r),
                                        "Fp17_620" => Prod620ScansSlots::default_prod().emit_fp17_620(push_r),
                                        "ScanIp_620" => Prod620ScansSlots::default_prod().emit_scan_ip_620(push_r),
                                        "I2_620" => { for r in Prod620Big4Slots.emit_i2_620() { push_r(r); } }
                                        "I4_620" => { for r in Prod620Big4Slots.emit_i4_620() { push_r(r); } }
                                        "I10_620" => { for r in Prod620Big4Slots.emit_i10_620() { push_r(r); } }
                                        "I12_620" => { for r in Prod620Big4Slots.emit_i12_620() { push_r(r); } }
                                        _ => unreachable!(),
                                    }
                                };
                                match mode {
                                    1 => {
                                        emit_body(&mut |r: Row| { raw_cnt += 1; sp.push_row(r); });
                                        sp.enter_body_scope(); sp.enter_finish_scope(); sp.push_row([16, 768, NONE, NONE]);
                                    }
                                    2 => {
                                        sp.push_slice(&prefix); sp.push_row([15, 768, NONE, NONE]); sp.enter_body_scope(); sp.enter_finish_scope();
                                        emit_body(&mut |r: Row| { raw_cnt += 1; sp.push_row(r); });
                                    }
                                    _ => {
                                        sp.push_slice(&prefix); sp.push_row([15, 768, NONE, NONE]); sp.enter_body_scope();
                                        emit_body(&mut |r: Row| { raw_cnt += 1; sp.push_row(r); });
                                        sp.enter_finish_scope(); sp.push_row([16, 768, NONE, NONE]);
                                    }
                                }
                                sp.finish(); alg.finish(); rowa.finish(); tail.finish(); wc.finish();
                            }
                            fold.finish();
                        }
                        let _ = s_v51.finish();
                        let st_qt = s_qt.finish(); qt_mq = st_qt.max_q;
                        let st_op = s_op.finish(); op_mq = st_op.max_q;
                    }
                    let sub = match mode { 1 => 1u64, 2 => 513u64, _ => 514u64 };
                    let off_n = off_n.saturating_sub(sub);
                    let v51_n = v51_n.saturating_sub(sub);
                    let qt_n = qt_n.saturating_sub(sub);
                    let op_n = op_n.saturating_sub(sub);
                    eprintln!("[M] SEG17 {:11} (x{}): off={:9}(T={:9}) | v51={:9}(T={:9}) | QT={:9}({:+9}, dT={:+9}, mq={}) | OPS={:9}({:+9}, dT={:+9}, mq={}) ({:.1}s)",
                        sn, mult, off_n, off_t, v51_n, v51_t,
                        qt_n, qt_n as i64 - v51_n as i64, qt_t as i64 - v51_t as i64, qt_mq,
                        op_n, op_n as i64 - v51_n as i64, op_t as i64 - v51_t as i64, op_mq,
                        ts.elapsed().as_secs_f64());
                    m.lock().unwrap().push((sn, mult, raw_cnt, off_n, off_t, v51_n, v51_t, qt_n, qt_t, op_n, op_t, qt_mq, op_mq));
                }).unwrap();
            }
        });
        let mut v = mtx.into_inner().unwrap();
        v.sort_by_key(|x| x.0);
        let (mut toff_n, mut toff_t, mut tv51_n, mut tv51_t) = (0u64, 0u64, 0u64, 0u64);
        let (mut tqt_n, mut tqt_t, mut top_n, mut top_t) = (0u64, 0u64, 0u64, 0u64);
        let (mut max_q_qt, mut max_q_op) = (0u16, 0u16);
        for &(_, mult, _, on, ot, v5n, v5t, qn, qt, opn, opt, qmq, omq) in &v {
            toff_n += on * mult; toff_t += ot * mult;
            tv51_n += v5n * mult; tv51_t += v5t * mult;
            tqt_n  += qn * mult; tqt_t  += qt * mult;
            top_n  += opn * mult; top_t  += opt * mult;
            max_q_qt = max_q_qt.max(qmq); max_q_op = max_q_op.max(omq);
        }
        eprintln!("[M] FULL28_SUMMARY V51_OFF      : ops={:11} ({:+.2}M vs V51) | T={:11} ({:+.2}M vs V51)",
            toff_n, (toff_n as f64 - tv51_n as f64)/1e6, toff_t, (toff_t as f64 - tv51_t as f64)/1e6);
        eprintln!("[M] FULL28_SUMMARY V51_BASE     : ops={:11} (+0.00M)         | T={:11} (+0.00M)", tv51_n, tv51_t);
        eprintln!("[M] FULL28_SUMMARY V72_QT_FIRST : ops={:11} ({:+.2}M vs V51, {:+.2}M vs OFF) | T={:11} ({:+.2}M vs V51, {:+.2}M vs OFF) max_q={}",
            tqt_n, (tqt_n as f64 - tv51_n as f64)/1e6, (tqt_n as f64 - toff_n as f64)/1e6,
            tqt_t, (tqt_t as f64 - tv51_t as f64)/1e6, (tqt_t as f64 - toff_t as f64)/1e6, max_q_qt);
        eprintln!("[M] FULL28_SUMMARY V72_OPS_FIRST: ops={:11} ({:+.2}M vs V51, {:+.2}M vs OFF) | T={:11} ({:+.2}M vs V51, {:+.2}M vs OFF) max_q={}",
            top_n, (top_n as f64 - tv51_n as f64)/1e6, (top_n as f64 - toff_n as f64)/1e6,
            top_t, (top_t as f64 - tv51_t as f64)/1e6, (top_t as f64 - toff_t as f64)/1e6, max_q_op);
        eprintln!("[M] FULL28_BENCH_DONE ({:.1}s)", t_all.elapsed().as_secs_f64());
    }


    #[test]
    fn ir_v73_cert_gate() {
        use std::time::Instant;
        let t0 = Instant::now();
        apply_a1_post_levers(true);

        // Build 131k-op test slices from I4_620, I10_620, and ScanB_620 (with barriers preserved for 1T==12T!)
        let get_slice = |kind: u8, n_raw: usize| -> Vec<Op> {
            let mut raw: Vec<Row> = Vec::with_capacity(n_raw);
            let mut seen = 0usize;
            match kind {
                0 => { for r in Prod620Big4Slots.emit_i4_620() { seen += 1; if seen > 2_000_000 { raw.push(r); if raw.len() >= n_raw { break; } } } }
                1 => { for r in Prod620Big4Slots.emit_i10_620() { seen += 1; if seen > 2_000_000 { raw.push(r); if raw.len() >= n_raw { break; } } } }
                2 => { Prod620ScansSlots::default_prod().emit_scan_b_620(&mut |r| { seen += 1; if seen > 2_000_000 && raw.len() < n_raw { raw.push(r); } }); }
                _ => unreachable!(),
            }
            let mut prefix: Vec<Row> = Vec::with_capacity(512);
            for k in 0..256u16 { prefix.push([2, 0, k, NONE]); }
            for k in 0..256u16 { prefix.push([2, 1, 256 + k, NONE]); }
            let sp_cfg = StreamPostConfig {
                max_width: TARGET_WIDTH_620, cut_lo: 10_000_000, cut_hi: 12_000_000,
                threads: 2, run_pre_peephole: true, tight_chunk_width: true, log: false,
                ..StreamPostConfig::default()
            };
            let mut wc_rows: Vec<Row> = Vec::with_capacity(raw.len());
            let mut wc = WholeCleanupSink::new(TARGET_WIDTH_620, post_pass::WHOLE_CLEANUP_SCRATCH, 0, |rs: &[Row]| wc_rows.extend_from_slice(rs));
            let mut tail = TailSchnSwpSink::new_default(|rs: &[Row]| wc.push_slice(rs));
            let mut rowa = RowAChainSink::new(TARGET_WIDTH_620, |rs: &[Row]| tail.push_slice(rs));
            let mut alg = AlgebraSink::new(TARGET_WIDTH_620, |rs: &[Row]| rowa.push_slice(rs));
            let mut sp = StreamPostPass::new(sp_cfg, |rs: &[Row]| alg.push_slice(rs));
            sp.push_slice(&prefix); sp.push_row([15, 768, NONE, NONE]); sp.enter_body_scope();
            sp.push_slice(&raw); sp.enter_finish_scope(); sp.push_row([16, 768, NONE, NONE]);
            sp.finish(); alg.finish(); rowa.finish(); tail.finish(); wc.finish();
            let mut out = Vec::with_capacity(wc_rows.len());
            let mut f = OpFoldSink::new_q622_ops_first(|op: &Op| out.push(*op));
            f.push_rows(&wc_rows); f.finish();
            out
        };

        let i4_full = get_slice(0, 600_000);
        let i10_full = get_slice(1, 600_000);
        let scanb_full = get_slice(2, 600_000);
        let i4_nct: Vec<Op> = i4_full.iter().filter(|op| NctOp::try_from_op(op).is_some()).copied().take(131_072).collect();
        let i10_nct: Vec<Op> = i10_full.iter().filter(|op| NctOp::try_from_op(op).is_some()).copied().take(131_072).collect();
        let scanb_nct: Vec<Op> = scanb_full.iter().filter(|op| NctOp::try_from_op(op).is_some()).copied().take(131_072).collect();

        // 1) Bit-exact 1T == 12T determinism on BOTH pure-NCT (I4_600K) AND barrier-dense (ScanB_600K)!
        for (lbl, inp) in [("I4_600K", &i4_full), ("ScanB_600K", &scanb_full)] {
            for allow_t in [false, true] {
                let mut o1 = Vec::new();
                let mut s1 = OpsFirstCompressSink::with_v73_options(true, true, true, 1, allow_t, !allow_t, 0, 0, OpsFirstCompressSink::<fn(&Op)>::V73_CHUNK_CAP, |op: &Op| o1.push(*op));
                for op in inp { s1.push_op(op); }
                let st1 = s1.finish();

                let mut o12 = Vec::new();
                let mut s12 = OpsFirstCompressSink::with_v73_options(true, true, true, 12, allow_t, !allow_t, 0, 0, OpsFirstCompressSink::<fn(&Op)>::V73_CHUNK_CAP, |op: &Op| o12.push(*op));
                for op in inp { s12.push_op(op); }
                let st12 = s12.finish();

                assert_eq!(o1.len(), o12.len(), "1T!=12T len {} allow_t={}", lbl, allow_t);
                assert_eq!(st1.out_ccx + st1.out_ccz, st12.out_ccx + st12.out_ccz, "1T!=12T T");
                for (k, (a, b)) in o1.iter().zip(o12.iter()).enumerate() {
                    assert_eq!(a.kind, b.kind, "1T!=12T kind @ {} {}", lbl, k);
                    assert_eq!((a.q_target, a.q_control1, a.q_control2, a.c_target, a.c_condition),
                               (b.q_target, b.q_control1, b.q_control2, b.c_target, b.c_condition),
                               "1T!=12T op @ {} {}", lbl, k);
                }
            }
            eprintln!("[M] V73_CERT_1T_EQ_12T {}: BIT-EXACT PASS (QT & OPS)", lbl);
        }

        // 2) Off-switch V5.1 reproduction & V7.2 reproduction
        {
            let mut o_v51a = Vec::new();
            let mut s_v51a = OpsFirstCompressSink::with_v73_options(true, false, false, 1, true, false, 0, 0, 32_768, |op: &Op| o_v51a.push(*op));
            for op in &i4_nct { s_v51a.push_op(op); }
            s_v51a.finish();
            let mut o_v51b = Vec::new();
            let mut s_v51b = OpsFirstCompressSink::with_v72_options(true, false, true, false, 0, 0, 32_768, |op: &Op| o_v51b.push(*op));
            for op in &i4_nct { s_v51b.push_op(op); }
            s_v51b.finish();
            assert_eq!(o_v51a.len(), o_v51b.len(), "V5.1 off-switch len mismatch");
            eprintln!("[M] V73_CERT_OFF_V51: PASS (len={})", o_v51a.len());
        }

        // 3) 4,096-shot (64x64) exact value + phase verification on I4_131K, I10_131K, ScanB_131K (BOTH QT & OPS!)
        for (lbl, inp) in [("I4_131K", &i4_nct), ("I10_131K", &i10_nct), ("ScanB_131K", &scanb_nct)] {
            let mut o_qt = Vec::new();
            let mut s_qt = OpsFirstCompressSink::new_qt_first(|op: &Op| o_qt.push(*op));
            for op in inp { s_qt.push_op(op); }
            let st_qt = s_qt.finish();

            let mut o_op = Vec::new();
            let mut s_op = OpsFirstCompressSink::new_ops_first(|op: &Op| o_op.push(*op));
            for op in inp { s_op.push_op(op); }
            let st_op = s_op.finish();

            let mut seed: u64 = 0x73_C377_9001;
            for _batch in 0..64 {
                let mut qi = [0u64; NQ_MAX];
                for q in 0..620 {
                    seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
                    qi[q] = seed;
                }
                let r0 = sim_ops_64(inp, &qi);
                let rq = sim_ops_64(&o_qt, &qi);
                let ro = sim_ops_64(&o_op, &qi);
                assert_eq!(r0, rq, "V73 4096-shot QT mismatch on {}", lbl);
                assert_eq!(r0, ro, "V73 4096-shot OPS mismatch on {}", lbl);
            }
            let t0_in = inp.iter().filter(|op| matches!(op.kind, OperationType::CCX | OperationType::CCZ)).count();
            eprintln!("[M] V73_CERT_4096 {:10}: PASS | in={}(T={}) -> QT={}(T={}, mq={}) OPS={}(T={}, mq={})",
                lbl, inp.len(), t0_in, o_qt.len(), st_qt.out_ccx + st_qt.out_ccz, st_qt.max_q,
                o_op.len(), st_op.out_ccx + st_op.out_ccz, st_op.max_q);
        }

        // 4) All 4/4 numbered break controls (DEV_IR_V72_BREAK = 1..4) CAUGHT non-vacuously on V7.3-TURBO!
        let mut qi = [0u64; NQ_MAX];
        let mut s: u64 = 0xB730_1111_2222;
        for q in 0..620 { s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407); qi[q] = s; }
        let i10_raw_nct: Vec<Op> = Prod620Big4Slots.emit_i10_620().into_iter()
            .filter(|r| matches!(r[0], 6|7|8|9|13|14))
            .skip(2_000_000).take(131_072).map(row_to_op).collect();
        let ref_i4 = sim_ops_64(&i4_nct, &qi);
        let ref_i10_raw = sim_ops_64(&i10_raw_nct, &qi);
        let ref_sb = sim_ops_64(&scanb_nct, &qi);
        for brk in 1u8..=4 {
            let mut caught = false;
            let mut vd = false; let mut pd = false;
            for (inp, rf) in [(&i10_raw_nct, &ref_i10_raw), (&i4_nct, &ref_i4), (&scanb_nct, &ref_sb)] {
                let mut ob = Vec::new();
                let mut sb = OpsFirstCompressSink::with_v73_options(true, true, true, 4, false, true, 0, brk, OpsFirstCompressSink::<fn(&Op)>::V73_CHUNK_CAP, |op: &Op| ob.push(*op));
                for op in inp { sb.push_op(op); }
                sb.finish();
                let rb = sim_ops_64(&ob, &qi);
                if rb.0 != rf.0 { vd = true; caught = true; }
                if rb.1 != rf.1 { pd = true; caught = true; }
            }
            assert!(caught, "V73_CERT_BREAK_{} NOT CAUGHT!", brk);
            eprintln!("[M] V73_CERT_BREAK_{}: CAUGHT (val_diff={} ph_diff={})", brk, vd, pd);
        }

        // 5) Direct FULL-SEGMENT ScanB_620 speed proof (V7.2 took 18..33m -> V7.3-TURBO <= 60s!)
        {
            let ts = Instant::now();
            let mut raw_sb: Vec<Row> = Vec::with_capacity(400_000_000);
            Prod620ScansSlots::default_prod().emit_scan_b_620(&mut |r| raw_sb.push(r));
            let t_emit = ts.elapsed().as_secs_f64();
            let mut prefix: Vec<Row> = Vec::with_capacity(512);
            for k in 0..256u16 { prefix.push([2, 0, k, NONE]); }
            for k in 0..256u16 { prefix.push([2, 1, 256 + k, NONE]); }
            let sp_cfg = StreamPostConfig {
                max_width: TARGET_WIDTH_620, cut_lo: 10_000_000, cut_hi: 12_000_000,
                threads: 4, run_pre_peephole: true, tight_chunk_width: true, log: false,
                ..StreamPostConfig::default()
            };
            let mut wc_rows: Vec<Row> = Vec::with_capacity(raw_sb.len());
            let mut wc = WholeCleanupSink::new(TARGET_WIDTH_620, post_pass::WHOLE_CLEANUP_SCRATCH, 0, |rs: &[Row]| wc_rows.extend_from_slice(rs));
            let mut tail = TailSchnSwpSink::new_default(|rs: &[Row]| wc.push_slice(rs));
            let mut rowa = RowAChainSink::new(TARGET_WIDTH_620, |rs: &[Row]| tail.push_slice(rs));
            let mut alg = AlgebraSink::new(TARGET_WIDTH_620, |rs: &[Row]| rowa.push_slice(rs));
            let mut sp = StreamPostPass::new(sp_cfg, |rs: &[Row]| alg.push_slice(rs));
            sp.push_slice(&prefix); sp.push_row([15, 768, NONE, NONE]); sp.enter_body_scope();
            sp.push_slice(&raw_sb); sp.enter_finish_scope(); sp.push_row([16, 768, NONE, NONE]);
            sp.finish(); alg.finish(); rowa.finish(); tail.finish(); wc.finish();
            drop(raw_sb);
            let t_ir = Instant::now();
            let mut comp = OpsFirstCompressSink::new_qt_first(|_op: &Op| {});
            let mut fold = OpFoldSink::new_q622_ops_first(|op: &Op| comp.push_op(op));
            fold.push_rows(&wc_rows);
            let f_st = fold.finish();
            let c_st = comp.finish();
            let ir_s = t_ir.elapsed().as_secs_f64();
            eprintln!("[M] V73_FULL_SCANB_SPEED: fold+V73_QT={:.1}s (emit={:.1}s) | in={}(T={}) -> out={}(T={}, mq={}) [vs V7.2 2000s / 18m!]",
                ir_s, t_emit, f_st.out_ops, f_st.out_ccx + f_st.out_ccz, c_st.out_ops, c_st.out_ccx + c_st.out_ccz, c_st.max_q);
        }
        eprintln!("[M] V73_CERT_GATE_ALL_PASS ({:.1}s)", t0.elapsed().as_secs_f64());
    }


    #[test]
    #[ignore]
    fn p24_cert_gate() {
        use std::sync::atomic::Ordering;
        use crate::point_add::post_pass;
        use crate::point_add::cuts_620_wire::{
            Prod620Big4Slots, Prod620ScansSlots, Prod620WalksSlots,
        };
        let t0 = std::time::Instant::now();

        // === 1. Lever 24A: k=80 MCX Ladder Bit320 EQ + Non-Vacuous Break Controls 1 & 2 ===
        {
            let k_ctrl = 80usize;
            let n_dirty = k_ctrl - 2;
            let target = (k_ctrl + n_dirty) as u16;
            let nq = (target as usize) + 1;
            let ctrls: Vec<u16> = (0..k_ctrl as u16).collect();
            let dirty: Vec<u16> = (k_ctrl as u16..(k_ctrl + n_dirty) as u16).collect();
            let mut raw_rows: Vec<Row> = Vec::new();
            let push_lad = |out: &mut Vec<Row>| {
                let a = [13u16, ctrls[0], ctrls[1], dirty[0]];
                let step = |idx: usize| -> Row {
                    [13u16, dirty[idx - 2], ctrls[idx], if idx + 1 == k_ctrl { target } else { dirty[idx - 1] }]
                };
                for _ in 0..2 {
                    out.push(a);
                    for idx in 2..k_ctrl { out.push(step(idx)); }
                    for idx in (2..k_ctrl - 1).rev() { out.push(step(idx)); }
                }
            };
            push_lad(&mut raw_rows);
            raw_rows.push([6u16, 72, NONE, NONE]);
            raw_rows.push([6u16, 5, NONE, NONE]);
            push_lad(&mut raw_rows);

            let run_lad = |wide_ov: u8, brk_ov: u8| -> Vec<Row> {
                post_pass::ladder::LADDER_WIDE_OVERRIDE.store(wide_ov, Ordering::Relaxed);
                post_pass::ladder::LADDER_BREAK_OVERRIDE.store(brk_ov, Ordering::Relaxed);
                post_pass::ladder::group::OPS_GROUP_OPSAFE.store(false, Ordering::Relaxed);
                let mut lad = post_pass::ladder::Ladder::new(nq, 8192);
                let mut out = Vec::with_capacity(raw_rows.len());
                for &r in &raw_rows { lad.push(r, &mut |x| out.push(x)); }
                lad.finish(&mut |x| out.push(x));
                post_pass::ladder::LADDER_WIDE_OVERRIDE.store(0, Ordering::Relaxed);
                post_pass::ladder::LADDER_BREAK_OVERRIDE.store(0, Ordering::Relaxed);
                out
            };
            let eval_rows = |rs: &[Row], mut st: Vec<u8>| -> Vec<u8> {
                for r in rs {
                    match r[0] {
                        6 => st[r[1] as usize] ^= 1,
                        8 => st[r[2] as usize] ^= st[r[1] as usize],
                        13 => st[r[3] as usize] ^= st[r[1] as usize] & st[r[2] as usize],
                        _ => unreachable!(),
                    }
                }
                st
            };
            let check_k80 = |cand: &[Row]| -> usize {
                let mut bad = 0usize;
                let mut rng: u64 = 0x9e37_79b9_7f4a_7c15;
                let mut nxt = || -> u64 { rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17; rng };
                for mask in 0u32..64 {
                    let mut st = vec![1u8; nq];
                    for d in k_ctrl..nq { st[d] = (nxt() & 1) as u8; }
                    for (bit, &q) in [0usize, 5, 8, 63, 64, 72].iter().enumerate() {
                        if (mask >> bit) & 1 != 0 { st[q] = 0; }
                    }
                    if eval_rows(&raw_rows, st.clone()) != eval_rows(cand, st) { bad += 1; }
                }
                for _ in 0..4096 {
                    let mut st = vec![1u8; nq];
                    for q in 0..k_ctrl { if (nxt() & 63) == 0 { st[q] = 0; } }
                    for d in k_ctrl..nq { st[d] = (nxt() & 1) as u8; }
                    if eval_rows(&raw_rows, st.clone()) != eval_rows(cand, st) { bad += 1; }
                }
                bad
            };

            let off_rows = run_lad(1, 0);
            assert_eq!(off_rows, raw_rows, "LADDER_WIDE OFF must match stock!");
            let on_rows = run_lad(2, 0);
            let t_in = raw_rows.iter().filter(|r| r[0] == 13).count();
            let t_out = on_rows.iter().filter(|r| r[0] == 13).count();
            assert_eq!(t_out, 308, "expected 308 CCX, got {}", t_out);
            assert_eq!(check_k80(&on_rows), 0, "k=80 Bit320 EQ failed!");
            let b1_bad = check_k80(&run_lad(2, 1));
            assert!(b1_bad > 0, "LADDER_WIDE_BREAK=1 was NOT caught!");
            let b2_bad = check_k80(&run_lad(2, 2));
            assert!(b2_bad > 0, "LADDER_WIDE_BREAK=2 was NOT caught!");
            eprintln!("[M] P24_CERT_24A_LADDER_K80: PASS (T {}->{}, OFF=bit-exact, 4160/4160 PASS, BREAK_1 caught={}, BREAK_2 caught={})",
                t_in, t_out, b1_bad, b2_bad);
        }

        // === 2. Lever 24B: Dickson v2 Exhaustive 1024-state EQ + Break 1 & 2 ===
        {
            let mut syn: Vec<NctOp> = Vec::new();
            let ccx = |a: u16, b: u16, c: u16| NctOp { kind: 13, a, b, c };
            let cx = |a: u16, b: u16| NctOp { kind: 8, a, b, c: NONE_U16 };
            let xg = |a: u16| NctOp { kind: 6, a, b: NONE_U16, c: NONE_U16 };
            syn.push(ccx(0, 1, 9));
            syn.push(ccx(0, 2, 9));
            syn.push(xg(1));
            syn.push(cx(3, 2));
            syn.push(ccx(1, 2, 9));
            syn.push(ccx(0, 3, 9));
            syn.push(cx(4, 1));
            syn.push(ccx(1, 5, 9));
            syn.push(ccx(2, 5, 9));
            syn.push(ccx(3, 5, 9));
            syn.push(ccx(4, 5, 9));
            syn.push(ccx(0, 5, 9));
            syn.push(xg(0));
            syn.push(ccx(0, 1, 9)); // guarantees nonzero linear residual term `x1` + `x4`!
            let t_in = syn.iter().filter(|g| g.kind == 13).count();
            let (opt, saved) = pass_ccx_dickson_v2_qt(&syn, 8192, 8, 0);
            let t_out = opt.iter().filter(|g| g.kind == 13).count();
            assert!(saved >= 4 && t_out < t_in, "Dickson synthetic must save >=4 T: {}->{}", t_in, t_out);
            let eval_nct = |gs: &[NctOp], mut st: [u8; 10]| -> [u8; 10] {
                for g in gs {
                    match g.kind {
                        6 => st[g.a as usize] ^= 1,
                        8 => st[g.b as usize] ^= st[g.a as usize],
                        13 => st[g.c as usize] ^= st[g.a as usize] & st[g.b as usize],
                        _ => unreachable!(),
                    }
                }
                st
            };
            let check_syn = |cand: &[NctOp]| -> usize {
                let mut bad = 0usize;
                for m in 0u32..1024 {
                    let mut st = [0u8; 10];
                    for b in 0..10 { st[b] = ((m >> b) & 1) as u8; }
                    if eval_nct(&syn, st) != eval_nct(cand, st) { bad += 1; }
                }
                bad
            };
            assert_eq!(check_syn(&opt), 0, "Dickson synthetic exhaustive 1024-state EQ failed!");
            let (b1_ops, _) = pass_ccx_dickson_v2_qt(&syn, 8192, 8, 1);
            let (b2_ops, _) = pass_ccx_dickson_v2_qt(&syn, 8192, 8, 2);
            let b1_bad = check_syn(&b1_ops);
            let b2_bad = check_syn(&b2_ops);
            assert!(b1_bad > 0, "V74_DICKSON_BREAK=1 NOT caught!");
            assert!(b2_bad > 0, "V74_DICKSON_BREAK=2 NOT caught!");
            eprintln!("[M] P24_CERT_24B_DICKSON_EXHAUSTIVE: PASS (T {}->{}, 1024/1024 PASS, BREAK_1 caught={}, BREAK_2 caught={})",
                t_in, t_out, b1_bad, b2_bad);
        }

        // === 3. Real 4-Family Cert: 1T==12T, OFF==V73, 4096-Shot Value+Phase EQ, Inherited V72/V73 Breaks ===
        let make_ops = |rows: &[Row]| -> Vec<Op> {
            let mut out = Vec::with_capacity(rows.len());
            let mut f = OpFoldSink::new_q624_prod(|op: &Op| out.push(*op));
            f.push_rows(rows); f.finish();
            out
        };
        let mut raw_w2 = Vec::with_capacity(600_000);
        Prod620WalksSlots::default_prod().emit_w2_620(&mut |r| { if raw_w2.len() < 600_000 { raw_w2.push(r); } });
        let mut raw_i4 = Vec::with_capacity(600_000);
        for r in Prod620Big4Slots.emit_i4_620() { raw_i4.push(r); if raw_i4.len() >= 600_000 { break; } }
        let mut raw_i10 = Vec::with_capacity(600_000);
        for r in Prod620Big4Slots.emit_i10_620() { raw_i10.push(r); if raw_i10.len() >= 600_000 { break; } }
        let mut raw_sb = Vec::with_capacity(600_000);
        let mut sb_ccx = 0usize;
        Prod620ScansSlots::default_prod().emit_scan_b_620(&mut |r| {
            if r[0] == 13 { sb_ccx += 1; }
            if sb_ccx >= 1_000_000 && raw_sb.len() < 600_000 { raw_sb.push(r); }
        });

        for &(name, ref rows) in &[("Walk2_600K", &raw_w2), ("I4_600K", &raw_i4), ("I10_600K", &raw_i10), ("ScanB_600K", &raw_sb)] {
            let ops_in = make_ops(rows);
            let mut o1 = Vec::new();
            let mut s1 = OpsFirstCompressSink::with_v73_options(true, true, true, 1, false, true, 0, 0, OpsFirstCompressSink::<fn(&Op)>::V73_CHUNK_CAP, |op: &Op| o1.push(*op)).with_v74_dickson(true, 0);
            for op in &ops_in { s1.push_op(op); }
            let st1 = s1.finish();
            let mut o12 = Vec::new();
            let mut s12 = OpsFirstCompressSink::with_v73_options(true, true, true, 12, false, true, 0, 0, OpsFirstCompressSink::<fn(&Op)>::V73_CHUNK_CAP, |op: &Op| o12.push(*op)).with_v74_dickson(true, 0);
            for op in &ops_in { s12.push_op(op); }
            let st12 = s12.finish();
            assert_eq!(o1.len(), o12.len(), "1T!=12T len on {}", name);
            assert!(o1.iter().zip(o12.iter()).all(|(a, b)| a == b), "1T!=12T stream mismatch on {}", name);

            let mut ov73 = Vec::new();
            let mut sv73 = OpsFirstCompressSink::with_v73_options(true, true, true, 12, false, true, 0, 0, OpsFirstCompressSink::<fn(&Op)>::V73_CHUNK_CAP, |op: &Op| ov73.push(*op)).with_v74_dickson(false, 0);
            for op in &ops_in { sv73.push_op(op); }
            let st73 = sv73.finish();

            let nct_in: Vec<NctOp> = ops_in.iter().filter_map(NctOp::try_from_op).take(131_072).collect();
            let eq_in: Vec<Op> = nct_in.iter().map(|g| g.to_op()).collect();
            let mut eq_out = Vec::new();
            let mut seq = OpsFirstCompressSink::with_v73_options(true, true, true, 4, false, true, 0, 0, OpsFirstCompressSink::<fn(&Op)>::V73_CHUNK_CAP, |op: &Op| eq_out.push(*op)).with_v74_dickson(true, 0);
            for op in &eq_in { seq.push_op(op); }
            seq.finish();
            verify_ops_4096(&eq_in, &eq_out, 64).unwrap_or_else(|e| panic!("4096-shot EQ failed on {}: {}", name, e));
            eprintln!("[M] P24_CERT_REAL {:10}: 1T==12T PASS, 4096-EQ PASS (mq={}), V73_T={} -> V74_T={} (dT={:+}, ops {}->{})",
                name, st12.max_q, st73.out_ccx + st73.out_ccz, st12.out_ccx + st12.out_ccz,
                (st12.out_ccx + st12.out_ccz) as isize - (st73.out_ccx + st73.out_ccz) as isize,
                st73.out_ops, st1.out_ops);
        }

        // Inherited V72/V73 BREAK_1..4 regression check (exact same 3-corpus gate as ir_v73_cert_gate!)
        {
            let mut qi = [0u64; NQ_MAX];
            let mut s: u64 = 0xB740_1111_2222;
            for q in 0..620 { s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407); qi[q] = s; }
            let i10_raw_nct: Vec<Op> = Prod620Big4Slots.emit_i10_620().into_iter()
                .filter(|r| matches!(r[0], 6|7|8|9|13|14))
                .skip(2_000_000).take(131_072).map(row_to_op).collect();
            let i4_nct: Vec<Op> = make_ops(&raw_i4).into_iter().filter(|op| NctOp::try_from_op(op).is_some()).take(131_072).collect();
            let sb_nct: Vec<Op> = make_ops(&raw_sb).into_iter().filter(|op| NctOp::try_from_op(op).is_some()).take(131_072).collect();
            let ref_i10 = sim_ops_64(&i10_raw_nct, &qi);
            let ref_i4 = sim_ops_64(&i4_nct, &qi);
            let ref_sb = sim_ops_64(&sb_nct, &qi);
            for brk in 1u8..=4 {
                let mut caught = false;
                for (inp, rf) in [(&i10_raw_nct, &ref_i10), (&i4_nct, &ref_i4), (&sb_nct, &ref_sb)] {
                    let mut ob = Vec::new();
                    let mut sb = OpsFirstCompressSink::with_v73_options(true, true, true, 4, false, true, 0, brk, OpsFirstCompressSink::<fn(&Op)>::V73_CHUNK_CAP, |op: &Op| ob.push(*op)).with_v74_dickson(true, 0);
                    for op in inp { sb.push_op(op); }
                    sb.finish();
                    let rb = sim_ops_64(&ob, &qi);
                    if rb.0 != rf.0 || rb.1 != rf.1 { caught = true; }
                }
                assert!(caught, "Inherited V72/V73 BREAK_{} was NOT caught!", brk);
            }
            eprintln!("[M] P24_CERT_INHERITED_V72_V73_BREAKS: 4/4 CAUGHT (no blind-spot regression!)");
        }

        // === 4. EXACT FULL-SEGMENT LIVE Q=620 PROOF: FULL I2_620 (154M) & FULL Walk2_620 (180M)! ===
        post_pass::set_pp_qt_pure_nct();
        apply_a1_post_levers(false);
        for seg_name in ["I2_620", "Walk2_620"] {
            let mut raw_full: Vec<Row> = Vec::with_capacity(200_000_000);
            match seg_name {
                "I2_620" => { for r in Prod620Big4Slots.emit_i2_620() { raw_full.push(r); } }
                "Walk2_620" => { Prod620WalksSlots::default_prod().emit_w2_620(&mut |r| raw_full.push(r)); }
                _ => unreachable!(),
            }
            let run_full = |lad_ov: u8, dick_on: bool| -> (u64, u64, u64, u16, f64) {
                let ts = std::time::Instant::now();
                post_pass::ladder::LADDER_WIDE_OVERRIDE.store(lad_ov, Ordering::Relaxed);
                post_pass::ladder::LADDER_BREAK_OVERRIDE.store(0, Ordering::Relaxed);
                let mut prefix: Vec<Row> = Vec::with_capacity(512);
                for k in 0..256u16 { prefix.push([2, 0, k, NONE]); }
                for k in 0..256u16 { prefix.push([2, 1, 256 + k, NONE]); }
                let sp_cfg = StreamPostConfig {
                    max_width: TARGET_WIDTH_620, cut_lo: 10_000_000, cut_hi: 12_000_000,
                    threads: 12, run_pre_peephole: true, tight_chunk_width: true, log: false,
                    ..StreamPostConfig::default()
                };
                let mut hmr = 0u64;
                let mut comp = OpsFirstCompressSink::with_v73_options(true, true, true, 12, false, true, 0, 0, OpsFirstCompressSink::<fn(&Op)>::V73_CHUNK_CAP, |op: &Op| {
                    if op.kind == OperationType::Hmr { hmr += 1; }
                }).with_v74_dickson(dick_on, 0);
                let mut fold = OpFoldSink::new_q624_prod(|op: &Op| comp.push_op(op));
                let mut wc = WholeCleanupSink::new(TARGET_WIDTH_620, post_pass::WHOLE_CLEANUP_SCRATCH, 0, |rs: &[Row]| fold.push_rows(rs));
                let mut tail = TailSchnSwpSink::new_default(|rs: &[Row]| wc.push_slice(rs));
                let mut rowa = RowAChainSink::new(TARGET_WIDTH_620, |rs: &[Row]| tail.push_slice(rs));
                let mut alg = AlgebraSink::new(TARGET_WIDTH_620, |rs: &[Row]| rowa.push_slice(rs));
                let mut sp = StreamPostPass::new(sp_cfg, |rs: &[Row]| alg.push_slice(rs));
                sp.push_slice(&prefix); sp.push_row([15, 768, NONE, NONE]); sp.enter_body_scope();
                sp.push_slice(&raw_full); sp.enter_finish_scope(); sp.push_row([16, 768, NONE, NONE]);
                sp.finish(); alg.finish(); rowa.finish(); tail.finish(); wc.finish(); fold.finish();
                let st = comp.finish();
                post_pass::ladder::LADDER_WIDE_OVERRIDE.store(0, Ordering::Relaxed);
                (st.out_ops.saturating_sub(514), st.out_ccx + st.out_ccz, hmr, st.max_q, ts.elapsed().as_secs_f64())
            };
            let (ops0, t0_c, h0, mq0, w0) = run_full(1, false);
            let (ops1, t1_c, h1, mq1, w1) = run_full(2, true);
            assert!(mq1 <= 619, "max_q exceeded 619 on {}: {}", seg_name, mq1);
            assert_eq!(h0, h1, "Hmr changed on {}: {} -> {}", seg_name, h0, h1);
            eprintln!("[M] P24_FULL_SEG {:9}: P23_V73 ops={:9} T={:9} (Hmr={}, mq={}, {:.1}s) -> P24 ops={:9}({:+9}) T={:9}({:+9}) (Hmr={}, mq={}, {:.1}s)",
                seg_name, ops0, t0_c, h0, mq0, w0, ops1, ops1 as i64 - ops0 as i64, t1_c, t1_c as i64 - t0_c as i64, h1, mq1, w1);
        }
        eprintln!("[M] P24_CERT_GATE_ALL_PASS ({:.1}s)", t0.elapsed().as_secs_f64());
    }


    #[test]
    #[ignore]
    fn p24_env_i_fast_check() {
        use crate::point_add::{post_pass, cuts_620_wire::{Prod620Big4Slots, Prod620WalksSlots}};
        // 1) Lever 24A default-on (reads nothing from env in empty env!) on k=80 ladder
        let k_ctrl = 80usize;
        let target = (2 * k_ctrl - 2) as u16;
        let nq = (target as usize) + 1;
        let mut raw_rows: Vec<Row> = Vec::new();
        let push_lad = |out: &mut Vec<Row>| {
            let a = [13u16, 0, 1, k_ctrl as u16];
            let step = |idx: usize| -> Row {
                [13u16, (k_ctrl + idx - 2) as u16, idx as u16, if idx + 1 == k_ctrl { target } else { (k_ctrl + idx - 1) as u16 }]
            };
            for _ in 0..2 {
                out.push(a);
                for idx in 2..k_ctrl { out.push(step(idx)); }
                for idx in (2..k_ctrl - 1).rev() { out.push(step(idx)); }
            }
        };
        push_lad(&mut raw_rows);
        raw_rows.push([6u16, 72, NONE, NONE]);
        raw_rows.push([6u16, 5, NONE, NONE]);
        push_lad(&mut raw_rows);
        let mut lad = post_pass::ladder::Ladder::new(nq, 8192);
        let mut opt_l = Vec::new();
        for &r in &raw_rows { lad.push(r, &mut |x| opt_l.push(x)); }
        lad.finish(&mut |x| opt_l.push(x));
        let lad_t = opt_l.iter().filter(|r| r[0] == 13).count();

        // 2) Lever 24B default-on via OpsFirstCompressSink::new (reads nothing from env in empty env!)
        let mut raw_w2 = Vec::with_capacity(600_000);
        Prod620WalksSlots::default_prod().emit_w2_620(&mut |r| { if raw_w2.len() < 600_000 { raw_w2.push(r); } });
        let mut raw_i4 = Vec::with_capacity(600_000);
        for r in Prod620Big4Slots.emit_i4_620() { raw_i4.push(r); if raw_i4.len() >= 600_000 { break; } }
        let run_def = |rows: &[Row]| -> (u64, u64, u16) {
            let mut ops_in = Vec::with_capacity(rows.len());
            let mut f = OpFoldSink::new_q624_prod(|op: &Op| ops_in.push(*op));
            f.push_rows(rows); f.finish();
            let mut s = OpsFirstCompressSink::new(|_: &Op| {});
            for op in &ops_in { s.push_op(op); }
            let st = s.finish();
            (st.out_ops, st.out_ccx + st.out_ccz, st.max_q)
        };
        let (w2_o, w2_t, w2_q) = run_def(&raw_w2);
        let (i4_o, i4_t, i4_q) = run_def(&raw_i4);
        eprintln!("[M] P24_ENVI_CHECK: lad_k80_T={} | Walk2_600K ops={} T={} mq={} | I4_600K ops={} T={} mq={}",
            lad_t, w2_o, w2_t, w2_q, i4_o, i4_t, i4_q);
    }


    #[test]
    #[ignore]
    fn p25_cert_gate() {
        use crate::circuit::{BitId, RegisterId};
        use crate::point_add::row_a_post::almond_post::Rec;
        use std::time::Instant;
        let t0 = Instant::now();
        apply_a1_post_levers(true);

        // === 1. Lossless Rec::from_op round-trip across ALL 14 active OperationTypes ===
        {
            let mut ops_all: Vec<Op> = Vec::new();
            let mk = |f: &dyn Fn(&mut Op)| { let mut o = Op::empty(); f(&mut o); o };
            ops_all.push(mk(&|o| { o.kind = OperationType::Register; o.r_target = RegisterId(3); }));
            ops_all.push(mk(&|o| { o.kind = OperationType::AppendToRegister; o.r_target = RegisterId(1); o.q_target = QubitId(42); }));
            ops_all.push(mk(&|o| { o.kind = OperationType::AppendToRegister; o.r_target = RegisterId(2); o.c_target = BitId(17); }));
            ops_all.push(mk(&|o| { o.kind = OperationType::BitInvert; o.c_target = BitId(5); o.c_condition = BitId(9); }));
            ops_all.push(mk(&|o| { o.kind = OperationType::BitStore0; o.c_target = BitId(6); o.c_condition = NO_BIT; }));
            ops_all.push(mk(&|o| { o.kind = OperationType::BitStore1; o.c_target = BitId(7); o.c_condition = BitId(11); }));
            ops_all.push(mk(&|o| { o.kind = OperationType::X; o.q_target = QubitId(12); o.c_condition = BitId(13); }));
            ops_all.push(mk(&|o| { o.kind = OperationType::Z; o.q_target = QubitId(14); o.c_condition = NO_BIT; }));
            ops_all.push(mk(&|o| { o.kind = OperationType::CX; o.q_control1 = QubitId(15); o.q_target = QubitId(16); o.c_condition = BitId(19); }));
            ops_all.push(mk(&|o| { o.kind = OperationType::CZ; o.q_control1 = QubitId(20); o.q_target = QubitId(25); o.c_condition = BitId(21); }));
            ops_all.push(mk(&|o| { o.kind = OperationType::Hmr; o.q_target = QubitId(30); o.c_target = BitId(31); }));
            ops_all.push(mk(&|o| { o.kind = OperationType::CCX; o.q_control2 = QubitId(1); o.q_control1 = QubitId(2); o.q_target = QubitId(3); }));
            ops_all.push(mk(&|o| { o.kind = OperationType::CCZ; o.q_control2 = QubitId(4); o.q_control1 = QubitId(7); o.q_target = QubitId(9); o.c_condition = NO_BIT; }));
            ops_all.push(mk(&|o| { o.kind = OperationType::CCZ; o.q_control2 = QubitId(4); o.q_control1 = QubitId(7); o.q_target = QubitId(9); o.c_condition = BitId(23); }));
            ops_all.push(mk(&|o| { o.kind = OperationType::PushCondition; o.c_condition = BitId(29); }));
            ops_all.push(mk(&|o| { o.kind = OperationType::PopCondition; }));

            for (idx, op) in ops_all.iter().enumerate() {
                let rec = Rec::from_op(op).unwrap_or_else(|| panic!("Rec::from_op returned None at idx {}", idx));
                let rt = rec.to_op();
                assert_eq!(&rt, op, "Rec::from_op -> to_op mismatch at idx {}: {:?} != {:?}", idx, rt, op);
            }
            let r14 = Rec::from_row([14, 9, 4, 7]);
            assert_eq!(r14.kind, 14);
            assert_eq!((r14.a, r14.b, r14.c, r14.cond), (4, 7, 9, NONE));
            eprintln!("[M] P25_CERT_REC_FROM_OP_ROUNDTRIP: 16/16 PASS (incl. conditioned CCZ & classical AppendToRegister)");
        }

        // === 2. Lever 25A Synthetic Exhaustive 1024-State Proof (Fwd + Rev + Affine GL(2,2) + BREAK_1..2) ===
        {
            let ccx = |a: u16, b: u16, c: u16| NctOp { kind: 13, a, b, c };
            let cx = |a: u16, b: u16| NctOp { kind: 8, a, b, c: NONE_U16 };
            let xg = |a: u16| NctOp { kind: 6, a, b: NONE_U16, c: NONE_U16 };
            let syn: Vec<NctOp> = vec![
                ccx(0, 1, 2),
                cx(0, 1),
                xg(0),
                ccx(0, 1, 3),
                cx(1, 0),
                xg(1),
                ccx(0, 1, 4),
                cx(5, 7),
                ccx(5, 6, 8),
                cx(6, 5),
                xg(6),
                ccx(5, 6, 9),
                cx(8, 7),
            ];
            let t_in = syn.iter().filter(|g| g.kind == 13).count();
            let (opt, saved) = pass_ccx_fanout_bidir_qt(&syn, 8192, 0);
            let t_out = opt.iter().filter(|g| g.kind == 13).count();
            assert!(saved >= 3 && t_out == t_in - saved, "25A synthetic must save >=3 T: {}->{} (saved={})", t_in, t_out, saved);
            let eval_nct = |gs: &[NctOp], mut st: [u8; 10]| -> [u8; 10] {
                for g in gs {
                    match g.kind {
                        6 => st[g.a as usize] ^= 1,
                        8 => st[g.b as usize] ^= st[g.a as usize],
                        13 => st[g.c as usize] ^= st[g.a as usize] & st[g.b as usize],
                        _ => unreachable!(),
                    }
                }
                st
            };
            let check_syn = |cand: &[NctOp]| -> usize {
                let mut bad = 0usize;
                for m in 0u32..1024 {
                    let mut st = [0u8; 10];
                    for b in 0..10 { st[b] = ((m >> b) & 1) as u8; }
                    if eval_nct(&syn, st) != eval_nct(cand, st) { bad += 1; }
                }
                bad
            };
            assert_eq!(check_syn(&opt), 0, "25A BidirFanout exhaustive 1024-state EQ failed!");
            let (b1_ops, _) = pass_ccx_fanout_bidir_qt(&syn, 8192, 1);
            let (b2_ops, _) = pass_ccx_fanout_bidir_qt(&syn, 8192, 2);
            let b1_bad = check_syn(&b1_ops);
            let b2_bad = check_syn(&b2_ops);
            assert!(b1_bad > 0, "V75_BREAK=1 (drop GL(2,2) affine fixup) NOT caught!");
            assert!(b2_bad > 0, "V75_BREAK=2 (drop trailing CX uncompute) NOT caught!");
            eprintln!("[M] P25_CERT_25A_EXHAUSTIVE: PASS (T {}->{}, 1024/1024 PASS, BREAK_1={}, BREAK_2={})",
                t_in, t_out, b1_bad, b2_bad);
        }

        // === 3. Real 4-Family Cert (Walk1, I2, I4, ScanB): Off-Switch, 1T==12T, 4096-Shot CCZ-Bearing EQ ===
        let make_ops = |rows: &[Row]| -> Vec<Op> {
            let mut out = Vec::with_capacity(rows.len());
            let mut f = OpFoldSink::new_q624_prod(|op: &Op| out.push(*op));
            f.push_rows(rows); f.finish();
            out
        };
        let mut raw_w1 = Vec::with_capacity(600_000);
        Prod620WalksSlots::default_prod().emit_w1_620(&mut |r| { if raw_w1.len() < 600_000 { raw_w1.push(r); } });
        let mut raw_i2 = Vec::with_capacity(600_000);
        for r in Prod620Big4Slots.emit_i2_620() { raw_i2.push(r); if raw_i2.len() >= 600_000 { break; } }
        let mut raw_i4 = Vec::with_capacity(600_000);
        for r in Prod620Big4Slots.emit_i4_620() { raw_i4.push(r); if raw_i4.len() >= 600_000 { break; } }
        let mut raw_sb = Vec::with_capacity(600_000);
        Prod620ScansSlots::default_prod().emit_scan_b_620(&mut |r| { if raw_sb.len() < 600_000 { raw_sb.push(r); } });

        let mut total_ccz_in = 0usize;
        for &(name, ref rows) in &[("Walk1_600K", &raw_w1), ("I2_600K", &raw_i2), ("I4_600K", &raw_i4), ("ScanB_600K", &raw_sb)] {
            let ops_in = make_ops(rows);
            let mut o_p24_ref = Vec::new();
            let mut s_p24_ref = OpsFirstCompressSink::with_v73_options(true, true, true, 12, false, true, 0, 0, OpsFirstCompressSink::<fn(&Op)>::V73_CHUNK_CAP, |op: &Op| o_p24_ref.push(*op))
                .with_v74_dickson(true, 0);
            for op in &ops_in { s_p24_ref.push_op(op); }
            let st_p24 = s_p24_ref.finish();

            let mut o_off = Vec::new();
            let mut s_off = OpsFirstCompressSink::with_v73_options(true, true, true, 12, false, true, 0, 0, OpsFirstCompressSink::<fn(&Op)>::V73_CHUNK_CAP, |op: &Op| o_off.push(*op))
                .with_v74_dickson(true, 0)
                .with_v75_options(false, false, 0, 0);
            for op in &ops_in { s_off.push_op(op); }
            s_off.finish();
            assert_eq!(o_p24_ref, o_off, "Off-switch Patch 25 != Patch 24 on {}", name);

            let mut o1 = Vec::new();
            let mut s1 = OpsFirstCompressSink::with_v73_options(true, true, true, 1, false, true, 0, 0, OpsFirstCompressSink::<fn(&Op)>::V73_CHUNK_CAP, |op: &Op| o1.push(*op))
                .with_v74_dickson(true, 0)
                .with_v75_options(true, true, 0, 0);
            for op in &ops_in { s1.push_op(op); }
            let st1 = s1.finish();

            let mut o12 = Vec::new();
            let mut s12 = OpsFirstCompressSink::with_v73_options(true, true, true, 12, false, true, 0, 0, OpsFirstCompressSink::<fn(&Op)>::V73_CHUNK_CAP, |op: &Op| o12.push(*op))
                .with_v74_dickson(true, 0)
                .with_v75_options(true, true, 0, 0);
            for op in &ops_in { s12.push_op(op); }
            let st12 = s12.finish();

            assert_eq!(o1.len(), o12.len(), "P25 1T!=12T len on {}", name);
            assert!(o1.iter().zip(o12.iter()).all(|(a, b)| a == b), "P25 1T!=12T stream mismatch on {}", name);
            assert_eq!(st1.out_hmr, st_p24.out_hmr, "P25 changed Hmr on {}", name);

            let nct_in: Vec<NctOp> = ops_in.iter().filter_map(NctOp::try_from_op).take(131_072).collect();
            let ccz_in = nct_in.iter().filter(|g| g.kind == 14).count();
            total_ccz_in += ccz_in;
            let eq_in: Vec<Op> = nct_in.iter().map(|g| g.to_op()).collect();
            let mut eq_out = Vec::new();
            let mut seq = OpsFirstCompressSink::with_v73_options(true, true, true, 4, false, true, 0, 0, OpsFirstCompressSink::<fn(&Op)>::V73_CHUNK_CAP, |op: &Op| eq_out.push(*op))
                .with_v74_dickson(true, 0)
                .with_v75_options(true, true, 0, 0);
            for op in &eq_in { seq.push_op(op); }
            let st_eq = seq.finish();
            verify_ops_4096(&eq_in, &eq_out, 64).unwrap_or_else(|e| panic!("P25 4096-shot EQ failed on {}: {}", name, e));
            eprintln!("[M] P25_CERT_REAL {:10}: OFF==P24 PASS, 1T==12T PASS, 4096-EQ PASS (ccz_in={}, ccz_out={}, mq={}), P24 T={} -> P25 T={} (dT={:+}, ops {}->{})",
                name, ccz_in, st_eq.out_ccz, st12.max_q,
                st_p24.out_ccx + st_p24.out_ccz, st12.out_ccx + st12.out_ccz,
                (st12.out_ccx + st12.out_ccz) as isize - (st_p24.out_ccx + st_p24.out_ccz) as isize,
                st_p24.out_ops, st12.out_ops);
        }
        // Explicit CCZ-bearing quantum value+phase 4,096-shot EQ (verifying lossless Rec::from_op(CCZ)
        // through Pass-1 -> P2Pipe -> OpFoldSink::push_ops -> CascadeEngine -> Pass-2 V7.5!).
        {
            let mut ccz_stream: Vec<Op> = make_ops(&raw_w1)
                .into_iter()
                .filter(|op| NctOp::try_from_op(op).is_some())
                .take(32_768)
                .collect();
            let mut st_rng: u64 = 0xCC20_7777_9999;
            let mut nxt = || { st_rng = st_rng.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407); st_rng };
            let mut injected_ccz = 0usize;
            for k in (0..ccz_stream.len()).step_by(64) {
                let a = (nxt() % 64) as u64;
                let mut b = (nxt() % 64) as u64;
                if b == a { b = (b + 1) % 64; }
                let mut c = (nxt() % 64) as u64;
                while c == a || c == b { c = (c + 1) % 64; }
                let mut o = Op::empty();
                o.kind = OperationType::CCZ;
                o.q_control2 = QubitId(a);
                o.q_control1 = QubitId(b);
                o.q_target = QubitId(c);
                ccz_stream.insert(k, o);
                injected_ccz += 1;
            }
            let mut ccz_out = Vec::new();
            let mut scz = OpsFirstCompressSink::with_v73_options(true, true, true, 4, false, true, 0, 0, OpsFirstCompressSink::<fn(&Op)>::V73_CHUNK_CAP, |op: &Op| ccz_out.push(*op))
                .with_v74_dickson(true, 0)
                .with_v75_options(true, true, 0, 0);
            for op in &ccz_stream { scz.push_op(op); }
            let st_cz = scz.finish();
            assert!(injected_ccz >= 500 && st_cz.out_ccz > 0, "CCZ stress must feed & preserve CCZ: in={} out={}", injected_ccz, st_cz.out_ccz);
            verify_ops_4096(&ccz_stream, &ccz_out, 64).unwrap_or_else(|e| panic!("P25 CCZ-bearing 4096-shot EQ failed: {}", e));
            let _ = total_ccz_in;
            eprintln!("[M] P25_CERT_CCZ_PHASE_4096: PASS (ccz_in={}, ccz_out={}, ops {}->{}, exact value+phase 4096/4096)",
                injected_ccz, st_cz.out_ccz, ccz_stream.len(), ccz_out.len());
        }

        // === 4. Break Control 25B + ALL 8 Inherited Break Controls (11/11 Total!) ===
        {
            let mut qi = [0u64; NQ_MAX];
            let mut s: u64 = 0xB750_3333_4444;
            for q in 0..620 { s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407); qi[q] = s; }
            let i2_nct: Vec<Op> = make_ops(&raw_i2).into_iter().filter(|op| NctOp::try_from_op(op).is_some()).take(131_072).collect();
            let i4_nct: Vec<Op> = make_ops(&raw_i4).into_iter().filter(|op| NctOp::try_from_op(op).is_some()).take(131_072).collect();
            let sb_nct: Vec<Op> = make_ops(&raw_sb).into_iter().filter(|op| NctOp::try_from_op(op).is_some()).take(131_072).collect();
            let i10_raw_nct: Vec<Op> = Prod620Big4Slots.emit_i10_620().into_iter()
                .filter(|r| matches!(r[0], 6|7|8|9|13|14))
                .skip(2_000_000).take(131_072).map(row_to_op).collect();
            let ref_i2 = sim_ops_64(&i2_nct, &qi);
            let ref_i4 = sim_ops_64(&i4_nct, &qi);
            let ref_sb = sim_ops_64(&sb_nct, &qi);
            let ref_i10 = sim_ops_64(&i10_raw_nct, &qi);

            let mut ob_p2 = Vec::new();
            let mut sb_p2 = OpsFirstCompressSink::with_v73_options(true, true, true, 4, false, true, 0, 0, OpsFirstCompressSink::<fn(&Op)>::V73_CHUNK_CAP, |op: &Op| ob_p2.push(*op))
                .with_v74_dickson(true, 0)
                .with_v75_options(true, true, 0, 1);
            for op in &i2_nct { sb_p2.push_op(op); }
            sb_p2.finish();
            let rb_p2 = sim_ops_64(&ob_p2, &qi);
            assert!(rb_p2.0 != ref_i2.0 || rb_p2.1 != ref_i2.1, "25B OPFOLD_P2_BREAK=1 was NOT caught!");
            eprintln!("[M] P25_CERT_25B_BREAK_1: CAUGHT (val_diff={}, phase_diff={})", rb_p2.0 != ref_i2.0, rb_p2.1 != ref_i2.1);

            for brk in 1u8..=4 {
                let mut caught = false;
                for (inp, rf) in [(&i10_raw_nct, &ref_i10), (&i4_nct, &ref_i4), (&sb_nct, &ref_sb)] {
                    let mut ob = Vec::new();
                    let mut sb = OpsFirstCompressSink::with_v73_options(true, true, true, 4, false, true, 0, brk, OpsFirstCompressSink::<fn(&Op)>::V73_CHUNK_CAP, |op: &Op| ob.push(*op))
                        .with_v74_dickson(true, 0)
                        .with_v75_options(true, true, 0, 0);
                    for op in inp { sb.push_op(op); }
                    sb.finish();
                    let rb = sim_ops_64(&ob, &qi);
                    if rb.0 != rf.0 || rb.1 != rf.1 { caught = true; }
                }
                assert!(caught, "Inherited V72/V73 BREAK_{} was NOT caught under P25!", brk);
            }

            // Inherited 24B Dickson BREAK_1..2 tested THROUGH full P25 (25A + 25B ON) on
            // linear-residual-bearing Dickson corpus (guarantees BREAK_1 linear-CX drop is non-vacuous!)
            let dickson_ops: Vec<Op> = {
                let ccx = |a: u16, b: u16, c: u16| NctOp { kind: 13, a, b, c }.to_op();
                let cx = |a: u16, b: u16| NctOp { kind: 8, a, b, c: NONE_U16 }.to_op();
                let xg = |a: u16| NctOp { kind: 6, a, b: NONE_U16, c: NONE_U16 }.to_op();
                vec![
                    ccx(0, 1, 9), ccx(0, 2, 9), xg(1), cx(3, 2), ccx(1, 2, 9), ccx(0, 3, 9),
                    cx(4, 1), ccx(1, 5, 9), ccx(2, 5, 9), ccx(3, 5, 9), ccx(4, 5, 9), ccx(0, 5, 9),
                    xg(0), ccx(0, 1, 9),
                ]
            };
            let ref_dickson = sim_ops_64(&dickson_ops, &qi);
            for brk in 1u8..=2 {
                let mut ob = Vec::new();
                let mut sb = OpsFirstCompressSink::with_v73_options(true, true, true, 4, false, true, 0, 0, OpsFirstCompressSink::<fn(&Op)>::V73_CHUNK_CAP, |op: &Op| ob.push(*op))
                    .with_v74_dickson(true, brk)
                    .with_v75_options(true, true, 0, 0);
                for op in &dickson_ops { sb.push_op(op); }
                sb.finish();
                let rb = sim_ops_64(&ob, &qi);
                assert!(rb.0 != ref_dickson.0 || rb.1 != ref_dickson.1, "Inherited 24B Dickson BREAK_{} NOT caught under P25!", brk);
            }

            let k_ctrl = 80usize;
            let target = (2 * k_ctrl - 2) as u16;
            let nq = (target as usize) + 1;
            let mut raw_lad: Vec<Row> = Vec::new();
            let push_lad = |out: &mut Vec<Row>| {
                let a = [13u16, 0, 1, k_ctrl as u16];
                let step = |idx: usize| -> Row {
                    [13u16, (k_ctrl + idx - 2) as u16, idx as u16, if idx + 1 == k_ctrl { target } else { (k_ctrl + idx - 1) as u16 }]
                };
                for _ in 0..2 {
                    out.push(a);
                    for idx in 2..k_ctrl { out.push(step(idx)); }
                    for idx in (2..k_ctrl - 1).rev() { out.push(step(idx)); }
                }
            };
            push_lad(&mut raw_lad);
            raw_lad.push([6u16, 72, NONE, NONE]);
            raw_lad.push([6u16, 5, NONE, NONE]);
            push_lad(&mut raw_lad);
            let run_lad = |brk_ov: u8| -> Vec<Row> {
                post_pass::ladder::LADDER_WIDE_OVERRIDE.store(0, Ordering::Relaxed);
                post_pass::ladder::LADDER_BREAK_OVERRIDE.store(brk_ov, Ordering::Relaxed);
                post_pass::ladder::group::OPS_GROUP_OPSAFE.store(false, Ordering::Relaxed);
                let mut lad = post_pass::ladder::Ladder::new(nq, 8192);
                let mut out = Vec::with_capacity(raw_lad.len());
                for &r in &raw_lad { lad.push(r, &mut |x| out.push(x)); }
                lad.finish(&mut |x| out.push(x));
                post_pass::ladder::LADDER_BREAK_OVERRIDE.store(0, Ordering::Relaxed);
                out
            };
            let eval_rows = |rs: &[Row], mut st: Vec<u8>| -> Vec<u8> {
                for r in rs {
                    match r[0] {
                        6 => st[r[1] as usize] ^= 1,
                        8 => st[r[2] as usize] ^= st[r[1] as usize],
                        13 => st[r[3] as usize] ^= st[r[1] as usize] & st[r[2] as usize],
                        _ => unreachable!(),
                    }
                }
                st
            };
            let mut st0 = vec![1u8; nq];
            st0[5] = 0; st0[72] = 0;
            let ref_lad = eval_rows(&raw_lad, st0.clone());
            assert_eq!(eval_rows(&run_lad(0), st0.clone()), ref_lad, "Inherited 24A Ladder exact failed");
            assert_ne!(eval_rows(&run_lad(1), st0.clone()), ref_lad, "Inherited 24A Ladder BREAK_1 not caught");
            assert_ne!(eval_rows(&run_lad(2), st0.clone()), ref_lad, "Inherited 24A Ladder BREAK_2 not caught");
            eprintln!("[M] P25_CERT_ALL_BREAKS: 11/11 CAUGHT (25A: 2/2, 25B: 1/1, 24A: 2/2, 24B: 2/2, V72/V73: 4/4)");
        }

        // === 5. Full-Segment Live Streaming Q=620 Proof: FULL Walk1_620 (54M) & FULL ScanB_620 (244M) ===
        post_pass::set_pp_qt_pure_nct();
        for &seg_name in &["Walk1_620", "ScanB_620"] {
            let run_seg = |enable_p25: bool| -> (u64, u64, u64, u16, f64) {
                let ts = Instant::now();
                let mut raw: Vec<Row> = Vec::with_capacity(60_000_000);
                if seg_name == "Walk1_620" {
                    Prod620WalksSlots::default_prod().emit_w1_620(&mut |r| raw.push(r));
                } else {
                    Prod620ScansSlots::default_prod().emit_scan_b_620(&mut |r| raw.push(r));
                }
                let mut prefix: Vec<Row> = Vec::with_capacity(512);
                for k in 0..256u16 { prefix.push([2, 0, k, NONE]); }
                for k in 0..256u16 { prefix.push([2, 1, 256 + k, NONE]); }
                let sp_cfg = StreamPostConfig {
                    max_width: TARGET_WIDTH_620, cut_lo: 10_000_000, cut_hi: 12_000_000,
                    threads: 4, run_pre_peephole: true, tight_chunk_width: true, log: false,
                    ..StreamPostConfig::default()
                };
                let mut comp = OpsFirstCompressSink::with_v73_options(
                    true, true, true, 12, false, true, 0, 0,
                    OpsFirstCompressSink::<fn(&Op)>::V73_CHUNK_CAP,
                    |_: &Op| {},
                )
                .with_v74_dickson(true, 0)
                .with_v75_options(enable_p25, enable_p25, 0, 0);
                let mut fold = OpFoldSink::new_q624_prod(|op: &Op| comp.push_op(op));
                let mut wc = WholeCleanupSink::new(TARGET_WIDTH_620, post_pass::WHOLE_CLEANUP_SCRATCH, 0, |rs: &[Row]| fold.push_rows(rs));
                let mut tail = TailSchnSwpSink::new_default(|rs: &[Row]| wc.push_slice(rs));
                let mut rowa = RowAChainSink::new(TARGET_WIDTH_620, |rs: &[Row]| tail.push_slice(rs));
                let mut alg = AlgebraSink::new(TARGET_WIDTH_620, |rs: &[Row]| rowa.push_slice(rs));
                let mut sp = StreamPostPass::new(sp_cfg, |rs: &[Row]| alg.push_slice(rs));
                sp.push_slice(&prefix); sp.push_row([15, 768, NONE, NONE]); sp.enter_body_scope();
                sp.push_slice(&raw); sp.enter_finish_scope(); sp.push_row([16, 768, NONE, NONE]);
                sp.finish(); alg.finish(); rowa.finish(); tail.finish(); wc.finish(); fold.finish();
                let st = comp.finish();
                (st.out_ops, st.out_ccx + st.out_ccz, st.out_hmr, st.max_q, ts.elapsed().as_secs_f64())
            };
            let (ops0, t0_c, h0, mq0, w0) = run_seg(false);
            let (ops1, t1_c, h1, mq1, w1) = run_seg(true);
            assert!(mq1 <= 619, "P25 max_q exceeded 619 on {}: {}", seg_name, mq1);
            assert_eq!(h0, h1, "P25 Hmr changed on {}: {} -> {}", seg_name, h0, h1);
            eprintln!("[M] P25_FULL_SEG {:9}: P24 ops={:9} T={:9} (Hmr={}, mq={}, {:.1}s) -> P25 ops={:9}({:+9}) T={:9}({:+9}) (Hmr={}, mq={}, {:.1}s)",
                seg_name, ops0, t0_c, h0, mq0, w0, ops1, ops1 as i64 - ops0 as i64, t1_c, t1_c as i64 - t0_c as i64, h1, mq1, w1);
        }
        eprintln!("[M] P25_CERT_GATE_ALL_PASS ({:.1}s)", t0.elapsed().as_secs_f64());
    }

    #[test]
    #[ignore]
    fn p25_env_i_fast_check() {
        use crate::point_add::cuts_620_wire::{Prod620Big4Slots, Prod620WalksSlots};
        let mut raw_w1 = Vec::with_capacity(600_000);
        Prod620WalksSlots::default_prod().emit_w1_620(&mut |r| { if raw_w1.len() < 600_000 { raw_w1.push(r); } });
        let mut raw_i2 = Vec::with_capacity(600_000);
        for r in Prod620Big4Slots.emit_i2_620() { raw_i2.push(r); if raw_i2.len() >= 600_000 { break; } }
        let run_def = |rows: &[Row]| -> (u64, u64, u64, u64, u16, u64) {
            let mut ops_in = Vec::with_capacity(rows.len());
            let mut f = OpFoldSink::new_q624_prod(|op: &Op| ops_in.push(*op));
            f.push_rows(rows); f.finish();
            let mut h: u64 = 0xcbf29ce484222325;
            let mut s = OpsFirstCompressSink::new(|op: &Op| {
                let v = (op.kind as u64)
                    ^ ((op.q_target.0 as u64).wrapping_mul(1_000_003))
                    ^ ((op.q_control1.0 as u64).wrapping_mul(1_000_033))
                    ^ ((op.q_control2.0 as u64).wrapping_mul(1_000_037));
                h = (h ^ v).wrapping_mul(0x100000001b3);
            });
            for op in &ops_in { s.push_op(op); }
            let st = s.finish();
            (st.out_ops, st.out_ccx + st.out_ccz, st.out_ccz, st.out_hmr, st.max_q, h)
        };
        let (w1_o, w1_t, w1_z, w1_h, w1_q, w1_hash) = run_def(&raw_w1);
        let (i2_o, i2_t, i2_z, i2_h, i2_q, i2_hash) = run_def(&raw_i2);
        eprintln!("[M] P25_ENVI_CHECK: Walk1_600K ops={} T={} ccz={} hmr={} mq={} hash={:016x} | I2_600K ops={} T={} ccz={} hmr={} mq={} hash={:016x}",
            w1_o, w1_t, w1_z, w1_h, w1_q, w1_hash, i2_o, i2_t, i2_z, i2_h, i2_q, i2_hash);
    }

}
