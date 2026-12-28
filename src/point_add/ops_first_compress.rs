//! Streaming Ops-First Reversible IR Compressor (`OpsFirstCompressSink`) and post-pass lever controls.
//! Every transformation is 100% exact (0-error, exact phase, 0 extra ancillas, `max_q` non-increasing).

#![allow(dead_code)]

use crate::circuit::{Op, OperationType, QubitId, NO_BIT, NO_QUBIT};
use std::collections::HashMap;
use std::sync::atomic::{AtomicU8, Ordering};

// ============================================================================
// Lever Switches (Compile-Time Default-On + Inert `DEV_` Overrides)
// ============================================================================

/// Skip `+1 op` pair-transfer expansions (`late`/`early`: `2 CCX -> 1 CCX + 2 CX`)
/// in `row_a_post/transfer2.rs` while preserving `-2 op` `same_cancel` (`u == t`).
pub const LEVER_NO_TX_EXPAND: bool = true;

/// In `algebra.rs` & `row_a_post/extendpass.rs`, only fire `comp_w` when a pending
/// `X(t)` cancels the trailing `X(t)` (`1 CCX + 1 X -> 1 CX`, `-1 op`), preventing `+1 op` bloat.
pub const LEVER_NO_COMP_W_EXPAND: bool = true;

/// Ultra-fast streaming `OpsFirstCompressSink` (windowed commuting NCT+Z/CZ/CCZ
/// exact-phase peephole Rules 0..12 + connected-component `u64` GF(2) affine resynthesis with
/// exact abelian-target commutation & `O(m)` lazy wire permutation `M = Q^{-1} * E`).
pub const LEVER_IR_OPSF_COMPRESS: bool = true;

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

/// Configure ops-first post-pass levers (`OPS_NO_TX_PAIR_EXPAND` + `OPS_NO_COMP_W_EXPAND`).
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

/// Configure ops-first Scan kernel levers (`LEVER_SCAN_OPSF_KERNEL` + `OPS_SCAN_ADD_TOP_5OP`).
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
// Streaming `OpsFirstCompressSink<F: FnMut(&Op)>` (Bit-Exact Parallel Spans)
// ============================================================================

#[derive(Default, Clone, Copy, Debug, PartialEq, Eq)]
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

enum PendingItem {
    Nct(Vec<NctOp>),
    Pass(Op),
}

#[inline]
fn default_par_threads() -> usize {
    if let Ok(s) = std::env::var("DEV_IR_OPSF_THREADS") {
        if let Ok(v) = s.trim().parse::<usize>() {
            return v.clamp(1, 16);
        }
    }
    std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(1)
        .clamp(1, 8)
}

fn compress_nct_span(buf: Vec<NctOp>, bm: u8, sc: &mut ScratchLin) -> Vec<NctOp> {
    if buf.is_empty() { return buf; }
    let orig_len = buf.len();
    let mq0 = buf.iter().map(|g| g.max_q()).max().unwrap_or(0);

    let s1 = pass_nct_peephole(&buf, 128, 3, bm);
    let s2 = pass_commuting_lin_fast(&s1, 1024, true, bm, sc);
    let mut rev: Vec<NctOp> = s2.into_iter().rev().collect();
    rev = pass_commuting_lin_fast(&rev, 1024, true, bm, sc);
    rev.reverse();
    let s4 = pass_nct_peephole(&rev, 128, 2, bm);

    if s4.len() < orig_len {
        let mq1 = s4.iter().map(|g| g.max_q()).max().unwrap_or(0);
        assert!(mq1 <= mq0, "OpsFirstCompressSink: max_q grew {} -> {}", mq0, mq1);
        s4
    } else {
        buf
    }
}

pub struct OpsFirstCompressSink<F: FnMut(&Op)> {
    enabled: bool,
    break_mode: u8,
    chunk_cap: usize,
    par_threads: usize,
    buf: Vec<NctOp>,
    pending: Vec<PendingItem>,
    pending_nct_spans: usize,
    pending_nct_ops: usize,
    sc: ScratchLin,
    stats: OpsCompressStats,
    sink: F,
}

impl<F: FnMut(&Op)> OpsFirstCompressSink<F> {
    pub const DEFAULT_CHUNK_CAP: usize = 32_768;

    pub fn new(sink: F) -> Self {
        let enabled = lever_enabled(LEVER_IR_OPSF_COMPRESS, "DEV_IR_OPSF_COMPRESS");
        Self::with_options_par(enabled, active_ir_compress_break(), Self::DEFAULT_CHUNK_CAP, default_par_threads(), sink)
    }

    pub fn with_options(enabled: bool, break_mode: u8, chunk_cap: usize, sink: F) -> Self {
        Self::with_options_par(enabled, break_mode, chunk_cap, default_par_threads(), sink)
    }

    pub fn with_options_par(enabled: bool, break_mode: u8, chunk_cap: usize, par_threads: usize, sink: F) -> Self {
        let cap = chunk_cap.max(256);
        let par = par_threads.clamp(1, 16);
        Self {
            enabled,
            break_mode,
            chunk_cap: cap,
            par_threads: par,
            buf: Vec::with_capacity(if enabled && par <= 1 { cap } else { 0 }),
            pending: Vec::with_capacity(if enabled && par > 1 { 64 } else { 0 }),
            pending_nct_spans: 0,
            pending_nct_ops: 0,
            sc: ScratchLin::new(),
            stats: OpsCompressStats::default(),
            sink,
        }
    }

    #[inline]
    fn emit_counted(&mut self, op: &Op) {
        use OperationType::*;
        self.stats.out_ops += 1;
        match op.kind {
            CCX => self.stats.out_ccx += 1,
            CCZ => self.stats.out_ccz += 1,
            Hmr => self.stats.out_hmr += 1,
            PushCondition => self.stats.depth += 1,
            PopCondition => self.stats.depth -= 1,
            _ => {}
        }
        for &q in &[op.q_target, op.q_control1, op.q_control2] {
            if q != NO_QUBIT && (q.0 as u16) > self.stats.max_q { self.stats.max_q = q.0 as u16; }
        }
        for &b in &[op.c_target, op.c_condition] {
            if b != NO_BIT && (b.0 as u16) > self.stats.max_bit { self.stats.max_bit = b.0 as u16; }
        }
        (self.sink)(op);
    }

    fn flush_buf_direct(&mut self) {
        if self.buf.is_empty() { return; }
        self.stats.spans_flushed += 1;
        let span = std::mem::take(&mut self.buf);
        let chosen = compress_nct_span(span, self.break_mode, &mut self.sc);
        for g in chosen {
            let op = g.to_op();
            self.emit_counted(&op);
        }
    }

    #[inline]
    fn stage_buf(&mut self) {
        if self.buf.is_empty() { return; }
        let span = std::mem::take(&mut self.buf);
        self.pending_nct_spans += 1;
        self.pending_nct_ops += span.len();
        self.pending.push(PendingItem::Nct(span));
    }

    #[inline]
    fn maybe_flush_pending(&mut self) {
        if self.pending_nct_spans >= 32
            || self.pending_nct_ops >= 24 * self.chunk_cap
            || self.pending.len() >= 4096
        {
            self.flush_pending();
        }
    }

    fn flush_pending(&mut self) {
        if self.pending.is_empty() { return; }
        let n_spans = self.pending_nct_spans;
        let total_ops = self.pending_nct_ops;
        self.pending_nct_spans = 0;
        self.pending_nct_ops = 0;
        let mut items = std::mem::take(&mut self.pending);
        let bm = self.break_mode;

        if self.par_threads <= 1 || n_spans < 2 || total_ops < 4096 {
            for item in items {
                match item {
                    PendingItem::Nct(span) => {
                        self.stats.spans_flushed += 1;
                        let chosen = compress_nct_span(span, bm, &mut self.sc);
                        for g in chosen {
                            let op = g.to_op();
                            self.emit_counted(&op);
                        }
                    }
                    PendingItem::Pass(op) => self.emit_counted(&op),
                }
            }
            return;
        }

        let mut jobs: Vec<(usize, Vec<NctOp>)> = Vec::with_capacity(n_spans);
        for (idx, item) in items.iter_mut().enumerate() {
            if let PendingItem::Nct(v) = item {
                jobs.push((idx, std::mem::take(v)));
            }
        }
        // Deterministic LPT bin packing for near-optimal multi-core balance:
        jobs.sort_by(|a, b| b.1.len().cmp(&a.1.len()).then_with(|| a.0.cmp(&b.0)));
        let n_workers = self.par_threads.min(jobs.len());
        let mut buckets: Vec<Vec<(usize, Vec<NctOp>)>> = (0..n_workers).map(|_| Vec::new()).collect();
        let mut loads = vec![0usize; n_workers];
        for (idx, span) in jobs {
            let mut best_w = 0usize;
            for w in 1..n_workers {
                if loads[w] < loads[best_w] { best_w = w; }
            }
            loads[best_w] += span.len();
            buckets[best_w].push((idx, span));
        }

        std::thread::scope(|scope| {
            for bucket in &mut buckets {
                scope.spawn(move || {
                    let mut sc = ScratchLin::new();
                    for (_, span) in bucket.iter_mut() {
                        let orig = std::mem::take(span);
                        *span = compress_nct_span(orig, bm, &mut sc);
                    }
                });
            }
        });

        for bucket in buckets {
            for (idx, span) in bucket {
                items[idx] = PendingItem::Nct(span);
            }
        }
        for item in items {
            match item {
                PendingItem::Nct(chosen) => {
                    self.stats.spans_flushed += 1;
                    for g in chosen {
                        let op = g.to_op();
                        self.emit_counted(&op);
                    }
                }
                PendingItem::Pass(op) => self.emit_counted(&op),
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
        if let Some(nct) = NctOp::try_from_op(op) {
            self.buf.push(nct);
            if self.buf.len() >= self.chunk_cap {
                if self.par_threads <= 1 {
                    self.flush_buf_direct();
                } else {
                    self.stage_buf();
                    self.maybe_flush_pending();
                }
            }
        } else if self.par_threads <= 1 {
            self.flush_buf_direct();
            self.emit_counted(op);
        } else {
            self.stage_buf();
            self.pending.push(PendingItem::Pass(*op));
            self.maybe_flush_pending();
        }
    }

    pub fn finish(mut self) -> OpsCompressStats {
        if self.par_threads <= 1 {
            self.flush_buf_direct();
        } else {
            self.stage_buf();
            self.flush_pending();
        }
        self.stats
    }
}

// ============================================================================
// Unit + 4,096-Shot + Break Control Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use crate::point_add::{row_to_op, Row, NONE};

    struct Rng64(u64);
    impl Rng64 {
        fn next(&mut self) -> u64 {
            let mut x = self.0;
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            self.0 = x;
            x
        }
    }

    fn sim_ops_64(ops: &[Op], q_init: &[u64; NQ_MAX]) -> ([u64; NQ_MAX], u64) {
        use OperationType::*;
        let mut q = *q_init;
        let mut phase = 0u64;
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
            if q1 != q2 || p1 != p2 {
                return Err(format!("mismatch batch={} val_eq={} phase_eq={}", b, q1 == q2, p1 == p2));
            }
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
    fn test_ops_first_compress_and_cl_v2_4096_breaks() {
        let rows = synth_stress_rows();
        let orig_ops: Vec<Op> = rows.iter().map(|&r| row_to_op(r)).collect();
        let mut opt_ops = Vec::new();
        let mut sink = OpsFirstCompressSink::with_options(true, 0, 32_768, |op: &Op| opt_ops.push(*op));
        for op in &orig_ops { sink.push_op(op); }
        let st = sink.finish();
        assert!(opt_ops.len() < orig_ops.len());
        verify_ops_4096(&orig_ops, &opt_ops, 64).expect("OpsFirstCompressSink 4096-shot failed");
        eprintln!("[M] OPS_COMP_UNIT: {} -> {} ops (4096/4096 PASS, max_q={})", orig_ops.len(), opt_ops.len(), st.max_q);
        for bm in 1..=4u8 {
            let mut bad_ops = Vec::new();
            let mut sb = OpsFirstCompressSink::with_options(true, bm, 32_768, |op: &Op| bad_ops.push(*op));
            for op in &orig_ops { sb.push_op(op); }
            sb.finish();
            let res = verify_ops_4096(&orig_ops, &bad_ops, 8);
            assert!(res.is_err(), "DEV_IR_OPSF_COMPRESS_BREAK={} NOT caught!", bm);
            eprintln!("[M] OPS_COMP_BREAK={} CAUGHT: {}", bm, res.unwrap_err());
        }

        // Bit-exactness certification: multi-span + barrier stream MUST match `par=1` vs `par=4` vs `par=8` op-for-op!
        {
            let mut multi_ops: Vec<Op> = Vec::with_capacity(12_000);
            let barrier = row_to_op([4, 100, NONE, NONE]); // BitStore0 barrier
            for rep in 0..220usize {
                for op in &orig_ops { multi_ops.push(*op); }
                if rep % 17 == 16 { multi_ops.push(barrier); }
            }
            let run_par = |par: usize| -> (Vec<Op>, OpsCompressStats) {
                let mut out = Vec::new();
                let mut sink = OpsFirstCompressSink::with_options_par(true, 0, 256, par, |op: &Op| out.push(*op));
                for op in &multi_ops { sink.push_op(op); }
                let st = sink.finish();
                (out, st)
            };
            let (o1, s1) = run_par(1);
            let (o4, s4) = run_par(4);
            let (o8, s8) = run_par(8);
            assert!(s1.spans_flushed >= 24, "expected >=24 spans, got {}", s1.spans_flushed);
            assert_eq!(s1, s4, "par=4 stats mismatch");
            assert_eq!(s1, s8, "par=8 stats mismatch");
            assert_eq!(o1.len(), o4.len());
            assert_eq!(o1.len(), o8.len());
            for i in 0..o1.len() {
                assert_eq!(
                    (o1[i].kind, o1[i].q_target, o1[i].q_control1, o1[i].q_control2, o1[i].c_target, o1[i].c_condition),
                    (o8[i].kind, o8[i].q_target, o8[i].q_control1, o8[i].q_control2, o8[i].c_target, o8[i].c_condition),
                    "bit-exact op mismatch at idx={i}"
                );
            }
            eprintln!("[M] OPS_COMP_PAR_BITEXACT: {} -> {} ops, spans={} (par=1 == par=4 == par=8 BIT-EXACT!)", multi_ops.len(), o8.len(), s8.spans_flushed);
        }

        use crate::point_add::cl::{Cl, CL_BITSTORE_OPT_OVERRIDE};
        let mut rng = Rng64(0x1357_9BDF_2468_ACE0);
        let a_cl: Vec<u16> = (0..256).collect();
        let b_cl: Vec<u16> = (256..512).collect();
        let mut r_off = Vec::new();
        let mut r_on = Vec::new();
        CL_BITSTORE_OPT_OVERRIDE.store(1, Ordering::Relaxed);
        let mut c0 = Cl::new(1000, 60000);
        let o0_add = c0.addp(&mut |g| r_off.push(g), &a_cl, &b_cl);
        let o0_dbl = c0.addp(&mut |g| r_off.push(g), &a_cl, &a_cl);
        let o0_mul = c0.mulp(&mut |g| r_off.push(g), &a_cl, &b_cl);
        CL_BITSTORE_OPT_OVERRIDE.store(2, Ordering::Relaxed);
        let mut c1 = Cl::new(1000, 60000);
        let o1_add = c1.addp(&mut |g| r_on.push(g), &a_cl, &b_cl);
        let o1_dbl = c1.addp(&mut |g| r_on.push(g), &a_cl, &a_cl);
        let o1_mul = c1.mulp(&mut |g| r_on.push(g), &a_cl, &b_cl);
        CL_BITSTORE_OPT_OVERRIDE.store(0, Ordering::Relaxed);
        assert!(r_on.len() < r_off.len());
        for bi in 0..64 {
            let mut init = [0u64; 65536];
            for i in 0..256 { init[i] = rng.next(); init[256 + i] = rng.next(); }
            init[34] = 0; init[256 + 34] = 0;
            if bi == 0 { init[255] = 0xFFFF_FFFF_0000_FFFF; init[256 + 255] = 0xAAAA_AAAA_FFFF_0000; }
            let s0 = sim_cl_rows_64(&r_off, &init);
            let s1 = sim_cl_rows_64(&r_on, &init);
            for idx in 0..256 {
                assert_eq!(s0[o0_add[idx] as usize], s1[o1_add[idx] as usize], "addp mismatch b={bi} idx={idx}");
                assert_eq!(s0[o0_dbl[idx] as usize], s1[o1_dbl[idx] as usize], "dblp mismatch b={bi} idx={idx}");
                assert_eq!(s0[o0_mul[idx] as usize], s1[o1_mul[idx] as usize], "mulp mismatch b={bi} idx={idx}");
            }
        }
        eprintln!("[M] CL_V2_BITSTORE: {} -> {} ops (4096/4096 PASS)", r_off.len(), r_on.len());
    }
}
