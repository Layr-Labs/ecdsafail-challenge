//! `LAZY_PHASE` (Measurement-Guarded Pebbling Recompute + Rule S-CZ `CCZ` collapse, `turbo_v5`):
//! exact, zero-extra-qubit, 1x-RAM chunk-streamed post-pass.
//!
//! Mode 1 (`Hmr`-anchored):
//!   `C(t_1..t_k); [hoist Q_w]; Hmr(w -> m); P_m; U(t_k..t_1)`
//!   -> `[hoist Q_w]; Hmr(w -> m); PushCondition(m); C; P_1; U'(m_fix); PopCondition`
//!
//! Mode 2 (`P_m`-anchored, no adjacent `Hmr` needed — catches `MABSORB`'s `BitStore0/BitInvert`
//!   and any pre-existing classical bit `m`):
//!   `C; [classical-only ops writing m]; P_m; U`
//!   - Special `Rule S-CZ` (`CCZ` collapse, `-1.5 T` / `-2.0 T`): when `C = [CCX(a,b->t)]`,
//!     `P_m = [CZ(c,t|m)]`, `U = [CCX(a,b->t)]`, rewrites directly to
//!     `[classical-only ops]; CZ(c,t|m); CCZ(a,b,c|m)` (or `CZ(a,b|m)` if `c == a || c == b`),
//!     cutting `2.0 T -> 0.5 T` (or `0.0 T`) with zero `PushCondition` and zero extra bits!
//!   - General case: `[classical-only ops]; PushCondition(m); C; P_1; U'(m_fix); PopCondition`.
//!
//! Exactness guarantees:
//! - `+0` qubits, at most `+1` classical scratch bit (`m_fix = BitId(nb)`), `0` lambda change.
//! - Frame-exact `z_stack` tracks clean `|0>` wires across `PushCondition`/`PopCondition`
//!   (`z_cur[q] = z_prev[q] && z_cur[q]` at `PopCondition`), while all `Register`/`AppendToRegister`
//!   qubits anywhere in the stream start conservatively dirty.
//! - Every classical bit `m_r` written inside `U` and redirected to `m_fix` is verified dead at
//!   `uncomp_end` via a full backward liveness pass.

use super::lane_a_post::{ChunkOut, Chunks, Drain, Pool};
use crate::circuit::{BitId, Op, OperationType as K, NO_BIT, NO_QUBIT};
use std::collections::VecDeque;
use std::time::Instant;

const LA: usize = 512;
const HIST: usize = 512;
const MAX_HOIST: usize = 4;
const MAX_PM: usize = 32;

#[inline]
fn touches(op: &Op, q: usize) -> bool {
    if q == usize::MAX {
        return false;
    }
    let qid = q as u64;
    (op.q_target != NO_QUBIT && op.q_target.0 == qid)
        || (op.q_control1 != NO_QUBIT && op.q_control1.0 == qid)
        || (op.q_control2 != NO_QUBIT && op.q_control2.0 == qid)
}

#[inline]
fn writes_any(op: &Op, qs: &[usize]) -> bool {
    if qs.is_empty() {
        return false;
    }
    match op.kind {
        K::X | K::CX | K::CCX | K::Hmr | K::R => {
            op.q_target != NO_QUBIT && qs.contains(&(op.q_target.0 as usize))
        }
        K::Swap => {
            (op.q_target != NO_QUBIT && qs.contains(&(op.q_target.0 as usize)))
                || (op.q_control1 != NO_QUBIT && qs.contains(&(op.q_control1.0 as usize)))
        }
        _ => false,
    }
}

#[derive(Clone, Copy)]
struct WinOp {
    op: Op,
    depth: u16,
    target_was_zero: bool,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum SiteMode {
    /// Mode 1: `[hoist Q_w]; Hmr(w -> m); Push(m); C; P_1; U'(m_fix); Pop`
    HmrPush,
    /// Mode 2a: `[hoist classical]; Push(m); C; P_1; U'(m_fix); Pop`
    CondPush,
    /// Mode 2b: `[hoist classical]; CZ(c,t|m); CCZ(a,b,c|m)` (or `CZ(a,b|m)` / `CZ` cancel)
    RuleSCz,
}

struct Site {
    mode: SiteMode,
    comp_start: u32,
    hoist_start: u32,
    pm_start: u32, // for HmrPush: hmr_idx + 1; for CondPush/RuleSCz: center_idx
    pm_end: u32,
    uncomp_end: u32,
    m: BitId,
    depth: u16,
    n_ccx: u32,
    saved_exp_t: f64,
    u_bits_written: Vec<BitId>,
}

fn try_match_site(
    buf: &VecDeque<WinOp>,
    head_idx: usize,
    center_idx: usize,
    min_comp_start: usize,
) -> Option<Site> {
    let buf_end = head_idx + buf.len();
    let lower_bound = head_idx.max(min_comp_start);
    let center = buf[center_idx - head_idx];
    let d = center.depth;

    // Fast-path: Unconditional Rule S-CZ (`CCX(a,b->t); CZ(c,t); CCX(a,b->t) -> CZ(c,t); CCZ(a,b,c)`).
    // Cuts 2.0 T -> 1.0 T (or 0.0 T if c == a || c == b or t not in CZ), works on BOTH clean & dirty t,
    // zero PushCondition, zero extra classical bits!
    if center.op.kind == K::CZ
        && center.op.c_condition == NO_BIT
        && center_idx > lower_bound
        && center_idx + 1 < buf_end
    {
        let prev = buf[center_idx - 1 - head_idx];
        let next = buf[center_idx + 1 - head_idx];
        if prev.depth == d
            && next.depth == d
            && prev.op.kind == K::CCX
            && next.op.kind == K::CCX
            && prev.op.c_condition == NO_BIT
            && next.op.c_condition == NO_BIT
            && prev.op.q_target == next.op.q_target
            && ((prev.op.q_control1 == next.op.q_control1
                && prev.op.q_control2 == next.op.q_control2)
                || (prev.op.q_control1 == next.op.q_control2
                    && prev.op.q_control2 == next.op.q_control1))
        {
            let t = prev.op.q_target;
            let a = prev.op.q_control1;
            let b = prev.op.q_control2;
            let base_w = 0.5f64.powi(d as i32);
            let save_t = if center.op.q_target != t && center.op.q_control1 != t {
                2.0 * base_w
            } else {
                let other = if center.op.q_target == t {
                    center.op.q_control1
                } else {
                    center.op.q_target
                };
                if other == a || other == b {
                    2.0 * base_w
                } else {
                    1.0 * base_w
                }
            };
            return Some(Site {
                mode: SiteMode::RuleSCz,
                comp_start: (center_idx - 1) as u32,
                hoist_start: center_idx as u32,
                pm_start: center_idx as u32,
                pm_end: (center_idx + 1) as u32,
                uncomp_end: (center_idx + 2) as u32,
                m: NO_BIT,
                depth: d,
                n_ccx: 2,
                saved_exp_t: save_t,
                u_bits_written: Vec::new(),
            });
        }
        return None;
    }

    let (is_hmr_mode, w, m, pm_start) = if center.op.kind == K::Hmr
        && center.op.c_condition == NO_BIT
        && center.op.q_target != NO_QUBIT
        && center.op.c_target != NO_BIT
    {
        (true, center.op.q_target.0 as usize, center.op.c_target, center_idx + 1)
    } else if matches!(center.op.kind, K::CZ | K::Z | K::Neg) && center.op.c_condition != NO_BIT {
        // Avoid double-matching right after an Hmr(w -> m) (Mode 1 already handled center_idx - 1)
        if center_idx > lower_bound {
            let prev = buf[center_idx - 1 - head_idx];
            if prev.depth == d
                && prev.op.kind == K::Hmr
                && prev.op.c_condition == NO_BIT
                && prev.op.c_target == center.op.c_condition
            {
                return None;
            }
        }
        (false, usize::MAX, center.op.c_condition, center_idx)
    } else {
        return None;
    };

    // 1. Parse P_m starting at pm_start (non-empty, diagonal, no-op when m == 0, untouched by w).
    let mut pm_end = pm_start;
    let pm_limit = buf_end.min(pm_start + MAX_PM);
    while pm_end < pm_limit {
        let po = buf[pm_end - head_idx];
        if po.depth != d {
            break;
        }
        if matches!(po.op.kind, K::CZ | K::Z | K::Neg)
            && po.op.c_condition == m
            && !touches(&po.op, w)
        {
            pm_end += 1;
        } else if po.op.kind == K::X
            && po.op.c_condition == NO_BIT
            && !touches(&po.op, w)
            && pm_end + 2 < pm_limit
        {
            let p1 = buf[pm_end + 1 - head_idx];
            let p2 = buf[pm_end + 2 - head_idx];
            if p1.depth == d
                && p2.depth == d
                && matches!(p1.op.kind, K::CZ | K::Z)
                && p1.op.c_condition == m
                && !touches(&p1.op, w)
                && p2.op.kind == K::X
                && p2.op.c_condition == NO_BIT
                && p2.op.q_target == po.op.q_target
            {
                pm_end += 3;
            } else {
                break;
            }
        } else {
            break;
        }
    }
    if pm_end == pm_start {
        return None;
    }

    // 2. Collect commuting prefix hoist right before center_idx:
    //    - Mode 1 (Hmr): unconditioned X(w) or CX(c -> w)
    //    - Mode 2 (Cond): classical-only ops (BitStore0/BitStore1/BitInvert) that touch ZERO qubits!
    let mut hoist_start = center_idx;
    let mut hoist_reads: Vec<usize> = Vec::new();
    let mut h_cnt = 0usize;
    while hoist_start > lower_bound && h_cnt < MAX_HOIST {
        let prev = buf[hoist_start - 1 - head_idx];
        if prev.depth != d {
            break;
        }
        if is_hmr_mode {
            if prev.op.c_condition != NO_BIT {
                break;
            }
            match prev.op.kind {
                K::X if prev.op.q_target.0 as usize == w => {
                    hoist_start -= 1;
                    h_cnt += 1;
                }
                K::CX
                    if prev.op.q_target.0 as usize == w
                        && prev.op.q_control1.0 as usize != w =>
                {
                    let c = prev.op.q_control1.0 as usize;
                    if !hoist_reads.contains(&c) {
                        hoist_reads.push(c);
                    }
                    hoist_start -= 1;
                    h_cnt += 1;
                }
                _ => break,
            }
        } else {
            // Classical-only ops commute past all unconditioned quantum-only ops in C!
            if matches!(prev.op.kind, K::BitStore0 | K::BitStore1 | K::BitInvert) {
                hoist_start -= 1;
                h_cnt += 1;
            } else {
                break;
            }
        }
    }

    // 3. Mirror-match C (stepping j downward from hoist_start) against U (stepping k upward from pm_end).
    let mut j = hoist_start;
    let mut k = pm_end;
    let mut n_ccx = 0u32;
    let mut u_bits_written: Vec<BitId> = Vec::new();
    let mut best: Option<(usize, usize, u32, usize)> = None;

    while j > lower_bound && k < buf_end {
        let jj = j - 1;
        let cw = buf[jj - head_idx];
        let uw = buf[k - head_idx];
        if cw.depth != d || uw.depth != d {
            break;
        }
        let cj = cw.op;
        let ok_op = uw.op;
        if cj.c_condition != NO_BIT || touches(&cj, w) || writes_any(&cj, &hoist_reads) {
            break;
        }

        // Pair Type 1: exact self-inverse (X, CX, CCX, Swap) — valid on BOTH clean and dirty wires!
        if matches!(cj.kind, K::X | K::CX | K::CCX | K::Swap)
            && ok_op.kind == cj.kind
            && ok_op.c_condition == NO_BIT
            && !touches(&ok_op, w)
        {
            let same = match cj.kind {
                K::X => cj.q_target == ok_op.q_target,
                K::CX => cj.q_target == ok_op.q_target && cj.q_control1 == ok_op.q_control1,
                K::CCX => {
                    cj.q_target == ok_op.q_target
                        && ((cj.q_control1 == ok_op.q_control1 && cj.q_control2 == ok_op.q_control2)
                            || (cj.q_control1 == ok_op.q_control2
                                && cj.q_control2 == ok_op.q_control1))
                }
                K::Swap => {
                    (cj.q_target == ok_op.q_target && cj.q_control1 == ok_op.q_control1)
                        || (cj.q_target == ok_op.q_control1 && cj.q_control1 == ok_op.q_target)
                }
                _ => false,
            };
            if same {
                if cj.kind == K::CCX {
                    n_ccx += 2;
                }
                j = jj;
                k += 1;
                if n_ccx > 0 {
                    best = Some((j, k, n_ccx, u_bits_written.len()));
                }
                continue;
            }
        }

        // Pair Type 2: clean-target MBU (requires target_was_zero[jj] == true)
        if cw.target_was_zero && k + 1 < buf_end {
            let uw2 = buf[k + 1 - head_idx];
            if uw2.depth == d
                && ok_op.kind == K::Hmr
                && ok_op.c_condition == NO_BIT
                && ok_op.c_target != NO_BIT
                && ok_op.q_target == cj.q_target
                && !touches(&ok_op, w)
                && uw2.op.c_condition == ok_op.c_target
                && !touches(&uw2.op, w)
            {
                let mbu_match = match cj.kind {
                    K::CCX => {
                        uw2.op.kind == K::CZ
                            && ((uw2.op.q_control1 == cj.q_control1
                                && uw2.op.q_target == cj.q_control2)
                                || (uw2.op.q_control1 == cj.q_control2
                                    && uw2.op.q_target == cj.q_control1))
                    }
                    K::CX => uw2.op.kind == K::Z && uw2.op.q_target == cj.q_control1,
                    K::X => uw2.op.kind == K::Neg,
                    _ => false,
                };
                if mbu_match {
                    let mb = ok_op.c_target;
                    if !u_bits_written.contains(&mb) {
                        u_bits_written.push(mb);
                    }
                    if cj.kind == K::CCX {
                        n_ccx += 1;
                    }
                    j = jj;
                    k += 2;
                    if n_ccx > 0 {
                        best = Some((j, k, n_ccx, u_bits_written.len()));
                    }
                    continue;
                }
            }
        }

        break;
    }

    let (bj, bk, b_ccx, b_blen) = best?;
    u_bits_written.truncate(b_blen);

    // Check Mode 2b (`Rule S-CZ` CCZ collapse): single self-inverse CCX(a,b->t) around single CZ(c,t|m)!
    // Cuts 2.0 T -> 0.5 T (saves 1.5 * 0.5^d T, strictly better than PushCondition's 1.0 * 0.5^d T!)
    if !is_hmr_mode
        && hoist_start - bj == 1
        && pm_end - pm_start == 1
        && bk - pm_end == 1
        && b_ccx == 2
        && u_bits_written.is_empty()
    {
        let cop = buf[bj - head_idx].op;
        let pop = buf[pm_start - head_idx].op;
        if cop.kind == K::CCX && pop.kind == K::CZ && pop.c_condition == m {
            let t = cop.q_target;
            let a = cop.q_control1;
            let b = cop.q_control2;
            let base_w = 0.5f64.powi(d as i32);
            let save_t = if pop.q_target != t && pop.q_control1 != t {
                2.0 * base_w
            } else {
                let other = if pop.q_target == t { pop.q_control1 } else { pop.q_target };
                if other == a || other == b {
                    2.0 * base_w
                } else {
                    1.5 * base_w
                }
            };
            return Some(Site {
                mode: SiteMode::RuleSCz,
                comp_start: bj as u32,
                hoist_start: hoist_start as u32,
                pm_start: pm_start as u32,
                pm_end: pm_end as u32,
                uncomp_end: bk as u32,
                m,
                depth: d,
                n_ccx: b_ccx,
                saved_exp_t: save_t,
                u_bits_written,
            });
        }
    }

    let mode = if is_hmr_mode {
        SiteMode::HmrPush
    } else {
        SiteMode::CondPush
    };
    let saved_exp_t = (b_ccx as f64) * 0.5f64.powi((d as i32) + 1);
    Some(Site {
        mode,
        comp_start: bj as u32,
        hoist_start: hoist_start as u32,
        pm_start: pm_start as u32,
        pm_end: pm_end as u32,
        uncomp_end: bk as u32,
        m,
        depth: d,
        n_ccx: b_ccx,
        saved_exp_t,
        u_bits_written,
    })
}

pub fn run_chunks(chunks: Chunks, pool: &Pool) -> (Chunks, String) {
    let t0 = Instant::now();
    let n_ops = chunks.n as usize;
    if n_ops < 4 {
        return (chunks, "LAZY_PHASE skipped (empty)".to_string());
    }
    assert!(chunks.n < u32::MAX as u64 - 1, "lazy_phase: stream too long");

    // Pass 0: scan full stream for nq, nb, and ALL Register/AppendToRegister qubits & bits.
    let mut nq: u64 = 0;
    let mut nb: u64 = 0;
    for op in chunks.iter() {
        for q in [op.q_target, op.q_control1, op.q_control2] {
            if q != NO_QUBIT {
                nq = nq.max(q.0 + 1);
            }
        }
        for b in [op.c_target, op.c_condition] {
            if b != NO_BIT {
                nb = nb.max(b.0 + 1);
            }
        }
    }
    if nq == 0 || nb == 0 {
        return (chunks, "LAZY_PHASE skipped (no qubits/bits)".to_string());
    }
    assert!(nb < u64::MAX - 1, "lazy_phase: bit ids out of range");

    let mut is_reg_q = vec![false; nq as usize];
    let mut is_reg_b = vec![false; nb as usize];
    for op in chunks.iter() {
        if matches!(op.kind, K::Register | K::AppendToRegister) {
            if op.q_target != NO_QUBIT {
                is_reg_q[op.q_target.0 as usize] = true;
            }
            if op.c_target != NO_BIT {
                is_reg_b[op.c_target.0 as usize] = true;
            }
        }
    }

    // Pass 1: forward streaming scan with frame-exact `z_stack` + O(1) sliding window.
    let mut z_cur: Vec<bool> = is_reg_q.iter().map(|&r| !r).collect();
    let mut z_stack: Vec<Vec<bool>> = Vec::new();
    let mut cur_depth: u16 = 0;
    let mut buf: VecDeque<WinOp> = VecDeque::with_capacity(HIST + LA + 8);
    let mut head_idx: usize = 0;
    let mut next_inspect: usize = 0;
    let mut min_comp_start: usize = 0;
    let mut sites: Vec<Site> = Vec::new();

    for (idx, op) in chunks.iter().enumerate() {
        let d_here = cur_depth;
        let mut twz = false;
        match op.kind {
            K::PushCondition => {
                z_stack.push(z_cur.clone());
                cur_depth = cur_depth.checked_add(1).expect("lazy_phase: depth overflow");
            }
            K::PopCondition => {
                cur_depth = cur_depth.saturating_sub(1);
                if let Some(prev) = z_stack.pop() {
                    for q in 0..z_cur.len() {
                        z_cur[q] = prev[q] && z_cur[q];
                    }
                }
            }
            K::X | K::CX | K::CCX => {
                let ti = op.q_target.0 as usize;
                twz = z_cur[ti];
                z_cur[ti] = false;
            }
            K::Swap => {
                let a = op.q_control1.0 as usize;
                let b = op.q_target.0 as usize;
                if op.c_condition == NO_BIT {
                    z_cur.swap(a, b);
                } else if !z_cur[a] || !z_cur[b] {
                    z_cur[a] = false;
                    z_cur[b] = false;
                }
            }
            K::Hmr | K::R => {
                let ti = op.q_target.0 as usize;
                if op.c_condition == NO_BIT {
                    z_cur[ti] = true;
                }
            }
            _ => {}
        }
        buf.push_back(WinOp {
            op,
            depth: d_here,
            target_was_zero: twz,
        });

        let buf_end = idx + 1;
        while next_inspect + LA <= buf_end {
            let center = next_inspect;
            if let Some(site) = try_match_site(&buf, head_idx, center, min_comp_start) {
                let ue = site.uncomp_end as usize;
                sites.push(site);
                min_comp_start = ue;
                next_inspect = ue;
            } else {
                next_inspect += 1;
            }
            let keep_from = next_inspect.saturating_sub(HIST).max(min_comp_start);
            while head_idx < keep_from && !buf.is_empty() {
                buf.pop_front();
                head_idx += 1;
            }
        }
    }

    // Drain remaining lookahead at end of stream.
    let buf_end = n_ops;
    while next_inspect < buf_end {
        let center = next_inspect;
        if let Some(site) = try_match_site(&buf, head_idx, center, min_comp_start) {
            let ue = site.uncomp_end as usize;
            sites.push(site);
            min_comp_start = ue;
            next_inspect = ue;
        } else {
            next_inspect += 1;
        }
        let keep_from = next_inspect.saturating_sub(HIST).max(min_comp_start);
        while head_idx < keep_from && !buf.is_empty() {
            buf.pop_front();
            head_idx += 1;
        }
    }
    drop(buf);

    if sites.is_empty() {
        let line = format!(
            "LAZY_PHASE sites=0 saved_exp_T=0.0 wall_s={:.1}",
            t0.elapsed().as_secs_f64()
        );
        return (chunks, line);
    }

    // Pass 2: backward streaming classical-bit liveness check at each site's `uncomp_end`.
    let mut live = is_reg_b;
    let mut site_ok = vec![false; sites.len()];
    let mut si = sites.len();

    while si > 0 && sites[si - 1].uncomp_end as usize == n_ops {
        si -= 1;
        site_ok[si] = sites[si]
            .u_bits_written
            .iter()
            .all(|&b| !live[b.0 as usize]);
    }

    let mut rev_depth: usize = 0;
    let mut idx = n_ops;
    for ch in chunks.v.iter().rev() {
        for &op in ch.iter().rev() {
            idx -= 1;
            match op.kind {
                K::PopCondition => {
                    rev_depth += 1;
                }
                K::PushCondition => {
                    rev_depth = rev_depth.saturating_sub(1);
                    if op.c_condition != NO_BIT {
                        live[op.c_condition.0 as usize] = true;
                    }
                }
                _ => {
                    if matches!(op.kind, K::Hmr | K::BitStore0 | K::BitStore1)
                        && op.c_target != NO_BIT
                        && rev_depth == 0
                        && op.c_condition == NO_BIT
                    {
                        live[op.c_target.0 as usize] = false;
                    } else if op.kind == K::BitInvert && op.c_target != NO_BIT {
                        live[op.c_target.0 as usize] = true;
                    }
                    if op.c_condition != NO_BIT {
                        live[op.c_condition.0 as usize] = true;
                    }
                }
            }
            while si > 0 && sites[si - 1].uncomp_end as usize == idx {
                si -= 1;
                site_ok[si] = sites[si]
                    .u_bits_written
                    .iter()
                    .all(|&b| !live[b.0 as usize]);
            }
        }
    }
    debug_assert_eq!(idx, 0);
    debug_assert_eq!(si, 0);

    let active_sites: Vec<Site> = sites
        .into_iter()
        .zip(site_ok.into_iter())
        .filter_map(|(s, ok)| if ok { Some(s) } else { None })
        .collect();

    if active_sites.is_empty() {
        let line = format!(
            "LAZY_PHASE sites=0 saved_exp_T=0.0 wall_s={:.1}",
            t0.elapsed().as_secs_f64()
        );
        return (chunks, line);
    }

    let mut tot_ccx = 0u64;
    let mut saved_exp_t = 0.0f64;
    let mut hoisted_sites = 0usize;
    let mut scz_sites = 0usize;
    let mut cond_sites = 0usize;
    for s in &active_sites {
        tot_ccx += s.n_ccx as u64;
        saved_exp_t += s.saved_exp_t;
        match s.mode {
            SiteMode::HmrPush => {
                if s.hoist_start + 1 < s.pm_start {
                    hoisted_sites += 1;
                }
            }
            SiteMode::CondPush => cond_sites += 1,
            SiteMode::RuleSCz => scz_sites += 1,
        }
    }
    let m_fix = BitId(nb);

    // Pass 3: streaming rewrite (`Drain -> ChunkOut`, 1x stream RAM).
    let mut out = ChunkOut::new(pool.clone());
    let mut cur_si = 0usize;
    let mut sbuf: Vec<Op> = Vec::with_capacity(256);

    for (idx, op) in Drain::new(chunks, pool.clone()).enumerate() {
        let i = idx as u32;
        if cur_si < active_sites.len() {
            let s = &active_sites[cur_si];
            if i >= s.comp_start && i < s.uncomp_end {
                sbuf.push(op);
                if i + 1 == s.uncomp_end {
                    let base = s.comp_start as usize;
                    let hoist_off = s.hoist_start as usize - base;
                    let pm_start_off = s.pm_start as usize - base;
                    let pm_end_off = s.pm_end as usize - base;
                    let u_end_off = s.uncomp_end as usize - base;

                    match s.mode {
                        SiteMode::RuleSCz => {
                            // Emit hoisted classical-only ops first
                            for &hop in &sbuf[hoist_off..pm_start_off] {
                                out.push(hop);
                            }
                            let cop = sbuf[0];
                            let cz = sbuf[pm_start_off];
                            let t = cop.q_target;
                            let a = cop.q_control1;
                            let b = cop.q_control2;
                            out.push(cz);
                            if cz.q_target == t || cz.q_control1 == t {
                                let other = if cz.q_target == t {
                                    cz.q_control1
                                } else {
                                    cz.q_target
                                };
                                if other == a || other == b {
                                    let mut nz = Op::empty();
                                    nz.kind = K::CZ;
                                    nz.q_control1 = a;
                                    nz.q_target = b;
                                    nz.c_condition = s.m;
                                    out.push(nz);
                                } else {
                                    let mut ccz = Op::empty();
                                    ccz.kind = K::CCZ;
                                    ccz.q_control1 = a;
                                    ccz.q_control2 = b;
                                    ccz.q_target = other;
                                    ccz.c_condition = s.m;
                                    out.push(ccz);
                                }
                            }
                        }
                        SiteMode::HmrPush | SiteMode::CondPush => {
                            // 1. Hoisted ops (in Mode 1: Q_w + Hmr(w -> m); in Mode 2: classical ops)
                            for &hop in &sbuf[hoist_off..pm_start_off] {
                                out.push(hop);
                            }
                            // 2. PushCondition(m)
                            let mut push = Op::empty();
                            push.kind = K::PushCondition;
                            push.c_condition = s.m;
                            out.push(push);
                            // 3. Compute cone C
                            for &cop in &sbuf[0..hoist_off] {
                                out.push(cop);
                            }
                            // 4. Phase fixup P_1 (drop redundant c_condition == m)
                            for &pop in &sbuf[pm_start_off..pm_end_off] {
                                let mut p = pop;
                                if p.c_condition == s.m {
                                    p.c_condition = NO_BIT;
                                }
                                out.push(p);
                            }
                            // 5. Uncompute cone U' (redirect MBU Hmr + paired phase op to m_fix)
                            let mut p = pm_end_off;
                            while p < u_end_off {
                                let uo = sbuf[p];
                                if uo.kind == K::Hmr {
                                    let mut h = uo;
                                    h.c_target = m_fix;
                                    out.push(h);
                                    let mut ph = sbuf[p + 1];
                                    debug_assert_eq!(ph.c_condition, uo.c_target);
                                    ph.c_condition = m_fix;
                                    out.push(ph);
                                    p += 2;
                                } else {
                                    out.push(uo);
                                    p += 1;
                                }
                            }
                            // 6. PopCondition
                            let mut pop = Op::empty();
                            pop.kind = K::PopCondition;
                            out.push(pop);
                        }
                    }

                    sbuf.clear();
                    cur_si += 1;
                }
                continue;
            }
        }
        out.push(op);
    }
    debug_assert_eq!(cur_si, active_sites.len());

    let out_c = out.finish();
    let line = format!(
        "LAZY_PHASE sites={} (hoist={} cond={} scz={}) ccx={} saved_exp_T={:.1} wall_s={:.1}",
        active_sites.len(),
        hoisted_sites,
        cond_sites,
        scz_sites,
        tot_ccx,
        saved_exp_t,
        t0.elapsed().as_secs_f64()
    );
    (out_c, line)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::circuit::QubitId;
    use crate::sim::Simulator;
    use sha3::digest::{ExtendableOutput, Update};

    fn run_vec(ops: Vec<Op>) -> (Vec<Op>, String) {
        let pool: Pool = Default::default();
        let (c, l) = run_chunks(Chunks::from_vec(ops), &pool);
        pool.borrow_mut().clear();
        (c.into_vec(0), l)
    }

    fn sim_64(ops: &[Op], nq: usize, nb: usize, seed: &[u8]) -> (Vec<u64>, u64, u64) {
        let mut h = sha3::Shake256::default();
        h.update(seed);
        let mut xof = h.finalize_xof();
        let mut sim = Simulator::new(nq, nb.max(32), &mut xof);
        for k in 0..64usize {
            for q in 0..6.min(nq) {
                if (k >> q) & 1 != 0 {
                    sim.qubits[q] |= 1u64 << k;
                }
            }
        }
        sim.apply_iter(ops.iter());
        (sim.qubits.clone(), sim.phase, sim.stats.toffoli_gates)
    }

    fn mk(kind: K, t: usize, c1: usize, c2: usize) -> Op {
        let mut o = Op::empty();
        o.kind = kind;
        if t != usize::MAX {
            o.q_target = QubitId(t as u64);
        }
        if c1 != usize::MAX {
            o.q_control1 = QubitId(c1 as u64);
        }
        if c2 != usize::MAX {
            o.q_control2 = QubitId(c2 as u64);
        }
        o
    }

    #[test]
    fn lazy_phase_exact_randomized_and_hoist_and_liveness() {
        let nq = 12usize;
        let mut seed = 0x51A7_FACE_CAFE_BEEFu64;
        let mut rng = || {
            seed = seed
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            seed
        };
        let mut total_t_before = 0u64;
        let mut total_t_after = 0u64;
        let mut total_sites = 0usize;
        let mut saw_scz = false;

        for trial in 0..120usize {
            let mut ops = Vec::new();
            for q in 0..6 {
                let mut r = Op::empty();
                r.kind = K::AppendToRegister;
                r.q_target = QubitId(q as u64);
                ops.push(r);
            }
            for _ in 0..6 {
                let a = (rng() as usize) % 6;
                let mut b = (rng() as usize) % 6;
                while b == a {
                    b = (rng() as usize) % 6;
                }
                let mut c = (rng() as usize) % 6;
                while c == a || c == b {
                    c = (rng() as usize) % 6;
                }

                // Exercise Rule S-CZ (`CCX; BitStore0/BitInvert; CZ|m; CCX` -> `CZ|m; CCZ|m`)
                if (rng() & 31) < 6 {
                    let mut hm = mk(K::Hmr, 6, usize::MAX, usize::MAX);
                    hm.c_target = BitId(3);
                    ops.push(hm);
                    ops.push(mk(K::CCX, b, a, c));
                    let mut bs = Op::empty();
                    bs.kind = K::BitStore0;
                    bs.c_target = BitId(4);
                    ops.push(bs);
                    let mut bi = Op::empty();
                    bi.kind = K::BitInvert;
                    bi.c_target = BitId(4);
                    bi.c_condition = BitId(3);
                    ops.push(bi);
                    let other = if (rng() & 1) != 0 { a } else { (0..6).find(|&x| x != a && x != b && x != c).unwrap() };
                    let mut cz = mk(K::CZ, b, other, usize::MAX);
                    cz.c_condition = BitId(4);
                    ops.push(cz);
                    ops.push(mk(K::CCX, b, a, c));
                    continue;
                }

                ops.push(mk(K::CCX, 6, a, b));
                let do_x = (rng() & 1) != 0;
                let do_hoist = (rng() & 2) != 0;
                let do_dirty_inv = (rng() & 4) != 0;
                let m_live_after = (rng() & 8) != 0;
                let m_same_bit = (rng() & 16) != 0;

                if do_x {
                    ops.push(mk(K::X, c, usize::MAX, usize::MAX));
                }
                ops.push(mk(K::CCX, 7, a, c));
                if do_dirty_inv {
                    ops.push(mk(K::CCX, b, 7, c));
                } else {
                    ops.push(mk(K::CCX, 8, 7, b));
                }
                if do_hoist && (!do_dirty_inv || b != a) {
                    ops.push(mk(K::CX, 6, a, usize::MAX));
                }
                let m = BitId(1);
                let mut hm = mk(K::Hmr, 6, usize::MAX, usize::MAX);
                hm.c_target = m;
                ops.push(hm);

                let mut cz = mk(K::CZ, if do_dirty_inv { b } else { 8 }, a, usize::MAX);
                cz.c_condition = m;
                ops.push(cz);

                let m_u = if m_same_bit { m } else { BitId(2) };
                if do_dirty_inv {
                    ops.push(mk(K::CCX, b, 7, c));
                } else {
                    let mut h8 = mk(K::Hmr, 8, usize::MAX, usize::MAX);
                    h8.c_target = m_u;
                    ops.push(h8);
                    let mut z8 = mk(K::CZ, b, 7, usize::MAX);
                    z8.c_condition = m_u;
                    ops.push(z8);
                }
                let mut h7 = mk(K::Hmr, 7, usize::MAX, usize::MAX);
                h7.c_target = m_u;
                ops.push(h7);
                let mut z7 = mk(K::CZ, c, a, usize::MAX);
                z7.c_condition = m_u;
                ops.push(z7);
                if do_x {
                    ops.push(mk(K::X, c, usize::MAX, usize::MAX));
                }
                if m_live_after {
                    let mut zlive = mk(K::Z, a, usize::MAX, usize::MAX);
                    zlive.c_condition = m_u;
                    ops.push(zlive);
                }
            }

            let (opt, log) = run_vec(ops.clone());
            if log.contains("sites=") && !log.contains("sites=0") {
                total_sites += 1;
            }
            if !log.contains("scz=0") && log.contains("scz=") {
                saw_scz = true;
            }
            for s_idx in 0..3u8 {
                let s_bytes = [b'L', b'P', trial as u8, s_idx];
                let (q0, p0, t0) = sim_64(&ops, nq, 32, &s_bytes);
                let (q1, p1, t1) = sim_64(&opt, nq, 32, &s_bytes);
                assert_eq!(q1, q0, "qubit mismatch trial {trial} seed {s_idx}");
                assert_eq!(p1, p0, "phase mismatch trial {trial} seed {s_idx}");
                total_t_before += t0;
                total_t_after += t1;
            }
        }
        eprintln!(
            "lazy_phase_exact: 120/120 exact (360 seeds), active_trials={total_sites}, saw_scz={saw_scz}, exec_T {total_t_before} -> {total_t_after} (saved {})",
            total_t_before - total_t_after
        );
        assert!(saw_scz, "Rule S-CZ was never exercised!");
        assert!(total_t_after < total_t_before, "expected executed Toffoli reduction!");
    }
}
