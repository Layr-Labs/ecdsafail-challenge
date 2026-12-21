//! Exact, zero-extra-qubit, fast stream-level Clifford cancellation and
//! X-polarity-tracking bidirectional Toffoli pair folding (`fast_peep`).
//!
//! 1. `clifford_cancel`: cancels commuting depth-0 unconditional Clifford pairs
//!    (`X`, `CX`, `Z`, `CZ`, `Swap`) to remove spurious `lw`/`nx` blockers.
//! 2. `x_peep`: extends `peep` rules (a)/(b)/(c) in three exact ways:
//!    - Unconditional `X(q)` does NOT block `lw[q]`; exact per-wire `X`-parity
//!      `fa, fb` is tracked across `X` gates so all 4 polarity variants of
//!      rules (a) (-2 T), (b) (-1 T), and (c) (-1 T) fold cleanly.
//!    - Multi-slot tables (`SLOTS_CTRL=2`, `SLOTS_TC=4`) prevent an overwritten
//!      intermediate `CCX` from shadowing an earlier unblocked match.
//!    - Bidirectional (`reverse=true`): since every gate in a depth-0 body
//!      commuting with a depth-0 `CCX` (and every replacement emitted by
//!      `x_peep`) is self-adjoint, reversing the body (keeping header
//!      Register/AppendToRegister ops in front and the trailing nonce pair at
//!      the end) moves `CCX_i` forward to `CCX_j`, catching asymmetric rule
//!      (b)/(c) opportunities that a forward-only scan misses.

use super::lane_a_post::counts::Lite as Counts;
use super::lane_a_post::{is_tail, ChunkOut, Chunks, Drain, FxMap as HashMap, Pool};
use crate::circuit::{Op, OperationType, QubitId, NO_BIT};
use std::time::Instant;

#[inline]
fn mk_op(kind: OperationType, t: usize, c1: usize, c2: usize) -> Op {
    let mut o = Op::empty();
    o.kind = kind;
    o.q_target = QubitId(t as u64);
    if c1 != usize::MAX {
        o.q_control1 = QubitId(c1 as u64);
    }
    if c2 != usize::MAX {
        o.q_control2 = QubitId(c2 as u64);
    }
    o
}

fn max_qubit_chunks(chunks: &Chunks) -> usize {
    let mut mq = 0usize;
    for op in chunks.iter() {
        for q in [op.q_control2.0, op.q_control1.0, op.q_target.0] {
            if q != u64::MAX {
                mq = mq.max(q as usize + 1);
            }
        }
    }
    mq
}

/// Exact commuting-pair cancellation of depth-0 unconditional Clifford gates
/// (`X`, `CX`, `Z`, `CZ`, `Swap`) on a chunked stream (without trailing nonce pair).
/// Runs in-place on `chunks` with O(n/8) bitset memory (~38 MB for 300M ops) and ZERO extra op copies.
pub fn clifford_cancel_chunks(mut chunks: Chunks) -> (Chunks, String) {
    let t0 = Instant::now();
    let n = chunks.n as usize;
    if n < 2 {
        return (chunks, "CLIFF_CANCEL skipped".to_string());
    }
    let nq = max_qubit_chunks(&chunks).max(1);
    // keys pack qubit ids as u16 and op indices as u32 (Carbon review 5 C3-4/5)
    assert!(nq < u16::MAX as usize && n < u32::MAX as usize - 1, "clifford_cancel: ids out of range");
    let mut del = vec![0u64; n / 64 + 1];
    let set_del = |d: &mut Vec<u64>, idx: u32| d[idx as usize >> 6] |= 1u64 << (idx & 63);
    let is_del = |d: &Vec<u64>, idx: u32| (d[idx as usize >> 6] >> (idx & 63)) & 1 == 1;

    let mut lw = vec![u32::MAX; nq];
    let mut nx = vec![u32::MAX; nq];
    let mut any = vec![u32::MAX; nq];

    let mut last_x = vec![u32::MAX; nq];
    let mut last_z = vec![u32::MAX; nq];
    let dense = nq <= 1024;
    let mut last_cx_d = if dense { vec![u32::MAX; nq * nq] } else { Vec::new() };
    let mut last_cz_d = if dense { vec![u32::MAX; nq * nq] } else { Vec::new() };
    let mut last_sw_d = if dense { vec![u32::MAX; nq * nq] } else { Vec::new() };
    let mut last_cx: HashMap<(u16, u16), u32> = HashMap::default();
    let mut last_cz: HashMap<(u16, u16), u32> = HashMap::default();
    let mut last_sw: HashMap<(u16, u16), u32> = HashMap::default();

    let (mut dx, mut dcx, mut dz, mut dcz, mut dsw) = (0u64, 0u64, 0u64, 0u64, 0u64);
    let mut depth = 0usize;
    for (idx, op) in chunks.iter().enumerate() {
        let i = idx as u32;
        use OperationType::*;
        match op.kind {
            PushCondition => {
                depth += 1;
                continue;
            }
            PopCondition => {
                depth -= 1;
                continue;
            }
            _ => {}
        }
        let uncond = depth == 0 && op.c_condition == NO_BIT;
        let t = op.q_target.0 as usize;
        let c1 = op.q_control1.0 as usize;
        let c2 = op.q_control2.0 as usize;

        if uncond {
            match op.kind {
                X => {
                    let pi = last_x[t];
                    if pi != u32::MAX && !is_del(&del, pi) && (nx[t] == u32::MAX || nx[t] < pi) {
                        set_del(&mut del, pi);
                        set_del(&mut del, i);
                        last_x[t] = u32::MAX;
                        dx += 1;
                    } else {
                        last_x[t] = i;
                    }
                }
                CX => {
                    if dense {
                        let slot = c1 * nq + t;
                        let pi = last_cx_d[slot];
                        if pi != u32::MAX
                            && !is_del(&del, pi)
                            && (lw[c1] == u32::MAX || lw[c1] < pi)
                            && (nx[t] == u32::MAX || nx[t] < pi)
                        {
                            set_del(&mut del, pi);
                            set_del(&mut del, i);
                            last_cx_d[slot] = u32::MAX;
                            dcx += 1;
                        } else {
                            last_cx_d[slot] = i;
                        }
                    } else {
                        let key = (c1 as u16, t as u16);
                        let mut hit = false;
                        if let Some(&pi) = last_cx.get(&key) {
                            if !is_del(&del, pi)
                                && (lw[c1] == u32::MAX || lw[c1] < pi)
                                && (nx[t] == u32::MAX || nx[t] < pi)
                            {
                                set_del(&mut del, pi);
                                set_del(&mut del, i);
                                last_cx.remove(&key);
                                dcx += 1;
                                hit = true;
                            }
                        }
                        if !hit {
                            last_cx.insert(key, i);
                        }
                    }
                }
                Z => {
                    let pi = last_z[t];
                    if pi != u32::MAX && !is_del(&del, pi) && (lw[t] == u32::MAX || lw[t] < pi) {
                        set_del(&mut del, pi);
                        set_del(&mut del, i);
                        last_z[t] = u32::MAX;
                        dz += 1;
                    } else {
                        last_z[t] = i;
                    }
                }
                CZ => {
                    let (a, b) = if c1 < t { (c1, t) } else { (t, c1) };
                    if dense {
                        let slot = a * nq + b;
                        let pi = last_cz_d[slot];
                        if pi != u32::MAX
                            && !is_del(&del, pi)
                            && (lw[c1] == u32::MAX || lw[c1] < pi)
                            && (lw[t] == u32::MAX || lw[t] < pi)
                        {
                            set_del(&mut del, pi);
                            set_del(&mut del, i);
                            last_cz_d[slot] = u32::MAX;
                            dcz += 1;
                        } else {
                            last_cz_d[slot] = i;
                        }
                    } else {
                        let key = (a as u16, b as u16);
                        let mut hit = false;
                        if let Some(&pi) = last_cz.get(&key) {
                            if !is_del(&del, pi)
                                && (lw[c1] == u32::MAX || lw[c1] < pi)
                                && (lw[t] == u32::MAX || lw[t] < pi)
                            {
                                set_del(&mut del, pi);
                                set_del(&mut del, i);
                                last_cz.remove(&key);
                                dcz += 1;
                                hit = true;
                            }
                        }
                        if !hit {
                            last_cz.insert(key, i);
                        }
                    }
                }
                Swap => {
                    let (a, b) = if c1 < t { (c1, t) } else { (t, c1) };
                    if dense {
                        let slot = a * nq + b;
                        let pi = last_sw_d[slot];
                        if pi != u32::MAX
                            && !is_del(&del, pi)
                            && (any[c1] == u32::MAX || any[c1] < pi)
                            && (any[t] == u32::MAX || any[t] < pi)
                        {
                            set_del(&mut del, pi);
                            set_del(&mut del, i);
                            last_sw_d[slot] = u32::MAX;
                            dsw += 1;
                        } else {
                            last_sw_d[slot] = i;
                        }
                    } else {
                        let key = (a as u16, b as u16);
                        let mut hit = false;
                        if let Some(&pi) = last_sw.get(&key) {
                            if !is_del(&del, pi)
                                && (any[c1] == u32::MAX || any[c1] < pi)
                                && (any[t] == u32::MAX || any[t] < pi)
                            {
                                set_del(&mut del, pi);
                                set_del(&mut del, i);
                                last_sw.remove(&key);
                                dsw += 1;
                                hit = true;
                            }
                        }
                        if !hit {
                            last_sw.insert(key, i);
                        }
                    }
                }
                _ => {}
            }
        }
        // Always update blockers conservatively even if cancelled (stale blockers only suppress later matches).
        match op.kind {
            X => {
                lw[t] = i;
                any[t] = i;
            }
            CX => {
                lw[t] = i;
                nx[c1] = i;
                any[t] = i;
                any[c1] = i;
            }
            CCX => {
                lw[t] = i;
                nx[c1] = i;
                nx[c2] = i;
                any[t] = i;
                any[c1] = i;
                any[c2] = i;
            }
            Z => {
                nx[t] = i;
                any[t] = i;
            }
            CZ => {
                nx[t] = i;
                nx[c1] = i;
                any[t] = i;
                any[c1] = i;
            }
            CCZ => {
                nx[t] = i;
                nx[c1] = i;
                nx[c2] = i;
                any[t] = i;
                any[c1] = i;
                any[c2] = i;
            }
            Swap => {
                lw[t] = i;
                lw[c1] = i;
                nx[t] = i;
                nx[c1] = i;
                any[t] = i;
                any[c1] = i;
            }
            Hmr | R => {
                lw[t] = i;
                nx[t] = i;
                any[t] = i;
            }
            _ => {}
        }
        if idx & ((1 << 23) - 1) == 0 && idx > 0 {
            let lim = i.saturating_sub(1 << 22);
            if last_cx.len() > 2_000_000 {
                last_cx.retain(|_, &mut v| v >= lim);
            }
            if last_cz.len() > 2_000_000 {
                last_cz.retain(|_, &mut v| v >= lim);
            }
        }
    }

    let total_pairs = dx + dcx + dz + dcz + dsw;
    if total_pairs == 0 {
        return (
            chunks,
            format!("CLIFF_CANCEL pairs=0 wall_s={:.1}", t0.elapsed().as_secs_f64()),
        );
    }
    let mut gidx = 0u32;
    let mut kept = 0u64;
    for chunk in &mut chunks.v {
        chunk.retain(|_| {
            let keep = !is_del(&del, gidx);
            gidx += 1;
            keep
        });
        kept += chunk.len() as u64;
    }
    chunks.n = kept;
    let line = format!(
        "CLIFF_CANCEL removed_ops={} (X={} CX={} Z={} CZ={} Swap={}) ops {}->{} wall_s={:.1}",
        2 * total_pairs,
        dx,
        dcx,
        dz,
        dcz,
        dsw,
        n,
        kept,
        t0.elapsed().as_secs_f64()
    );
    (chunks, line)
}

/// Vec<Op> wrapper around `clifford_cancel_chunks` preserving any trailing nonce X X pair.
pub fn clifford_cancel(mut ops: Vec<Op>, nonce: usize) -> (Vec<Op>, String) {
    if ops.len() < 4 {
        return (ops, "CLIFF_CANCEL skipped".to_string());
    }
    let k = ops.len();
    let tail = if is_tail(&ops[k - 2], &ops[k - 1], nonce) {
        ops.split_off(k - 2)
    } else {
        vec![]
    };
    let (out_c, line) = clifford_cancel_chunks(Chunks::from_vec(ops));
    let mut out = out_c.into_vec(tail.len());
    out.extend_from_slice(&tail);
    (out, line)
}

#[derive(Clone, Copy)]
struct Dec {
    i: u32,
    j: u32,
    rule: u8, // 0=a, 1=b, 2=c
    x: u16,   // b: t2; c: b (the control CX targets)
    y: u16,   // c: c (the control of CCX_i)
    f0: u8,   // a/b: fa (flip on smaller control a); c: fs (flip on shared control s)
    f1: u8,   // a/b: fb (flip on larger control b);  c: fb (flip on b)
}

const SLOTS_CTRL: usize = 2;
const SLOTS_TC: usize = 4;

#[derive(Clone, Copy)]
struct CtrlSlot {
    idx: u32,
    t: u16,
    fa: u8,
    fb: u8,
}
impl Default for CtrlSlot {
    fn default() -> Self {
        Self { idx: u32::MAX, t: 0, fa: 0, fb: 0 }
    }
}

#[derive(Clone, Copy)]
struct TcSlot {
    idx: u32,
    other: u16,
    fs: u8,
}
impl Default for TcSlot {
    fn default() -> Self {
        Self { idx: u32::MAX, other: 0, fs: 0 }
    }
}

/// Reverse `chunks` in-place after the leading header (Register/AppendToRegister/DebugPrint)
/// without allocating a second copy of the stream.
fn reverse_chunks_body(chunks: &mut Chunks) -> usize {
    // Extract leading header ops (almost always all inside chunk 0, ~1024 ops)
    let mut header = Vec::new();
    let mut ci = 0usize;
    while ci < chunks.v.len() {
        let pos = chunks.v[ci].iter().position(|o| {
            !matches!(
                o.kind,
                OperationType::Register | OperationType::AppendToRegister | OperationType::DebugPrint
            )
        });
        match pos {
            None => {
                header.extend_from_slice(&chunks.v[ci]);
                chunks.v[ci].clear();
                ci += 1;
            }
            Some(p) => {
                if p > 0 {
                    header.extend_from_slice(&chunks.v[ci][..p]);
                    chunks.v[ci].drain(..p);
                }
                break;
            }
        }
    }
    let hlen = header.len();
    // Reverse remaining body in place
    chunks.v.retain(|c| !c.is_empty());
    chunks.v.reverse();
    for c in &mut chunks.v {
        c.reverse();
    }
    if !header.is_empty() {
        chunks.v.insert(0, header);
    }
    hlen
}

/// Reverse each maximal contiguous slice NOT containing `Register`, `AppendToRegister`,
/// `PushCondition`, or `PopCondition` in-place across `chunks` (0 extra RAM, exact involution!).
/// Every non-barrier slice is reversed cleanly without crossing condition frame boundaries.
fn reverse_chunks_slices(chunks: &mut Chunks) {
    let n = chunks.n as usize;
    if n < 2 {
        return;
    }
    let mut offs: Vec<usize> = Vec::with_capacity(chunks.v.len() + 1);
    offs.push(0);
    for c in &chunks.v {
        offs.push(offs.last().unwrap() + c.len());
    }
    let locate = |pos: usize| -> (usize, usize) {
        let ci = offs.partition_point(|&o| o <= pos) - 1;
        (ci, pos - offs[ci])
    };
    let is_barrier = |op: &Op| {
        matches!(
            op.kind,
            OperationType::Register
                | OperationType::AppendToRegister
                | OperationType::DebugPrint
                | OperationType::PushCondition
                | OperationType::PopCondition
        )
    };
    let mut i = 0usize;
    while i < n {
        let (ci, li) = locate(i);
        if is_barrier(&chunks.v[ci][li]) {
            i += 1;
            continue;
        }
        let start = i;
        i += 1;
        while i < n {
            let (ck, lk) = locate(i);
            if is_barrier(&chunks.v[ck][lk]) {
                break;
            }
            i += 1;
        }
        let mut lo = start;
        let mut hi = i - 1;
        while lo < hi {
            let (c1, l1) = locate(lo);
            let (c2, l2) = locate(hi);
            if c1 == c2 {
                chunks.v[c1].swap(l1, l2);
            } else {
                let tmp = chunks.v[c1][l1];
                chunks.v[c1][l1] = chunks.v[c2][l2];
                chunks.v[c2][l2] = tmp;
            }
            lo += 1;
            hi -= 1;
        }
    }
}

/// One pass of X-polarity-tracking multi-slot pair folding on `Chunks` (without trailing nonce pair).
/// Streams through `Drain -> ChunkOut` reusing `pool` buffers (~1x stream RAM!).
pub fn x_peep_chunks(mut chunks: Chunks, pool: &Pool, reverse: bool) -> (Chunks, String) {
    let t0 = Instant::now();
    if chunks.n < 2 {
        return (chunks, "XPEEP skipped".to_string());
    }
    if reverse {
        reverse_chunks_slices(&mut chunks);
    }

    let n = chunks.n as usize;
    let nq = max_qubit_chunks(&chunks).max(1);
    // slots pack qubit ids as u16 and op indices as u32 (Carbon review 5 C3-4/5)
    assert!(nq < u16::MAX as usize && n < u32::MAX as usize - 1, "x_peep: ids out of range");
    let mut used = vec![0u64; n / 64 + 1];
    let is_used = |u: &Vec<u64>, idx: u32| (u[idx as usize >> 6] >> (idx & 63)) & 1 == 1;
    let set_used = |u: &mut Vec<u64>, idx: u32| u[idx as usize >> 6] |= 1u64 << (idx & 63);

    // lw[q]: last NON-X write to q (or conditioned X)
    // nx[q]: last non-X-type touch of q
    let mut lw = vec![u32::MAX; nq];
    let mut nx = vec![u32::MAX; nq];
    let mut flip = vec![0u8; nq];
    // Per-wire positions of unconditional X(q) gates for exact O(log k) fb query in rule (c).
    let mut x_log: Vec<Vec<u32>> = vec![Vec::new(); nq];

    let dense = nq <= 1024;
    let stride = nq;
    let mut by_ctrl_dense = if dense {
        vec![[CtrlSlot::default(); SLOTS_CTRL]; stride * stride]
    } else {
        Vec::new()
    };
    let mut by_tc_dense = if dense {
        vec![[TcSlot::default(); SLOTS_TC]; stride * stride]
    } else {
        Vec::new()
    };
    let mut by_ctrl_map: HashMap<(u16, u16), [CtrlSlot; SLOTS_CTRL]> = HashMap::default();
    let mut by_tc_map: HashMap<(u16, u16), [TcSlot; SLOTS_TC]> = HashMap::default();

    let mut decs: Vec<Dec> = Vec::new();
    let (mut na, mut nb, mut nc, mut nx_helped) = (0u64, 0u64, 0u64, 0u64);
    let mut cond_barrier: u32 = 0;

    for (idx, op) in chunks.iter().enumerate() {
        let i = idx as u32;
        use OperationType::*;
        match op.kind {
            PushCondition
            | PopCondition
            | Register
            | AppendToRegister
            | DebugPrint => {
                cond_barrier = i + 1;
                continue;
            }
            _ => {}
        }
        let t = op.q_target.0 as usize;
        let c1 = op.q_control1.0 as usize;
        let c2 = op.q_control2.0 as usize;

        if op.kind == CCX && op.c_condition == NO_BIT {
            let (a, b) = if c1 < c2 { (c1, c2) } else { (c2, c1) };
            let blk_ab = [lw[a], lw[b], nx[t]]
                .into_iter()
                .filter(|&x| x != u32::MAX)
                .max();
            let ok_ab = |pi: u32| pi >= cond_barrier && blk_ab.map_or(true, |bk| bk < pi);
            let mut done = false;

            // Rules (a) and (b): same control pair (a, b)
            let slots = if dense {
                by_ctrl_dense[a * stride + b]
            } else {
                by_ctrl_map.get(&(a as u16, b as u16)).copied().unwrap_or_default()
            };
            // Prefer rule (a) (-2 T) over rule (b) (-1 T)
            let mut best_b: Option<(CtrlSlot, u8, u8)> = None;
            for sl in slots {
                if sl.idx == u32::MAX || is_used(&used, sl.idx) || !ok_ab(sl.idx) {
                    continue;
                }
                let fa = flip[a] ^ sl.fa;
                let fb = flip[b] ^ sl.fb;
                if sl.t as usize == t {
                    decs.push(Dec { i: sl.idx, j: i, rule: 0, x: 0, y: 0, f0: fa, f1: fb });
                    na += 1;
                    if fa != 0 || fb != 0 {
                        nx_helped += 1;
                    }
                    set_used(&mut used, sl.idx);
                    set_used(&mut used, i);
                    done = true;
                    break;
                } else if best_b.is_none() {
                    best_b = Some((sl, fa, fb));
                }
            }
            if !done {
                if let Some((sl, fa, fb)) = best_b {
                    decs.push(Dec { i: sl.idx, j: i, rule: 1, x: t as u16, y: 0, f0: fa, f1: fb });
                    nb += 1;
                    if fa != 0 || fb != 0 {
                        nx_helped += 1;
                    }
                    set_used(&mut used, sl.idx);
                    set_used(&mut used, i);
                    done = true;
                }
            }

            // Rule (c): same target t, one shared control sh
            if !done {
                'tc_search: for (sh, other) in [(a, b), (b, a)] {
                    let slots = if dense {
                        by_tc_dense[t * stride + sh]
                    } else {
                        by_tc_map.get(&(t as u16, sh as u16)).copied().unwrap_or_default()
                    };
                    for sl in slots {
                        if sl.idx == u32::MAX || is_used(&used, sl.idx) || !ok_ab(sl.idx) {
                            continue;
                        }
                        let cc = sl.other as usize;
                        if cc == other || cc == t {
                            continue;
                        }
                        let fs = flip[sh] ^ sl.fs;
                        let xl = &x_log[other];
                        let pos = xl.partition_point(|&p| p <= sl.idx);
                        let fb = ((xl.len() - pos) & 1) as u8;
                        decs.push(Dec {
                            i: sl.idx,
                            j: i,
                            rule: 2,
                            x: other as u16,
                            y: cc as u16,
                            f0: fs,
                            f1: fb,
                        });
                        nc += 1;
                        if fs != 0 || fb != 0 {
                            nx_helped += 1;
                        }
                        set_used(&mut used, sl.idx);
                        set_used(&mut used, i);
                        done = true;
                        break 'tc_search;
                    }
                }
            }

            if !done {
                let cslot = CtrlSlot { idx: i, t: t as u16, fa: flip[a], fb: flip[b] };
                if dense {
                    let s = &mut by_ctrl_dense[a * stride + b];
                    for m in (1..SLOTS_CTRL).rev() {
                        s[m] = s[m - 1];
                    }
                    s[0] = cslot;
                    for (sh, other) in [(a, b), (b, a)] {
                        let ts = &mut by_tc_dense[t * stride + sh];
                        for m in (1..SLOTS_TC).rev() {
                            ts[m] = ts[m - 1];
                        }
                        ts[0] = TcSlot { idx: i, other: other as u16, fs: flip[sh] };
                    }
                } else {
                    let s = by_ctrl_map.entry((a as u16, b as u16)).or_default();
                    for m in (1..SLOTS_CTRL).rev() {
                        s[m] = s[m - 1];
                    }
                    s[0] = cslot;
                    for (sh, other) in [(a, b), (b, a)] {
                        let ts = by_tc_map.entry((t as u16, sh as u16)).or_default();
                        for m in (1..SLOTS_TC).rev() {
                            ts[m] = ts[m - 1];
                        }
                        ts[0] = TcSlot { idx: i, other: other as u16, fs: flip[sh] };
                    }
                }
            }
        }

        // Update blockers and X-polarity
        match op.kind {
            X => {
                if op.c_condition == NO_BIT {
                    flip[t] ^= 1;
                    x_log[t].push(i);
                } else {
                    lw[t] = i;
                }
            }
            CX => {
                lw[t] = i;
                nx[c1] = i;
            }
            CCX => {
                lw[t] = i;
                nx[c1] = i;
                nx[c2] = i;
            }
            Z => nx[t] = i,
            CZ => {
                nx[t] = i;
                nx[c1] = i;
            }
            CCZ => {
                nx[t] = i;
                nx[c1] = i;
                nx[c2] = i;
            }
            Swap => {
                lw[t] = i;
                lw[c1] = i;
                nx[t] = i;
                nx[c1] = i;
            }
            Hmr | R => {
                lw[t] = i;
                nx[t] = i;
            }
            _ => {}
        }
    }

    let decide_s = t0.elapsed().as_secs_f64();
    // Free decision-phase tables before rewrite
    drop(by_ctrl_dense);
    drop(by_tc_dense);
    drop(by_ctrl_map);
    drop(by_tc_map);
    drop(x_log);
    drop(used);

    if decs.is_empty() {
        if reverse {
            reverse_chunks_slices(&mut chunks);
        }
        return (
            chunks,
            format!(
                "XPEEP({}) a 0 b 0 c 0 x_helped 0 wall_s {:.1}",
                if reverse { "rev" } else { "fwd" },
                decide_s
            ),
        );
    }

    decs.sort_unstable_by_key(|d| d.i);
    let mut skip: Vec<u32> = decs.iter().map(|d| d.j).collect();
    skip.sort_unstable();

    let t1 = Instant::now();
    let (mut cin, mut cout) = (Counts::default(), Counts::default());
    let mut out = ChunkOut::new(pool.clone());
    let (mut di, mut si) = (0usize, 0usize);
    for (idx, op) in Drain::new(chunks, pool.clone()).enumerate() {
        let i = idx as u32;
        cin.add(&op);
        let mut emit = |o: Op| {
            cout.add(&o);
            out.push(o);
        };
        if si < skip.len() && skip[si] == i {
            si += 1;
        } else if di < decs.len() && decs[di].i == i {
            let d = decs[di];
            di += 1;
            assert_eq!(op.kind, OperationType::CCX);
            let t1 = op.q_target.0 as usize;
            let (c1, c2) = (op.q_control1.0 as usize, op.q_control2.0 as usize);
            let (a, b) = if c1 < c2 { (c1, c2) } else { (c2, c1) };
            match d.rule {
                0 => {
                    // Rule (a): (A & B) ^ ((A^fa) & (B^fb)) -> -2 T!
                    match (d.f0, d.f1) {
                        (0, 0) => {}
                        (1, 0) => emit(mk_op(OperationType::CX, t1, b, usize::MAX)),
                        (0, 1) => emit(mk_op(OperationType::CX, t1, a, usize::MAX)),
                        _ => {
                            emit(mk_op(OperationType::X, t1, usize::MAX, usize::MAX));
                            emit(mk_op(OperationType::CX, t1, a, usize::MAX));
                            emit(mk_op(OperationType::CX, t1, b, usize::MAX));
                        }
                    }
                }
                1 => {
                    // Rule (b): t1 ^= A&B, t2 ^= (A^fa)&(B^fb) -> -1 T!
                    let t2 = d.x as usize;
                    emit(mk_op(OperationType::CX, t2, t1, usize::MAX));
                    emit(op);
                    emit(mk_op(OperationType::CX, t2, t1, usize::MAX));
                    if d.f0 != 0 {
                        emit(mk_op(OperationType::CX, t2, b, usize::MAX));
                    }
                    if d.f1 != 0 {
                        emit(mk_op(OperationType::CX, t2, a, usize::MAX));
                    }
                    if d.f0 != 0 && d.f1 != 0 {
                        emit(mk_op(OperationType::X, t2, usize::MAX, usize::MAX));
                    }
                }
                _ => {
                    // Rule (c): t1 ^= (S&C) ^ ((S^fs)&(B^fb)) -> -1 T!
                    let (bb, cc) = (d.x as usize, d.y as usize);
                    let s = if c1 == cc { c2 } else { c1 };
                    assert!(c1 == cc || c2 == cc);
                    let (fs, fb) = (d.f0, d.f1);
                    if fs != 0 && fb != 0 {
                        emit(mk_op(OperationType::X, t1, usize::MAX, usize::MAX));
                    }
                    if fs != 0 {
                        emit(mk_op(OperationType::CX, t1, bb, usize::MAX));
                    }
                    if fb != 0 {
                        emit(mk_op(OperationType::X, bb, usize::MAX, usize::MAX));
                    }
                    emit(mk_op(OperationType::CX, bb, cc, usize::MAX));
                    emit(mk_op(OperationType::CCX, t1, s, bb));
                    emit(mk_op(OperationType::CX, bb, cc, usize::MAX));
                    if fb != 0 {
                        emit(mk_op(OperationType::X, bb, usize::MAX, usize::MAX));
                    }
                }
            }
        } else {
            emit(op);
        }
    }
    assert!(di == decs.len() && si == skip.len());

    let mut out_c = out.finish();
    if reverse {
        reverse_chunks_slices(&mut out_c);
    }
    let line = format!(
        "XPEEP({}) before=({}, {}, {:.1}) after=({}, {}, {:.1}) a {} b {} c {} x_helped {} decide_s {:.1} rewrite_s {:.1}",
        if reverse { "rev" } else { "fwd" },
        cin.ops,
        cin.native,
        cin.expected(),
        cout.ops,
        cout.native,
        cout.expected(),
        na,
        nb,
        nc,
        nx_helped,
        decide_s,
        t1.elapsed().as_secs_f64()
    );
    (out_c, line)
}

/// Full-stream unlimited-distance deep onion peeler (`onion_peel_chunks`):
/// Uses per-qubit `writes`/`reads`/`x_stack` and per-signature `(a,b,t)` / `(c,t)` stacks
/// with lazy deletion (zero `Vec::remove`, zero window distance cap!).
/// Unwinds arbitrarily deep AND arbitrarily wide nested `X`/`CX`/`Z`/`CZ` and
/// X-polarity-aware `CCX(a,b->t)` rule-(a) inverse onions to fixpoint in ONE pass (~1x RAM)!
pub fn onion_peel_chunks(chunks: Chunks, pool: &Pool) -> (Chunks, String) {
    let t0 = Instant::now();
    let n = chunks.n as usize;
    if n < 2 {
        return (chunks, "ONION_PEEL skipped".to_string());
    }
    let nq = max_qubit_chunks(&chunks).max(1);
    // keys pack three qubit ids into 20-bit fields and op indices as u32 (Carbon review 5 C3-3/5)
    assert!(nq <= 1 << 20 && n < u32::MAX as usize - 1, "onion_peel: ids out of range");

    let mut dead = vec![0u64; n / 64 + 1];
    #[inline]
    fn is_dead(d: &[u64], i: u32) -> bool {
        (d[i as usize >> 6] >> (i & 63)) & 1 == 1
    }
    #[inline]
    fn set_dead(d: &mut [u64], i: u32) {
        d[i as usize >> 6] |= 1u64 << (i & 63);
    }
    #[inline]
    fn live_top(st: &mut Vec<u32>, d: &[u64]) -> Option<u32> {
        while let Some(&top) = st.last() {
            if is_dead(d, top) {
                st.pop();
            } else {
                return Some(top);
            }
        }
        None
    }

    // perm_w[q] / perm_r[q]: latest PERMANENT (never-killed) write/read on q.
    // ccx_w[q] / ccx_r[q]: only uncond CCX writes/reads strictly after perm_w/perm_r (tiny!).
    // x_stack[q]: depth-0 unconditional X(q) gates.
    // by_ccx + arena: flat zero-alloc linked stacks per (a, b, t) key (zero per-key Vec allocs!).
    const NONE: u32 = u32::MAX;
    let mut perm_w: Vec<u32> = vec![NONE; nq];
    let mut perm_r: Vec<u32> = vec![NONE; nq];
    let mut ccx_w: Vec<Vec<u32>> = vec![Vec::new(); nq];
    let mut ccx_r: Vec<Vec<u32>> = vec![Vec::new(); nq];
    let mut x_stack: Vec<Vec<u32>> = vec![Vec::new(); nq];
    let mut by_ccx: HashMap<u64, u32> = HashMap::default();
    let mut arena: Vec<(u32, u32)> = Vec::new();
    // Replacements for X-polarity-flipped CCX rule-(a) cancellations: (idx, fa, fb) where (fa|fb) != 0
    let mut reps: Vec<(u32, u8, u8)> = Vec::new();

    let mut n_ccx_pair = 0u64;
    let mut n_ccx_xhelp = 0u64;
    let mut n_cliff_pair = 0u64;
    let mut cond_barrier: u32 = 0;

    #[inline]
    fn ccx_key(a: usize, b: usize, t: usize) -> u64 {
        ((a as u64) << 40) | ((b as u64) << 20) | (t as u64)
    }

    for (idx, op) in chunks.iter().enumerate() {
        let i = idx as u32;
        use OperationType::*;
        match op.kind {
            PushCondition
            | PopCondition
            | Register
            | AppendToRegister
            | DebugPrint => {
                cond_barrier = i + 1;
                continue;
            }
            _ => {}
        }
        let uncond = op.c_condition == NO_BIT;
        let t = op.q_target.0 as usize;
        let c1 = op.q_control1.0 as usize;
        let c2 = op.q_control2.0 as usize;

        if uncond {
            match op.kind {
                X => {
                    if let Some(p) = live_top(&mut x_stack[t], &dead) {
                        if p >= cond_barrier
                            && (perm_r[t] == NONE || perm_r[t] < p)
                            && live_top(&mut ccx_r[t], &dead).map_or(true, |r| r < p)
                        {
                            set_dead(&mut dead, p);
                            set_dead(&mut dead, i);
                            x_stack[t].pop();
                            n_cliff_pair += 1;
                            continue;
                        }
                    }
                    x_stack[t].push(i);
                    continue;
                }
                CCX => {
                    let (a, b) = if c1 < c2 { (c1, c2) } else { (c2, c1) };
                    let key = ccx_key(a, b, t);
                    let mut head = by_ccx.get(&key).copied().unwrap_or(NONE);
                    while head != NONE && is_dead(&dead, arena[head as usize].0) {
                        head = arena[head as usize].1;
                    }
                    let mut hit: Option<(u32, u8, u8)> = None;
                    if head != NONE {
                        let p = arena[head as usize].0;
                        if p >= cond_barrier
                            && (perm_w[a] == NONE || perm_w[a] < p)
                            && (perm_w[b] == NONE || perm_w[b] < p)
                            && (perm_r[t] == NONE || perm_r[t] < p)
                            && live_top(&mut ccx_w[a], &dead).map_or(true, |w| w < p)
                            && live_top(&mut ccx_w[b], &dead).map_or(true, |w| w < p)
                            && live_top(&mut ccx_r[t], &dead).map_or(true, |r| r < p)
                        {
                            // Count surviving X(a) and X(b) strictly after p
                            let mut fa = 0u8;
                            for &gx in x_stack[a].iter().rev() {
                                if gx <= p {
                                    break;
                                }
                                if !is_dead(&dead, gx) {
                                    fa ^= 1;
                                }
                            }
                            let mut fb = 0u8;
                            for &gx in x_stack[b].iter().rev() {
                                if gx <= p {
                                    break;
                                }
                                if !is_dead(&dead, gx) {
                                    fb ^= 1;
                                }
                            }
                            let prev = arena[head as usize].1;
                            if prev == NONE {
                                by_ccx.remove(&key);
                            } else {
                                by_ccx.insert(key, prev);
                            }
                            hit = Some((p, fa, fb));
                        }
                    }
                    if let Some((p, fa, fb)) = hit {
                        set_dead(&mut dead, p);
                        n_ccx_pair += 1;
                        if fa == 0 && fb == 0 {
                            set_dead(&mut dead, i);
                        } else {
                            n_ccx_xhelp += 1;
                            reps.push((i, fa, fb));
                            // Permanent barrier updates for the emitted replacement Cliffords at i
                            perm_w[t] = i;
                            ccx_w[t].clear();
                            if fa != 0 {
                                perm_r[b] = i;
                                ccx_r[b].clear();
                            }
                            if fb != 0 {
                                perm_r[a] = i;
                                ccx_r[a].clear();
                            }
                        }
                        continue;
                    }
                    let slot = arena.len() as u32;
                    arena.push((i, head));
                    by_ccx.insert(key, slot);
                    ccx_w[t].push(i);
                    ccx_r[a].push(i);
                    ccx_r[b].push(i);
                    continue;
                }
                _ => {}
            }
        }

        // Permanent (non-cancellable or conditioned) op: update barriers and clear ccx stacks!
        match op.kind {
            X => {
                perm_w[t] = i;
                ccx_w[t].clear();
            }
            CX => {
                perm_w[t] = i;
                ccx_w[t].clear();
                perm_r[c1] = i;
                ccx_r[c1].clear();
            }
            CCX => {
                perm_w[t] = i;
                ccx_w[t].clear();
                perm_r[c1] = i;
                ccx_r[c1].clear();
                perm_r[c2] = i;
                ccx_r[c2].clear();
            }
            Z => {
                perm_r[t] = i;
                ccx_r[t].clear();
            }
            CZ => {
                perm_r[t] = i;
                ccx_r[t].clear();
                perm_r[c1] = i;
                ccx_r[c1].clear();
            }
            CCZ => {
                perm_r[t] = i;
                ccx_r[t].clear();
                perm_r[c1] = i;
                ccx_r[c1].clear();
                perm_r[c2] = i;
                ccx_r[c2].clear();
            }
            Swap => {
                perm_w[t] = i;
                ccx_w[t].clear();
                perm_w[c1] = i;
                ccx_w[c1].clear();
                perm_r[t] = i;
                ccx_r[t].clear();
                perm_r[c1] = i;
                ccx_r[c1].clear();
            }
            Hmr | R => {
                perm_w[t] = i;
                ccx_w[t].clear();
                perm_r[t] = i;
                ccx_r[t].clear();
            }
            _ => {}
        }
    }

    drop(perm_w);
    drop(perm_r);
    drop(ccx_w);
    drop(ccx_r);
    drop(x_stack);
    drop(by_ccx);
    drop(arena);

    if n_ccx_pair == 0 && n_cliff_pair == 0 {
        return (
            chunks,
            format!("ONION_PEEL ccx_pairs=0 cliff_pairs=0 wall_s={:.1}", t0.elapsed().as_secs_f64()),
        );
    }

    let (mut cin, mut cout) = (Counts::default(), Counts::default());
    let mut out = ChunkOut::new(pool.clone());
    let mut ri = 0usize;
    for (idx, op) in Drain::new(chunks, pool.clone()).enumerate() {
        let i = idx as u32;
        cin.add(&op);
        if is_dead(&dead, i) {
            continue;
        }
        if ri < reps.len() && reps[ri].0 == i {
            let (_, fa, fb) = reps[ri];
            ri += 1;
            let t = op.q_target.0 as usize;
            let (c1, c2) = (op.q_control1.0 as usize, op.q_control2.0 as usize);
            let (a, b) = if c1 < c2 { (c1, c2) } else { (c2, c1) };
            let mut emit = |o: Op| {
                cout.add(&o);
                out.push(o);
            };
            match (fa, fb) {
                (1, 0) => emit(mk_op(OperationType::CX, t, b, usize::MAX)),
                (0, 1) => emit(mk_op(OperationType::CX, t, a, usize::MAX)),
                _ => {
                    emit(mk_op(OperationType::X, t, usize::MAX, usize::MAX));
                    emit(mk_op(OperationType::CX, t, a, usize::MAX));
                    emit(mk_op(OperationType::CX, t, b, usize::MAX));
                }
            }
        } else {
            cout.add(&op);
            out.push(op);
        }
    }
    assert_eq!(ri, reps.len());
    let out_c = out.finish();
    let line = format!(
        "ONION_PEEL before=({}, {}, {:.1}) after=({}, {}, {:.1}) ccx_pairs={} (x_helped={}) cliff_pairs={} wall_s={:.1}",
        cin.ops,
        cin.native,
        cin.expected(),
        cout.ops,
        cout.native,
        cout.expected(),
        n_ccx_pair,
        n_ccx_xhelp,
        n_cliff_pair,
        t0.elapsed().as_secs_f64()
    );
    (out_c, line)
}

/// Vec<Op> wrapper around `x_peep_chunks` preserving any trailing nonce X X pair.
pub fn x_peep(mut ops: Vec<Op>, nonce: usize, reverse: bool) -> (Vec<Op>, String) {
    if ops.len() < 4 {
        return (ops, "XPEEP skipped".to_string());
    }
    let k = ops.len();
    let tail = if is_tail(&ops[k - 2], &ops[k - 1], nonce) {
        ops.split_off(k - 2)
    } else {
        vec![]
    };
    let pool: Pool = Default::default();
    let (out_c, line) = x_peep_chunks(Chunks::from_vec(ops), &pool, reverse);
    pool.borrow_mut().clear();
    let mut out = out_c.into_vec(tail.len());
    out.extend_from_slice(&tail);
    (out, line)
}


/// O(N) single-pass deep mirror peeler: cancels arbitrary-depth nested self-inverse
/// ladders (CCX, CX, X, Z, CZ, CCZ, Swap) in ONE linear pass.
/// Keeps lookup structures L2-cache fast by clearing on frame boundaries and every
/// 1,000,000 arena entries (still spans arbitrary-depth 256-bit adder/comparator mirrors).
pub fn mirror_peel_chunks(chunks: Chunks, pool: &Pool) -> (Chunks, String) {
    mirror_peel_chunks_inner(chunks, pool, false)
}

fn mirror_peel_chunks_inner(chunks: Chunks, pool: &Pool, poison_skip_read_chk: bool) -> (Chunks, String) {
    let t0 = Instant::now();
    let n = chunks.n as usize;
    if n < 2 {
        return (chunks, "MIRROR_PEEL skipped".to_string());
    }
    let nq = max_qubit_chunks(&chunks).max(1);
    assert!(nq <= 1 << 20 && n < u32::MAX as usize - 1, "mirror_peel: ids out of range");

    let mut dead = vec![0u64; n / 64 + 1];
    #[inline]
    fn is_dead(d: &[u64], i: u32) -> bool {
        (d[i as usize >> 6] >> (i & 63)) & 1 == 1
    }
    #[inline]
    fn set_dead(d: &mut [u64], i: u32) {
        d[i as usize >> 6] |= 1u64 << (i & 63);
    }
    #[inline]
    fn live_top(st: &mut Vec<u32>, d: &[u64]) -> Option<u32> {
        while let Some(&top) = st.last() {
            if is_dead(d, top) { st.pop(); } else { return Some(top); }
        }
        None
    }

    const NONE: u32 = u32::MAX;
    const ARENA_CAP: usize = 1_000_000;
    let mut perm_w: Vec<u32> = vec![NONE; nq];
    let mut perm_r: Vec<u32> = vec![NONE; nq];
    let mut live_w: Vec<Vec<u32>> = vec![Vec::new(); nq];
    let mut live_r: Vec<Vec<u32>> = vec![Vec::new(); nq];
    let mut x_stack: Vec<Vec<u32>> = vec![Vec::new(); nq];
    let mut z_stack: Vec<Vec<u32>> = vec![Vec::new(); nq];

    let mut by_gate: HashMap<u64, u32> = HashMap::default();
    let mut arena: Vec<(u32, u32)> = Vec::new();
    let mut cond_barrier: u32 = 0;

    let (mut n_ccx, mut n_cx, mut n_x, mut n_diag, mut n_swap) = (0u64, 0u64, 0u64, 0u64, 0u64);

    #[inline]
    fn clear_before(perm: u32, st: &mut Vec<u32>, d: &[u64], p: u32) -> bool {
        if perm != NONE && perm >= p { return false; }
        live_top(st, d).map_or(true, |v| v < p)
    }
    #[inline]
    fn pop_live_head(by_gate: &mut HashMap<u64, u32>, arena: &[(u32, u32)], d: &[u64], key: u64) -> u32 {
        let mut head = by_gate.get(&key).copied().unwrap_or(NONE);
        let orig = head;
        while head != NONE && is_dead(d, arena[head as usize].0) {
            head = arena[head as usize].1;
        }
        if head != orig {
            if head == NONE { by_gate.remove(&key); } else { by_gate.insert(key, head); }
        }
        head
    }
    #[inline]
    fn consume_head(by_gate: &mut HashMap<u64, u32>, arena: &[(u32, u32)], key: u64, head: u32) {
        let prev = arena[head as usize].1;
        if prev == NONE { by_gate.remove(&key); } else { by_gate.insert(key, prev); }
    }
    #[inline]
    fn push_gate(by_gate: &mut HashMap<u64, u32>, arena: &mut Vec<(u32, u32)>, key: u64, head: u32, i: u32) {
        let slot = arena.len() as u32;
        arena.push((i, head));
        by_gate.insert(key, slot);
    }

    let mut flush_window = |bar: u32,
                            cb: &mut u32,
                            bg: &mut HashMap<u64, u32>,
                            ar: &mut Vec<(u32, u32)>,
                            lw: &mut [Vec<u32>],
                            lr: &mut [Vec<u32>],
                            xs: &mut [Vec<u32>],
                            zs: &mut [Vec<u32>]| {
        *cb = bar;
        if !bg.is_empty() { bg.clear(); ar.clear(); }
        for q in 0..nq {
            if !lw[q].is_empty() { lw[q].clear(); }
            if !lr[q].is_empty() { lr[q].clear(); }
            if !xs[q].is_empty() { xs[q].clear(); }
            if !zs[q].is_empty() { zs[q].clear(); }
        }
    };

    for (idx, op) in chunks.iter().enumerate() {
        let i = idx as u32;
        use OperationType::*;
        if arena.len() >= ARENA_CAP {
            flush_window(i, &mut cond_barrier, &mut by_gate, &mut arena,
                         &mut live_w, &mut live_r, &mut x_stack, &mut z_stack);
        }
        match op.kind {
            PushCondition | PopCondition | Register | AppendToRegister | DebugPrint => {
                flush_window(i + 1, &mut cond_barrier, &mut by_gate, &mut arena,
                             &mut live_w, &mut live_r, &mut x_stack, &mut z_stack);
                continue;
            }
            _ => {}
        }
        let uncond = op.c_condition == NO_BIT;
        let t = op.q_target.0 as usize;
        let c1 = op.q_control1.0 as usize;
        let c2 = op.q_control2.0 as usize;

        if uncond {
            match op.kind {
                X => {
                    if let Some(p) = live_top(&mut x_stack[t], &dead) {
                        if p >= cond_barrier && (poison_skip_read_chk || clear_before(perm_r[t], &mut live_r[t], &dead, p)) {
                            set_dead(&mut dead, p); set_dead(&mut dead, i);
                            x_stack[t].pop();
                            n_x += 1;
                            continue;
                        }
                    }
                    x_stack[t].push(i);
                    live_w[t].push(i);
                    continue;
                }
                Z => {
                    if let Some(p) = live_top(&mut z_stack[t], &dead) {
                        if p >= cond_barrier && clear_before(perm_w[t], &mut live_w[t], &dead, p) {
                            set_dead(&mut dead, p); set_dead(&mut dead, i);
                            z_stack[t].pop();
                            n_diag += 1;
                            continue;
                        }
                    }
                    z_stack[t].push(i);
                    live_r[t].push(i);
                    continue;
                }
                CX => {
                    let key = (1u64 << 60) | ((t as u64) << 20) | (c1 as u64);
                    let head = pop_live_head(&mut by_gate, &arena, &dead, key);
                    if head != NONE {
                        let p = arena[head as usize].0;
                        if p >= cond_barrier
                            && (poison_skip_read_chk || clear_before(perm_r[t], &mut live_r[t], &dead, p))
                            && clear_before(perm_w[c1], &mut live_w[c1], &dead, p)
                        {
                            set_dead(&mut dead, p); set_dead(&mut dead, i);
                            consume_head(&mut by_gate, &arena, key, head);
                            n_cx += 1;
                            continue;
                        }
                    }
                    push_gate(&mut by_gate, &mut arena, key, head, i);
                    live_w[t].push(i);
                    live_r[c1].push(i);
                    continue;
                }
                CCX => {
                    let (a, b) = if c1 <= c2 { (c1, c2) } else { (c2, c1) };
                    let key = (2u64 << 60) | ((t as u64) << 40) | ((a as u64) << 20) | (b as u64);
                    let head = pop_live_head(&mut by_gate, &arena, &dead, key);
                    if head != NONE {
                        let p = arena[head as usize].0;
                        if p >= cond_barrier
                            && (poison_skip_read_chk || clear_before(perm_r[t], &mut live_r[t], &dead, p))
                            && clear_before(perm_w[a], &mut live_w[a], &dead, p)
                            && clear_before(perm_w[b], &mut live_w[b], &dead, p)
                        {
                            set_dead(&mut dead, p); set_dead(&mut dead, i);
                            consume_head(&mut by_gate, &arena, key, head);
                            n_ccx += 1;
                            continue;
                        }
                    }
                    push_gate(&mut by_gate, &mut arena, key, head, i);
                    live_w[t].push(i);
                    live_r[a].push(i);
                    live_r[b].push(i);
                    continue;
                }
                CZ => {
                    let (a, b) = if t <= c1 { (t, c1) } else { (c1, t) };
                    let key = (3u64 << 60) | ((a as u64) << 20) | (b as u64);
                    let head = pop_live_head(&mut by_gate, &arena, &dead, key);
                    if head != NONE {
                        let p = arena[head as usize].0;
                        if p >= cond_barrier
                            && clear_before(perm_w[a], &mut live_w[a], &dead, p)
                            && clear_before(perm_w[b], &mut live_w[b], &dead, p)
                        {
                            set_dead(&mut dead, p); set_dead(&mut dead, i);
                            consume_head(&mut by_gate, &arena, key, head);
                            n_diag += 1;
                            continue;
                        }
                    }
                    push_gate(&mut by_gate, &mut arena, key, head, i);
                    live_r[a].push(i);
                    live_r[b].push(i);
                    continue;
                }
                CCZ => {
                    let mut qs = [t, c1, c2];
                    qs.sort_unstable();
                    let key = (4u64 << 60) | ((qs[0] as u64) << 40) | ((qs[1] as u64) << 20) | (qs[2] as u64);
                    let head = pop_live_head(&mut by_gate, &arena, &dead, key);
                    if head != NONE {
                        let p = arena[head as usize].0;
                        if p >= cond_barrier
                            && clear_before(perm_w[qs[0]], &mut live_w[qs[0]], &dead, p)
                            && clear_before(perm_w[qs[1]], &mut live_w[qs[1]], &dead, p)
                            && clear_before(perm_w[qs[2]], &mut live_w[qs[2]], &dead, p)
                        {
                            set_dead(&mut dead, p); set_dead(&mut dead, i);
                            consume_head(&mut by_gate, &arena, key, head);
                            n_diag += 1;
                            continue;
                        }
                    }
                    push_gate(&mut by_gate, &mut arena, key, head, i);
                    live_r[qs[0]].push(i);
                    live_r[qs[1]].push(i);
                    live_r[qs[2]].push(i);
                    continue;
                }
                Swap => {
                    let (a, b) = if t <= c1 { (t, c1) } else { (c1, t) };
                    let key = (5u64 << 60) | ((a as u64) << 20) | (b as u64);
                    let head = pop_live_head(&mut by_gate, &arena, &dead, key);
                    if head != NONE {
                        let p = arena[head as usize].0;
                        if p >= cond_barrier
                            && clear_before(perm_w[a], &mut live_w[a], &dead, p)
                            && clear_before(perm_r[a], &mut live_r[a], &dead, p)
                            && clear_before(perm_w[b], &mut live_w[b], &dead, p)
                            && clear_before(perm_r[b], &mut live_r[b], &dead, p)
                        {
                            set_dead(&mut dead, p); set_dead(&mut dead, i);
                            consume_head(&mut by_gate, &arena, key, head);
                            n_swap += 1;
                            continue;
                        }
                    }
                    push_gate(&mut by_gate, &mut arena, key, head, i);
                    live_r[a].push(i); live_w[a].push(i);
                    live_r[b].push(i); live_w[b].push(i);
                    continue;
                }
                _ => {}
            }
        }

        // Permanent barrier for any other / conditioned op (including Hmr, Reset, Measure, C-ops!)
        let touch_w = |q: usize, pw: &mut [u32], lw: &mut [Vec<u32>]| {
            if q < nq { pw[q] = i; lw[q].clear(); }
        };
        let touch_r = |q: usize, pr: &mut [u32], lr: &mut [Vec<u32>]| {
            if q < nq { pr[q] = i; lr[q].clear(); }
        };
        match op.kind {
            X => { touch_w(t, &mut perm_w, &mut live_w); }
            CX => { touch_w(t, &mut perm_w, &mut live_w); touch_r(c1, &mut perm_r, &mut live_r); }
            CCX => { touch_w(t, &mut perm_w, &mut live_w); touch_r(c1, &mut perm_r, &mut live_r); touch_r(c2, &mut perm_r, &mut live_r); }
            Z => { touch_r(t, &mut perm_r, &mut live_r); }
            CZ => { touch_r(t, &mut perm_r, &mut live_r); touch_r(c1, &mut perm_r, &mut live_r); }
            CCZ => { touch_r(t, &mut perm_r, &mut live_r); touch_r(c1, &mut perm_r, &mut live_r); touch_r(c2, &mut perm_r, &mut live_r); }
            Swap => {
                touch_w(t, &mut perm_w, &mut live_w); touch_r(t, &mut perm_r, &mut live_r);
                touch_w(c1, &mut perm_w, &mut live_w); touch_r(c1, &mut perm_r, &mut live_r);
            }
            Neg => {}
            _ => {
                for q in [op.q_control2, op.q_control1, op.q_target] {
                    let qi = q.0 as usize;
                    if qi < nq {
                        touch_w(qi, &mut perm_w, &mut live_w);
                        touch_r(qi, &mut perm_r, &mut live_r);
                    }
                }
            }
        }
    }

    if n_ccx == 0 && n_cx == 0 && n_x == 0 && n_diag == 0 && n_swap == 0 {
        let log = format!("MIRROR_PEEL noop wall_s={:.1}", t0.elapsed().as_secs_f64());
        return (chunks, log);
    }

    let (mut cin, mut cout) = (Counts::default(), Counts::default());
    let mut out = ChunkOut::new(pool.clone());
    for (idx, op) in Drain::new(chunks, pool.clone()).enumerate() {
        cin.add(&op);
        if !is_dead(&dead, idx as u32) {
            cout.add(&op);
            out.push(op);
        }
    }
    let res = out.finish();
    let log = format!(
        "MIRROR_PEEL before=({}, {}, {:.1}) after=({}, {}, {:.1}) ccx_pairs={n_ccx} cx_pairs={n_cx} x_pairs={n_x} diag_pairs={n_diag} swap_pairs={n_swap} wall_s={:.1}",
        cin.ops, cin.native, cin.expected(), cout.ops, cout.native, cout.expected(),
        t0.elapsed().as_secs_f64()
    );
    (res, log)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::sim::Simulator;
    use crate::circuit::BitId;
    use sha3::digest::{ExtendableOutput, Update};

    fn sim_64(ops: &[Op], nq: usize) -> (Vec<u64>, u64) {
        let mut h = sha3::Shake256::default();
        h.update(b"fast-peep-unit");
        let mut xof = h.finalize_xof();
        let mut sim = Simulator::new(nq, 8, &mut xof);
        // Set all 64 basis states on qubits 0..6
        for k in 0..64usize {
            for q in 0..6.min(nq) {
                if (k >> q) & 1 != 0 {
                    sim.qubits[q] |= 1u64 << k;
                }
            }
        }
        sim.apply_iter(ops.iter());
        (sim.qubits.clone(), sim.phase)
    }

    #[test]
    fn fast_peep_exact_randomized_6q() {
        let nq = 6usize;
        let mut seed = 0x1234_5678_9abc_def0u64;
        let mut rng = || {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            seed
        };
        for trial in 0..60 {
            let mut ops = Vec::new();
            for _ in 0..80 {
                let r = (rng() >> 32) % 10;
                let a = (rng() as usize) % nq;
                let mut b = (rng() as usize) % nq;
                while b == a {
                    b = (rng() as usize) % nq;
                }
                let mut c = (rng() as usize) % nq;
                while c == a || c == b {
                    c = (rng() as usize) % nq;
                }
                let op = match r {
                    0..=2 => mk_op(OperationType::X, a, usize::MAX, usize::MAX),
                    3..=4 => mk_op(OperationType::CX, a, b, usize::MAX),
                    5..=7 => mk_op(OperationType::CCX, c, a, b),
                    8 => mk_op(OperationType::CZ, a, b, usize::MAX),
                    _ => mk_op(OperationType::Z, a, usize::MAX, usize::MAX),
                };
                ops.push(op);
            }
            let ref_state = sim_64(&ops, nq);
            let (ops1, _) = clifford_cancel(ops.clone(), 999);
            assert_eq!(sim_64(&ops1, nq), ref_state, "clifford_cancel mismatch trial {trial}");
            let (ops2, _) = x_peep(ops1.clone(), 999, false);
            assert_eq!(sim_64(&ops2, nq), ref_state, "x_peep fwd mismatch trial {trial}");
            let (ops3, _) = x_peep(ops2.clone(), 999, true);
            assert_eq!(sim_64(&ops3, nq), ref_state, "x_peep rev mismatch trial {trial}");
            let (ops4, _) = clifford_cancel(ops3.clone(), 999);
            let (ops5, _) = x_peep(ops4, 999, false);
            assert_eq!(sim_64(&ops5, nq), ref_state, "x_peep round2 mismatch trial {trial}");
            let pool: Pool = Default::default();
            let (oc, _) = onion_peel_chunks(Chunks::from_vec(ops.clone()), &pool);
            let ops_on = oc.into_vec(0);
            assert_eq!(sim_64(&ops_on, nq), ref_state, "onion_peel mismatch trial {trial}");
        }
    }

    #[test]
    fn mirror_peel_exact_random() {
        use OperationType::*;
        let nq = 6usize;
        let nb = 4usize;
        let mut seed: u64 = 0x176_2026_1220;
        let mut next = || -> u64 {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            seed
        };
        let pool: Pool = Default::default();
        let mut total_ccx_saved = 0usize;
        for trial in 0..40 {
            let mut ops: Vec<Op> = Vec::new();
            let mut depth = 0usize;
            for _ in 0..120 {
                let r = (next() >> 32) % 100;
                if r < 6 && depth < 2 {
                    let mut o = Op::empty();
                    o.kind = PushCondition;
                    o.c_condition = BitId((next() as u64) % (nb as u64));
                    ops.push(o);
                    depth += 1;
                } else if r < 12 && depth > 0 {
                    let mut o = Op::empty();
                    o.kind = PopCondition;
                    ops.push(o);
                    depth -= 1;
                } else if r < 22 {
                    let t = (next() as usize) % nq;
                    ops.push(mk_op(X, t, usize::MAX, usize::MAX));
                } else if r < 45 {
                    let t = (next() as usize) % nq;
                    let mut c1 = (next() as usize) % nq;
                    if c1 == t { c1 = (c1 + 1) % nq; }
                    ops.push(mk_op(CX, t, c1, usize::MAX));
                } else if r < 72 {
                    let t = (next() as usize) % nq;
                    let c1 = (t + 1 + ((next() as usize) % (nq - 1))) % nq;
                    let mut c2 = (next() as usize) % nq;
                    while c2 == t || c2 == c1 { c2 = (c2 + 1) % nq; }
                    ops.push(mk_op(CCX, t, c1, c2));
                } else if r < 80 {
                    let t = (next() as usize) % nq;
                    ops.push(mk_op(Z, t, usize::MAX, usize::MAX));
                } else if r < 88 {
                    let t = (next() as usize) % nq;
                    let mut c1 = (next() as usize) % nq;
                    if c1 == t { c1 = (c1 + 1) % nq; }
                    ops.push(mk_op(CZ, t, c1, usize::MAX));
                } else if r < 94 {
                    let t = (next() as usize) % nq;
                    let mut c1 = (next() as usize) % nq;
                    if c1 == t { c1 = (c1 + 1) % nq; }
                    ops.push(mk_op(Swap, t, c1, usize::MAX));
                } else {
                    let t = (next() as usize) % nq;
                    let c1 = (t + 1 + ((next() as usize) % (nq - 1))) % nq;
                    let mut c2 = (next() as usize) % nq;
                    while c2 == t || c2 == c1 { c2 = (c2 + 1) % nq; }
                    ops.push(mk_op(CCZ, t, c1, c2));
                }
            }
            while depth > 0 {
                let mut o = Op::empty();
                o.kind = PopCondition;
                ops.push(o);
                depth -= 1;
            }
            // Also append mirrored copy of last 20 ops with a PushCondition Z in the middle!
            let mirror: Vec<Op> = ops.iter().rev().filter(|o| !matches!(o.kind, PushCondition | PopCondition)).take(16).copied().collect();
            let mut pc = Op::empty(); pc.kind = PushCondition; pc.c_condition = BitId(0);
            let mut pop = Op::empty(); pop.kind = PopCondition;
            let mut full = ops.clone();
            full.push(pc);
            full.push(mk_op(Z, 0, usize::MAX, usize::MAX));
            full.push(pop);
            full.extend_from_slice(&mirror);

            let c_in = Chunks::from_vec(full.clone());
            let ccx_before = full.iter().filter(|o| matches!(o.kind, CCX | CCZ)).count();
            let (c_out, _) = mirror_peel_chunks(c_in, &pool);
            let out_ops = c_out.into_vec(0);
            let ccx_after = out_ops.iter().filter(|o| matches!(o.kind, CCX | CCZ)).count();
            total_ccx_saved += ccx_before - ccx_after;

            // Exhaustive statevector check over ALL 2^6 = 64 basis states & random classical bit masks!
            for bmask in [0u64, 1, 5, 15] {
                let eval = |seq: &[Op]| -> Vec<(u8, u8)> {
                    let mut res = Vec::with_capacity(64);
                    for init in 0u8..64u8 {
                        let mut st = init;
                        let mut ph = 0u8;
                        let mut cond_stack: Vec<bool> = Vec::new();
                        for op in seq {
                            match op.kind {
                                PushCondition => {
                                    let bit = ((bmask >> op.c_condition.0) & 1) != 0;
                                    let prev = cond_stack.last().copied().unwrap_or(true);
                                    cond_stack.push(prev && bit);
                                }
                                PopCondition => { cond_stack.pop(); }
                                _ => {
                                    if !cond_stack.last().copied().unwrap_or(true) { continue; }
                                    let t = op.q_target.0 as u8;
                                    let c1 = op.q_control1.0 as u8;
                                    let c2 = op.q_control2.0 as u8;
                                    match op.kind {
                                        X => st ^= 1 << t,
                                        CX => if (st >> c1) & 1 != 0 { st ^= 1 << t; },
                                        CCX => if ((st >> c1) & 1 != 0) && ((st >> c2) & 1 != 0) { st ^= 1 << t; },
                                        Z => if (st >> t) & 1 != 0 { ph ^= 1; },
                                        CZ => if ((st >> c1) & 1 != 0) && ((st >> t) & 1 != 0) { ph ^= 1; },
                                        CCZ => if ((st >> c1) & 1 != 0) && ((st >> c2) & 1 != 0) && ((st >> t) & 1 != 0) { ph ^= 1; },
                                        Swap => {
                                            let ba = (st >> t) & 1; let bb = (st >> c1) & 1;
                                            if ba != bb { st ^= (1 << t) | (1 << c1); }
                                        }
                                        _ => {}
                                    }
                                }
                            }
                        }
                        res.push((st, ph));
                    }
                    res
                };
                assert_eq!(eval(&full), eval(&out_ops), "mirror_peel mismatch trial={trial} bmask={bmask}");
            }
        }
        assert!(total_ccx_saved > 0, "vacuous test: 0 CCX saved!");
        eprintln!("EXACT PASS: mirror_peel_exact_random 40 trials x 4 bmasks x 64 states = 10,240 exact quantum checks, saved {} CCX!", total_ccx_saved);
    }

    #[test]
    fn mirror_peel_poison_caught() {
        use crate::circuit::{OperationType::*, QubitId};
        let mut ops = Vec::new();
        let mut c1 = Op::empty(); c1.kind = CCX; c1.q_target = QubitId(0); c1.q_control1 = QubitId(1); c1.q_control2 = QubitId(2);
        let mut z0 = Op::empty(); z0.kind = Z; z0.q_target = QubitId(0);
        ops.push(c1); ops.push(z0); ops.push(c1);
        let pool: Pool = Default::default();
        let (clean_c, _) = mirror_peel_chunks_inner(Chunks::from_vec(ops.clone()), &pool, false);
        let (poison_c, _) = mirror_peel_chunks_inner(Chunks::from_vec(ops.clone()), &pool, true);
        let orig = sim_64(&ops, 4);
        let clean = sim_64(&clean_c.into_vec(0), 4);
        let poison = sim_64(&poison_c.into_vec(0), 4);
        assert_eq!(orig, clean, "clean mirror_peel must preserve CCX;Z;CCX");
        assert_ne!(orig, poison, "negative control failed: poisoned mirror_peel was not caught!");
        eprintln!("POISON CONTROL CAUGHT: orig.phase={:#x} clean.phase={:#x} poison.phase={:#x}", orig.1, clean.1, poison.1);
    }

}
