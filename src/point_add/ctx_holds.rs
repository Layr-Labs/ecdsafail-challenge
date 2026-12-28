//! Exact `0-Q` post-pack value-numbered affine/semantic AND-hold and uncomputation optimizer.
//!
//! All rewrites preserve `Q <= cap` strictly, preserve trailing `TAIL_NONCE` (stripped by caller),
//! and prove every non-syntactic equivalence (`Affine`, `UncompAff`, `LoanHold`, `ProdHold`,
//! `TargetLoan`) with a backward-cone 1-UIP CDCL SAT solver (`UNSAT` required).

use std::cmp::Reverse;
use std::collections::{BinaryHeap, HashMap, HashSet};
use std::time::Instant;

use crate::circuit::{
    analyze_ops, BitId, Op, OperationType as K, QubitId, QubitOrBit, NO_BIT, NO_QUBIT,
};

#[inline(always)]
fn mix64(mut x: u64) -> u64 {
    x = x.wrapping_add(0x9E37_79B9_7F4A_7C15);
    x = (x ^ (x >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    x = (x ^ (x >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    x ^ (x >> 31)
}

#[inline(always)]
fn mix128(seed: u64, words: &[u64]) -> u128 {
    let mut a = mix64(seed ^ 0x1234_5678_9ABC_DEF0);
    let mut b = mix64(seed ^ 0xFEDC_BA98_7654_3210);
    for &w in words {
        a = mix64(a ^ w);
        b = mix64(b.rotate_left(17) ^ w ^ a);
    }
    ((a as u128) << 64) | (b as u128) | 1
}

#[inline]
fn mk(kind: K, cc: BitId) -> Op {
    let mut o = Op::empty();
    o.kind = kind;
    o.c_condition = cc;
    o
}

#[inline]
fn mk_cx(c1: usize, t: usize, cc: BitId) -> Op {
    let mut o = mk(K::CX, cc);
    o.q_control1 = QubitId(c1 as u64);
    o.q_target = QubitId(t as u64);
    o
}

#[inline]
fn mk_x(t: usize, cc: BitId) -> Op {
    let mut o = mk(K::X, cc);
    o.q_target = QubitId(t as u64);
    o
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Default, Debug)]
struct Aff128 {
    h: u128,
    c: u8,
}

impl Aff128 {
    const ZERO: Self = Self { h: 0, c: 0 };
    const ONE: Self = Self { h: 0, c: 1 };
    #[inline(always)]
    fn is_zero(self) -> bool {
        self.h == 0 && self.c == 0
    }
    #[inline(always)]
    fn is_one(self) -> bool {
        self.h == 0 && self.c == 1
    }
    #[inline(always)]
    fn xor(self, o: Self) -> Self {
        Self {
            h: self.h ^ o.h,
            c: self.c ^ o.c,
        }
    }
    #[inline(always)]
    fn not(self) -> Self {
        Self {
            h: self.h,
            c: self.c ^ 1,
        }
    }
}

struct PolarHom {
    atoms: u64,
    pfac: HashMap<u128, Vec<u128>>,
}

impl PolarHom {
    fn new() -> Self {
        Self {
            atoms: 0,
            pfac: HashMap::with_capacity(1 << 19),
        }
    }
    #[inline]
    fn fresh(&mut self) -> Aff128 {
        self.atoms += 1;
        Aff128 {
            h: mix128(0xA70, &[self.atoms]),
            c: 0,
        }
    }
    fn core_and(&mut self, ha: u128, hb: u128) -> u128 {
        if ha == hb {
            return ha;
        }
        let mut fs: Vec<u128> = Vec::with_capacity(6);
        for h in [ha, hb] {
            if let Some(sub) = self.pfac.get(&h) {
                fs.extend_from_slice(sub);
            } else {
                fs.push(h);
            }
        }
        fs.sort_unstable();
        fs.dedup();
        if fs.len() == 1 {
            return fs[0];
        }
        let mut words = Vec::with_capacity(fs.len() * 2);
        for &f in &fs {
            words.push(f as u64);
            words.push((f >> 64) as u64);
        }
        let ph = mix128(0xB0D, &words);
        if fs.len() <= 16 {
            self.pfac.entry(ph).or_insert(fs);
        }
        ph
    }
    #[inline]
    fn and(&mut self, a: Aff128, b: Aff128) -> (Aff128, Option<u128>) {
        if a.is_zero() || b.is_zero() {
            return (Aff128::ZERO, None);
        }
        if a.is_one() {
            return (b, None);
        }
        if b.is_one() {
            return (a, None);
        }
        if a.h == b.h {
            return if a.c == b.c {
                (a, None)
            } else {
                (Aff128::ZERO, None)
            };
        }
        let core = self.core_and(a.h, b.h);
        let mut h = core;
        if a.c != 0 {
            h ^= b.h;
        }
        if b.c != 0 {
            h ^= a.h;
        }
        (
            Aff128 {
                h,
                c: a.c & b.c,
            },
            Some(core),
        )
    }
}

fn find_abi(ops: &[Op]) -> (usize, usize, Vec<bool>, Vec<bool>) {
    let (nq, nb, _, regs) = analyze_ops(ops.iter());
    let (nq, nb) = (nq as usize, nb as usize);
    let mut q_abi = vec![false; nq];
    let mut b_abi = vec![false; nb];
    for r in &regs {
        for slot in r {
            match slot {
                QubitOrBit::Qubit(q) => q_abi[q.0 as usize] = true,
                QubitOrBit::Bit(b) => b_abi[b.0 as usize] = true,
            }
        }
    }
    (nq, nb, q_abi, b_abi)
}

struct LiveSeg {
    start: u32,
    end: u32,
    phys_id: u32,
    next_for_orig: u32,
}

fn compute_occ_and_compact(ops: &mut [Op], cap_limit: usize, do_remap: bool) -> (Vec<i32>, i32) {
    let n = ops.len();
    let (nq, nb, q_abi, b_abi) = find_abi(ops);
    let mut ph = PolarHom::new();
    let mut qv = vec![Aff128::ZERO; nq];
    let mut bv = vec![Aff128::ZERO; nb];
    let mut bver = vec![0u32; nb];
    for q in 0..nq {
        if q_abi[q] {
            qv[q] = ph.fresh();
        }
    }
    for b in 0..nb {
        if b_abi[b] {
            bv[b] = ph.fresh();
        }
    }

    let mut q_head = vec![u32::MAX; nq];
    let mut q_tail = vec![u32::MAX; nq];
    let mut q_cur = vec![u32::MAX; nq];
    let mut q_min_d = vec![0u32; nq];
    let mut q_min_f = vec![0u32; nq];
    let mut q_common_cc: Vec<Option<(u64, u32)>> = vec![None; nq];
    let mut qsegs: Vec<LiveSeg> = Vec::with_capacity(65536);

    let (mut b_head, mut b_tail, mut b_cur) =
        (vec![u32::MAX; nb], vec![u32::MAX; nb], vec![u32::MAX; nb]);
    let mut bsegs: Vec<LiveSeg> = if do_remap {
        Vec::with_capacity(65536)
    } else {
        Vec::new()
    };

    let mut fstack: Vec<(u32, Aff128)> = Vec::with_capacity(32);
    let mut base_cond = Aff128::ONE;
    let mut next_fid = 1u32;

    for (i, o) in ops.iter().enumerate() {
        let iu = i as u32;
        if matches!(o.kind, K::Register | K::AppendToRegister | K::DebugPrint) {
            continue;
        }
        if do_remap && o.c_condition != NO_BIT {
            let bi = o.c_condition.0 as usize;
            if bi < nb && !b_abi[bi] {
                if b_cur[bi] == u32::MAX {
                    let s = bsegs.len() as u32;
                    bsegs.push(LiveSeg {
                        start: 0,
                        end: iu,
                        phys_id: u32::MAX,
                        next_for_orig: u32::MAX,
                    });
                    if b_head[bi] == u32::MAX {
                        b_head[bi] = s;
                    } else {
                        bsegs[b_tail[bi] as usize].next_for_orig = s;
                    }
                    b_tail[bi] = s;
                    b_cur[bi] = s;
                } else {
                    bsegs[b_cur[bi] as usize].end = iu;
                }
            }
        }
        match o.kind {
            K::PushCondition => {
                let b = o.c_condition.0 as usize;
                fstack.push((next_fid, base_cond));
                next_fid += 1;
                base_cond = ph.and(base_cond, bv[b]).0;
                continue;
            }
            K::PopCondition => {
                if let Some((_, prev)) = fstack.pop() {
                    base_cond = prev;
                }
                continue;
            }
            _ => {}
        }
        let sp = fstack.len() as u32;
        let cur_fid = fstack.last().map(|x| x.0).unwrap_or(0);
        if do_remap && o.c_target != NO_BIT {
            let bi = o.c_target.0 as usize;
            if bi < nb && !b_abi[bi] {
                let is_uncond_def = sp == 0
                    && o.c_condition == NO_BIT
                    && matches!(o.kind, K::Hmr | K::BitStore0 | K::BitStore1);
                if is_uncond_def || b_cur[bi] == u32::MAX {
                    let s = bsegs.len() as u32;
                    bsegs.push(LiveSeg {
                        start: if is_uncond_def { iu } else { 0 },
                        end: iu,
                        phys_id: u32::MAX,
                        next_for_orig: u32::MAX,
                    });
                    if b_head[bi] == u32::MAX {
                        b_head[bi] = s;
                    } else {
                        bsegs[b_tail[bi] as usize].next_for_orig = s;
                    }
                    b_tail[bi] = s;
                    b_cur[bi] = s;
                } else {
                    bsegs[b_cur[bi] as usize].end = iu;
                }
            }
        }
        let op_cc_tag = if o.c_condition != NO_BIT {
            Some((o.c_condition.0, bver[o.c_condition.0 as usize]))
        } else {
            None
        };

        let touched = [o.q_control2, o.q_control1, o.q_target];
        for qid in touched {
            if qid == NO_QUBIT {
                continue;
            }
            let q = qid.0 as usize;
            if q >= nq || q_abi[q] {
                continue;
            }
            let writes = (matches!(o.kind, K::X | K::CX | K::CCX | K::Hmr | K::R)
                && o.q_target.0 as usize == q)
                || (o.kind == K::Swap
                    && (o.q_target.0 as usize == q || o.q_control1.0 as usize == q));
            if q_cur[q] == u32::MAX {
                let s = qsegs.len() as u32;
                qsegs.push(LiveSeg {
                    start: iu,
                    end: iu,
                    phys_id: u32::MAX,
                    next_for_orig: u32::MAX,
                });
                if q_head[q] == u32::MAX {
                    q_head[q] = s;
                } else {
                    qsegs[q_tail[q] as usize].next_for_orig = s;
                }
                q_tail[q] = s;
                q_cur[q] = s;
                q_min_d[q] = sp;
                q_min_f[q] = cur_fid;
                q_common_cc[q] = if writes { op_cc_tag } else { None };
            } else {
                qsegs[q_cur[q] as usize].end = iu;
                while q_min_d[q] > 0
                    && (sp < q_min_d[q] || fstack[q_min_d[q] as usize - 1].0 != q_min_f[q])
                {
                    q_min_d[q] -= 1;
                    q_min_f[q] = if q_min_d[q] > 0 {
                        fstack[q_min_d[q] as usize - 1].0
                    } else {
                        0
                    };
                }
                if writes
                    && q_common_cc[q] != op_cc_tag
                    && (!matches!(o.kind, K::Hmr | K::R) || o.q_target.0 as usize != q)
                {
                    q_common_cc[q] = None;
                }
            }
            if o.kind == K::Swap {
                q_min_d[q] = 0;
                q_min_f[q] = 0;
                q_common_cc[q] = None;
            }
        }

        let eff = if o.c_condition != NO_BIT {
            ph.and(base_cond, bv[o.c_condition.0 as usize]).0
        } else {
            base_cond
        };
        match o.kind {
            K::X => {
                let t = o.q_target.0 as usize;
                qv[t] = qv[t].xor(eff);
            }
            K::CX => {
                let (c1, t) = (o.q_control1.0 as usize, o.q_target.0 as usize);
                qv[t] = qv[t].xor(ph.and(eff, qv[c1]).0);
            }
            K::CCX => {
                let (c1, c2, t) = (
                    o.q_control1.0 as usize,
                    o.q_control2.0 as usize,
                    o.q_target.0 as usize,
                );
                let p = ph.and(qv[c1], qv[c2]).0;
                qv[t] = qv[t].xor(ph.and(eff, p).0);
            }
            K::Swap => {
                let (a, b) = (o.q_control1.0 as usize, o.q_target.0 as usize);
                let d = ph.and(eff, qv[a].xor(qv[b])).0;
                qv[a] = qv[a].xor(d);
                qv[b] = qv[b].xor(d);
            }
            K::Hmr | K::R => {
                if o.kind == K::Hmr {
                    let b = o.c_target.0 as usize;
                    let m = ph.fresh();
                    let d = ph.and(eff, bv[b].xor(m)).0;
                    bv[b] = bv[b].xor(d);
                    bver[b] += 1;
                }
                let t = o.q_target.0 as usize;
                qv[t] = ph.and(qv[t], eff.not()).0;
            }
            K::BitInvert => {
                let b = o.c_target.0 as usize;
                bv[b] = bv[b].xor(eff);
                bver[b] += 1;
            }
            K::BitStore0 => {
                let b = o.c_target.0 as usize;
                bv[b] = ph.and(bv[b], eff.not()).0;
                bver[b] += 1;
            }
            K::BitStore1 => {
                let b = o.c_target.0 as usize;
                bv[b] = ph.and(bv[b].not(), eff.not()).0.not();
                bver[b] += 1;
            }
            _ => {}
        }

        for qid in touched {
            if qid == NO_QUBIT {
                continue;
            }
            let q = qid.0 as usize;
            if q >= nq || q_abi[q] || q_cur[q] == u32::MAX {
                continue;
            }
            let sym_z = qv[q].is_zero();
            let frame_ok = sp == q_min_d[q] && (sp == 0 || cur_fid == q_min_f[q]);
            let cc_ok =
                o.c_condition == NO_BIT || (op_cc_tag.is_some() && q_common_cc[q] == op_cc_tag);
            let c_rst =
                matches!(o.kind, K::Hmr | K::R) && o.q_target.0 as usize == q && frame_ok && cc_ok;
            if matches!(o.kind, K::Hmr | K::R)
                && o.q_target.0 as usize == q
                && !c_rst
                && q_common_cc[q] != op_cc_tag
            {
                q_common_cc[q] = None;
            }
            if sym_z || c_rst {
                qsegs[q_cur[q] as usize].end = iu;
                q_cur[q] = u32::MAX;
                qv[q] = Aff128::ZERO;
                q_common_cc[q] = None;
            }
        }
    }

    let mut diff = vec![0i32; n + 2];
    for q in 0..nq {
        if q_abi[q] {
            diff[0] += 1;
            diff[n] -= 1;
        }
    }
    for seg in &qsegs {
        diff[seg.start as usize] += 1;
        diff[seg.end as usize + 1] -= 1;
    }
    let mut occ = vec![0i32; n];
    let (mut cur, mut peak) = (0i32, 0i32);
    for i in 0..n {
        cur += diff[i];
        occ[i] = cur;
        if cur > peak {
            peak = cur;
        }
    }

    if do_remap {
        let color_greedy = |segs: &mut [LiveSeg], order: Option<&[usize]>, locked: &[bool]| -> u32 {
            let mut active: BinaryHeap<Reverse<(u32, u32)>> = BinaryHeap::new();
            let mut free_ids: BinaryHeap<Reverse<u32>> = BinaryHeap::new();
            let mut next_id = 0u32;
            let mut max_used = locked
                .iter()
                .enumerate()
                .filter(|x| *x.1)
                .map(|x| x.0 as u32 + 1)
                .max()
                .unwrap_or(0);
            let cnt = order.map_or(segs.len(), |o| o.len());
            for idx in 0..cnt {
                let si = order.map_or(idx, |o| o[idx]);
                let st = segs[si].start;
                while let Some(&Reverse((end, pid))) = active.peek() {
                    if end < st {
                        active.pop();
                        free_ids.push(Reverse(pid));
                    } else {
                        break;
                    }
                }
                let pid = if let Some(Reverse(f)) = free_ids.pop() {
                    f
                } else {
                    while (next_id as usize) < locked.len() && locked[next_id as usize] {
                        next_id += 1;
                    }
                    let p = next_id;
                    next_id += 1;
                    p
                };
                segs[si].phys_id = pid;
                max_used = max_used.max(pid + 1);
                active.push(Reverse((segs[si].end, pid)));
            }
            max_used
        };

        let max_q = color_greedy(&mut qsegs, None, &q_abi);
        assert!(
            max_q as usize <= cap_limit,
            "ctx_holds: remapped Q={} exceeded cap={} (peak={})",
            max_q,
            cap_limit,
            peak
        );

        let has_bsegs = !bsegs.is_empty();
        if has_bsegs {
            let mut b_order = Vec::with_capacity(bsegs.len());
            for (s, seg) in bsegs.iter().enumerate() {
                if seg.start == 0 {
                    b_order.push(s);
                }
            }
            for (s, seg) in bsegs.iter().enumerate() {
                if seg.start > 0 {
                    b_order.push(s);
                }
            }
            let _ = color_greedy(&mut bsegs, Some(&b_order), &b_abi);
        }

        let mut cur_qseg = q_head;
        let mut cur_bseg = b_head;
        for (i, o) in ops.iter_mut().enumerate() {
            if matches!(o.kind, K::Register | K::AppendToRegister | K::DebugPrint) {
                continue;
            }
            let iu = i as u32;
            if has_bsegs && o.c_condition != NO_BIT {
                let bi = o.c_condition.0 as usize;
                if bi < nb && !b_abi[bi] {
                    let mut s = cur_bseg[bi];
                    while s != u32::MAX && bsegs[s as usize].end < iu {
                        s = bsegs[s as usize].next_for_orig;
                    }
                    cur_bseg[bi] = s;
                    if s != u32::MAX {
                        o.c_condition = BitId(bsegs[s as usize].phys_id as u64);
                    }
                }
            }
            if matches!(o.kind, K::PushCondition | K::PopCondition) {
                continue;
            }
            if has_bsegs && o.c_target != NO_BIT {
                let bi = o.c_target.0 as usize;
                if bi < nb && !b_abi[bi] {
                    let mut s = cur_bseg[bi];
                    while s != u32::MAX && bsegs[s as usize].end < iu {
                        s = bsegs[s as usize].next_for_orig;
                    }
                    if s != u32::MAX
                        && bsegs[s as usize].next_for_orig != u32::MAX
                        && bsegs[bsegs[s as usize].next_for_orig as usize].start == iu
                    {
                        s = bsegs[s as usize].next_for_orig;
                    }
                    cur_bseg[bi] = s;
                    if s != u32::MAX {
                        o.c_target = BitId(bsegs[s as usize].phys_id as u64);
                    }
                }
            }
            for qref in [&mut o.q_control2, &mut o.q_control1, &mut o.q_target] {
                if *qref == NO_QUBIT {
                    continue;
                }
                let orig = qref.0 as usize;
                if orig >= nq || q_abi[orig] {
                    continue;
                }
                let mut s = cur_qseg[orig];
                while s != u32::MAX && qsegs[s as usize].end < iu {
                    s = qsegs[s as usize].next_for_orig;
                }
                cur_qseg[orig] = s;
                assert!(
                    s != u32::MAX && qsegs[s as usize].start <= iu,
                    "ctx_holds: missing qseg for q={} at op {}",
                    orig,
                    i
                );
                *qref = QubitId(qsegs[s as usize].phys_id as u64);
            }
        }
    }
    (occ, peak)
}

fn hoist_uncond_resets(ops: &[Op]) -> (Vec<Op>, usize) {
    let t0 = Instant::now();
    let n = ops.len();
    let (nq, nb, q_abi, b_abi) = find_abi(ops);
    let mut header_end = 0usize;
    for (i, o) in ops.iter().enumerate() {
        if matches!(o.kind, K::Register | K::AppendToRegister) {
            header_end = i + 1;
        }
    }
    let mut depth_before = vec![0u16; n + 1];
    let mut next_d0_before = vec![n; n + 1];
    {
        let mut d = 0u16;
        for (i, o) in ops.iter().enumerate() {
            depth_before[i] = d;
            if o.kind == K::PushCondition {
                d += 1;
            } else if o.kind == K::PopCondition {
                d = d.saturating_sub(1);
            }
        }
        depth_before[n] = d;
        let mut cur = n;
        for i in (0..=n).rev() {
            if depth_before[i] == 0 {
                cur = i;
            }
            next_d0_before[i] = cur;
        }
    }

    let mut last_q = vec![header_end; nq];
    let mut last_b = vec![header_end; nb];
    let mut before_ops: Vec<Vec<Op>> = vec![Vec::new(); n];
    let mut skipped = vec![false; n];
    let mut hoisted = 0usize;

    for (i, o) in ops.iter().enumerate() {
        if i < header_end {
            continue;
        }
        if depth_before[i] == 0 && o.c_condition == NO_BIT && matches!(o.kind, K::Hmr | K::R) {
            let q = o.q_target.0 as usize;
            let b_ok = if o.kind == K::Hmr && o.c_target != NO_BIT {
                !b_abi[o.c_target.0 as usize]
            } else {
                true
            };
            if !q_abi[q] && b_ok {
                let mut earliest = last_q[q] + 1;
                if o.kind == K::Hmr && o.c_target != NO_BIT {
                    earliest = earliest.max(last_b[o.c_target.0 as usize] + 1);
                }
                if earliest < i {
                    let hp = next_d0_before[earliest];
                    if hp < i && hp >= header_end {
                        before_ops[hp].push(*o);
                        skipped[i] = true;
                        hoisted += 1;
                    }
                }
            }
        }
        for qid in [o.q_control2, o.q_control1, o.q_target] {
            if qid != NO_QUBIT {
                last_q[qid.0 as usize] = i;
            }
        }
        for bid in [o.c_target, o.c_condition] {
            if bid != NO_BIT {
                last_b[bid.0 as usize] = i;
            }
        }
    }

    eprintln!(
        "[ctx_holds::hoist_hmr] hoisted {} unconditional Hmr/R gates in {:.2}s",
        hoisted,
        t0.elapsed().as_secs_f64()
    );
    if hoisted == 0 {
        return (ops.to_vec(), 0);
    }
    let mut out = Vec::with_capacity(n);
    for (i, o) in ops.iter().enumerate() {
        if !before_ops[i].is_empty() {
            out.extend_from_slice(&before_ops[i]);
        }
        if !skipped[i] {
            out.push(*o);
        }
    }
    (out, hoisted)
}

fn insert_exact_dup_loans(ops: &[Op]) -> Vec<Op> {
    let t0 = Instant::now();
    let (nq, nb, q_abi, b_abi) = find_abi(ops);
    let mut ph = PolarHom::new();
    let mut qv = vec![Aff128::ZERO; nq];
    let mut bv = vec![Aff128::ZERO; nb];
    for q in 0..nq {
        if q_abi[q] {
            qv[q] = ph.fresh();
        }
    }
    for b in 0..nb {
        if b_abi[b] {
            bv[b] = ph.fresh();
        }
    }
    let mut holders: HashMap<u128, Vec<usize>> = HashMap::with_capacity(nq * 2);
    for q in 0..nq {
        if qv[q].h != 0 {
            holders.entry(qv[q].h).or_default().push(q);
        }
    }

    let mut pending: Vec<usize> = (0..nq).filter(|&q| !q_abi[q]).collect();
    let mut is_pending = vec![true; nq];
    let mut changed_h: Vec<u128> = Vec::with_capacity(8);

    let set_q = |q: usize,
                 nv: Aff128,
                 qv: &mut [Aff128],
                 holders: &mut HashMap<u128, Vec<usize>>,
                 changed: &mut Vec<u128>| {
        let old = qv[q];
        if old == nv {
            return;
        }
        if old.h != 0 {
            changed.push(old.h);
            if let Some(v) = holders.get_mut(&old.h) {
                if let Some(p) = v.iter().position(|&x| x == q) {
                    v.swap_remove(p);
                }
                if v.is_empty() {
                    holders.remove(&old.h);
                }
            }
        }
        if nv.h != 0 {
            changed.push(nv.h);
            holders.entry(nv.h).or_default().push(q);
        }
        qv[q] = nv;
    };

    let mut depth = 0usize;
    let mut first_d0 = vec![usize::MAX; nq];
    let mut last_dup_d0 = vec![usize::MAX; nq];
    let mut on = vec![false; nq];
    let mut last_d0_pos = usize::MAX;
    let mut cands: Vec<(usize, usize, usize)> = Vec::new();

    for (i, o) in ops.iter().enumerate() {
        if depth == 0 && !matches!(o.kind, K::Register | K::AppendToRegister | K::DebugPrint) {
            for &w in &pending {
                is_pending[w] = false;
                if q_abi[w] {
                    continue;
                }
                let has_d = qv[w].h != 0 && holders.get(&qv[w].h).is_some_and(|m| m.len() >= 2);
                if has_d && !on[w] {
                    on[w] = true;
                    if first_d0[w] == usize::MAX {
                        first_d0[w] = i;
                    }
                } else if !has_d && on[w] {
                    on[w] = false;
                    last_dup_d0[w] = last_d0_pos;
                }
            }
            pending.clear();
            last_d0_pos = i;
        }
        for qid in [o.q_control2, o.q_control1, o.q_target] {
            if qid != NO_QUBIT {
                let w = qid.0 as usize;
                if w < nq && !q_abi[w] {
                    if first_d0[w] != usize::MAX {
                        let r = if on[w] { last_d0_pos } else { last_dup_d0[w] };
                        if r != usize::MAX && r > first_d0[w] + 4 {
                            cands.push((w, first_d0[w], r));
                        }
                    }
                    first_d0[w] = usize::MAX;
                    last_dup_d0[w] = usize::MAX;
                    on[w] = false;
                    if !is_pending[w] {
                        is_pending[w] = true;
                        pending.push(w);
                    }
                }
            }
        }

        changed_h.clear();
        match o.kind {
            K::PushCondition => depth += 1,
            K::PopCondition => depth = depth.saturating_sub(1),
            K::X if depth == 0 && o.c_condition == NO_BIT => {
                let t = o.q_target.0 as usize;
                set_q(t, qv[t].not(), &mut qv, &mut holders, &mut changed_h);
            }
            K::CX if depth == 0 && o.c_condition == NO_BIT => {
                let (c1, t) = (o.q_control1.0 as usize, o.q_target.0 as usize);
                set_q(t, qv[t].xor(qv[c1]), &mut qv, &mut holders, &mut changed_h);
            }
            K::CCX if depth == 0 && o.c_condition == NO_BIT => {
                let (c1, c2, t) = (
                    o.q_control1.0 as usize,
                    o.q_control2.0 as usize,
                    o.q_target.0 as usize,
                );
                let p = ph.and(qv[c1], qv[c2]).0;
                set_q(t, qv[t].xor(p), &mut qv, &mut holders, &mut changed_h);
            }
            K::Swap if depth == 0 && o.c_condition == NO_BIT => {
                let (a, b) = (o.q_control1.0 as usize, o.q_target.0 as usize);
                let (va, vb) = (qv[a], qv[b]);
                set_q(a, vb, &mut qv, &mut holders, &mut changed_h);
                set_q(b, va, &mut qv, &mut holders, &mut changed_h);
            }
            K::Hmr | K::R if depth == 0 && o.c_condition == NO_BIT => {
                if o.kind == K::Hmr {
                    bv[o.c_target.0 as usize] = ph.fresh();
                }
                set_q(
                    o.q_target.0 as usize,
                    Aff128::ZERO,
                    &mut qv,
                    &mut holders,
                    &mut changed_h,
                );
            }
            K::X | K::CX | K::CCX | K::Hmr | K::R => {
                let f = ph.fresh();
                set_q(
                    o.q_target.0 as usize,
                    f,
                    &mut qv,
                    &mut holders,
                    &mut changed_h,
                );
            }
            K::Swap => {
                let (f1, f2) = (ph.fresh(), ph.fresh());
                set_q(
                    o.q_control1.0 as usize,
                    f1,
                    &mut qv,
                    &mut holders,
                    &mut changed_h,
                );
                set_q(
                    o.q_target.0 as usize,
                    f2,
                    &mut qv,
                    &mut holders,
                    &mut changed_h,
                );
            }
            _ => {}
        }
        for &kh in &changed_h {
            if let Some(m) = holders.get(&kh) {
                for &w in m {
                    if !q_abi[w] && !is_pending[w] {
                        is_pending[w] = true;
                        pending.push(w);
                    }
                }
            }
        }
    }

    cands.sort_by_key(|x| (Reverse(x.2 - x.1), x.1, x.0));
    let mut starts_at: HashMap<usize, Vec<usize>> = HashMap::new();
    let mut ends_at: HashMap<usize, Vec<usize>> = HashMap::new();
    for (idx, &(_, e, r)) in cands.iter().enumerate() {
        starts_at.entry(e).or_default().push(idx);
        ends_at.entry(r).or_default().push(idx);
    }

    let mut ph2: PolarHom;
    let mut qv2 = vec![Aff128::ZERO; nq];
    let mut bv2 = vec![Aff128::ZERO; nb];
    let mut holders2: HashMap<u128, Vec<usize>> = HashMap::with_capacity(nq * 2);
    let mut active_saved: HashMap<usize, Aff128> = HashMap::new();
    let mut pre_ops: Vec<Vec<Op>> = vec![Vec::new(); ops.len()];
    let mut banned: HashSet<usize> = HashSet::new();
    let mut applied = 0usize;
    let mut dummy_ch = Vec::new();
    // Every failing round bans at least one not-yet-banned candidate, so the loop must converge
    // within `cands.len() + 1` rounds; never emit a round that cleared a wire without restoring it.
    let max_rounds = cands.len() + 2;
    let mut rounds = 0usize;
    let mut converged = false;

    for _round in 0..max_rounds {
        rounds += 1;
        ph2 = PolarHom::new();
        qv2.fill(Aff128::ZERO);
        bv2.fill(Aff128::ZERO);
        holders2.clear();
        for q in 0..nq {
            if q_abi[q] {
                qv2[q] = ph2.fresh();
                holders2.entry(qv2[q].h).or_default().push(q);
            }
        }
        for b in 0..nb {
            if b_abi[b] {
                bv2[b] = ph2.fresh();
            }
        }
        active_saved.clear();
        for v in &mut pre_ops {
            v.clear();
        }
        let mut depth2 = 0usize;
        applied = 0;
        let mut failed_any = false;

        for (i, o) in ops.iter().enumerate() {
            if let Some(e_list) = ends_at.get(&i) {
                for &cidx in e_list {
                    let w = cands[cidx].0;
                    if let Some(saved_v) = active_saved.remove(&w) {
                        let src = holders2
                            .get(&saved_v.h)
                            .and_then(|v| v.iter().copied().find(|&u| u != w));
                        if let Some(u) = src {
                            pre_ops[i].push(mk_cx(u, w, NO_BIT));
                            if qv2[u].c != saved_v.c {
                                pre_ops[i].push(mk_x(w, NO_BIT));
                            }
                            dummy_ch.clear();
                            set_q(w, saved_v, &mut qv2, &mut holders2, &mut dummy_ch);
                        } else {
                            banned.insert(cidx);
                            failed_any = true;
                            dummy_ch.clear();
                            set_q(w, saved_v, &mut qv2, &mut holders2, &mut dummy_ch);
                        }
                    }
                }
            }
            if let Some(s_list) = starts_at.get(&i) {
                for &cidx in s_list {
                    if banned.contains(&cidx) {
                        continue;
                    }
                    let w = cands[cidx].0;
                    if active_saved.contains_key(&w) {
                        continue;
                    }
                    let key = qv2[w];
                    if key.h == 0 {
                        continue;
                    }
                    let src = holders2
                        .get(&key.h)
                        .and_then(|v| v.iter().copied().find(|&u| u != w));
                    if let Some(u) = src {
                        if qv2[u].c != key.c {
                            pre_ops[i].push(mk_x(w, NO_BIT));
                        }
                        pre_ops[i].push(mk_cx(u, w, NO_BIT));
                        active_saved.insert(w, key);
                        dummy_ch.clear();
                        set_q(w, Aff128::ZERO, &mut qv2, &mut holders2, &mut dummy_ch);
                        applied += 1;
                    }
                }
            }
            dummy_ch.clear();
            match o.kind {
                K::PushCondition => depth2 += 1,
                K::PopCondition => depth2 = depth2.saturating_sub(1),
                K::X if depth2 == 0 && o.c_condition == NO_BIT => {
                    let t = o.q_target.0 as usize;
                    set_q(t, qv2[t].not(), &mut qv2, &mut holders2, &mut dummy_ch);
                }
                K::CX if depth2 == 0 && o.c_condition == NO_BIT => {
                    let (c1, t) = (o.q_control1.0 as usize, o.q_target.0 as usize);
                    set_q(
                        t,
                        qv2[t].xor(qv2[c1]),
                        &mut qv2,
                        &mut holders2,
                        &mut dummy_ch,
                    );
                }
                K::CCX if depth2 == 0 && o.c_condition == NO_BIT => {
                    let (c1, c2, t) = (
                        o.q_control1.0 as usize,
                        o.q_control2.0 as usize,
                        o.q_target.0 as usize,
                    );
                    let p = ph2.and(qv2[c1], qv2[c2]).0;
                    set_q(t, qv2[t].xor(p), &mut qv2, &mut holders2, &mut dummy_ch);
                }
                K::Swap if depth2 == 0 && o.c_condition == NO_BIT => {
                    let (a, b) = (o.q_control1.0 as usize, o.q_target.0 as usize);
                    let (va, vb) = (qv2[a], qv2[b]);
                    set_q(a, vb, &mut qv2, &mut holders2, &mut dummy_ch);
                    set_q(b, va, &mut qv2, &mut holders2, &mut dummy_ch);
                }
                K::Hmr | K::R if depth2 == 0 && o.c_condition == NO_BIT => {
                    if o.kind == K::Hmr {
                        bv2[o.c_target.0 as usize] = ph2.fresh();
                    }
                    set_q(
                        o.q_target.0 as usize,
                        Aff128::ZERO,
                        &mut qv2,
                        &mut holders2,
                        &mut dummy_ch,
                    );
                }
                K::X | K::CX | K::CCX | K::Hmr | K::R => {
                    let f = ph2.fresh();
                    set_q(
                        o.q_target.0 as usize,
                        f,
                        &mut qv2,
                        &mut holders2,
                        &mut dummy_ch,
                    );
                }
                K::Swap => {
                    let (f1, f2) = (ph2.fresh(), ph2.fresh());
                    set_q(
                        o.q_control1.0 as usize,
                        f1,
                        &mut qv2,
                        &mut holders2,
                        &mut dummy_ch,
                    );
                    set_q(
                        o.q_target.0 as usize,
                        f2,
                        &mut qv2,
                        &mut holders2,
                        &mut dummy_ch,
                    );
                }
                _ => {}
            }
        }
        if !failed_any {
            converged = true;
            break;
        }
    }
    assert!(converged, "ctx_holds::dup_loans did not converge in {max_rounds} rounds");

    eprintln!(
        "[ctx_holds::dup_loans] applied {} dup loans (from {} cands, banned {}, rounds {}) in {:.2}s",
        applied,
        cands.len(),
        banned.len(),
        rounds,
        t0.elapsed().as_secs_f64()
    );
    let mut out = Vec::with_capacity(ops.len() + applied * 3);
    for (i, o) in ops.iter().enumerate() {
        if !pre_ops[i].is_empty() {
            out.extend_from_slice(&pre_ops[i]);
        }
        out.push(*o);
    }
    out
}

struct PolarProdSite {
    op_idx: usize,
    t: usize,
    ca: u8,
    cb: u8,
    ah: u128,
    bh: u128,
    prod_val_h: u128,
    prod_val_c: u8,
}

struct PolarHoldCand {
    core_h: u128,
    prod_op: usize,
    cons_op: usize,
    start_op: usize,
    use_late: Option<(usize, u8, u8, u8)>,
    prod_ca: u8,
    prod_cb: u8,
    prod_t: usize,
    cons_d: u8,
    cons_ca: u8,
    cons_cb: u8,
    cons_c1: usize,
    cons_c2: usize,
    cons_t: usize,
    // Producer operand order `(a.h, b.h)` the consumer fields are aligned to; `None` means the
    // consumer factors the core differently and is only valid against a constant-free hold.
    cons_ref: Option<(u128, u128)>,
    prod_ref: (u128, u128),
}

fn pass_polar_ctx_holds(mut ops: Vec<Op>, cap: usize) -> (Vec<Op>, usize, f64) {
    let t0 = Instant::now();
    let n = ops.len();
    let (occ_init, peak_init) = compute_occ_and_compact(&mut ops, cap, false);
    let (nq, nb, q_abi, b_abi) = find_abi(&ops);
    let mut ph = PolarHom::new();
    let mut qv = vec![Aff128::ZERO; nq];
    let mut bv = vec![Aff128::ZERO; nb];
    let mut bver = vec![0u32; nb];
    for q in 0..nq {
        if q_abi[q] {
            qv[q] = ph.fresh();
        }
    }
    for b in 0..nb {
        if b_abi[b] {
            bv[b] = ph.fresh();
        }
    }

    let mut holders: HashMap<u128, Vec<usize>> = HashMap::with_capacity(nq * 2);
    for q in 0..nq {
        if qv[q].h != 0 {
            holders.entry(qv[q].h).or_default().push(q);
        }
    }
    let set_q =
        |q: usize, nv: Aff128, qv: &mut [Aff128], holders: &mut HashMap<u128, Vec<usize>>| {
            let old = qv[q];
            if old == nv {
                return;
            }
            if old.h != 0 {
                if let Some(v) = holders.get_mut(&old.h) {
                    if let Some(p) = v.iter().position(|&x| x == q) {
                        v.swap_remove(p);
                    }
                    if v.is_empty() {
                        holders.remove(&old.h);
                    }
                }
            }
            if nv.h != 0 {
                holders.entry(nv.h).or_default().push(q);
            }
            qv[q] = nv;
        };

    let mut fstack: Vec<(u32, Aff128)> = Vec::with_capacity(32);
    let mut base_cond = Aff128::ONE;
    let mut next_fid = 1u32;
    let mut q_min_d = vec![0u32; nq];
    let mut q_min_f = vec![0u32; nq];
    let mut q_common_cc: Vec<Option<(u64, u32)>> = vec![None; nq];
    let mut q_active = q_abi.clone();

    let mut next_d0 = vec![n; n];
    {
        let mut d = 0usize;
        let mut d_aft = vec![0usize; n];
        for (i, o) in ops.iter().enumerate() {
            if o.kind == K::PushCondition {
                d += 1;
            } else if o.kind == K::PopCondition {
                d = d.saturating_sub(1);
            }
            d_aft[i] = d;
        }
        let mut cur = n;
        for i in (0..n).rev() {
            if d_aft[i] == 0 {
                cur = i;
            }
            next_d0[i] = cur;
        }
    }

    let mut last_prod: HashMap<u128, PolarProdSite> = HashMap::with_capacity(1 << 18);
    let mut gone_core: HashMap<u128, (usize, usize, u8)> = HashMap::with_capacity(1 << 18);
    let mut cands: Vec<PolarHoldCand> = Vec::new();
    let mut s1_rejected = 0usize;
    let mut s1_ext_rejected = 0usize;

    for (i, o) in ops.iter().enumerate() {
        match o.kind {
            K::Register | K::AppendToRegister | K::DebugPrint => continue,
            K::PushCondition => {
                let b = o.c_condition.0 as usize;
                fstack.push((next_fid, base_cond));
                next_fid += 1;
                base_cond = ph.and(base_cond, bv[b]).0;
                continue;
            }
            K::PopCondition => {
                if let Some((_, prev)) = fstack.pop() {
                    base_cond = prev;
                }
                continue;
            }
            _ => {}
        }
        let sp = fstack.len() as u32;
        let cur_fid = fstack.last().map(|x| x.0).unwrap_or(0);
        let op_cc_tag = if o.c_condition != NO_BIT {
            Some((o.c_condition.0, bver[o.c_condition.0 as usize]))
        } else {
            None
        };
        let eff = if o.c_condition != NO_BIT {
            ph.and(base_cond, bv[o.c_condition.0 as usize]).0
        } else {
            base_cond
        };
        let d = (sp as usize) + usize::from(o.c_condition != NO_BIT);

        if o.kind == K::CCX {
            let (c1, c2, t) = (
                o.q_control1.0 as usize,
                o.q_control2.0 as usize,
                o.q_target.0 as usize,
            );
            let (a, b) = (qv[c1], qv[c2]);
            if a.h != 0 && b.h != 0 && a.h != b.h && c1 != t && c2 != t && c1 != c2 {
                let (_, core_opt) = ph.and(a, b);
                if let Some(ch) = core_opt {
                    if let Some(pr) = last_prod.get(&ch) {
                        let dis_pos = next_d0[i];
                        if dis_pos < n {
                            let mut start_op = pr.op_idx;
                            let mut use_late = None;
                            if let Some(&(gop, gw, gc)) = gone_core.get(&ch) {
                                if gop > pr.op_idx && gop < i && gop > start_op {
                                    start_op = gop;
                                    use_late = Some((gw, gc, 0, 0));
                                }
                            }
                            if pr.prod_val_h != 0 && pr.prod_val_h != ch {
                                if let Some(&(gop, gw, gc)) = gone_core.get(&pr.prod_val_h) {
                                    if gop > pr.op_idx && gop < i && gop > start_op {
                                        start_op = gop;
                                        use_late = Some((gw, gc ^ pr.prod_val_c, pr.ca, pr.cb));
                                    }
                                }
                            }
                            let (h_ca0, h_cb0) = match use_late {
                                Some((_, _, lca, lcb)) => (lca, lcb),
                                None => (pr.ca, pr.cb),
                            };
                            let aligned = if a.h == pr.ah && b.h == pr.bh {
                                Some((c1, c2, a.c, b.c, Some((pr.ah, pr.bh))))
                            } else if a.h == pr.bh && b.h == pr.ah {
                                Some((c2, c1, b.c, a.c, Some((pr.ah, pr.bh))))
                            } else if h_ca0 == 0 && h_cb0 == 0 {
                                Some((c1, c2, a.c, b.c, None))
                            } else {
                                None
                            };
                            if aligned.is_none() {
                                s1_rejected += 1;
                            }
                            if let Some((oc1, oc2, oca, ocb, oref)) = aligned {
                                cands.push(PolarHoldCand {
                                    core_h: ch,
                                    prod_op: pr.op_idx,
                                    cons_op: i,
                                    start_op,
                                    use_late,
                                    prod_ca: pr.ca,
                                    prod_cb: pr.cb,
                                    prod_t: pr.t,
                                    cons_d: d.min(7) as u8,
                                    cons_ca: oca,
                                    cons_cb: ocb,
                                    cons_c1: oc1,
                                    cons_c2: oc2,
                                    cons_t: t,
                                    cons_ref: oref,
                                    prod_ref: (pr.ah, pr.bh),
                                });
                            }
                        }
                    }
                    if d == 0 {
                        let (pval, _) = ph.and(a, b);
                        let (pvh, pvc) = if qv[t].is_zero() {
                            (pval.h, pval.c)
                        } else {
                            (0, 0)
                        };
                        last_prod.insert(
                            ch,
                            PolarProdSite {
                                op_idx: i,
                                t,
                                ca: a.c,
                                cb: b.c,
                                ah: a.h,
                                bh: b.h,
                                prod_val_h: pvh,
                                prod_val_c: pvc,
                            },
                        );
                    }
                }
            }
        }

        let mut old_ws = [(usize::MAX, Aff128::ZERO); 2];
        match o.kind {
            K::X | K::CX | K::CCX | K::Hmr | K::R => {
                let t = o.q_target.0 as usize;
                old_ws[0] = (t, qv[t]);
                if !q_abi[t] {
                    if !q_active[t] {
                        q_active[t] = true;
                        q_min_d[t] = sp;
                        q_min_f[t] = cur_fid;
                        q_common_cc[t] = op_cc_tag;
                    } else {
                        while q_min_d[t] > 0
                            && (sp < q_min_d[t]
                                || fstack[q_min_d[t] as usize - 1].0 != q_min_f[t])
                        {
                            q_min_d[t] -= 1;
                            q_min_f[t] = if q_min_d[t] > 0 {
                                fstack[q_min_d[t] as usize - 1].0
                            } else {
                                0
                            };
                        }
                        if !matches!(o.kind, K::Hmr | K::R) && q_common_cc[t] != op_cc_tag {
                            q_common_cc[t] = None;
                        }
                    }
                }
            }
            K::Swap => {
                let (a, b) = (o.q_control1.0 as usize, o.q_target.0 as usize);
                old_ws[0] = (a, qv[a]);
                old_ws[1] = (b, qv[b]);
                for q in [a, b] {
                    if !q_abi[q] {
                        q_active[q] = true;
                        q_min_d[q] = 0;
                        q_min_f[q] = 0;
                        q_common_cc[q] = None;
                    }
                }
            }
            _ => {}
        }

        match o.kind {
            K::X => {
                let t = o.q_target.0 as usize;
                set_q(t, qv[t].xor(eff), &mut qv, &mut holders);
            }
            K::CX => {
                let (c1, t) = (o.q_control1.0 as usize, o.q_target.0 as usize);
                let d = ph.and(eff, qv[c1]).0;
                set_q(t, qv[t].xor(d), &mut qv, &mut holders);
            }
            K::CCX => {
                let (c1, c2, t) = (
                    o.q_control1.0 as usize,
                    o.q_control2.0 as usize,
                    o.q_target.0 as usize,
                );
                let p = ph.and(qv[c1], qv[c2]).0;
                let d = ph.and(eff, p).0;
                set_q(t, qv[t].xor(d), &mut qv, &mut holders);
            }
            K::Swap => {
                let (a, b) = (o.q_control1.0 as usize, o.q_target.0 as usize);
                let d = ph.and(eff, qv[a].xor(qv[b])).0;
                let (na, nbv) = (qv[a].xor(d), qv[b].xor(d));
                set_q(a, na, &mut qv, &mut holders);
                set_q(b, nbv, &mut qv, &mut holders);
            }
            K::Hmr | K::R => {
                if o.kind == K::Hmr {
                    let b = o.c_target.0 as usize;
                    let m = ph.fresh();
                    let d = ph.and(eff, bv[b].xor(m)).0;
                    bv[b] = bv[b].xor(d);
                    bver[b] += 1;
                }
                let t = o.q_target.0 as usize;
                let frame_ok = sp == q_min_d[t] && (sp == 0 || cur_fid == q_min_f[t]);
                let cc_ok = o.c_condition == NO_BIT
                    || (op_cc_tag.is_some() && q_common_cc[t] == op_cc_tag);
                if !q_abi[t] && q_active[t] && frame_ok && cc_ok {
                    set_q(t, Aff128::ZERO, &mut qv, &mut holders);
                    q_active[t] = false;
                    q_common_cc[t] = None;
                } else {
                    if !q_abi[t] && q_common_cc[t] != op_cc_tag {
                        q_common_cc[t] = None;
                    }
                    let nv = ph.and(qv[t], eff.not()).0;
                    set_q(t, nv, &mut qv, &mut holders);
                }
            }
            K::BitInvert => {
                let b = o.c_target.0 as usize;
                bv[b] = bv[b].xor(eff);
                bver[b] += 1;
            }
            K::BitStore0 => {
                let b = o.c_target.0 as usize;
                bv[b] = ph.and(bv[b], eff.not()).0;
                bver[b] += 1;
            }
            K::BitStore1 => {
                let b = o.c_target.0 as usize;
                bv[b] = ph.and(bv[b].not(), eff.not()).0.not();
                bver[b] += 1;
            }
            _ => {}
        }
        for &(w, ov) in &old_ws {
            if w != usize::MAX && !q_abi[w] && qv[w].is_zero() {
                q_active[w] = false;
                q_common_cc[w] = None;
            }
            if w != usize::MAX
                && sp == 0
                && ov.h != 0
                && qv[w].h != ov.h
                && !holders.contains_key(&ov.h)
            {
                gone_core.insert(ov.h, (i, w, ov.c));
            }
        }
    }

    let mut occ = occ_init;
    cands.sort_by_key(|c| {
        (
            (next_d0[c.cons_op] - c.start_op) << (c.cons_d as usize),
            c.start_op,
            c.cons_op,
            c.prod_op,
        )
    });

    struct PlacedHold {
        vwire: usize,
        h_ca: u8,
        h_cb: u8,
        // Producer operand order `(a.h, b.h)` that `h_ca`/`h_cb` refer to.
        h_ref: (u128, u128),
        start_op: usize,
        use_late: Option<(usize, u8, u8, u8)>,
        prod_op: usize,
        prod_t: usize,
        consumers: Vec<(usize, u8, u8, usize, usize, usize)>,
        dis_op: usize,
        dis_c1: usize,
        dis_c2: usize,
        dis_ca: u8,
        dis_cb: u8,
    }

    let controls_survive_to_d0 =
        |cons_op: usize, dis_op: usize, c1: usize, c2: usize, ca: u8, cb: u8| -> Option<(u8, u8)> {
            for k in (cons_op + 1)..=dis_op {
                let ok = &ops[k];
                match ok.kind {
                    K::X | K::CX | K::CCX | K::Hmr | K::R => {
                        let qt = ok.q_target.0 as usize;
                        if qt == c1 || qt == c2 {
                            return None;
                        }
                    }
                    K::Swap => {
                        if ok.q_control1.0 as usize == c1
                            || ok.q_target.0 as usize == c1
                            || ok.q_control1.0 as usize == c2
                            || ok.q_target.0 as usize == c2
                        {
                            return None;
                        }
                    }
                    _ => {}
                }
            }
            Some((ca, cb))
        };

    let mut placed_list: Vec<PlacedHold> = Vec::new();
    let mut active_by_core: HashMap<u128, usize> = HashMap::new();
    let mut prod_claimed: HashSet<usize> = HashSet::new();
    let mut cons_claimed: HashSet<usize> = HashSet::new();
    let mut next_vwire = nq;
    let mut saved_static = 0usize;
    let mut saved_proxy = 0.0f64;

    for c in &cands {
        if cons_claimed.contains(&c.cons_op) || prod_claimed.contains(&c.cons_op) {
            continue;
        }
        let dis_op = next_d0[c.cons_op];
        let Some((dca, dcb)) = (if dis_op == c.cons_op {
            Some((c.cons_ca, c.cons_cb))
        } else {
            controls_survive_to_d0(
                c.cons_op, dis_op, c.cons_c1, c.cons_c2, c.cons_ca, c.cons_cb,
            )
        }) else {
            continue;
        };

        if let Some(&pidx) = active_by_core.get(&c.core_h) {
            let phold = &placed_list[pidx];
            let order_ok = (phold.h_ca == 0 && phold.h_cb == 0) || c.cons_ref == Some(phold.h_ref);
            if !order_ok {
                s1_ext_rejected += 1;
            }
            if order_ok
                && phold.start_op <= c.start_op
                && phold.dis_op < c.cons_op
                && dis_op - phold.dis_op <= 500_000
            {
                let ext_lo = phold.dis_op + 1;
                let ext_hi = dis_op;
                if occ[ext_lo..=ext_hi].iter().all(|&v| (v as usize) < cap) {
                    for v in &mut occ[ext_lo..=ext_hi] {
                        *v += 1;
                    }
                    let phold = &mut placed_list[pidx];
                    phold.consumers.push((
                        c.cons_op, c.cons_ca, c.cons_cb, c.cons_c1, c.cons_c2, c.cons_t,
                    ));
                    phold.dis_op = dis_op;
                    phold.dis_c1 = c.cons_c1;
                    phold.dis_c2 = c.cons_c2;
                    phold.dis_ca = dca;
                    phold.dis_cb = dcb;
                    cons_claimed.insert(c.cons_op);
                    saved_static += 1;
                    saved_proxy += 0.5f64.powi(c.cons_d as i32);
                    continue;
                }
            }
        }

        if c.use_late.is_none()
            && (prod_claimed.contains(&c.prod_op) || cons_claimed.contains(&c.prod_op))
        {
            continue;
        }
        let s = c.start_op;
        let e = dis_op;
        if e <= s || e - s > 500_000 {
            continue;
        }
        if !occ[s..=e].iter().all(|&v| (v as usize) < cap) {
            continue;
        }
        for v in &mut occ[s..=e] {
            *v += 1;
        }
        let vw = next_vwire;
        next_vwire += 1;
        let (h_ca, h_cb) = if let Some((_, _, lca, lcb)) = c.use_late {
            (lca, lcb)
        } else {
            (c.prod_ca, c.prod_cb)
        };
        if c.use_late.is_none() {
            prod_claimed.insert(c.prod_op);
        }
        cons_claimed.insert(c.cons_op);
        let pidx = placed_list.len();
        placed_list.push(PlacedHold {
            vwire: vw,
            h_ca,
            h_cb,
            h_ref: c.prod_ref,
            start_op: s,
            use_late: c.use_late,
            prod_op: c.prod_op,
            prod_t: c.prod_t,
            consumers: vec![(
                c.cons_op, c.cons_ca, c.cons_cb, c.cons_c1, c.cons_c2, c.cons_t,
            )],
            dis_op,
            dis_c1: c.cons_c1,
            dis_c2: c.cons_c2,
            dis_ca: dca,
            dis_cb: dcb,
        });
        active_by_core.insert(c.core_h, pidx);
        saved_static += 1;
        saved_proxy += 0.5f64.powi(c.cons_d as i32);
    }

    eprintln!(
        "[ctx_holds::polar_ctx] peak={}/{} cands={} placed={} saved_static=-{} saved_proxy=-{:.2} s1_rejected={} s1_ext_rejected={} in {:.2}s",
        peak_init,
        cap,
        cands.len(),
        placed_list.len(),
        saved_static,
        saved_proxy,
        s1_rejected,
        s1_ext_rejected,
        t0.elapsed().as_secs_f64()
    );
    if saved_static == 0 {
        return (ops, 0, 0.0);
    }

    let mut before_map: HashMap<usize, Vec<Op>> = HashMap::new();
    let mut after_map: HashMap<usize, Vec<Op>> = HashMap::new();
    let mut replace_map: HashMap<usize, Vec<Op>> = HashMap::new();
    let mut next_bit = nb as u64;

    for phold in &placed_list {
        let vw = phold.vwire;
        if let Some((src_w, src_c, _, _)) = phold.use_late {
            let ent = before_map.entry(phold.start_op).or_default();
            ent.push(mk_cx(src_w, vw, NO_BIT));
            if src_c != 0 {
                ent.push(mk_x(vw, NO_BIT));
            }
        } else {
            let orig = ops[phold.prod_op];
            let mut ccx_vw = orig;
            ccx_vw.q_target = QubitId(vw as u64);
            let cx_to_t = mk_cx(vw, phold.prod_t, NO_BIT);
            replace_map.insert(phold.prod_op, vec![ccx_vw, cx_to_t]);
        }

        for &(cop, cak, cbk, c1k, c2k, tk) in &phold.consumers {
            let cc_k = ops[cop].c_condition;
            let da = phold.h_ca ^ cak;
            let db = phold.h_cb ^ cbk;
            let const_flip = (phold.h_ca & phold.h_cb) ^ (cak & cbk) ^ (da & cbk) ^ (db & cak);
            let mut rep = Vec::with_capacity(4);
            rep.push(mk_cx(vw, tk, cc_k));
            if db != 0 {
                rep.push(mk_cx(c1k, tk, cc_k));
            }
            if da != 0 {
                rep.push(mk_cx(c2k, tk, cc_k));
            }
            if const_flip != 0 {
                rep.push(mk_x(tk, cc_k));
            }
            replace_map.insert(cop, rep);
        }

        let mf = BitId(next_bit);
        next_bit += 1;
        let da = phold.h_ca ^ phold.dis_ca;
        let db = phold.h_cb ^ phold.dis_cb;
        let ent = after_map.entry(phold.dis_op).or_default();
        let mut hm = mk(K::Hmr, NO_BIT);
        hm.q_target = QubitId(vw as u64);
        hm.c_target = mf;
        ent.push(hm);
        let mut cz = mk(K::CZ, mf);
        cz.q_control1 = QubitId(phold.dis_c1 as u64);
        cz.q_target = QubitId(phold.dis_c2 as u64);
        ent.push(cz);
        if db != 0 {
            let mut z1 = mk(K::Z, mf);
            z1.q_target = QubitId(phold.dis_c1 as u64);
            ent.push(z1);
        }
        if da != 0 {
            let mut z2 = mk(K::Z, mf);
            z2.q_target = QubitId(phold.dis_c2 as u64);
            ent.push(z2);
        }
        if (da & db) != 0 {
            ent.push(mk(K::Neg, mf));
        }
    }

    let mut out = Vec::with_capacity(n + placed_list.len() * 6);
    for (i, o) in ops.into_iter().enumerate() {
        if let Some(b) = before_map.remove(&i) {
            out.extend(b);
        }
        if let Some(r) = replace_map.remove(&i) {
            out.extend(r);
        } else {
            out.push(o);
        }
        if let Some(a) = after_map.remove(&i) {
            out.extend(a);
        }
    }

    let _ = compute_occ_and_compact(&mut out, cap, true);
    (out, saved_static, saved_proxy)
}

// ============================================================================
// Backward-Cone 1-UIP CDCL SAT Prover + Semantic CTX Holds & Uncomputation
// ============================================================================

const LIT_C0: u32 = 0;
const LIT_C1: u32 = 1;
const NONE_LIT: u32 = u32::MAX;
#[inline]
fn lit_neg(l: u32) -> u32 {
    l ^ 1
}
#[inline]
fn lit_var(l: u32) -> usize {
    (l >> 1) as usize
}
#[inline]
fn lit_pol(l: u32) -> i8 {
    if (l & 1) != 0 { -1 } else { 1 }
}

#[inline]
fn hash_u64(mut x: u64) -> u64 {
    x = x.wrapping_mul(0x9E37_79B9_7F4A_7C15);
    x ^= x >> 30;
    x = x.wrapping_mul(0xBF58_476D_1CE4_E5B9);
    x ^ (x >> 27)
}

struct CdclSat {
    n_vars: usize,
    max_vars: usize,
    max_conflicts: u32,
    conflicts: u32,
    unsat: bool,
    clauses: Vec<Vec<u32>>,
    watches: Vec<Vec<usize>>,
    vals: Vec<i8>,
    level: Vec<u32>,
    reason: Vec<usize>,
    trail: Vec<usize>,
    trail_lim: Vec<usize>,
    qhead: usize,
    seen: Vec<u32>,
    seen_tok: u32,
    activity: Vec<f64>,
    var_inc: f64,
    phase: Vec<i8>,
    heap: Vec<usize>,
    heap_pos: Vec<usize>,
    cse: HashMap<(u8, u32, u32), u32>,
}

impl CdclSat {
    fn new(max_vars: usize, max_conflicts: u32) -> Self {
        let mut s = Self {
            n_vars: 1,
            max_vars,
            max_conflicts,
            conflicts: 0,
            unsat: false,
            clauses: Vec::with_capacity(1024),
            watches: Vec::with_capacity(512),
            vals: Vec::with_capacity(512),
            level: Vec::with_capacity(512),
            reason: Vec::with_capacity(512),
            trail: Vec::with_capacity(512),
            trail_lim: Vec::with_capacity(64),
            qhead: 0,
            seen: Vec::with_capacity(512),
            seen_tok: 1,
            activity: Vec::with_capacity(512),
            var_inc: 1.0,
            phase: Vec::with_capacity(512),
            heap: Vec::with_capacity(512),
            heap_pos: Vec::with_capacity(512),
            cse: HashMap::with_capacity(512),
        };
        s.init_c0();
        s
    }
    fn init_c0(&mut self) {
        self.vals.push(-1);
        self.level.push(0);
        self.reason.push(usize::MAX);
        self.watches.push(Vec::new());
        self.watches.push(Vec::new());
        self.seen.push(0);
        self.activity.push(0.0);
        self.phase.push(-1);
        self.heap_pos.push(usize::MAX);
        self.trail.push(0);
        self.qhead = 1;
    }
    fn reset(&mut self, max_vars: usize, max_conflicts: u32) {
        self.n_vars = 1;
        self.max_vars = max_vars;
        self.max_conflicts = max_conflicts;
        self.conflicts = 0;
        self.unsat = false;
        self.clauses.clear();
        self.watches.clear();
        self.vals.clear();
        self.level.clear();
        self.reason.clear();
        self.trail.clear();
        self.trail_lim.clear();
        self.seen.clear();
        self.seen_tok = 1;
        self.activity.clear();
        self.var_inc = 1.0;
        self.phase.clear();
        self.heap.clear();
        self.heap_pos.clear();
        self.cse.clear();
        self.init_c0();
    }
    #[inline]
    fn heap_up(&mut self, mut i: usize) {
        let v = self.heap[i];
        let av = self.activity[v];
        while i > 0 {
            let p = (i - 1) >> 1;
            let pv = self.heap[p];
            if av <= self.activity[pv] {
                break;
            }
            self.heap[i] = pv;
            self.heap_pos[pv] = i;
            i = p;
        }
        self.heap[i] = v;
        self.heap_pos[v] = i;
    }
    #[inline]
    fn heap_down(&mut self, mut i: usize) {
        let n = self.heap.len();
        let v = self.heap[i];
        let av = self.activity[v];
        loop {
            let l = (i << 1) + 1;
            if l >= n {
                break;
            }
            let r = l + 1;
            let c = if r < n && self.activity[self.heap[r]] > self.activity[self.heap[l]] {
                r
            } else {
                l
            };
            let cv = self.heap[c];
            if av >= self.activity[cv] {
                break;
            }
            self.heap[i] = cv;
            self.heap_pos[cv] = i;
            i = c;
        }
        self.heap[i] = v;
        self.heap_pos[v] = i;
    }
    #[inline]
    fn heap_insert(&mut self, v: usize) {
        if self.heap_pos[v] != usize::MAX {
            return;
        }
        let i = self.heap.len();
        self.heap.push(v);
        self.heap_pos[v] = i;
        self.heap_up(i);
    }
    #[inline]
    fn heap_pop(&mut self) -> Option<usize> {
        let top = *self.heap.first()?;
        self.heap_pos[top] = usize::MAX;
        let last = self.heap.pop().unwrap();
        if !self.heap.is_empty() {
            self.heap[0] = last;
            self.heap_pos[last] = 0;
            self.heap_down(0);
        }
        Some(top)
    }
    fn new_var(&mut self) -> Option<u32> {
        if self.n_vars >= self.max_vars {
            return None;
        }
        let v = self.n_vars;
        self.n_vars += 1;
        self.vals.push(0);
        self.level.push(0);
        self.reason.push(usize::MAX);
        self.watches.push(Vec::new());
        self.watches.push(Vec::new());
        self.seen.push(0);
        self.activity.push(0.0);
        self.phase.push(-1);
        self.heap_pos.push(usize::MAX);
        self.heap_insert(v);
        Some((v as u32) << 1)
    }
    #[inline]
    fn lit_val(&self, l: u32) -> i8 {
        self.vals[lit_var(l)] * lit_pol(l)
    }
    #[inline]
    fn enqueue(&mut self, l: u32, r: usize) -> bool {
        let lv = self.lit_val(l);
        if lv != 0 {
            return lv > 0;
        }
        let v = lit_var(l);
        self.vals[v] = lit_pol(l);
        self.level[v] = self.trail_lim.len() as u32;
        self.reason[v] = r;
        self.trail.push(v);
        true
    }
    fn add_clause(&mut self, mut cl: Vec<u32>) -> bool {
        if self.unsat {
            return false;
        }
        let mut j = 0;
        for i in 0..cl.len() {
            let l = cl[i];
            let lv = self.lit_val(l);
            if lv > 0 {
                return true;
            }
            if lv < 0 {
                continue;
            }
            let mut dup = false;
            for k in 0..j {
                if cl[k] == l {
                    dup = true;
                    break;
                }
                if cl[k] == lit_neg(l) {
                    return true;
                }
            }
            if !dup {
                cl[j] = l;
                j += 1;
            }
        }
        cl.truncate(j);
        if cl.is_empty() {
            self.unsat = true;
            return false;
        }
        if cl.len() == 1 {
            if !self.enqueue(cl[0], usize::MAX) {
                self.unsat = true;
                return false;
            }
            return self.propagate().is_none();
        }
        let cid = self.clauses.len();
        self.watches[lit_neg(cl[0]) as usize].push(cid);
        self.watches[lit_neg(cl[1]) as usize].push(cid);
        self.clauses.push(cl);
        true
    }
    fn add_eq(&mut self, a: u32, b: u32) -> bool {
        if a == b {
            return true;
        }
        if a == lit_neg(b) {
            self.unsat = true;
            return false;
        }
        if a == LIT_C0 {
            return self.add_clause(vec![lit_neg(b)]);
        }
        if a == LIT_C1 {
            return self.add_clause(vec![b]);
        }
        if b == LIT_C0 {
            return self.add_clause(vec![lit_neg(a)]);
        }
        if b == LIT_C1 {
            return self.add_clause(vec![a]);
        }
        self.add_clause(vec![lit_neg(a), b]) && self.add_clause(vec![a, lit_neg(b)])
    }
    fn add_xor(&mut self, a: u32, b: u32, y: u32) -> bool {
        if a == LIT_C0 {
            return self.add_eq(y, b);
        }
        if a == LIT_C1 {
            return self.add_eq(y, lit_neg(b));
        }
        if b == LIT_C0 {
            return self.add_eq(y, a);
        }
        if b == LIT_C1 {
            return self.add_eq(y, lit_neg(a));
        }
        if a == b {
            return self.add_eq(y, LIT_C0);
        }
        if a == lit_neg(b) {
            return self.add_eq(y, LIT_C1);
        }
        self.add_clause(vec![lit_neg(a), lit_neg(b), lit_neg(y)])
            && self.add_clause(vec![lit_neg(a), b, y])
            && self.add_clause(vec![a, lit_neg(b), y])
            && self.add_clause(vec![a, b, lit_neg(y)])
    }
    fn add_and(&mut self, a: u32, b: u32, y: u32) -> bool {
        if a == LIT_C0 || b == LIT_C0 || a == lit_neg(b) {
            return self.add_eq(y, LIT_C0);
        }
        if a == LIT_C1 {
            return self.add_eq(y, b);
        }
        if b == LIT_C1 || a == b {
            return self.add_eq(y, a);
        }
        self.add_clause(vec![lit_neg(y), a])
            && self.add_clause(vec![lit_neg(y), b])
            && self.add_clause(vec![y, lit_neg(a), lit_neg(b)])
    }
    fn mk_and(&mut self, mut a: u32, mut b: u32) -> Option<u32> {
        if a == LIT_C0 || b == LIT_C0 || a == lit_neg(b) {
            return Some(LIT_C0);
        }
        if a == LIT_C1 {
            return Some(b);
        }
        if b == LIT_C1 || a == b {
            return Some(a);
        }
        if a > b {
            std::mem::swap(&mut a, &mut b);
        }
        if let Some(&y) = self.cse.get(&(0, a, b)) {
            return Some(y);
        }
        let y = self.new_var()?;
        if !self.add_and(a, b, y) {
            return Some(y);
        }
        self.cse.insert((0, a, b), y);
        Some(y)
    }
    fn mk_xor(&mut self, mut a: u32, mut b: u32) -> Option<u32> {
        if a == LIT_C0 {
            return Some(b);
        }
        if a == LIT_C1 {
            return Some(lit_neg(b));
        }
        if b == LIT_C0 {
            return Some(a);
        }
        if b == LIT_C1 {
            return Some(lit_neg(a));
        }
        if a == b {
            return Some(LIT_C0);
        }
        if a == lit_neg(b) {
            return Some(LIT_C1);
        }
        let flip = (a ^ b) & 1;
        a &= !1;
        b &= !1;
        if a > b {
            std::mem::swap(&mut a, &mut b);
        }
        if let Some(&y) = self.cse.get(&(1, a, b)) {
            return Some(y ^ flip);
        }
        let y = self.new_var()?;
        if !self.add_xor(a, b, y) {
            return Some(y ^ flip);
        }
        self.cse.insert((1, a, b), y);
        Some(y ^ flip)
    }
    fn propagate(&mut self) -> Option<usize> {
        while self.qhead < self.trail.len() {
            let v = self.trail[self.qhead];
            self.qhead += 1;
            let true_lit = ((v as u32) << 1) | u32::from(self.vals[v] < 0);
            let mut ws = std::mem::take(&mut self.watches[true_lit as usize]);
            let (mut i, mut confl) = (0, None);
            while i < ws.len() {
                let cid = ws[i];
                let cl = &mut self.clauses[cid];
                let fl = lit_neg(true_lit);
                if cl[0] == fl {
                    cl.swap(0, 1);
                }
                let first = cl[0];
                if self.vals[lit_var(first)] * lit_pol(first) > 0 {
                    i += 1;
                    continue;
                }
                let mut found = false;
                for k in 2..cl.len() {
                    let lk = cl[k];
                    if self.vals[lit_var(lk)] * lit_pol(lk) >= 0 {
                        cl.swap(1, k);
                        self.watches[lit_neg(cl[1]) as usize].push(cid);
                        ws.swap_remove(i);
                        found = true;
                        break;
                    }
                }
                if found {
                    continue;
                }
                if self.vals[lit_var(first)] * lit_pol(first) < 0 {
                    confl = Some(cid);
                    break;
                }
                self.enqueue(first, cid);
                i += 1;
            }
            if !self.watches[true_lit as usize].is_empty() {
                let extra = std::mem::take(&mut self.watches[true_lit as usize]);
                ws.extend(extra);
            }
            self.watches[true_lit as usize] = ws;
            if confl.is_some() {
                self.qhead = self.trail.len();
                return confl;
            }
        }
        None
    }
    fn bump(&mut self, v: usize) {
        self.activity[v] += self.var_inc;
        if self.activity[v] > 1e100 {
            for a in &mut self.activity {
                *a *= 1e-100;
            }
            self.var_inc *= 1e-100;
        }
        let hp = self.heap_pos[v];
        if hp != usize::MAX {
            self.heap_up(hp);
        }
    }
    fn backtrack(&mut self, lvl: u32) {
        let lim = self.trail_lim[lvl as usize];
        while self.trail.len() > lim {
            let v = self.trail.pop().unwrap();
            self.phase[v] = self.vals[v];
            self.vals[v] = 0;
            self.reason[v] = usize::MAX;
            self.heap_insert(v);
        }
        self.trail_lim.truncate(lvl as usize);
        self.qhead = self.trail.len();
    }
    fn analyze(&mut self, mut confl: usize) -> (Vec<u32>, u32) {
        self.seen_tok = self.seen_tok.wrapping_add(1);
        if self.seen_tok == 0 {
            self.seen.fill(0);
            self.seen_tok = 1;
        }
        let (tok, dl) = (self.seen_tok, self.trail_lim.len() as u32);
        let mut learnt = vec![0u32];
        let (mut path_c, mut idx, mut p) = (0u32, self.trail.len(), NONE_LIT);
        loop {
            let start = if p == NONE_LIT { 0 } else { 1 };
            let cl_len = self.clauses[confl].len();
            for k in start..cl_len {
                let q = self.clauses[confl][k];
                let v = lit_var(q);
                if self.seen[v] != tok && self.level[v] > 0 {
                    self.seen[v] = tok;
                    self.bump(v);
                    if self.level[v] >= dl {
                        path_c += 1;
                    } else {
                        learnt.push(q);
                    }
                }
            }
            loop {
                idx -= 1;
                let v = self.trail[idx];
                if self.seen[v] == tok {
                    p = ((v as u32) << 1) | u32::from(self.vals[v] < 0);
                    break;
                }
            }
            confl = self.reason[lit_var(p)];
            self.seen[lit_var(p)] = 0;
            path_c -= 1;
            if path_c == 0 {
                break;
            }
        }
        learnt[0] = lit_neg(p);
        let mut bt = 0u32;
        if learnt.len() > 1 {
            let mut best = 1;
            for i in 2..learnt.len() {
                if self.level[lit_var(learnt[i])] > self.level[lit_var(learnt[best])] {
                    best = i;
                }
            }
            learnt.swap(1, best);
            bt = self.level[lit_var(learnt[1])];
        }
        self.var_inc *= 1.05;
        (learnt, bt)
    }
    fn solve(&mut self) -> i32 {
        if self.unsat {
            return 1;
        }
        loop {
            if let Some(confl) = self.propagate() {
                self.conflicts += 1;
                if self.trail_lim.is_empty() {
                    return 1;
                }
                if self.conflicts > self.max_conflicts {
                    return -1;
                }
                let (learnt, bt) = self.analyze(confl);
                self.backtrack(bt);
                if learnt.len() == 1 {
                    if !self.enqueue(learnt[0], usize::MAX) {
                        return 1;
                    }
                } else {
                    let cid = self.clauses.len();
                    let l0 = learnt[0];
                    self.watches[lit_neg(l0) as usize].push(cid);
                    self.watches[lit_neg(learnt[1]) as usize].push(cid);
                    self.clauses.push(learnt);
                    self.enqueue(l0, cid);
                }
            } else {
                let mut best_v = 0usize;
                while let Some(v) = self.heap_pop() {
                    if self.vals[v] == 0 {
                        best_v = v;
                        break;
                    }
                }
                if best_v == 0 {
                    return 0;
                }
                self.trail_lim.push(self.trail.len());
                self.enqueue(
                    ((best_v as u32) << 1) | u32::from(self.phase[best_v] < 0),
                    usize::MAX,
                );
            }
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum QKind {
    Affine,
    UncompAff,
    LoanHold,
    ProdHold,
    TargetLoan,
}

struct ConeCtx {
    sat: CdclSat,
    q_lit: Vec<u32>,
    b_lit: Vec<u32>,
    dirty_q: Vec<usize>,
    dirty_b: Vec<usize>,
}

impl ConeCtx {
    fn new(nq: usize, nb: usize) -> Self {
        Self {
            sat: CdclSat::new(8192, 500),
            q_lit: vec![NONE_LIT; nq],
            b_lit: vec![NONE_LIT; nb],
            dirty_q: Vec::with_capacity(256),
            dirty_b: Vec::with_capacity(128),
        }
    }
    fn reset(&mut self, max_vars: usize, max_conflicts: u32) {
        self.sat.reset(max_vars, max_conflicts);
        for &q in &self.dirty_q {
            self.q_lit[q] = NONE_LIT;
        }
        for &b in &self.dirty_b {
            self.b_lit[b] = NONE_LIT;
        }
        self.dirty_q.clear();
        self.dirty_b.clear();
    }
    #[inline]
    fn set_q(&mut self, q: usize, l: u32) {
        if self.q_lit[q] == NONE_LIT && l != NONE_LIT {
            self.dirty_q.push(q);
        }
        self.q_lit[q] = l;
    }
    #[inline]
    fn set_b(&mut self, b: usize, l: u32) {
        if self.b_lit[b] == NONE_LIT && l != NONE_LIT {
            self.dirty_b.push(b);
        }
        self.b_lit[b] = l;
    }
    fn get_q(&mut self, q: usize) -> Option<u32> {
        if self.q_lit[q] == NONE_LIT {
            let l = self.sat.new_var()?;
            self.set_q(q, l);
        }
        Some(self.q_lit[q])
    }
    fn get_b(&mut self, b: usize) -> Option<u32> {
        if self.b_lit[b] == NONE_LIT {
            let l = self.sat.new_var()?;
            self.set_b(b, l);
        }
        Some(self.b_lit[b])
    }
}

#[allow(clippy::too_many_arguments)]
fn prove_cone(
    ctx: &mut ConeCtx,
    ops: &[Op],
    q_in: &[bool],
    b_in: &[bool],
    match_push: &[usize],
    kind: QKind,
    site: usize,
    c1: usize,
    c2: usize,
    t: usize,
    c0: u8,
    aw: &[usize],
    loan_pos: usize,
    loan_q: usize,
    prod_q2: usize,
    max_gates: usize,
    max_conflicts: u32,
    max_back: usize,
) -> i32 {
    ctx.reset((max_gates * 4 + 256).min(16384), max_conflicts);
    let (mut act_q, mut act_b, mut need_cond_end, mut loan_lit) = (0usize, 0usize, site, NONE_LIT);
    macro_rules! mkq {
        ($q:expr) => {{
            let h = ctx.q_lit[$q] != NONE_LIT;
            match ctx.get_q($q) {
                Some(l) => {
                    if !h {
                        act_q += 1;
                    }
                    l
                }
                None => return -3,
            }
        }};
    }
    macro_rules! mkb {
        ($b:expr) => {{
            let h = ctx.b_lit[$b] != NONE_LIT;
            match ctx.get_b($b) {
                Some(l) => {
                    if !h {
                        act_b += 1;
                    }
                    l
                }
                None => return -3,
            }
        }};
    }

    if ops[site].c_condition != NO_BIT && matches!(kind, QKind::Affine | QKind::UncompAff) {
        let lb = mkb!(ops[site].c_condition.0 as usize);
        if !ctx.sat.add_eq(lb, LIT_C1) {
            return 1;
        }
    }
    match kind {
        QKind::Affine => {
            let (l1, l2) = (mkq!(c1), mkq!(c2));
            let Some(lp) = ctx.sat.mk_and(l1, l2) else {
                return -3;
            };
            let mut acc = if c0 != 0 { LIT_C1 } else { LIT_C0 };
            for &w in aw {
                let lw = mkq!(w);
                let Some(nx) = ctx.sat.mk_xor(acc, lw) else {
                    return -3;
                };
                acc = nx;
            }
            if !ctx.sat.add_eq(lp, lit_neg(acc)) {
                return 1;
            }
        }
        QKind::LoanHold | QKind::ProdHold | QKind::TargetLoan => {
            let (l1, l2) = (mkq!(c1), mkq!(c2));
            let Some(lp) = ctx.sat.mk_and(l1, l2) else {
                return -3;
            };
            let Some(ll) = ctx.sat.new_var() else {
                return -3;
            };
            loan_lit = ll;
            let mut acc = if c0 != 0 { lit_neg(ll) } else { ll };
            for &w in aw {
                let lw = mkq!(w);
                let Some(nx) = ctx.sat.mk_xor(acc, lw) else {
                    return -3;
                };
                acc = nx;
            }
            if !ctx.sat.add_eq(lp, lit_neg(acc)) {
                return 1;
            }
            need_cond_end = loan_pos;
        }
        QKind::UncompAff => {
            let (l1, l2, lt) = (mkq!(c1), mkq!(c2), mkq!(t));
            let Some(lp) = ctx.sat.mk_and(l1, l2) else {
                return -3;
            };
            let Some(lt_aft) = ctx.sat.mk_xor(lt, lp) else {
                return -3;
            };
            let mut acc = if c0 != 0 { LIT_C1 } else { LIT_C0 };
            for &w in aw {
                let lw = mkq!(w);
                let Some(nx) = ctx.sat.mk_xor(acc, lw) else {
                    return -3;
                };
                acc = nx;
            }
            if !ctx.sat.add_eq(lt_aft, lit_neg(acc)) {
                return 1;
            }
        }
    }

    let is_hold = matches!(kind, QKind::LoanHold | QKind::ProdHold | QKind::TargetLoan);
    let lo = site.saturating_sub(max_back);
    let (mut gates_added, mut cap_hit, mut loan_attached, mut need_cond_depth, mut j) =
        (0usize, false, !is_hold, 0usize, site);
    while j > lo && gates_added < max_gates && !cap_hit {
        if act_q == 0 && act_b == 0 && loan_attached && j <= need_cond_end {
            break;
        }
        j -= 1;
        let o = &ops[j];
        if o.kind == K::PopCondition {
            let p = match_push[j];
            if p != usize::MAX && p >= lo {
                let mut touched = !loan_attached && loan_pos >= p && loan_pos <= j;
                if !touched {
                    for k in (p + 1)..j {
                        let ok = &ops[k];
                        match ok.kind {
                            K::X | K::CX | K::CCX | K::R | K::Hmr => {
                                if ok.q_target != NO_QUBIT
                                    && ctx.q_lit[ok.q_target.0 as usize] != NONE_LIT
                                {
                                    touched = true;
                                    break;
                                }
                                if ok.kind == K::Hmr
                                    && ok.c_target != NO_BIT
                                    && ctx.b_lit[ok.c_target.0 as usize] != NONE_LIT
                                {
                                    touched = true;
                                    break;
                                }
                            }
                            K::Swap => {
                                if ctx.q_lit[ok.q_control1.0 as usize] != NONE_LIT
                                    || ctx.q_lit[ok.q_target.0 as usize] != NONE_LIT
                                {
                                    touched = true;
                                    break;
                                }
                            }
                            K::BitStore0 | K::BitStore1 | K::BitInvert => {
                                if ok.c_target != NO_BIT
                                    && ctx.b_lit[ok.c_target.0 as usize] != NONE_LIT
                                {
                                    touched = true;
                                    break;
                                }
                            }
                            _ => {}
                        }
                    }
                }
                if !touched {
                    j = p;
                    continue;
                }
            }
            need_cond_depth += 1;
            continue;
        }
        if o.kind == K::PushCondition {
            if need_cond_depth > 0 {
                need_cond_depth -= 1;
            } else if j < site && o.c_condition != NO_BIT && !is_hold {
                let lb = mkb!(o.c_condition.0 as usize);
                if !ctx.sat.add_eq(lb, LIT_C1) {
                    return 1;
                }
            }
            continue;
        }
        if need_cond_depth > 0 {
            match o.kind {
                K::X | K::CX | K::CCX | K::R | K::Hmr => {
                    if o.q_target != NO_QUBIT && ctx.q_lit[o.q_target.0 as usize] != NONE_LIT {
                        ctx.q_lit[o.q_target.0 as usize] = NONE_LIT;
                        act_q -= 1;
                    }
                    if o.kind == K::Hmr
                        && o.c_target != NO_BIT
                        && ctx.b_lit[o.c_target.0 as usize] != NONE_LIT
                    {
                        ctx.b_lit[o.c_target.0 as usize] = NONE_LIT;
                        act_b -= 1;
                    }
                }
                K::Swap => {
                    let (a, b) = (o.q_control1.0 as usize, o.q_target.0 as usize);
                    if ctx.q_lit[a] != NONE_LIT {
                        ctx.q_lit[a] = NONE_LIT;
                        act_q -= 1;
                    }
                    if ctx.q_lit[b] != NONE_LIT {
                        ctx.q_lit[b] = NONE_LIT;
                        act_q -= 1;
                    }
                }
                K::BitStore0 | K::BitStore1 | K::BitInvert => {
                    if o.c_target != NO_BIT && ctx.b_lit[o.c_target.0 as usize] != NONE_LIT {
                        ctx.b_lit[o.c_target.0 as usize] = NONE_LIT;
                        act_b -= 1;
                    }
                }
                _ => {}
            }
        } else {
            let cond_b = o.c_condition;
            match o.kind {
                K::X => {
                    let wt = o.q_target.0 as usize;
                    let lt = ctx.q_lit[wt];
                    if lt != NONE_LIT {
                        if cond_b == NO_BIT {
                            ctx.q_lit[wt] = lit_neg(lt);
                        } else {
                            let Some(pre) = ctx.sat.new_var() else {
                                cap_hit = true;
                                break;
                            };
                            let lc = mkb!(cond_b.0 as usize);
                            if !ctx.sat.add_xor(pre, lc, lt) {
                                return 1;
                            }
                            ctx.q_lit[wt] = pre;
                        }
                        gates_added += 1;
                    }
                }
                K::CX => {
                    let (wc, wt) = (o.q_control1.0 as usize, o.q_target.0 as usize);
                    let lt = ctx.q_lit[wt];
                    if lt != NONE_LIT && wc != wt {
                        let Some(pre) = ctx.sat.new_var() else {
                            cap_hit = true;
                            break;
                        };
                        let lc = mkq!(wc);
                        let delta = if cond_b == NO_BIT {
                            lc
                        } else {
                            let lb = mkb!(cond_b.0 as usize);
                            match ctx.sat.mk_and(lb, lc) {
                                Some(v) => v,
                                None => {
                                    cap_hit = true;
                                    break;
                                }
                            }
                        };
                        if !ctx.sat.add_xor(pre, delta, lt) {
                            return 1;
                        }
                        ctx.q_lit[wt] = pre;
                        gates_added += 1;
                    }
                }
                K::CCX => {
                    let (w1, w2, wt) = (
                        o.q_control1.0 as usize,
                        o.q_control2.0 as usize,
                        o.q_target.0 as usize,
                    );
                    let lt = ctx.q_lit[wt];
                    if lt != NONE_LIT && w1 != wt && w2 != wt {
                        let Some(pre) = ctx.sat.new_var() else {
                            cap_hit = true;
                            break;
                        };
                        let (l1, l2) = (mkq!(w1), mkq!(w2));
                        let Some(p12) = ctx.sat.mk_and(l1, l2) else {
                            cap_hit = true;
                            break;
                        };
                        let delta = if cond_b == NO_BIT {
                            p12
                        } else {
                            let lb = mkb!(cond_b.0 as usize);
                            match ctx.sat.mk_and(lb, p12) {
                                Some(v) => v,
                                None => {
                                    cap_hit = true;
                                    break;
                                }
                            }
                        };
                        if !ctx.sat.add_xor(pre, delta, lt) {
                            return 1;
                        }
                        ctx.q_lit[wt] = pre;
                        gates_added += 1;
                    }
                }
                K::Swap => {
                    let (wa, wb) = (o.q_control1.0 as usize, o.q_target.0 as usize);
                    if wa != wb && (ctx.q_lit[wa] != NONE_LIT || ctx.q_lit[wb] != NONE_LIT) {
                        if cond_b == NO_BIT {
                            let (ta, tb) = (ctx.q_lit[wa], ctx.q_lit[wb]);
                            ctx.set_q(wa, tb);
                            ctx.set_q(wb, ta);
                        } else {
                            if ctx.q_lit[wa] != NONE_LIT {
                                ctx.q_lit[wa] = NONE_LIT;
                                act_q -= 1;
                            }
                            if ctx.q_lit[wb] != NONE_LIT {
                                ctx.q_lit[wb] = NONE_LIT;
                                act_q -= 1;
                            }
                        }
                        gates_added += 1;
                    }
                }
                K::R | K::Hmr => {
                    let wt = o.q_target.0 as usize;
                    let lt = ctx.q_lit[wt];
                    if lt != NONE_LIT {
                        if cond_b == NO_BIT && !ctx.sat.add_eq(lt, LIT_C0) {
                            return 1;
                        }
                        ctx.q_lit[wt] = NONE_LIT;
                        act_q -= 1;
                        gates_added += 1;
                    }
                    if o.kind == K::Hmr && o.c_target != NO_BIT {
                        let wb = o.c_target.0 as usize;
                        if ctx.b_lit[wb] != NONE_LIT {
                            ctx.b_lit[wb] = NONE_LIT;
                            act_b -= 1;
                        }
                    }
                }
                K::BitStore0 | K::BitStore1 | K::BitInvert => {
                    if o.c_target != NO_BIT {
                        let wb = o.c_target.0 as usize;
                        let lb = ctx.b_lit[wb];
                        if lb != NONE_LIT {
                            if cond_b == NO_BIT {
                                match o.kind {
                                    K::BitStore0 => {
                                        if !ctx.sat.add_eq(lb, LIT_C0) {
                                            return 1;
                                        }
                                        ctx.b_lit[wb] = NONE_LIT;
                                        act_b -= 1;
                                    }
                                    K::BitStore1 => {
                                        if !ctx.sat.add_eq(lb, LIT_C1) {
                                            return 1;
                                        }
                                        ctx.b_lit[wb] = NONE_LIT;
                                        act_b -= 1;
                                    }
                                    K::BitInvert => {
                                        ctx.b_lit[wb] = lit_neg(lb);
                                    }
                                    _ => {}
                                }
                            } else {
                                let lc = mkb!(cond_b.0 as usize);
                                let Some(pre) = ctx.sat.new_var() else {
                                    cap_hit = true;
                                    break;
                                };
                                match o.kind {
                                    K::BitInvert => {
                                        if !ctx.sat.add_xor(pre, lc, lb) {
                                            return 1;
                                        }
                                    }
                                    K::BitStore0 => {
                                        let Some(p) = ctx.sat.mk_and(pre, lit_neg(lc)) else {
                                            cap_hit = true;
                                            break;
                                        };
                                        if !ctx.sat.add_eq(lb, p) {
                                            return 1;
                                        }
                                    }
                                    K::BitStore1 => {
                                        let Some(p) = ctx.sat.mk_and(lit_neg(pre), lit_neg(lc))
                                        else {
                                            cap_hit = true;
                                            break;
                                        };
                                        if !ctx.sat.add_eq(lb, lit_neg(p)) {
                                            return 1;
                                        }
                                    }
                                    _ => {}
                                }
                                ctx.b_lit[wb] = pre;
                            }
                            gates_added += 1;
                        }
                    }
                }
                _ => {}
            }
        }
        if !loan_attached && j == loan_pos {
            if matches!(kind, QKind::LoanHold | QKind::TargetLoan) {
                let cur_w = ctx.q_lit[loan_q];
                if cur_w == NONE_LIT {
                    ctx.set_q(loan_q, loan_lit);
                    act_q += 1;
                } else if !ctx.sat.add_eq(cur_w, loan_lit) {
                    return 1;
                }
            } else {
                let (la1, lb1) = (mkq!(loan_q), mkq!(prod_q2));
                let Some(lp1) = ctx.sat.mk_and(la1, lb1) else {
                    cap_hit = true;
                    break;
                };
                if !ctx.sat.add_eq(loan_lit, lp1) {
                    return 1;
                }
            }
            loan_attached = true;
        }
    }
    if !loan_attached {
        return -4;
    }
    if lo == 0 && gates_added < max_gates && !cap_hit {
        for &q in &ctx.dirty_q {
            if !q_in[q] && ctx.q_lit[q] != NONE_LIT && !ctx.sat.add_eq(ctx.q_lit[q], LIT_C0) {
                return 1;
            }
        }
        for &b in &ctx.dirty_b {
            if !b_in[b] && ctx.b_lit[b] != NONE_LIT && !ctx.sat.add_eq(ctx.b_lit[b], LIT_C0) {
                return 1;
            }
        }
    }
    let sr = ctx.sat.solve();
    if sr == 1 {
        return 1;
    }
    if sr < 0 {
        return -1;
    }
    if cap_hit {
        return -3;
    }
    if gates_added >= max_gates {
        return -2;
    }
    0
}

#[derive(Clone, Copy)]
struct U1024([u64; 16]);

impl U1024 {
    fn zero() -> Self {
        Self([0; 16])
    }
    fn ones() -> Self {
        Self([u64::MAX; 16])
    }
    #[inline]
    fn and(&self, b: &Self) -> Self {
        let mut r = [0; 16];
        for k in 0..16 {
            r[k] = self.0[k] & b.0[k];
        }
        Self(r)
    }
    #[inline]
    fn xor(&self, b: &Self) -> Self {
        let mut r = [0; 16];
        for k in 0..16 {
            r[k] = self.0[k] ^ b.0[k];
        }
        Self(r)
    }
    #[inline]
    fn not(&self) -> Self {
        let mut r = [0; 16];
        for k in 0..16 {
            r[k] = !self.0[k];
        }
        Self(r)
    }
    #[inline]
    fn is_zero(&self) -> bool {
        self.0 == [0; 16]
    }
    #[inline]
    fn is_ones(&self) -> bool {
        self.0 == [u64::MAX; 16]
    }
    #[inline]
    fn eq(&self, b: &Self) -> bool {
        self.0 == b.0
    }
    #[inline]
    fn popcnt(&self) -> u32 {
        let mut s = 0;
        for k in 0..16 {
            s += self.0[k].count_ones();
        }
        s
    }
    #[inline]
    fn hash4(&self) -> u64 {
        let h = hash_u64(self.0[0] ^ hash_u64(self.0[1] ^ hash_u64(self.0[2] ^ self.0[3])));
        if h == 0 { 1 } else { h }
    }
}

fn sm64(s: &mut u64) -> u64 {
    *s = s.wrapping_add(0x9E37_79B9_7F4A_7C15);
    let mut z = *s;
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^ (z >> 31)
}

fn make_adv(idx: usize, rng: &mut u64) -> U1024 {
    let mut w = [0u64; 16];
    let mut adv = 1u64 << 1;
    if (idx & 1) != 0 {
        adv |= 1u64 << 2;
    } else {
        adv |= 1u64 << 3;
    }
    if ((idx >> 1) & 1) != 0 {
        adv |= 1u64 << 4;
    }
    if (idx % 256) == 0 {
        adv |= 1u64 << 5;
    }
    if (idx % 256) == 255 {
        adv |= 1u64 << 6;
    }
    for b in 7..24 {
        if (sm64(rng) & 31) != 0 {
            adv |= 1u64 << b;
        }
    }
    for b in 24..40 {
        if (sm64(rng) & 15) != 0 {
            adv |= 1u64 << b;
        }
    }
    for b in 40..52 {
        if (sm64(rng) & 7) != 0 {
            adv |= 1u64 << b;
        }
    }
    for b in 52..64 {
        if (sm64(rng) & 15) == 0 {
            adv |= 1u64 << b;
        }
    }
    w[0] = adv;
    let mut d64 = 0u64;
    for b in 0..64 {
        if (sm64(rng) & 63) != 0 {
            d64 |= 1u64 << b;
        }
    }
    w[1] = d64;
    let mut d128 = 0u64;
    for b in 0..64 {
        if (sm64(rng) & 127) != 0 {
            d128 |= 1u64 << b;
        }
    }
    w[2] = d128;
    w[3] = sm64(rng) | sm64(rng);
    w[4] = sm64(rng) & sm64(rng);
    for k in 5..16 {
        w[k] = sm64(rng);
    }
    U1024(w)
}

struct WideAffineBasis {
    k0: usize,
    k1: usize,
    k2: usize,
    e0: u64,
    e1: u64,
    e2: u64,
    n_cand: usize,
    nb: usize,
    b0: [u64; 128],
    b1: [u64; 128],
    b2: [u64; 128],
    comb_lo: [u64; 128],
    comb_hi: [u64; 128],
    piv: [usize; 128],
}

impl WideAffineBasis {
    fn build(eff: &U1024, qs: &[U1024], cand_q: &[usize]) -> Option<Self> {
        let eff_bits = eff.popcnt();
        if eff_bits < 128 {
            return None;
        }
        let n_cand = cand_q.len().min(126).min((eff_bits - 64) as usize);
        if n_cand == 0 {
            return None;
        }
        let mut ks = [16usize; 3];
        let mut found = 0;
        for k in 5..16 {
            if eff.0[k] != 0 {
                ks[found] = k;
                found += 1;
                if found == 3 {
                    break;
                }
            }
        }
        if ks[0] >= 16 {
            return None;
        }
        let (k0, k1, k2) = (ks[0], ks[1], ks[2]);
        let (e0, e1, e2) = (
            eff.0[k0],
            if k1 < 16 { eff.0[k1] } else { 0 },
            if k2 < 16 { eff.0[k2] } else { 0 },
        );
        let (mut b0, mut b1, mut b2) = ([0u64; 128], [0u64; 128], [0u64; 128]);
        let (mut clo, mut chi, mut piv) = ([0u64; 128], [0u64; 128], [0usize; 128]);
        b0[0] = e0;
        b1[0] = e1;
        b2[0] = e2;
        clo[0] = 1;
        piv[0] = if e0 != 0 {
            e0.trailing_zeros() as usize
        } else if e1 != 0 {
            64 + e1.trailing_zeros() as usize
        } else {
            128 + e2.trailing_zeros() as usize
        };
        let mut nb = 1usize;
        for i in 0..n_cand {
            let mut v0 = qs[cand_q[i]].0[k0] & e0;
            let mut v1 = if k1 < 16 {
                qs[cand_q[i]].0[k1] & e1
            } else {
                0
            };
            let mut v2 = if k2 < 16 {
                qs[cand_q[i]].0[k2] & e2
            } else {
                0
            };
            let bit_pos = i + 1;
            let (mut ml, mut mh) = if bit_pos < 64 {
                (1u64 << bit_pos, 0)
            } else {
                (0, 1u64 << (bit_pos - 64))
            };
            for j in 0..nb {
                let pb = piv[j];
                let bit = if pb < 64 {
                    (v0 >> pb) & 1
                } else if pb < 128 {
                    (v1 >> (pb - 64)) & 1
                } else {
                    (v2 >> (pb - 128)) & 1
                };
                if bit != 0 {
                    v0 ^= b0[j];
                    v1 ^= b1[j];
                    v2 ^= b2[j];
                    ml ^= clo[j];
                    mh ^= chi[j];
                }
            }
            let pb = if v0 != 0 {
                Some(v0.trailing_zeros() as usize)
            } else if v1 != 0 {
                Some(64 + v1.trailing_zeros() as usize)
            } else if v2 != 0 {
                Some(128 + v2.trailing_zeros() as usize)
            } else {
                None
            };
            if let Some(pb) = pb {
                b0[nb] = v0;
                b1[nb] = v1;
                b2[nb] = v2;
                clo[nb] = ml;
                chi[nb] = mh;
                piv[nb] = pb;
                nb += 1;
            }
        }
        Some(Self {
            k0,
            k1,
            k2,
            e0,
            e1,
            e2,
            n_cand,
            nb,
            b0,
            b1,
            b2,
            comb_lo: clo,
            comb_hi: chi,
            piv,
        })
    }
    fn query(
        &self,
        target: &U1024,
        eff: &U1024,
        qs: &[U1024],
        cand_q: &[usize],
    ) -> Option<(u8, Vec<usize>)> {
        let mut r0 = target.0[self.k0] & self.e0;
        let mut r1 = if self.k1 < 16 {
            target.0[self.k1] & self.e1
        } else {
            0
        };
        let mut r2 = if self.k2 < 16 {
            target.0[self.k2] & self.e2
        } else {
            0
        };
        let (mut ul, mut uh) = (0u64, 0u64);
        for j in 0..self.nb {
            let pb = self.piv[j];
            let bit = if pb < 64 {
                (r0 >> pb) & 1
            } else if pb < 128 {
                (r1 >> (pb - 64)) & 1
            } else {
                (r2 >> (pb - 128)) & 1
            };
            if bit != 0 {
                r0 ^= self.b0[j];
                r1 ^= self.b1[j];
                r2 ^= self.b2[j];
                ul ^= self.comb_lo[j];
                uh ^= self.comb_hi[j];
            }
        }
        if r0 != 0 || r1 != 0 || r2 != 0 {
            return None;
        }
        let c0 = (ul & 1) as u8;
        let nw = ((ul >> 1).count_ones() + uh.count_ones()) as usize;
        if nw == 0 || nw > 8 {
            return None;
        }
        let mut acc = if c0 != 0 { eff.0 } else { [0u64; 16] };
        let mut out_w = Vec::with_capacity(nw);
        for i in 0..self.n_cand {
            let bp = i + 1;
            let on = if bp < 64 {
                ((ul >> bp) & 1) != 0
            } else {
                ((uh >> (bp - 64)) & 1) != 0
            };
            if on {
                out_w.push(cand_q[i]);
                for k in 0..16 {
                    acc[k] ^= qs[cand_q[i]].0[k] & eff.0[k];
                }
            }
        }
        for k in 0..16 {
            if (acc[k] ^ (target.0[k] & eff.0[k])) != 0 {
                return None;
            }
        }
        Some((c0, out_w))
    }
}

fn pass_cdcl_ctx_and_uncomp(mut ops: Vec<Op>, cap: usize) -> (Vec<Op>, usize, f64) {
    let t0 = Instant::now();
    let n = ops.len();
    let (mut occ, peak0) = compute_occ_and_compact(&mut ops, cap, false);
    let (nq, nb, q_in, b_in) = find_abi(&ops);

    const BLK: usize = 256;
    let n_blks = n.div_ceil(BLK);
    let mut blk_max = vec![0i32; n_blks];
    for (bi, bm) in blk_max.iter_mut().enumerate() {
        let lo = bi * BLK;
        let hi = (lo + BLK).min(n);
        *bm = *occ[lo..hi].iter().max().unwrap_or(&0);
    }
    let occ_fits = |s: usize, e: usize, occ: &[i32], blk_max: &[i32]| -> bool {
        let (bs, be) = (s / BLK, e / BLK);
        if bs == be {
            return occ[s..=e].iter().all(|&v| (v as usize) < cap);
        }
        if !occ[s..((bs + 1) * BLK)].iter().all(|&v| (v as usize) < cap) {
            return false;
        }
        if !blk_max[(bs + 1)..be].iter().all(|&v| (v as usize) < cap) {
            return false;
        }
        occ[(be * BLK)..=e].iter().all(|&v| (v as usize) < cap)
    };

    let mut match_push = vec![usize::MAX; n];
    let mut pstk = Vec::new();
    for (i, o) in ops.iter().enumerate() {
        if o.kind == K::PushCondition {
            pstk.push(i);
        } else if o.kind == K::PopCondition {
            if let Some(p) = pstk.pop() {
                match_push[i] = p;
            }
        }
    }

    let mut next_d0_push = vec![n; n];
    {
        let mut d = 0usize;
        let mut d_aft = vec![0usize; n];
        for (i, o) in ops.iter().enumerate() {
            if o.kind == K::PushCondition {
                d += 1;
            } else if o.kind == K::PopCondition {
                d = d.saturating_sub(1);
            }
            d_aft[i] = d;
        }
        let mut cur = n;
        for i in (0..n).rev() {
            if d_aft[i] == 0 {
                cur = i;
            }
            next_d0_push[i] = cur;
        }
    }

    let (mut qs, mut bs) = (vec![U1024::zero(); nq], vec![U1024::zero(); nb]);
    let mut rng = 0xFEED_FACE_CAFE_BEEFu64;
    let mut qi = 0;
    for q in 0..nq {
        if q_in[q] {
            qs[q] = make_adv(qi, &mut rng);
            qi += 1;
        }
    }
    let mut bi = 0;
    for b in 0..nb {
        if b_in[b] {
            bs[b] = make_adv(bi, &mut rng);
            bi += 1;
        }
    }

    let wmask = (1usize << 15) - 1;
    let mut wht = vec![(0u64, 0usize, 0u32); wmask + 1];
    let lmask = (1usize << 20) - 1;
    let mut lht = vec![(0u64, 0usize, 0usize, U1024::zero()); lmask + 1];
    let pmask = (1usize << 20) - 1;
    let mut pht = vec![(0u64, 0usize, 0usize, 0usize, U1024::zero()); pmask + 1];
    let mut qver = vec![0u32; nq];
    let mut occ_blocked = 0usize;

    let put_wht = |q: usize, qs: &[U1024], qver: &mut [u32], wht: &mut [(u64, usize, u32)]| {
        qver[q] += 1;
        if !qs[q].is_zero() && !qs[q].is_ones() {
            let h = qs[q].hash4();
            let sl = h as usize & wmask;
            for pr in 0..16 {
                let e = &mut wht[(sl + pr) & wmask];
                if e.0 == 0 || e.1 == q || qver[e.1] != e.2 {
                    *e = (h, q, qver[q]);
                    break;
                }
            }
        }
    };
    for q in 0..nq {
        if q_in[q] {
            put_wht(q, &qs, &mut qver, &mut wht);
        }
    }

    let find_wht = |val: &U1024,
                    excl_t: usize,
                    qs: &[U1024],
                    qver: &[u32],
                    wht: &[(u64, usize, u32)]|
     -> Option<(u8, usize)> {
        for (c0, cand) in [(0u8, *val), (1u8, val.not())] {
            let h = cand.hash4();
            let sl = h as usize & wmask;
            for pr in 0..16 {
                let e = wht[(sl + pr) & wmask];
                if e.0 == 0 {
                    break;
                }
                if e.0 == h && qver[e.1] == e.2 && e.1 != excl_t && qs[e.1].eq(&cand) {
                    return Some((c0, e.1));
                }
            }
        }
        None
    };

    let mut mru = [0u16; 128];
    let mut mru_len = 0usize;
    let mut last_non_xor_q = vec![0usize; nq];
    let (mut stk, mut cur) = (Vec::new(), U1024::ones());
    let mut push_pos: Vec<usize> = Vec::new();
    // `last_write[q]` = index of the latest op (before the current one) that wrote q.
    let mut last_write = vec![0usize; nq];
    let mut s2_dropped = 0usize;

    struct SatCand {
        site: usize,
        dis_op: usize,
        prio: u8, // 0=Affine, 1=UncompAff, 2=LoanHold, 3=ProdHold, 4=TargetLoan
        kind: QKind,
        d: usize,
        c1: usize,
        c2: usize,
        t: usize,
        c0: u8,
        aw: Vec<usize>,
        loan_pos: usize,
        loan_q: usize,
        prod_q2: usize,
    }
    let mut cands: Vec<SatCand> = Vec::with_capacity(65536);
    const MAX_HOLD_BACK: usize = 262_144;

    let wires_unmodified =
        |ops_s: &[Op], lo_idx: usize, hi_idx: usize, c1: usize, c2: usize, aw: &[usize]| -> bool {
            for ok in &ops_s[lo_idx..=hi_idx] {
                match ok.kind {
                    K::X | K::CX | K::CCX | K::Hmr | K::R => {
                        if ok.q_target != NO_QUBIT {
                            let qt = ok.q_target.0 as usize;
                            if qt == c1 || qt == c2 || aw.contains(&qt) {
                                return false;
                            }
                        }
                    }
                    K::Swap => {
                        let (a, b) = (ok.q_control1.0 as usize, ok.q_target.0 as usize);
                        if a == c1
                            || a == c2
                            || b == c1
                            || b == c2
                            || aw.contains(&a)
                            || aw.contains(&b)
                        {
                            return false;
                        }
                    }
                    _ => {}
                }
            }
            true
        };

    for (i, o) in ops.iter().enumerate() {
        let eff = if o.c_condition != NO_BIT {
            cur.and(&bs[o.c_condition.0 as usize])
        } else {
            cur
        };
        if stk.is_empty()
            && o.c_condition == NO_BIT
            && o.q_target != NO_QUBIT
            && matches!(o.kind, K::Hmr | K::R | K::CX | K::CCX)
        {
            let qt = o.q_target.0 as usize;
            if !qs[qt].is_zero() && !qs[qt].is_ones() {
                let h = qs[qt].hash4();
                let base = (h as usize & lmask) & !7;
                let (mut pick, mut oldest) = (0, usize::MAX);
                for pr in 0..8 {
                    let e = &lht[base + pr];
                    if e.0 == 0 || (e.0 == h && e.2 == qt) {
                        pick = pr;
                        break;
                    }
                    if e.1 < oldest {
                        oldest = e.1;
                        pick = pr;
                    }
                }
                lht[base + pick] = (h, i, qt, qs[qt]);
            }
        }

        match o.kind {
            K::PushCondition => {
                stk.push(cur);
                push_pos.push(i);
                cur = cur.and(&bs[o.c_condition.0 as usize]);
            }
            K::PopCondition => {
                push_pos.pop();
                if let Some(p) = stk.pop() {
                    cur = p;
                }
            }
            K::BitStore0 => {
                let b = o.c_target.0 as usize;
                bs[b] = bs[b].and(&eff.not());
            }
            K::BitStore1 => {
                let b = o.c_target.0 as usize;
                bs[b] = bs[b].xor(&eff.and(&bs[b].not()));
            }
            K::BitInvert => {
                let b = o.c_target.0 as usize;
                bs[b] = bs[b].xor(&eff);
            }
            K::X => {
                let t = o.q_target.0 as usize;
                qs[t] = qs[t].xor(&eff);
                put_wht(t, &qs, &mut qver, &mut wht);
            }
            K::CX => {
                let (c1, t) = (o.q_control1.0 as usize, o.q_target.0 as usize);
                qs[t] = qs[t].xor(&eff.and(&qs[c1]));
                put_wht(t, &qs, &mut qver, &mut wht);
            }
            K::Swap => {
                let (a, b) = (o.q_control1.0 as usize, o.q_target.0 as usize);
                let m = eff.and(&qs[a].xor(&qs[b]));
                qs[a] = qs[a].xor(&m);
                qs[b] = qs[b].xor(&m);
                put_wht(a, &qs, &mut qver, &mut wht);
                put_wht(b, &qs, &mut qver, &mut wht);
            }
            K::R => {
                let t = o.q_target.0 as usize;
                qs[t] = qs[t].and(&eff.not());
                put_wht(t, &qs, &mut qver, &mut wht);
            }
            K::Hmr => {
                let t = o.q_target.0 as usize;
                let ne = eff.not();
                qs[t] = qs[t].and(&ne);
                put_wht(t, &qs, &mut qver, &mut wht);
                if o.c_target != NO_BIT {
                    let b = o.c_target.0 as usize;
                    let mut coin = U1024::zero();
                    for k in 0..16 {
                        coin.0[k] = sm64(&mut rng);
                    }
                    bs[b] = bs[b].and(&ne).xor(&eff.and(&coin));
                }
            }
            K::CCX => {
                let (c1, c2, t) = (
                    o.q_control1.0 as usize,
                    o.q_control2.0 as usize,
                    o.q_target.0 as usize,
                );
                let p = qs[c1].and(&qs[c2]);
                let ep = eff.and(&p);
                let t_aft = qs[t].xor(&ep);
                let et_aft = eff.and(&t_aft);
                let d = stk.len() + usize::from(o.c_condition != NO_BIT);

                if c1 != t && c2 != t && c1 != c2 {
                    let mut rlist_built = false;
                    let mut rlist: Vec<usize> = Vec::new();
                    let mut abasis: Option<WideAffineBasis> = None;
                    let ensure_basis = |rlist_built: &mut bool,
                                        rlist: &mut Vec<usize>,
                                        abasis: &mut Option<WideAffineBasis>,
                                        mru: &[u16; 128],
                                        mru_len: usize| {
                        if !*rlist_built {
                            *rlist_built = true;
                            rlist.reserve(126);
                            if !qs[c1].is_zero() && !qs[c1].is_ones() {
                                rlist.push(c1);
                            }
                            if !qs[c2].is_zero() && !qs[c2].is_ones() {
                                rlist.push(c2);
                            }
                            for ri in 0..mru_len {
                                if rlist.len() >= 126 {
                                    break;
                                }
                                let rq = mru[ri] as usize;
                                if rq != t
                                    && rq != c1
                                    && rq != c2
                                    && !qs[rq].is_zero()
                                    && !qs[rq].is_ones()
                                {
                                    rlist.push(rq);
                                }
                            }
                            if !rlist.is_empty() {
                                *abasis = WideAffineBasis::build(&eff, &qs, rlist);
                            }
                        }
                    };

                    // (1) Affine
                    let mut cand_aff: Option<(u8, Vec<usize>)> = None;
                    if ep.is_zero() || ep.eq(&eff) {
                        if eff.popcnt() >= 192 {
                            cand_aff = Some((u8::from(ep.eq(&eff) && !ep.is_zero()), Vec::new()));
                        }
                    } else if let Some((c0, w)) = find_wht(&p, t, &qs, &qver, &wht) {
                        cand_aff = Some((c0, vec![w]));
                    } else if let Some((c0, w)) = find_wht(&p.xor(&qs[c1]), t, &qs, &qver, &wht) {
                        let aw = if w == c1 { vec![] } else { vec![w, c1] };
                        cand_aff = Some((c0, aw));
                    } else if let Some((c0, w)) = find_wht(&p.xor(&qs[c2]), t, &qs, &qver, &wht) {
                        let aw = if w == c2 { vec![] } else { vec![w, c2] };
                        cand_aff = Some((c0, aw));
                    } else if let Some((c0, w)) =
                        find_wht(&p.xor(&qs[c1]).xor(&qs[c2]), t, &qs, &qver, &wht)
                    {
                        if w != c1 && w != c2 {
                            cand_aff = Some((c0, vec![w, c1, c2]));
                        }
                    } else {
                        for ri in 0..mru_len {
                            let rq = mru[ri] as usize;
                            if rq == t
                                || rq == c1
                                || rq == c2
                                || qs[rq].is_zero()
                                || qs[rq].is_ones()
                            {
                                continue;
                            }
                            let prq = p.xor(&qs[rq]);
                            if let Some((c0, w)) = find_wht(&prq, t, &qs, &qver, &wht) {
                                if w != rq {
                                    cand_aff = Some((c0, vec![w, rq]));
                                    break;
                                }
                            }
                            if ri < 32 {
                                if let Some((c0, w)) =
                                    find_wht(&prq.xor(&qs[c1]), t, &qs, &qver, &wht)
                                {
                                    if w != rq && w != c1 {
                                        cand_aff = Some((c0, vec![w, rq, c1]));
                                        break;
                                    }
                                }
                                if let Some((c0, w)) =
                                    find_wht(&prq.xor(&qs[c2]), t, &qs, &qver, &wht)
                                {
                                    if w != rq && w != c2 {
                                        cand_aff = Some((c0, vec![w, rq, c2]));
                                        break;
                                    }
                                }
                            }
                        }
                    }
                    if let Some((c0, aw)) = cand_aff {
                        cands.push(SatCand {
                            site: i,
                            dis_op: i,
                            prio: 0,
                            kind: QKind::Affine,
                            d,
                            c1,
                            c2,
                            t,
                            c0,
                            aw,
                            loan_pos: 0,
                            loan_q: 0,
                            prod_q2: 0,
                        });
                    }

                    // (2) UncompAff (Donor D8: generalized 0-T reverse carry/affine uncomputation)
                    if !ep.is_zero() && !ep.eq(&eff) && !eff.and(&qs[t]).is_zero() {
                        let mut cand_unc: Option<(u8, Vec<usize>)> = None;
                        if et_aft.is_zero() || et_aft.eq(&eff) {
                            if eff.popcnt() >= 32 {
                                cand_unc = Some((u8::from(et_aft.eq(&eff)), Vec::new()));
                            }
                        } else if let Some((c0, w)) = find_wht(&t_aft, t, &qs, &qver, &wht) {
                            cand_unc = Some((c0, vec![w]));
                        } else if let Some((c0, w)) =
                            find_wht(&t_aft.xor(&qs[c1]), t, &qs, &qver, &wht)
                        {
                            if w != c1 {
                                cand_unc = Some((c0, vec![w, c1]));
                            }
                        } else if let Some((c0, w)) =
                            find_wht(&t_aft.xor(&qs[c2]), t, &qs, &qver, &wht)
                        {
                            if w != c2 {
                                cand_unc = Some((c0, vec![w, c2]));
                            }
                        } else {
                            for ri in 0..mru_len {
                                let rq = mru[ri] as usize;
                                if rq == t || qs[rq].is_zero() || qs[rq].is_ones() {
                                    continue;
                                }
                                let trq = t_aft.xor(&qs[rq]);
                                if let Some((c0, w)) = find_wht(&trq, t, &qs, &qver, &wht) {
                                    if w != rq && w != t {
                                        cand_unc = Some((c0, vec![w, rq]));
                                        break;
                                    }
                                }
                            }
                            if cand_unc.is_none() {
                                ensure_basis(
                                    &mut rlist_built,
                                    &mut rlist,
                                    &mut abasis,
                                    &mru,
                                    mru_len,
                                );
                                if let Some(ref b) = abasis {
                                    cand_unc = b.query(&et_aft, &eff, &qs, &rlist);
                                }
                            }
                        }
                        if let Some((c0, aw)) = cand_unc {
                            if aw.iter().all(|&w| w != t) {
                                cands.push(SatCand {
                                    site: i,
                                    dis_op: i,
                                    prio: 1,
                                    kind: QKind::UncompAff,
                                    d,
                                    c1,
                                    c2,
                                    t,
                                    c0,
                                    aw,
                                    loan_pos: 0,
                                    loan_q: 0,
                                    prod_q2: 0,
                                });
                            }
                        }
                    }

                    // (3) LoanHold, ProdHold (Donor D4 CDCL-CTX across d >= 0) & TargetLoan (Δocc=0 fallback)
                    let dis_op = next_d0_push[i];
                    if dis_op < n && (dis_op - i) <= 32768 && !p.is_zero() && !p.is_ones() {
                        let pc1 = p.xor(&qs[c1]);
                        let pc2 = p.xor(&qs[c2]);
                        let mut queries: Vec<(U1024, Vec<usize>)> = Vec::with_capacity(196);
                        queries.push((p, Vec::new()));
                        queries.push((pc1, vec![c1]));
                        queries.push((pc2, vec![c2]));
                        queries.push((pc1.xor(&qs[c2]), vec![c1, c2]));
                        for ri in 0..mru_len {
                            let rq = mru[ri] as usize;
                            if rq != t
                                && rq != c1
                                && rq != c2
                                && !qs[rq].is_zero()
                                && !qs[rq].is_ones()
                            {
                                queries.push((p.xor(&qs[rq]), vec![rq]));
                                if ri < 24 {
                                    queries.push((pc1.xor(&qs[rq]), vec![c1, rq]));
                                    queries.push((pc2.xor(&qs[rq]), vec![c2, rq]));
                                }
                            }
                        }

                        let mut local_hits: Vec<(
                            usize,
                            QKind,
                            u8,
                            Vec<usize>,
                            usize,
                            usize,
                            usize,
                        )> = Vec::new();
                        let mut target_hits: Vec<(usize, u8, Vec<usize>, usize, usize)> =
                            Vec::new();
                        for (qv_cand, aw_vec) in &queries {
                            if dis_op > i && !wires_unmodified(&ops, i + 1, dis_op, c1, c2, aw_vec)
                            {
                                continue;
                            }
                            // The prover treats ops between the outermost enclosing Push and the
                            // site as executed, but the depth-0 discharge after Pop runs even when
                            // the frame is false: c1/c2/aw must be untouched inside the frame.
                            let frame_written = push_pos.first().is_some_and(|&outer| {
                                last_write[c1] > outer
                                    || last_write[c2] > outer
                                    || aw_vec.iter().any(|&w| last_write[w] > outer)
                            });
                            for (c0, target_v) in [(0u8, *qv_cand), (1u8, qv_cand.not())] {
                                let h = target_v.hash4();
                                let lbase = (h as usize & lmask) & !7;
                                for pr in 0..8 {
                                    let le = &lht[lbase + pr];
                                    if le.0 == h
                                        && le.1 < i
                                        && (dis_op - le.1) <= MAX_HOLD_BACK
                                        && le.3.eq(&target_v)
                                    {
                                        if frame_written {
                                            s2_dropped += 1;
                                        } else if occ_fits(le.1, dis_op, &occ, &blk_max) {
                                            local_hits.push((
                                                dis_op - le.1,
                                                QKind::LoanHold,
                                                c0,
                                                aw_vec.clone(),
                                                le.1,
                                                le.2,
                                                0,
                                            ));
                                        } else {
                                            occ_blocked += 1;
                                            if d == 0 && le.2 != t && le.1 >= last_non_xor_q[t] {
                                                target_hits.push((
                                                    i - le.1,
                                                    c0,
                                                    aw_vec.clone(),
                                                    le.1,
                                                    le.2,
                                                ));
                                            }
                                        }
                                    }
                                }
                                let pbase = (h as usize & pmask) & !7;
                                for pr in 0..8 {
                                    let pe = &pht[pbase + pr];
                                    if pe.0 == h
                                        && pe.1 < i
                                        && (dis_op - pe.1) <= MAX_HOLD_BACK
                                        && pe.4.eq(&target_v)
                                    {
                                        if frame_written {
                                            s2_dropped += 1;
                                        } else if occ_fits(pe.1, dis_op, &occ, &blk_max) {
                                            local_hits.push((
                                                dis_op - pe.1,
                                                QKind::ProdHold,
                                                c0,
                                                aw_vec.clone(),
                                                pe.1,
                                                pe.2,
                                                pe.3,
                                            ));
                                        } else {
                                            occ_blocked += 1;
                                        }
                                    }
                                }
                            }
                        }
                        if !local_hits.is_empty() {
                            local_hits.sort_by_key(|x| (x.0, x.1 == QKind::ProdHold, x.4, x.5));
                            local_hits.dedup_by(|a, b| a.1 == b.1 && a.4 == b.4 && a.5 == b.5);
                            for (_, kind, c0, aw_v, lp, lq, pq2) in local_hits.into_iter().take(4) {
                                let prio = if kind == QKind::LoanHold { 2 } else { 3 };
                                cands.push(SatCand {
                                    site: i,
                                    dis_op,
                                    prio,
                                    kind,
                                    d,
                                    c1,
                                    c2,
                                    t,
                                    c0,
                                    aw: aw_v,
                                    loan_pos: lp,
                                    loan_q: lq,
                                    prod_q2: pq2,
                                });
                            }
                        }
                        if !target_hits.is_empty() {
                            target_hits.sort_by_key(|x| (x.0, x.3, x.4));
                            target_hits.dedup_by(|a, b| a.3 == b.3 && a.4 == b.4);
                            for (_, c0, aw_v, lp, lq) in target_hits.into_iter().take(2) {
                                cands.push(SatCand {
                                    site: i,
                                    dis_op: i,
                                    prio: 4,
                                    kind: QKind::TargetLoan,
                                    d: 0,
                                    c1,
                                    c2,
                                    t,
                                    c0,
                                    aw: aw_v,
                                    loan_pos: lp,
                                    loan_q: lq,
                                    prod_q2: 0,
                                });
                            }
                        }

                        if d == 0 {
                            let phash = p.hash4();
                            let pbase = (phash as usize & pmask) & !7;
                            let (mut pick, mut oldest) = (0, usize::MAX);
                            for pr in 0..8 {
                                let pe = &pht[pbase + pr];
                                if pe.0 == 0 || pe.0 == phash {
                                    pick = pr;
                                    break;
                                }
                                if pe.1 < oldest {
                                    oldest = pe.1;
                                    pick = pr;
                                }
                            }
                            pht[pbase + pick] = (phash, i, c1, c2, p);
                        }
                    }
                }
                qs[t] = t_aft;
                put_wht(t, &qs, &mut qver, &mut wht);
            }
            _ => {}
        }

        match o.kind {
            K::CX => {
                last_non_xor_q[o.q_control1.0 as usize] = i + 1;
            }
            K::CCX => {
                last_non_xor_q[o.q_control1.0 as usize] = i + 1;
                last_non_xor_q[o.q_control2.0 as usize] = i + 1;
            }
            K::Z | K::Hmr | K::R => {
                last_non_xor_q[o.q_target.0 as usize] = i + 1;
            }
            K::CZ | K::Swap => {
                last_non_xor_q[o.q_control1.0 as usize] = i + 1;
                last_non_xor_q[o.q_target.0 as usize] = i + 1;
            }
            K::CCZ => {
                last_non_xor_q[o.q_control1.0 as usize] = i + 1;
                last_non_xor_q[o.q_control2.0 as usize] = i + 1;
                last_non_xor_q[o.q_target.0 as usize] = i + 1;
            }
            K::AppendToRegister => {
                if o.q_target != NO_QUBIT {
                    last_non_xor_q[o.q_target.0 as usize] = i + 1;
                }
            }
            _ => {}
        }

        for qid in [o.q_target, o.q_control1, o.q_control2] {
            if qid != NO_QUBIT && matches!(o.kind, K::X | K::CX | K::CCX | K::Swap) {
                let qt = qid.0 as u16;
                if let Some(pos) = mru[..mru_len].iter().position(|&x| x == qt) {
                    if pos > 0 {
                        mru.copy_within(0..pos, 1);
                        mru[0] = qt;
                    }
                } else if mru_len < 128 {
                    mru.copy_within(0..mru_len, 1);
                    mru[0] = qt;
                    mru_len += 1;
                } else {
                    mru.copy_within(0..127, 1);
                    mru[0] = qt;
                }
            }
        }
        match o.kind {
            K::X | K::CX | K::CCX | K::Hmr | K::R if o.q_target != NO_QUBIT => {
                last_write[o.q_target.0 as usize] = i;
            }
            K::Swap => {
                last_write[o.q_control1.0 as usize] = i;
                last_write[o.q_target.0 as usize] = i;
            }
            _ => {}
        }
    }

    let n_cands = cands.len();
    let c_aff_n = cands.iter().filter(|c| c.prio == 0).count();
    let c_unc_n = cands.iter().filter(|c| c.prio == 1).count();
    let c_lh_n = cands.iter().filter(|c| c.prio == 2).count();
    let c_ph_n = cands.iter().filter(|c| c.prio == 3).count();
    let c_tl_n = cands.iter().filter(|c| c.prio == 4).count();
    eprintln!(
        "[ctx_holds::cdcl_ctx] peak={}/{} cands={} (aff={} uncomp={} loan_hold={} prod_hold={} tgt_loan={} occ_blocked={} s2_dropped={}) in {:.2}s",
        peak0,
        cap,
        n_cands,
        c_aff_n,
        c_unc_n,
        c_lh_n,
        c_ph_n,
        c_tl_n,
        occ_blocked,
        s2_dropped,
        t0.elapsed().as_secs_f64()
    );

    let t_sat = Instant::now();
    let mut proved = vec![false; n_cands];
    let n_threads = std::thread::available_parallelism()
        .map(|x| x.get())
        .unwrap_or(1)
        .min(12)
        .min(n_cands.max(1));
    let next_idx = std::sync::atomic::AtomicUsize::new(0);
    let ops_ref = &ops;
    let q_in_ref = &q_in;
    let b_in_ref = &b_in;
    let mp_ref = &match_push;
    let cands_ref = &cands;
    let mut per_thread: Vec<Vec<usize>> = vec![Vec::new(); n_threads];
    std::thread::scope(|s| {
        for out_hits in &mut per_thread {
            let next_ref = &next_idx;
            s.spawn(move || {
                let mut ctx = ConeCtx::new(nq, nb);
                loop {
                    let idx = next_ref.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                    if idx >= n_cands {
                        break;
                    }
                    let c = &cands_ref[idx];
                    let hold_back = c.site.saturating_sub(c.loan_pos) + 32768;
                    let (g1, k1, b1, g2, k2, b2) = match c.kind {
                        QKind::Affine => (800, 600, 24576, 3200, 2400, 65536),
                        QKind::UncompAff => (900, 800, 32768, 3600, 2800, 98304),
                        QKind::LoanHold | QKind::ProdHold | QKind::TargetLoan => {
                            (1200, 800, hold_back, 4800, 3000, hold_back + 32768)
                        }
                    };
                    let mut rc = prove_cone(
                        &mut ctx,
                        ops_ref,
                        q_in_ref,
                        b_in_ref,
                        mp_ref,
                        c.kind,
                        c.site,
                        c.c1,
                        c.c2,
                        c.t,
                        c.c0,
                        &c.aw,
                        c.loan_pos,
                        c.loan_q,
                        c.prod_q2,
                        g1,
                        k1,
                        b1,
                    );
                    if (rc == -2 || rc == -1) && !(c.kind == QKind::Affine && c.aw.is_empty()) {
                        rc = prove_cone(
                            &mut ctx,
                            ops_ref,
                            q_in_ref,
                            b_in_ref,
                            mp_ref,
                            c.kind,
                            c.site,
                            c.c1,
                            c.c2,
                            c.t,
                            c.c0,
                            &c.aw,
                            c.loan_pos,
                            c.loan_q,
                            c.prod_q2,
                            g2,
                            k2,
                            b2,
                        );
                    }
                    if rc == 1 {
                        out_hits.push(idx);
                    }
                }
            });
        }
    });
    for v in per_thread {
        for idx in v {
            proved[idx] = true;
        }
    }
    let p_aff = cands
        .iter()
        .enumerate()
        .filter(|(i, c)| proved[*i] && c.prio == 0)
        .count();
    let p_unc = cands
        .iter()
        .enumerate()
        .filter(|(i, c)| proved[*i] && c.prio == 1)
        .count();
    let p_lh = cands
        .iter()
        .enumerate()
        .filter(|(i, c)| proved[*i] && c.prio == 2)
        .count();
    let p_ph = cands
        .iter()
        .enumerate()
        .filter(|(i, c)| proved[*i] && c.prio == 3)
        .count();
    let p_tl = cands
        .iter()
        .enumerate()
        .filter(|(i, c)| proved[*i] && c.prio == 4)
        .count();
    eprintln!(
        "[ctx_holds::cdcl_ctx] PROVED UNSAT: aff={} uncomp={} loan_hold={} prod_hold={} tgt_loan={} in {:.2}s",
        p_aff,
        p_unc,
        p_lh,
        p_ph,
        p_tl,
        t_sat.elapsed().as_secs_f64()
    );

    let mut cons_taken: HashSet<usize> = HashSet::new();
    let mut prod_used: HashSet<usize> = HashSet::new();
    let mut replace_map: HashMap<usize, Vec<Op>> = HashMap::new();
    let mut before_map: HashMap<usize, Vec<Op>> = HashMap::new();
    let mut after_map: HashMap<usize, Vec<Op>> = HashMap::new();
    let mut added_reads: Vec<(usize, usize)> = Vec::new();
    let mut uncomp_t_reads: Vec<(usize, usize)> = Vec::new();
    let mut s4_rejected = 0usize;
    let mut tainted: Vec<(usize, usize, usize)> = Vec::new();
    let mut next_bit = nb as u64;
    let mut next_vwire = nq;
    let (mut n_aff, mut n_unc, mut n_lh, mut n_ph, mut n_tl) = (0usize, 0usize, 0usize, 0usize, 0usize);
    let mut proxy_saved = 0.0f64;

    // Pass A: Affine & UncompAff
    for (idx, c) in cands.iter().enumerate() {
        if !proved[idx] || c.prio >= 2 || cons_taken.contains(&c.site) {
            continue;
        }
        let o = &ops[c.site];
        cons_taken.insert(c.site);
        for &w in &c.aw {
            added_reads.push((w, c.site));
        }
        if c.kind == QKind::UncompAff {
            // The Hmr on t must never land inside a TargetLoan window on t.
            uncomp_t_reads.push((c.t, c.site));
        }
        proxy_saved += 0.5f64.powi(c.d as i32);
        match c.kind {
            QKind::Affine => {
                let mut rep = Vec::with_capacity(c.aw.len() + 1);
                for &w in &c.aw {
                    rep.push(mk_cx(w, c.t, o.c_condition));
                }
                if c.c0 != 0 {
                    rep.push(mk_x(c.t, o.c_condition));
                }
                replace_map.insert(c.site, rep);
                n_aff += 1;
            }
            QKind::UncompAff => {
                let mf = BitId(next_bit);
                next_bit += 1;
                let mut rep = Vec::with_capacity(2 * c.aw.len() + 6);
                if o.c_condition != NO_BIT {
                    rep.push(mk(K::PushCondition, o.c_condition));
                }
                for &w in &c.aw {
                    rep.push(mk_cx(w, c.t, NO_BIT));
                }
                if c.c0 != 0 {
                    rep.push(mk_x(c.t, NO_BIT));
                }
                let mut hm = mk(K::Hmr, NO_BIT);
                hm.q_target = o.q_target;
                hm.c_target = mf;
                rep.push(hm);
                let mut cz = mk(K::CZ, mf);
                cz.q_control1 = o.q_control1;
                cz.q_target = o.q_control2;
                rep.push(cz);
                if c.c0 != 0 {
                    rep.push(mk_x(c.t, NO_BIT));
                }
                for &w in c.aw.iter().rev() {
                    rep.push(mk_cx(w, c.t, NO_BIT));
                }
                if o.c_condition != NO_BIT {
                    rep.push(mk(K::PopCondition, NO_BIT));
                }
                replace_map.insert(c.site, rep);
                n_unc += 1;
            }
            _ => unreachable!(),
        }
    }

    // Pass B: LoanHold & ProdHold across all depths d >= 0
    let mut hold_indices: Vec<usize> = (0..n_cands)
        .filter(|&idx| {
            proved[idx]
                && (cands[idx].prio == 2 || cands[idx].prio == 3)
                && !cons_taken.contains(&cands[idx].site)
        })
        .collect();
    hold_indices.sort_by_key(|&idx| {
        let c = &cands[idx];
        (
            (c.dis_op - c.loan_pos) << c.d.min(6),
            c.prio,
            c.site,
            c.loan_pos,
            c.loan_q,
        )
    });

    let bump_occ = |s: usize, e: usize, occ: &mut [i32], blk_max: &mut [i32]| {
        for x in s..=e {
            occ[x] += 1;
            let bi = x / BLK;
            if occ[x] > blk_max[bi] {
                blk_max[bi] = occ[x];
            }
        }
    };

    struct ActiveHoldGroup {
        vwire: usize,
        v_c0: u8,
        is_prod: bool,
        prod_pos: usize,
        consumers: Vec<(usize, usize, usize, usize, usize, u8, Vec<usize>)>,
        end_dis: usize,
    }
    let mut groups: Vec<ActiveHoldGroup> = Vec::new();
    let mut group_by_src: HashMap<(bool, usize, usize), usize> = HashMap::new();

    for idx in hold_indices {
        let c = &cands[idx];
        if cons_taken.contains(&c.site) || prod_used.contains(&c.site) {
            continue;
        }
        let is_prod = c.kind == QKind::ProdHold;
        if is_prod && cons_taken.contains(&c.loan_pos) {
            continue;
        }
        if c.aw.contains(&c.t) {
            continue;
        }

        let src_key = (is_prod, c.loan_pos, if is_prod { 0 } else { c.loan_q });
        if let Some(&gidx) = group_by_src.get(&src_key) {
            let prev_end = groups[gidx].end_dis;
            if c.site > prev_end && occ_fits(prev_end + 1, c.dis_op, &occ, &blk_max) {
                bump_occ(prev_end + 1, c.dis_op, &mut occ, &mut blk_max);
                groups[gidx]
                    .consumers
                    .push((c.site, c.dis_op, c.c1, c.c2, c.t, c.c0, c.aw.clone()));
                groups[gidx].end_dis = c.dis_op;
                cons_taken.insert(c.site);
                added_reads.push((c.c1, c.dis_op));
                added_reads.push((c.c2, c.dis_op));
                for &w in &c.aw {
                    added_reads.push((w, c.site));
                    added_reads.push((w, c.dis_op));
                }
                if is_prod {
                    n_ph += 1;
                } else {
                    n_lh += 1;
                }
                proxy_saved += 0.5f64.powi(c.d as i32);
                continue;
            }
        }

        if is_prod && prod_used.contains(&c.loan_pos) {
            continue;
        }
        if !occ_fits(c.loan_pos, c.dis_op, &occ, &blk_max) {
            continue;
        }
        bump_occ(c.loan_pos, c.dis_op, &mut occ, &mut blk_max);
        let vw = next_vwire;
        next_vwire += 1;
        let v_c0 = if is_prod { 0 } else { c.c0 };
        let gidx = groups.len();
        groups.push(ActiveHoldGroup {
            vwire: vw,
            v_c0,
            is_prod,
            prod_pos: c.loan_pos,
            consumers: vec![(c.site, c.dis_op, c.c1, c.c2, c.t, c.c0, c.aw.clone())],
            end_dis: c.dis_op,
        });
        group_by_src.insert(src_key, gidx);
        cons_taken.insert(c.site);
        added_reads.push((c.c1, c.dis_op));
        added_reads.push((c.c2, c.dis_op));
        for &w in &c.aw {
            added_reads.push((w, c.site));
            added_reads.push((w, c.dis_op));
        }
        if is_prod {
            prod_used.insert(c.loan_pos);
            n_ph += 1;
        } else {
            added_reads.push((c.loan_q, c.loan_pos));
            let ent = before_map.entry(c.loan_pos).or_default();
            ent.push(mk_cx(c.loan_q, vw, NO_BIT));
            if c.c0 != 0 {
                ent.push(mk_x(vw, NO_BIT));
            }
            n_lh += 1;
        }
        proxy_saved += 0.5f64.powi(c.d as i32);
    }

    for g in &groups {
        let vw = g.vwire;
        if g.is_prod {
            let orig = ops[g.prod_pos];
            let mut ccx_vw = orig;
            ccx_vw.q_target = QubitId(vw as u64);
            let cx_pt = mk_cx(vw, orig.q_target.0 as usize, NO_BIT);
            replace_map.insert(g.prod_pos, vec![ccx_vw, cx_pt]);
        }
        let k_len = g.consumers.len();
        for (ki, (si, dis_op, c1, c2, t, c0, aw)) in g.consumers.iter().enumerate() {
            let cc_k = ops[*si].c_condition;
            let mut rep = Vec::with_capacity(2 * aw.len() + 5);
            let dc = g.v_c0 ^ *c0;
            rep.push(mk_cx(vw, *t, cc_k));
            if dc != 0 {
                rep.push(mk_x(*t, cc_k));
            }
            for &w in aw {
                rep.push(mk_cx(w, *t, cc_k));
            }
            if ki + 1 == k_len {
                let mf = BitId(next_bit);
                next_bit += 1;
                let mut dis_ops = Vec::with_capacity(aw.len() + 3);
                if dc != 0 {
                    dis_ops.push(mk_x(vw, NO_BIT));
                }
                for &w in aw {
                    dis_ops.push(mk_cx(w, vw, NO_BIT));
                }
                let mut hm = mk(K::Hmr, NO_BIT);
                hm.q_target = QubitId(vw as u64);
                hm.c_target = mf;
                dis_ops.push(hm);
                let mut cz = mk(K::CZ, mf);
                cz.q_control1 = QubitId(*c1 as u64);
                cz.q_target = QubitId(*c2 as u64);
                dis_ops.push(cz);
                if *dis_op == *si {
                    rep.extend(dis_ops);
                } else {
                    after_map.entry(*dis_op).or_default().extend(dis_ops);
                }
            }
            replace_map.insert(*si, rep);
        }
    }

    // Pass C: Zero-occupancy TargetLoan fallback strictly on remaining unclaimed sites
    let mut tl_indices: Vec<usize> = (0..n_cands)
        .filter(|&idx| {
            proved[idx] && cands[idx].prio == 4 && !cons_taken.contains(&cands[idx].site)
        })
        .collect();
    tl_indices.sort_by_key(|&idx| {
        (
            cands[idx].site - cands[idx].loan_pos,
            cands[idx].site,
            cands[idx].loan_pos,
            cands[idx].loan_q,
        )
    });
    let is_tainted_in = |w: usize, lo: usize, hi: usize, tainted: &[(usize, usize, usize)]| -> bool {
        tainted
            .iter()
            .any(|&(tw, tlo, thi)| tw == w && lo <= thi && tlo <= hi)
    };
    for idx in tl_indices {
        let c = &cands[idx];
        if cons_taken.contains(&c.site)
            || prod_used.contains(&c.site)
            || cons_taken.contains(&c.loan_pos)
            || prod_used.contains(&c.loan_pos)
        {
            continue;
        }
        if c.aw.contains(&c.t) || c.loan_q == c.t {
            continue;
        }
        let (lp, si) = (c.loan_pos, c.site);
        if is_tainted_in(c.t, lp, si, &tainted) {
            continue;
        }
        if added_reads
            .iter()
            .any(|&(rw, rp)| rw == c.t && lp <= rp && rp <= si)
        {
            continue;
        }
        if uncomp_t_reads
            .iter()
            .any(|&(rw, rp)| rw == c.t && lp <= rp && rp <= si)
        {
            s4_rejected += 1;
            continue;
        }
        if is_tainted_in(c.loan_q, lp, lp, &tainted) {
            continue;
        }
        if c.aw.iter().any(|&w| is_tainted_in(w, si, si, &tainted)) {
            continue;
        }
        if !occ_fits(lp, si, &occ, &blk_max) {
            continue;
        }
        bump_occ(lp, si, &mut occ, &mut blk_max);

        tainted.push((c.t, lp, si));
        added_reads.push((c.loan_q, lp));
        for &w in &c.aw {
            added_reads.push((w, si));
        }
        cons_taken.insert(si);

        let ent = before_map.entry(lp).or_default();
        ent.push(mk_cx(c.loan_q, c.t, NO_BIT));
        if c.c0 != 0 {
            ent.push(mk_x(c.t, NO_BIT));
        }
        let rep: Vec<Op> = c.aw.iter().map(|&w| mk_cx(w, c.t, NO_BIT)).collect();
        replace_map.insert(si, rep);
        n_tl += 1;
        proxy_saved += 1.0;
    }

    let total_saved = n_aff + n_unc + n_lh + n_ph + n_tl;
    eprintln!(
        "[ctx_holds::cdcl_ctx] APPLIED: aff={} uncomp={} loan_hold={} prod_hold={} tgt_loan={} (total_static=-{}, proxy=-{:.2}) s4_rejected={}",
        n_aff, n_unc, n_lh, n_ph, n_tl, total_saved, proxy_saved, s4_rejected
    );
    if total_saved == 0 {
        return (ops, 0, 0.0);
    }

    let mut out = Vec::with_capacity(n + total_saved * 5);
    for (i, o) in ops.into_iter().enumerate() {
        if let Some(b) = before_map.remove(&i) {
            out.extend(b);
        }
        if let Some(r) = replace_map.remove(&i) {
            out.extend(r);
        } else {
            out.push(o);
        }
        if let Some(a) = after_map.remove(&i) {
            out.extend(a);
        }
    }
    let _ = compute_occ_and_compact(&mut out, cap, true);
    (out, total_saved, proxy_saved)
}

pub(super) fn apply(ops: Vec<Op>, cap: usize) -> Vec<Op> {
    let (mut hoisted, _) = hoist_uncond_resets(&ops);
    let _ = compute_occ_and_compact(&mut hoisted, cap, true);
    let loaned = insert_exact_dup_loans(&hoisted);
    let (after_polar, _, _) = pass_polar_ctx_holds(loaned, cap);
    let (after_cdcl, _, _) = pass_cdcl_ctx_and_uncomp(after_polar, cap);
    let mut after_cf = super::cond_pass::run_full_cond(after_cdcl);
    let _ = compute_occ_and_compact(&mut after_cf, cap, true);
    after_cf
}

/// Exact `ΔQ = 0, ΔT = 0, Δλ = 0` occupancy relief before `post_opt`'s `hp3_holds` and `carry_defer`.
pub(super) fn hoist_and_loan_exact(ops: Vec<Op>, cap: usize) -> Vec<Op> {
    let (mut hoisted, _) = hoist_uncond_resets(&ops);
    let _ = compute_occ_and_compact(&mut hoisted, cap, true);
    let mut loaned = insert_exact_dup_loans(&hoisted);
    let _ = compute_occ_and_compact(&mut loaned, cap, true);
    loaned
}
