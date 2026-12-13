#![allow(dead_code, unused)]
use super::tracker::{named_arr, Row, T, NIL, NL, NONE, NQ};
use super::sim::{sim_with_cbits, sim_with_init};
use std::cell::RefCell;
use std::collections::HashMap;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HoleKind {
    P0,
    P1,
    PcQubit { pred: u16, neg: bool },
    PbBit { bit: u16, neg: bool },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HoleSpec {
    pub lane: u16,
    pub kind: HoleKind,
}

struct SimScratch {
    b_init: Vec<u64>,
    b1: Vec<u64>,
    b2: Vec<u64>,
    hcnt: Vec<u32>,
}

impl SimScratch {
    fn new() -> Self {
        Self {
            b_init: vec![0u64; 65536],
            b1: vec![0u64; 65536],
            b2: vec![0u64; 65536],
            hcnt: vec![0u32; 65536],
        }
    }
}

thread_local! {
    static SIM_SCRATCH: RefCell<SimScratch> = RefCell::new(SimScratch::new());
}

#[inline(always)] fn xg(a: u16) -> Row { [6, a, NIL, NIL] }
#[inline(always)] fn cx(a: u16, t: u16) -> Row { [8, a, t, NIL] }
#[inline(always)] fn ccx(a: u16, b: u16, t: u16) -> Row { [13, a, b, t] }
#[inline(always)] pub fn swap_gates(p: u16, q: u16) -> [Row; 3] { [cx(q, p), cx(p, q), cx(q, p)] }
#[inline(always)] fn fredkin(ctrl: u16, p: u16, q: u16) -> [Row; 3] { [cx(q, p), ccx(ctrl, p, q), cx(q, p)] }

#[inline(always)]
pub fn qops(r: Row) -> (usize, usize, usize) {
    match r[0] {
        13 | 14 => (r[1] as usize, r[2] as usize, r[3] as usize),
        8 | 9 | 10 => (r[1] as usize, NONE, r[2] as usize),
        6 | 7 | 11 | 12 => (NONE, NONE, r[1] as usize),
        2 => (NONE, NONE, r[2] as usize),
        _ => (NONE, NONE, NONE),
    }
}

pub fn prep_gates_for(h: HoleSpec) -> Vec<Row> {
    let mut g = Vec::with_capacity(2);
    match h.kind {
        HoleKind::P0 => {}
        HoleKind::P1 => g.push(xg(h.lane)),
        HoleKind::PcQubit { pred, neg } => {
            g.push(cx(pred, h.lane));
            if neg { g.push(xg(h.lane)); }
        }
        HoleKind::PbBit { bit, neg } => {
            g.push([6, h.lane, bit, NIL]);
            if neg { g.push(xg(h.lane)); }
        }
    }
    g
}

fn prep_gates(h: [HoleSpec; 2]) -> Vec<Row> {
    let mut g = Vec::with_capacity(4);
    for &sp in h.iter().rev() {
        g.extend(prep_gates_for(sp));
    }
    g
}

pub fn collect_holes(t: &T) -> Vec<HoleSpec> {
    let mut p0 = Vec::new();
    let mut p1 = Vec::new();
    let mut pc = Vec::new();
    let mut pb_cands: Vec<(usize, u64)> = Vec::new();
    for l in 0..NL {
        let lu = l as u16;
        if t.is_p0(l) {
            p0.push(HoleSpec { lane: lu, kind: HoleKind::P0 });
        } else if t.is_p1(l) {
            p1.push(HoleSpec { lane: lu, kind: HoleKind::P1 });
        } else if let Some((pred, neg)) = t.pc_partner(l) {
            pc.push(HoleSpec { lane: lu, kind: HoleKind::PcQubit { pred, neg } });
        } else if ((t.cbm[l / 64] >> (l % 64)) & 1) != 0 {
            let nv = t.vl[l];
            if nv != 0 && t.st[l].len() == 1 {
                pb_cands.push((l, nv));
            }
        }
    }
    let mut pb = Vec::new();
    if !pb_cands.is_empty() {
        let mut matched: Vec<Option<(u16, bool)>> = vec![None; pb_cands.len()];
        let mut rem = pb_cands.len();
        for (bi, &bv) in t.bits.iter().enumerate() {
            if bv == 0 { continue; }
            for (idx, &(_l, nv)) in pb_cands.iter().enumerate() {
                if matched[idx].is_some() { continue; }
                if bv == nv {
                    matched[idx] = Some((bi as u16, false));
                    rem -= 1;
                } else if bv == (nv ^ super::tracker::ONE) {
                    matched[idx] = Some((bi as u16, true));
                    rem -= 1;
                }
            }
            if rem == 0 { break; }
        }
        for (idx, &(l, _)) in pb_cands.iter().enumerate() {
            if let Some((bit, neg)) = matched[idx] {
                pb.push(HoleSpec { lane: l as u16, kind: HoleKind::PbBit { bit, neg } });
            }
        }
    }
    p0.extend(p1);
    p0.extend(pc);
    p0.extend(pb);
    p0
}

#[allow(dead_code)]
fn pick_pair(holes: &[HoleSpec], require_first_p0: bool) -> Option<[HoleSpec; 2]> {
    for (i, &h0) in holes.iter().enumerate() {
        if require_first_p0 && h0.kind != HoleKind::P0 { continue; }
        for (j, &h1) in holes.iter().enumerate() {
            if i == j { continue; }
            let conflicts = match (h0.kind, h1.kind) {
                (_, HoleKind::PcQubit { pred, .. }) if pred == h0.lane => true,
                (HoleKind::PcQubit { pred, .. }, _) if pred == h1.lane => true,
                _ => false,
            };
            if conflicts { continue; }
            return Some([h0, h1]);
        }
    }
    None
}

fn align_h_out(h_in: [HoleSpec; 2], cands_out: &[HoleSpec]) -> Option<[HoleSpec; 2]> {
    let [ha, hb] = h_in;
    let (a, b) = (ha.lane, hb.lane);
    let mut best: Option<[HoleSpec; 2]> = None;
    for (i, &h0) in cands_out.iter().enumerate() {
        for (j, &h1) in cands_out.iter().enumerate() {
            if i == j { continue; }
            let conflicts = match (h0.kind, h1.kind) {
                (_, HoleKind::PcQubit { pred, .. }) if pred == h0.lane => true,
                (HoleKind::PcQubit { pred, .. }, _) if pred == h1.lane => true,
                _ => false,
            };
            if conflicts { continue; }
            if h0.kind != HoleKind::P0 && h1.kind != HoleKind::P0 { continue; }
            let lanes = [h0.lane, h1.lane];
            if lanes.contains(&a) && lanes.contains(&b) {
                if h0.lane != a || h1.lane != b { continue; }
            } else if lanes.contains(&a) {
                if h0.lane != a { continue; }
            } else if lanes.contains(&b) {
                if h1.lane != b { continue; }
            }
            let swaps = ((h0.lane != a) as u8) + ((h1.lane != b) as u8);
            let p0s = ((h0.kind == HoleKind::P0) as u8) + ((h1.kind == HoleKind::P0) as u8);
            let score = (swaps, 2 - p0s);
            if best.map_or(true, |cur| {
                let cs = ((cur[0].lane != a) as u8) + ((cur[1].lane != b) as u8);
                let cp = ((cur[0].kind == HoleKind::P0) as u8) + ((cur[1].kind == HoleKind::P0) as u8);
                score < (cs, 2 - cp)
            }) {
                best = Some([h0, h1]);
            }
        }
    }
    best
}

fn cancel_2048(rows: Vec<Row>) -> Vec<Row> {
    let mut out: Vec<Row> = Vec::with_capacity(rows.len());
    for r in rows {
        let plain = r[0] == 13 || (r[0] == 8 && r[3] == NIL) || (r[0] == 6 && r[2] == NIL) || (r[0] == 7 && r[2] == NIL) || (r[0] == 9 && r[3] == NIL);
        if plain && out.last() == Some(&r) {
            out.pop();
        } else {
            out.push(r);
        }
    }
    out
}

fn emit_controlled_stream<F: Fn(u16) -> u16>(
    out: &mut Vec<Row>,
    raw: &[Row],
    ctrl: u16,
    map: F,
    pool: &[u16],
) {
    let n = raw.len();
    let mut depth = 0isize;
    let mut unctrl = vec![false; n];
    for i in 0..n {
        if raw[i][0] == 15 {
            depth += 1;
            if depth > 0 { unctrl[i] = true; }
            continue;
        }
        if depth > 0 { unctrl[i] = true; }
        if raw[i][0] == 16 { depth -= 1; }
    }
    let mut i = 0usize;
    while i < n {
        let [k, p, q, t] = raw[i];
        if unctrl[i] || k != 13 {
            match k {
                3 => out.push(raw[i]),
                6 => {
                    if q == NIL { out.push(cx(ctrl, map(p))); }
                    else { out.push([8, ctrl, map(p), q]); }
                }
                7 => {
                    let mp = map(p);
                    let d = *pool.iter().find(|&&x| x != mp).unwrap();
                    out.extend([ccx(ctrl, mp, d), [7, d, q, NIL], ccx(ctrl, mp, d), [7, d, q, NIL]]);
                }
                8 => {
                    if t == NIL {
                        out.push(ccx(ctrl, map(p), map(q)));
                    } else {
                        let (mp, mq) = (map(p), map(q));
                        let d = *pool.iter().find(|&&x| x != mp && x != mq).unwrap();
                        out.extend([ccx(ctrl, mp, d), [8, d, mq, t], ccx(ctrl, mp, d), [8, d, mq, t]]);
                    }
                }
                9 => {
                    let (mp, mq) = (map(p), map(q));
                    let d = *pool.iter().find(|&&x| x != mp && x != mq).unwrap();
                    out.extend([ccx(ctrl, mp, d), [9, d, mq, t], ccx(ctrl, mp, d), [9, d, mq, t]]);
                }
                13 => {
                    let (mp, mq, mt) = (map(p), map(q), map(t));
                    let d = *pool.iter().find(|&&x| x != mp && x != mq && x != mt).unwrap();
                    out.extend([ccx(ctrl, mp, d), ccx(d, mq, mt), ccx(ctrl, mp, d), ccx(d, mq, mt)]);
                }
                15 | 16 => out.push(raw[i]),
                _ => panic!("protect4 unsupported op {}", k),
            }
            i += 1;
            continue;
        }
        let (p0, q0, t0) = (map(p), map(q), map(t));
        let mut best_s = p0;
        let mut best_d = *pool.iter().find(|&&x| x != p0 && x != q0 && x != t0).unwrap();
        let mut best_batch: Vec<(u16, u16)> = vec![(q0, t0)];
        for &cand_s in &[p0, q0] {
            let d = *pool.iter().find(|&&x| x != p0 && x != q0 && x != t0).unwrap();
            let mut batch: Vec<(u16, u16)> = Vec::new();
            let mut others: Vec<u16> = Vec::new();
            let mut targets: Vec<u16> = Vec::new();
            let mut j = i;
            while j < n && !unctrl[j] && raw[j][0] == 13 {
                let (pj, qj, tj) = (map(raw[j][1]), map(raw[j][2]), map(raw[j][3]));
                let other = if pj == cand_s { qj } else if qj == cand_s { pj } else { break };
                if tj == cand_s || tj == d || other == d || others.contains(&tj) || targets.contains(&other) { break; }
                batch.push((other, tj));
                if !others.contains(&other) { others.push(other); }
                if !targets.contains(&tj) { targets.push(tj); }
                j += 1;
            }
            if batch.len() > best_batch.len() { best_s = cand_s; best_d = d; best_batch = batch; }
        }
        out.push(ccx(ctrl, best_s, best_d));
        for &(o, tj) in &best_batch { out.push(ccx(best_d, o, tj)); }
        out.push(ccx(ctrl, best_s, best_d));
        for &(o, tj) in &best_batch { out.push(ccx(best_d, o, tj)); }
        i += best_batch.len();
    }
}

pub const NSCRATCH: u16 = 65534;

pub fn is_barrier(r: Row) -> bool {
    !matches!(r[0], 3 | 6 | 7 | 8 | 9 | 13 | 15 | 16)
}

pub fn is_hard_barrier(r: Row) -> bool {
    !matches!(r[0], 3 | 4 | 5 | 6 | 7 | 8 | 9 | 13 | 15 | 16)
}

#[inline(always)]
fn row_reads_bit(r: Row, bit: u16) -> bool {
    if bit == NIL { return false; }
    match r[0] {
        6 | 7 => r[2] == bit,
        8 | 9 => r[3] == bit,
        15 => r[1] == bit,
        3 | 4 | 5 => r[1] == bit || r[2] == bit,
        _ => false,
    }
}

#[inline(always)]
fn row_writes_bit(r: Row, bit: u16) -> bool {
    if bit == NIL { return false; }
    match r[0] {
        3 | 4 | 5 => r[1] == bit,
        12 => r[2] == bit,
        _ => false,
    }
}

pub fn hoist_classical_ops(raw: &[Row]) -> Option<(Vec<Row>, Vec<Row>, Vec<Row>)> {
    if !raw.iter().any(|r| matches!(r[0], 3 | 4 | 5)) {
        return Some((Vec::new(), raw.to_vec(), Vec::new()));
    }
    let n = raw.len();
    let mut is_pre = vec![false; n];
    let mut is_post = vec![false; n];
    let mut pre_c: Vec<Row> = Vec::new();

    for idx in 0..n {
        let r = raw[idx];
        if !matches!(r[0], 3 | 4 | 5) {
            continue;
        }
        let (dst, src) = (r[1], r[2]);
        if src != NIL && dst == src {
            continue;
        }
        let blocked_left = (0..idx).any(|j| {
            if is_pre[j] { return false; }
            let p = raw[j];
            matches!(p[0], 15 | 16)
                || row_reads_bit(p, dst)
                || row_writes_bit(p, dst)
                || row_writes_bit(p, src)
                || (matches!(p[0], 3 | 4 | 5) && row_reads_bit(p, src))
        });
        if !blocked_left {
            is_pre[idx] = true;
            pre_c.push(r);
        }
    }

    for idx in (0..n).rev() {
        let r = raw[idx];
        if !matches!(r[0], 3 | 4 | 5) || is_pre[idx] {
            continue;
        }
        let (dst, src) = (r[1], r[2]);
        if src != NIL && dst == src {
            return None;
        }
        let blocked_right = ((idx + 1)..n).any(|j| {
            if is_pre[j] || is_post[j] { return false; }
            let after = raw[j];
            matches!(after[0], 15 | 16)
                || row_reads_bit(after, dst)
                || row_writes_bit(after, dst)
                || row_writes_bit(after, src)
        });
        if !blocked_right {
            is_post[idx] = true;
        } else if r[0] != 3 {
            return None;
        }
    }

    let mut q_raw: Vec<Row> = Vec::with_capacity(n);
    let mut post_c: Vec<Row> = Vec::new();
    for idx in 0..n {
        if is_pre[idx] { continue; }
        if is_post[idx] { post_c.push(raw[idx]); }
        else { q_raw.push(raw[idx]); }
    }
    Some((pre_c, q_raw, post_c))
}

pub fn build_protect4_core(
    raw: &[Row],
    h_in: [HoleSpec; 2],
    h_out: [HoleSpec; 2],
    push_stack_in: &[u16],
    hole_mask: &[bool; NL],
) -> Option<(Vec<Row>, Vec<(u16, u16)>, Vec<Row>, Vec<u16>, bool)> {
    if h_in[0].kind != HoleKind::P0 { return None; }
    if h_out[0].kind != HoleKind::P0 && h_out[1].kind != HoleKind::P0 { return None; }
    if raw.iter().any(|&r| is_barrier(r)) { return None; }

    let from = [h_in[0].lane, h_in[1].lane];
    let to = [h_out[0].lane, h_out[1].lane];
    let [a, b] = from;
    if a == b || to[0] == to[1] { return None; }
    if to.contains(&a) && to.contains(&b) && (to[0] != a || to[1] != b) { return None; }
    if to.contains(&a) && !to.contains(&b) && to[0] != a { return None; }
    if to.contains(&b) && !to.contains(&a) && to[1] != b { return None; }

    let mut cur_stk: Vec<u16> = push_stack_in.to_vec();
    let mut inplace_c3: Vec<(Vec<u16>, Row)> = Vec::new();
    for &r in raw {
        if r[0] == 15 {
            cur_stk.push(r[1]);
        } else if r[0] == 16 {
            cur_stk.pop()?;
        } else if r[0] == 3 {
            if r[1] == r[2] || cur_stk.contains(&r[1]) {
                return None;
            }
            inplace_c3.push((cur_stk.clone(), r));
        }
    }

    let left = prep_gates(h_in);
    let right = prep_gates(h_out);

    let mut used = [false; NL];
    for r in raw.iter().chain(&left).chain(&right) {
        let (x, y, z) = qops(*r);
        if x < NL { used[x] = true; }
        if y < NL { used[y] = true; }
        if z < NL { used[z] = true; }
    }
    for &q in from.iter().chain(&to) { used[q as usize] = true; }

    let mut idle: Vec<u16> = (0..NL as u16).filter(|&q| !used[q as usize] && !hole_mask[q as usize]).take(2).collect();
    if idle.len() < 2 {
        for q in 0..NL as u16 {
            if !used[q as usize] && !idle.contains(&q) {
                idle.push(q);
                if idle.len() >= 2 { break; }
            }
        }
    }
    let mut virtual_d01: Option<(u16, u16, u16)> = None;
    let (d0, d1) = if idle.len() >= 2 {
        (idle[0], idle[1])
    } else {
        let mut w_cnt = [0usize; NL];
        for r in raw.iter().chain(&left).chain(&right) {
            let (_, _, z) = qops(*r);
            if z < NL { w_cnt[z] += 1; }
        }
        for &q in from.iter().chain(&to) { w_cnt[q as usize] += 1000; }
        let cand_d0 = (0..NL as u16).find(|&q| w_cnt[q as usize] == 0)?;
        let mut found_d1 = None;
        for cand_d1 in 0..NL as u16 {
            if cand_d1 == cand_d0 || from.contains(&cand_d1) || to.contains(&cand_d1) { continue; }
            if left.iter().chain(&right).any(|r| {
                let (x, y, z) = qops(*r);
                x == cand_d1 as usize || y == cand_d1 as usize || z == cand_d1 as usize
            }) { continue; }
            let mut src_q: Option<u16> = None;
            let mut ok = true;
            let mut flipped = false;
            for &r in raw {
                let (x, y, z) = qops(r);
                if z == cand_d1 as usize {
                    if r[0] != 13 { ok = false; break; }
                    let other = if r[1] == cand_d0 { r[2] } else if r[2] == cand_d0 { r[1] } else { ok = false; break; };
                    if let Some(sq) = src_q { if sq != other { ok = false; break; } } else { src_q = Some(other); }
                    flipped = !flipped;
                } else {
                    if flipped {
                        if let Some(sq) = src_q { if z == sq as usize { ok = false; break; } }
                    }
                    if (x == cand_d1 as usize || y == cand_d1 as usize) && !(r[0] == 13 || (r[0] == 8 && r[3] == NIL)) {
                        ok = false; break;
                    }
                }
            }
            if ok && !flipped && src_q.is_some() {
                found_d1 = Some((cand_d1, src_q.unwrap()));
                break;
            }
        }
        let (cd1, src_q) = found_d1?;
        virtual_d01 = Some((cand_d0, cd1, src_q));
        (cand_d0, cd1)
    };

    let mut pool: Vec<u16> = (385..495u16).filter(|&q| q != a && q != b && q != d0 && q != d1 && !hole_mask[q as usize]).take(12).collect();
    if pool.len() < 6 {
        for q in 0..NL as u16 {
            if q != a && q != b && q != d0 && q != d1 && !hole_mask[q as usize] && !pool.contains(&q) {
                pool.push(q);
                if pool.len() >= 12 { break; }
            }
        }
    }
    if pool.len() < 6 {
        for q in 0..NL as u16 {
            if q != a && q != b && q != d0 && q != d1 && !pool.contains(&q) {
                pool.push(q);
                if pool.len() >= 12 { break; }
            }
        }
    }
    if pool.len() < 4 { return None; }

    let map = |q: u16| -> u16 { if q == a { d0 } else if q == b { d1 } else { q } };

    let mut ordered = to;
    let mut perm = Vec::new();
    for (i, &q) in [a, b].iter().enumerate() {
        let z = ordered[i];
        if q != z {
            perm.push((q, z));
            for p in &mut ordered { *p = if *p == q { z } else if *p == z { q } else { *p }; }
        }
    }

    let push_stack_out = cur_stk;
    let has_scope = raw.iter().any(|r| r[0] == 15 || r[0] == 16) || push_stack_in != push_stack_out.as_slice();

    let mut out_orig = Vec::with_capacity(raw.len() * 6 + 64);
    if has_scope {
        for _ in 0..push_stack_in.len() { out_orig.push([16, NIL, NIL, NIL]); }
    }
    out_orig.extend_from_slice(&left);
    let mut body: Vec<Row> = Vec::with_capacity(raw.len() * 6);

    let control_one = |out: &mut Vec<Row>, r: Row| {
        match r[0] {
            6 => {
                if r[2] == NIL { out.push(cx(b, map(r[1]))); }
                else { out.push([8, b, map(r[1]), r[2]]); }
            }
            8 => {
                if r[3] == NIL { out.push(ccx(b, map(r[1]), map(r[2]))); }
                else {
                    let (mp, mq) = (map(r[1]), map(r[2]));
                    let d = *pool.iter().find(|&&x| x != mp && x != mq).unwrap();
                    out.extend([ccx(b, mp, d), [8, d, mq, r[3]], ccx(b, mp, d), [8, d, mq, r[3]]]);
                }
            }
            _ => unreachable!(),
        }
    };

    for sector in 0..4usize {
        let bits = [(sector & 1) != 0, (sector & 2) != 0];
        let mut select = Vec::new();
        for (q, bit) in [d0, d1].into_iter().zip(bits) { if !bit { select.push(xg(q)); } }
        select.push(ccx(d0, d1, b));
        for (q, bit) in [d0, d1].into_iter().zip(bits).rev() { if !bit { select.push(xg(q)); } }

        body.extend_from_slice(&select);
        for (q, bit) in [d0, d1].into_iter().zip(bits) { if bit { body.push(cx(b, q)); } }
        for &r in left.iter().rev() { control_one(&mut body, r); }
        if has_scope {
            for &pb in push_stack_in { body.push([15, pb, NIL, NIL]); }
        }
        if let Some((vd0, vd1, src_q)) = virtual_d01 {
            let mut raw_sec: Vec<Row> = Vec::with_capacity(raw.len());
            let mut flipped = false;
            for &r in raw {
                let (x, y, z) = qops(r);
                if z == vd1 as usize {
                    if bits[0] { flipped = !flipped; }
                    continue;
                }
                if x == vd0 as usize || y == vd0 as usize {
                    if !bits[0] { continue; }
                    match r[0] {
                        13 => { let other = if r[1] == vd0 { r[2] } else { r[1] }; raw_sec.push(cx(other, r[3])); }
                        8 if r[3] == NIL => raw_sec.push(xg(r[2])),
                        _ => return None,
                    }
                    continue;
                }
                if x == vd1 as usize || y == vd1 as usize {
                    if !flipped {
                        if !bits[1] { continue; }
                        match r[0] {
                            13 => { let other = if r[1] == vd1 { r[2] } else { r[1] }; raw_sec.push(cx(other, r[3])); }
                            8 if r[3] == NIL => raw_sec.push(xg(r[2])),
                            _ => return None,
                        }
                    } else {
                        match r[0] {
                            13 => {
                                let other = if r[1] == vd1 { r[2] } else { r[1] };
                                if bits[1] { raw_sec.push(cx(other, r[3])); }
                                raw_sec.push(ccx(src_q, other, r[3]));
                            }
                            8 if r[3] == NIL => {
                                if bits[1] { raw_sec.push(xg(r[2])); }
                                raw_sec.push(cx(src_q, r[2]));
                            }
                            _ => return None,
                        }
                    }
                    continue;
                }
                raw_sec.push(r);
            }
            emit_controlled_stream(&mut body, &raw_sec, b, map, &pool);
        } else {
            emit_controlled_stream(&mut body, raw, b, map, &pool);
        }
        if has_scope {
            for _ in 0..push_stack_out.len() { body.push([16, NIL, NIL, NIL]); }
        }
        for &r in &right { control_one(&mut body, r); }
        for &(p, q) in &perm { body.extend(fredkin(b, map(p), map(q))); }
        for (q, bit) in [d0, d1].into_iter().zip(bits) { if bit { body.push(cx(b, q)); } }
        body.extend_from_slice(&select);
        if sector < 3 && !inplace_c3.is_empty() {
            if has_scope {
                for (stk_at, r3) in inplace_c3.iter().rev() {
                    for &sb in stk_at { body.push([15, sb, NIL, NIL]); }
                    body.push(*r3);
                    for _ in 0..stk_at.len() { body.push([16, NIL, NIL, NIL]); }
                }
            } else {
                for (_stk_at, r3) in inplace_c3.iter().rev() {
                    body.push(*r3);
                }
            }
        }
    }

    out_orig.extend_from_slice(&cancel_2048(body));
    Some((out_orig, perm, right, push_stack_out, has_scope))
}

pub fn try_protect4(
    raw: &[Row],
    h_in: [HoleSpec; 2],
    h_out: [HoleSpec; 2],
    push_stack_in: &[u16],
    hole_mask: &[bool; NL],
) -> Option<Vec<Row>> {
    let (mut out_orig, _perm, right, push_stack_out, has_scope) =
        build_protect4_core(raw, h_in, h_out, push_stack_in, hole_mask)?;
    let [a, b] = [h_in[0].lane, h_in[1].lane];
    let [to0, to1] = [h_out[0].lane, h_out[1].lane];

    if to1 != b {
        out_orig.extend(swap_gates(b, to1));
    }
    out_orig.push([12, to1, NSCRATCH, NIL]);
    out_orig.push([4, NSCRATCH, NIL, NIL]);

    if to0 != a {
        out_orig.extend(swap_gates(a, to0));
    }
    out_orig.extend(right.iter().rev().copied());
    if has_scope {
        for &pb in &push_stack_out {
            out_orig.push([15, pb, NIL, NIL]);
        }
    }
    Some(out_orig)
}

#[inline]
fn hole_holds_mask(h: HoleSpec, q: &[u64], b: &[u64]) -> u64 {
    let l = h.lane as usize;
    match h.kind {
        HoleKind::P0 => !q[l],
        HoleKind::P1 => q[l],
        HoleKind::PcQubit { pred, neg } => {
            !(q[l] ^ q[pred as usize] ^ if neg { !0u64 } else { 0 })
        }
        HoleKind::PbBit { bit, neg } => {
            !(q[l] ^ b[bit as usize] ^ if neg { !0u64 } else { 0 })
        }
    }
}

fn collect_touched_cbits(ts: &T, s1: &[Row], s2: &[Row], extra: &[u16]) -> Vec<u16> {
    let mut cbits = Vec::with_capacity(64);
    cbits.extend_from_slice(&[768, NSCRATCH, 65500, 65490]);
    for &b in extra {
        if b < NIL { cbits.push(b); }
    }
    for &b in &ts.gstack {
        if b < NIL { cbits.push(b); }
    }
    for l in 0..NL {
        if ((ts.cbm[l / 64] >> (l % 64)) & 1) != 0 {
            if let Some((bi, _)) = ts.pb_bit(l) {
                if bi < NIL { cbits.push(bi); }
            }
        }
    }
    for &r in s1.iter().chain(s2.iter()) {
        match r[0] {
            3 | 4 | 5 => {
                if r[1] < NIL { cbits.push(r[1]); }
                if r[2] < NIL { cbits.push(r[2]); }
            }
            6 | 7 | 12 => {
                if r[2] < NIL { cbits.push(r[2]); }
            }
            8 | 9 => {
                if r[3] < NIL { cbits.push(r[3]); }
            }
            15 => {
                if r[1] < NIL { cbits.push(r[1]); }
            }
            _ => {}
        }
    }
    cbits.sort_unstable();
    cbits.dedup();
    cbits
}

pub fn sim_check_subcircuit_p0_a(raw_sub: &[Row], rep_sub: &[Row], a: u16, gstack: &[u16]) -> bool {
    let mut sd = 0x7331_CAFE_BEEF_9024u64 ^ ((a as u64) << 16) ^ (raw_sub.len() as u64);
    let mut q_init = vec![0u64; NQ];
    for l in 0..NL {
        if l != a as usize {
            q_init[l] = next_rng(&mut sd);
        }
    }
    let mut b_init = vec![0u64; 65536];
    for i in 0..65536 {
        b_init[i] = next_rng(&mut sd);
    }
    b_init[768] = !0u64;
    b_init[NSCRATCH as usize] = 0;
    let hs = next_rng(&mut sd);
    let (q1, b1, p1) = sim_with_init(raw_sub, &q_init, &b_init, gstack, hs);
    let (q2, b2, p2) = sim_with_init(rep_sub, &q_init, &b_init, gstack, hs);
    q1[..NL] == q2[..NL] && b1 == b2 && p1 == p2
}

pub fn pick_and_build(
    t_start: &T,
    t_end: &T,
    raw: &[Row],
) -> Option<(Vec<Row>, [HoleSpec; 2], [HoleSpec; 2])> {
    if t_start.non768 != 0 || t_end.non768 != 0 { return None; }
    let (pre_c, q_raw, post_c) = hoist_classical_ops(raw)?;
    let (t_qs_owned, t_qe_owned);
    let (t_qs, t_qe) = if pre_c.is_empty() && post_c.is_empty() {
        (t_start, t_end)
    } else {
        let mut ts = t_start.clone();
        for &r in &pre_c { ts.step(&r); }
        let mut te = ts.clone();
        for &r in &q_raw { te.step(&r); }
        t_qs_owned = ts;
        t_qe_owned = te;
        (&t_qs_owned, &t_qe_owned)
    };
    if t_qs.non768 != 0 || t_qe.non768 != 0 { return None; }

    let holes_in = collect_holes(t_qs);
    let holes_out = collect_holes(t_qe);
    let mut hole_mask = [false; NL];
    for h in &holes_in { hole_mask[h.lane as usize] = true; }
    for h in &holes_out { hole_mask[h.lane as usize] = true; }

    let mut pairs_tried = 0usize;
    for (i, &h0) in holes_in.iter().enumerate() {
        if h0.kind != HoleKind::P0 { continue; }
        for (j, &h1) in holes_in.iter().enumerate() {
            if i == j { continue; }
            if matches!(h1.kind, HoleKind::PcQubit { pred, .. } if pred == h0.lane) { continue; }
            pairs_tried += 1;
            if pairs_tried > 16 { return None; }

            let h_in = [h0, h1];
            let Some(h_out) = align_h_out(h_in, &holes_out) else { continue; };
            let Some(core_patched) = try_protect4(&q_raw, h_in, h_out, &t_qs.gstack, &hole_mask) else { continue; };

            let mut patched = Vec::with_capacity(pre_c.len() + core_patched.len() + post_c.len());
            patched.extend_from_slice(&pre_c);
            patched.extend_from_slice(&core_patched);
            patched.extend_from_slice(&post_c);

            // Self-Test 1: verify 0 qubit-naming no_P0 rows in patched and preserve P0 lanes at end
            let mut tp = t_start.clone();
            tp.disable_dup();
            let mut ok_t = true;
            for &r in &patched {
                for q in [qops(r).0, qops(r).1, qops(r).2] {
                    if q != NONE && q >= NL { ok_t = false; break; }
                }
                if !ok_t { break; }
                if named_arr(&r).1 != 0 && !tp.row_has_p0(&r) {
                    ok_t = false;
                    break;
                }
                tp.step(&r);
            }
            if !ok_t || tp.zr == [0; 10] {
                continue;
            }

            // Self-Test 2: Sparse zero-alloc exit-conditioned 64-shot exact equivalence
            let cbits = collect_touched_cbits(t_start, raw, &patched, &[]);
            let tmp_qe = if pre_c.is_empty() && post_c.is_empty() {
                None
            } else {
                let mut v = Vec::with_capacity(pre_c.len() + q_raw.len());
                v.extend_from_slice(&pre_c);
                v.extend_from_slice(&q_raw);
                Some(v)
            };
            let qe_slice: &[Row] = tmp_qe.as_deref().unwrap_or(raw);

            let (sim_ok, total_valid) = SIM_SCRATCH.with(|cell| {
                let mut sc = cell.borrow_mut();
                let SimScratch { ref mut b_init, ref mut b1, ref mut b2, ref mut hcnt } = *sc;
                let mut sd = 0x1234_5678_9ABC_DEF1u64;
                let mut total_valid = 0u32;
                let mut sim_ok = true;
                for _batch in 0..8 {
                    let (mut q_init, hs) = init_sim_state_sparse(t_start, &cbits, b_init, &mut sd);
                    for _adj in 0..2 {
                        let (q_qe, _) = sim_with_cbits(qe_slice, &q_init, b_init, &cbits, b1, hcnt, &t_start.gstack, hs);
                        let mut any_bad = false;
                        for &ho in &h_out {
                            let bad = !hole_holds_mask(ho, &q_qe, b1);
                            if bad != 0 {
                                if t_qs.is_p0(ho.lane as usize) || t_qs.is_p1(ho.lane as usize) || t_qs.pb_bit(ho.lane as usize).is_some() {
                                    if let HoleKind::PcQubit { pred, .. } = ho.kind {
                                        adjust_sim_lane(t_qs, &mut q_init, pred as usize, bad);
                                    }
                                } else {
                                    adjust_sim_lane(t_qs, &mut q_init, ho.lane as usize, bad);
                                }
                                any_bad = true;
                            }
                        }
                        if !any_bad { break; }
                    }
                    let (q_qe2, _) = sim_with_cbits(qe_slice, &q_init, b_init, &cbits, b2, hcnt, &t_start.gstack, hs);
                    let valid_mask = hole_holds_mask(h_out[0], &q_qe2, b2)
                        & hole_holds_mask(h_out[1], &q_qe2, b2);
                    if valid_mask == 0 {
                        if _batch >= 1 && total_valid == 0 { break; }
                        continue;
                    }
                    let (q1, p1) = sim_with_cbits(raw, &q_init, b_init, &cbits, b1, hcnt, &t_start.gstack, hs);
                    let (q2, p2) = sim_with_cbits(&patched, &q_init, b_init, &cbits, b2, hcnt, &t_start.gstack, hs);
                    for l in 0..NL {
                        if ((q1[l] ^ q2[l]) & valid_mask) != 0 {
                            eprintln!("p4_close conditioned sim_phase qubit {} mismatch!", l);
                            sim_ok = false;
                            break;
                        }
                    }
                    if !sim_ok { break; }
                    if ((p1 ^ p2) & valid_mask) != 0 {
                        eprintln!("p4_close conditioned sim_phase phase mismatch!");
                        sim_ok = false;
                        break;
                    }
                    for &bi in &cbits {
                        let k = bi as usize;
                        if ((b1[k] ^ b2[k]) & valid_mask) != 0 {
                            eprintln!("p4_close conditioned sim_phase cbit {} mismatch!", k);
                            sim_ok = false;
                            break;
                        }
                    }
                    if !sim_ok { break; }
                    total_valid += valid_mask.count_ones();
                    if total_valid >= 16 { break; }
                }
                (sim_ok, total_valid)
            });

            if !sim_ok || total_valid == 0 {
                continue;
            }

            return Some((patched, h_in, h_out));
        }
    }
    None
}

#[inline]
fn next_rng(sd: &mut u64) -> u64 {
    *sd ^= *sd << 13;
    *sd ^= *sd >> 7;
    *sd ^= *sd << 17;
    sd.wrapping_mul(0x2545F4914F6CDD1D)
}

fn init_sim_state_sparse(t_start: &T, cbits: &[u16], b_init: &mut [u64], sd: &mut u64) -> ([u64; NQ], u64) {
    let mut q_init = [0u64; NQ];
    let mut val_map: HashMap<u64, u64> = HashMap::new();
    for &bi in cbits {
        b_init[bi as usize] = next_rng(sd);
    }
    b_init[768] = !0u64;
    b_init[NSCRATCH as usize] = 0;
    for l in 0..NL {
        if t_start.is_p0(l) {
            q_init[l] = 0;
        } else if t_start.is_p1(l) {
            q_init[l] = !0u64;
        } else if let Some((bi, neg)) = t_start.pb_bit(l) {
            let bv = b_init[bi as usize];
            q_init[l] = if neg { !bv } else { bv };
        } else if t_start.st[l].len() == 1 {
            let h = t_start.st[l][0].1;
            if let Some(&v) = val_map.get(&h) {
                q_init[l] = v;
            } else if let Some(&v) = val_map.get(&(h ^ super::tracker::ONE)) {
                q_init[l] = !v;
            } else {
                let v = next_rng(sd);
                val_map.insert(h, v);
                q_init[l] = v;
            }
        } else if let Some((pred, neg)) = t_start.pc_partner(l) {
            let pv = if (pred as usize) < l { q_init[pred as usize] } else {
                let v = next_rng(sd);
                q_init[pred as usize] = v;
                v
            };
            q_init[l] = if neg { !pv } else { pv };
        } else if q_init[l] == 0 {
            q_init[l] = next_rng(sd);
        }
    }
    let hs = next_rng(sd);
    (q_init, hs)
}

#[allow(dead_code)]
fn hole_constrained(ts: &T, l: usize) -> bool {
    if l >= NL { return false; }
    if ts.is_p0(l) || ts.is_p1(l) || ts.pb_bit(l).is_some() || ts.pc_partner(l).is_some() { return true; }
    if (0..NL).any(|o| ts.pc_partner(o).map_or(false, |(pred, _)| pred as usize == l)) { return true; }
    if ts.st[l].len() == 1 {
        let h = ts.st[l][0].1;
        if (0..NL).any(|o| o != l && ts.st[o].len() == 1 && (ts.st[o][0].1 == h || ts.st[o][0].1 == (h ^ super::tracker::ONE))) {
            return true;
        }
    }
    false
}

fn adjust_sim_lane(ts: &T, q_init: &mut [u64; NQ], lu: usize, bad: u64) {
    if lu >= NL || bad == 0 { return; }
    if ts.is_p0(lu) || ts.is_p1(lu) || ts.pb_bit(lu).is_some() { return; }
    if ts.st[lu].len() == 1 {
        let h = ts.st[lu][0].1;
        for o in 0..NL {
            if ts.st[o].len() == 1 && (ts.st[o][0].1 == h || ts.st[o][0].1 == (h ^ super::tracker::ONE)) {
                q_init[o] ^= bad;
            }
        }
    } else {
        q_init[lu] ^= bad;
    }
}

fn verify_case_b(
    ts: &T,
    raw_slice: &[Row],
    hmrs_in: &[(u16, u16)],
    patched: &[Row],
    omitted_bit: Option<u16>,
    push_stack_out: &[u16],
) -> bool {
    let mut tp = ts.clone();
    tp.disable_dup();
    for &r in patched {
        for q in [qops(r).0, qops(r).1, qops(r).2] {
            if q != NONE && q >= NL { return false; }
        }
        if named_arr(&r).1 != 0 && !tp.row_has_p0(&r) {
            return false;
        }
        tp.step(&r);
    }
    for &(ql, _) in hmrs_in {
        if !tp.is_p0(ql as usize) { return false; }
    }
    if tp.zr == [0; 10] || tp.gstack != push_stack_out {
        return false;
    }

    let mut raw_plus_hmrs = Vec::with_capacity(raw_slice.len() + hmrs_in.len());
    raw_plus_hmrs.extend_from_slice(raw_slice);
    for &(ql, bl) in hmrs_in {
        raw_plus_hmrs.push([12, ql, bl, NIL]);
    }
    let extra: [u16; 1] = [omitted_bit.unwrap_or(NIL)];
    let cbits = collect_touched_cbits(ts, &raw_plus_hmrs, patched, &extra);

    SIM_SCRATCH.with(|cell| {
        let mut sc = cell.borrow_mut();
        let SimScratch { ref mut b_init, ref mut b1, ref mut b2, ref mut hcnt } = *sc;
        let mut sd = 0xA5A5_1234_5678_9BC3u64;
        let mut total_valid = 0u32;
        for _batch in 0..8 {
            let (mut q_init, hs) = init_sim_state_sparse(ts, &cbits, b_init, &mut sd);
            for _adj in 0..2 {
                let (q_try, _) = sim_with_cbits(raw_slice, &q_init, b_init, &cbits, b1, hcnt, &ts.gstack, hs);
                let mut any_bad = false;
                for &(ql, _) in hmrs_in {
                    let qu = ql as usize;
                    if q_try[qu] != 0 {
                        adjust_sim_lane(ts, &mut q_init, qu, q_try[qu]);
                        any_bad = true;
                    }
                }
                if !any_bad { break; }
            }
            let (q_raw_only, _) = sim_with_cbits(raw_slice, &q_init, b_init, &cbits, b1, hcnt, &ts.gstack, hs);
            let mut valid_mask = !0u64;
            for &(ql, _) in hmrs_in {
                valid_mask &= !q_raw_only[ql as usize];
            }
            if valid_mask == 0 {
                if _batch >= 1 && total_valid == 0 { break; }
                continue;
            }
            let (q1, p1) = sim_with_cbits(&raw_plus_hmrs, &q_init, b_init, &cbits, b1, hcnt, &ts.gstack, hs);
            let (q2, p2) = sim_with_cbits(patched, &q_init, b_init, &cbits, b2, hcnt, &ts.gstack, hs);
            for l in 0..NL {
                if ((q1[l] ^ q2[l]) & valid_mask) != 0 {
                    return false;
                }
            }
            if ((p1 ^ p2) & valid_mask) != 0 {
                return false;
            }
            for &bi in &cbits {
                if Some(bi) == omitted_bit { continue; }
                let k = bi as usize;
                if ((b1[k] ^ b2[k]) & valid_mask) != 0 {
                    return false;
                }
            }
            total_valid += valid_mask.count_ones();
            if total_valid >= 16 { break; }
        }
        total_valid > 0
    })
}

pub fn pick_and_build_case_b_pair(
    ts: &T,
    raw: &[Row],
    hmrs: &[(u16, u16)],
) -> Option<Vec<Row>> {
    if ts.non768 != 0 || hmrs.len() < 2 { return None; }
    let (pre_c, q_raw, post_c) = hoist_classical_ops(raw)?;
    if post_c.iter().any(|&r| hmrs.iter().any(|&(_, hb)| r[1] == hb || r[2] == hb)) {
        return None;
    }
    let mut t_qs = ts.clone();
    for &r in &pre_c { t_qs.step(&r); }
    if t_qs.non768 != 0 { return None; }

    let (q0, bit0) = hmrs[0];
    let second_idx = hmrs.iter().position(|&(ql, _)| ql != q0)?;
    let (q1, bit1) = hmrs[second_idx];
    let holes_in = collect_holes(&t_qs);

    let mut pairs_tried = 0usize;
    for (i, &ha) in holes_in.iter().enumerate() {
        if ha.kind != HoleKind::P0 { continue; }
        for (j, &hb) in holes_in.iter().enumerate() {
            if i == j { continue; }
            if matches!(hb.kind, HoleKind::PcQubit { pred, .. } if pred == ha.lane) { continue; }
            pairs_tried += 1;
            if pairs_tried > 16 { return None; }
            let h_in = [ha, hb];
            let (a, b) = (ha.lane, hb.lane);

            let ((to0, b_to0), (to1, b_to1)) = if (q0 == a && q1 == b) || (q0 == b && q1 == a) {
                if q0 == a { ((q0, bit0), (q1, bit1)) } else { ((q1, bit1), (q0, bit0)) }
            } else if q0 == a {
                ((q0, bit0), (q1, bit1))
            } else if q1 == a {
                ((q1, bit1), (q0, bit0))
            } else if q0 == b {
                ((q1, bit1), (q0, bit0))
            } else {
                ((q0, bit0), (q1, bit1))
            };

            let mut hole_mask = [false; NL];
            for h in &holes_in { hole_mask[h.lane as usize] = true; }
            for &(ql, _) in hmrs { hole_mask[ql as usize] = true; }

            let h_out = [HoleSpec { lane: to0, kind: HoleKind::P0 }, HoleSpec { lane: to1, kind: HoleKind::P0 }];
            let Some((core, _perm, _right, push_stack_out, has_scope)) =
                build_protect4_core(&q_raw, h_in, h_out, &t_qs.gstack, &hole_mask) else { continue; };

            let mut patched = Vec::with_capacity(pre_c.len() + core.len() + post_c.len() + 16);
            patched.extend_from_slice(&pre_c);
            patched.extend_from_slice(&core);
            if to1 != b { patched.extend(swap_gates(b, to1)); }
            patched.push([12, to1, b_to1, NIL]);
            if to0 != a { patched.extend(swap_gates(a, to0)); }
            patched.push([12, to0, b_to0, NIL]);
            for (idx, &(qe, be)) in hmrs.iter().enumerate() {
                if idx == 0 || idx == second_idx { continue; }
                patched.push([12, qe, be, NIL]);
            }
            patched.extend_from_slice(&post_c);
            if has_scope {
                for &pb in &push_stack_out { patched.push([15, pb, NIL, NIL]); }
            }

            if verify_case_b(ts, raw, hmrs, &patched, None, &push_stack_out) {
                return Some(patched);
            }
        }
    }
    None
}

pub fn pick_and_build_case_b_single(
    ts: &T,
    raw_slice: &[Row],
    q0: u16,
    bit0: u16,
    h2_cands: &[HoleSpec],
) -> Option<Vec<Row>> {
    if ts.non768 != 0 || h2_cands.is_empty() { return None; }
    let (pre_c, q_raw, post_c) = hoist_classical_ops(raw_slice)?;
    if post_c.iter().any(|&r| r[1] == bit0 || r[2] == bit0) {
        return None;
    }
    let mut t_qs = ts.clone();
    for &r in &pre_c { t_qs.step(&r); }
    if t_qs.non768 != 0 { return None; }

    let holes_in = collect_holes(&t_qs);
    let mut pairs_tried = 0usize;
    for (i, &ha) in holes_in.iter().enumerate() {
        if ha.kind != HoleKind::P0 { continue; }
        for (j, &hb) in holes_in.iter().enumerate() {
            if i == j { continue; }
            if matches!(hb.kind, HoleKind::PcQubit { pred, .. } if pred == ha.lane) { continue; }
            pairs_tried += 1;
            if pairs_tried > 12 { return None; }
            let h_in = [ha, hb];
            let (a, b) = (ha.lane, hb.lane);

            for &h2 in h2_cands {
                if h2.lane == q0 { continue; }
                if matches!(h2.kind, HoleKind::PcQubit { pred, .. } if pred == q0) { continue; }
                if !(q0 == a || (q0 != b && h2.lane != a)) { continue; }

                let mut hole_mask = [false; NL];
                for h in &holes_in { hole_mask[h.lane as usize] = true; }
                hole_mask[q0 as usize] = true;
                hole_mask[h2.lane as usize] = true;
                if let HoleKind::PcQubit { pred, .. } = h2.kind { hole_mask[pred as usize] = true; }

                let h_out = [HoleSpec { lane: q0, kind: HoleKind::P0 }, h2];
                let Some((core, _perm, _right, push_stack_out, has_scope)) =
                    build_protect4_core(&q_raw, h_in, h_out, &t_qs.gstack, &hole_mask) else { continue; };

                let mut patched = Vec::with_capacity(pre_c.len() + core.len() + post_c.len() + 16);
                patched.extend_from_slice(&pre_c);
                patched.extend_from_slice(&core);
                if q0 == a {
                    if h2.lane != b { patched.extend(swap_gates(b, h2.lane)); }
                    if h2.kind == HoleKind::P0 {
                        patched.push([12, h2.lane, bit0, NIL]);
                    } else {
                        patched.push([12, h2.lane, NSCRATCH, NIL]);
                        patched.push([4, NSCRATCH, NIL, NIL]);
                        patched.push([12, a, bit0, NIL]);
                        patched.extend(prep_gates_for(h2).into_iter().rev());
                    }
                } else {
                    if h2.lane != b { patched.extend(swap_gates(b, h2.lane)); }
                    patched.push([12, h2.lane, bit0, NIL]);
                    patched.extend(swap_gates(a, q0));
                    patched.extend(prep_gates_for(h2).into_iter().rev());
                }
                patched.extend_from_slice(&post_c);
                if has_scope {
                    for &pb in &push_stack_out { patched.push([15, pb, NIL, NIL]); }
                }

                if verify_case_b(ts, raw_slice, &[(q0, bit0)], &patched, None, &push_stack_out) {
                    return Some(patched);
                }
            }
        }
    }
    None
}
