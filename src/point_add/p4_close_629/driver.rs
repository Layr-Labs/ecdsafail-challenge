#![allow(dead_code, unused)]
use std::collections::{BinaryHeap, HashMap};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::time::Instant;

use super::protect4::{
    collect_holes, is_hard_barrier, pick_and_build, pick_and_build_case_b_pair,
    pick_and_build_case_b_single, qops, sim_check_subcircuit_p0_a, HoleKind, HoleSpec,
};
use super::tracker::{and, named_arr, Row, NIL, NL, ONE, T};

#[allow(dead_code)]
#[inline(always)]
fn zr_count(t: &T) -> u32 {
    let mut c = 0u32;
    for w in 0..10 { c += t.zr[w].count_ones(); }
    c
}

#[inline(always)]
fn pick_dead_scratch(mask: u8) -> Option<u16> {
    if (mask & 1) != 0 { Some(65534) }
    else if (mask & 2) != 0 { Some(65500) }
    else if (mask & 4) != 0 { Some(65490) }
    else { None }
}

#[inline(always)]
fn has_valid_in_pair(t: &T) -> bool {
    if t.non768 != 0 { return false; }
    let mut zr_cnt = 0u32;
    let mut other_fast = 0u64;
    let mut dup_any = 0u64;
    for w in 0..10 {
        zr_cnt += t.zr[w].count_ones();
        other_fast |= t.on[w] | t.cbm[w];
        dup_any |= t.dupm[w];
    }
    if zr_cnt == 0 { return false; }
    if zr_cnt >= 2 || other_fast != 0 { return true; }
    if dup_any == 0 { return false; }
    let hs = collect_holes(t);
    for (i, &h0) in hs.iter().enumerate() {
        if h0.kind != HoleKind::P0 { continue; }
        for (j, &h1) in hs.iter().enumerate() {
            if i == j { continue; }
            if !matches!(h1.kind, HoleKind::PcQubit { pred, .. } if pred == h0.lane) {
                return true;
            }
        }
    }
    false
}

#[inline(always)]
fn has_valid_out_candidate(t: &T) -> bool {
    if t.non768 != 0 || t.zr == [0; 10] { return false; }
    let mut cnt = 0u32;
    for w in 0..10 {
        cnt += (t.zr[w] | t.on[w] | t.dupm[w] | t.cbm[w]).count_ones();
    }
    cnt >= 2
}



#[inline(always)]
fn plain_self_inv_key(r: Row) -> Option<(u16, u16, u16, u16)> {
    match r[0] {
        6 => Some((6, r[1], r[2], 0)),
        7 => Some((7, r[1], r[2], 0)),
        8 => Some((8, r[1], r[2], r[3])),
        9 => Some((9, r[1].min(r[2]), r[1].max(r[2]), r[3])),
        13 => Some((13, r[1].min(r[2]), r[1].max(r[2]), r[3])),
        _ => None,
    }
}

fn cancel_plain_self_inverse(mut rows: Vec<Row>) -> (Vec<Row>, usize) {
    let mut w = 0usize;
    let mut cancelled = 0usize;
    for i in 0..rows.len() {
        let r = rows[i];
        if let Some(k) = plain_self_inv_key(r) {
            if w > 0 && plain_self_inv_key(rows[w - 1]) == Some(k) {
                w -= 1;
                cancelled += 2;
                continue;
            }
        }
        rows[w] = r;
        w += 1;
    }
    rows.truncate(w);
    rows.shrink_to_fit();
    (rows, cancelled)
}

fn norm768_only(mut rows: Vec<Row>, init_non768: u32) -> (Vec<Row>, usize) {
    let mut gstack: Vec<u16> = Vec::with_capacity(16);
    let mut non768 = init_non768;
    let mut norm768 = 0usize;
    for r in &mut rows {
        match r[0] {
            15 => {
                gstack.push(r[1]);
                if r[1] != 768 {
                    non768 += 1;
                }
            }
            16 => {
                if let Some(b) = gstack.pop() {
                    if b != 768 && non768 > 0 {
                        non768 -= 1;
                    }
                }
            }
            6 if non768 == 0 && (r[1] as usize) < NL && r[2] == 768 => {
                norm768 += 1;
                *r = [6, r[1], NIL, NIL];
            }
            _ => {}
        }
    }
    (rows, norm768)
}

fn cancel_p0_antiwrappers(
    rows: Vec<Row>,
    t_start: &T,
    m2_bits: &HashMap<u16, usize>,
) -> (Vec<Row>, usize, usize) {
    let n = rows.len();
    let mut t = t_start.clone();
    t.disable_dup();
    let mut pending_p0_x: [Option<usize>; NL] = [None; NL];
    let mut buf: Vec<Row> = Vec::with_capacity(n);
    let mut killed: Vec<bool> = Vec::with_capacity(n);
    let mut cancelled = 0usize;
    let mut zdrop = 0usize;

    for r in rows {
        if r[0] == 15 {
            if r[1] != 768 && t.non768 == 0 {
                pending_p0_x = [None; NL];
            }
            t.step(&r);
            buf.push(r);
            killed.push(false);
            continue;
        }
        if r[0] == 16 {
            let was_non768 = t.non768;
            t.step(&r);
            if was_non768 > 0 && t.non768 == 0 {
                pending_p0_x = [None; NL];
            }
            buf.push(r);
            killed.push(false);
            continue;
        }
        if t.non768 == 0 {
            if r[0] == 12 && (r[1] as usize) < NL && m2_bits.contains_key(&r[2]) && t.is_p0(r[1] as usize) {
                zdrop += 1;
                continue;
            }
            if r[0] == 6 && (r[1] as usize) < NL && (r[2] == NIL || r[2] == 768) {
                let q = r[1] as usize;
                let xn = [6, q as u16, NIL, NIL];
                if let Some(prev_idx) = pending_p0_x[q] {
                    killed[prev_idx] = true;
                    pending_p0_x[q] = None;
                    cancelled += 2;
                    t.set(q, 0);
                } else if t.is_p0(q) {
                    let pos = buf.len();
                    buf.push(xn);
                    killed.push(false);
                    pending_p0_x[q] = Some(pos);
                    t.step(&xn);
                } else {
                    buf.push(xn);
                    killed.push(false);
                    t.step(&xn);
                }
                continue;
            }
        }
        if (matches!(r[0], 3 | 4 | 5) && r[1] == 768) || (r[0] == 12 && r[2] == 768) {
            pending_p0_x = [None; NL];
        }
        let (nm, cnt) = named_arr(&r);
        for k in 0..cnt {
            if nm[k] < NL {
                pending_p0_x[nm[k]] = None;
            }
        }
        t.step(&r);
        buf.push(r);
        killed.push(false);
    }

    if cancelled == 0 {
        return (buf, 0, zdrop);
    }
    let mut out: Vec<Row> = Vec::with_capacity(buf.len() - cancelled);
    for (i, r) in buf.into_iter().enumerate() {
        if !killed[i] {
            out.push(r);
        }
    }
    (out, cancelled, zdrop)
}

fn scan_uncov_and_cands(
    rows: &[Row],
    t_start: &T,
) -> (T, Vec<usize>, [u64; 10], [usize; NL], Option<usize>, Vec<(usize, usize, u16)>) {
    let mut t_scan = t_start.clone();
    t_scan.disable_dup();
    let mut uncov_rows: Vec<usize> = Vec::new();
    let mut active_mask = [0u64; 10];
    let mut s_pos = [0usize; NL];
    let mut last_ok: Option<usize> = None;
    let mut cands: Vec<(usize, usize, u16)> = Vec::new();
    for (pos, &emitted) in rows.iter().enumerate() {
        let (nm, nm_cnt) = named_arr(&emitted);
        let safe_pt = t_scan.non768 == 0 && t_scan.zr != [0; 10];
        if safe_pt {
            last_ok = Some(pos);
        }
        for ki in 0..nm_cnt {
            let l = nm[ki];
            let (w, bit) = (l / 64, 1u64 << (l % 64));
            if (active_mask[w] & bit) != 0 {
                active_mask[w] &= !bit;
                let s = s_pos[l];
                if let Some(e) = last_ok {
                    if e >= s + 8 {
                        cands.push((s, e, l as u16));
                    }
                }
            }
        }
        if safe_pt {
            for w in 0..10 {
                let mut newly = t_scan.on[w] & !active_mask[w];
                while newly != 0 {
                    let b = newly.trailing_zeros() as usize;
                    newly &= newly - 1;
                    let l = w * 64 + b;
                    if l < NL && !(0..nm_cnt).any(|ki| nm[ki] == l) {
                        active_mask[w] |= 1u64 << b;
                        s_pos[l] = pos;
                    }
                }
            }
        }
        if nm_cnt != 0 && !t_scan.row_has_p0(&emitted) {
            uncov_rows.push(pos);
        }
        t_scan.step(&emitted);
    }
    (t_scan, uncov_rows, active_mask, s_pos, last_ok, cands)
}

fn collect_h2_cands(t: &T, q0: u16) -> Vec<HoleSpec> {
    if t.non768 != 0 { return Vec::new(); }
    collect_holes(t)
        .into_iter()
        .filter(|h| h.lane != q0 && !matches!(h.kind, HoleKind::PcQubit { pred, .. } if pred == q0))
        .collect()
}

fn compute_dead_after_cz(rows: &[Row], init_non768: u32, m2_bits: &HashMap<u16, usize>) -> (Vec<bool>, Vec<u8>) {
    let n = rows.len();
    let mut non768_at = vec![0u32; n];
    let mut gstack: Vec<u16> = Vec::new();
    let mut n768 = init_non768;
    for i in 0..n {
        non768_at[i] = n768;
        let r = rows[i];
        if r[0] == 15 {
            gstack.push(r[1]);
            if r[1] != 768 { n768 += 1; }
        } else if r[0] == 16 {
            if let Some(b) = gstack.pop() {
                if b != 768 && n768 > 0 { n768 -= 1; }
            }
        }
    }

    let mut bit_live = vec![true; 65536];
    bit_live[65490] = false;
    bit_live[65500] = false;
    bit_live[65534] = false;
    for &b in m2_bits.keys() {
        bit_live[b as usize] = false;
    }

    let mut dead_after = vec![false; n];
    let mut scratch_dead = vec![0u8; n];
    for i in (0..n).rev() {
        let r = rows[i];
        if r[0] == 9 && r[3] != NIL {
            dead_after[i] = !bit_live[r[3] as usize];
        }
        if non768_at[i] == 0 {
            if r[0] == 12 && r[2] != NIL {
                bit_live[r[2] as usize] = false;
            } else if matches!(r[0], 4 | 5) && r[2] == NIL {
                bit_live[r[1] as usize] = false;
            }
        }
        match r[0] {
            6 | 7 => {
                if r[2] != NIL { bit_live[r[2] as usize] = true; }
            }
            8 | 9 => {
                if r[3] != NIL { bit_live[r[3] as usize] = true; }
            }
            15 => {
                bit_live[r[1] as usize] = true;
            }
            3 => {
                bit_live[r[1] as usize] = true;
                if r[2] != NIL { bit_live[r[2] as usize] = true; }
            }
            4 | 5 => {
                if non768_at[i] != 0 || r[2] != NIL {
                    bit_live[r[1] as usize] = true;
                }
                if r[2] != NIL { bit_live[r[2] as usize] = true; }
            }
            _ => {}
        }
        scratch_dead[i] = (!bit_live[65534] as u8)
            | ((!bit_live[65500] as u8) << 1)
            | ((!bit_live[65490] as u8) << 2);
    }
    (dead_after, scratch_dead)
}

fn fused_prepass(
    n_orig: usize,
    rows1: Vec<Row>,
    mut cancel1: usize,
    pre_ed0: bool,
    dead_after: Vec<bool>,
    scratch_dead: Vec<u8>,
    t_start: &T,
    m2_bits: &HashMap<u16, usize>,
    allow_zdrop: bool,
    pi: usize,
    lab: &str,
) -> (Vec<Row>, bool, Option<T>, usize, usize, usize, usize, Option<(Vec<bool>, Vec<u8>)>) {
    let mut t_scan = t_start.clone();
    t_scan.disable_dup();
    let mut stage1: Vec<Row> = Vec::with_capacity(rows1.len());
    let mut uncov_rows: Vec<usize> = Vec::new();
    let mut active_mask = [0u64; 10];
    let mut s_pos = [0usize; NL];
    let mut last_ok: Option<usize> = None;
    let mut cands: Vec<(usize, usize, u16)> = Vec::new();
    let mut zdrop_cnt = 0usize;
    let mut gidney_cnt = 0usize;

    let mut idx = 0usize;
    let n1 = rows1.len();
    while idx < n1 {
        let r = rows1[idx];
        if t_scan.non768 == 0 {
            let zctrl = match r[0] {
                8 => (r[1] as usize) < NL && t_scan.is_p0(r[1] as usize),
                9 => ((r[1] as usize) < NL && t_scan.is_p0(r[1] as usize))
                    || ((r[2] as usize) < NL && t_scan.is_p0(r[2] as usize)),
                7 => (r[1] as usize) < NL && t_scan.is_p0(r[1] as usize),
                12 => (r[1] as usize) < NL && t_scan.is_p0(r[1] as usize) && m2_bits.contains_key(&r[2]),
                13 => ((r[1] as usize) < NL && t_scan.is_p0(r[1] as usize))
                    || ((r[2] as usize) < NL && t_scan.is_p0(r[2] as usize)),
                _ => false,
            };
            if zctrl && (r[0] == 12 || allow_zdrop) {
                zdrop_cnt += 1;
                idx += 1;
                continue;
            }
        }

        let mut step_len = 1usize;
        let mut emitted = r;
        if idx + 1 < n1
            && t_scan.non768 == 0
            && r[0] == 12
            && rows1[idx + 1][0] == 9
            && r[2] != NIL
            && r[2] == rows1[idx + 1][3]
            && dead_after[idx + 1]
        {
            let (t_lane, a_lane, b_lane) = (r[1], rows1[idx + 1][1], rows1[idx + 1][2]);
            if (t_lane as usize) < NL
                && (a_lane as usize) < NL
                && (b_lane as usize) < NL
                && a_lane != b_lane
                && a_lane != t_lane
                && b_lane != t_lane
                && t_scan.val(t_lane as usize) == and(t_scan.val(a_lane as usize), t_scan.val(b_lane as usize))
            {
                emitted = [13, a_lane, b_lane, t_lane];
                step_len = 2;
                gidney_cnt += 1;
            }
        }

        let pos = stage1.len();
        let (nm, nm_cnt) = named_arr(&emitted);
        let safe_pt = t_scan.non768 == 0 && t_scan.zr != [0; 10];
        if safe_pt {
            last_ok = Some(pos);
        }

        for ki in 0..nm_cnt {
            let l = nm[ki];
            let (w, bit) = (l / 64, 1u64 << (l % 64));
            if (active_mask[w] & bit) != 0 {
                active_mask[w] &= !bit;
                let s = s_pos[l];
                if let Some(e) = last_ok {
                    if e >= s + 8 {
                        cands.push((s, e, l as u16));
                    }
                }
            }
        }

        if safe_pt {
            for w in 0..10 {
                let mut newly = t_scan.on[w] & !active_mask[w];
                while newly != 0 {
                    let b = newly.trailing_zeros() as usize;
                    newly &= newly - 1;
                    let l = w * 64 + b;
                    if l < NL && !(0..nm_cnt).any(|ki| nm[ki] == l) {
                        active_mask[w] |= 1u64 << b;
                        s_pos[l] = pos;
                    }
                }
            }
        }

        if nm_cnt != 0 && !t_scan.row_has_p0(&emitted) {
            uncov_rows.push(pos);
        }
        t_scan.step(&emitted);
        stage1.push(emitted);
        idx += step_len;
    }

    if zdrop_cnt > 0 || gidney_cnt > 0 {
        let (stage1b, cx2, zd2) = cancel_p0_antiwrappers(stage1, t_start, m2_bits);
        zdrop_cnt += zd2;
        if cx2 > 0 || zd2 > 0 {
            let (stage1c, cc2) = cancel_plain_self_inverse(stage1b);
            cancel1 += cx2 + cc2;
            stage1 = stage1c;
            let (ts2, uv2, am2, sp2, lo2, cd2) = scan_uncov_and_cands(&stage1, t_start);
            t_scan = ts2;
            uncov_rows = uv2;
            active_mask = am2;
            s_pos = sp2;
            last_ok = lo2;
            cands = cd2;
        } else {
            stage1 = stage1b;
        }
    }

    let edited_pre = pre_ed0 || cancel1 > 0 || zdrop_cnt > 0 || gidney_cnt > 0;
    if uncov_rows.is_empty() {
        return (stage1, edited_pre, Some(t_scan), cancel1, zdrop_cnt, gidney_cnt, 0, None);
    }

    if t_scan.non768 == 0 && t_scan.zr != [0; 10] {
        last_ok = Some(stage1.len());
    }
    if let Some(e) = last_ok {
        for w in 0..10 {
            let mut m = active_mask[w];
            while m != 0 {
                let b = m.trailing_zeros() as usize;
                m &= m - 1;
                let l = w * 64 + b;
                if l < NL {
                    let s = s_pos[l];
                    if e >= s + 8 {
                        cands.push((s, e, l as u16));
                    }
                }
            }
        }
    }

    let mut wrapped = 0usize;
    let mut covered_uncov = 0usize;
    let stage2 = if !cands.is_empty() {
        cands.sort_unstable_by_key(|&(s, e, _)| (s, std::cmp::Reverse(e)));
        let mut heap: BinaryHeap<(usize, usize, u16)> = BinaryHeap::new();
        let mut cand_idx = 0usize;
        let mut covered_until = 0usize;
        let mut events: Vec<(usize, bool, u16)> = Vec::new();

        for (ui, &u) in uncov_rows.iter().enumerate() {
            if u < covered_until { continue; }
            while cand_idx < cands.len() && cands[cand_idx].0 <= u {
                let (s, e, l) = cands[cand_idx];
                cand_idx += 1;
                if e > u { heap.push((e, s, l)); }
            }
            while let Some(&(e, _, _)) = heap.peek() {
                if e <= u { heap.pop(); } else { break; }
            }
            if let Some((e, s, l)) = heap.pop() {
                let end_ui = uncov_rows.partition_point(|&x| x < e);
                let cnt = end_ui - ui;
                if cnt >= 4 {
                    events.push((s, true, l));
                    events.push((e, false, l));
                    wrapped += 1;
                    covered_uncov += cnt;
                    covered_until = e;
                }
            }
        }

        if wrapped > 0 {
            events.sort_unstable_by_key(|&(pos, is_open, l)| (pos, !is_open, l));
            let mut out: Vec<Row> = Vec::with_capacity(stage1.len() + events.len());
            let mut ev_idx = 0usize;
            for i in 0..stage1.len() {
                while ev_idx < events.len() && events[ev_idx].0 == i {
                    out.push([6, events[ev_idx].2, NIL, NIL]);
                    ev_idx += 1;
                }
                out.push(stage1[i]);
            }
            while ev_idx < events.len() {
                out.push([6, events[ev_idx].2, NIL, NIL]);
                ev_idx += 1;
            }
            let (out2, _cancel2) = cancel_plain_self_inverse(out);
            out2
        } else {
            stage1
        }
    } else {
        stage1
    };

    eprintln!(
        "[p4_close] piece {:02} ({}): prepass {}->{} (cancel={}, zdrop={}, gidney={}, p1_wrap={}, cov={}/{})",
        pi, lab, n_orig, stage2.len(), cancel1, zdrop_cnt, gidney_cnt, wrapped, covered_uncov, uncov_rows.len()
    );
    let ds_opt = if cancel1 == 0 && !edited_pre && wrapped == 0 && zdrop_cnt == 0 && gidney_cnt == 0 {
        Some((dead_after, scratch_dead))
    } else {
        None
    };
    (stage2, edited_pre || wrapped > 0, None, cancel1, zdrop_cnt, gidney_cnt, wrapped, ds_opt)
}

#[inline(always)]
fn row_touches_bit(r: &Row, bit: u16) -> bool {
    match r[0] {
        3 | 4 | 5 => r[1] == bit || r[2] == bit,
        6 | 7 | 12 => r[2] == bit,
        8 | 9 => r[3] == bit,
        15 => r[1] == bit,
        _ => false,
    }
}

#[inline(always)]
fn row_writes_lane(r: &Row, lane: u16) -> bool {
    match r[0] {
        13 | 14 => r[3] == lane,
        8 | 10 => r[2] == lane || (r[0] == 10 && r[1] == lane),
        6 | 11 | 12 => r[1] == lane,
        2 => r[2] == lane,
        _ => false,
    }
}

fn try_barenco_borrow(
    rows: &[Row],
    i: usize,
    t_cur: &T,
    m2_bits: &HashMap<u16, usize>,
) -> Option<(usize, Vec<Row>)> {
    if t_cur.non768 != 0 { return None; }
    let r = rows[i];
    if r[0] != 13 { return None; }
    let (p, q, a) = (r[1], r[2], r[3]);
    if (a as usize) >= NL || !t_cur.is_p0(a as usize) { return None; }
    if p == q || p == a || q == a { return None; }

    let n = rows.len();
    let lim = (i + 512).min(n);
    let mut b_gstack = t_cur.gstack.clone();
    for k in (i + 1)..lim {
        let rk = rows[k];
        if rk[0] == 15 {
            if rk[1] != 768 { return None; }
            b_gstack.push(768);
            continue;
        }
        if rk[0] == 16 {
            if b_gstack.pop() != Some(768) { return None; }
            continue;
        }
        if rk[0] == 12 {
            if (rk[1] as usize) >= NL
                || rk[1] == a
                || rk[1] == p
                || rk[1] == q
                || !m2_bits.contains_key(&rk[2])
                || b_gstack != t_cur.gstack
            {
                return None;
            }
            continue;
        }
        if matches!(rk[0], 1 | 2 | 10 | 11 | 14 | 17 | 18) {
            return None;
        }
        if matches!(rk[0], 3 | 4 | 5) && rk[1] == 768 {
            return None;
        }
        if rk[0] == 13 && rk[3] == a && ((rk[1] == p && rk[2] == q) || (rk[1] == q && rk[2] == p)) {
            if b_gstack != t_cur.gstack {
                return None;
            }
            let mut post_hmrs: Vec<Row> = Vec::new();
            let mut hmr_indices: Vec<usize> = Vec::new();
            for idx in (i + 1)..k {
                let rr = rows[idx];
                if rr[0] == 12 {
                    let ql = rr[1];
                    let bit = rr[2];
                    if post_hmrs.iter().any(|h| h[1] == ql || h[2] == bit) {
                        return None;
                    }
                    let clean_after = rows[(idx + 1)..=k].iter().all(|rq| {
                        let (nm, cnt) = named_arr(rq);
                        !(0..cnt).any(|m| nm[m] == ql as usize) && !row_touches_bit(rq, bit)
                    });
                    if !clean_after {
                        return None;
                    }
                    post_hmrs.push(rr);
                    hmr_indices.push(idx);
                }
            }
            let mut unitary_orig: Vec<Row> = Vec::with_capacity((k - i + 1) - post_hmrs.len());
            let mut expanded: Vec<Row> = Vec::with_capacity((k - i) * 2 + post_hmrs.len());
            if !post_hmrs.is_empty() {
                unitary_orig.push(rows[i]);
            }
            for idx in (i + 1)..k {
                let rr = rows[idx];
                if rr[0] == 12 {
                    continue;
                }
                if !post_hmrs.is_empty() {
                    unitary_orig.push(rr);
                }
                let w = match rr[0] {
                    13 => rr[3],
                    8 => rr[2],
                    6 | 12 => rr[1],
                    _ => NIL,
                };
                if w == p || w == q || w == a {
                    return None;
                }
                let (nm, cnt) = named_arr(&rr);
                let touches_a = (0..cnt).any(|m| nm[m] == a as usize);
                if !touches_a {
                    expanded.push(rr);
                    continue;
                }
                let hmr_free = |cand: u16| !post_hmrs.iter().any(|h| h[1] == cand);
                match rr[0] {
                    8 if rr[3] == NIL && rr[1] == a && rr[2] != p && rr[2] != q && rr[2] != a => {
                        expanded.push([13, p, q, rr[2]]);
                    }
                    7 if rr[1] == a => {
                        expanded.push([9, p, q, rr[2]]);
                    }
                    9 if rr[3] == NIL && (rr[1] == a || rr[2] == a) => {
                        let other = if rr[1] == a { rr[2] } else { rr[1] };
                        if other == p || other == q || other == a { return None; }
                        let d = (0..NL as u16)
                            .find(|&w| w != a && w != p && w != q && w != other && hmr_free(w) && !t_cur.is_p0(w as usize))
                            .or_else(|| (0..NL as u16).find(|&w| w != a && w != p && w != q && w != other && hmr_free(w)))?;
                        expanded.push([13, p, q, d]);
                        expanded.push([9, d, other, NIL]);
                        expanded.push([13, p, q, d]);
                        expanded.push([9, d, other, NIL]);
                    }
                    13 if rr[1] == a || rr[2] == a => {
                        let other = if rr[1] == a { rr[2] } else { rr[1] };
                        let dst = rr[3];
                        if other == p || other == q || dst == p || dst == q || dst == a {
                            return None;
                        }
                        let d = (0..NL as u16)
                            .find(|&w| w != a && w != p && w != q && w != other && w != dst && hmr_free(w) && !t_cur.is_p0(w as usize))
                            .or_else(|| (0..NL as u16).find(|&w| w != a && w != p && w != q && w != other && w != dst && hmr_free(w)))?;
                        expanded.push([13, p, q, d]);
                        expanded.push([13, d, other, dst]);
                        expanded.push([13, p, q, d]);
                        expanded.push([13, d, other, dst]);
                    }
                    _ => return None,
                }
            }
            if !post_hmrs.is_empty() {
                unitary_orig.push(rows[k]);
                if !sim_check_subcircuit_p0_a(&unitary_orig, &expanded, a, &t_cur.gstack) {
                    return None;
                }
                expanded.extend_from_slice(&post_hmrs);
            } else if !sim_check_subcircuit_p0_a(&rows[i..=k], &expanded, a, &t_cur.gstack) {
                return None;
            }
            return Some((k, expanded));
        }
    }
    None
}

fn try_p1_const_specialize(rows: &[Row], i: usize, t_cur: &T) -> Option<(usize, Vec<Row>)> {
    if t_cur.non768 != 0 { return None; }
    let r = rows[i];
    if r[0] != 6 || r[2] != NIL { return None; }
    let a = r[1];
    if (a as usize) >= NL || !t_cur.is_p0(a as usize) { return None; }

    let n = rows.len();
    let lim = (i + 4096).min(n);
    let mut b_gstack = t_cur.gstack.clone();
    for k in (i + 1)..lim {
        let rk = rows[k];
        if rk[0] == 15 {
            if rk[1] != 768 { return None; }
            b_gstack.push(768);
            continue;
        }
        if rk[0] == 16 {
            if b_gstack.pop() != Some(768) { return None; }
            continue;
        }
        if matches!(rk[0], 1 | 2 | 10 | 11 | 12 | 14 | 17 | 18) {
            return None;
        }
        if matches!(rk[0], 3 | 4 | 5) && rk[1] == 768 {
            return None;
        }
        if rk[0] == 6 && rk[1] == a && rk[2] == NIL && b_gstack == t_cur.gstack {
            let mut specialized: Vec<Row> = Vec::with_capacity(k - i);
            for &rr in &rows[(i + 1)..k] {
                let (nm, cnt) = named_arr(&rr);
                if !(0..cnt).any(|m| nm[m] == a as usize) {
                    specialized.push(rr);
                    continue;
                }
                match rr[0] {
                    13 if (rr[1] == a || rr[2] == a) && rr[3] != a && rr[1] != rr[2] => {
                        let other = if rr[1] == a { rr[2] } else { rr[1] };
                        if other == rr[3] { return None; }
                        specialized.push([8, other, rr[3], NIL]);
                    }
                    8 if rr[1] == a && rr[2] != a => {
                        specialized.push([6, rr[2], rr[3], NIL]);
                    }
                    9 if (rr[1] == a || rr[2] == a) && rr[1] != rr[2] => {
                        let other = if rr[1] == a { rr[2] } else { rr[1] };
                        specialized.push([7, other, rr[3], NIL]);
                    }
                    _ => return None,
                }
            }
            if !sim_check_subcircuit_p0_a(&rows[i..=k], &specialized, a, &t_cur.gstack) {
                return None;
            }
            return Some((k, specialized));
        }
        if row_writes_lane(&rk, a) {
            return None;
        }
    }
    None
}

fn remap_lane_in_row(mut r: Row, from: u16, to: u16) -> Option<Row> {
    match r[0] {
        6 | 7 => {
            if r[1] == from { r[1] = to; }
        }
        8 | 9 => {
            if r[1] == from { r[1] = to; }
            if r[2] == from { r[2] = to; }
        }
        13 => {
            if r[1] == from { r[1] = to; }
            if r[2] == from { r[2] = to; }
            if r[3] == from { r[3] = to; }
        }
        3 | 4 | 5 | 15 | 16 => {}
        _ => return None,
    }
    Some(r)
}

fn try_dirty_ancilla_retarget(rows: &[Row], i: usize, t_cur: &T) -> Option<(usize, Vec<Row>)> {
    if t_cur.non768 != 0 { return None; }
    let p0s = t_cur.p0_lanes();
    if p0s.is_empty() { return None; }
    let n = rows.len();
    let lim = (i + 8192).min(n);

    for &a in &p0s {
        let mut b_gstack = t_cur.gstack.clone();
        let mut last_touch: Option<usize> = None;
        let mut write_ends: Vec<usize> = Vec::new();
        for p in i..lim {
            let rp = rows[p];
            if p > i {
                if rp[0] == 15 {
                    if rp[1] != 768 { break; }
                    b_gstack.push(768);
                    continue;
                }
                if rp[0] == 16 {
                    if b_gstack.len() <= t_cur.gstack.len() || b_gstack.pop() != Some(768) {
                        break;
                    }
                    continue;
                }
            }
            if matches!(rp[0], 1 | 2 | 10 | 11 | 12 | 14 | 17 | 18) {
                break;
            }
            if matches!(rp[0], 3 | 4 | 5) && rp[1] == 768 {
                break;
            }
            let (nm, cnt) = named_arr(&rp);
            if (0..cnt).any(|m| nm[m] == a as usize) && b_gstack == t_cur.gstack {
                last_touch = Some(p);
                if p > i && row_writes_lane(&rp, a) {
                    write_ends.push(p);
                }
            }
            if let Some(lt) = last_touch {
                if p > lt + 1024 && b_gstack == t_cur.gstack {
                    break;
                }
            }
        }
        let mut cand_ks: Vec<usize> = Vec::new();
        if let Some(lt) = last_touch {
            if lt > i {
                cand_ks.push(lt);
            }
        }
        if !write_ends.is_empty() {
            let nw = write_ends.len();
            for &we in write_ends.iter().take(4).chain(write_ends[nw.saturating_sub(4)..].iter()) {
                if !cand_ks.contains(&we) && cand_ks.len() < 9 {
                    cand_ks.push(we);
                }
            }
        }
        for k in cand_ks {
            let mut used = [false; NL];
            used[a as usize] = true;
            for &rr in &rows[i..=k] {
                let (nm, cnt) = named_arr(&rr);
                for m in 0..cnt {
                    used[nm[m]] = true;
                }
            }
            let Some(d) = (0..NL as u16)
                .find(|&l| !used[l as usize] && !t_cur.is_p0(l as usize))
                .or_else(|| (0..NL as u16).find(|&l| !used[l as usize]))
            else {
                continue;
            };
            let mut retargeted: Vec<Row> = Vec::with_capacity(k - i + 1);
            let mut ok = true;
            for &rr in &rows[i..=k] {
                if let Some(mapped) = remap_lane_in_row(rr, a, d) {
                    retargeted.push(mapped);
                } else {
                    ok = false;
                    break;
                }
            }
            if !ok {
                continue;
            }
            if sim_check_subcircuit_p0_a(&rows[i..=k], &retargeted, a, &t_cur.gstack) {
                return Some((k, retargeted));
            }
            let mut odd_dst = [false; NL];
            let mut dst_order: Vec<u16> = Vec::new();
            for &rr in &rows[i..=k] {
                if rr[0] == 8 && rr[1] == a && rr[2] != a && rr[3] == NIL && (rr[2] as usize) < NL {
                    let dst = rr[2] as usize;
                    if !odd_dst[dst] && !dst_order.contains(&rr[2]) {
                        dst_order.push(rr[2]);
                    }
                    odd_dst[dst] ^= true;
                }
            }
            let odd_targets: Vec<u16> = dst_order.into_iter().filter(|&dst| odd_dst[dst as usize]).collect();
            if !odd_targets.is_empty() && odd_targets.len() <= 8 {
                let mut with_prep: Vec<Row> = Vec::with_capacity(odd_targets.len() + retargeted.len());
                for &dst in &odd_targets {
                    with_prep.push([8, d, dst, NIL]);
                }
                with_prep.extend_from_slice(&retargeted);
                if sim_check_subcircuit_p0_a(&rows[i..=k], &with_prep, a, &t_cur.gstack) {
                    return Some((k, with_prep));
                }
            }
        }
    }
    None
}

struct PieceResult {
    final_rows: Vec<Row>,
    births: Vec<(u32, u16, u16)>,
    edited_any: bool,
    n_orig: usize,
    cancel: usize,
    zdrop: usize,
    gidney: usize,
    p1_wrap: usize,
    windows: usize,
    barenco: usize,
    p1_spec: usize,
    retarget: usize,
    b_pair: usize,
    b_single: usize,
    b_slide: usize,
}

fn sync_shadow_p0(
    t_cur: &mut T,
    t_shadow: &T,
    out_rows: &mut Vec<Row>,
    pos: usize,
    n: usize,
    scratch_dead_r: &[u8],
) -> usize {
    if t_cur.non768 != 0 || t_shadow.non768 != 0 || t_cur.zr == [0; 10] {
        return 0;
    }
    let mut lost_p0: [u16; NL] = [0; NL];
    let mut cnt = 0usize;
    for w in 0..10 {
        let mut diff = t_shadow.zr[w] & !t_cur.zr[w];
        while diff != 0 {
            let b = diff.trailing_zeros() as usize;
            diff &= diff - 1;
            let l = w * 64 + b;
            if l < NL {
                lost_p0[cnt] = l as u16;
                cnt += 1;
            }
        }
    }
    if cnt == 0 {
        return 0;
    }
    let sbit_opt = if pos < n { pick_dead_scratch(scratch_dead_r[pos]) } else { Some(65534) };
    let Some(sbit) = sbit_opt else { return 0; };
    for &ql in &lost_p0[..cnt] {
        let hmr = [12, ql, sbit, NIL];
        assert!(t_cur.row_has_p0(&hmr), "sync_shadow_p0 row_has_p0 failed on lane {}", ql);
        t_cur.step(&hmr);
        out_rows.push(hmr);
    }
    let clr = [4, sbit, NIL, NIL];
    t_cur.step(&clr);
    out_rows.push(clr);
    cnt
}

fn collect_piece_p0_births(
    rows: &[Row],
    t_entry: &T,
    m2_bits: &HashMap<u16, usize>,
    pi: usize,
    lab: &str,
) -> Vec<(u32, u16, u16)> {
    let n = rows.len();
    let (_, scratch_dead_out) = compute_dead_after_cz(rows, t_entry.non768, m2_bits);
    let mut t_chk = t_entry.clone();
    t_chk.disable_dup();
    let mut births: Vec<(u32, u16, u16)> = Vec::new();
    let sbit_at = |p: usize| -> Option<u16> {
        let m = if p < n { scratch_dead_out[p] } else { 1 };
        pick_dead_scratch(m)
    };
    if t_chk.non768 == 0 {
        if let Some(sbit) = sbit_at(0) {
            for w in 0..10 {
                let mut m = t_chk.zr[w];
                while m != 0 {
                    let b = m.trailing_zeros() as usize;
                    m &= m - 1;
                    let l = w * 64 + b;
                    if l < NL {
                        births.push((0u32, l as u16, sbit));
                    }
                }
            }
        }
    }
    for (idx, &r) in rows.iter().enumerate() {
        assert!(
            named_arr(&r).1 == 0 || t_chk.row_has_p0(&r),
            "local P0 failed in piece {:02} ({}) at out_idx={} row={:?}",
            pi, lab, idx, r
        );
        let prev_zr = t_chk.zr;
        let prev_non768 = t_chk.non768;
        t_chk.step(&r);
        if t_chk.non768 == 0 {
            let check_mask = if prev_non768 > 0 {
                t_chk.zr
            } else if r[0] != 11 && r[0] != 12 {
                let mut cm = [0u64; 10];
                for w in 0..10 {
                    cm[w] = t_chk.zr[w] & !prev_zr[w];
                }
                cm
            } else {
                [0u64; 10]
            };
            if check_mask != [0; 10] {
                if let Some(sbit) = sbit_at(idx + 1) {
                    for w in 0..10 {
                        let mut m = check_mask[w];
                        while m != 0 {
                            let b = m.trailing_zeros() as usize;
                            m &= m - 1;
                            let l = w * 64 + b;
                            if l < NL {
                                births.push(((idx + 1) as u32, l as u16, sbit));
                            }
                        }
                    }
                }
            }
        }
    }
    births
}

fn try_hoist_m2_hmr(
    rows: &mut [Row],
    dead_after_r: &mut [bool],
    scratch_dead_r: &mut [u8],
    i: usize,
    t_cur: &T,
    m2_bits: &HashMap<u16, usize>,
) -> bool {
    if t_cur.non768 != 0 || t_cur.zr == [0; 10] {
        return false;
    }
    let lim = (i + 4096).min(rows.len());
    let mut blocked = [false; NL];
    let mut g_stk = t_cur.gstack.clone();
    for p in i..lim {
        let rp = rows[p];
        match rp[0] {
            15 => {
                if rp[1] != 768 { break; }
                g_stk.push(768);
                continue;
            }
            16 => {
                if g_stk.pop() != Some(768) { break; }
                continue;
            }
            3 | 4 | 5 => {
                if rp[1] == 768 { break; }
                continue;
            }
            12 => {
                let ql = rp[1] as usize;
                let bit = rp[2];
                if p > i
                    && ql < NL
                    && !blocked[ql]
                    && m2_bits.contains_key(&bit)
                    && !t_cur.is_p0(ql)
                    && t_cur.row_has_p0(&rp)
                {
                    let bit_clean = rows[i..p].iter().all(|&rq| match rq[0] {
                        3 | 4 | 5 => rq[1] != bit && rq[2] != bit,
                        6 | 7 | 12 => rq[2] != bit,
                        8 | 9 => rq[3] != bit,
                        15 => rq[1] != bit,
                        _ => true,
                    });
                    if bit_clean {
                        rows[i..=p].rotate_right(1);
                        dead_after_r[i..=p].rotate_right(1);
                        scratch_dead_r[i..=p].rotate_right(1);
                        return true;
                    }
                }
                if bit == 768 { break; }
                if ql < NL { blocked[ql] = true; }
            }
            6 | 7 | 8 | 9 | 13 => {
                let (nm, cnt) = named_arr(&rp);
                for k in 0..cnt {
                    if nm[k] < NL {
                        blocked[nm[k]] = true;
                    }
                }
            }
            _ => break,
        }
    }
    false
}

#[inline(always)]
fn touches_deferred_m2(r: &Row, def: &[(usize, Row)]) -> bool {
    if def.is_empty() { return false; }
    let (qx, qy, qz) = qops(*r);
    let (nm, cnt) = named_arr(r);
    for &(_, hr) in def {
        let ql = hr[1] as usize;
        let bit = hr[2];
        if qx == ql || qy == ql || qz == ql { return true; }
        for j in 0..cnt {
            if nm[j] == ql { return true; }
        }
        if row_touches_bit(r, bit) { return true; }
    }
    false
}

fn append_deferred_m2(ts: &T, mut patched: Vec<Row>, def: &[(usize, Row)], ep_k: usize) -> Option<Vec<Row>> {
    if !def.iter().any(|&(hk, _)| hk < ep_k) {
        return Some(patched);
    }
    let mut tp = ts.clone();
    tp.disable_dup();
    for &pr in &patched {
        if named_arr(&pr).1 != 0 && !tp.row_has_p0(&pr) {
            return None;
        }
        tp.step(&pr);
    }
    if tp.non768 != 0 {
        return None;
    }
    for &(hk, hr) in def {
        if hk < ep_k {
            if !tp.row_has_p0(&hr) {
                return None;
            }
            tp.step(&hr);
            patched.push(hr);
        }
    }
    Some(patched)
}

fn process_piece(
    pi: usize,
    lab: &str,
    n_orig: usize,
    rows1: Vec<Row>,
    cancel1: usize,
    pre_ed0: bool,
    t_entry: &T,
    m2_bits: &HashMap<u16, usize>,
    allow_zdrop: bool,
    t0: Instant,
) -> Result<PieceResult, String> {
    let (rows1a, cx0, zd0) = cancel_p0_antiwrappers(rows1, t_entry, m2_bits);
    let (rows1b, ca0) = if cx0 > 0 || zd0 > 0 { cancel_plain_self_inverse(rows1a) } else { (rows1a, 0) };
    let cancel_in = cancel1 + cx0 + ca0;
    let pre_ed_in = pre_ed0 || cx0 > 0 || zd0 > 0 || ca0 > 0;
    let (dead_after, scratch_dead) = compute_dead_after_cz(&rows1b, t_entry.non768, m2_bits);
    let (mut rows, pre_edited, clean_t, c_cnt, z_cnt_inner, g_cnt, p1_cnt, ds_opt) =
        fused_prepass(n_orig, rows1b, cancel_in, pre_ed_in, dead_after, scratch_dead, t_entry, m2_bits, allow_zdrop, pi, lab);
    let z_cnt = zd0 + z_cnt_inner;

    if clean_t.is_some() {
        rows.shrink_to_fit();
        let births = collect_piece_p0_births(&rows, t_entry, m2_bits, pi, lab);
        eprintln!(
            "[p4_close] piece {:02} ({}): {} {} rows ({:.1}s)",
            pi, lab, if pre_edited { "PRE-CLEAN" } else { "CLEAN" }, rows.len(), t0.elapsed().as_secs_f64()
        );
        return Ok(PieceResult {
            final_rows: rows,
            births,
            edited_any: pre_edited,
            n_orig,
            cancel: c_cnt,
            zdrop: z_cnt,
            gidney: g_cnt,
            p1_wrap: p1_cnt,
            windows: 0,
            barenco: 0,
            p1_spec: 0,
            retarget: 0,
            b_pair: 0,
            b_single: 0,
            b_slide: 0,
        });
    }

    let (mut dead_after_r, mut scratch_dead_r) = match ds_opt {
        Some(ds) => ds,
        None => compute_dead_after_cz(&rows, t_entry.non768, m2_bits),
    };
    let n = rows.len();
    let mut out_rows: Vec<Row> = Vec::with_capacity(n + 1024);
    let mut raw_to_out: Vec<usize> = vec![0; n + 1];
    let mut s_cands: Vec<usize> = Vec::new();
    let mut t_cur = t_entry.clone();
    t_cur.disable_dup();
    let mut t_shadow = t_entry.clone();
    t_shadow.disable_dup();
    let mut ckpts: Vec<(usize, T)> = vec![(0, t_cur.clone())];
    let mut last_barrier: usize = 0;
    let mut contig_raw_start: usize = 0;

    let mut piece_windows = 0usize;
    let mut piece_barenco = 0usize;
    let mut piece_p1spec = 0usize;
    let mut piece_retarget = 0usize;
    let mut piece_hoist = 0usize;
    let mut piece_failures = 0usize;
    let mut piece_patched_raw = 0usize;
    let mut b_pair = 0usize;
    let mut b_single = 0usize;
    let mut b_slide = 0usize;
    let mut i = 0usize;

    while i < n {
        raw_to_out[i] = out_rows.len();
        let r = rows[i];

        if i >= ckpts.last().unwrap().0 + 65536 {
            ckpts.push((i, t_cur.clone()));
            if ckpts.len() > 16 {
                let keep_floor = last_barrier.max(i.saturating_sub(350_000));
                let cut = ckpts.partition_point(|c| c.0 < keep_floor).saturating_sub(1);
                if cut > 0 {
                    ckpts.drain(..cut);
                }
            }
        }

        let hard_bar = is_hard_barrier(r);
        if !hard_bar && has_valid_in_pair(&t_cur) {
            if s_cands.last().copied() != Some(i) { s_cands.push(i); }
        }

        let needs_close = named_arr(&r).1 != 0 && !t_cur.row_has_p0(&r);
        if needs_close {
            if let Some((close_i, expanded)) = try_barenco_borrow(&rows, i, &t_cur, m2_bits) {
                for &er in &expanded {
                    assert!(
                        named_arr(&er).1 == 0 || t_cur.row_has_p0(&er),
                        "barenco reverify failed in piece {} at raw_i={}", lab, i
                    );
                    t_cur.step(&er);
                }
                out_rows.extend_from_slice(&expanded);
                let ep = close_i + 1;
                for &rr in &rows[i..ep] { t_shadow.step(&rr); }
                sync_shadow_p0(&mut t_cur, &t_shadow, &mut out_rows, ep, n, &scratch_dead_r);
                if ep >= ckpts.last().unwrap().0 + 65536 {
                    ckpts.push((ep, t_cur.clone()));
                }
                raw_to_out[ep] = out_rows.len();
                contig_raw_start = ep;
                piece_barenco += 1;
                i = ep;
                continue;
            }
            if let Some((close_i, specialized)) = try_p1_const_specialize(&rows, i, &t_cur) {
                for &er in &specialized {
                    assert!(
                        named_arr(&er).1 == 0 || t_cur.row_has_p0(&er),
                        "p1_spec reverify failed in piece {} at raw_i={}", lab, i
                    );
                    t_cur.step(&er);
                }
                out_rows.extend_from_slice(&specialized);
                let ep = close_i + 1;
                for &rr in &rows[i..ep] { t_shadow.step(&rr); }
                sync_shadow_p0(&mut t_cur, &t_shadow, &mut out_rows, ep, n, &scratch_dead_r);
                if ep >= ckpts.last().unwrap().0 + 65536 {
                    ckpts.push((ep, t_cur.clone()));
                }
                raw_to_out[ep] = out_rows.len();
                contig_raw_start = ep;
                piece_p1spec += 1;
                i = ep;
                continue;
            }

            let hmr_at_i = r[0] == 12;
            let b_hi = if hmr_at_i {
                i
            } else {
                let mut k = i + 1;
                while k < n && !is_hard_barrier(rows[k]) { k += 1; }
                k
            };

            let sp_floor = last_barrier.max(i.saturating_sub(300_000));
            let mut try_s: Vec<usize> = Vec::new();
            let nc = s_cands.len();
            if nc > 0 {
                let tail_start = nc.saturating_sub(8);
                for idx in (tail_start..nc).rev() {
                    if s_cands[idx] >= sp_floor { try_s.push(s_cands[idx]); }
                }
                let mut step = 8usize;
                let mut p = tail_start;
                while p > 0 {
                    p = p.saturating_sub(step);
                    if s_cands[p] >= sp_floor && !try_s.contains(&s_cands[p]) {
                        try_s.push(s_cands[p]);
                    }
                    step = (step * 2).min(4096);
                }
            }

            let eval_t_at = |target_s: usize, ckpts: &[(usize, T)], out_rows: &[Row], raw_to_out: &[usize]| -> T {
                let c_idx = match ckpts.binary_search_by_key(&target_s, |c| c.0) {
                    Ok(idx) => idx,
                    Err(idx) => idx - 1,
                };
                let (ck_raw, ref ck_t) = ckpts[c_idx];
                let mut tmp = ck_t.clone();
                let oi0 = raw_to_out[ck_raw];
                let oi1 = raw_to_out[target_s];
                if oi1 > oi0 {
                    tmp.disable_dup();
                    for &rr in &out_rows[oi0..oi1] { tmp.step(&rr); }
                }
                tmp.enable_dup();
                tmp
            };

            let mut t_cur_dup_opt: Option<T> = None;
            if t_cur.non768 == 0 && (try_s.is_empty() || try_s[0] + 16 < i) {
                let lo_floor = sp_floor.max(contig_raw_start);
                let scan_lo = if let Some(&s0) = try_s.first() {
                    (s0 + 1).max(lo_floor).max(i.saturating_sub(1024))
                } else {
                    lo_floor.max(i.saturating_sub(4096))
                };
                if scan_lo < i {
                    let mut t_loc = eval_t_at(scan_lo, &ckpts, &out_rows, &raw_to_out);
                    let mut local_cands: Vec<usize> = Vec::new();
                    for pos in scan_lo..i {
                        if !is_hard_barrier(rows[pos]) && has_valid_in_pair(&t_loc) {
                            local_cands.push(pos);
                        }
                        let oi0 = raw_to_out[pos];
                        let oi1 = raw_to_out[pos + 1];
                        for &rr in &out_rows[oi0..oi1] {
                            t_loc.step(&rr);
                        }
                    }
                    if local_cands.is_empty() && try_s.is_empty() && lo_floor < scan_lo {
                        let scan_lo2 = lo_floor.max(i.saturating_sub(65_536));
                        if scan_lo2 < scan_lo {
                            let mut t_loc2 = eval_t_at(scan_lo2, &ckpts, &out_rows, &raw_to_out);
                            for pos in scan_lo2..scan_lo {
                                if !is_hard_barrier(rows[pos]) && has_valid_in_pair(&t_loc2) {
                                    local_cands.push(pos);
                                }
                                let oi0 = raw_to_out[pos];
                                let oi1 = raw_to_out[pos + 1];
                                for &rr in &out_rows[oi0..oi1] {
                                    t_loc2.step(&rr);
                                }
                            }
                        }
                    }
                    t_cur_dup_opt = Some(t_loc);
                    if !local_cands.is_empty() {
                        let mut merged: Vec<usize> = Vec::new();
                        let nl = local_cands.len();
                        let l_tail = nl.saturating_sub(8);
                        for idx in (l_tail..nl).rev() {
                            merged.push(local_cands[idx]);
                        }
                        let mut lstep = 8usize;
                        let mut lp = l_tail;
                        while lp > 0 {
                            lp = lp.saturating_sub(lstep);
                            if !merged.contains(&local_cands[lp]) {
                                merged.push(local_cands[lp]);
                            }
                            lstep = (lstep * 2).min(4096);
                        }
                        for &sp in &try_s {
                            if !merged.contains(&sp) {
                                merged.push(sp);
                            }
                        }
                        try_s = merged;
                    }
                }
            }
            let t_cur_dup = match t_cur_dup_opt {
                Some(t) => t,
                None => {
                    let mut t = t_cur.clone();
                    if t.non768 == 0 {
                        t.enable_dup();
                    }
                    t
                }
            };

            if try_s.is_empty() {
                if let Some((close_i, retargeted)) = try_dirty_ancilla_retarget(&rows, i, &t_cur) {
                    for &er in &retargeted {
                        assert!(
                            named_arr(&er).1 == 0 || t_cur.row_has_p0(&er),
                            "retarget reverify failed in piece {} at raw_i={}", lab, i
                        );
                        t_cur.step(&er);
                    }
                    out_rows.extend_from_slice(&retargeted);
                    let ep = close_i + 1;
                    for &rr in &rows[i..ep] { t_shadow.step(&rr); }
                    sync_shadow_p0(&mut t_cur, &t_shadow, &mut out_rows, ep, n, &scratch_dead_r);
                    if ep >= ckpts.last().unwrap().0 + 65536 {
                        ckpts.push((ep, t_cur.clone()));
                    }
                    raw_to_out[ep] = out_rows.len();
                    contig_raw_start = ep;
                    piece_retarget += 1;
                    i = ep;
                    continue;
                }
                if try_hoist_m2_hmr(&mut rows, &mut dead_after_r, &mut scratch_dead_r, i, &t_cur, m2_bits) {
                    piece_hoist += 1;
                    continue;
                }
            }

            let mut closed: Option<(usize, usize, Vec<Row>)> = None;

            let ep_lim = b_hi.min(i + 400_000);
            if ep_lim > i && !try_s.is_empty() {
                let ts0 = eval_t_at(try_s[0], &ckpts, &out_rows, &raw_to_out);
                let mut t_fwd = t_cur_dup.clone();
                t_fwd.step(&rows[i]);
                let mut fallback_eps: Vec<(usize, T)> = Vec::new();
                let mut first_valid_ep: Option<usize> = None;
                let mut last_picked_ep = 0usize;
                let mut tried_cnt = 0usize;
                let mut stride = 16usize;
                for ep in (i + 1)..=ep_lim {
                    if let Some(u0) = first_valid_ep {
                        if ep > u0 + 65_536 { break; }
                    }
                    if has_valid_out_candidate(&t_fwd) {
                        let u0 = *first_valid_ep.get_or_insert(ep);
                        let take = tried_cnt < 12 || ep >= last_picked_ep + stride;
                        if take {
                            tried_cnt += 1;
                            last_picked_ep = ep;
                            if tried_cnt >= 12 { stride = (stride * 2).min(4096); }
                            if let Some((patched, _, _)) = pick_and_build(&ts0, &t_fwd, &rows[try_s[0]..ep]) {
                                closed = Some((try_s[0], ep, patched));
                                break;
                            }
                            if try_s.len() > 1 && fallback_eps.len() < 8 {
                                fallback_eps.push((ep, t_fwd.clone()));
                            }
                            if tried_cnt >= 20 || ep == u0 + 65_536 { break; }
                        }
                    }
                    if ep < ep_lim { t_fwd.step(&rows[ep]); }
                }

                if closed.is_none() && !fallback_eps.is_empty() {
                    for &sp in try_s.iter().skip(1).take(5) {
                        let ts = eval_t_at(sp, &ckpts, &out_rows, &raw_to_out);
                        for &(ep, ref te) in &fallback_eps {
                            if let Some((patched, _, _)) = pick_and_build(&ts, te, &rows[sp..ep]) {
                                closed = Some((sp, ep, patched));
                                break;
                            }
                        }
                        if closed.is_some() { break; }
                    }
                }
            }

            if closed.is_none()
                && !try_s.is_empty()
                && b_hi < n
                && b_hi <= i + 400_000
                && rows[b_hi][0] == 12
                && (rows[b_hi][1] as usize) < NL
                && m2_bits.contains_key(&rows[b_hi][2])
            {
                let mut k_hmr = 0usize;
                while b_hi + k_hmr < n
                    && rows[b_hi + k_hmr][0] == 12
                    && (rows[b_hi + k_hmr][1] as usize) < NL
                    && m2_bits.contains_key(&rows[b_hi + k_hmr][2])
                {
                    k_hmr += 1;
                }
                let hmrs: Vec<(u16, u16)> = (0..k_hmr)
                    .map(|k| (rows[b_hi + k][1], rows[b_hi + k][2]))
                    .collect();

                let mut t_bhi = t_cur_dup.clone();
                for rr in &rows[i..b_hi] { t_bhi.step(rr); }

                let second_opt = hmrs.iter().position(|&(ql, _)| ql != hmrs[0].0);
                if k_hmr >= 2 && second_opt.is_some() && t_bhi.non768 == 0 {
                    let second_idx = second_opt.unwrap();
                    let h_pair = &hmrs[..=second_idx];
                    for &sp in &try_s {
                        let ts = eval_t_at(sp, &ckpts, &out_rows, &raw_to_out);
                        if let Some(patched) = pick_and_build_case_b_pair(&ts, &rows[sp..b_hi], h_pair) {
                            closed = Some((sp, b_hi + second_idx + 1, patched));
                            b_pair += 1;
                            break;
                        }
                    }
                } else if k_hmr == 1 {
                    let (q0, bit0) = hmrs[0];
                    let h2_at_bhi = collect_h2_cands(&t_bhi, q0);
                    if !h2_at_bhi.is_empty() {
                        for &sp in &try_s {
                            let ts = eval_t_at(sp, &ckpts, &out_rows, &raw_to_out);
                            if let Some(patched) = pick_and_build_case_b_single(&ts, &rows[sp..b_hi], q0, bit0, &h2_at_bhi) {
                                closed = Some((sp, b_hi + 1, patched));
                                b_single += 1;
                                break;
                            }
                        }
                    } else {
                        let glen = m2_bits.get(&bit0).copied().unwrap_or(4096).max(65_536).min(131_072);
                        let lim = (b_hi + glen).min(n);
                        let mut t_slide = t_bhi.clone();
                        let mut slide_cands: Vec<(usize, bool, Vec<HoleSpec>, Option<(u16, u16)>)> = Vec::new();
                        for p in (b_hi + 1)..lim {
                            let rr = rows[p];
                            if rr[0] == 12 {
                                if rr[1] != q0
                                    && (rr[1] as usize) < NL
                                    && m2_bits.contains_key(&rr[2])
                                    && rr[2] != bit0
                                    && t_slide.non768 == 0
                                {
                                    slide_cands.push((p, true, Vec::new(), Some((rr[1], rr[2]))));
                                }
                                break;
                            }
                            if is_hard_barrier(rr) { break; }
                            if (rr[0] == 6 || rr[0] == 7) && rr[2] == bit0 { break; }
                            if (rr[0] == 8 || rr[0] == 9) && rr[3] == bit0 { break; }
                            if rr[0] == 15 && rr[1] == bit0 { break; }
                            if matches!(rr[0], 3 | 4 | 5) && (rr[1] == bit0 || rr[2] == bit0) { break; }
                            let (x, y, z) = qops(rr);
                            if x == q0 as usize || y == q0 as usize || z == q0 as usize { break; }
                            t_slide.step(&rr);
                            let h2s = collect_h2_cands(&t_slide, q0);
                            if !h2s.is_empty() {
                                slide_cands.push((p, false, h2s, None));
                                if slide_cands.len() >= 12 { break; }
                            }
                        }
                        for (p, is_pair, h2s, second_hmr) in slide_cands {
                            for &sp in &try_s {
                                let ts = eval_t_at(sp, &ckpts, &out_rows, &raw_to_out);
                                let mut raw_slide = Vec::with_capacity((p - sp) + 1);
                                raw_slide.extend_from_slice(&rows[sp..b_hi]);
                                if is_pair {
                                    raw_slide.extend_from_slice(&rows[(b_hi + 1)..p]);
                                    let pair_hmrs = vec![(q0, bit0), second_hmr.unwrap()];
                                    if let Some(patched) = pick_and_build_case_b_pair(&ts, &raw_slide, &pair_hmrs) {
                                        closed = Some((sp, p + 1, patched));
                                        b_slide += 1;
                                        break;
                                    }
                                } else {
                                    raw_slide.extend_from_slice(&rows[(b_hi + 1)..=p]);
                                    if let Some(patched) = pick_and_build_case_b_single(&ts, &raw_slide, q0, bit0, &h2s) {
                                        closed = Some((sp, p + 1, patched));
                                        b_slide += 1;
                                        break;
                                    }
                                }
                            }
                            if closed.is_some() { break; }
                        }
                    }
                }
            }

            if closed.is_none() && !try_s.is_empty() && b_hi < n && b_hi <= i + 400_000 && rows[b_hi][0] == 12 {
                let ts0 = eval_t_at(try_s[0], &ckpts, &out_rows, &raw_to_out);
                let mut virt: Vec<Row> = Vec::with_capacity(256);
                let mut t_v = t_cur_dup.clone();
                for &rr in &rows[i..b_hi] {
                    t_v.step(&rr);
                }
                let mut deferred_m2: Vec<(usize, Row)> = Vec::new();
                let mut virt_eps: Vec<(usize, usize, T)> = Vec::new();
                let mut first_v_ep: Option<usize> = None;
                let mut last_v_ep = 0usize;
                let mut v_tried = 0usize;
                let mut v_stride = 16usize;
                let mut k = b_hi;
                let k_lim = (i + 400_000).min(n);
                while k < k_lim {
                    if let Some(u0) = first_v_ep {
                        if k > u0 + 65_536 { break; }
                    }
                    let rk = rows[k];
                    let mut matched_gidney: Option<(usize, u16, u16, u16, bool)> = None;
                    if t_v.non768 == 0
                        && rk[0] == 12
                        && rk[2] != NIL
                        && !m2_bits.contains_key(&rk[2])
                        && (rk[1] as usize) < NL
                        && !touches_deferred_m2(&rk, &deferred_m2)
                    {
                        let tl = rk[1];
                        let gbit = rk[2];
                        let mut gdepth = t_v.gstack.len() as isize;
                        for d in 1..=4usize {
                            if k + d >= n { break; }
                            let rd = rows[k + d];
                            if rd[0] == 9 && rd[3] == gbit {
                                if dead_after_r[k + d] && gdepth == t_v.gstack.len() as isize {
                                    let (al, bl) = (rd[1], rd[2]);
                                    let g_test = [13, al, bl, tl];
                                    if (al as usize) < NL
                                        && (bl as usize) < NL
                                        && al != bl
                                        && al != tl
                                        && bl != tl
                                        && ((k + 1)..(k + d)).all(|m| !touches_deferred_m2(&rows[m], &deferred_m2))
                                        && !touches_deferred_m2(&g_test, &deferred_m2)
                                    {
                                        let mut t_tmp = t_v.clone();
                                        for m in (k + 1)..(k + d) {
                                            t_tmp.step(&rows[m]);
                                        }
                                        if t_tmp.non768 == 0 {
                                            let want = and(t_tmp.val(al as usize), t_tmp.val(bl as usize));
                                            let got = t_tmp.val(tl as usize);
                                            let neg_tl = got == (want ^ ONE);
                                            matched_gidney = Some((d, tl, al, bl, neg_tl));
                                        }
                                    }
                                }
                                break;
                            }
                            if is_hard_barrier(rd) { break; }
                            if rd[0] == 15 {
                                if rd[1] != 768 { break; }
                                gdepth += 1;
                            } else if rd[0] == 16 {
                                if gdepth <= t_v.gstack.len() as isize { break; }
                                gdepth -= 1;
                            }
                            let (qx, qy, qz) = qops(rd);
                            if qx == tl as usize || qy == tl as usize || qz == tl as usize { break; }
                            if row_touches_bit(&rd, gbit) { break; }
                        }
                    }
                    if let Some((d, tl, al, bl, neg_tl)) = matched_gidney {
                        for m in (k + 1)..(k + d) {
                            let rm = rows[m];
                            virt.push(rm);
                            t_v.step(&rm);
                        }
                        let g = [13, al, bl, tl];
                        virt.push(g);
                        t_v.step(&g);
                        if neg_tl {
                            let xtl = [6, tl, NIL, NIL];
                            virt.push(xtl);
                            t_v.step(&xtl);
                        }
                        if !t_v.is_p0(tl as usize) {
                            t_v.set(tl as usize, 0);
                        }
                        k += d + 1;
                    } else if t_v.non768 == 0 && rk[0] == 12 && (rk[1] as usize) < NL && m2_bits.contains_key(&rk[2]) {
                        if !touches_deferred_m2(&rk, &deferred_m2) {
                            if !t_v.is_p0(rk[1] as usize) {
                                deferred_m2.push((k, rk));
                            }
                            k += 1;
                        } else {
                            break;
                        }
                    } else if !is_hard_barrier(rk) && !touches_deferred_m2(&rk, &deferred_m2) {
                        virt.push(rk);
                        t_v.step(&rk);
                        k += 1;
                    } else {
                        break;
                    }
                    if !t_v.dup && t_v.non768 == 0 {
                        t_v.enable_dup();
                    }
                    if has_valid_out_candidate(&t_v) {
                        let _u0 = *first_v_ep.get_or_insert(k);
                        let take = v_tried < 8 || k >= last_v_ep + v_stride;
                        if take {
                            v_tried += 1;
                            last_v_ep = k;
                            if v_tried >= 8 { v_stride = (v_stride * 2).min(8192); }
                            let mut raw_v = Vec::with_capacity((b_hi - try_s[0]) + virt.len());
                            raw_v.extend_from_slice(&rows[try_s[0]..b_hi]);
                            raw_v.extend_from_slice(&virt);
                            if let Some((patched, _, _)) = pick_and_build(&ts0, &t_v, &raw_v) {
                                if let Some(patched_m2) = append_deferred_m2(&ts0, patched, &deferred_m2, k) {
                                    closed = Some((try_s[0], k, patched_m2));
                                    break;
                                }
                            }
                            if try_s.len() > 1 && virt_eps.len() < 8 {
                                virt_eps.push((k, virt.len(), t_v.clone()));
                            }
                            if v_tried >= 28 { break; }
                        }
                    }
                }
                let virt_bhi_k = k;
                if closed.is_none() && !virt_eps.is_empty() {
                    for &sp in try_s.iter().skip(1).take(5) {
                        let ts = eval_t_at(sp, &ckpts, &out_rows, &raw_to_out);
                        for &(ep_k, vlen, ref te) in &virt_eps {
                            let mut raw_v = Vec::with_capacity((b_hi - sp) + vlen);
                            raw_v.extend_from_slice(&rows[sp..b_hi]);
                            raw_v.extend_from_slice(&virt[..vlen]);
                            if let Some((patched, _, _)) = pick_and_build(&ts, te, &raw_v) {
                                if let Some(patched_m2) = append_deferred_m2(&ts, patched, &deferred_m2, ep_k) {
                                    closed = Some((sp, ep_k, patched_m2));
                                    break;
                                }
                            }
                        }
                        if closed.is_some() { break; }
                    }
                }
                if closed.is_none() && t_v.non768 == 0 {
                    if !t_v.dup { t_v.enable_dup(); }
                    let ndef = deferred_m2.len();
                    let mut all_m2: Vec<(u16, u16)> = deferred_m2.iter().map(|&(_, hr)| (hr[1], hr[2])).collect();
                    let mut kh = 0usize;
                    while virt_bhi_k + kh < n {
                        let rh = rows[virt_bhi_k + kh];
                        if rh[0] == 12
                            && (rh[1] as usize) < NL
                            && m2_bits.contains_key(&rh[2])
                            && !all_m2.iter().any(|&(_, b)| b == rh[2])
                        {
                            all_m2.push((rh[1], rh[2]));
                            kh += 1;
                        } else {
                            break;
                        }
                    }
                    if !all_m2.is_empty() {
                        let sec2 = all_m2.iter().position(|&(ql, _)| ql != all_m2[0].0);
                        if all_m2.len() >= 2 && sec2.is_some() {
                            let si = sec2.unwrap();
                            let used_len = (si + 1).max(ndef);
                            let ep_b = virt_bhi_k + (used_len - ndef);
                            for &sp in &try_s {
                                let ts = eval_t_at(sp, &ckpts, &out_rows, &raw_to_out);
                                let mut raw_v = Vec::with_capacity((b_hi - sp) + virt.len());
                                raw_v.extend_from_slice(&rows[sp..b_hi]);
                                raw_v.extend_from_slice(&virt);
                                if let Some(patched) = pick_and_build_case_b_pair(&ts, &raw_v, &all_m2[..used_len]) {
                                    closed = Some((sp, ep_b, patched));
                                    b_pair += 1;
                                    break;
                                }
                            }
                        } else if all_m2.len() == 1 {
                            let (q0, bit0) = all_m2[0];
                            let ep_b = virt_bhi_k + (1 - ndef);
                            let h2s = collect_h2_cands(&t_v, q0);
                            if !h2s.is_empty() {
                                for &sp in &try_s {
                                    let ts = eval_t_at(sp, &ckpts, &out_rows, &raw_to_out);
                                    let mut raw_v = Vec::with_capacity((b_hi - sp) + virt.len());
                                    raw_v.extend_from_slice(&rows[sp..b_hi]);
                                    raw_v.extend_from_slice(&virt);
                                    if let Some(patched) = pick_and_build_case_b_single(&ts, &raw_v, q0, bit0, &h2s) {
                                        closed = Some((sp, ep_b, patched));
                                        b_single += 1;
                                        break;
                                    }
                                }
                            }
                        }
                    }
                }
            }
            if let Some((sp, ep, patched)) = closed {
                let ts = eval_t_at(sp, &ckpts, &out_rows, &raw_to_out);
                out_rows.truncate(raw_to_out[sp]);
                while ckpts.last().map_or(false, |c| c.0 > sp) { ckpts.pop(); }
                while s_cands.last().map_or(false, |&x| x >= sp) { s_cands.pop(); }
                for &rr in &rows[i..ep] { t_shadow.step(&rr); }
                let mut t_new = ts;
                t_new.disable_dup();
                for &pr in &patched {
                    assert!(
                        named_arr(&pr).1 == 0 || t_new.row_has_p0(&pr),
                        "reverify failed in piece {} at sp={}", lab, sp
                    );
                    t_new.step(&pr);
                }
                out_rows.extend_from_slice(&patched);
                sync_shadow_p0(&mut t_new, &t_shadow, &mut out_rows, ep, n, &scratch_dead_r);

                t_cur = t_new;
                ckpts.clear();
                ckpts.push((ep, t_cur.clone()));
                last_barrier = ep;
                contig_raw_start = ep;
                s_cands.clear();
                raw_to_out[ep] = out_rows.len();
                piece_windows += 1;
                if piece_windows % 5000 == 0 {
                    eprintln!(
                        "[p4_close] piece {:02} ({}): {} windows closed at raw_i={}/{} ({:.1}s)",
                        pi, lab, piece_windows, ep, n, t0.elapsed().as_secs_f64()
                    );
                }
                piece_patched_raw += ep - sp;
                i = ep;
                continue;
            } else {
                if let Some((close_i, retargeted)) = try_dirty_ancilla_retarget(&rows, i, &t_cur) {
                    for &er in &retargeted {
                        assert!(
                            named_arr(&er).1 == 0 || t_cur.row_has_p0(&er),
                            "retarget reverify failed in piece {} at raw_i={}", lab, i
                        );
                        t_cur.step(&er);
                    }
                    out_rows.extend_from_slice(&retargeted);
                    let ep = close_i + 1;
                    for &rr in &rows[i..ep] { t_shadow.step(&rr); }
                    sync_shadow_p0(&mut t_cur, &t_shadow, &mut out_rows, ep, n, &scratch_dead_r);
                    if ep >= ckpts.last().unwrap().0 + 65536 {
                        ckpts.push((ep, t_cur.clone()));
                    }
                    raw_to_out[ep] = out_rows.len();
                    contig_raw_start = ep;
                    piece_retarget += 1;
                    i = ep;
                    continue;
                }
                if try_hoist_m2_hmr(&mut rows, &mut dead_after_r, &mut scratch_dead_r, i, &t_cur, m2_bits) {
                    if s_cands.last().copied() == Some(i) { s_cands.pop(); }
                    piece_hoist += 1;
                    continue;
                }
                piece_failures += 1;
                let holes_cur = collect_holes(&t_cur_dup);
                let b_lo_kind = if last_barrier > 0 { rows[last_barrier - 1][0] } else { 0 };
                let b_hi_kind = if b_hi < n { rows[b_hi][0] } else { 0 };
                eprintln!(
                    "UNCLOSED #{} in piece {} ({}) raw_i={} row={:?} try_s={} b_lo={} (k{}) b_hi={} (k{}) non768={} holes={:?}",
                    piece_failures, pi, lab, i, r, try_s.len(), last_barrier, b_lo_kind, b_hi, b_hi_kind, t_cur.non768,
                    holes_cur
                );
                if piece_failures >= 5 {
                    eprintln!(
                        "[p4_close] PIECE FAIL-FAST piece {:02} ({}) after {} unclosed at raw_i={} ({:.1}s)",
                        pi, lab, piece_failures, i, t0.elapsed().as_secs_f64()
                    );
                    return Err(format!("piece {:02} ({}) unclosed>={} at raw_i={}", pi, lab, piece_failures, i));
                }
                if hard_bar {
                    last_barrier = i + 1;
                    s_cands.clear();
                }
                t_cur.step(&r);
                t_shadow.step(&r);
                out_rows.push(r);
                let mut skip_to = i + 1;
                while skip_to < b_hi && (named_arr(&rows[skip_to]).1 == 0 || !t_cur.row_has_p0(&rows[skip_to])) {
                    if t_cur.row_has_p0(&rows[skip_to]) { break; }
                    raw_to_out[skip_to] = out_rows.len();
                    t_cur.step(&rows[skip_to]);
                    t_shadow.step(&rows[skip_to]);
                    out_rows.push(rows[skip_to]);
                    skip_to += 1;
                }
                raw_to_out[skip_to] = out_rows.len();
                contig_raw_start = skip_to;
                i = skip_to;
                continue;
            }
        }

        if hard_bar {
            last_barrier = i + 1;
            s_cands.clear();
        }
        t_cur.step(&r);
        t_shadow.step(&r);
        out_rows.push(r);
        sync_shadow_p0(&mut t_cur, &t_shadow, &mut out_rows, i + 1, n, &scratch_dead_r);
        i += 1;
    }
    raw_to_out[n] = out_rows.len();

    if piece_failures > 0 {
        eprintln!(
            "[p4_close] PIECE FAIL-FAST piece {:02} ({}): unclosed={} windows={} barenco={} hoist={} ({:.1}s)",
            pi, lab, piece_failures, piece_windows, piece_barenco, piece_hoist, t0.elapsed().as_secs_f64()
        );
        return Err(format!("piece {:02} ({}) unclosed={}", pi, lab, piece_failures));
    }

    drop(rows);
    drop(dead_after_r);
    drop(scratch_dead_r);
    drop(ckpts);
    drop(raw_to_out);
    drop(s_cands);
    out_rows.shrink_to_fit();

    let edited_any = pre_edited || piece_windows > 0 || piece_barenco > 0 || piece_p1spec > 0 || piece_retarget > 0 || piece_hoist > 0;
    let births = collect_piece_p0_births(&out_rows, t_entry, m2_bits, pi, lab);
    eprintln!(
        "[p4_close] piece {:02} ({}): {} windows={} ({} raw) barenco={} p1spec={} retarget={} hoist={} | {} -> {} ({:+}) ({:.1}s)",
        pi,
        lab,
        if edited_any { "CLOSED" } else { "CLEAN" },
        piece_windows,
        piece_patched_raw,
        piece_barenco,
        piece_p1spec,
        piece_retarget,
        piece_hoist,
        n_orig,
        out_rows.len(),
        out_rows.len() as isize - n_orig as isize,
        t0.elapsed().as_secs_f64()
    );

    Ok(PieceResult {
        final_rows: out_rows,
        births,
        edited_any,
        n_orig,
        cancel: c_cnt,
        zdrop: z_cnt,
        gidney: g_cnt,
        p1_wrap: p1_cnt,
        windows: piece_windows,
        barenco: piece_barenco,
        p1_spec: piece_p1spec,
        retarget: piece_retarget,
        b_pair,
        b_single,
        b_slide,
    })
}

pub const T1B_LABELS: [&str; 32] = [
    "s00", "s01_b15", "s02", "s03_b15", "D2", "F_preA", "F_Ap_fold", "F_glue", "F_B",
    "s11_s12a", "H496I", "s12b_d2", "I_h1b", "s15_s16", "s17_bp15", "s18", "s19_bp15",
    "Dp_preA", "Dp_Ap_fold", "Dp_glue", "Dp_B", "Fp_preA", "Fp_Ap_fold", "Fp_glueB",
    "s27_s28a", "H496Ip", "s28b_d2", "s29", "H532Ip", "s29_tail", "s30_ip", "s31_rw9",
];

pub fn close_pieces(
    pieces: Vec<Vec<Row>>,
    m2_bits_map: HashMap<u16, usize>,
    threads: usize,
) -> Vec<Vec<Row>> {
    let npieces = pieces.len();
    assert_eq!(npieces, T1B_LABELS.len(), "p4_close_629: expected 32 t1b pieces");
    let t0 = Instant::now();
    let m2_bits = Arc::new(m2_bits_map);
    let nworkers = threads.clamp(1, 6).min(npieces.max(1));

    let in_slots: Arc<Vec<Mutex<Option<Vec<Row>>>>> =
        Arc::new(pieces.into_iter().map(|v| Mutex::new(Some(v))).collect());
    let raw_slots: Arc<Vec<Mutex<Option<(usize, Vec<Row>, usize, bool)>>>> =
        Arc::new((0..npieces).map(|_| Mutex::new(None)).collect());
    let tail_slots: Arc<Vec<Mutex<Option<Vec<Row>>>>> =
        Arc::new((0..npieces).map(|_| Mutex::new(None)).collect());
    let load_idx = Arc::new(AtomicUsize::new(0));
    std::thread::scope(|s| {
        for _ in 0..nworkers {
            let in_slots = Arc::clone(&in_slots);
            let raw_slots = Arc::clone(&raw_slots);
            let tail_slots = Arc::clone(&tail_slots);
            let load_idx = Arc::clone(&load_idx);
            s.spawn(move || loop {
                let pi = load_idx.fetch_add(1, Ordering::Relaxed);
                if pi >= npieces { break; }
                let mut raw = in_slots[pi].lock().unwrap().take().unwrap();
                let n_orig = raw.len();
                if pi + 1 == npieces && raw.len() >= 96 {
                    let tail96 = raw.split_off(raw.len() - 96);
                    *tail_slots[pi].lock().unwrap() = Some(tail96);
                }
                let (rows_c1, c1) = cancel_plain_self_inverse(raw);
                let (rows_nx, n768_1) = norm768_only(rows_c1, 0);
                let (rows_c2, c2) = if n768_1 > 0 { cancel_plain_self_inverse(rows_nx) } else { (rows_nx, 0) };
                let tot_c = c1 + c2;
                let pre_ed0 = tot_c > 0 || n768_1 > 0;
                *raw_slots[pi].lock().unwrap() = Some((n_orig, rows_c2, tot_c, pre_ed0));
            });
        }
    });
    drop(in_slots);
    eprintln!("[p4_close] Phase 1a normalized {} pieces ({:.1}s)", npieces, t0.elapsed().as_secs_f64());

    let mut t_entries: Vec<T> = Vec::with_capacity(npieces);
    let mut t_raw = T::new(true, false);
    let mut piece_sizes = vec![0usize; npieces];
    for pi in 0..npieces {
        t_entries.push(t_raw.clone());
        let guard = raw_slots[pi].lock().unwrap();
        let tup = guard.as_ref().unwrap();
        piece_sizes[pi] = tup.0;
        for &r in &tup.1 {
            t_raw.step(&r);
        }
    }
    eprintln!("[p4_close] Phase 1b scanned exact piece entries ({:.1}s)", t0.elapsed().as_secs_f64());

    let mut order: Vec<usize> = (0..npieces).collect();
    order.sort_by_key(|&p| {
        let lab = T1B_LABELS[p];
        let canary = matches!(
            lab,
            "F_B" | "D2" | "Fp_glueB" | "Dp_B" | "F_Ap_fold" | "I_h1b" | "s29" | "Fp_preA" | "Dp_preA" | "s12b_d2" | "s28b_d2"
        );
        (!canary, std::cmp::Reverse(piece_sizes[p]))
    });

    let results_arc: Arc<Vec<Mutex<Option<Result<PieceResult, String>>>>> =
        Arc::new((0..npieces).map(|_| Mutex::new(None)).collect());
    let work_idx = Arc::new(AtomicUsize::new(0));
    std::thread::scope(|s| {
        for _ in 0..nworkers {
            let raw_slots = Arc::clone(&raw_slots);
            let results_arc = Arc::clone(&results_arc);
            let work_idx = Arc::clone(&work_idx);
            let order_ref = &order;
            let t_entries_ref = &t_entries;
            let m2_ref = Arc::clone(&m2_bits);
            s.spawn(move || loop {
                let wi = work_idx.fetch_add(1, Ordering::Relaxed);
                if wi >= order_ref.len() { break; }
                let pi = order_ref[wi];
                let (n_orig, rows1, cancel1, pre_ed0) = raw_slots[pi].lock().unwrap().take().unwrap();
                let allow_zdrop = T1B_LABELS[pi] != "Fp_preA";
                let res = process_piece(pi, T1B_LABELS[pi], n_orig, rows1, cancel1, pre_ed0, &t_entries_ref[pi], &m2_ref, allow_zdrop, t0);
                *results_arc[pi].lock().unwrap() = Some(res);
            });
        }
    });
    drop(t_entries);
    drop(raw_slots);
    eprintln!("[p4_close] Phase 2 parallel closure finished ({:.1}s)", t0.elapsed().as_secs_f64());

    let mut piece_errs: Vec<String> = Vec::new();
    let mut results: Vec<PieceResult> = Vec::with_capacity(npieces);
    for pi in 0..npieces {
        match results_arc[pi].lock().unwrap().take().unwrap() {
            Ok(res) => results.push(res),
            Err(e) => piece_errs.push(e),
        }
    }
    assert!(piece_errs.is_empty(), "p4_close_629 failed: {:?}", piece_errs);

    let mut t_packer = T::new(true, false);
    let mut global_sync_cnt = 0usize;
    for pi in 0..npieces {
        let res = &mut results[pi];
        let n_rows = res.final_rows.len();
        let mut bi = 0usize;
        let mut synced_rows: Option<Vec<Row>> = None;

        for idx in 0..=n_rows {
            let mut sbit0_opt: Option<u16> = None;
            let mut need_lanes: Vec<u16> = Vec::new();
            while bi < res.births.len() && (res.births[bi].0 as usize) == idx {
                let (_bpos, ql, sb) = res.births[bi];
                bi += 1;
                if !t_packer.is_p0(ql as usize) && !need_lanes.contains(&ql) {
                    if sbit0_opt.is_none() { sbit0_opt = Some(sb); }
                    need_lanes.push(ql);
                }
            }
            if !need_lanes.is_empty() && t_packer.non768 == 0 && t_packer.zr != [0; 10] {
                if let Some(sbit0) = sbit0_opt {
                    let sr = synced_rows.get_or_insert_with(|| {
                        let mut v = Vec::with_capacity(n_rows + 128);
                        v.extend_from_slice(&res.final_rows[..idx]);
                        v
                    });
                    for &ql in &need_lanes {
                        let hmr = [12, ql, sbit0, NIL];
                        assert!(
                            t_packer.row_has_p0(&hmr),
                            "GLOBAL T_PACKER SYNC failed in piece {:02} ({}) idx={} ql={}",
                            pi, T1B_LABELS[pi], idx, ql
                        );
                        t_packer.step(&hmr);
                        sr.push(hmr);
                        global_sync_cnt += 1;
                    }
                    let clr = [4, sbit0, NIL, NIL];
                    t_packer.step(&clr);
                    sr.push(clr);
                    res.edited_any = true;
                }
            }
            if idx < n_rows {
                let r = res.final_rows[idx];
                assert!(
                    !matches!(r[0], 10 | 11 | 14),
                    "UNSUPPORTED KIND in piece {:02} ({}) at idx={} row={:?}",
                    pi, T1B_LABELS[pi], idx, r
                );
                assert!(
                    named_arr(&r).1 == 0 || t_packer.row_has_p0(&r),
                    "GLOBAL T_PACKER P0 FAILED in piece {:02} ({}) at idx={} row={:?}",
                    pi, T1B_LABELS[pi], idx, r
                );
                t_packer.step(&r);
                if let Some(ref mut sr) = synced_rows {
                    sr.push(r);
                }
            }
        }
        if let Some(sr) = synced_rows {
            res.final_rows = sr;
        }
        if pi + 1 == npieces {
            if let Some(tail96) = tail_slots[pi].lock().unwrap().take() {
                for &tr in &tail96 {
                    assert!(
                        named_arr(&tr).1 == 0 || t_packer.row_has_p0(&tr),
                        "GLOBAL T_PACKER TAIL96 P0 FAILED in piece {:02} ({}) row={:?}",
                        pi, T1B_LABELS[pi], tr
                    );
                    t_packer.step(&tr);
                }
                res.final_rows.extend_from_slice(&tail96);
                res.edited_any = true;
            }
        }
        res.births = Vec::new();
    }
    eprintln!(
        "[p4_close] Phase 3 GLOBAL T_PACKER verified 0 unclosed across {} pieces (syncs={}) ({:.1}s)",
        npieces, global_sync_cnt, t0.elapsed().as_secs_f64()
    );

    let out_pieces: Vec<Vec<Row>> = results.into_iter().map(|r| r.final_rows).collect();
    let total_out: usize = out_pieces.iter().map(|v| v.len()).sum();
    assert_eq!(total_out, 2_971_798_947, "p4_close_629: unexpected total_out");
    out_pieces
}
