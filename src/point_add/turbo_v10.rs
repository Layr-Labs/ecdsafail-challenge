//! turbo_v10 (claude-turbo10): V4-staged residual-Toffoli census (dev token `C10`) and the turbo_v10 pass family.
//!
//! The census is read-only: it classifies every CCX/CCZ of a stream with a 128-bit XOR/AND-hash value model
//! (the hold_v2 model, extended to classical bits and condition frames), so the next exact pass can be aimed at the
//! residual structure of the V4 staged streams instead of the old 3REG ones.

use super::lane_a_post::{self, Chunks, Pool};
use crate::circuit::{Op, OperationType as K, NO_BIT, NO_QUBIT};
use std::collections::BTreeMap;

/// turbo_v10 fixpoint round (step 14): on V4 staged streams the late passes (HOLD_V3, LAZY_PHASE, MABSORB, the
/// Nachschlag) leave new front-end and hold sites behind; one more FAST_SYM + RUN_CANCEL + MBU + HOLD_V3 + cleanup
/// round collects them. Every pass is the existing exact, fuzzed pass; only the order is new.
pub const ROUND2: bool = true;
pub fn round2_on() -> bool {
    std::env::var("TURBO_V10_ROUND2").map(|v| v != "0").unwrap_or(ROUND2)
}

pub fn round2(mut cur: Chunks, pool: &Pool) -> Chunks {
    use super::{fast_sym_opt, hold_v2, run_cancel, turbo_post};
    let (c, l) = fast_sym_opt::run_chunks(cur, pool, fast_sym_opt::SymOptCfg::default());
    cur = c;
    eprintln!("TURBO_POST step=14.1 {l}");
    let (c, l) = run_cancel::run_chunks(cur, pool);
    cur = c;
    eprintln!("TURBO_POST step=14.2 {l}");
    let (c, l) = lane_a_post::run_pass(lane_a_post::Pass::Mbu(lane_a_post::HOLD), cur, pool);
    cur = c;
    eprintln!("TURBO_POST step=14.3 {l}");
    let (c, l) = hold_v2::run_chunks(cur, pool, hold_v2::HoldV2Cfg::default());
    cur = c;
    eprintln!("TURBO_POST step=14.4 {l}");
    turbo_post::cleanup(cur, pool)
}

const ONE: u128 = 0x9e37_79b9_7f4a_7c15_f39c_c060_5ced_c834;

#[inline]
fn mix(mut z: u128) -> u128 {
    z = (z ^ (z >> 67)).wrapping_mul(0xbf58_476d_1ce4_e5b9_94d0_49bb_1331_11eb);
    z = (z ^ (z >> 61)).wrapping_mul(0x94d0_49bb_1331_11eb_bf58_476d_1ce4_e5b9);
    z ^ (z >> 59)
}

#[inline]
fn canon(k: u128) -> (u128, bool) {
    let nk = k ^ ONE;
    if k <= nk { (k, false) } else { (nk, true) }
}

#[inline]
fn and_hash(x: u128, y: u128) -> u128 {
    if x == 0 || y == 0 || x ^ y == ONE {
        return 0;
    }
    if x == y || y == ONE {
        return x;
    }
    if x == ONE {
        return y;
    }
    let (xc, xn) = canon(x);
    let (yc, yn) = canon(y);
    let (a, b) = if xc < yc { (xc, yc) } else { (yc, xc) };
    let mut base = mix(mix(a ^ 0x5851_f42d_4c95_7f2d_1405_7b7e_f767_814f).wrapping_add(b.rotate_left(17)) ^ 0x2545_f491_4f6c_dd1d);
    if base == 0 || base == ONE {
        base = 1;
    }
    let mut res = base;
    if xn {
        res ^= yc;
    }
    if yn {
        res ^= xc;
    }
    if xn && yn {
        res ^= ONE;
    }
    res
}

#[inline]
fn qi(q: crate::circuit::QubitId) -> usize {
    if q == NO_QUBIT { usize::MAX } else { q.0 as usize }
}

fn bucket(x: usize) -> usize {
    match x {
        0 => 0,
        1 => 1,
        2 => 2,
        3..=4 => 3,
        5..=8 => 4,
        9..=16 => 5,
        17..=32 => 6,
        33..=64 => 7,
        65..=128 => 8,
        _ => 9,
    }
}
const BUCKET_NAMES: [&str; 10] = ["0", "1", "2", "3-4", "5-8", "9-16", "17-32", "33-64", "65-128", "129+"];

#[derive(Default, Clone, Copy)]
struct Birth {
    pos: u64,
    prod: u128,
    c1: u32,
    c2: u32,
    w: f64,
}

/// Read-only census of a stream (see module doc). Returns a multi-line report.
pub fn census(ops: &[Op]) -> String {
    let t0 = std::time::Instant::now();
    let mut nq = 0usize;
    let mut nb = 0usize;
    for o in ops {
        for q in [o.q_target, o.q_control1, o.q_control2] {
            if q != NO_QUBIT {
                nq = nq.max(q.0 as usize + 1);
            }
        }
        for b in [o.c_target, o.c_condition] {
            if b != NO_BIT {
                nb = nb.max(b.0 as usize + 1);
            }
        }
    }
    let mut seed: u128 = 0x1234_5678_9abc_def0_0fed_cba9_8765_4321;
    let mut fresh = move || {
        seed = mix(seed.wrapping_add(0x9e37_79b9_7f4a_7c15_0000_0000_0000_0001));
        if seed == 0 || seed == ONE { seed ^= 3; }
        seed
    };
    let mut val = vec![0u128; nq];
    let mut bit = vec![0u128; nb.max(1)];
    for o in ops {
        if o.kind == K::AppendToRegister {
            if o.q_target != NO_QUBIT {
                val[o.q_target.0 as usize] = fresh();
            }
            if o.c_target != NO_BIT {
                bit[o.c_target.0 as usize] = fresh();
            }
        }
    }
    let mut nzero = val.iter().filter(|&&v| v == 0).count();
    // condition frames: (cond hash, weight)
    let mut frames: Vec<(u128, f64)> = vec![];
    let mut cur_c: u128 = ONE;
    let mut cur_w: f64 = 1.0;
    let mut kinds: BTreeMap<String, (u64, f64)> = BTreeMap::new();
    // CCX classes: name -> (native, expected)
    let mut cls: BTreeMap<&'static str, (u64, f64)> = BTreeMap::new();
    let add = |m: &mut BTreeMap<&'static str, (u64, f64)>, k: &'static str, w: f64| {
        let e = m.entry(k).or_insert((0, 0.0));
        e.0 += 1;
        e.1 += w;
    };
    let mut deaths: BTreeMap<&'static str, (u64, f64)> = BTreeMap::new();
    let mut birth: Vec<Option<Birth>> = vec![None; nq];
    let mut zero_hist = [(0u64, 0f64); 10];
    let mut life_hist: BTreeMap<&'static str, [u64; 12]> = BTreeMap::new();
    // toggle-run lengths: consecutive CCX toggles into one target with no read of it in between
    let mut run_len = vec![0u32; nq];
    let mut run_hist = [0u64; 10];
    // last product value per target computed into zero and measured: to find recomputes of the same product
    let mut prod_seen: std::collections::BTreeMap<u128, u64> = std::collections::BTreeMap::new();
    let mut recompute_gap = [0u64; 12];
    let mut recompute_same_ctrl = 0u64;
    let lg = |g: u64| -> usize { (64 - g.leading_zeros() as usize).min(11) };
    let set_val = |val: &mut Vec<u128>, nzero: &mut usize, q: usize, v: u128| {
        let old = val[q];
        if old == 0 && v != 0 {
            *nzero -= 1;
        } else if old != 0 && v == 0 {
            *nzero += 1;
        }
        val[q] = v;
    };
    let close_run = |run_len: &mut Vec<u32>, run_hist: &mut [u64; 10], q: usize| {
        if q < run_len.len() && run_len[q] > 0 {
            run_hist[bucket(run_len[q] as usize)] += 1;
            run_len[q] = 0;
        }
    };
    let mut motifs: BTreeMap<(&'static str, String), (u64, usize)> = BTreeMap::new();
    let mut zprof: Vec<u16> = Vec::with_capacity(ops.len());
    let mut ivs: Vec<(usize, usize)> = vec![];
    let mut pos: u64 = 0;
    for (oi, o) in ops.iter().enumerate() {
        pos += 1;
        zprof.push(nzero.min(u16::MAX as usize) as u16);
        let (t, c1, c2) = (qi(o.q_target), qi(o.q_control1), qi(o.q_control2));
        let mut c = cur_c;
        let mut w = cur_w;
        if o.c_condition != NO_BIT && o.kind != K::PushCondition {
            c = and_hash(c, bit[o.c_condition.0 as usize]);
            w *= 0.5;
        }
        {
            let e = kinds.entry(format!("{:?}{}", o.kind, if o.c_condition != NO_BIT && o.kind != K::PushCondition { "|c" } else { "" })).or_insert((0, 0.0));
            e.0 += 1;
            e.1 += w;
        }
        // reads end toggle runs
        match o.kind {
            K::CCX => {
                close_run(&mut run_len, &mut run_hist, c1);
                close_run(&mut run_len, &mut run_hist, c2);
            }
            K::CX | K::CZ | K::CCZ | K::Z | K::Hmr | K::R | K::Swap => {
                for q in [t, c1, c2] {
                    close_run(&mut run_len, &mut run_hist, q);
                }
            }
            _ => {}
        }
        match o.kind {
            K::PushCondition => {
                frames.push((cur_c, cur_w));
                cur_c = and_hash(cur_c, bit[o.c_condition.0 as usize]);
                cur_w *= 0.5;
            }
            K::PopCondition => {
                if let Some((cc, ww)) = frames.pop() {
                    cur_c = cc;
                    cur_w = ww;
                }
            }
            K::X => {
                let nv = val[t] ^ c;
                set_val(&mut val, &mut nzero, t, nv);
                close_run(&mut run_len, &mut run_hist, t);
            }
            K::CX => {
                let d = and_hash(c, val[c1]);
                let nv = val[t] ^ d;
                if let Some(b) = birth[t].take() {
                    let k = if d == 0 { birth[t] = Some(b); "" } else { "cx_overwrite" };
                    if !k.is_empty() {
                        add(&mut deaths, k, b.w);
                    }
                }
                set_val(&mut val, &mut nzero, t, nv);
            }
            K::Swap => {
                let (a, bq) = (t, c1);
                let d = and_hash(c, val[a] ^ val[bq]);
                let (na, nbv) = (val[a] ^ d, val[bq] ^ d);
                set_val(&mut val, &mut nzero, a, na);
                set_val(&mut val, &mut nzero, bq, nbv);
                if c == ONE {
                    birth.swap(a, bq);
                } else {
                    for q in [a, bq] {
                        if let Some(b) = birth[q].take() {
                            add(&mut deaths, "cond_swap", b.w);
                        }
                    }
                }
            }
            K::Hmr | K::R => {
                let before = val[t];
                if let Some(b) = birth[t].take() {
                    let k = if before == b.prod { "hmr_mbu" } else if before == 0 { "hmr_after_zero" } else { "hmr_modified" };
                    add(&mut deaths, k, b.w);
                    let gap = pos - b.pos;
                    life_hist.entry(k).or_insert([0; 12])[lg(gap)] += 1;
                    if k == "hmr_mbu" {
                        prod_seen.insert(b.prod, pos);
                    }
                }
                let nv = if c == ONE { 0 } else { and_hash(c ^ ONE, before) };
                set_val(&mut val, &mut nzero, t, nv);
                if o.kind == K::Hmr && o.c_target != NO_BIT {
                    let m = fresh();
                    let ob = bit[o.c_target.0 as usize];
                    bit[o.c_target.0 as usize] = if c == ONE { m } else { ob ^ and_hash(c, m ^ ob) };
                }
                close_run(&mut run_len, &mut run_hist, t);
            }
            K::BitInvert => {
                let b = o.c_target.0 as usize;
                bit[b] ^= c;
            }
            K::BitStore0 => {
                let b = o.c_target.0 as usize;
                bit[b] = if c == ONE { 0 } else { and_hash(c ^ ONE, bit[b]) };
            }
            K::BitStore1 => {
                let b = o.c_target.0 as usize;
                bit[b] = if c == ONE { ONE } else { bit[b] ^ and_hash(c, bit[b] ^ ONE) };
            }
            K::CCX | K::CCZ => {
                zero_hist[bucket(nzero)].0 += 1;
                zero_hist[bucket(nzero)].1 += w;
                let cond = c != ONE;
                if o.kind == K::CCZ {
                    add(&mut cls, if cond { "ccz_cond" } else { "ccz" }, w);
                } else {
                    let p = and_hash(val[c1], val[c2]);
                    let before = val[t];
                    let k: &'static str = if val[c1] == 0 || val[c2] == 0 || p == 0 {
                        "ccx_never_fires"
                    } else if val[c1] == ONE || val[c2] == ONE || val[c1] == val[c2] || val[c1] ^ val[c2] == ONE {
                        "ccx_clifford_ctrl"
                    } else if before == 0 {
                        if cond { "ccx_into_zero_cond" } else { "ccx_into_zero" }
                    } else if before == p {
                        if cond { "ccx_uncompute_cond" } else { "ccx_uncompute" }
                    } else if cond {
                        "ccx_toggle_cond"
                    } else {
                        "ccx_toggle"
                    };
                    add(&mut cls, k, w);
                    if k.starts_with("ccx_toggle") || k == "ccx_uncompute" || k == "ccx_clifford_ctrl" {
                        motifs.entry((k, motif(ops, oi))).or_insert((0, oi)).0 += 1;
                    }
                    let d = and_hash(c, p);
                    let nv = before ^ d;
                    // births and deaths
                    if let Some(b) = birth[t].take() {
                        if nv == 0 && before == b.prod {
                            let same = (b.c1 as usize == c1 && b.c2 as usize == c2) || (b.c1 as usize == c2 && b.c2 as usize == c1);
                            let k2 = if same { "ccx_uncompute_same_wires" } else { "ccx_uncompute_other_wires" };
                            add(&mut deaths, k2, b.w);
                            life_hist.entry(k2).or_insert([0; 12])[lg(pos - b.pos)] += 1;
                        } else {
                            add(&mut deaths, "ccx_toggle_onto", b.w);
                        }
                    }
                    if k == "ccx_into_zero" {
                        if let Some(&last) = prod_seen.get(&p) {
                            recompute_gap[lg(pos - last)] += 1;
                            ivs.push((last as usize, oi));
                            let _ = &mut recompute_same_ctrl;
                        }
                        birth[t] = Some(Birth { pos, prod: p, c1: c1 as u32, c2: c2 as u32, w });
                    }
                    if k == "ccx_toggle" || k == "ccx_toggle_cond" || k == "ccx_into_zero" {
                        run_len[t] += 1;
                    }
                    set_val(&mut val, &mut nzero, t, nv);
                }
            }
            _ => {}
        }
    }
    let mut s = String::new();
    use std::fmt::Write;
    let _ = writeln!(s, "C10 ops={} nq={nq} nb={nb} census_s={:.1}", ops.len(), t0.elapsed().as_secs_f64());
    for (k, (n, e)) in &kinds {
        let _ = writeln!(s, "C10 kind {k:14} n={n} exp={e:.1}");
    }
    for (k, (n, e)) in &cls {
        let _ = writeln!(s, "C10 class {k:28} n={n} exp={e:.1}");
    }
    for (k, (n, e)) in &deaths {
        let _ = writeln!(s, "C10 death {k:28} n={n} exp={e:.1}");
    }
    for (k, h) in &life_hist {
        let _ = writeln!(s, "C10 life_log2 {k:28} {:?}", h);
    }
    for (i, (n, e)) in zero_hist.iter().enumerate() {
        let _ = writeln!(s, "C10 zero_wires_at_ccx {:7} n={n} exp={e:.1}", BUCKET_NAMES[i]);
    }
    for (i, n) in run_hist.iter().enumerate() {
        let _ = writeln!(s, "C10 toggle_run_len {:7} n={n}", BUCKET_NAMES[i]);
    }
    let _ = writeln!(s, "C10 recompute_of_measured_product_gap_log2 {:?}", recompute_gap);
    {
        // min idle-zero wires over each recompute interval (block mins of 4096)
        const BS: usize = 4096;
        let bm: Vec<u16> = zprof.chunks(BS).map(|c| *c.iter().min().unwrap()).collect();
        let rmin = |a: usize, b: usize| -> u16 {
            let mut m = u16::MAX;
            let mut i = a;
            while i < b {
                if i % BS == 0 && i + BS <= b { m = m.min(bm[i / BS]); i += BS; } else { m = m.min(zprof[i]); i += 1; }
            }
            m
        };
        let mut h = [0u64; 10];
        for &(a, b) in &ivs { h[bucket(rmin(a, b) as usize)] += 1; }
        for i in 0..10 { let _ = writeln!(s, "C10 recompute_interval_min_zero_wires {:7} n={}", BUCKET_NAMES[i], h[i]); }
        let mut zh = [0u64; 10];
        for &z in &zprof { zh[bucket(z as usize)] += 1; }
        for i in 0..10 { let _ = writeln!(s, "C10 zero_wires_at_op {:7} n={}", BUCKET_NAMES[i], zh[i]); }
    }
    let mut mv: Vec<_> = motifs.into_iter().collect();
    mv.sort_by(|a, b| b.1 .0.cmp(&a.1 .0).then(a.0.cmp(&b.0)));
    let mut per: BTreeMap<&'static str, usize> = BTreeMap::new();
    for ((k, m), (n, first)) in mv {
        let e = per.entry(k).or_insert(0);
        *e += 1;
        if *e <= 25 {
            let _ = writeln!(s, "C10 motif {k} n={n} first={first} :: {m}");
        }
    }
    s
}

/// Local shape of the CCX at `i`: up to 4 ops before and after that touch one of its three wires (scanning at most
/// 96 ops each way), wires renamed: a/b = controls, t = target, then x,y,z,... in order of appearance.
fn motif(ops: &[Op], i: usize) -> String {
    let o = ops[i];
    let set = [o.q_control1, o.q_control2, o.q_target];
    let touches = |p: &Op| {
        [p.q_target, p.q_control1, p.q_control2].iter().any(|q| *q != NO_QUBIT && set.contains(q))
    };
    let mut before = vec![];
    let mut j = i;
    while j > 0 && i - j < 96 && before.len() < 4 {
        j -= 1;
        let p = &ops[j];
        if matches!(p.kind, K::PushCondition | K::PopCondition) {
            before.push(j);
            continue;
        }
        if touches(p) {
            before.push(j);
        }
    }
    before.reverse();
    let mut after = vec![];
    let mut j = i + 1;
    while j < ops.len() && j - i < 96 && after.len() < 4 {
        let p = &ops[j];
        if matches!(p.kind, K::PushCondition | K::PopCondition) || touches(p) {
            after.push(j);
        }
        j += 1;
    }
    let mut names: Vec<(crate::circuit::QubitId, char)> = vec![(o.q_control1, 'a'), (o.q_control2, 'b'), (o.q_target, 't')];
    let mut next = b'x';
    let mut name = |q: crate::circuit::QubitId, names: &mut Vec<(crate::circuit::QubitId, char)>| -> char {
        if q == NO_QUBIT {
            return '_';
        }
        if let Some(&(_, c)) = names.iter().find(|(qq, _)| *qq == q) {
            return c;
        }
        let c = next as char;
        next = next.wrapping_add(1);
        names.push((q, c));
        c
    };
    let mut out = String::new();
    let mut fmt = |p: &Op, out: &mut String, names: &mut Vec<(crate::circuit::QubitId, char)>| {
        let k = match p.kind {
            K::CCX => "CCX",
            K::CX => "CX",
            K::X => "X",
            K::CZ => "CZ",
            K::Z => "Z",
            K::CCZ => "CCZ",
            K::Hmr => "Hmr",
            K::R => "R",
            K::Swap => "Sw",
            K::PushCondition => "Push",
            K::PopCondition => "Pop",
            _ => "?",
        };
        out.push_str(k);
        out.push('(');
        for q in [p.q_control1, p.q_control2, p.q_target] {
            if q != NO_QUBIT {
                out.push(name(q, names));
            }
        }
        out.push(')');
        if p.c_condition != NO_BIT && p.kind != K::PushCondition {
            out.push_str("|c");
        }
        out.push(' ');
    };
    for &j in &before {
        fmt(&ops[j], &mut out, &mut names);
    }
    out.push_str("[");
    fmt(&o, &mut out, &mut names);
    out.push_str("] ");
    for &j in &after {
        fmt(&ops[j], &mut out, &mut names);
    }
    out
}

/// Frame census (dev token `C10F`): CCX per PushCondition frame, and a few example frames printed in full.
pub fn frame_census(ops: &[Op]) -> String {
    use std::fmt::Write;
    let mut s = String::new();
    let mut stack: Vec<(usize, u64, u64)> = vec![]; // (start, ccx, ops)
    let mut hist = [0u64; 10];
    let mut hist_t = [0u64; 10];
    let mut shown = 0;
    let show_min: u64 = std::env::var("C10F_MIN").ok().and_then(|v| v.parse().ok()).unwrap_or(8);
    let show_n: usize = std::env::var("C10F_N").ok().and_then(|v| v.parse().ok()).unwrap_or(3);
    let mut by_shape: BTreeMap<String, (u64, u64)> = BTreeMap::new();
    for (i, o) in ops.iter().enumerate() {
        match o.kind {
            K::PushCondition => stack.push((i, 0, 0)),
            K::PopCondition => {
                if let Some((st, nc, no)) = stack.pop() {
                    hist[bucket(nc as usize)] += 1;
                    hist_t[bucket(nc as usize)] += nc;
                    // shape: kinds sequence compressed (runs)
                    let mut shape = String::new();
                    let mut last = "";
                    let mut run = 0;
                    for p in &ops[st..=i] {
                        let k = match p.kind { K::CCX => "T", K::CX => "c", K::X => "x", K::CZ => "z", K::Hmr => "H", K::PushCondition => "(", K::PopCondition => ")", K::Swap => "s", K::Z => "Z", K::CCZ => "Q", _ => "?" };
                        if k == last { run += 1; } else {
                            if run > 1 { let _ = write!(shape, "{run}"); }
                            shape.push_str(k);
                            last = k;
                            run = 1;
                        }
                        if shape.len() > 120 { break; }
                    }
                    if run > 1 { let _ = write!(shape, "{run}"); }
                    let e = by_shape.entry(shape).or_insert((0, 0));
                    e.0 += 1;
                    e.1 += nc;
                    if nc >= show_min && shown < show_n {
                        shown += 1;
                        let _ = writeln!(s, "C10F example frame at {st} ccx={nc} ops={no} (context 12 before):");
                        let a = st.saturating_sub(12);
                        for (j, p) in ops[a..=i.min(st + 200)].iter().enumerate() {
                            let _ = writeln!(s, "C10F   {:9} {:?} t={} c1={} c2={} ct={} cc={}", a + j, p.kind, p.q_target.0 as i64,
                                p.q_control1.0 as i64, p.q_control2.0 as i64, p.c_target.0 as i64, p.c_condition.0 as i64);
                        }
                    }
                    if let Some(top) = stack.last_mut() {
                        top.1 += nc;
                        top.2 += no;
                    }
                }
            }
            _ => {
                if let Some(top) = stack.last_mut() {
                    top.2 += 1;
                    if o.kind == K::CCX || o.kind == K::CCZ {
                        top.1 += 1;
                    }
                }
            }
        }
    }
    for i in 0..10 {
        let _ = writeln!(s, "C10F frames_with_ccx {:7} n={} ccx={}", BUCKET_NAMES[i], hist[i], hist_t[i]);
    }
    let mut v: Vec<_> = by_shape.into_iter().collect();
    v.sort_by(|a, b| b.1 .1.cmp(&a.1 .1).then(a.0.cmp(&b.0)));
    for (sh, (n, t)) in v.iter().take(25) {
        let _ = writeln!(s, "C10F shape n={n} ccx={t} :: {sh}");
    }
    s
}

/// Print ops [from, to) (dev token `C10W`, range from C10W=from,to).
pub fn window(ops: &[Op]) -> String {
    use std::fmt::Write;
    let spec = std::env::var("C10W").unwrap_or_default();
    let mut s = String::new();
    for part in spec.split(';') {
        let v: Vec<usize> = part.split(',').filter_map(|x| x.trim().parse().ok()).collect();
        if v.len() != 2 { continue; }
        let _ = writeln!(s, "C10W ---- {}..{}", v[0], v[1]);
        for i in v[0]..v[1].min(ops.len()) {
            let p = ops[i];
            let _ = writeln!(s, "C10W {:9} {:?} t={} c1={} c2={} ct={} cc={}", i, p.kind, p.q_target.0 as i64,
                p.q_control1.0 as i64, p.q_control2.0 as i64, p.c_target.0 as i64, p.c_condition.0 as i64);
        }
    }
    s
}

#[inline]
fn self_inverse_unitary(o: &Op) -> bool {
    matches!(o.kind, K::X | K::CX | K::CCX | K::Swap | K::CZ | K::Z | K::CCZ | K::Neg)
}

/// Mirror-sandwich census (dev token `C10L`): for every outermost conditioned region P (a PushCondition frame, or a
/// maximal run of ops carrying the same `c_condition`), the length of the exact mirror C ... C^-1 around it
/// (op[s-1-k] == op[e+1+k], self-inverse unitaries only). Moving C and C^-1 into the condition is exact when P
/// does not write a bit C reads; it saves half of C's Toffolis per side pair.
pub fn mirror_census(ops: &[Op]) -> String {
    use std::fmt::Write;
    let mut s = String::new();
    let n = ops.len();
    let mut depth = 0usize;
    let mut i = 0usize;
    let mut regions = 0u64;
    let mut with_mirror = 0u64;
    let mut ccx_mirror = 0u64;
    let mut len_hist = [0u64; 10];
    let mut ccx_hist = [0u64; 10];
    let mut kinds: BTreeMap<&'static str, (u64, u64)> = BTreeMap::new();
    while i < n {
        let o = &ops[i];
        if o.kind == K::PushCondition {
            if depth == 0 {
                // find matching pop
                let mut d = 0usize;
                let mut j = i;
                while j < n {
                    match ops[j].kind {
                        K::PushCondition => d += 1,
                        K::PopCondition => {
                            d -= 1;
                            if d == 0 {
                                break;
                            }
                        }
                        _ => {}
                    }
                    j += 1;
                }
                let (l, c) = mirror_len(ops, i, j);
                regions += 1;
                len_hist[bucket(l)] += 1;
                if l > 0 {
                    with_mirror += 1;
                    ccx_mirror += c;
                    ccx_hist[bucket(c as usize)] += 1;
                    let e = kinds.entry("frame").or_insert((0, 0));
                    e.0 += 1;
                    e.1 += c;
                }
                i = j + 1;
                continue;
            }
        }
        if o.kind == K::PushCondition { depth += 1; }
        if o.kind == K::PopCondition { depth = depth.saturating_sub(1); }
        if depth == 0 && o.c_condition != NO_BIT && o.kind != K::PushCondition && o.kind != K::PopCondition {
            let b = o.c_condition;
            let mut j = i;
            while j + 1 < n && ops[j + 1].c_condition == b && !matches!(ops[j + 1].kind, K::PushCondition | K::PopCondition) {
                j += 1;
            }
            let (l, c) = mirror_len(ops, i, j);
            regions += 1;
            len_hist[bucket(l)] += 1;
            if l > 0 {
                with_mirror += 1;
                ccx_mirror += c;
                ccx_hist[bucket(c as usize)] += 1;
                let key: &'static str = match o.kind { K::CZ => "run_cz", K::Z => "run_z", K::CCZ => "run_ccz", K::X => "run_x", K::CX => "run_cx", K::CCX => "run_ccx", K::Neg => "run_neg", _ => "run_other" };
                let e = kinds.entry(key).or_insert((0, 0));
                e.0 += 1;
                e.1 += c;
            }
            i = j + 1;
            continue;
        }
        i += 1;
    }
    let _ = writeln!(s, "C10L regions={regions} with_mirror={with_mirror} ccx_in_mirrors(one side)={ccx_mirror}");
    for (k, (a, b)) in &kinds {
        let _ = writeln!(s, "C10L kind {k} regions={a} ccx_one_side={b}");
    }
    for i in 0..10 {
        let _ = writeln!(s, "C10L mirror_len {:7} regions={}   | ccx_one_side {:7} regions={}", BUCKET_NAMES[i], len_hist[i], BUCKET_NAMES[i], ccx_hist[i]);
    }
    s
}

/// (mirror length, CCX count on one side) around region [s, e] (inclusive).
fn mirror_len(ops: &[Op], s: usize, e: usize) -> (usize, u64) {
    let mut k = 0usize;
    let mut c = 0u64;
    while s >= k + 1 && e + 1 + k < ops.len() {
        let a = &ops[s - 1 - k];
        let b = &ops[e + 1 + k];
        if a != b || !self_inverse_unitary(a) || a.c_condition != NO_BIT {
            break;
        }
        if a.kind == K::CCX || a.kind == K::CCZ {
            c += 1;
        }
        k += 1;
    }
    (k, c)
}

/// 64 valid secp256k1 additions loaded into a fresh state: (qubits, bits).
pub fn sim_start(ops: &[Op], seed: u64) -> (Vec<u64>, Vec<u64>) {
    use crate::weierstrass_elliptic_curve::WeierstrassEllipticCurve;
    use sha3::digest::{ExtendableOutput, Update};
    type U = ruint::aliases::U256;
    let hx = |h: &str| U::from_str_radix(h, 16).unwrap();
    let curve = WeierstrassEllipticCurve {
        modulus: hx("FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F"),
        a: U::ZERO,
        b: U::from(7u64),
        gx: hx("79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798"),
        gy: hx("483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8"),
        order: hx("FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141"),
    };
    let mut st = seed ^ 0x9E37_79B9_7F4A_7C15;
    let mut next = move || {
        st ^= st << 13;
        st ^= st >> 7;
        st ^= st << 17;
        st
    };
    let mut scalar = || U::from_limbs([next(), next(), next(), next() >> 8]) + U::from(1u64);
    let (nq, nb, _, regs) = crate::circuit::analyze_ops(ops.iter());
    let mut h = sha3::Shake256::default();
    h.update(b"turbo-v10-sim-census");
    let mut xof = h.finalize_xof();
    let mut sim = crate::sim::Simulator::new(nq as usize, (nb as usize).max(1), &mut xof);
    for k in 0..64 {
        let (k1, k2) = (scalar(), scalar());
        let t = curve.mul(curve.gx, curve.gy, k1);
        let o = curve.mul(curve.gx, curve.gy, k2);
        sim.set_register(&regs[0], t.0, k);
        sim.set_register(&regs[1], t.1, k);
        sim.set_register(&regs[2], o.0, k);
        sim.set_register(&regs[3], o.1, k);
    }
    (sim.qubits.clone(), sim.bits.clone())
}

/// Simulation census (dev token `C10S`): every CCX cross-tabulated hash class x sampled class on 64 valid shots.
pub fn sim_census(ops: &[Op]) -> String {
    use std::fmt::Write;
    let t0 = std::time::Instant::now();
    let (mut q, mut b) = sim_start(ops, 2026);
    // hash model (as in census)
    let nq = q.len();
    let nb = b.len();
    let mut seed: u128 = 0x1234_5678_9abc_def0_0fed_cba9_8765_4321;
    let mut fresh = move || {
        seed = mix(seed.wrapping_add(0x9e37_79b9_7f4a_7c15_0000_0000_0000_0001));
        if seed == 0 || seed == ONE { seed ^= 3; }
        seed
    };
    let mut val = vec![0u128; nq];
    let mut bit = vec![0u128; nb];
    for o in ops {
        if o.kind == K::AppendToRegister {
            if o.q_target != NO_QUBIT { val[o.q_target.0 as usize] = fresh(); }
            if o.c_target != NO_BIT { bit[o.c_target.0 as usize] = fresh(); }
        }
    }
    let mut rng: u64 = 0x5DEE_CE66_D1CE_B00C;
    let mut rnd = move || { rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17; rng };
    let mut stack: Vec<(u64, u128)> = vec![];
    let mut cm: u64 = !0;
    let mut ch: u128 = ONE;
    let mut tab: BTreeMap<(&'static str, &'static str), (u64, f64)> = BTreeMap::new();
    let mut first: BTreeMap<(&'static str, &'static str), usize> = BTreeMap::new();
    for (i, o) in ops.iter().enumerate() {
        let (t, c1, c2) = (qi(o.q_target), qi(o.q_control1), qi(o.q_control2));
        let mut m = cm;
        let mut c = ch;
        if o.c_condition != NO_BIT && o.kind != K::PushCondition {
            m &= b[o.c_condition.0 as usize];
            c = and_hash(c, bit[o.c_condition.0 as usize]);
        }
        match o.kind {
            K::PushCondition => {
                stack.push((cm, ch));
                cm &= b[o.c_condition.0 as usize];
                ch = and_hash(ch, bit[o.c_condition.0 as usize]);
            }
            K::PopCondition => {
                if let Some((a, h)) = stack.pop() { cm = a; ch = h; }
            }
            K::X => { q[t] ^= m; val[t] ^= c; }
            K::CX => { q[t] ^= m & q[c1]; val[t] ^= and_hash(c, val[c1]); }
            K::Swap => {
                let d = (q[t] ^ q[c1]) & m;
                q[t] ^= d;
                q[c1] ^= d;
                let dh = and_hash(c, val[t] ^ val[c1]);
                val[t] ^= dh;
                val[c1] ^= dh;
            }
            K::Hmr | K::R => {
                q[t] &= !m;
                val[t] = if c == ONE { 0 } else { and_hash(c ^ ONE, val[t]) };
                if o.kind == K::Hmr && o.c_target != NO_BIT {
                    let bb = o.c_target.0 as usize;
                    let r = rnd();
                    b[bb] = (b[bb] & !m) | (r & m);
                    let f = fresh();
                    bit[bb] = if c == ONE { f } else { bit[bb] ^ and_hash(c, f ^ bit[bb]) };
                }
            }
            K::BitInvert => { b[o.c_target.0 as usize] ^= m; bit[o.c_target.0 as usize] ^= c; }
            K::BitStore0 => {
                b[o.c_target.0 as usize] &= !m;
                let bb = o.c_target.0 as usize;
                bit[bb] = if c == ONE { 0 } else { and_hash(c ^ ONE, bit[bb]) };
            }
            K::BitStore1 => {
                b[o.c_target.0 as usize] |= m;
                let bb = o.c_target.0 as usize;
                bit[bb] = if c == ONE { ONE } else { bit[bb] ^ and_hash(c, bit[bb] ^ ONE) };
            }
            K::CCX => {
                let p = q[c1] & q[c2];
                let w = if c == ONE { 1.0 } else { 0.5 };
                let hp = and_hash(val[c1], val[c2]);
                let hclass: &'static str = if hp == 0 { "h_never" } else if val[t] == 0 { "h_zero" } else if val[t] == hp { "h_unc" } else { "h_toggle" };
                let sclass: &'static str = if m == 0 {
                    "s_noexec"
                } else if p & m == 0 {
                    "s_never"
                } else if q[t] & m == 0 {
                    "s_zero"
                } else if (q[t] ^ p) & m == 0 {
                    "s_unc"
                } else {
                    "s_toggle"
                };
                let key = (hclass, sclass);
                let e = tab.entry(key).or_insert((0, 0.0));
                e.0 += 1;
                e.1 += w;
                first.entry(key).or_insert(i);
                q[t] ^= p & m;
                val[t] ^= and_hash(c, hp);
            }
            _ => {}
        }
    }
    let mut s = String::new();
    let _ = writeln!(s, "C10S sim census on 64 valid shots, wall_s={:.1}", t0.elapsed().as_secs_f64());
    for (k, (n, e)) in &tab {
        let _ = writeln!(s, "C10S {:9} x {:9} n={n} exp~={e:.1} first={}", k.0, k.1, first[k]);
    }
    s
}

#[derive(Clone, Copy)]
struct Conj {
    pos: u32,
    a: u32,
    b: u32,
    va: u32,
    vb: u32,
    cond: u64,
    frame: u32,
    w: f64,
    added: f64,
    phases: u32,
    others: u32,
    live: bool,
}

/// CCX-conjugated diagonal census (dev token `C10C`): pairs CCX(a,b->t) ... CCX(a,b->t) (same wires, same
/// condition, same frame) where in between a and b are not written, t is only toggled (X/CX/CCX into t, which
/// commute with the pair) or read by phase gates: CZ(t,x) -> CZ(t,x) CCZ(a,b,x) (CZ(a,b) when x in {a,b}),
/// Z(t) -> Z(t) CZ(a,b), CCZ(t,x,y) with one of x,y in {a,b} -> + CCZ(a,b,other). Saves 2 T minus added CCZs.
pub fn conj_census(ops: &[Op]) -> String {
    use std::fmt::Write;
    let nq = ops.iter().flat_map(|o| [o.q_target, o.q_control1, o.q_control2]).filter(|q| *q != NO_QUBIT).map(|q| q.0 as usize + 1).max().unwrap_or(0);
    let mut ver = vec![0u32; nq];
    let none = Conj { pos: 0, a: 0, b: 0, va: 0, vb: 0, cond: 0, frame: 0, w: 0.0, added: 0.0, phases: 0, others: 0, live: false };
    let mut rec = vec![none; nq];
    let mut frames: Vec<(u32, f64)> = vec![(0, 1.0)];
    let mut next_frame = 1u32;
    let mut hist: BTreeMap<String, (u64, f64)> = BTreeMap::new();
    let mut first: BTreeMap<String, usize> = BTreeMap::new();
    let mut total_save = 0.0f64;
    for (i, o) in ops.iter().enumerate() {
        let (t, c1, c2) = (qi(o.q_target), qi(o.q_control1), qi(o.q_control2));
        let (fid, fw) = *frames.last().unwrap();
        let w = if o.c_condition != NO_BIT && o.kind != K::PushCondition { fw * 0.5 } else { fw };
        let kill = |rec: &mut Vec<Conj>, q: usize| { if q < rec.len() { rec[q].live = false; } };
        match o.kind {
            K::PushCondition => { frames.push((next_frame, fw * 0.5)); next_frame += 1; }
            K::PopCondition => { if frames.len() > 1 { frames.pop(); } }
            K::X => { ver[t] += 1; }
            K::CX => {
                // read of c1 (fine unless c1 is an open target), write of t (linear toggle: commutes)
                kill(&mut rec, c1);
                ver[t] += 1;
            }
            K::Swap | K::Hmr | K::R => {
                for q in [t, c1] {
                    if q != usize::MAX { kill(&mut rec, q); ver[q] += 1; }
                }
            }
            K::CZ | K::Z | K::CCZ => {
                let ws = [t, c1, c2];
                for &q in &ws {
                    if q == usize::MAX || !rec[q].live { continue; }
                    let r = rec[q];
                    let others: Vec<usize> = ws.iter().copied().filter(|&x| x != usize::MAX && x != q).collect();
                    let ab = [r.a as usize, r.b as usize];
                    let rest: Vec<usize> = others.iter().copied().filter(|x| !ab.contains(x)).collect();
                    let add = match (o.kind, rest.len()) {
                        (K::Z, _) => Some(0.0),
                        (K::CZ, 0) => Some(0.0),
                        (K::CZ, 1) => Some(w),
                        (K::CCZ, 0) => Some(0.0),
                        (K::CCZ, 1) if others.len() == 2 => Some(w),
                        _ => None,
                    };
                    // another open target among the phase partners makes the bookkeeping ambiguous: give up
                    let clash = others.iter().any(|&x| x != q && rec[x].live);
                    match add {
                        Some(a) if !clash => { rec[q].added += a; rec[q].phases += 1; }
                        _ => rec[q].live = false,
                    }
                }
            }
            K::CCX => {
                kill(&mut rec, c1);
                kill(&mut rec, c2);
                let (lo, hi) = if c1 < c2 { (c1, c2) } else { (c2, c1) };
                let r = rec[t];
                if r.live && r.a as usize == lo && r.b as usize == hi && ver[lo] == r.va && ver[hi] == r.vb && r.cond == o.c_condition.0 && r.frame == fid {
                    let save = r.w + w - r.added;
                    let key = format!("phases={} others={} save={}", r.phases.min(3), if r.others > 0 { 1 } else { 0 }, if save > 0.0 { "+" } else { "<=0" });
                    let e = hist.entry(key.clone()).or_insert((0, 0.0));
                    e.0 += 1;
                    if save > 0.0 { e.1 += save; total_save += save; }
                    first.entry(key).or_insert(r.pos as usize);
                    rec[t].live = false;
                    ver[t] += 1;
                } else {
                    if r.live { rec[t].others += 1; }
                    ver[t] += 1;
                    if !r.live || true {
                        // open a new record at this CCX (latest wins)
                        rec[t] = Conj { pos: i as u32, a: lo as u32, b: hi as u32, va: ver[lo], vb: ver[hi], cond: o.c_condition.0, frame: fid, w, added: 0.0, phases: 0, others: 0, live: true };
                    }
                }
            }
            _ => {}
        }
    }
    let mut s = String::new();
    let _ = writeln!(s, "C10C total_exp_T_save_upper={total_save:.1}");
    for (k, (n, e)) in &hist {
        let _ = writeln!(s, "C10C {k:40} n={n} save={e:.1} first={}", first[k]);
    }
    s
}

/// Multi-batch simulation census (dev token `C10M`, C10M_BATCHES batches of 64 valid shots): per CCX index, whether it
/// ever fired, ever hit a nonzero target, and ever had target != product, cross-tabulated with the hash class.
pub fn sim_multi(ops: &[Op]) -> String {
    use std::fmt::Write;
    let t0 = std::time::Instant::now();
    let batches: u64 = std::env::var("C10M_BATCHES").ok().and_then(|v| v.parse().ok()).unwrap_or(16);
    let idx: Vec<usize> = ops.iter().enumerate().filter(|(_, o)| o.kind == K::CCX).map(|(i, _)| i).collect();
    // flags per CCX: bit0 executed, bit1 fired, bit2 target nonzero, bit3 target != product
    let flags: Vec<std::sync::atomic::AtomicU8> = (0..idx.len()).map(|_| std::sync::atomic::AtomicU8::new(0)).collect();
    let threads = 16u64;
    std::thread::scope(|sc| {
        for th in 0..threads {
            let flags = &flags;
            sc.spawn(move || {
                let mut bi = th;
                while bi < batches {
                    let (mut q, mut b) = sim_start(ops, 7_000_003 * bi + 11);
                    let mut rng: u64 = 0x5DEE_CE66_D1CE_B00C ^ (bi.wrapping_mul(0x9E37_79B9_7F4A_7C15));
                    let mut stack: Vec<u64> = vec![];
                    let mut cm: u64 = !0;
                    let mut k = 0usize;
                    for o in ops {
                        let (t, c1) = (qi(o.q_target), qi(o.q_control1));
                        let mut m = cm;
                        if o.c_condition != NO_BIT && o.kind != K::PushCondition { m &= b[o.c_condition.0 as usize]; }
                        match o.kind {
                            K::PushCondition => { stack.push(cm); cm &= b[o.c_condition.0 as usize]; }
                            K::PopCondition => { if let Some(a) = stack.pop() { cm = a; } }
                            K::X => q[t] ^= m,
                            K::CX => q[t] ^= m & q[c1],
                            K::Swap => { let d = (q[t] ^ q[c1]) & m; q[t] ^= d; q[c1] ^= d; }
                            K::Hmr | K::R => {
                                q[t] &= !m;
                                if o.kind == K::Hmr && o.c_target != NO_BIT {
                                    rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17;
                                    let bb = o.c_target.0 as usize;
                                    b[bb] = (b[bb] & !m) | (rng & m);
                                }
                            }
                            K::BitInvert => b[o.c_target.0 as usize] ^= m,
                            K::BitStore0 => b[o.c_target.0 as usize] &= !m,
                            K::BitStore1 => b[o.c_target.0 as usize] |= m,
                            K::CCX => {
                                let p = q[c1] & q[qi(o.q_control2)];
                                let mut f = 0u8;
                                if m != 0 { f |= 1; }
                                if p & m != 0 { f |= 2; }
                                if q[t] & m != 0 { f |= 4; }
                                if (q[t] ^ p) & m != 0 { f |= 8; }
                                if f != 0 { flags[k].fetch_or(f, std::sync::atomic::Ordering::Relaxed); }
                                q[t] ^= p & m;
                                k += 1;
                            }
                            _ => {}
                        }
                    }
                    bi += threads;
                }
            });
        }
    });
    // hash classes (single pass)
    let hc = hash_classes(ops);
    let mut tab: BTreeMap<(&'static str, &'static str), (u64, usize)> = BTreeMap::new();
    for (k, &i) in idx.iter().enumerate() {
        let f = flags[k].load(std::sync::atomic::Ordering::Relaxed);
        let sclass: &'static str = if f & 1 == 0 { "s_noexec" } else if f & 2 == 0 { "s_never" } else if f & 4 == 0 { "s_zero" } else if f & 8 == 0 { "s_unc" } else { "s_toggle" };
        let e = tab.entry((hc[k], sclass)).or_insert((0, i));
        e.0 += 1;
    }
    let mut s = String::new();
    let _ = writeln!(s, "C10M batches={batches} shots={} wall_s={:.1}", batches * 64, t0.elapsed().as_secs_f64());
    for (k, (n, first)) in &tab {
        let _ = writeln!(s, "C10M {:9} x {:9} n={n} first={first}", k.0, k.1);
    }
    s
}

/// hash class of every CCX in order: h_never / h_zero / h_unc / h_toggle (+ "_c" when conditioned)
fn hash_classes(ops: &[Op]) -> Vec<&'static str> {
    let nq = ops.iter().flat_map(|o| [o.q_target, o.q_control1, o.q_control2]).filter(|q| *q != NO_QUBIT).map(|q| q.0 as usize + 1).max().unwrap_or(0);
    let nb = ops.iter().flat_map(|o| [o.c_target, o.c_condition]).filter(|b| *b != NO_BIT).map(|b| b.0 as usize + 1).max().unwrap_or(1);
    let mut seed: u128 = 0x1234_5678_9abc_def0_0fed_cba9_8765_4321;
    let mut fresh = move || {
        seed = mix(seed.wrapping_add(0x9e37_79b9_7f4a_7c15_0000_0000_0000_0001));
        if seed == 0 || seed == ONE { seed ^= 3; }
        seed
    };
    let mut val = vec![0u128; nq];
    let mut bit = vec![0u128; nb];
    for o in ops {
        if o.kind == K::AppendToRegister {
            if o.q_target != NO_QUBIT { val[o.q_target.0 as usize] = fresh(); }
            if o.c_target != NO_BIT { bit[o.c_target.0 as usize] = fresh(); }
        }
    }
    let mut out = vec![];
    let mut stack: Vec<u128> = vec![];
    let mut ch = ONE;
    for o in ops {
        let (t, c1, c2) = (qi(o.q_target), qi(o.q_control1), qi(o.q_control2));
        let mut c = ch;
        if o.c_condition != NO_BIT && o.kind != K::PushCondition { c = and_hash(c, bit[o.c_condition.0 as usize]); }
        match o.kind {
            K::PushCondition => { stack.push(ch); ch = and_hash(ch, bit[o.c_condition.0 as usize]); }
            K::PopCondition => { if let Some(h) = stack.pop() { ch = h; } }
            K::X => val[t] ^= c,
            K::CX => val[t] ^= and_hash(c, val[c1]),
            K::Swap => { let d = and_hash(c, val[t] ^ val[c1]); val[t] ^= d; val[c1] ^= d; }
            K::Hmr | K::R => {
                val[t] = if c == ONE { 0 } else { and_hash(c ^ ONE, val[t]) };
                if o.kind == K::Hmr && o.c_target != NO_BIT {
                    let bb = o.c_target.0 as usize;
                    let f = fresh();
                    bit[bb] = if c == ONE { f } else { bit[bb] ^ and_hash(c, f ^ bit[bb]) };
                }
            }
            K::BitInvert => bit[o.c_target.0 as usize] ^= c,
            K::BitStore0 => { let bb = o.c_target.0 as usize; bit[bb] = if c == ONE { 0 } else { and_hash(c ^ ONE, bit[bb]) }; }
            K::BitStore1 => { let bb = o.c_target.0 as usize; bit[bb] = if c == ONE { ONE } else { bit[bb] ^ and_hash(c, bit[bb] ^ ONE) }; }
            K::CCX => {
                let hp = and_hash(val[c1], val[c2]);
                let cond = c != ONE;
                out.push(match (hp == 0, val[t] == 0, val[t] == hp, cond) {
                    (true, _, _, false) => "h_never",
                    (true, _, _, true) => "h_never_c",
                    (_, true, _, false) => "h_zero",
                    (_, true, _, true) => "h_zero_c",
                    (_, _, true, false) => "h_unc",
                    (_, _, true, true) => "h_unc_c",
                    (_, _, _, false) => "h_toggle",
                    (_, _, _, true) => "h_toggle_c",
                });
                val[t] ^= and_hash(c, hp);
            }
            _ => {}
        }
    }
    out
}

// ------------------------------------------------------------------------------------------------------------------
// Exact GF(2) algebraic-normal-form prover (BEWEIS): values of a backward cone as polynomials over free atoms (the
// cone's wire and bit values at a depth-0 window start, plus one fresh atom per measurement in the window).
// An identity of these polynomials holds for every value of the atoms, hence for every input of the circuit.
// ------------------------------------------------------------------------------------------------------------------

type Mono = Box<[u32]>;

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Pz {
    Top,
    P(Vec<Mono>),
}

pub const ANF_MAX_MONOS: usize = 4096;

fn abstract_k() -> usize {
    std::env::var("C10_ABS_K").ok().and_then(|v| v.parse().ok()).unwrap_or(48)
}

impl Pz {
    fn zero() -> Pz { Pz::P(vec![]) }
    fn one() -> Pz { Pz::P(vec![Box::new([])]) }
    fn atom(a: u32) -> Pz { Pz::P(vec![Box::new([a])]) }
    fn is_zero(&self) -> bool { matches!(self, Pz::P(v) if v.is_empty()) }
    fn xor(&self, o: &Pz) -> Pz {
        match (self, o) {
            (Pz::P(a), Pz::P(b)) => {
                let mut out = Vec::with_capacity(a.len() + b.len());
                let (mut i, mut j) = (0, 0);
                while i < a.len() && j < b.len() {
                    match a[i].cmp(&b[j]) {
                        std::cmp::Ordering::Less => { out.push(a[i].clone()); i += 1; }
                        std::cmp::Ordering::Greater => { out.push(b[j].clone()); j += 1; }
                        std::cmp::Ordering::Equal => { i += 1; j += 1; }
                    }
                }
                out.extend(a[i..].iter().cloned());
                out.extend(b[j..].iter().cloned());
                if out.len() > ANF_MAX_MONOS { Pz::Top } else { Pz::P(out) }
            }
            _ => Pz::Top,
        }
    }
    fn and(&self, o: &Pz) -> Pz {
        match (self, o) {
            (Pz::P(a), Pz::P(b)) => {
                if a.is_empty() || b.is_empty() {
                    return Pz::zero();
                }
                if a.len() == 1 && a[0].is_empty() { return o.clone(); }
                if b.len() == 1 && b[0].is_empty() { return self.clone(); }
                if a.len() * b.len() > ANF_MAX_MONOS * 8 { return Pz::Top; }
                let mut v: Vec<Mono> = Vec::with_capacity(a.len() * b.len());
                for x in a {
                    for y in b {
                        // union of sorted atom lists
                        let mut m = Vec::with_capacity(x.len() + y.len());
                        let (mut i, mut j) = (0, 0);
                        while i < x.len() && j < y.len() {
                            match x[i].cmp(&y[j]) {
                                std::cmp::Ordering::Less => { m.push(x[i]); i += 1; }
                                std::cmp::Ordering::Greater => { m.push(y[j]); j += 1; }
                                std::cmp::Ordering::Equal => { m.push(x[i]); i += 1; j += 1; }
                            }
                        }
                        m.extend_from_slice(&x[i..]);
                        m.extend_from_slice(&y[j..]);
                        v.push(m.into_boxed_slice());
                    }
                }
                v.sort_unstable();
                let mut out: Vec<Mono> = Vec::with_capacity(v.len());
                let mut k = 0;
                while k < v.len() {
                    let mut e = k + 1;
                    while e < v.len() && v[e] == v[k] { e += 1; }
                    if (e - k) % 2 == 1 { out.push(v[k].clone()); }
                    k = e;
                }
                if out.len() > ANF_MAX_MONOS { Pz::Top } else { Pz::P(out) }
            }
            (Pz::P(a), _) | (_, Pz::P(a)) if a.is_empty() => Pz::zero(),
            _ => Pz::Top,
        }
    }
    fn not(&self) -> Pz { self.xor(&Pz::one()) }
}

/// P restricted to atom x = val (monomials are sorted atom lists).
fn subst(p: &[Mono], x: u32, val: bool) -> Vec<Mono> {
    let mut v: Vec<Mono> = Vec::with_capacity(p.len());
    for m in p {
        match m.binary_search(&x) {
            Ok(k) => {
                if val {
                    let mut mm: Vec<u32> = m.to_vec();
                    mm.remove(k);
                    v.push(mm.into_boxed_slice());
                }
            }
            Err(_) => v.push(m.clone()),
        }
    }
    v.sort_unstable();
    let mut out: Vec<Mono> = Vec::with_capacity(v.len());
    let mut k = 0;
    while k < v.len() {
        let mut e = k + 1;
        while e < v.len() && v[e] == v[k] { e += 1; }
        if (e - k) % 2 == 1 { out.push(v[k].clone()); }
        k = e;
    }
    out
}

/// Guard of P: the product of every literal l in {x, !x} (x an atom of P, at most 64 checked, at most 6 kept) such
/// that P vanishes when l = 0. Then P == guard . P exactly.
fn guard_of(p: &[Mono]) -> Pz {
    let mut atoms: Vec<u32> = vec![];
    for m in p {
        for &a in m.iter() {
            if !atoms.contains(&a) {
                atoms.push(a);
                if atoms.len() >= 64 { break; }
            }
        }
        if atoms.len() >= 64 { break; }
    }
    atoms.sort_unstable();
    let mut g = Pz::one();
    let mut kept = 0;
    for &x in &atoms {
        if kept >= 6 { break; }
        // positive literal x: P|x=0 == 0  <=> every monomial contains x
        if p.iter().all(|m| m.binary_search(&x).is_ok()) {
            g = g.and(&Pz::atom(x));
            kept += 1;
        } else if subst(p, x, true).is_empty() {
            g = g.and(&Pz::atom(x).not());
            kept += 1;
        }
    }
    g
}

/// What the prover is asked about the CCX at `i`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Claim {
    /// cond . (t ^ c1.c2) == 0: the CCX uncomputes its product (MBU-able)
    Uncompute,
    /// cond . c1 . c2 == 0: the CCX never fires (droppable)
    Never,
}

/// Prove `claim` for the CCX at `ops[i]` using the window [s, i), `s` a depth-0 position (depth[s] == 0 meaning
/// no frame is open before ops[s]). Returns true only on an exact polynomial identity.
pub fn prove_at(ops: &[Op], i: usize, s: usize, claim: Claim, nq: usize, nb: usize) -> bool {
    prove_diag(ops, i, s, claim, nq, nb, 96).0
}

/// prove_at with diagnostics: (proven, dep wires, |t|, |c1|, |c2|, |residual|) (usize::MAX = Top)
pub fn prove_diag(ops: &[Op], i: usize, s: usize, claim: Claim, nq: usize, nb: usize, max_dep: usize) -> (bool, usize, usize, usize, usize, usize) {
    let o = ops[i];
    debug_assert_eq!(o.kind, K::CCX);
    // backward cone of wires (bits are always followed)
    let mut dep = std::collections::BTreeSet::<usize>::new();
    for q in [o.q_target, o.q_control1, o.q_control2] {
        dep.insert(q.0 as usize);
    }
    let mut rel = vec![false; i - s];
    for j in (s..i).rev() {
        let p = &ops[j];
        let (t, c1, c2) = (qi(p.q_target), qi(p.q_control1), qi(p.q_control2));
        match p.kind {
            K::X | K::Hmr | K::R => {
                if dep.contains(&t) { rel[j - s] = true; }
            }
            K::CX => {
                if dep.contains(&t) { rel[j - s] = true; dep.insert(c1); }
            }
            K::CCX => {
                if dep.contains(&t) { rel[j - s] = true; dep.insert(c1); dep.insert(c2); }
            }
            K::Swap => {
                if dep.contains(&t) || dep.contains(&c1) { rel[j - s] = true; dep.insert(t); dep.insert(c1); }
            }
            _ => {}
        }
        if dep.len() > max_dep {
            return (false, dep.len(), 0, 0, 0, 0);
        }
    }
    let mut wv: std::collections::BTreeMap<usize, Pz> = std::collections::BTreeMap::new();
    let mut bv: std::collections::BTreeMap<usize, Pz> = std::collections::BTreeMap::new();
    let mut fresh_atom = (nq + nb) as u32;
    let abs_k: usize = abstract_k();
    // definitional abstraction: a value too large to expand becomes a fresh free atom (sound: identities proven with
    // the atom free hold for its actual value)
    let absv = |v: Pz, fresh_atom: &mut u32| -> Pz {
        match &v {
            Pz::Top => { let a = Pz::atom(*fresh_atom); *fresh_atom += 1; a }
            Pz::P(m) if m.len() > abs_k => {
                let g = guard_of(m);
                let a = Pz::atom(*fresh_atom);
                *fresh_atom += 1;
                g.and(&a)
            }
            _ => v,
        }
    };
    let wget = |wv: &std::collections::BTreeMap<usize, Pz>, q: usize| -> Pz { wv.get(&q).cloned().unwrap_or_else(|| Pz::atom(q as u32)) };
    let bget = |bv: &std::collections::BTreeMap<usize, Pz>, b: usize| -> Pz { bv.get(&b).cloned().unwrap_or_else(|| Pz::atom((nq + b) as u32)) };
    let mut frames: Vec<Pz> = vec![];
    let mut cur = Pz::one();
    for j in s..i {
        let p = &ops[j];
        let mut c = cur.clone();
        if p.c_condition != NO_BIT && p.kind != K::PushCondition {
            c = c.and(&bget(&bv, p.c_condition.0 as usize));
        }
        match p.kind {
            K::PushCondition => {
                frames.push(cur.clone());
                cur = cur.and(&bget(&bv, p.c_condition.0 as usize));
            }
            K::PopCondition => {
                cur = frames.pop().unwrap_or_else(Pz::one);
            }
            K::BitInvert => {
                let b = p.c_target.0 as usize;
                let v = bget(&bv, b).xor(&c);
                bv.insert(b, v);
            }
            K::BitStore0 => {
                let b = p.c_target.0 as usize;
                let v = bget(&bv, b).and(&c.not());
                bv.insert(b, v);
            }
            K::BitStore1 => {
                let b = p.c_target.0 as usize;
                let old = bget(&bv, b);
                let v = old.xor(&c.and(&old.not()));
                bv.insert(b, v);
            }
            K::Hmr | K::R => {
                if p.kind == K::Hmr && p.c_target != NO_BIT {
                    let b = p.c_target.0 as usize;
                    let f = Pz::atom(fresh_atom);
                    fresh_atom += 1;
                    let old = bget(&bv, b);
                    let v = old.xor(&c.and(&old.xor(&f)));
                    bv.insert(b, v);
                }
                if rel[j - s] {
                    let t = p.q_target.0 as usize;
                    let v = wget(&wv, t).and(&c.not());
                    let v = absv(v, &mut fresh_atom);
                    wv.insert(t, v);
                }
            }
            _ if !rel[j - s] => {}
            K::X => {
                let t = p.q_target.0 as usize;
                let v = wget(&wv, t).xor(&c);
                let v = absv(v, &mut fresh_atom);
                wv.insert(t, v);
            }
            K::CX => {
                let t = p.q_target.0 as usize;
                let d = c.and(&wget(&wv, p.q_control1.0 as usize));
                let v = wget(&wv, t).xor(&d);
                let v = absv(v, &mut fresh_atom);
                wv.insert(t, v);
            }
            K::CCX => {
                let t = p.q_target.0 as usize;
                let d = c.and(&wget(&wv, p.q_control1.0 as usize).and(&wget(&wv, p.q_control2.0 as usize)));
                let v = wget(&wv, t).xor(&d);
                let v = absv(v, &mut fresh_atom);
                wv.insert(t, v);
            }
            K::Swap => {
                let (a, b) = (p.q_target.0 as usize, p.q_control1.0 as usize);
                let (va, vb) = (wget(&wv, a), wget(&wv, b));
                if c == Pz::one() {
                    wv.insert(a, vb);
                    wv.insert(b, va);
                } else {
                    let d = c.and(&va.xor(&vb));
                    let na = absv(va.xor(&d), &mut fresh_atom);
                    let nb2 = absv(vb.xor(&d), &mut fresh_atom);
                    wv.insert(a, na);
                    wv.insert(b, nb2);
                }
            }
            _ => {}
        }
    }
    let mut c = cur;
    if o.c_condition != NO_BIT {
        c = c.and(&bget(&bv, o.c_condition.0 as usize));
    }
    let prod = wget(&wv, o.q_control1.0 as usize).and(&wget(&wv, o.q_control2.0 as usize));
    let r = match claim {
        Claim::Uncompute => c.and(&wget(&wv, o.q_target.0 as usize).xor(&prod)),
        Claim::Never => c.and(&prod),
    };
    let sz = |p: &Pz| match p { Pz::Top => usize::MAX, Pz::P(v) => v.len() };
    (r.is_zero(), dep.len(), sz(&wget(&wv, o.q_target.0 as usize)), sz(&wget(&wv, o.q_control1.0 as usize)),
     sz(&wget(&wv, o.q_control2.0 as usize)), sz(&r))
}

/// Debug one CCX (dev token `C10D`, C10D=i): prover diagnostics at growing windows.
pub fn prove_debug(ops: &[Op]) -> String {
    use std::fmt::Write;
    let i: usize = std::env::var("C10D").ok().and_then(|v| v.parse().ok()).unwrap_or(0);
    let nq = ops.iter().flat_map(|o| [o.q_target, o.q_control1, o.q_control2]).filter(|q| *q != NO_QUBIT).map(|q| q.0 as usize + 1).max().unwrap_or(0);
    let nb = ops.iter().flat_map(|o| [o.c_target, o.c_condition]).filter(|b| *b != NO_BIT).map(|b| b.0 as usize + 1).max().unwrap_or(1);
    let mut s = String::new();
    for w in [64usize, 256, 1024, 4096, 16384, 65536, 262144] {
        let st = i.saturating_sub(w);
        let t0 = std::time::Instant::now();
        let r = prove_diag(ops, i, st, Claim::Uncompute, nq, nb, 4096);
        let _ = writeln!(s, "C10D i={i} w={w} proven={} dep={} |t|={} |c1|={} |c2|={} |r|={} s={:.2}", r.0, r.1, r.2, r.3, r.4, r.5, t0.elapsed().as_secs_f64());
    }
    s
}

/// Per-CCX sampled flags over `batches` x 64 valid shots (bit0 executed, bit1 fired, bit2 target nonzero,
/// bit3 target != product), in CCX order. Deterministic (fixed seeds).
pub fn sim_flags(ops: &[Op], batches: u64, threads: u64) -> Vec<u8> {
    let nccx = ops.iter().filter(|o| o.kind == K::CCX).count();
    let flags: Vec<std::sync::atomic::AtomicU8> = (0..nccx).map(|_| std::sync::atomic::AtomicU8::new(0)).collect();
    std::thread::scope(|sc| {
        for th in 0..threads.min(batches).max(1) {
            let flags = &flags;
            sc.spawn(move || {
                let mut bi = th;
                while bi < batches {
                    let (mut q, mut b) = sim_start(ops, 7_000_003 * bi + 11);
                    let mut rng: u64 = 0x5DEE_CE66_D1CE_B00C ^ (bi.wrapping_mul(0x9E37_79B9_7F4A_7C15));
                    let mut stack: Vec<u64> = vec![];
                    let mut cm: u64 = !0;
                    let mut k = 0usize;
                    for o in ops {
                        let (t, c1) = (qi(o.q_target), qi(o.q_control1));
                        let mut m = cm;
                        if o.c_condition != NO_BIT && o.kind != K::PushCondition { m &= b[o.c_condition.0 as usize]; }
                        match o.kind {
                            K::PushCondition => { stack.push(cm); cm &= b[o.c_condition.0 as usize]; }
                            K::PopCondition => { if let Some(a) = stack.pop() { cm = a; } }
                            K::X => q[t] ^= m,
                            K::CX => q[t] ^= m & q[c1],
                            K::Swap => { let d = (q[t] ^ q[c1]) & m; q[t] ^= d; q[c1] ^= d; }
                            K::Hmr | K::R => {
                                q[t] &= !m;
                                if o.kind == K::Hmr && o.c_target != NO_BIT {
                                    rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17;
                                    let bb = o.c_target.0 as usize;
                                    b[bb] = (b[bb] & !m) | (rng & m);
                                }
                            }
                            K::BitInvert => b[o.c_target.0 as usize] ^= m,
                            K::BitStore0 => b[o.c_target.0 as usize] &= !m,
                            K::BitStore1 => b[o.c_target.0 as usize] |= m,
                            K::CCX => {
                                let p = q[c1] & q[qi(o.q_control2)];
                                let mut f = 0u8;
                                if m != 0 { f |= 1; }
                                if p & m != 0 { f |= 2; }
                                if q[t] & m != 0 { f |= 4; }
                                if (q[t] ^ p) & m != 0 { f |= 8; }
                                if f != 0 { flags[k].fetch_or(f, std::sync::atomic::Ordering::Relaxed); }
                                q[t] ^= p & m;
                                k += 1;
                            }
                            _ => {}
                        }
                    }
                    bi += threads;
                }
            });
        }
    });
    flags.into_iter().map(|f| f.into_inner()).collect()
}

/// Prover census (dev token `C10P`): candidates from C10P_BATCHES x 64 shots, proof attempts at windows
/// C10P_WINDOWS (comma list), counts of proven uncomputes / never-fires.
pub fn prover_census(ops: &[Op]) -> String {
    use std::fmt::Write;
    let t0 = std::time::Instant::now();
    let batches: u64 = std::env::var("C10P_BATCHES").ok().and_then(|v| v.parse().ok()).unwrap_or(2);
    let wins: Vec<usize> = std::env::var("C10P_WINDOWS").unwrap_or("64,256,1024,4096".into()).split(',').filter_map(|x| x.parse().ok()).collect();
    let max_never: usize = std::env::var("C10P_MAX_NEVER").ok().and_then(|v| v.parse().ok()).unwrap_or(20000);
    let flags = sim_flags(ops, batches, 16);
    let t_sim = t0.elapsed().as_secs_f64();
    let nq = ops.iter().flat_map(|o| [o.q_target, o.q_control1, o.q_control2]).filter(|q| *q != NO_QUBIT).map(|q| q.0 as usize + 1).max().unwrap_or(0);
    let nb = ops.iter().flat_map(|o| [o.c_target, o.c_condition]).filter(|b| *b != NO_BIT).map(|b| b.0 as usize + 1).max().unwrap_or(1);
    // depth before each op; depth-0 starts
    let mut d0: Vec<usize> = vec![];
    let mut depth = 0usize;
    for (j, o) in ops.iter().enumerate() {
        if depth == 0 { d0.push(j); }
        match o.kind { K::PushCondition => depth += 1, K::PopCondition => depth = depth.saturating_sub(1), _ => {} }
    }
    let start_for = |i: usize, w: usize| -> usize {
        let want = i.saturating_sub(w);
        // largest depth-0 start <= want
        match d0.binary_search(&want) { Ok(k) => d0[k], Err(0) => 0, Err(k) => d0[k - 1] }
    };
    let idx: Vec<usize> = ops.iter().enumerate().filter(|(_, o)| o.kind == K::CCX).map(|(i, _)| i).collect();
    let mut unc_c = vec![];
    let mut nev_c = vec![];
    for (k, &i) in idx.iter().enumerate() {
        let f = flags[k];
        if f & 1 == 0 { continue; }
        if f & 2 != 0 && f & 4 != 0 && f & 8 == 0 { unc_c.push(i); }
        if f & 2 == 0 { nev_c.push(i); }
    }
    let mut s = String::new();
    let _ = writeln!(s, "C10P batches={batches} sim_s={t_sim:.1} cand_unc={} cand_never={}", unc_c.len(), nev_c.len());
    let hc = hash_classes(ops);
    let hpos: std::collections::BTreeMap<usize, &'static str> = idx.iter().copied().zip(hc.into_iter()).collect();
    for (name, cands, claim) in [("unc", &unc_c, Claim::Uncompute), ("never", &nev_c, Claim::Never)] {
        let t1 = std::time::Instant::now();
        let mut proven = vec![0u64; wins.len()];
        let mut by_h: BTreeMap<&'static str, (u64, u64)> = BTreeMap::new();
        let mut first_fail = vec![];
        let lim = if claim == Claim::Never { max_never } else { usize::MAX };
        for &i in cands.iter().take(lim) {
            let mut ok = false;
            for (wk, &w) in wins.iter().enumerate() {
                let st = start_for(i, w);
                if prove_at(ops, i, st, claim, nq, nb) {
                    proven[wk] += 1;
                    ok = true;
                    break;
                }
            }
            let e = by_h.entry(hpos[&i]).or_insert((0, 0));
            e.0 += 1;
            if ok { e.1 += 1; } else if first_fail.len() < 5 { first_fail.push(i); }
        }
        let _ = writeln!(s, "C10P {name}: tried={} proven_by_window={:?} (windows {:?}) wall_s={:.1} first_fail={:?}",
            cands.len().min(lim), proven, wins, t1.elapsed().as_secs_f64(), first_fail);
        for (h, (n, p)) in by_h {
            let _ = writeln!(s, "C10P {name}:   {h:10} tried={n} proven={p}");
        }
    }
    s
}

/// Motifs of sampled-uncompute candidates (dev token `C10U`, C10U_BATCHES).
pub fn unc_motifs(ops: &[Op]) -> String {
    use std::fmt::Write;
    let batches: u64 = std::env::var("C10U_BATCHES").ok().and_then(|v| v.parse().ok()).unwrap_or(8);
    let flags = sim_flags(ops, batches, 16);
    let idx: Vec<usize> = ops.iter().enumerate().filter(|(_, o)| o.kind == K::CCX).map(|(i, _)| i).collect();
    let mut m: BTreeMap<String, (u64, usize)> = BTreeMap::new();
    let mut n = 0u64;
    for (k, &i) in idx.iter().enumerate() {
        let f = flags[k];
        if f & 1 != 0 && f & 2 != 0 && f & 4 != 0 && f & 8 == 0 {
            n += 1;
            m.entry(motif(ops, i)).or_insert((0, i)).0 += 1;
        }
    }
    let mut v: Vec<_> = m.into_iter().collect();
    v.sort_by(|a, b| b.1 .0.cmp(&a.1 .0).then(a.0.cmp(&b.0)));
    let mut s = String::new();
    let _ = writeln!(s, "C10U candidates={n} distinct_motifs={}", v.len());
    for (mm, (c, first)) in v.iter().take(30) {
        let _ = writeln!(s, "C10U n={c} first={first} :: {mm}");
    }
    s
}

/// Falsification census (dev token `C10X`): uncompute / never candidates from 2 batches, then C10X_BATCHES more
/// batches (C10X_THREADS threads) recording the first batch that falsifies each candidate; survivors per shot count
/// and per top motif.
pub fn falsify_census(ops: &[Op]) -> String {
    use std::fmt::Write;
    use std::sync::atomic::{AtomicU32, Ordering::Relaxed};
    let t0 = std::time::Instant::now();
    let batches: u64 = std::env::var("C10X_BATCHES").ok().and_then(|v| v.parse().ok()).unwrap_or(256);
    let threads: u64 = std::env::var("C10X_THREADS").ok().and_then(|v| v.parse().ok()).unwrap_or(64);
    let flags = sim_flags(ops, 2, 2);
    let idx: Vec<usize> = ops.iter().enumerate().filter(|(_, o)| o.kind == K::CCX).map(|(i, _)| i).collect();
    // kind per CCX: 0 none, 1 uncompute candidate, 2 never candidate
    let kind: Vec<u8> = flags.iter().map(|&f| if f & 1 == 0 { 0 } else if f & 2 == 0 { 2 } else if f & 4 != 0 && f & 8 == 0 { 1 } else { 0 }).collect();
    let first_bad: Vec<AtomicU32> = (0..idx.len()).map(|_| AtomicU32::new(u32::MAX)).collect();
    std::thread::scope(|sc| {
        for th in 0..threads {
            let (first_bad, kind) = (&first_bad, &kind);
            sc.spawn(move || {
                let mut bi = th;
                while bi < batches {
                    let (mut q, mut b) = sim_start(ops, 0xFA15_1F1 + 104_729 * bi);
                    let mut rng: u64 = 0xA5A5_5A5A_DEAD_BEEF ^ (bi.wrapping_mul(0x9E37_79B9_7F4A_7C15));
                    let mut stack: Vec<u64> = vec![];
                    let mut cm: u64 = !0;
                    let mut k = 0usize;
                    for o in ops {
                        let (t, c1) = (qi(o.q_target), qi(o.q_control1));
                        let mut m = cm;
                        if o.c_condition != NO_BIT && o.kind != K::PushCondition { m &= b[o.c_condition.0 as usize]; }
                        match o.kind {
                            K::PushCondition => { stack.push(cm); cm &= b[o.c_condition.0 as usize]; }
                            K::PopCondition => { if let Some(a) = stack.pop() { cm = a; } }
                            K::X => q[t] ^= m,
                            K::CX => q[t] ^= m & q[c1],
                            K::Swap => { let d = (q[t] ^ q[c1]) & m; q[t] ^= d; q[c1] ^= d; }
                            K::Hmr | K::R => {
                                q[t] &= !m;
                                if o.kind == K::Hmr && o.c_target != NO_BIT {
                                    rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17;
                                    let bb = o.c_target.0 as usize;
                                    b[bb] = (b[bb] & !m) | (rng & m);
                                }
                            }
                            K::BitInvert => b[o.c_target.0 as usize] ^= m,
                            K::BitStore0 => b[o.c_target.0 as usize] &= !m,
                            K::BitStore1 => b[o.c_target.0 as usize] |= m,
                            K::CCX => {
                                let p = q[c1] & q[qi(o.q_control2)];
                                let bad = match kind[k] {
                                    1 => (q[t] ^ p) & m != 0,
                                    2 => p & m != 0,
                                    _ => false,
                                };
                                if bad { first_bad[k].fetch_min(bi as u32, Relaxed); }
                                q[t] ^= p & m;
                                k += 1;
                            }
                            _ => {}
                        }
                    }
                    bi += threads;
                }
            });
        }
    });
    let mut s = String::new();
    let _ = writeln!(s, "C10X batches={batches} shots={} threads={threads} wall_s={:.1}", batches * 64, t0.elapsed().as_secs_f64());
    for (kn, kv) in [("unc", 1u8), ("never", 2u8)] {
        let mut line = format!("C10X {kn}: start={}", kind.iter().filter(|&&k| k == kv).count());
        let mut cp = 4u64;
        while cp <= batches {
            let alive = (0..idx.len()).filter(|&k| kind[k] == kv && (first_bad[k].load(Relaxed) as u64) >= cp).count();
            line += &format!(" | {}sh:{}", cp * 64, alive);
            cp *= 4;
        }
        let alive = (0..idx.len()).filter(|&k| kind[k] == kv && first_bad[k].load(Relaxed) == u32::MAX).count();
        line += &format!(" | all:{alive}");
        let _ = writeln!(s, "{line}");
    }
    // motif survival for uncompute candidates
    let mut m: BTreeMap<String, (u64, u64)> = BTreeMap::new();
    for k in 0..idx.len() {
        if kind[k] != 1 { continue; }
        let e = m.entry(motif(ops, idx[k])).or_insert((0, 0));
        e.0 += 1;
        if first_bad[k].load(Relaxed) == u32::MAX { e.1 += 1; }
    }
    let mut v: Vec<_> = m.into_iter().collect();
    v.sort_by(|a, b| b.1 .0.cmp(&a.1 .0).then(a.0.cmp(&b.0)));
    for (mm, (n, alive)) in v.iter().take(15) {
        let _ = writeln!(s, "C10X unc motif start={n} survive={alive} :: {mm}");
    }
    s
}
