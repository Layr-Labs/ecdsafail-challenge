//! Deterministic post-pass at final physical row coordinates.
use super::{budget630, codek630, inner630, lowerr630, stack630, ureg630, Row};
use std::collections::{BTreeMap, VecDeque};
use std::sync::{Arc, Condvar, Mutex};

mod config;
mod columns;
mod cap;
mod walks;
mod scans;
mod scan_cut;
mod fast_rewind;
mod carry;
mod fold;
mod cancel;
mod liveness;
#[path = "budget630_windows.rs"]
mod budget_windows;

pub(super) fn arity(k: u16) -> usize {
    match k {
        13 => 3,
        8 | 9 => 2,
        6 | 7 | 12 => 1,
        _ => 0,
    }
}

pub fn block_len(name: &str) -> usize {
    config::BLOCKS.iter().find(|b| b.0 == name).unwrap().1
}

pub(super) fn varint(b: &mut &[u8]) -> usize {
    let mut n = 0;
    for shift in (0..63).step_by(7) {
        let (&x, rest) = b.split_first().expect("truncated varint");
        *b = rest;
        n |= usize::from(x & 127) << shift;
        if x < 128 {
            return n;
        }
    }
    panic!("invalid varint")
}

fn patch(base: &[Row], bytes: &[u8], expected: usize, masked: bool) -> Vec<Row> {
    let unpacked = super::lzma::decode(bytes).expect("decode row patch");
    let mut b = unpacked.as_slice();
    let mut cursor = 0usize;
    let mut out = Vec::with_capacity(expected);
    while !b.is_empty() {
        let token = varint(&mut b);
        let (n, kind) = if masked {
            (token >> 2, token & 3)
        } else {
            (token >> 1, token & 1)
        };
        assert!(n > 0 && n <= expected - out.len());
        if kind == 1 {
            let (data, rest) = b.split_at(n * 8);
            b = rest;
            out.extend(
                data.chunks_exact(8)
                    .map(|r| std::array::from_fn(|i| u16::from_le_bytes([r[2 * i], r[2 * i + 1]]))),
            );
        } else if kind == 0 {
            let z = varint(&mut b);
            let shift = (z as isize >> 1) ^ -((z & 1) as isize);
            let p = cursor.checked_add_signed(shift).unwrap();
            out.extend_from_slice(&base[p..p + n]);
            cursor = p + n;
        } else {
            assert_eq!(kind, 2);
            out.resize(out.len() + n, [0; 4]);
        }
    }
    assert_eq!(out.len(), expected);
    out
}

fn early_adjoint(name: &str, raw: &[Row], forward: &[Row], release_len: usize) -> Vec<Row> {
    let which = usize::from(name == "s29_early");
    let rows = walks::adjoint(raw, forward, which);
    assert_eq!(rows.len(), release_len, "release segment {name}");
    let rows = budget630::certified(name, rows);
    walks::replace_early_adjoint(rows, which)
}

#[path = "div800.rs"]
mod div800;

#[path = "tail.rs"]
mod tail;

fn mbu_finish(name: &str, rows: Vec<Row>) -> Vec<Row> {
    let rows = budget630::mbu::rewrite(name, rows);
    let rows = match name {
        "s30" => scan_cut::ip(rows),
        "s19" => fast_rewind::rewind(rows),
        "s06" | "s10" => cancel::cancel(rows),
        "s23" | "s26_sweep" => {
            let rows = carry::hybrid(name, rows, 7_200_000);
            let end = rows.len();
            fold::folds(rows, 0, end, 2_000_000)
        }
        "s14" => div800::scan_hit(rows),
        "s08" | "s12" | "s25" | "s28" => div800::increment_runs(&rows),
        _ => rows,
    };
    let rows = match name {
        "s03" | "s05" | "s12" | "s14" | "s21" | "s28" => div800::merge(name, rows),
        _ => rows,
    };
    tail::rewrite(name, budget630::mbu2::rewrite(name, rows))
}

fn compose_non_s26_pre(
    name: &str,
    raw: Vec<Row>,
    release_len: usize,
    forward: Option<&[Row]>,
    cuts: &[u8],
) -> Vec<Row> {
    if matches!(name, "s13_early" | "s29_early") {
        let rows = early_adjoint(name, &raw, forward.expect("forward upper"), release_len);
        return rows;
    }
    let rows = match name {
        "s02_upper" | "s18_upper" => walks::upper(&raw, usize::from(name == "s18_upper")),
        "s02_col1" | "s18_col1" | "s02_capped" | "s18_capped" => {
            walks::front(usize::from(name.starts_with("s18")), name.ends_with("capped"))
        }
        "s03" => scans::b(raw),
        "s19" => scans::bp(raw),
        "s06" | "s10" | "s23" => liveness::prune(raw),
        "s08" => patch(&raw, include_bytes!("composition/s08-original.lzma"), 102_344_358, false),
        "s25" => patch(&raw, include_bytes!("composition/s25-original.lzma"), 99_447_038, false),
        "s05" => patch(&raw, include_bytes!("composition/s05-retained.lzma"), release_len, true),
        "s21" => patch(&raw, include_bytes!("composition/s21-retained.lzma"), release_len, true),
        "s12" | "s28" | "s29_late" => patch(&raw, config::blob(name), release_len, false),
        _ => raw,
    };
    if !matches!(name, "s08" | "s25" | "s02_upper" | "s18_upper") {
        assert_eq!(rows.len(), release_len, "release segment {name}");
    }
    let rows = match name {
        "s05" | "s21" => lowerr630::generate(name, rows),
        "s12" | "s28" => ureg630::generate(name, rows),
        "s08" | "s25" => {
            let item = if name == "s08" { 4 } else { 12 };
            let stack = stack630::generate(item, rows);
            let inner = inner630::generate(item, &stack);
            codek630::generate(item, inner, &stack)
        }
        "s00" | "s03" | "s06" | "s10" | "s14" | "s19" | "s23" | "s30" => {
            budget630::certified(name, rows)
        }
        _ => rows,
    };
    match budget_windows::WINDOWS.iter().find(|w| w.0 == name) {
        Some(&(_, start, end)) if !matches!(name, "s02_upper" | "s18_upper") => {
            budget630::windowed(rows, &cuts[start..end])
        }
        _ => rows,
    }
}

pub fn segments(input: impl Iterator<Item = Row>, mut output: impl FnMut(&str, Vec<Row>)) {
    let mut src = input;
    let mut forward = Vec::new();
    let mut fp_tail = None;
    let cuts = super::lzma::decode(include_bytes!("budget2-cuts.lzma")).expect("budget2 windows");
    for &(name, n, release_len) in config::BLOCKS {
        let raw = if name == "s26_tail" {
            Vec::new()
        } else {
            let v: Vec<_> = src.by_ref().take(n).collect();
            assert_eq!(v.len(), n);
            v
        };
        if matches!(name, "s13_early" | "s29_early") {
            let rows = early_adjoint(name, &raw, &forward, release_len);
            forward = Vec::new();
            output(name, rows);
            continue;
        }
        let rows = match name {
            "s02_upper" | "s18_upper" => {
                let result = walks::upper(&raw, usize::from(name == "s18_upper"));
                assert!(forward.is_empty());
                forward = raw;
                result
            }
            "s02_col1" | "s18_col1" | "s02_capped" | "s18_capped" => {
                walks::front(usize::from(name.starts_with("s18")), name.ends_with("capped"))
            }
            "s03" => scans::b(raw),
            "s19" => scans::bp(raw),
            "s06" | "s10" | "s23" => liveness::prune(raw),
            "s26_sweep" => {
                let (_, n_tail, _) = *config::BLOCKS.iter().find(|b| b.0 == "s26_tail").unwrap();
                let mut whole = raw;
                whole.reserve_exact(n_tail);
                whole.extend(src.by_ref().take(n_tail));
                assert_eq!(whole.len(), n + n_tail);
                let mut kept = liveness::prune(whole);
                fp_tail = Some(kept.split_off(release_len));
                kept
            }
            "s26_tail" => fp_tail.take().unwrap(),
            "s08" => patch(&raw, include_bytes!("composition/s08-original.lzma"), 102_344_358, false),
            "s25" => patch(&raw, include_bytes!("composition/s25-original.lzma"), 99_447_038, false),
            "s05" => patch(&raw, include_bytes!("composition/s05-retained.lzma"), release_len, true),
            "s21" => patch(&raw, include_bytes!("composition/s21-retained.lzma"), release_len, true),
            "s12" | "s28" | "s29_late" => patch(&raw, config::blob(name), release_len, false),
            _ => raw,
        };
        if !matches!(name, "s08" | "s25" | "s02_upper" | "s18_upper") {
            assert_eq!(rows.len(), release_len, "release segment {name}");
        }
        let rows = match name {
            "s05" | "s21" => lowerr630::generate(name, rows),
            "s12" | "s28" => ureg630::generate(name, rows),
            "s08" | "s25" => {
                let item = if name == "s08" { 4 } else { 12 };
                let stack = stack630::generate(item, rows);
                let inner = inner630::generate(item, &stack);
                codek630::generate(item, inner, &stack)
            }
            "s00" | "s03" | "s06" | "s10" | "s14" | "s19" | "s23" | "s26_sweep" | "s26_tail"
            | "s30" => budget630::certified(name, rows),
            _ => rows,
        };
        let rows = match budget_windows::WINDOWS.iter().find(|w| w.0 == name) {
            Some(&(_, start, end)) if !matches!(name, "s02_upper" | "s18_upper") => {
                budget630::windowed(rows, &cuts[start..end])
            }
            _ => rows,
        };
        output(name, rows);
    }
    assert!(src.next().is_none());
}

enum CompJob {
    Single {
        idx: usize,
        name: &'static str,
        raw: Vec<Row>,
        release_len: usize,
        fwd: Option<Arc<Vec<Row>>>,
    },
    S26Pair {
        idx_sweep: usize,
        idx_tail: usize,
        whole: Vec<Row>,
        release_sweep: usize,
        release_tail: usize,
    },
}

/// Parallel `segments_mbu` across up to `min(build_threads(), 8)` workers (bounded in-flight queue, strict block-order emission).
pub fn segments_mbu(input: impl Iterator<Item = Row>, output: impl FnMut(&str, Vec<Row>)) {
    let _ = segments_mbu_heads(input, output);
}

fn segments_mbu_heads(
    input: impl Iterator<Item = Row>,
    mut output: impl FnMut(&str, Vec<Row>),
) -> (Vec<Row>, Vec<Row>) {
    let mut s03_head = Vec::new();
    let mut s19_head = Vec::new();
    let cuts = Arc::new(
        super::lzma::decode(include_bytes!("budget2-cuts.lzma")).expect("budget2 windows"),
    );
    let nthreads = super::post_pass::build_threads().min(8).max(1);
    if nthreads <= 1 {
        let mut src = input;
        let mut forward = Vec::new();
        let mut fp_tail = None;
        for &(name, n, release_len) in config::BLOCKS {
            let raw = if name == "s26_tail" {
                Vec::new()
            } else {
                let v: Vec<_> = src.by_ref().take(n).collect();
                assert_eq!(v.len(), n);
                v
            };
            if name == "s03" {
                s03_head = raw[..4096].to_vec();
            } else if name == "s19" {
                s19_head = raw[..4096].to_vec();
            }
            if matches!(name, "s13_early" | "s29_early") {
                let rows = early_adjoint(name, &raw, &forward, release_len);
                forward = Vec::new();
                output(name, mbu_finish(name, rows));
                continue;
            }
            let pre = match name {
                "s02_upper" | "s18_upper" => {
                    let result = walks::upper(&raw, usize::from(name == "s18_upper"));
                    assert!(forward.is_empty());
                    forward = raw;
                    let r = match budget_windows::WINDOWS.iter().find(|w| w.0 == name) {
                        _ => result,
                    };
                    r
                }
                "s26_sweep" => {
                    let (_, n_tail, _) = *config::BLOCKS.iter().find(|b| b.0 == "s26_tail").unwrap();
                    let mut whole = raw;
                    whole.reserve_exact(n_tail);
                    whole.extend(src.by_ref().take(n_tail));
                    assert_eq!(whole.len(), n + n_tail);
                    let mut kept = liveness::prune(whole);
                    fp_tail = Some(kept.split_off(release_len));
                    budget630::certified(name, kept)
                }
                "s26_tail" => budget630::certified(name, fp_tail.take().unwrap()),
                _ => compose_non_s26_pre(name, raw, release_len, None, &cuts),
            };
            output(name, mbu_finish(name, pre));
        }
        assert!(src.next().is_none());
        return (s03_head, s19_head);
    }

    struct QueueState {
        jobs: VecDeque<CompJob>,
        closed: bool,
    }
    struct OutState {
        ready: BTreeMap<usize, (&'static str, Vec<Row>)>,
        next_idx: usize,
    }
    let queue = Mutex::new(QueueState {
        jobs: VecDeque::new(),
        closed: false,
    });
    let q_cv = Condvar::new();
    let out_state = Mutex::new(OutState {
        ready: BTreeMap::new(),
        next_idx: 0,
    });
    let o_cv = Condvar::new();
    let inflight_max = nthreads * 2;

    std::thread::scope(|sc| {
        let mut src = input;
        let mut fwd02: Option<Arc<Vec<Row>>> = None;
        let mut fwd18: Option<Arc<Vec<Row>>> = None;

        for _ in 0..nthreads {
            let cuts_w = Arc::clone(&cuts);
            let q_ref = &queue;
            let q_cv_ref = &q_cv;
            let o_ref = &out_state;
            let o_cv_ref = &o_cv;
            std::thread::Builder::new()
                .stack_size(64 << 20)
                .spawn_scoped(sc, move || loop {
                    let job = {
                        let mut g = q_ref.lock().unwrap();
                        while g.jobs.is_empty() && !g.closed {
                            g = q_cv_ref.wait(g).unwrap();
                        }
                        match g.jobs.pop_front() {
                            Some(j) => {
                                q_cv_ref.notify_all();
                                j
                            }
                            None => break,
                        }
                    };
                    match job {
                        CompJob::Single {
                            idx,
                            name,
                            raw,
                            release_len,
                            fwd,
                        } => {
                            let pre = compose_non_s26_pre(
                                name,
                                raw,
                                release_len,
                                fwd.as_deref().map(|v| v.as_slice()),
                                &cuts_w,
                            );
                            drop(fwd);
                            let fin = mbu_finish(name, pre);
                            let mut og = o_ref.lock().unwrap();
                            og.ready.insert(idx, (name, fin));
                            o_cv_ref.notify_all();
                        }
                        CompJob::S26Pair {
                            idx_sweep,
                            idx_tail,
                            whole,
                            release_sweep,
                            release_tail,
                        } => {
                            let mut kept = liveness::prune(whole);
                            let tail_raw = kept.split_off(release_sweep);
                            assert_eq!(kept.len(), release_sweep);
                            assert_eq!(tail_raw.len(), release_tail);
                            let sweep_pre = budget630::certified("s26_sweep", kept);
                            let sweep_fin = mbu_finish("s26_sweep", sweep_pre);
                            {
                                let mut og = o_ref.lock().unwrap();
                                og.ready.insert(idx_sweep, ("s26_sweep", sweep_fin));
                                o_cv_ref.notify_all();
                            }
                            let tail_pre = budget630::certified("s26_tail", tail_raw);
                            let tail_fin = mbu_finish("s26_tail", tail_pre);
                            {
                                let mut og = o_ref.lock().unwrap();
                                og.ready.insert(idx_tail, ("s26_tail", tail_fin));
                                o_cv_ref.notify_all();
                            }
                        }
                    }
                })
                .expect("spawn composition worker");
        }

        let mut push_job = |job: CompJob, next_to_emit: &mut usize| {
            loop {
                // Drain any already-finished in-order blocks while enqueueing
                {
                    let mut drained = Vec::new();
                    {
                        let mut og = out_state.lock().unwrap();
                        loop {
                            let ni = og.next_idx;
                            let Some(v) = og.ready.remove(&ni) else { break; };
                            drained.push(v);
                            og.next_idx += 1;
                            *next_to_emit = og.next_idx;
                        }
                    }
                    for (bname, brows) in drained {
                        output(bname, brows);
                    }
                }
                let mut g = queue.lock().unwrap();
                if g.jobs.len() < inflight_max {
                    g.jobs.push_back(job);
                    q_cv.notify_one();
                    break;
                }
                drop(g);
                std::thread::yield_now();
            }
        };

        let nblocks = config::BLOCKS.len();
        let mut next_to_emit = 0usize;
        let s26_tail_idx = config::BLOCKS.iter().position(|b| b.0 == "s26_tail").unwrap();
        let s26_tail_rel = config::BLOCKS[s26_tail_idx].2;

        for (idx, &(name, n, release_len)) in config::BLOCKS.iter().enumerate() {
            if name == "s26_tail" {
                continue;
            }
            if name == "s26_sweep" {
                let n_tail = config::BLOCKS[s26_tail_idx].1;
                let mut whole: Vec<Row> = Vec::with_capacity(n + n_tail);
                whole.extend(src.by_ref().take(n + n_tail));
                assert_eq!(whole.len(), n + n_tail);
                push_job(
                    CompJob::S26Pair {
                        idx_sweep: idx,
                        idx_tail: s26_tail_idx,
                        whole,
                        release_sweep: release_len,
                        release_tail: s26_tail_rel,
                    },
                    &mut next_to_emit,
                );
                continue;
            }
            let raw: Vec<Row> = src.by_ref().take(n).collect();
            assert_eq!(raw.len(), n);
            if name == "s03" {
                s03_head = raw[..4096].to_vec();
            } else if name == "s19" {
                s19_head = raw[..4096].to_vec();
            }
            let fwd = match name {
                "s02_upper" => {
                    let a = Arc::new(raw);
                    fwd02 = Some(Arc::clone(&a));
                    // Spawn task owns Arc::try_unwrap? No, borrow via fwd_in, raw cloned into worker only for upper (~1.1GB transient)
                    push_job(
                        CompJob::Single {
                            idx,
                            name,
                            raw: (*a).clone(),
                            release_len,
                            fwd: None,
                        },
                        &mut next_to_emit,
                    );
                    continue;
                }
                "s18_upper" => {
                    let a = Arc::new(raw);
                    fwd18 = Some(Arc::clone(&a));
                    push_job(
                        CompJob::Single {
                            idx,
                            name,
                            raw: (*a).clone(),
                            release_len,
                            fwd: None,
                        },
                        &mut next_to_emit,
                    );
                    continue;
                }
                "s13_early" => fwd02.take(),
                "s29_early" => fwd18.take(),
                _ => None,
            };
            push_job(
                CompJob::Single {
                    idx,
                    name,
                    raw,
                    release_len,
                    fwd,
                },
                &mut next_to_emit,
            );
        }
        assert!(src.next().is_none());
        {
            let mut g = queue.lock().unwrap();
            g.closed = true;
            q_cv.notify_all();
        }
        while next_to_emit < nblocks {
            let mut drained = Vec::new();
            {
                let mut og = out_state.lock().unwrap();
                while og.next_idx < nblocks && !og.ready.contains_key(&og.next_idx) {
                    og = o_cv.wait(og).unwrap();
                }
                loop {
                    let ni = og.next_idx;
                    let Some(v) = og.ready.remove(&ni) else { break; };
                    drained.push(v);
                    og.next_idx += 1;
                    next_to_emit = og.next_idx;
                }
            }
            for (bname, brows) in drained {
                output(bname, brows);
            }
        }
    });
    (s03_head, s19_head)
}

/// Composition of replaced forward scan segments (`s03` and `s19`).
pub fn fw_compose(name: &str, raw: Vec<Row>) -> Vec<Row> {
    assert!(matches!(name, "s03" | "s19"));
    let rows = budget630::certified(name, raw);
    let rows = budget630::mbu::rewrite(name, rows);
    let rows = if name == "s03" {
        div800::merge(name, rows)
    } else {
        rows
    };
    tail::rewrite(name, budget630::mbu2::rewrite(name, rows))
}

/// Composition of scan-port `s30`.
pub fn compose_s30_ip(raw: Vec<Row>) -> Vec<Row> {
    let rows = budget630::certified("s30", raw);
    let rows = budget630::mbu::rewrite("s30", rows);
    let rows = scan_cut::ip(rows);
    tail::rewrite("s30", budget630::mbu2::rewrite("s30", rows))
}

pub struct BaseCompOut {
    pub base: Vec<Row>,
    pub entry_s03: super::scans629::FsbEntry,
    pub entry_s19: super::scans629::FsbEntry,
    pub entry_s30: super::scans629::FsbEntry,
    pub s03_raw_head: Vec<Row>,
    pub s19_raw_head: Vec<Row>,
    pub s30_probe_t: usize,
}

/// Allocate the rewritten arithmetic on 630 physical lanes.
pub fn output(src: impl Iterator<Item = Row>, sink: impl FnMut(Row)) {
    let mut writer = super::layer630::Writer::new(sink);
    segments_mbu(src, |_, rows| rows.into_iter().for_each(|r| writer.row(r)));
    writer.finish();
}

/// Run `segments_mbu` -> `layer630` while extracting exact `fsbpk` entry states for `s03_b15`, `s19_bp15`, and `s30_ip`.
pub fn output_with_fsb(src: impl Iterator<Item = Row>) -> BaseCompOut {
    use super::scans629::{FsbEntry, FsbTracker, H496IP, H532IP, S01_B15_PRE, S17_BP15_FIN, S17_BP15_PRE};

    let mut base: Vec<Row> = Vec::with_capacity(super::layer630::FINAL_COUNT);
    let out_cnt = std::cell::Cell::new(0usize);
    let last_out = std::cell::Cell::new([0u16; 4]);
    let mut writer = super::layer630::Writer::new(|r| {
        base.push(r);
        out_cnt.set(out_cnt.get() + 1);
        last_out.set(r);
    });
    let mut trk_main = Some(FsbTracker::new());
    let mut trk_03: Option<FsbTracker> = None;
    let mut trk_19: Option<FsbTracker> = None;
    let mut entry_s03: Option<FsbEntry> = None;
    let mut entry_s19: Option<FsbEntry> = None;
    let mut entry_s30: Option<FsbEntry> = None;
    let mut s30_probe_t: Option<usize> = None;
    const NONE16: u16 = u16::MAX;
    const S30_PROBE: Row = [7, 497, 11892, NONE16];

    let (s03_raw_head, s19_raw_head) = segments_mbu_heads(src, |name, rows| {
        if name == "s01" {
            let mut f03 = trk_main.as_ref().unwrap().clone();
            for &r in &S01_B15_PRE {
                f03.step(r, r);
            }
            trk_03 = Some(f03);
        } else if name == "s17" {
            let mut f19 = trk_main.as_ref().unwrap().clone();
            for (&rp, &rf) in S17_BP15_PRE.iter().zip(S17_BP15_FIN.iter()) {
                f19.step(rp, rf);
            }
            trk_19 = Some(f19);
        } else if name == "s30" {
            let pp = rows.iter().rposition(|r| *r == S30_PROBE).expect("s30 probe");
            s30_probe_t = Some(rows.len() - pp - 1);
        }

        for (idx_in_blk, r_pre) in rows.into_iter().enumerate() {
            if trk_main.is_some() {
                if name == "s28" && idx_in_blk == 53 {
                    trk_main.as_mut().unwrap().step(H496IP, H496IP);
                } else if name == "s29_late" && idx_in_blk == 1_580_038 {
                    trk_main.as_mut().unwrap().step(H532IP, H532IP);
                }
            }

            let out_before = out_cnt.get();
            writer.row(r_pre);
            let out_after = out_cnt.get();
            if trk_main.is_some() {
                if name != "s30" && name != "s31" && name != "tail_nonce" {
                    assert_eq!(out_after, out_before + 1, "unexpected layer630 insert in {name}");
                    let r_fin = last_out.get();
                    trk_main.as_mut().unwrap().step(r_pre, r_fin);
                    if let Some(t03) = trk_03.as_mut() {
                        if matches!(name, "s02_col1" | "s02_capped" | "s02_upper") {
                            t03.step(r_pre, r_fin);
                        }
                    }
                    if let Some(t19) = trk_19.as_mut() {
                        if matches!(name, "s18_early" | "s18_col1" | "s18_capped" | "s18_upper") {
                            t19.step(r_pre, r_fin);
                        }
                    }
                }
            }
        }

        if name == "s02_upper" {
            let t03 = trk_03.take().unwrap();
            assert_eq!(t03.gpos, 211_391_059);
            entry_s03 = Some(t03.snapshot());
        } else if name == "s18_upper" {
            let t19 = trk_19.take().unwrap();
            assert_eq!(t19.gpos, 1_273_471_548);
            entry_s19 = Some(t19.snapshot());
        } else if name == "s29_late" {
            let tm = trk_main.take().unwrap();
            assert_eq!(tm.gpos, 2_146_088_935);
            entry_s30 = Some(tm.snapshot());
        }
    });
    writer.finish();
    assert_eq!(base.len(), super::layer630::FINAL_COUNT);
    BaseCompOut {
        base,
        entry_s03: entry_s03.expect("entry_s03"),
        entry_s19: entry_s19.expect("entry_s19"),
        entry_s30: entry_s30.expect("entry_s30"),
        s03_raw_head,
        s19_raw_head,
        s30_probe_t: s30_probe_t.expect("s30_probe_t"),
    }
}
