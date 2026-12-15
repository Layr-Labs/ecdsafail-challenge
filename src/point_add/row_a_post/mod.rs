//! Exact 0-Hmr post-emission chain (`Cleanup(false) -> triangle::block -> Cleanup(false)`),
//! reblocked on `262,144` (`1 << 18`) body rows between stages, strictly bypassing the single
//! `96`-row tail appended once after `finish()`.

#![allow(dead_code, unused_mut)]

pub(crate) mod coat;
mod join;
#[path = "extendpass.rs"]
mod reduce;
pub(crate) mod spin;
pub mod almond_post;
pub mod cleanup;
pub mod triangle;

use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use super::{cuts, post_pass, Row};

/// Per-Cleanup MBU cap for Q <= 626 (0 = disabled; >0 enables Stage 1 & Stage 3 MBU on clean bits 65_500 & 65_501).
pub static ROW_A_MBU_CAP: AtomicU64 = AtomicU64::new(0);
/// Prefer `1.0 op/CCX` clears before `3.0 ops/CCX` loans under `ROW_A_MBU_CAP` (default `true`).
pub static ROW_A_CLEARS_FIRST: AtomicBool = AtomicBool::new(true);
/// Separate per-Cleanup MBU loan cap (`0` = clears-only `1.0 op/CCX`; `u64::MAX` = shared with `ROW_A_MBU_CAP`).
pub static ROW_A_LOAN_CAP: AtomicU64 = AtomicU64::new(0);

pub const ROW_A_BLOCK: usize = 1 << 18;

#[derive(Default, Debug)]
pub struct RowAChainStats {
    pub in_rows: u64,
    pub stage1_rows: u64,
    pub stage1_ccx: u64,
    pub stage2_rows: u64,
    pub stage2_ccx: u64,
    pub out_rows: u64,
    pub out_ccx: u64,
    pub out_hmr: u64,
    pub s1_clears: u64,
    pub s1_loans: u64,
    pub s3_clears: u64,
    pub s3_loans: u64,
    pub max_q: u16,
    pub max_bit: u16,
    pub depth: i64,
    pub tri_stats: [triangle::Stat; 2],
    pub almond: almond_post::Stats,
}

fn emit_checked_rows<F: FnMut(&[Row])>(rows: &[Row], max_width: usize, stats: &mut RowAChainStats, sink: &mut F) {
    if rows.is_empty() { return; }
    for &r in rows {
        stats.out_rows += 1;
        if r[0] == 13 { stats.out_ccx += 1; }
        else if r[0] == 12 { stats.out_hmr += 1; }
        else if r[0] == 15 { stats.depth += 1; }
        else if r[0] == 16 {
            stats.depth -= 1;
            assert!(stats.depth >= 0, "RowAChainSink: condition depth dipped below 0");
        }
        if let Some(q) = cuts::row_max_qubit(r) {
            assert!((q as usize) < max_width, "RowAChainSink: emitted qubit {} >= max_width {} (row={:?})", q, max_width, r);
            if q > stats.max_q { stats.max_q = q; }
        }
        if let Some(b) = post_pass::row_max_bit(r) {
            assert!(b <= 65534, "RowAChainSink: emitted classical bit {} > 65534 (row={:?})", b, r);
            if b > stats.max_bit { stats.max_bit = b; }
        }
    }
    sink(rows);
}

pub struct RowAChainSink<F: FnMut(&[Row])> {
    max_width: usize,
    c1: Option<cleanup::Cleanup>,
    c2: Option<cleanup::Cleanup>,
    almond: almond_post::AlmondPost,
    buf1: Vec<Row>,
    out1: Vec<Row>,
    buf2: Vec<Row>,
    out2: Vec<Row>,
    buf3: Vec<Row>,
    out3: Vec<Row>,
    pub stats: RowAChainStats,
    sink: F,
}

fn init_cleanups_from_q(q: &[usize], max_width: usize) -> (cleanup::Cleanup, cleanup::Cleanup) {
    let max_ops = if max_width <= 626 {
        4_200_000_000
    } else if max_width == 627 {
        3_900_000_000
    } else {
        3_400_000_000
    };
    let mcap = if max_width <= 626 { ROW_A_MBU_CAP.load(Ordering::Relaxed) } else { 0 };
    let cstage = post_pass::ENABLE_CLEAN_STAGE.load(Ordering::Relaxed);
    (
        cleanup::Cleanup::new_with_limits_bit_clean(q, mcap, max_width, max_ops, 65_500, (cstage & 1) != 0),
        cleanup::Cleanup::new_with_limits_bit_clean(q, mcap, max_width, max_ops, 65_501, (cstage & 2) != 0),
    )
}

fn extract_input_qubits(prefix: &[Row]) -> Vec<usize> {
    let mut q = Vec::with_capacity(512);
    for &[k, r, t, _] in prefix.iter().take(2000) {
        if k == 2 {
            assert!(r < 2, "RowAChainSink: unexpected qubit register id {}", r);
            q.push(t as usize);
        }
    }
    q.sort_unstable();
    q.dedup();
    assert_eq!(q.len(), 512, "RowAChainSink: expected 512 declared qubit inputs in prefix, got {}", q.len());
    q
}

/// 3-stage pipelined exact equivalent of RowAChainSink (Stage 1 Cleanup -> Stage 2 triangle::block_width -> Stage 3 Cleanup).
pub fn run_pipelined<F: FnMut(&[Row])>(
    rx_in: std::sync::mpsc::Receiver<Vec<Row>>,
    max_width: usize,
    mut sink: F,
) -> RowAChainStats {
    use std::sync::mpsc;
    assert!(
        max_width >= 625 && max_width <= 628,
        "run_pipelined expects max_width in 625..=628, got {}",
        max_width
    );
    let mcap = if max_width <= 626 { ROW_A_MBU_CAP.load(Ordering::Relaxed) } else { 0 };
    let cstage = post_pass::ENABLE_CLEAN_STAGE.load(Ordering::Relaxed);
    let max_ops = if max_width <= 626 { 4_200_000_000 } else if max_width == 627 { 3_900_000_000 } else { 3_400_000_000 };

    let (tx_s2, rx_s2) = mpsc::sync_channel::<Vec<Row>>(16);
    let (tx_s3, rx_s3) = mpsc::sync_channel::<Vec<Row>>(16);
    let (tx_q, rx_q) = mpsc::sync_channel::<Vec<usize>>(1);

    let mut stats = RowAChainStats::default();
    let ((in_rows, s1_rows, s1_ccx, s1_clears, s1_loans), (s2_rows, s2_ccx, tri_stats)) = std::thread::scope(|sc| {
        let h1 = sc.spawn(move || {
            let mut in_rows = 0u64;
            let mut s1_rows = 0u64;
            let mut s1_ccx = 0u64;
            let mut buf1 = Vec::with_capacity(ROW_A_BLOCK);
            let mut out1 = Vec::with_capacity(ROW_A_BLOCK);
            let mut c1: Option<cleanup::Cleanup> = None;

            let flush1 = |buf1: &mut Vec<Row>,
                          out1: &mut Vec<Row>,
                          c1: &mut Option<cleanup::Cleanup>,
                          final_flush: bool,
                          s1_rows: &mut u64,
                          s1_ccx: &mut u64| {
                if c1.is_none() {
                    assert!(!buf1.is_empty(), "RowAChainSink::run_pipelined: empty stream");
                    let q = extract_input_qubits(buf1);
                    tx_q.send(q.clone()).expect("tx_q");
                    *c1 = Some(cleanup::Cleanup::new_with_limits_bit_clean(&q, mcap, max_width, max_ops, 65_500, (cstage & 1) != 0));
                }
                let cl = c1.as_mut().unwrap();
                out1.clear();
                if !buf1.is_empty() {
                    cl.block(buf1, out1);
                    buf1.clear();
                }
                if final_flush {
                    cl.finish(out1);
                }
                *s1_rows += out1.len() as u64;
                for &r in out1.iter() {
                    if r[0] == 13 { *s1_ccx += 1; }
                }
                if !out1.is_empty() {
                    tx_s2.send(std::mem::replace(out1, Vec::with_capacity(ROW_A_BLOCK))).expect("tx_s2");
                }
            };

            while let Ok(chunk) = rx_in.recv() {
                in_rows += chunk.len() as u64;
                let mut off = 0usize;
                while off < chunk.len() {
                    let take = (ROW_A_BLOCK - buf1.len()).min(chunk.len() - off);
                    buf1.extend_from_slice(&chunk[off..off + take]);
                    off += take;
                    if buf1.len() == ROW_A_BLOCK {
                        flush1(&mut buf1, &mut out1, &mut c1, false, &mut s1_rows, &mut s1_ccx);
                    }
                }
            }
            flush1(&mut buf1, &mut out1, &mut c1, true, &mut s1_rows, &mut s1_ccx);
            drop(tx_s2);
            let (s1_clears, s1_loans) = c1.as_ref().map(|c| (c.transfer.tx.clears, c.transfer.tx.loans)).unwrap_or((0, 0));
            (in_rows, s1_rows, s1_ccx, s1_clears, s1_loans)
        });

        let h2 = sc.spawn(move || {
            let mut s2_rows = 0u64;
            let mut s2_ccx = 0u64;
            let mut tri_stats = [triangle::Stat::default(), triangle::Stat::default()];
            let mut buf2 = Vec::with_capacity(ROW_A_BLOCK);
            let mut out2 = Vec::with_capacity(ROW_A_BLOCK);

            let flush2 = |buf2: &mut Vec<Row>,
                          out2: &mut Vec<Row>,
                          tri_stats: &mut [triangle::Stat; 2],
                          s2_rows: &mut u64,
                          s2_ccx: &mut u64| {
                if buf2.is_empty() { return; }
                out2.clear();
                triangle::block_width(buf2, out2, tri_stats, max_width);
                buf2.clear();
                *s2_rows += out2.len() as u64;
                for &r in out2.iter() {
                    if r[0] == 13 { *s2_ccx += 1; }
                }
                if !out2.is_empty() {
                    tx_s3.send(std::mem::replace(out2, Vec::with_capacity(ROW_A_BLOCK))).expect("tx_s3");
                }
            };

            while let Ok(chunk) = rx_s2.recv() {
                let mut off = 0usize;
                while off < chunk.len() {
                    let take = (ROW_A_BLOCK - buf2.len()).min(chunk.len() - off);
                    buf2.extend_from_slice(&chunk[off..off + take]);
                    off += take;
                    if buf2.len() == ROW_A_BLOCK {
                        flush2(&mut buf2, &mut out2, &mut tri_stats, &mut s2_rows, &mut s2_ccx);
                    }
                }
            }
            flush2(&mut buf2, &mut out2, &mut tri_stats, &mut s2_rows, &mut s2_ccx);
            drop(tx_s3);
            (s2_rows, s2_ccx, tri_stats)
        });

        let q = rx_q.recv().expect("rx_q");
        let mut c2 = cleanup::Cleanup::new_with_limits_bit_clean(&q, mcap, max_width, max_ops, 65_501, (cstage & 2) != 0);
        let mut buf3 = Vec::with_capacity(ROW_A_BLOCK);
        let mut out3 = Vec::with_capacity(ROW_A_BLOCK);

        while let Ok(chunk) = rx_s3.recv() {
            let mut off = 0usize;
            while off < chunk.len() {
                let take = (ROW_A_BLOCK - buf3.len()).min(chunk.len() - off);
                buf3.extend_from_slice(&chunk[off..off + take]);
                off += take;
                if buf3.len() == ROW_A_BLOCK {
                    out3.clear();
                    c2.block(&buf3, &mut out3);
                    buf3.clear();
                    emit_checked_rows(&out3, max_width, &mut stats, &mut sink);
                }
            }
        }
        out3.clear();
        if !buf3.is_empty() {
            c2.block(&buf3, &mut out3);
            buf3.clear();
        }
        c2.finish(&mut out3);
        emit_checked_rows(&out3, max_width, &mut stats, &mut sink);

        let (h1_ret, h2_ret) = (h1.join().expect("h1"), h2.join().expect("h2"));
        stats.s3_clears = c2.transfer.tx.clears;
        stats.s3_loans = c2.transfer.tx.loans;
        (h1_ret, h2_ret)
    });

    stats.in_rows = in_rows;
    stats.stage1_rows = s1_rows;
    stats.stage1_ccx = s1_ccx;
    stats.s1_clears = s1_clears;
    stats.s1_loans = s1_loans;
    stats.stage2_rows = s2_rows;
    stats.stage2_ccx = s2_ccx;
    stats.tri_stats = tri_stats;
    assert_eq!(stats.depth, 0, "RowAChainSink: non-zero final condition depth {}", stats.depth);
    assert!(stats.max_q < max_width as u16, "RowAChainSink: final max_q={} >= {}", stats.max_q, max_width);
    stats
}

impl<F: FnMut(&[Row])> RowAChainSink<F> {
    pub fn new(max_width: usize, sink: F) -> Self {
        assert!(
            max_width >= 625 && max_width <= 628,
            "RowAChainSink expects max_width in 625..=628, got {}",
            max_width
        );
        Self {
            max_width,
            c1: None,
            c2: None,
            almond: almond_post::AlmondPost::new_stage_a(),
            buf1: Vec::with_capacity(ROW_A_BLOCK),
            out1: Vec::with_capacity(ROW_A_BLOCK),
            buf2: Vec::with_capacity(ROW_A_BLOCK),
            out2: Vec::with_capacity(ROW_A_BLOCK),
            buf3: Vec::with_capacity(ROW_A_BLOCK),
            out3: Vec::with_capacity(ROW_A_BLOCK),
            stats: RowAChainStats::default(),
            sink,
        }
    }

    fn init_cleanups_from_prefix(prefix: &[Row], max_width: usize) -> (cleanup::Cleanup, cleanup::Cleanup) {
        let mut q = Vec::with_capacity(512);
        for &[k, r, t, _] in prefix.iter().take(2000) {
            if k == 2 {
                assert!(r < 2, "RowAChainSink: unexpected qubit register id {}", r);
                q.push(t as usize);
            }
        }
        q.sort_unstable();
        q.dedup();
        assert_eq!(
            q.len(),
            512,
            "RowAChainSink: expected 512 declared qubit inputs in prefix, got {}",
            q.len()
        );
        // For Q=626, TailSchnSwpSink (PP_OPS_TAIL, ~-12M ops) runs downstream of RowAChainSink,
        // and final_total <= 3,990,000,000 is strictly hard-asserted after TailSchnSwpSink;
        // keep intermediate c1/c2 headroom at 4.200B for 626 only (627 = 3.900B, 628 = 3.400B unchanged).
        let max_ops = if max_width <= 626 {
            4_200_000_000
        } else if max_width == 627 {
            3_900_000_000
        } else {
            3_400_000_000
        };
        let mcap = if max_width <= 626 { ROW_A_MBU_CAP.load(Ordering::Relaxed) } else { 0 };
        let cstage = post_pass::ENABLE_CLEAN_STAGE.load(Ordering::Relaxed);
        (
            cleanup::Cleanup::new_with_limits_bit_clean(&q, mcap, max_width, max_ops, 65_500, (cstage & 1) != 0),
            cleanup::Cleanup::new_with_limits_bit_clean(&q, mcap, max_width, max_ops, 65_501, (cstage & 2) != 0),
        )
    }

    fn emit_stage3_out(&mut self) {
        if self.out3.is_empty() {
            return;
        }
        let max_width = self.max_width;
        let stats = &mut self.stats;
        let sink = &mut self.sink;
        self.almond.push_slice(&self.out3, |chunk| {
            emit_checked_rows(chunk, max_width, stats, sink);
        });
        self.out3.clear();
    }

    fn flush_stage3_block(&mut self, final_flush: bool) {
        let c2 = self
            .c2
            .as_mut()
            .expect("RowAChainSink: stage3 flushed before init");
        self.out3.clear();
        if !self.buf3.is_empty() {
            c2.block(&self.buf3, &mut self.out3);
            self.buf3.clear();
        }
        if final_flush {
            c2.finish(&mut self.out3);
        }
        self.emit_stage3_out();
    }

    fn push_stage3_from_out2(&mut self) {
        let mut off = 0usize;
        let len = self.out2.len();
        while off < len {
            let take = (ROW_A_BLOCK - self.buf3.len()).min(len - off);
            self.buf3.extend_from_slice(&self.out2[off..off + take]);
            off += take;
            if self.buf3.len() == ROW_A_BLOCK {
                self.flush_stage3_block(false);
            }
        }
        self.out2.clear();
    }

    fn flush_stage2_block(&mut self) {
        if self.buf2.is_empty() {
            return;
        }
        self.out2.clear();
        triangle::block_width(&self.buf2, &mut self.out2, &mut self.stats.tri_stats, self.max_width);
        self.buf2.clear();
        self.stats.stage2_rows += self.out2.len() as u64;
        for &r in &self.out2 {
            if r[0] == 13 {
                self.stats.stage2_ccx += 1;
            }
        }
        self.push_stage3_from_out2();
    }

    fn push_stage2_from_out1(&mut self) {
        let mut off = 0usize;
        let len = self.out1.len();
        while off < len {
            let take = (ROW_A_BLOCK - self.buf2.len()).min(len - off);
            self.buf2.extend_from_slice(&self.out1[off..off + take]);
            off += take;
            if self.buf2.len() == ROW_A_BLOCK {
                self.flush_stage2_block();
            }
        }
        self.out1.clear();
    }

    fn flush_stage1_block(&mut self, final_flush: bool) {
        if self.c1.is_none() {
            assert!(
                !self.buf1.is_empty(),
                "RowAChainSink: finished on empty stream"
            );
            let (c1, c2) = Self::init_cleanups_from_prefix(&self.buf1, self.max_width);
            self.c1 = Some(c1);
            self.c2 = Some(c2);
        }
        let c1 = self.c1.as_mut().unwrap();
        self.out1.clear();
        if !self.buf1.is_empty() {
            c1.block(&self.buf1, &mut self.out1);
            self.buf1.clear();
        }
        if final_flush {
            c1.finish(&mut self.out1);
        }
        self.stats.stage1_rows += self.out1.len() as u64;
        for &r in &self.out1 {
            if r[0] == 13 {
                self.stats.stage1_ccx += 1;
            }
        }
        self.push_stage2_from_out1();
    }

    pub fn push_slice(&mut self, rows: &[Row]) {
        self.stats.in_rows += rows.len() as u64;
        let mut off = 0usize;
        while off < rows.len() {
            let take = (ROW_A_BLOCK - self.buf1.len()).min(rows.len() - off);
            self.buf1.extend_from_slice(&rows[off..off + take]);
            off += take;
            if self.buf1.len() == ROW_A_BLOCK {
                self.flush_stage1_block(false);
            }
        }
    }

    pub fn finish(mut self) -> RowAChainStats {
        self.flush_stage1_block(true);
        self.flush_stage2_block();
        self.flush_stage3_block(true);
        let max_width = self.max_width;
        let mut stats = self.stats;
        if let Some(ref c1) = self.c1 {
            stats.s1_clears = c1.transfer.tx.clears;
            stats.s1_loans = c1.transfer.tx.loans;
        }
        if let Some(ref c2) = self.c2 {
            stats.s3_clears = c2.transfer.tx.clears;
            stats.s3_loans = c2.transfer.tx.loans;
        }
        let mut sink = self.sink;
        stats.almond = self.almond.finish(|chunk| {
            emit_checked_rows(chunk, max_width, &mut stats, &mut sink);
        });
        assert_eq!(
            stats.depth, 0,
            "RowAChainSink: non-zero final condition depth {}",
            stats.depth
        );
        assert!(
            stats.max_q < max_width as u16,
            "RowAChainSink: final max_q={} >= {}",
            stats.max_q,
            max_width
        );
        stats
    }
}
