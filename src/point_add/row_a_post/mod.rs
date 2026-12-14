//! Exact 0-Hmr post-emission chain (`Cleanup(false) -> triangle::block -> Cleanup(false)`),
//! reblocked on `262,144` (`1 << 18`) body rows between stages, strictly bypassing the single
//! `96`-row tail appended once after `finish()`.

#![allow(dead_code, unused_mut)]

mod coat;
mod join;
#[path = "extendpass.rs"]
mod reduce;
mod spin;
pub mod almond_post;
pub mod cleanup;
pub mod triangle;

use super::{cuts, post_pass, Row};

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
    pub max_q: u16,
    pub max_bit: u16,
    pub depth: i64,
    pub tri_stats: [triangle::Stat; 2],
    pub almond: almond_post::Stats,
}

fn emit_checked_rows<F: FnMut(&[Row])>(
    rows: &[Row],
    max_width: usize,
    stats: &mut RowAChainStats,
    sink: &mut F,
) {
    if rows.is_empty() {
        return;
    }
    for &r in rows {
        stats.out_rows += 1;
        if r[0] == 13 {
            stats.out_ccx += 1;
        } else if r[0] == 12 {
            stats.out_hmr += 1;
        } else if r[0] == 15 {
            stats.depth += 1;
        } else if r[0] == 16 {
            stats.depth -= 1;
            assert!(
                stats.depth >= 0,
                "RowAChainSink: condition depth dipped below 0"
            );
        }
        if let Some(q) = cuts::row_max_qubit(r) {
            assert!(
                (q as usize) < max_width,
                "RowAChainSink: emitted qubit {} >= max_width {} (row={:?})",
                q,
                max_width,
                r
            );
            if q > stats.max_q {
                stats.max_q = q;
            }
        }
        if let Some(b) = post_pass::row_max_bit(r) {
            assert!(
                b <= 65534,
                "RowAChainSink: emitted classical bit {} > 65534 (row={:?})",
                b,
                r
            );
            if b > stats.max_bit {
                stats.max_bit = b;
            }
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

impl<F: FnMut(&[Row])> RowAChainSink<F> {
    pub fn new(max_width: usize, sink: F) -> Self {
        assert!(
            max_width == 627 || max_width == 628,
            "RowAChainSink expects max_width in {{627, 628}}, got {}",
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
        let max_ops = if max_width <= 627 { 3_998_000_000 } else { 3_400_000_000 };
        let measured = max_width <= 627;
        (
            cleanup::Cleanup::new_with_limits(&q, measured, max_width, max_ops, 62_552),
            cleanup::Cleanup::new_with_limits(&q, measured, max_width, max_ops, 65_532),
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
