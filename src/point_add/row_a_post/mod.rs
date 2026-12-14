//! Exact 0-Hmr post-emission chain (`Cleanup(false) -> triangle::block -> Cleanup(false)`),
//! reblocked on `262,144` (`1 << 18`) body rows between stages, strictly bypassing the single
//! `96`-row tail appended once after `finish()`.

#![allow(dead_code, unused_mut)]

mod coat;
mod join;
#[path = "extendpass.rs"]
mod reduce;
mod spin;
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
}

pub struct RowAChainSink<F: FnMut(&[Row])> {
    max_width: usize,
    c1: Option<cleanup::Cleanup>,
    c2: Option<cleanup::Cleanup>,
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
            max_width == 626 || max_width == 627 || max_width == 628,
            "RowAChainSink expects max_width in {{626, 627, 628}}, got {}",
            max_width
        );
        Self {
            max_width,
            c1: None,
            c2: None,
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
        let max_ops = if max_width == 626 {
            4_200_000_000
        } else if max_width == 627 {
            3_900_000_000
        } else {
            3_400_000_000
        };
        (
            cleanup::Cleanup::new_with_limits(&q, false, max_width, max_ops),
            cleanup::Cleanup::new_with_limits(&q, false, max_width, max_ops),
        )
    }

    fn emit_stage3_out(&mut self) {
        if self.out3.is_empty() {
            return;
        }
        for &r in &self.out3 {
            self.stats.out_rows += 1;
            if r[0] == 13 {
                self.stats.out_ccx += 1;
            } else if r[0] == 12 {
                self.stats.out_hmr += 1;
            } else if r[0] == 15 {
                self.stats.depth += 1;
            } else if r[0] == 16 {
                self.stats.depth -= 1;
                assert!(
                    self.stats.depth >= 0,
                    "RowAChainSink: condition depth dipped below 0"
                );
            }
            if let Some(q) = cuts::row_max_qubit(r) {
                assert!(
                    (q as usize) < self.max_width,
                    "RowAChainSink: emitted qubit {} >= max_width {} (row={:?})",
                    q,
                    self.max_width,
                    r
                );
                if q > self.stats.max_q {
                    self.stats.max_q = q;
                }
            }
            if let Some(b) = post_pass::row_max_bit(r) {
                assert!(
                    b <= 65534,
                    "RowAChainSink: emitted classical bit {} > 65534 (row={:?})",
                    b,
                    r
                );
                if b > self.stats.max_bit {
                    self.stats.max_bit = b;
                }
            }
        }
        (self.sink)(&self.out3);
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
        assert_eq!(
            self.stats.depth, 0,
            "RowAChainSink: non-zero final condition depth {}",
            self.stats.depth
        );
        assert!(
            self.stats.max_q < self.max_width as u16,
            "RowAChainSink: final max_q={} >= {}",
            self.stats.max_q,
            self.max_width
        );
        self.stats
    }
}
