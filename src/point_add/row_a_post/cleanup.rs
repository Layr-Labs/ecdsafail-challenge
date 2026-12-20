// 18032b67 physical output -> post-emission rows. Retain a partial block
// across sink calls and bypass the final 96 tail operations. This interface
// expects the declared inputs, a 628-wire source and no use of bit 65532.
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
pub static OPS_NO_JOIN_MERGE: AtomicBool = AtomicBool::new(false);
pub static JOIN_MERGE_LIMIT: AtomicU64 = AtomicU64::new(5_000_000);
use super::{
    coat, join,
    reduce::{Reduce, Row},
    spin,
};
use crate::point_add::post_pass::ladder::clean::Clean;
pub struct Cleanup {
    pub clean: Option<Clean>,
    pub spin: spin::Spin,
    pub coat: coat::Coat,
    pub algebra: Reduce,
    pub join: join::Join,
    pub transfer: Reduce,
    cln: Vec<Row>,
    s: Vec<Row>,
    c: Vec<Row>,
    pub simplified: Vec<Row>,
    pub joined: Vec<Row>,
    pub n: u64,
    pub added: u64,
    pub orig_hmr: u64,
    pub max_width: u16,
    pub max_ops: u64,
    pub scratch_bit: u16,
}
impl Cleanup {
    pub fn new(declared: &[usize], measured: bool) -> Self {
        Self::new_with_limits(declared, measured, 628, 3_400_000_000)
    }
    pub fn new_with_limits(declared: &[usize], measured: bool, max_width: usize, max_ops: u64) -> Self {
        Self::new_with_limits_bit(declared, if measured { u64::MAX } else { 0 }, max_width, max_ops, 65_532)
    }
    pub fn new_with_limits_bit(declared: &[usize], measured_cap: u64, max_width: usize, max_ops: u64, scratch_bit: u16) -> Self {
        Self::new_with_limits_bit_clean(declared, measured_cap, max_width, max_ops, scratch_bit, false)
    }
    pub fn new_with_limits_bit_clean(
        declared: &[usize],
        measured_cap: u64,
        max_width: usize,
        max_ops: u64,
        scratch_bit: u16,
        use_clean: bool,
    ) -> Self {
        assert!(max_width >= 624 && max_width <= 628);
        assert_eq!(declared.len(), 512);
        let mut q = [false; 628];
        for &i in declared {
            assert!(i < max_width && !q[i]);
            q[i] = true
        }
        let mut zeros = [0u64; 10];
        for i in 0..max_width {
            if !q[i] {
                zeros[i / 64] |= 1u64 << (i % 64);
            }
        }
        let mut transfer = Reduce::new_with_mode(declared, 5);
        transfer.tx.bits = scratch_bit;
        transfer.tx.max_width = max_width;
        transfer.tx.zeros = zeros;
        transfer.tx.max_pairs = u64::MAX;
        transfer.tx.cap = measured_cap;
        Self {
            clean: use_clean.then(|| Clean::new_declared(max_width, 8192, declared)),
            spin: spin::Spin::new(),
            coat: coat::Coat::new(),
            algebra: Reduce::new_with_mode(declared, 3),
            join: join::Join {
                limit: if OPS_NO_JOIN_MERGE.load(Ordering::Relaxed) {
                    0
                } else {
                    JOIN_MERGE_LIMIT.load(Ordering::Relaxed)
                },
                ..Default::default()
            },
            transfer,
            scratch_bit,
            cln: vec![],
            s: vec![],
            c: vec![],
            simplified: vec![],
            joined: vec![],
            n: 0,
            added: 0,
            orig_hmr: 0,
            max_width: max_width as u16,
            max_ops,
        }
    }
    /// Run pre-transfer stages (`clean -> spin -> coat -> algebra -> join`) into `joined_out`.
    pub fn block_pre(&mut self, src: &[Row], joined_out: &mut Vec<Row>) {
        assert!(src.len() <= 262144);
        for r in src {
            assert!(!r.contains(&self.scratch_bit));
            self.orig_hmr += u64::from(r[0] == 12);
            let count = match r[0] {
                13 => 3,
                8 | 9 => 2,
                6 | 7 | 12 => 1,
                1..=5 | 15 | 16 | 18 => 0,
                _ => panic!("bad row"),
            };
            for &q in &r[1..1 + count] {
                assert!(q < self.max_width)
            }
        }
        if let Some(cl) = self.clean.as_mut() {
            cl.block(src, &mut self.cln);
            self.spin.block(&self.cln, &mut self.s);
        } else {
            self.spin.block(src, &mut self.s);
        }
        self.coat.block(&self.s, &mut self.c);
        self.algebra.block(&self.c, &mut self.simplified);
        self.join.block(&self.simplified, joined_out);
    }
    pub fn finish_pre(&mut self) {
        if let Some(cl) = self.clean.as_mut() {
            cl.finish(&mut |_| {});
        }
        self.algebra.finish();
    }
    /// Run `transfer` stage on one pre-processed block into `out`.
    pub fn block_transfer(&mut self, joined_in: &[Row], out: &mut Vec<Row>) {
        self.transfer.block(joined_in, out);
        self.n += out.len() as u64;
        self.added = self.transfer.tx.total_hmr();
    }
    pub fn finish_transfer(&mut self, last: &mut Vec<Row>) {
        self.transfer.finish();
        if self.added > 0 {
            last.push([4, self.scratch_bit, 65535, 65535]);
            self.n += 1
        }
        assert!(
            self.n + 96 <= self.max_ops,
            "cleanup finish: n={} + 96 > max_ops={}",
            self.n,
            self.max_ops
        );
    }
    pub fn block(&mut self, src: &[Row], out: &mut Vec<Row>) {
        let mut joined = std::mem::take(&mut self.joined);
        self.block_pre(src, &mut joined);
        self.block_transfer(&joined, out);
        self.joined = joined;
    }
    pub fn finish(&mut self, last: &mut Vec<Row>) {
        self.finish_pre();
        self.finish_transfer(last);
    }
}

/// 2-thread pipelined exact equivalent of `Cleanup` (`pre = clean+spin+coat+algebra+join` || `transfer`).
pub fn run_cleanup_pipelined<F: FnMut(&[Row])>(
    rx_blocks: std::sync::mpsc::Receiver<Vec<Row>>,
    declared: &[usize],
    measured_cap: u64,
    max_width: usize,
    max_ops: u64,
    scratch_bit: u16,
    use_clean: bool,
    mut sink: F,
) -> (u64, u64, [u64; 6]) {
    use std::sync::mpsc;
    let mut cl_pre = Box::new(Cleanup::new_with_limits_bit_clean(declared, 0, max_width, max_ops, scratch_bit, use_clean));
    cl_pre.transfer = Reduce::new_empty();
    let mut cl_tx = Box::new(Cleanup::new_with_limits_bit_clean(declared, measured_cap, max_width, max_ops, scratch_bit, false));
    cl_tx.algebra = Reduce::new_empty();
    let (tx_mid, rx_mid) = mpsc::sync_channel::<Vec<Row>>(16);
    std::thread::scope(|sc| {
        let h_pre = std::thread::Builder::new()
            .name(format!("cln-pre-{scratch_bit}"))
            .stack_size(16 << 20)
            .spawn_scoped(sc, move || {
                let mut joined = Vec::with_capacity(262_144);
                while let Ok(blk) = rx_blocks.recv() {
                    if blk.is_empty() { continue; }
                    cl_pre.block_pre(&blk, &mut joined);
                    if !joined.is_empty() {
                        tx_mid.send(std::mem::replace(&mut joined, Vec::with_capacity(262_144))).expect("tx_mid");
                    }
                }
                cl_pre.finish_pre();
                drop(tx_mid);
            })
            .expect("spawn cln-pre");

        let mut out = Vec::with_capacity(262_144);
        let mut out_rows = 0u64;
        let mut out_ccx = 0u64;
        while let Ok(joined) = rx_mid.recv() {
            cl_tx.block_transfer(&joined, &mut out);
            out_rows += out.len() as u64;
            for &r in &out { if r[0] == 13 { out_ccx += 1; } }
            if !out.is_empty() { sink(&out); }
        }
        out.clear();
        cl_tx.finish_transfer(&mut out);
        if !out.is_empty() {
            out_rows += out.len() as u64;
            for &r in &out { if r[0] == 13 { out_ccx += 1; } }
            sink(&out);
        }
        h_pre.join().expect("cln-pre");
        let tx = &cl_tx.transfer.tx;
        (out_rows, out_ccx, [tx.clears, tx.loans, tx.comp_clears, tx.live_clears, tx.swap_clears, tx.comp_swap_clears])
    })
}
