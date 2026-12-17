// 18032b67 physical output -> post-emission rows. Retain a partial block
// across sink calls and bypass the final 96 tail operations. This interface
// expects the declared inputs, a 628-wire source and no use of bit 65532.
use std::sync::atomic::{AtomicBool, Ordering};
pub static OPS_NO_JOIN_MERGE: AtomicBool = AtomicBool::new(false);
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
        assert!(max_width >= 623 && max_width <= 628);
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
        let mut transfer = Reduce::new(declared);
        transfer.mode = 5;
        transfer.tx.bits = scratch_bit;
        transfer.tx.max_width = max_width;
        transfer.tx.zeros = zeros;
        transfer.tx.max_pairs = u64::MAX;
        transfer.tx.cap = measured_cap;
        Self {
            clean: use_clean.then(|| Clean::new_declared(max_width, 8192, declared)),
            spin: spin::Spin::new(),
            coat: coat::Coat::new(),
            algebra: Reduce::new(declared),
            join: join::Join {
                limit: if OPS_NO_JOIN_MERGE.load(Ordering::Relaxed) { 0 } else { 5000000 },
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
    pub fn block(&mut self, src: &[Row], out: &mut Vec<Row>) {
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
        self.join.block(&self.simplified, &mut self.joined);
        self.transfer.block(&self.joined, out);
        self.n += out.len() as u64;
        self.added = self.transfer.tx.clears + self.transfer.tx.loans;
    }
    pub fn finish(&mut self, last: &mut Vec<Row>) {
        if let Some(cl) = self.clean.as_mut() {
            cl.finish(&mut |_| {});
        }
        self.algebra.finish();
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
}
