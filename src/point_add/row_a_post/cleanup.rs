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
pub struct Cleanup {
    pub spin: spin::Spin,
    pub coat: coat::Coat,
    pub algebra: Reduce,
    pub join: join::Join,
    pub transfer: Reduce,
    s: Vec<Row>,
    c: Vec<Row>,
    pub simplified: Vec<Row>,
    pub joined: Vec<Row>,
    pub n: u64,
    pub added: u64,
    pub orig_hmr: u64,
    pub max_width: u16,
    pub max_ops: u64,
}
impl Cleanup {
    pub fn new(declared: &[usize], measured: bool) -> Self {
        Self::new_with_limits(declared, measured, 628, 3_400_000_000)
    }
    pub fn new_with_limits(declared: &[usize], measured: bool, max_width: usize, max_ops: u64) -> Self {
        assert!(max_width == 626 || max_width == 627 || max_width == 628);
        assert_eq!(declared.len(), 512);
        let mut q = [false; 628];
        for &i in declared {
            assert!(i < max_width && !q[i]);
            q[i] = true
        }
        let mut transfer = Reduce::new(declared);
        transfer.mode = 5;
        transfer.tx.cap = if measured { 19800000 } else { 0 };
        Self {
            spin: spin::Spin::new(),
            coat: coat::Coat::new(),
            algebra: Reduce::new(declared),
            join: join::Join {
                limit: if OPS_NO_JOIN_MERGE.load(Ordering::Relaxed) { 0 } else { 5000000 },
                ..Default::default()
            },
            transfer,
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
            assert!(!r.contains(&65532));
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
        self.spin.block(src, &mut self.s);
        self.coat.block(&self.s, &mut self.c);
        self.algebra.block(&self.c, &mut self.simplified);
        self.join.block(&self.simplified, &mut self.joined);
        self.transfer.block(&self.joined, out);
        self.n += out.len() as u64;
        self.added = self.transfer.tx.clears + self.transfer.tx.loans;
    }
    pub fn finish(&mut self, last: &mut Vec<Row>) {
        self.algebra.finish();
        self.transfer.finish();
        if self.added > 0 {
            last.push([4, 65532, 65535, 65535]);
            self.n += 1
        }
        assert!(
            self.n + 96 <= self.max_ops,
            "cleanup finish: n={} + 96 > max_ops={}",
            self.n,
            self.max_ops
        );
        assert!(
            self.orig_hmr + self.added <= 115_000_000,
            "cleanup finish: hmr={} + added={} > 115M",
            self.orig_hmr,
            self.added
        );
    }
}
