use std::cell::RefCell;
use std::collections::HashMap;
use std::hash::{BuildHasherDefault, Hasher};
use std::rc::Rc;

use crate::circuit::{Op, OperationType, NO_BIT};

pub mod hold;
pub mod holdx;
pub mod mbu;
pub mod peep;

#[derive(Default)]
pub struct FxHasher {
    hash: u64,
}

impl Hasher for FxHasher {
    #[inline]
    fn write(&mut self, bytes: &[u8]) {
        const K: u64 = 0x517cc1b727220a95;
        let mut h = self.hash;
        for &b in bytes {
            h = (h.rotate_left(5) ^ (b as u64)).wrapping_mul(K);
        }
        self.hash = h;
    }
    #[inline]
    fn write_u32(&mut self, i: u32) {
        self.hash = (self.hash.rotate_left(5) ^ (i as u64)).wrapping_mul(0x517cc1b727220a95);
    }
    #[inline]
    fn write_u64(&mut self, i: u64) {
        self.hash = (self.hash.rotate_left(5) ^ i).wrapping_mul(0x517cc1b727220a95);
    }
    #[inline]
    fn write_u128(&mut self, i: u128) {
        self.write_u64(i as u64);
        self.write_u64((i >> 64) as u64);
    }
    #[inline]
    fn write_usize(&mut self, i: usize) {
        self.write_u64(i as u64);
    }
    #[inline]
    fn finish(&self) -> u64 {
        self.hash
    }
}

pub type FxMap<K, V> = HashMap<K, V, BuildHasherDefault<FxHasher>>;
pub type Pool = Rc<RefCell<Vec<Vec<Op>>>>;

pub const CHUNK_CAP: usize = 1 << 18;

pub struct Chunks {
    pub v: Vec<Vec<Op>>,
    pub n: u64,
}

impl Chunks {
    pub fn from_vec(mut ops: Vec<Op>) -> Self {
        let n = ops.len() as u64;
        if ops.is_empty() {
            return Self { v: Vec::new(), n: 0 };
        }
        let mut v = Vec::new();
        while ops.len() > CHUNK_CAP {
            let tail = ops.split_off(ops.len() - CHUNK_CAP);
            v.push(tail);
        }
        if !ops.is_empty() {
            v.push(ops);
        }
        v.reverse();
        Self { v, n }
    }

    pub fn iter(&self) -> impl Iterator<Item = Op> + '_ {
        self.v.iter().flat_map(|c| c.iter().copied())
    }

    pub fn into_vec(self, extra_cap: usize) -> Vec<Op> {
        let mut out = Vec::with_capacity(self.n as usize + extra_cap);
        for c in self.v {
            out.extend_from_slice(&c);
        }
        out
    }
}

pub struct ChunkOut {
    pool: Pool,
    v: Vec<Vec<Op>>,
    cur: Vec<Op>,
    n: u64,
}

impl ChunkOut {
    pub fn new(pool: Pool) -> Self {
        let cur = pool
            .borrow_mut()
            .pop()
            .map(|mut c| {
                c.clear();
                c
            })
            .unwrap_or_else(|| Vec::with_capacity(CHUNK_CAP));
        Self {
            pool,
            v: Vec::new(),
            cur,
            n: 0,
        }
    }

    #[inline]
    pub fn push(&mut self, op: Op) {
        if self.cur.len() >= CHUNK_CAP {
            let next = self
                .pool
                .borrow_mut()
                .pop()
                .map(|mut c| {
                    c.clear();
                    c
                })
                .unwrap_or_else(|| Vec::with_capacity(CHUNK_CAP));
            let full = std::mem::replace(&mut self.cur, next);
            self.v.push(full);
        }
        self.cur.push(op);
        self.n += 1;
    }

    pub fn extend_from_slice(&mut self, slice: &[Op]) {
        for &op in slice {
            self.push(op);
        }
    }

    pub fn finish(mut self) -> Chunks {
        if !self.cur.is_empty() {
            self.v.push(self.cur);
        } else {
            self.pool.borrow_mut().push(self.cur);
        }
        Chunks {
            v: self.v,
            n: self.n,
        }
    }
}

pub struct Drain {
    v: std::collections::VecDeque<Vec<Op>>,
    pool: Pool,
    cur: Vec<Op>,
    idx: usize,
}

impl Drain {
    pub fn new(chunks: Chunks, pool: Pool) -> Self {
        let mut v: std::collections::VecDeque<Vec<Op>> = chunks.v.into();
        let cur = v.pop_front().unwrap_or_default();
        Self {
            v,
            pool,
            cur,
            idx: 0,
        }
    }
}

impl Iterator for Drain {
    type Item = Op;
    #[inline]
    fn next(&mut self) -> Option<Op> {
        loop {
            if self.idx < self.cur.len() {
                let op = self.cur[self.idx];
                self.idx += 1;
                return Some(op);
            }
            if let Some(next_chunk) = self.v.pop_front() {
                let mut old = std::mem::replace(&mut self.cur, next_chunk);
                old.clear();
                self.pool.borrow_mut().push(old);
                self.idx = 0;
            } else {
                return None;
            }
        }
    }
}

impl Drop for Drain {
    fn drop(&mut self) {
        let mut p = self.pool.borrow_mut();
        if self.cur.capacity() > 0 {
            self.cur.clear();
            p.push(std::mem::take(&mut self.cur));
        }
        while let Some(mut c) = self.v.pop_front() {
            c.clear();
            p.push(c);
        }
    }
}

#[inline]
pub fn is_tail(a: &Op, b: &Op, nonce: usize) -> bool {
    a.kind == OperationType::X
        && b.kind == OperationType::X
        && a.c_condition == NO_BIT
        && b.c_condition == NO_BIT
        && a.q_target.0 as usize == nonce
        && b.q_target.0 as usize == nonce
}

#[derive(Clone, Copy, Debug)]
pub struct HoldCfg {
    pub horizon: u32,
    pub inplace: bool,
    pub tz: bool,
    pub tz_fast: bool,
    pub tz_thread: bool,
    pub mat: bool,
    pub hold_cond: bool,
    pub xcond: bool,
}

impl Default for HoldCfg {
    fn default() -> Self {
        Self {
            horizon: 1 << 26,
            inplace: true,
            tz: true,
            tz_fast: false,
            tz_thread: false,
            mat: true,
            hold_cond: true,
            xcond: true,
        }
    }
}

pub mod tzmodel {
    use crate::circuit::Op;
    pub struct FastModel(super::super::truth_simplify::TModel);
    impl FastModel {
        pub fn new(ops: &[Op]) -> Self {
            Self(super::super::truth_simplify::TModel::new(ops))
        }
        #[inline]
        pub fn step(&mut self, op: &Op) {
            self.0.step(op);
        }
        #[inline]
        pub fn is_zero(&self, q: usize) -> bool {
            self.0.is_zero(q)
        }
    }
}

pub mod counts {
    use crate::circuit::{Op, OperationType, NO_BIT};

    #[derive(Clone, Debug, Default)]
    pub struct Lite {
        pub ops: u64,
        pub native: u64,
        pub ccx: u64,
        pub ccz: u64,
        pub depth: u32,
        pub exp_t: f64,
    }

    impl Lite {
        #[inline]
        pub fn add(&mut self, op: &Op) {
            self.ops += 1;
            match op.kind {
                OperationType::PushCondition => {
                    self.depth += 1;
                }
                OperationType::PopCondition => {
                    self.depth = self.depth.saturating_sub(1);
                }
                OperationType::CCX => {
                    self.native += 1;
                    self.ccx += 1;
                    let d = self.depth + if op.c_condition != NO_BIT { 1 } else { 0 };
                    self.exp_t += 0.5f64.powi(d as i32);
                }
                OperationType::CCZ => {
                    self.native += 1;
                    self.ccz += 1;
                    let d = self.depth + if op.c_condition != NO_BIT { 1 } else { 0 };
                    self.exp_t += 0.5f64.powi(d as i32);
                }
                _ => {}
            }
        }

        #[inline]
        pub fn expected(&self) -> f64 {
            self.exp_t
        }
    }
}
