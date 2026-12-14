//! Almond post-pass:
//! - `AlmondPost`: Stage A (canonicalize + post-`Hmr` `|0>` dead-op filter) followed by Stage B
//!   (scoped cascading cancellations and `P02`/`P15a`/`P57` sandwiches on 8-byte `Row`s).
//! - `OpFoldSink`: scoped cascading fold (`P15b` 3-wire `CZ -> CCZ` + `CCZ` cancellation/cleanup)
//!   emitting native `OperationType::CCZ` `Op`s directly into `OpsWriter` or a simulator.

use crate::circuit::{BitId, Op, OperationType, QubitId, NO_BIT};
use crate::point_add::{row_to_op, Row, NONE};

const NQ: usize = 1024;
const NIL: u32 = u32::MAX;
const OUT_CHUNK: usize = 8192;
const DEFAULT_CAP: usize = 1 << 18;
const DEFAULT_KK: usize = 12;
const MAX_SCAN: u32 = 256;
const MAX_PRED_SCAN: usize = 512;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Rec {
    pub kind: u16,
    pub a: u16,
    pub b: u16,
    pub c: u16,
    pub cond: u16,
}

impl Rec {
    #[inline]
    pub fn x(q: u16, cond: u16) -> Self {
        Self { kind: 6, a: q, b: NONE, c: NONE, cond }
    }
    #[inline]
    pub fn z(q: u16, cond: u16) -> Self {
        Self { kind: 7, a: q, b: NONE, c: NONE, cond }
    }
    #[inline]
    pub fn cx(ctrl: u16, targ: u16, cond: u16) -> Self {
        Self { kind: 8, a: ctrl, b: targ, c: NONE, cond }
    }
    #[inline]
    pub fn cz(p: u16, q: u16, cond: u16) -> Self {
        if p == q {
            Self::z(p, cond)
        } else {
            Self { kind: 9, a: p.min(q), b: p.max(q), c: NONE, cond }
        }
    }
    #[inline]
    pub fn ccx(p: u16, q: u16, targ: u16) -> Self {
        if p == q {
            Self::cx(p, targ, NONE)
        } else {
            Self { kind: 13, a: p.min(q), b: p.max(q), c: targ, cond: NONE }
        }
    }
    #[inline]
    pub fn ccz(p: u16, q: u16, r: u16, cond: u16) -> Self {
        let mut t = [p, q, r];
        t.sort_unstable();
        if t[0] == t[1] && t[1] == t[2] {
            Self::z(t[0], cond)
        } else if t[0] == t[1] {
            Self::cz(t[0], t[2], cond)
        } else if t[1] == t[2] {
            Self::cz(t[0], t[1], cond)
        } else {
            Self { kind: 14, a: t[0], b: t[1], c: t[2], cond }
        }
    }

    #[inline]
    pub fn from_row(r: Row) -> Self {
        match r[0] {
            6 => Self::x(r[1], r[2]),
            7 => Self::z(r[1], r[2]),
            8 => Self::cx(r[1], r[2], r[3]),
            9 => Self::cz(r[1], r[2], r[3]),
            13 => Self::ccx(r[1], r[2], r[3]),
            1 | 2 | 18 | 3 | 4 | 5 | 12 | 15 | 16 => Self {
                kind: r[0],
                a: r[1],
                b: r[2],
                c: r[3],
                cond: NONE,
            },
            k => panic!("almond_post: unsupported row kind {}", k),
        }
    }

    #[inline]
    pub fn to_row(self) -> Row {
        match self.kind {
            6 | 7 => [self.kind, self.a, self.cond, NONE],
            8 | 9 => [self.kind, self.a, self.b, self.cond],
            13 => [13, self.a, self.b, self.c],
            1 | 2 | 18 | 3 | 4 | 5 | 12 | 15 | 16 => [self.kind, self.a, self.b, self.c],
            k => panic!("almond_post: kind {} cannot convert to Row", k),
        }
    }

    #[inline]
    pub fn to_op(self) -> Op {
        if self.kind == 14 {
            let mut op = Op::empty();
            op.kind = OperationType::CCZ;
            op.q_control2 = QubitId(self.a as u64);
            op.q_control1 = QubitId(self.b as u64);
            op.q_target = QubitId(self.c as u64);
            op.c_condition = if self.cond == NONE { NO_BIT } else { BitId(self.cond as u64) };
            op
        } else {
            row_to_op(self.to_row())
        }
    }
}

#[derive(Default, Clone, Debug)]
pub struct Stats {
    pub in_ops: u64,
    pub out_ops: u64,
    pub stage_a_killed: u64,
    pub cancels: u64,
    pub sandwiches: u64,
    pub p02_saved_ccx: u64,
    pub p15a_saved_ccx: u64,
    pub p15b_ccz: u64,
    pub p57_saved_ccx: u64,
    pub out_ccx: u64,
    pub out_ccz: u64,
    pub out_hmr: u64,
    pub max_q: u16,
    pub max_bit: u16,
    pub depth: i64,
}

#[inline]
fn roles(r: &Rec, out: &mut [(u16, u8); 3]) -> usize {
    match r.kind {
        6 => { out[0] = (r.a, 1); 1 }
        7 => { out[0] = (r.a, 0); 1 }
        8 => { out[0] = (r.b, 1); out[1] = (r.a, 0); 2 }
        9 => { out[0] = (r.a, 0); out[1] = (r.b, 0); 2 }
        12 => { out[0] = (r.a, 2); 1 }
        2 => { out[0] = (r.b, 2); 1 }
        13 => { out[0] = (r.c, 1); out[1] = (r.a, 0); out[2] = (r.b, 0); 3 }
        14 => { out[0] = (r.a, 0); out[1] = (r.b, 0); out[2] = (r.c, 0); 3 }
        _ => 0,
    }
}

#[inline]
fn comm(r1: u8, r2: u8) -> bool {
    r1 == r2 && r1 < 2
}

#[inline]
fn conj(u: &Rec, w: &Rec, allow_ccz: bool) -> Option<Rec> {
    if u.cond != NONE {
        return None;
    }
    match u.kind {
        6 => {
            let a = u.a;
            match w.kind {
                8 if w.a == a && w.b != a => Some(Rec::x(w.b, w.cond)),
                9 => {
                    let y = if w.a == a { w.b } else if w.b == a { w.a } else { return None };
                    if y == a { None } else { Some(Rec::z(y, w.cond)) }
                }
                13 if w.cond == NONE => {
                    if w.a == a && w.b != a && w.c != a {
                        Some(Rec::cx(w.b, w.c, NONE))
                    } else if w.b == a && w.a != a && w.c != a {
                        Some(Rec::cx(w.a, w.c, NONE))
                    } else {
                        None
                    }
                }
                14 if allow_ccz => {
                    if w.a == a {
                        Some(Rec::cz(w.b, w.c, w.cond))
                    } else if w.b == a {
                        Some(Rec::cz(w.a, w.c, w.cond))
                    } else if w.c == a {
                        Some(Rec::cz(w.a, w.b, w.cond))
                    } else {
                        None
                    }
                }
                _ => None,
            }
        }
        8 if u.a != u.b => {
            let (a, b) = (u.a, u.b);
            match w.kind {
                6 if w.a == a => Some(Rec::x(b, w.cond)),
                7 if w.a == b => Some(Rec::z(a, w.cond)),
                8 => {
                    if w.a == b && w.b != a && w.b != b {
                        Some(Rec::cx(a, w.b, w.cond))
                    } else if w.b == a && w.a != a && w.a != b {
                        Some(Rec::cx(w.a, b, w.cond))
                    } else {
                        None
                    }
                }
                9 => {
                    let o = if w.a == b { w.b } else if w.b == b { w.a } else { return None };
                    if o == a {
                        Some(Rec::z(a, w.cond))
                    } else {
                        Some(Rec::cz(a, o, w.cond))
                    }
                }
                _ => None,
            }
        }
        13 if u.a != u.b && u.a != u.c && u.b != u.c => {
            let (a, b, t) = (u.a, u.b, u.c);
            match w.kind {
                6 => {
                    if w.a == a {
                        Some(Rec::cx(b, t, w.cond))
                    } else if w.a == b {
                        Some(Rec::cx(a, t, w.cond))
                    } else {
                        None
                    }
                }
                7 if w.a == t => Some(Rec::cz(a, b, w.cond)),
                8 => {
                    if w.a == t && w.cond == NONE && w.b != a && w.b != b && w.b != t {
                        Some(Rec::ccx(a, b, w.b))
                    } else if w.b == a {
                        if w.a == b {
                            Some(Rec::cx(b, t, w.cond))
                        } else if w.cond == NONE && w.a != a && w.a != t {
                            Some(Rec::ccx(w.a, b, t))
                        } else {
                            None
                        }
                    } else if w.b == b {
                        if w.a == a {
                            Some(Rec::cx(a, t, w.cond))
                        } else if w.cond == NONE && w.a != b && w.a != t {
                            Some(Rec::ccx(w.a, a, t))
                        } else {
                            None
                        }
                    } else {
                        None
                    }
                }
                9 => {
                    let o = if w.a == t { w.b } else if w.b == t { w.a } else { return None };
                    if o == a || o == b {
                        Some(Rec::cz(a, b, w.cond))
                    } else if allow_ccz {
                        Some(Rec::ccz(a, b, o, w.cond))
                    } else {
                        None
                    }
                }
                _ => None,
            }
        }
        _ => None,
    }
}

#[inline]
pub fn canonicalize_row(r: Row) -> Row {
    Rec::from_row(r).to_row()
}

struct CascadeEngine {
    cap: usize,
    kk: usize,
    allow_ccz: bool,
    rec: Vec<Rec>,
    lab: Vec<u64>,
    frm: Vec<u32>,
    flg: Vec<u8>,
    gn: Vec<u32>,
    gp: Vec<u32>,
    qi: Vec<[u16; 3]>,
    rl: Vec<[u8; 3]>,
    nq: Vec<u8>,
    qn: Vec<[u32; 3]>,
    qp: Vec<[u32; 3]>,
    gh: u32,
    gt: u32,
    qh: Vec<u32>,
    qt: Vec<u32>,
    free: Vec<u32>,
    lastw: Vec<u64>,
    stack: Vec<(u32, u16)>,
    nextf: u32,
    seq: u64,
    work: Vec<u32>,
    live: usize,
    pub stats: Stats,
}

const ALIVE: u8 = 1;
const INQ: u8 = 2;

impl CascadeEngine {
    fn new(cap: usize, kk: usize, allow_ccz: bool) -> Self {
        Self {
            cap,
            kk,
            allow_ccz,
            rec: vec![Rec::x(0, NONE); cap],
            lab: vec![0; cap],
            frm: vec![0; cap],
            flg: vec![0; cap],
            gn: vec![NIL; cap],
            gp: vec![NIL; cap],
            qi: vec![[NONE; 3]; cap],
            rl: vec![[0; 3]; cap],
            nq: vec![0; cap],
            qn: vec![[NIL; 3]; cap],
            qp: vec![[NIL; 3]; cap],
            gh: NIL,
            gt: NIL,
            qh: vec![NIL; NQ],
            qt: vec![NIL; NQ],
            free: (0..cap as u32).rev().collect(),
            lastw: vec![0; 65_536],
            stack: vec![(0, NONE)],
            nextf: 1,
            seq: 1,
            work: Vec::with_capacity(256),
            live: 0,
            stats: Stats::default(),
        }
    }

    #[inline]
    fn slot_of(&self, r: u32, q: u16) -> usize {
        let a = &self.qi[r as usize];
        if a[0] == q { 0 } else if a[1] == q { 1 } else { 2 }
    }

    fn set_rec(&mut self, s: u32, r: Rec) {
        let i = s as usize;
        self.rec[i] = r;
        let mut rg = [(0u16, 0u8); 3];
        let n = roles(&r, &mut rg);
        self.nq[i] = n as u8;
        self.qi[i] = [NONE; 3];
        for j in 0..n {
            self.qi[i][j] = rg[j].0;
            self.rl[i][j] = rg[j].1;
        }
    }

    fn link_tail(&mut self, s: u32) {
        let i = s as usize;
        for j in 0..self.nq[i] as usize {
            let q = self.qi[i][j];
            let p = self.qt[q as usize];
            self.qp[i][j] = p;
            self.qn[i][j] = NIL;
            if p != NIL {
                let sp = self.slot_of(p, q);
                self.qn[p as usize][sp] = s;
            } else {
                self.qh[q as usize] = s;
            }
            self.qt[q as usize] = s;
        }
    }

    fn unlink(&mut self, s: u32) {
        let i = s as usize;
        for j in 0..self.nq[i] as usize {
            let q = self.qi[i][j];
            let p = self.qp[i][j];
            let n = self.qn[i][j];
            if p != NIL {
                let sp = self.slot_of(p, q);
                self.qn[p as usize][sp] = n;
            } else {
                self.qh[q as usize] = n;
            }
            if n != NIL {
                let sn = self.slot_of(n, q);
                self.qp[n as usize][sn] = p;
            } else {
                self.qt[q as usize] = p;
            }
        }
        let (p, n) = (self.gp[i], self.gn[i]);
        if p != NIL {
            self.gn[p as usize] = n;
        } else {
            self.gh = n;
        }
        if n != NIL {
            self.gp[n as usize] = p;
        } else {
            self.gt = p;
        }
        self.flg[i] = 0;
        self.free.push(s);
        self.live -= 1;
    }

    #[inline]
    fn enq(&mut self, s: u32) {
        if self.flg[s as usize] & INQ == 0 {
            self.flg[s as usize] |= INQ;
            self.work.push(s);
        }
    }

    fn wake(&mut self, r: u32) {
        let i = r as usize;
        for j in 0..self.nq[i] as usize {
            let q = self.qi[i][j];
            let mut n = self.qn[i][j];
            let mut cnt = 0usize;
            let mut r0 = 255u8;
            while n != NIL && cnt < self.kk {
                let s = self.slot_of(n, q);
                let role = self.rl[n as usize][s];
                if r0 == 255 {
                    r0 = role;
                }
                self.enq(n);
                cnt += 1;
                if role != r0 {
                    break;
                }
                n = self.qn[n as usize][s];
            }
        }
    }

    #[inline]
    fn record_out_stats(&mut self, r: &Rec) {
        self.stats.out_ops += 1;
        match r.kind {
            13 => self.stats.out_ccx += 1,
            14 => self.stats.out_ccz += 1,
            12 => self.stats.out_hmr += 1,
            15 => self.stats.depth += 1,
            16 => {
                self.stats.depth -= 1;
                assert!(self.stats.depth >= 0, "almond_post: condition depth < 0");
            }
            _ => {}
        }
        match r.kind {
            6 | 7 | 12 => self.stats.max_q = self.stats.max_q.max(r.a),
            8 | 9 | 2 => self.stats.max_q = self.stats.max_q.max(r.a.max(r.b)),
            13 | 14 => self.stats.max_q = self.stats.max_q.max(r.a.max(r.b).max(r.c)),
            _ => {}
        }
        if r.cond != NONE {
            self.stats.max_bit = self.stats.max_bit.max(r.cond);
        }
        match r.kind {
            3 | 4 | 5 | 15 => self.stats.max_bit = self.stats.max_bit.max(r.a),
            12 | 18 if r.b != NONE => self.stats.max_bit = self.stats.max_bit.max(r.b),
            _ => {}
        }
    }

    fn flush<F: FnMut(Rec)>(&mut self, n: usize, out: &mut F) {
        for _ in 0..n {
            let r = self.gh;
            if r == NIL {
                break;
            }
            let i = r as usize;
            for j in 0..self.nq[i] as usize {
                let q = self.qi[i][j];
                let nn = self.qn[i][j];
                self.qh[q as usize] = nn;
                if nn != NIL {
                    let sn = self.slot_of(nn, q);
                    self.qp[nn as usize][sn] = NIL;
                } else {
                    self.qt[q as usize] = NIL;
                }
            }
            let ng = self.gn[i];
            self.gh = ng;
            if ng != NIL {
                self.gp[ng as usize] = NIL;
            } else {
                self.gt = NIL;
            }
            let rec = self.rec[i];
            self.flg[i] = 0;
            self.free.push(r);
            self.live -= 1;
            self.record_out_stats(&rec);
            out(rec);
        }
    }

    fn finish<F: FnMut(Rec)>(&mut self, out: &mut F) {
        self.work.clear();
        let n = self.live;
        self.flush(n + 1, out);
    }

    fn refresh_stack_on_write(&mut self, bit: u16) {
        if bit == NONE {
            return;
        }
        if let Some(pos) = self.stack.iter().position(|&(_, b)| b == bit) {
            for k in pos..self.stack.len() {
                self.stack[k].0 = self.nextf;
                self.nextf += 1;
            }
        }
    }

    fn push<F: FnMut(Rec)>(&mut self, r: Rec, out: &mut F) {
        if self.free.len() < 64 {
            let n = self.cap / 16;
            self.flush(n, out);
        }
        let s = self.free.pop().unwrap();
        let i = s as usize;
        self.stats.in_ops += 1;
        self.set_rec(s, r);
        self.lab[i] = self.seq << 20;
        self.seq += 1;
        self.flg[i] = ALIVE;
        self.live += 1;
        self.gp[i] = self.gt;
        self.gn[i] = NIL;
        if self.gt != NIL {
            self.gn[self.gt as usize] = s;
        } else {
            self.gh = s;
        }
        self.gt = s;
        match r.kind {
            15 => {
                self.frm[i] = self.stack.last().unwrap().0;
                self.stack.push((self.nextf, r.a));
                self.nextf += 1;
            }
            16 => {
                if self.stack.len() > 1 {
                    self.stack.pop();
                } else {
                    self.stack[0] = (self.nextf, NONE);
                    self.nextf += 1;
                }
                self.frm[i] = self.stack.last().unwrap().0;
            }
            3 | 4 | 5 => {
                self.lastw[r.a as usize] = self.lab[i];
                self.refresh_stack_on_write(r.a);
                self.frm[i] = self.stack.last().unwrap().0;
            }
            12 => {
                if r.b != NONE {
                    self.lastw[r.b as usize] = self.lab[i];
                    self.refresh_stack_on_write(r.b);
                }
                self.frm[i] = self.stack.last().unwrap().0;
            }
            _ => {
                self.frm[i] = self.stack.last().unwrap().0;
            }
        }
        self.link_tail(s);
        if matches!(r.kind, 6 | 7 | 8 | 9 | 13 | 14) {
            self.enq(s);
            while let Some(x) = self.work.pop() {
                self.flg[x as usize] &= !INQ;
                if self.flg[x as usize] & ALIVE != 0 {
                    self.process(x);
                }
            }
        }
    }

    fn plan_insert(&self, w: u32, x: &Rec, skip1: u32, skip2: u32) -> Option<(u64, [(u16, u8); 3], [u32; 3], usize)> {
        let wi = w as usize;
        let nxt = self.gn[wi];
        let lw = self.lab[wi];
        let hi_l = if nxt != NIL { self.lab[nxt as usize] } else { self.seq << 20 };
        let mid = lw + (hi_l - lw) / 2;
        if mid <= lw || mid >= hi_l {
            return None;
        }
        let mut xr = [(0u16, 0u8); 3];
        let nx = roles(x, &mut xr);
        let mut preds = [NIL; 3];
        for j in 0..nx {
            let q = xr[j].0;
            let mut n = self.qt[q as usize];
            let mut st = 0usize;
            while n != NIL && (self.lab[n as usize] > mid || n == skip1 || n == skip2) {
                st += 1;
                if st > MAX_PRED_SCAN {
                    return None;
                }
                let s = self.slot_of(n, q);
                n = self.qp[n as usize][s];
            }
            preds[j] = n;
        }
        Some((mid, xr, preds, nx))
    }

    fn insert_after(&mut self, w: u32, x: Rec, mid: u64, xr: &[(u16, u8); 3], preds: &[u32; 3], nx: usize) -> u32 {
        let wi = w as usize;
        let s = self.free.pop().unwrap();
        let si = s as usize;
        self.set_rec(s, x);
        self.lab[si] = mid;
        self.frm[si] = self.frm[wi];
        self.flg[si] = ALIVE;
        self.live += 1;
        self.gp[si] = w;
        self.gn[si] = self.gn[wi];
        if self.gn[wi] != NIL {
            self.gp[self.gn[wi] as usize] = s;
        } else {
            self.gt = s;
        }
        self.gn[wi] = s;
        for j in 0..nx {
            let q = xr[j].0;
            let pr = preds[j];
            let nn = if pr != NIL {
                let sp = self.slot_of(pr, q);
                self.qn[pr as usize][sp]
            } else {
                self.qh[q as usize]
            };
            self.qp[si][j] = pr;
            self.qn[si][j] = nn;
            if pr != NIL {
                let sp = self.slot_of(pr, q);
                self.qn[pr as usize][sp] = s;
            } else {
                self.qh[q as usize] = s;
            }
            if nn != NIL {
                let sn = self.slot_of(nn, q);
                self.qp[nn as usize][sn] = s;
            } else {
                self.qt[q as usize] = s;
            }
        }
        s
    }

    fn count_conj(&mut self, u: &Rec, w: &Rec, x: &Rec) {
        if u.kind == 13 {
            match (w.kind, x.kind) {
                (6, _) => self.stats.p02_saved_ccx += 2,
                (7, 9) => self.stats.p15a_saved_ccx += 2,
                (9, 9) => self.stats.p15a_saved_ccx += 2,
                (9, 14) => self.stats.p15b_ccz += 1,
                (8, 13) if w.a == u.c => self.stats.p57_saved_ccx += 1,
                (8, 13) => self.stats.p02_saved_ccx += 1,
                (8, 8) => self.stats.p02_saved_ccx += 2,
                _ => {}
            }
        }
    }

    fn process(&mut self, e: u32) {
        let ei = e as usize;
        let g = self.rec[ei];
        if !matches!(g.kind, 6 | 7 | 8 | 9 | 13 | 14) {
            return;
        }
        let mut rg = [(0u16, 0u8); 3];
        let nr = roles(&g, &mut rg);
        let fr = self.frm[ei];
        let p = rg[0].0;
        let can_sand = g.cond == NONE && matches!(g.kind, 6 | 8 | 13);

        let mut h = self.qp[ei][self.slot_of(e, p)];
        let mut steps = 0u32;
        let mut bl = NIL;
        let mut pb = [NIL; 2];
        let mut np = 0usize;
        let mut found = NIL;

        while h != NIL && steps < MAX_SCAN {
            steps += 1;
            let hi = h as usize;
            if self.frm[hi] == fr && self.rec[hi] == g {
                found = h;
                break;
            }
            let j = self.slot_of(h, p);
            let role = self.rl[hi][j];
            if !comm(role, rg[0].1) {
                if role == 2 || !can_sand {
                    break;
                }
                let hk = self.rec[hi].kind;
                if g.kind == 13 && (hk == 7 || hk == 9) && bl == NIL {
                    if np < 2 {
                        pb[np] = h;
                        np += 1;
                    } else {
                        break;
                    }
                } else if np == 0 && bl == NIL {
                    bl = h;
                } else {
                    break;
                }
            }
            h = self.qp[hi][j];
        }
        if found == NIL {
            return;
        }
        let fi = found as usize;
        if g.cond != NONE && self.lastw[g.cond as usize] > self.lab[fi] {
            return;
        }
        if np == 1 {
            bl = pb[0];
            np = 0;
        }
        for j in 1..nr {
            let q = rg[j].0;
            let mut x = self.qp[ei][self.slot_of(e, q)];
            let mut st = 0u32;
            while x != found {
                if x == NIL || st > MAX_SCAN {
                    return;
                }
                st += 1;
                let xi = x as usize;
                let jj = self.slot_of(x, q);
                let role = self.rl[xi][jj];
                if role == 2 {
                    return;
                }
                if !comm(role, rg[j].1) {
                    if !can_sand || np > 0 || (bl != NIL && bl != x) {
                        return;
                    }
                    bl = x;
                }
                x = self.qp[xi][jj];
            }
        }

        if bl == NIL && np == 0 {
            self.stats.cancels += 2;
            self.wake(found);
            self.wake(e);
            self.unlink(found);
            self.unlink(e);
            return;
        }

        if np == 0 {
            let w = bl;
            let wi = w as usize;
            let wr = self.rec[wi];
            let Some(x) = conj(&g, &wr, self.allow_ccz) else {
                return;
            };
            let Some((mid, xr, preds, nx)) = self.plan_insert(w, &x, found, e) else {
                return;
            };
            self.count_conj(&g, &wr, &x);
            self.stats.sandwiches += 1;
            self.wake(found);
            self.wake(e);
            self.unlink(found);
            self.unlink(e);
            let s = self.insert_after(w, x, mid, &xr, &preds, nx);
            self.enq(s);
            self.wake(s);
        } else if np == 2 {
            // pb[1] came earlier on wire p than pb[0]
            let (w1, w2) = (pb[1], pb[0]);
            let (wr1, wr2) = (self.rec[w1 as usize], self.rec[w2 as usize]);
            let (Some(x1), Some(x2)) = (
                conj(&g, &wr1, self.allow_ccz),
                conj(&g, &wr2, self.allow_ccz),
            ) else {
                return;
            };
            let ccz_cnt = usize::from(x1.kind == 14) + usize::from(x2.kind == 14);
            if ccz_cnt > 1 {
                return;
            }
            let Some((mid1, xr1, preds1, nx1)) = self.plan_insert(w1, &x1, found, e) else {
                return;
            };
            let Some((mid2, _, _, _)) = self.plan_insert(w2, &x2, found, e) else {
                return;
            };
            if mid2 <= mid1 {
                return;
            }
            self.count_conj(&g, &wr1, &x1);
            self.count_conj(&g, &wr2, &x2);
            self.stats.sandwiches += 1;
            self.wake(found);
            self.wake(e);
            self.unlink(found);
            self.unlink(e);
            let s1 = self.insert_after(w1, x1, mid1, &xr1, &preds1, nx1);
            if let Some((mid2_now, xr2, preds2, nx2)) = self.plan_insert(w2, &x2, NIL, NIL) {
                let s2 = self.insert_after(w2, x2, mid2_now, &xr2, &preds2, nx2);
                self.enq(s1);
                self.enq(s2);
                self.wake(s1);
                self.wake(s2);
            } else {
                // Should never happen because mid2 > lab[w2] and plan_insert already succeeded,
                // so preserve exactness by keeping s1 only? Impossible: revert isn't needed if checked,
                // panic loudly in debug/certify so bug cannot hide.
                panic!("almond_post: plan_insert(w2) unexpectedly failed after w1 commit");
            }
        }
    }
}

pub struct AlmondPost {
    is_zero: [bool; NQ],
    depth: usize,
    stage_a_killed: u64,
    eng: Option<CascadeEngine>,
    out_buf: Vec<Row>,
}

impl AlmondPost {
    pub fn new() -> Self {
        Self {
            is_zero: [false; NQ],
            depth: 0,
            stage_a_killed: 0,
            eng: Some(CascadeEngine::new(DEFAULT_CAP, DEFAULT_KK, false)),
            out_buf: Vec::with_capacity(OUT_CHUNK),
        }
    }

    pub fn new_stage_a() -> Self {
        Self {
            is_zero: [false; NQ],
            depth: 0,
            stage_a_killed: 0,
            eng: None,
            out_buf: Vec::with_capacity(OUT_CHUNK),
        }
    }

    pub fn push_slice<F: FnMut(&[Row])>(&mut self, rows: &[Row], mut sink: F) {
        for &raw in rows {
            let rec = Rec::from_row(raw);
            let drop = match rec.kind {
                6 => {
                    self.is_zero[rec.a as usize] = false;
                    false
                }
                7 => self.is_zero[rec.a as usize],
                8 => {
                    if self.is_zero[rec.a as usize] {
                        true
                    } else {
                        self.is_zero[rec.b as usize] = false;
                        false
                    }
                }
                9 => self.is_zero[rec.a as usize] || self.is_zero[rec.b as usize],
                13 => {
                    if self.is_zero[rec.a as usize] || self.is_zero[rec.b as usize] {
                        true
                    } else {
                        self.is_zero[rec.c as usize] = false;
                        false
                    }
                }
                12 => {
                    self.is_zero[rec.a as usize] = self.depth == 0;
                    false
                }
                15 => {
                    self.depth += 1;
                    false
                }
                16 => {
                    assert!(self.depth > 0, "AlmondPost Stage A: depth < 0");
                    self.depth -= 1;
                    false
                }
                _ => false,
            };
            if drop {
                self.stage_a_killed += 1;
            } else if let Some(eng) = self.eng.as_mut() {
                let out_buf = &mut self.out_buf;
                let mut emit = |r: Rec| {
                    out_buf.push(r.to_row());
                    if out_buf.len() == OUT_CHUNK {
                        sink(out_buf);
                        out_buf.clear();
                    }
                };
                eng.push(rec, &mut emit);
            } else {
                self.out_buf.push(rec.to_row());
                if self.out_buf.len() == OUT_CHUNK {
                    sink(&self.out_buf);
                    self.out_buf.clear();
                }
            }
        }
        if !self.out_buf.is_empty() {
            sink(&self.out_buf);
            self.out_buf.clear();
        }
    }

    pub fn finish<F: FnMut(&[Row])>(mut self, mut sink: F) -> Stats {
        let mut st = if let Some(mut eng) = self.eng {
            let out_buf = &mut self.out_buf;
            let mut emit = |r: Rec| {
                out_buf.push(r.to_row());
                if out_buf.len() == OUT_CHUNK {
                    sink(out_buf);
                    out_buf.clear();
                }
            };
            eng.finish(&mut emit);
            eng.stats
        } else {
            Stats::default()
        };
        if !self.out_buf.is_empty() {
            sink(&self.out_buf);
            self.out_buf.clear();
        }
        st.stage_a_killed = self.stage_a_killed;
        st
    }
}

pub struct OpFoldSink<F: FnMut(&Op)> {
    eng: CascadeEngine,
    sink: F,
}

impl<F: FnMut(&Op)> OpFoldSink<F> {
    pub fn new(sink: F) -> Self {
        Self {
            eng: CascadeEngine::new(DEFAULT_CAP, DEFAULT_KK, true),
            sink,
        }
    }

    pub fn push_rows(&mut self, rows: &[Row]) {
        let sink = &mut self.sink;
        let mut emit = |r: Rec| {
            sink(&r.to_op());
        };
        for &row in rows {
            self.eng.push(Rec::from_row(row), &mut emit);
        }
    }

    pub fn finish(mut self) -> Stats {
        let sink = &mut self.sink;
        let mut emit = |r: Rec| {
            sink(&r.to_op());
        };
        self.eng.finish(&mut emit);
        self.eng.stats
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::sim::{SimExecState, Simulator};
    use sha3::{digest::ExtendableOutput, Shake256};

    fn run_ops_on_sim(ops: &[Op], q_init: &[u64; 6], b_init: &[u64; 4], seed: u8) -> (Vec<u64>, Vec<u64>, u64, u64) {
        let mut hasher = Shake256::default();
        sha3::digest::Update::update(&mut hasher, &[seed; 32]);
        let mut xof = hasher.finalize_xof();
        let mut sim = Simulator::new(6, 4, &mut xof);
        for i in 0..6 {
            *sim.qubit_mut(QubitId(i as u64)) = q_init[i];
        }
        for i in 0..4 {
            sim.bits[i] = b_init[i];
        }
        let mut st = SimExecState::new();
        sim.apply_chunk(&mut st, ops.iter());
        (sim.qubits.clone(), sim.bits.clone(), sim.phase, sim.stats.toffoli_gates)
    }

    fn verify_equiv(rows: &[Row]) -> (Stats, Stats, u64, u64) {
        let raw_ops: Vec<Op> = rows.iter().map(|&r| row_to_op(r)).collect();

        let mut mid_rows = Vec::new();
        let mut ap = AlmondPost::new();
        ap.push_slice(rows, |c| mid_rows.extend_from_slice(c));
        let ap_st = ap.finish(|c| mid_rows.extend_from_slice(c));

        let mut fold_ops = Vec::new();
        let mut fold = OpFoldSink::new(|op| fold_ops.push(*op));
        fold.push_rows(&mid_rows);
        let fold_st = fold.finish();

        let mut a_rows = Vec::new();
        let mut ap_a = AlmondPost::new_stage_a();
        ap_a.push_slice(rows, |c| a_rows.extend_from_slice(c));
        let ap_a_st = ap_a.finish(|c| a_rows.extend_from_slice(c));

        let mut fold_a_ops = Vec::new();
        let mut fold_a = OpFoldSink::new(|op| fold_a_ops.push(*op));
        fold_a.push_rows(&a_rows);
        let fold_a_st = fold_a.finish();
        assert_eq!(ap_a_st.stage_a_killed, ap_st.stage_a_killed);

        // Exhaustive 64-shot test covering all bit combinations on 6 qubits + 4 bits
        let mut q_init = [0u64; 6];
        let mut b_init = [0u64; 4];
        for shot in 0..64u64 {
            for q in 0..6 {
                if ((shot >> q) & 1) != 0 {
                    q_init[q] |= 1u64 << shot;
                }
            }
            let bmask = shot ^ (shot >> 2);
            for b in 0..4 {
                if ((bmask >> b) & 1) != 0 {
                    b_init[b] |= 1u64 << shot;
                }
            }
        }
        let mid_ops: Vec<Op> = mid_rows.iter().map(|&r| row_to_op(r)).collect();
        let stage_a_ops: Vec<Op> = a_rows.iter().map(|&r| row_to_op(r)).collect();
        let (q0, b0, p0, t0) = run_ops_on_sim(&raw_ops, &q_init, &b_init, 42);
        let (q1, b1, p1, t1) = run_ops_on_sim(&mid_ops, &q_init, &b_init, 42);
        let (q2, b2, p2, t2) = run_ops_on_sim(&fold_ops, &q_init, &b_init, 42);
        let (qa, ba, pa, ta) = run_ops_on_sim(&stage_a_ops, &q_init, &b_init, 42);
        let (qf, bf, pf, tf) = run_ops_on_sim(&fold_a_ops, &q_init, &b_init, 42);
        assert_eq!((&q0, &b0, p0), (&q1, &b1, p1), "AlmondPost mismatch");
        assert_eq!((&q0, &b0, p0), (&q2, &b2, p2), "OpFoldSink mismatch");
        assert_eq!((&q0, &b0, p0), (&qa, &ba, pa), "AlmondPost stage_a mismatch");
        assert_eq!((&q0, &b0, p0), (&qf, &bf, pf), "OpFoldSink(stage_a) mismatch");
        assert!(t2 <= t1 && t1 <= t0, "shot Toffolis increased: {t0} -> {t1} -> {t2}");
        assert!(tf <= ta && ta <= t0, "stage_a shot Toffolis increased: {t0} -> {ta} -> {tf}");
        let raw_static = raw_ops
            .iter()
            .filter(|op| matches!(op.kind, OperationType::CCX | OperationType::CCZ))
            .count() as u64;
        let opt_static = (fold_st.out_ccx + fold_st.out_ccz).max(fold_a_st.out_ccx + fold_a_st.out_ccz);
        (ap_st, fold_st, raw_static, opt_static)
    }

    #[test]
    fn test_almond_post_and_ccz_fold_exhaustive() {
        // 1. Canonicalization + post-Hmr |0> filter (depth 0 vs depth 1, overwrite resets is_zero)
        let rows1: Vec<Row> = vec![
            [12, 2, 0, NONE],          // Hmr(q2 -> b0) at depth 0 => q2 is |0>
            [9, 2, 1, NONE],           // CZ(2,1) dead!
            [7, 2, NONE, NONE],        // Z(2) dead!
            [8, 2, 3, NONE],           // CX(2,3) dead!
            [13, 4, 2, 3],             // CCX(4,2,3) dead!
            [15, 1, NONE, NONE],       // Push(b1)
            [12, 3, 2, NONE],          // conditional Hmr(q3 -> b2): NOT unconditionally |0>!
            [7, 3, NONE, NONE],        // MUST survive inside Push(b1)!
            [16, NONE, NONE, NONE],    // Pop
            [6, 2, NONE, NONE],        // X(2) clears is_zero[2]
            [13, 2, 4, 3],             // MUST survive!
        ];
        let (ap1, _, raw_t1, opt_t1) = verify_equiv(&rows1);
        assert_eq!(ap1.stage_a_killed, 4);
        assert!(opt_t1 < raw_t1);

        // 2. Scoped P02 (X and CX blockers, incl. x == b conditioned), P15a (Z/CZ + 2-phase), P57 (CX copy-out)
        let rows2: Vec<Row> = vec![
            [15, 0, NONE, NONE],       // Push(b0)
            [13, 0, 1, 2], [6, 0, 1, NONE], [13, 1, 0, 2],          // P02 X(0; b1) => -2 CCX
            [13, 0, 1, 2], [8, 1, 0, 2], [13, 0, 1, 2],             // P02 CX(1,0; b2) => -2 CCX
            [13, 0, 1, 2], [8, 3, 0, NONE], [13, 0, 1, 2],          // P02 CX(3,0) => -1 CCX
            [13, 0, 1, 2], [8, 2, 4, NONE], [13, 0, 1, 2],          // P57 CX(2,4) => -1 CCX
            [13, 0, 1, 2], [7, 2, 3, NONE], [13, 0, 1, 2],          // P15a Z(2; b3) => -2 CCX
            [13, 0, 1, 2], [7, 2, NONE, NONE], [9, 2, 0, NONE], [13, 0, 1, 2], // 2-phase Z+CZ(2,0) => -2 CCX
            [16, NONE, NONE, NONE],
        ];
        let (ap2, _, raw_t2, opt_t2) = verify_equiv(&rows2);
        assert_eq!(raw_t2, 12);
        assert_eq!(opt_t2, 2, "expected 10 CCX eliminated in Stage B, got ap2={:?}", ap2);

        // 3. P15b 3-wire CZ -> CCZ across child Push/Pop + CCZ cancellation + Z+CZ 2-phase
        let rows3: Vec<Row> = vec![
            [13, 0, 1, 2],
            [15, 0, NONE, NONE],
            [9, 2, 3, NONE],
            [16, NONE, NONE, NONE],
            [13, 0, 1, 2],             // folds with CZ(2,3) -> CCZ(0,1,3)
            [15, 0, NONE, NONE],
            [13, 0, 1, 4],
            [7, 4, NONE, NONE],        // Z(4) + CZ(4,3) -> Z(4); CZ(0,1); CZ(4,3); CCZ(0,1,3)
            [9, 4, 3, NONE],
            [13, 0, 1, 4],
            [16, NONE, NONE, NONE],    // Now the two CCZ(0,1,3) share parent/child? Different frames: no cancel
        ];
        let (_, f3, raw_t3, opt_t3) = verify_equiv(&rows3);
        assert_eq!(raw_t3, 4);
        assert_eq!(f3.out_ccz, 2, "expected 2 CCZs emitted, got {:?}", f3);
        assert_eq!(opt_t3, 2);

        // 4. CCZ + CCZ cancellation when in same frame, PLUS bit-write blocking inside frame!
        let rows4: Vec<Row> = vec![
            [13, 0, 1, 2], [9, 2, 3, NONE], [13, 0, 1, 2],
            [7, 0, NONE, NONE], [9, 1, 4, NONE],
            [13, 0, 1, 5], [9, 5, 3, NONE], [13, 0, 1, 5],          // cancels CCZ(0,1,3)!
            [15, 1, NONE, NONE],
            [13, 0, 1, 2], [9, 2, 3, NONE], [13, 0, 1, 2],
            [3, 1, NONE, NONE],                                     // BitInvert(1) writes stack bit 1 -> refreshes frame!
            [13, 0, 1, 5], [9, 5, 3, NONE], [13, 0, 1, 5],          // MUST NOT cancel across BitInvert(1)!
            [16, NONE, NONE, NONE],
        ];
        let (_, f4, raw_t4, opt_t4) = verify_equiv(&rows4);
        assert_eq!(raw_t4, 8);
        assert_eq!(opt_t4, 2, "expected first pair to fold & cancel and second frame pair kept, f4={:?}", f4);

        // 5. Randomized adversarial fuzz over 6 qubits & 4 bits with scopes/Hmr/BitInvert
        let mut rng: u64 = 0x9e37_79b9_7f4a_7c15;
        let mut next_u64 = || -> u64 {
            rng ^= rng << 13;
            rng ^= rng >> 7;
            rng ^= rng << 17;
            rng
        };
        for _case in 0..40 {
            let mut r = Vec::new();
            let mut depth = 0usize;
            for _ in 0..55 {
                let c = if (next_u64() & 3) == 0 { (next_u64() % 4) as u16 } else { NONE };
                let qa = (next_u64() % 6) as u16;
                let mut qb = (next_u64() % 6) as u16;
                if qb == qa { qb = (qb + 1) % 6; }
                let mut qc = (next_u64() % 6) as u16;
                while qc == qa || qc == qb { qc = (qc + 1) % 6; }
                match next_u64() % 11 {
                    0 => r.push([6, qa, c, NONE]),
                    1 => r.push([7, qa, c, NONE]),
                    2 | 3 => r.push([8, qa, qb, c]),
                    4 | 5 => r.push([9, qa, qb, c]),
                    6 | 7 => r.push([13, qa, qb, qc]),
                    8 => r.push([12, qa, (next_u64() % 4) as u16, NONE]),
                    9 if depth < 2 => {
                        depth += 1;
                        r.push([15, (next_u64() % 4) as u16, NONE, NONE]);
                    }
                    10 if depth > 0 => {
                        depth -= 1;
                        r.push([16, NONE, NONE, NONE]);
                    }
                    _ => r.push([3, (next_u64() % 4) as u16, NONE, NONE]),
                }
            }
            while depth > 0 {
                depth -= 1;
                r.push([16, NONE, NONE, NONE]);
            }
            verify_equiv(&r);
        }
    }
}
