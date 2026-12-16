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
const MAX_PHASE_BLOCKERS: usize = 5;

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
                13 if w.cond == NONE => {
                    if (w.a == a && w.b == b) || (w.a == b && w.b == a) {
                        Some(Rec::cx(a, w.c, NONE))
                    } else {
                        None
                    }
                }
                14 if allow_ccz => {
                    if (w.a == a && w.b == b) || (w.a == b && w.b == a) {
                        Some(Rec::cz(a, w.c, w.cond))
                    } else if (w.a == a && w.c == b) || (w.a == b && w.c == a) {
                        Some(Rec::cz(a, w.b, w.cond))
                    } else if (w.b == a && w.c == b) || (w.b == b && w.c == a) {
                        Some(Rec::cz(a, w.a, w.cond))
                    } else {
                        None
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
                13 if w.cond == NONE => {
                    let (x, y, z) = (w.a, w.b, w.c);
                    if ((x == t && (y == a || y == b)) || (y == t && (x == a || x == b)))
                        && z != a && z != b && z != t
                    {
                        Some(Rec::ccx(a, b, z))
                    } else if z == a && ((x == b && y != a && y != b && y != t) || (y == b && x != a && x != b && x != t)) {
                        Some(Rec::ccx(x, y, t))
                    } else if z == b && ((x == a && y != a && y != b && y != t) || (y == a && x != a && x != b && x != t)) {
                        Some(Rec::ccx(x, y, t))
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

// The predecessor walk needs the record, frame, roles and links
// together. Keep those fields in one aligned slot.
#[repr(align(64))]
#[derive(Clone,Copy)]
struct Slot {
    rec: Rec,
    lab: u64,
    frm: u32,
    gn: u32,
    gp: u32,
    qi: [u16; 3],
    rl: [u8; 3],
    nq: u8,
    qn: [u32; 3],
    qp: [u32; 3],
}
struct CascadeEngine {
    slots: Vec<Slot>,
    cap: usize,
    kk: usize,
    allow_ccz: bool,
    flg: Vec<u8>,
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
            slots: Vec::with_capacity(cap),
            kk,
            allow_ccz,
            flg: Vec::with_capacity(cap),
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
        let a = &self.slots[r as usize].qi;
        if a[0] == q { 0 } else if a[1] == q { 1 } else { 2 }
    }

    // Allocate the logical slot arrays up front but initialize only
    // pages actually reached by the free list. New slots are always
    // initialized before linking or reading any of their fields.
    #[cold]
    fn grow_slots(&mut self, i: usize) {
        let n = (i+4096).min(self.cap);
        self.flg.resize(n, 0);
        self.slots.resize(n, Slot {
                rec: Rec::x(0, NONE),
                lab: 0,
                frm: 0,
                gn: NIL,
                gp: NIL,
                qi: [NONE; 3],
                rl: [0; 3],
                nq: 0,
                qn: [NIL; 3],
                qp: [NIL; 3],
        });
    }

    fn set_rec(&mut self, s: u32, r: Rec) {
        let i = s as usize;
        if i>=self.slots.len() {self.grow_slots(i);}
        self.slots[i].rec = r;
        let mut rg = [(0u16, 0u8); 3];
        let n = roles(&r, &mut rg);
        self.slots[i].nq = n as u8;
        self.slots[i].qi = [NONE; 3];
        for j in 0..n {
            self.slots[i].qi[j] = rg[j].0;
            self.slots[i].rl[j] = rg[j].1;
        }
    }

    fn link_tail(&mut self, s: u32) {
        let i = s as usize;
        for j in 0..self.slots[i].nq as usize {
            let q = self.slots[i].qi[j];
            let p = self.qt[q as usize];
            self.slots[i].qp[j] = p;
            self.slots[i].qn[j] = NIL;
            if p != NIL {
                let sp = self.slot_of(p, q);
                self.slots[p as usize].qn[sp] = s;
            } else {
                self.qh[q as usize] = s;
            }
            self.qt[q as usize] = s;
        }
    }

    fn unlink(&mut self, s: u32) {
        let i = s as usize;
        for j in 0..self.slots[i].nq as usize {
            let q = self.slots[i].qi[j];
            let p = self.slots[i].qp[j];
            let n = self.slots[i].qn[j];
            if p != NIL {
                let sp = self.slot_of(p, q);
                self.slots[p as usize].qn[sp] = n;
            } else {
                self.qh[q as usize] = n;
            }
            if n != NIL {
                let sn = self.slot_of(n, q);
                self.slots[n as usize].qp[sn] = p;
            } else {
                self.qt[q as usize] = p;
            }
        }
        let (p, n) = (self.slots[i].gp, self.slots[i].gn);
        if p != NIL {
            self.slots[p as usize].gn = n;
        } else {
            self.gh = n;
        }
        if n != NIL {
            self.slots[n as usize].gp = p;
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
        for j in 0..self.slots[i].nq as usize {
            let q = self.slots[i].qi[j];
            let mut n = self.slots[i].qn[j];
            let mut cnt = 0usize;
            let mut r0 = 255u8;
            while n != NIL && cnt < self.kk {
                let s = self.slot_of(n, q);
                let role = self.slots[n as usize].rl[s];
                if r0 == 255 {
                    r0 = role;
                }
                self.enq(n);
                cnt += 1;
                if role != r0 {
                    break;
                }
                n = self.slots[n as usize].qn[s];
            }
        }
    }

    #[inline]
    fn record_out_stats(&mut self, r: &Rec) {
        Self::account(&mut self.stats, r);
    }

    #[inline]
    fn account(stats: &mut Stats, r: &Rec) {
        stats.out_ops += 1;
        match r.kind {
            13 => stats.out_ccx += 1,
            14 => stats.out_ccz += 1,
            12 => stats.out_hmr += 1,
            15 => stats.depth += 1,
            16 => {
                stats.depth -= 1;
                assert!(stats.depth >= 0, "almond_post: condition depth < 0");
            }
            _ => {}
        }
        match r.kind {
            6 | 7 | 12 => stats.max_q = stats.max_q.max(r.a),
            8 | 9 | 2 => stats.max_q = stats.max_q.max(r.a.max(r.b)),
            13 | 14 => stats.max_q = stats.max_q.max(r.a.max(r.b).max(r.c)),
            _ => {}
        }
        if r.cond != NONE {
            stats.max_bit = stats.max_bit.max(r.cond);
        }
        match r.kind {
            3 | 4 | 5 | 15 => stats.max_bit = stats.max_bit.max(r.a),
            12 | 18 if r.b != NONE => stats.max_bit = stats.max_bit.max(r.b),
            _ => {}
        }
    }

    // Only these gates can change inside the structural passes.
    fn nct_count(rows:&[Rec])->u64 {
        let mut n=0;
        for g in rows {
            debug_assert!(matches!(g.kind,6|8|13));
            n+=u64::from(g.kind==13);
        }
        n
    }

    fn flush<F: FnMut(Rec)>(&mut self, n: usize, out: &mut F) {
        for _ in 0..n {
            let r = self.gh;
            if r == NIL {
                break;
            }
            let i = r as usize;
            for j in 0..self.slots[i].nq as usize {
                let q = self.slots[i].qi[j];
                let nn = self.slots[i].qn[j];
                self.qh[q as usize] = nn;
                if nn != NIL {
                    let sn = self.slot_of(nn, q);
                    self.slots[nn as usize].qp[sn] = NIL;
                } else {
                    self.qt[q as usize] = NIL;
                }
            }
            let ng = self.slots[i].gn;
            self.gh = ng;
            if ng != NIL {
                self.slots[ng as usize].gp = NIL;
            } else {
                self.gt = NIL;
            }
            let rec = self.slots[i].rec;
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
        self.slots[i].lab = self.seq << 20;
        self.seq += 1;
        self.flg[i] = ALIVE;
        self.live += 1;
        self.slots[i].gp = self.gt;
        self.slots[i].gn = NIL;
        if self.gt != NIL {
            self.slots[self.gt as usize].gn = s;
        } else {
            self.gh = s;
        }
        self.gt = s;
        match r.kind {
            15 => {
                self.slots[i].frm = self.stack.last().unwrap().0;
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
                self.slots[i].frm = self.stack.last().unwrap().0;
            }
            3 | 4 | 5 => {
                self.lastw[r.a as usize] = self.slots[i].lab;
                self.refresh_stack_on_write(r.a);
                self.slots[i].frm = self.stack.last().unwrap().0;
            }
            12 => {
                if r.b != NONE {
                    self.lastw[r.b as usize] = self.slots[i].lab;
                    self.refresh_stack_on_write(r.b);
                }
                self.slots[i].frm = self.stack.last().unwrap().0;
            }
            _ => {
                self.slots[i].frm = self.stack.last().unwrap().0;
            }
        }
        self.link_tail(s);
        if matches!(r.kind, 6 | 7 | 8 | 9 | 13 | 14) {
            // The freshly appended slot is ALIVE and would be popped
            // immediately. Follow-on work retains its LIFO order.
            self.process(s);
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
        let nxt = self.slots[wi].gn;
        let lw = self.slots[wi].lab;
        let hi_l = if nxt != NIL { self.slots[nxt as usize].lab } else { self.seq << 20 };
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
            while n != NIL && (self.slots[n as usize].lab > mid || n == skip1 || n == skip2) {
                st += 1;
                if st > MAX_PRED_SCAN {
                    return None;
                }
                let s = self.slot_of(n, q);
                n = self.slots[n as usize].qp[s];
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
        self.slots[si].lab = mid;
        self.slots[si].frm = self.slots[wi].frm;
        self.flg[si] = ALIVE;
        self.live += 1;
        self.slots[si].gp = w;
        self.slots[si].gn = self.slots[wi].gn;
        if self.slots[wi].gn != NIL {
            let next=self.slots[wi].gn as usize; self.slots[next].gp = s;
        } else {
            self.gt = s;
        }
        self.slots[wi].gn = s;
        for j in 0..nx {
            let q = xr[j].0;
            let pr = preds[j];
            let nn = if pr != NIL {
                let sp = self.slot_of(pr, q);
                self.slots[pr as usize].qn[sp]
            } else {
                self.qh[q as usize]
            };
            self.slots[si].qp[j] = pr;
            self.slots[si].qn[j] = nn;
            if pr != NIL {
                let sp = self.slot_of(pr, q);
                self.slots[pr as usize].qn[sp] = s;
            } else {
                self.qh[q as usize] = s;
            }
            if nn != NIL {
                let sn = self.slot_of(nn, q);
                self.slots[nn as usize].qp[sn] = s;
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
        let g = self.slots[ei].rec;
        if !matches!(g.kind, 6 | 7 | 8 | 9 | 13 | 14) {
            return;
        }
        let nr=self.slots[ei].nq as usize;
        let fr=self.slots[ei].frm;
        let p=self.slots[ei].qi[0];
        let can_sand = g.cond == NONE && matches!(g.kind, 6 | 8 | 13);

        let mut h = self.slots[ei].qp[0];
        let mut steps = 0u32;
        let mut bl = NIL;
        let mut pb = [NIL; MAX_PHASE_BLOCKERS];
        let mut np = 0usize;
        let mut found = NIL;

        while h != NIL && steps < MAX_SCAN {
            steps += 1;
            let hi = h as usize;
            if self.slots[hi].frm == fr && self.slots[hi].rec == g {
                found = h;
                break;
            }
            let j = self.slot_of(h, p);
            let role = self.slots[hi].rl[j];
            if !comm(role, self.slots[ei].rl[0]) {
                if role == 2 || !can_sand {
                    break;
                }
                let hk = self.slots[hi].rec.kind;
                if g.kind == 13 && (hk == 7 || hk == 9) && bl == NIL {
                    if np < MAX_PHASE_BLOCKERS {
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
            h = self.slots[hi].qp[j];
        }
        if found == NIL {
            return;
        }
        let fi = found as usize;
        if g.cond != NONE && self.lastw[g.cond as usize] > self.slots[fi].lab {
            return;
        }
        if np == 1 {
            bl = pb[0];
            np = 0;
        }
        for j in 1..nr {
            let q = self.slots[ei].qi[j];
            let mut x = self.slots[ei].qp[self.slot_of(e, q)];
            let mut st = 0u32;
            while x != found {
                if x == NIL || st > MAX_SCAN {
                    return;
                }
                st += 1;
                let xi = x as usize;
                let jj = self.slot_of(x, q);
                let role = self.slots[xi].rl[jj];
                if role == 2 {
                    return;
                }
                if !comm(role, self.slots[ei].rl[j]) {
                    if !can_sand || np > 0 || (bl != NIL && bl != x) {
                        return;
                    }
                    bl = x;
                }
                x = self.slots[xi].qp[jj];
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
            let wr = self.slots[wi].rec;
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
        } else if np >= 2 {
            // pb[np-1] came earliest on wire p, down to pb[0] (latest).
            let mut ws = [NIL; MAX_PHASE_BLOCKERS];
            let mut wrs = [Rec::x(0, NONE); MAX_PHASE_BLOCKERS];
            let mut xs = [Rec::x(0, NONE); MAX_PHASE_BLOCKERS];
            let mut ccz_cnt = 0usize;
            for idx in 0..np {
                let w = pb[np - 1 - idx];
                let wr = self.slots[w as usize].rec;
                let Some(x) = conj(&g, &wr, self.allow_ccz) else {
                    return;
                };
                if x.kind == 14 {
                    ccz_cnt += 1;
                }
                ws[idx] = w;
                wrs[idx] = wr;
                xs[idx] = x;
            }
            // Profitability & T-neutrality gate:
            //   ccz_cnt == 0 (-2 CCX): allow np <= 5 (<= +3 ops -> <= 1.5 ops/CCX)
            //   ccz_cnt == 1 (-1 T):   allow np <= 3 (<= +1 op  -> <= 1.0 op/T)
            if ccz_cnt > 1 || (ccz_cnt == 1 && np > 3) {
                return;
            }
            // Verify insertion slots & strict ordering BEFORE mutating the graph!
            let mut prev_mid = 0u64;
            for idx in 0..np {
                let Some((mid, _, _, _)) = self.plan_insert(ws[idx], &xs[idx], found, e) else {
                    return;
                };
                if idx > 0 && mid <= prev_mid {
                    return;
                }
                prev_mid = mid;
            }
            if self.free.len() < np + 4 {
                return;
            }
            for idx in 0..np {
                self.count_conj(&g, &wrs[idx], &xs[idx]);
            }
            self.stats.sandwiches += 1;
            self.wake(found);
            self.wake(e);
            self.unlink(found);
            self.unlink(e);
            let mut inserted = [NIL; MAX_PHASE_BLOCKERS];
            for idx in 0..np {
                let (mid_now, xr_now, preds_now, nx_now) = self
                    .plan_insert(ws[idx], &xs[idx], NIL, NIL)
                    .expect("almond_post: plan_insert unexpectedly failed after multi-phase commit");
                inserted[idx] = self.insert_after(ws[idx], xs[idx], mid_now, &xr_now, &preds_now, nx_now);
            }
            for idx in 0..np {
                self.enq(inserted[idx]);
                self.wake(inserted[idx]);
            }
        }
    }
}

/// Scope-aware exact constant propagation (`0 = Unknown`, `1 = Zero`, `2 = One`).
/// Invariant at PushCondition depth `d` with active condition conjunction `P`:
///   `const_val[q] == 1` => on every basis state where `P` holds, qubit `q` is `|0>`;
///   `const_val[q] == 2` => on every basis state where `P` holds, qubit `q` is `|1>`.
/// Sound across arbitrary `PushCondition`/`PopCondition` nesting: on `PopCondition`,
/// `q` retains a constant iff both the skipped (`prev[q]`) and executed (`cur[q]`) branches agree.
#[inline]
fn stage_a_step(const_val: &mut [u8; NQ], val_stack: &mut Vec<[u8; NQ]>, rec: Rec) -> Option<Rec> {
    match rec.kind {
        6 => {
            if rec.cond == NONE {
                const_val[rec.a as usize] = match const_val[rec.a as usize] {
                    1 => 2,
                    2 => 1,
                    _ => 0,
                };
            } else {
                const_val[rec.a as usize] = 0;
            }
            Some(rec)
        }
        7 => {
            if const_val[rec.a as usize] == 1 {
                None
            } else {
                Some(rec)
            }
        }
        8 => {
            match const_val[rec.a as usize] {
                1 => None,
                2 => {
                    if rec.cond == NONE {
                        const_val[rec.b as usize] = match const_val[rec.b as usize] {
                            1 => 2,
                            2 => 1,
                            _ => 0,
                        };
                    } else {
                        const_val[rec.b as usize] = 0;
                    }
                    Some(Rec::x(rec.b, rec.cond))
                }
                _ => {
                    const_val[rec.b as usize] = 0;
                    Some(rec)
                }
            }
        }
        9 => {
            let va = const_val[rec.a as usize];
            let vb = const_val[rec.b as usize];
            if va == 1 || vb == 1 {
                None
            } else if va == 2 {
                Some(Rec::z(rec.b, rec.cond))
            } else if vb == 2 {
                Some(Rec::z(rec.a, rec.cond))
            } else {
                Some(rec)
            }
        }
        13 => {
            let va = const_val[rec.a as usize];
            let vb = const_val[rec.b as usize];
            if va == 1 || vb == 1 {
                None
            } else if va == 2 && vb == 2 {
                const_val[rec.c as usize] = match const_val[rec.c as usize] {
                    1 => 2,
                    2 => 1,
                    _ => 0,
                };
                Some(Rec::x(rec.c, NONE))
            } else if va == 2 {
                const_val[rec.c as usize] = 0;
                Some(Rec::cx(rec.b, rec.c, NONE))
            } else if vb == 2 {
                const_val[rec.c as usize] = 0;
                Some(Rec::cx(rec.a, rec.c, NONE))
            } else {
                const_val[rec.c as usize] = 0;
                Some(rec)
            }
        }
        14 => {
            let va = const_val[rec.a as usize];
            let vb = const_val[rec.b as usize];
            let vc = const_val[rec.c as usize];
            if va == 1 || vb == 1 || vc == 1 {
                None
            } else if va == 2 {
                stage_a_step(const_val, val_stack, Rec::cz(rec.b, rec.c, rec.cond))
            } else if vb == 2 {
                stage_a_step(const_val, val_stack, Rec::cz(rec.a, rec.c, rec.cond))
            } else if vc == 2 {
                stage_a_step(const_val, val_stack, Rec::cz(rec.a, rec.b, rec.cond))
            } else {
                Some(rec)
            }
        }
        12 => {
            const_val[rec.a as usize] = 1;
            Some(rec)
        }
        15 => {
            val_stack.push(*const_val);
            Some(rec)
        }
        16 => {
            let prev = val_stack.last().expect("AlmondPost Stage A: depth < 0");
            // Known zero and known one occupy disjoint bits.
            for q in 0..NQ {const_val[q] &= prev[q];}
            val_stack.pop();
            Some(rec)
        }
        _ => Some(rec),
    }
}

pub struct AlmondPost {
    const_val: [u8; NQ],
    val_stack: Vec<[u8; NQ]>,
    stage_a_killed: u64,
    eng: Option<CascadeEngine>,
    out_buf: Vec<Row>,
}

impl AlmondPost {
    pub fn new() -> Self {
        Self {
            const_val: [0; NQ],
            val_stack: Vec::new(),
            stage_a_killed: 0,
            eng: Some(CascadeEngine::new(DEFAULT_CAP, DEFAULT_KK, false)),
            out_buf: Vec::with_capacity(OUT_CHUNK),
        }
    }

    pub fn new_stage_a() -> Self {
        Self {
            const_val: [0; NQ],
            val_stack: Vec::new(),
            stage_a_killed: 0,
            eng: None,
            out_buf: Vec::with_capacity(OUT_CHUNK),
        }
    }

    /// Whole-circuit Stage A initialized with non-declared ancilla qubits `< max_width` in `|0>`.
    pub fn new_stage_a_with_inputs(declared: &[usize], max_width: usize) -> Self {
        let mut const_val = [0u8; NQ];
        let mut is_inp = [false; NQ];
        for &q in declared {
            if q < NQ {
                is_inp[q] = true;
            }
        }
        for q in 0..max_width.min(NQ) {
            if !is_inp[q] {
                const_val[q] = 1;
            }
        }
        Self {
            const_val,
            val_stack: Vec::new(),
            stage_a_killed: 0,
            eng: None,
            out_buf: Vec::with_capacity(OUT_CHUNK),
        }
    }

    pub fn push_slice<F: FnMut(&[Row])>(&mut self, rows: &[Row], mut sink: F) {
        for &raw in rows {
            let rec = Rec::from_row(raw);
            let Some(rec) = stage_a_step(&mut self.const_val, &mut self.val_stack, rec) else {
                self.stage_a_killed += 1;
                continue;
            };
            if let Some(eng) = self.eng.as_mut() {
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

/// Exact CX exchange and permutation rules for the final record stream.
/// Transactions are independent of push_rows boundaries.
mod cx_r3 {
    use super::{Rec, Stats, CascadeEngine, NONE};

    const BLOCK: usize = 16384;
    const SEAM: usize = 2048;
    const SEARCH: usize = 24;
    const EMPTY: Rec = Rec {kind: 0, a: NONE, b: NONE, c: NONE, cond: NONE};

    fn target(r: Rec) -> u16 {
        match r.kind { 6 => r.a, 8 => r.b, 13 => r.c, _ => NONE }
    }

    fn reads(r: Rec, q: u16) -> bool {
        match r.kind {
            6 => false,
            7 | 8 => r.a == q,
            9 | 13 => r.a == q || r.b == q,
            14 => r.a == q || r.b == q || r.c == q,
            _ => true,
        }
    }

    fn commute(a: Rec, b: Rec) -> bool {
        let (x,y) = (target(a),target(b));
        (x == NONE || !reads(b,x)) && (y == NONE || !reads(a,y))
    }

    fn t(r: Rec) -> usize { usize::from(matches!(r.kind,13|14)) }

    // Given the pending D=CX(u,v), compute D G D = G E.
    // E commutes with G in every accepted case. None means stop.
    fn extra(d: Rec, g: Rec) -> Option<Rec> {
        let (u,v) = (d.a,d.b);
        match g.kind {
            13 if g.c == u && !reads(g,v) => Some(Rec::ccx(g.a,g.b,v)),
            13 if g.c != u && reads(g,v) => {
                let z = if g.a == v { g.b } else { g.a };
                Some(Rec::ccx(u,z,g.c))
            }
            14 if reads(g,v) => {
                let mut a = [g.a,g.b,g.c];
                for q in &mut a { if *q == v { *q = u; } }
                Some(Rec::ccz(a[0],a[1],a[2],g.cond))
            }
            _ => None,
        }
    }

    struct Trial {
        rows: [Rec; 2*SEARCH+2],
        n: usize,
        cost: usize,
    }

    impl Trial {
        fn append(&mut self, g: Rec) {
            // An equal involution can pass the suffix iff no intervening
            // target changes a read operand in either direction.
            for i in (0..self.n).rev() {
                let h = self.rows[i];
                if h == g {
                    self.rows.copy_within(i+1..self.n,i);
                    self.n -= 1;
                    self.cost -= t(g);
                    return;
                }
                if !commute(g,h) { break; }
            }
            self.rows[self.n] = g;
            self.n += 1;
            self.cost += t(g);
        }
    }

    #[derive(Default, Debug)]
    struct Savings { hits: u64, ops: u64, t: u64, span_max: usize }

    impl Savings {
        fn add(&mut self, n: usize, ops: usize, saved: usize) {
            assert!(ops > 0 && saved > 0);
            self.hits += 1;
            self.ops += ops as u64;
            self.t += saved as u64;
            self.span_max = self.span_max.max(n);
        }
    }

    // Start either on an existing D, or insert D D and keep one outside
    // the trial. The delayed D must be paid for until explicitly cancelled.
    fn trial(w: &[Rec], d: Rec, leading: bool, class: usize,
             stats: &mut [Savings;8], emit: &mut impl FnMut(Rec)) -> usize {
        let mut v = Trial { rows: [EMPTY; 2*SEARCH+2], n: 0, cost: 0 };
        let mut cost = 0;
        let mut expanded = false;
        for (j,&g) in w.iter().take(SEARCH).enumerate().skip(usize::from(leading)) {
            if !matches!(g.kind,6..=9|13|14) { break; }
            let closed = g == d;
            cost += t(g);
            if !closed {
                if commute(d,g) {
                    v.append(g);
                } else {
                    let Some(e) = extra(d,g) else { break };
                    v.append(g);
                    v.append(e);
                    expanded = true;
                }
            }
            let n = j+1;
            let out = usize::from(!leading) + v.n + usize::from(!closed);
            if expanded && out < n && v.cost < cost {
                if !leading { emit(d); }
                for &r in &v.rows[..v.n] { emit(r); }
                let absorb = !closed && w.get(n) == Some(&d);
                if !closed && !absorb { emit(d); }
                let extra = usize::from(absorb);
                stats[class].add(n+extra,n-out+2*extra,cost-v.cost);
                return n+extra;
            }
            if closed { break; }
        }
        0
    }

    // Two CCXs with a shared control and target, two sharing a control
    // pair, or two CCZs with two shared factors.
    fn candidate(a: Rec, b: Rec) -> Option<(u16,u16,usize)> {
        if a.kind != b.kind || a.cond != b.cond || a == b { return None; }
        match a.kind {
            13 if (a.a,a.b) == (b.a,b.b) => Some((a.c,b.c,1)),
            13 if a.c == b.c => {
                let x = if reads(b,a.a) { a.b } else if reads(b,a.b) { a.a } else { return None };
                let y = if reads(a,b.a) { b.b } else { b.a };
                Some((x,y,0))
            }
            14 => {
                let x = [a.a,a.b,a.c];
                let y = [b.a,b.b,b.c];
                if x.iter().filter(|q| y.contains(q)).count() != 2 { return None; }
                Some((*x.iter().find(|q| !y.contains(q))?,*y.iter().find(|q| !x.contains(q))?,2))
            }
            _ => None,
        }
    }

    fn swap(w: &[Rec]) -> Option<(u16,u16)> {
        let a = *w.first()?;
        if a.kind == 8 && a.cond == NONE && w.len() >= 3 && w[2] == a
            && w[1] == Rec::cx(a.b,a.a,NONE) {
            Some((a.a,a.b))
        } else { None }
    }

    // Move the first CCX through swaps (by changing its labels), diagonal
    // spectators and disjoint resets. Cancel its image. Paired surrounding
    // inverse swaps are then removable too.
    fn seam(w: &[Rec], guards: &[u16], stats: &mut Savings, emit: &mut impl FnMut(Rec)) -> usize {
        if w.len() < 3 || !matches!(w[1].kind,8|12) { return 0; }
        let mut g = w[0];
        let mut j = 1;
        let mut swaps = 0;
        let mut resets = 0;
        while j < w.len() {
            let h = w[j];
            if h == g && (swaps > 0 || resets > 0) {
                let (mut l,mut r) = (j,j+1);
                while l >= 4 && r+3 <= w.len() {
                    let Some((a,b)) = swap(&w[l-3..l]) else { break };
                    let Some((x,y)) = swap(&w[r..r+3]) else { break };
                    if (a,b) != (x,y) && (a,b) != (y,x) { break; }
                    l -= 3;
                    r += 3;
                }
                for &u in &w[1..l] { emit(u); }
                stats.add(r,r-l+1,2);
                return r;
            }
            if let Some((a,b)) = swap(&w[j..]) {
                let map = |q| if q == a { b } else if q == b { a } else { q };
                g = Rec::ccx(map(g.a),map(g.b),map(g.c));
                j += 3;
                swaps += 1;
            } else if h.kind == 12 {
                if [g.a,g.b,g.c].contains(&h.a) || guards.contains(&h.b) { break; }
                resets += 1;
                j += 1;
            } else if matches!(h.kind,6..=9|13|14) && commute(g,h) {
                if swaps == 0 && resets == 0 { break; }
                j += 1;
            } else {
                break;
            }
        }
        0
    }

    fn other(g: Rec, x: u16) -> Option<u16> {
        if g.a == x { Some(g.b) } else if g.b == x { Some(g.a) } else { None }
    }

    // Apply one shear controlled by the product of s. Use s.len()-1
    // arbitrary dirty carriers and restore each of them.
    fn shear(s: &[u16], work: &[u16], a: u16, b: u16, emit: &mut impl FnMut(Rec)) -> usize {
        if s.len() == 1 {
            emit(Rec::ccx(s[0],a,b));
            return 1;
        }
        for _ in 0..2 {
            emit(Rec::ccx(s[0],s[1],work[0]));
            for j in 2..s.len() { emit(Rec::ccx(work[j-2],s[j],work[j-1])); }
            emit(Rec::ccx(work[s.len()-2],a,b));
            for j in (2..s.len()).rev() { emit(Rec::ccx(work[j-2],s[j],work[j-1])); }
        }
        4*(s.len()-1)
    }

    // Two opposite data shears with an extra prior product. The two
    // common terms on c cancel after the second shear. All five labels
    // are distinct. See the signed-basis check for all 32 assignments.
    fn exchange(w: &[Rec], emit: &mut impl FnMut(Rec)) -> bool {
        if w.len() < 7 || w[1].kind != 8 || w[1].cond != NONE || w[3].kind != 6
            || w[3].cond != NONE || w[2] != w[5] || w[4] != w[6] { return false; }
        let (a,c,d,e) = (w[1].a,w[0].c,w[1].b,w[3].a);
        let Some(b) = other(w[0],a) else { return false };
        let labels = [a,b,c,d,e];
        if labels.iter().enumerate().any(|(i,q)| labels[..i].contains(q))
            || w[2] != Rec::ccx(d,c,a) || w[4] != Rec::ccx(e,b,c) { return false; }
        let u = Rec::ccx(b,d,c);
        let v = Rec::ccx(c,e,a);
        for g in [u,w[1],w[3],v,u,v] { emit(g); }
        true
    }

    // Low-order case. Two dirty control sandwiches cancel the unknown
    // value of h. D flips between the first and second gate.
    fn short_pair(w: &[Rec], emit: &mut impl FnMut(Rec)) -> Option<usize> {
        if w.len() < 9 || w[1].kind != 6 || w[2].kind != 13 { return None; }
        let (h,d,b) = (w[2].c,w[1].a,w[0].c);
        let a = other(w[0],h)?;
        let e = other(w[2],d)?;
        let lanes = [a,h,b,d,e];
        if lanes.iter().enumerate().any(|(j,q)| lanes[..j].contains(q)) { return None; }
        let u = Rec::ccx(b,h,a);
        if w[1].cond != NONE || w[3..9] != [w[0],Rec::cx(a,b,NONE),u,w[2],u,Rec::cx(b,a,NONE)] {
            return None;
        }
        for g in [Rec::ccx(b,e,a),Rec::cx(a,b,NONE),Rec::ccx(b,d,a),w[1],
                  Rec::ccx(a,e,b),Rec::ccx(b,d,a)] { emit(g); }
        Some(9)
    }

    // Product-controlled pair of opposite CNOTs. F G has order three.
    // For p=s*t, F G (F^s G^t)^2 is (F G)^(1 xor p).
    fn cycle(w: &[Rec], stats: &mut Savings, emit: &mut impl FnMut(Rec)) -> Option<usize> {
        if w.len() < 18 || w[0].kind != 13 { return None; }
        if w[1].kind == 13 && !reads(w[1],w[0].c) { return None; }
        let k = w.iter().take(31).position(|r| r.kind != 13)?;
        if k == 0 || w[k].kind != 6 || w[k].cond != NONE { return None; }
        // The newest prefix factor can be inverted just before its rung.
        // Move that X to the front only across proven commuting rows.
        if k < 30 && w.len() >= 8*k+19 && w[k+2].kind == 6 && w[k+1].kind == 13
            && w[..k].iter().all(|&r| commute(w[k],r)) {
            let mut normalized = [EMPTY; 252];
            let len = (8*k+19).min(w.len()-1);
            normalized[..k].copy_from_slice(&w[..k]);
            normalized[k..len].copy_from_slice(&w[k+1..=len]);
            let mut first = true;
            if let Some(n) = cycle_core(&normalized[..len],k+1,stats,&mut |g| {
                if first { emit(w[k]); first = false; }
                emit(g);
            }) {
                stats.span_max = stats.span_max.max(n+1);
                return Some(n+1);
            }
        }
        cycle_core(w,k,stats,emit)
    }

    fn cycle_core(w: &[Rec], k: usize, stats: &mut Savings, emit: &mut impl FnMut(Rec)) -> Option<usize> {
        let h = 2*k+2;
        let len = 4*h+3;
        if len-1 > w.len() || w[k].cond != NONE || w[h].kind != 13 || w[k+1].kind != 13 { return None; }
        let (a,b) = (w[k].a,w[k+1].c);
        let short = usize::from(w[len-2] == Rec::cx(b,a,NONE));
        if w[2*h+1] != Rec::cx(a,b,NONE) || w.get(len-1-short) != Some(&Rec::cx(b,a,NONE)) {
            return None;
        }
        let mut controls = [NONE;32];
        let mut work = [NONE;31];
        controls[0] = w[h].a;
        controls[1] = w[h].b;
        work[0] = w[h].c;
        for j in 0..k {
            controls[j+2] = other(w[j],work[j])?;
            work[j+1] = w[j].c;
        }
        let s = &controls[..k+2];
        let d = &work[..k+1];
        for (i,q) in s.iter().chain(d).chain([&a,&b]).enumerate() {
            if s.iter().chain(d).chain([&a,&b]).take(i).any(|p| p == q) { return None; }
        }
        for block in 0..4 {
            let off = block*h + usize::from(block > 0) + usize::from(block >= 2);
            if w[off..off+k] != w[..k] { return None; }
            let mid = off+k+usize::from(block == 0);
            let pulse = if block < 2 { Rec::ccx(a,d[k],b) } else { Rec::ccx(b,d[k],a) };
            if w[mid] != pulse || ((block < 3 || short == 0) && w[mid+k+1] != w[h]) {
                return None;
            }
            for j in 0..k {
                if w[mid+1+j] != w[k-1-j] { return None; }
            }
        }
        emit(w[k]);
        emit(Rec::cx(a,b,NONE));
        emit(Rec::cx(b,a,NONE));
        let mut used = 3;
        for _ in 0..2 {
            used += shear(&s[..2],d,a,b,emit);
            used += shear(&s[2..],d,b,a,emit);
        }
        // If the final base toggle is absent, pay it back explicitly.
        // It commutes with the last data CNOT and is self-inverse.
        if short == 1 { emit(w[h]); }
        let saved = len-used-2*short;
        stats.add(len-short,saved,saved);
        Some(len-short)
    }


    pub(super) struct Pass {
        pub(super) focused: bool,
        pub(super) interior:bool,
        removed:u64,added:u64,
        buf: Vec<Rec>,
        guards: Vec<u16>,
        saved: [Savings;8],
        out: Stats,
    }

    impl Pass {
        pub(super) fn new() -> Self {
            Self::with_mode(false)
        }
        pub(super) fn with_mode(focused: bool) -> Self {
            Self { focused, interior:false, removed:0,added:0, buf: Vec::with_capacity(BLOCK), guards: Vec::new(),
                   saved: Default::default(), out: Stats::default() }
        }

        pub(super) fn single(&mut self, g: Rec, emit: &mut impl FnMut(&[Rec])) {
            self.buf.push(g);
            if self.buf.len() == BLOCK { self.drain(BLOCK-SEAM+1,emit); }
        }


        #[allow(dead_code)]
        pub(super) fn extend(&mut self,mut input:&[Rec],emit:&mut impl FnMut(&[Rec])) {
            while !input.is_empty() {
                let n=input.len().min(BLOCK-self.buf.len());
                self.buf.extend_from_slice(&input[..n]);
                input=&input[n..];
                if self.buf.len()==BLOCK {self.drain(BLOCK-SEAM+1,emit);}
            }
        }
        fn drain(&mut self, stop: usize, emit: &mut impl FnMut(&[Rec])) {
            let mut i = 0;
            let mut start=0;
            let mut scratch=Vec::new();
            let mut send=|part:&[Rec]| {
                if !part.is_empty() {
                    if self.interior {self.out.out_ops+=part.len() as u64;}
                    else {for r in part {CascadeEngine::account(&mut self.out,r);}}
                    emit(part);
                }
            };
            while i<stop {
                let mut put=|g:Rec|scratch.push(g);
                let w = &self.buf[i..self.buf.len().min(i+SEAM)];
                let g = w[0];
                let mut n = 0;
                if g.kind == 13 {
                    if let Some(len) = short_pair(w,&mut put) {
                        self.saved[5].add(len,3,2);
                        n = len;
                    } else if let Some(len) = cycle(w,&mut self.saved[6],&mut put) {
                        n = len;
                    } else if exchange(w,&mut put) {
                        self.saved[7].add(7,1,1);
                        n = 7;
                    } else if !self.focused {
                        n = seam(w,&self.guards,&mut self.saved[4],&mut put);
                    }
                }
                if !self.focused && n == 0 && g.kind == 8 && g.cond == NONE {
                    // Skip a CX if no relevant Toffoli is visible nearby.
                    for &r in w.iter().take(8).skip(1) {
                        if !matches!(r.kind,6..=9|13|14) || g == r { break; }
                        if !commute(g,r) {
                            if t(r) == 1 {
                                n = trial(w,g,true,3,&mut self.saved,&mut put);
                            }
                            break;
                        }
                    }
                } else if !self.focused && n == 0 && t(g) == 1 {
                    for &r in w.iter().take(8).skip(1) {
                        if !matches!(r.kind,6..=9|13|14) { break; }
                        if let Some((x,y,class)) = candidate(g,r) {
                            for d in [Rec::cx(x,y,NONE),Rec::cx(y,x,NONE)] {
                                n = trial(w,d,false,class,&mut self.saved,&mut put);
                                if n > 0 { break; }
                            }
                            break;
                        }
                    }
                }
                if n == 0 {
                    match g.kind {
                        15 => self.guards.push(g.a),
                        16 => { self.guards.pop().expect("R3 scope underflow"); }
                        _ => {}
                    }
                    i+=1;
                    continue;
                }
                if self.interior {
                    self.removed+=CascadeEngine::nct_count(&self.buf[i..i+n]);
                    self.added+=CascadeEngine::nct_count(&scratch);
                }
                send(&self.buf[start..i]);
                send(&scratch);
                scratch.clear();
                i+=n;
                start=i;
            }
            send(&self.buf[start..i]);
            self.buf.drain(..i);
        }

        pub(super) fn finish_batch(mut self, st: &mut Stats, emit: &mut impl FnMut(&[Rec])) {
            self.drain(self.buf.len(),emit);
            assert!(self.guards.is_empty());
            let mut f = self.out;
            if self.interior {
                f.out_ccx=st.out_ccx-self.removed+self.added;
                f.out_ccz=st.out_ccz;
            } else {
                assert_eq!((st.depth,st.out_hmr),(f.depth,f.out_hmr));
            }
            assert_eq!(f.out_ops + self.saved.iter().map(|s| s.ops).sum::<u64>(),st.out_ops);
            assert_eq!(f.out_ccx + f.out_ccz + self.saved.iter().map(|s| s.t).sum::<u64>(),
                       st.out_ccx + st.out_ccz);
            eprintln!("cx_r3 [control, target, phase, leading_cx, seam, short_pair, cycle, exchange] {:?}",self.saved);
            st.out_ops = f.out_ops;
            st.out_ccx = f.out_ccx;
            st.out_ccz = f.out_ccz;
            if !self.interior {st.max_q=f.max_q;st.max_bit=f.max_bit;}
        }
        #[allow(dead_code)]
        pub(super) fn push(&mut self,r:Rec,emit:&mut impl FnMut(Rec)){
            self.single(r,&mut |a|a.iter().copied().for_each(&mut *emit));
        }
        #[allow(dead_code)]
        pub(super) fn finish(self,st:&mut Stats,emit:&mut impl FnMut(Rec)){
            self.finish_batch(st,&mut |a|a.iter().copied().for_each(&mut *emit));
        }
    }
}

/// Optional dirty-ladder reductions after the last fold. No clean inputs.
mod cx_r4 {
    use super::{Rec, Stats, CascadeEngine, NONE};
    const BLOCK: usize = 8192;
    const SPAN: usize = 512;
    const EMPTY: Rec = Rec {kind:0,a:NONE,b:NONE,c:NONE,cond:NONE};

    fn reads(g: Rec, q: u16) -> bool {
        match g.kind {
            6 => false, 8 => g.a == q, 13 => g.a == q || g.b == q, _ => true,
        }
    }
    fn target(g: Rec) -> u16 {
        match g.kind { 6 => g.a, 8 => g.b, 13 => g.c, _ => NONE }
    }
    fn nct(g: Rec) -> bool {
        g.cond == NONE && match g.kind {
            6 => g.a < 624,
            8 => g.a < 624 && g.b < 624 && g.a != g.b,
            13 => g.a < 624 && g.b < 624 && g.c < 624
                && g.a != g.b && g.a != g.c && g.b != g.c,
            _ => false,
        }
    }
    fn other(g: Rec,q: u16) -> Option<u16> {
        if g.a == q { Some(g.b) } else if g.b == q { Some(g.a) } else { None }
    }

    // A canonical half walk runs 0,1,...,m-1,m-2,...,1. Two walks
    // toggle only the last target by the product of the external controls.
    // The full action commutes with every rung, so any cyclic start is valid.
    struct Ladder {
        rung: [Rec;6],
        m: usize,
        end: usize,
        flips: [Rec;2],
        nx: usize,
    }
    fn parse(w: &[Rec]) -> Option<Ladder> {
        if w.len()<8 || w[0].kind!=13 || w[1].kind==8 || !w[4..w.len().min(13)].contains(&w[0]) {
            return None;
        }
        let mut l = Ladder {rung:[EMPTY;6],m:0,end:0,flips:[EMPTY;2],nx:0};
        let mut a = [EMPTY;20];
        let mut k = 0;
        for &g in w.iter().take(22) {
            if !nct(g) { return None; }
            l.end+=1;
            if g.kind==6 {
                if a[..k].iter().any(|&r| reads(r,g.a)) { return None; }
                *l.flips.get_mut(l.nx)?=g;
                l.nx+=1;
                continue;
            }
            if g.kind!=13 || k==20 { return None; }
            a[k]=g;
            k+=1;
            if k<8 || k%4!=0 || a[..k/2]!=a[k/2..k] { continue; }
            let h=k/2;
            let m=h/2+1;
            'start: for off in 0..h {
                let at=|i| a[(i+off)%h];
                for i in m..h { if at(i)!=at(h-i) { continue 'start; } }
                let mut ids=[NONE;13];
                ids[..3].copy_from_slice(&[at(0).a,at(0).b,at(0).c]);
                l.rung[0]=at(0);
                for i in 1..m {
                    let r=at(i);
                    let Some(q)=other(r,ids[2*i]) else {continue 'start};
                    if ids[..2*i+1].contains(&q) || ids[..2*i+1].contains(&r.c) {
                        continue 'start;
                    }
                    ids[2*i+1]=q;
                    ids[2*i+2]=r.c;
                    l.rung[i]=r;
                }
                l.m=m;
                return Some(l);
            }
        }
        None
    }
    fn pal(r: &[Rec], emit: &mut impl FnMut(Rec)) {
        for &g in r {emit(g);}
        for &g in r[..r.len()-1].iter().rev() {emit(g);}
    }
    // For a shared prefix, P walks down to the base and back.
    // L and R are the remaining palindromes. Rotate to LPLP gap PRPR.
    fn fuse(w:&[Rec], a:Ladder, emit:&mut impl FnMut(Rec))->Option<(usize,usize)> {
        for j in a.end..w.len().saturating_sub(7) {
            if !nct(w[j]) {break;}
            if j>a.end {
                let r=a.rung[0];
                if reads(w[j-1],r.c) || reads(r,target(w[j-1])) { break; }
            }
            if w[j].kind!=13 {continue;}
            let Some(b)=parse(&w[j..]) else {continue};
            let mut k=0;
            while k<a.m.min(b.m)-1 && a.rung[k]==b.rung[k] { k+=1; }
            let gap=&w[a.end..j];
            while k>0 {
                let p=&a.rung[..k];
                if gap.iter().chain(&b.flips[..b.nx]).all(|&g|
                    p.iter().all(|&r| !reads(g,r.c) && !reads(r,target(g)))) {
                    for &g in &a.flips[..a.nx] {emit(g);}
                    for (idx,l) in [&a,&b].into_iter().enumerate() {
                        if idx!=0 {
                            for &g in gap {emit(g);}
                            for &g in &b.flips[..b.nx] {emit(g);}
                        }
                        pal(&l.rung[k..l.m],emit);
                        for &g in p[1..].iter().rev() {emit(g);}
                        for &g in p {emit(g);}
                        pal(&l.rung[k..l.m],emit);
                    }
                    return Some((j+b.end,4*k-2));
                }
                k-=1;
            }
        }
        None
    }

    // G toggles w by m*t. A paired CX(d,t) and CCX(m,d,t) preserves
    // m*t. A P A, with A controlled by w and P toggling w, is independent
    // of entry w on all other wires. No unmatched dependency is allowed.
    fn invariant(gap:&[Rec],m:u16,t:u16,w:u16)->bool {
        let mut pending=NONE;
        let mut i=0;
        while i<gap.len() {
            let g=gap[i];
            if !nct(g) {return false;}
            let z=target(g);
            if z==m || z==pending {return false;}
            if reads(g,w) {
                if i+2>=gap.len() || gap[i+2]!=g || g.kind!=13 || z==t {return false;}
                let p=gap[i+1];
                if !nct(p) || target(p)!=w || reads(p,z) {return false;}
                i+=3;
                continue;
            }
            if z==t {
                let d=match g.kind {
                    8=>g.a, 13=>other(g,m).unwrap_or(NONE), _=>NONE,
                };
                if d==NONE || d==m {return false;}
                if pending==NONE { pending=d; }
                else if pending==d { pending=NONE; }
                else { return false; }
            }
            i+=1;
        }
        pending==NONE
    }
    fn triple(a:Rec,b:Rec)->Option<([u16;3],u16,u16)> {
        let d=other(b,a.c)?;
        if a.a==d || a.b==d || reads(a,b.c) {return None;}
        Some(([a.a,a.b,d],a.c,b.c))
    }
    fn bridge(w:&[Rec],emit:&mut impl FnMut(Rec))->Option<usize> {
        if w.len()<8 || w[0]!=w[2] || w[1]!=w[3] || w[1].kind!=13
            || !nct(w[0]) || !nct(w[1]) {return None;}
        let (s,d,y)=triple(w[0],w[1]).or_else(||triple(w[1],w[0]))?;
        for j in 4..=w.len()-4 {
            if !nct(w[j]) {break;}
            if w[j]!=w[0] || w[j..j+4]!=w[..4] {continue;}
            // Check all three factorizations at the nearest identical word.
            for k in 0..3 {
                let (m,t)=(s[(k+1)%3],s[(k+2)%3]);
                if invariant(&w[4..j],m,t,d) || invariant(&w[4..j],t,m,d) {
                    let u=Rec::ccx(d,s[k],y);
                    let g=Rec::ccx(m,t,d);
                    emit(u);emit(g);emit(u);
                    for &r in &w[4..j] {emit(r);}
                    emit(u);emit(g);emit(u);
                    return Some(j+4);
                }
            }
            break;
        }
        None
    }

    #[derive(Default,Debug)]
    struct Saved { hits:u64, t:u64, span:usize }
    impl Saved {
        fn record(&mut self,n:usize,t:usize) {
            self.hits+=1;
            self.t+=t as u64;
            self.span=self.span.max(n);
        }
    }
    pub(super) struct Pass {
        pub(super) interior:bool,
        removed:u64, added:u64,
        buf: Vec<Rec>,
        saved: [Saved;2],
        out: Stats,
    }
    impl Pass {
        pub(super) fn new()->Self {
            Self {interior:false,removed:0,added:0,buf:Vec::with_capacity(BLOCK),saved:Default::default(),out:Stats::default()}
        }
        pub(super) fn single(&mut self,g:Rec,emit:&mut impl FnMut(&[Rec])) {
            self.buf.push(g);
            if self.buf.len()==BLOCK {self.drain(BLOCK-SPAN+1,emit);}
        }

        pub(super) fn extend(&mut self,mut input:&[Rec],emit:&mut impl FnMut(&[Rec])) {
            while !input.is_empty() {
                let n=input.len().min(BLOCK-self.buf.len());
                self.buf.extend_from_slice(&input[..n]);
                input=&input[n..];
                if self.buf.len()==BLOCK {self.drain(BLOCK-SPAN+1,emit);}
            }
        }
        fn drain(&mut self,stop:usize,emit:&mut impl FnMut(&[Rec])) {
            let mut start=0;
            let mut scratch=Vec::new();
            let mut send=|part:&[Rec]| {
                if !part.is_empty() {
                    if self.interior {self.out.out_ops+=part.len() as u64;}
                    else {for r in part {CascadeEngine::account(&mut self.out,r);}}
                    emit(part);
                }
            };
            let mut i=0;
            while i<stop {
                let mut put=|g:Rec|scratch.push(g);
                let w=&self.buf[i..self.buf.len().min(i+SPAN)];
                let take='matched: {
                    if w[0].kind==13 {
                        if let Some(n)=bridge(w,&mut put) {
                            self.saved[1].record(n,2);
                            break 'matched n;
                        }
                        if let Some((n,t))=parse(w).and_then(|a|fuse(w,a,&mut put)) {
                            self.saved[0].record(n,t);
                            break 'matched n;
                        }
                    }
                    0
                };
                if take!=0 {
                    if self.interior {
                        self.removed+=CascadeEngine::nct_count(&self.buf[i..i+take]);
                        self.added+=CascadeEngine::nct_count(&scratch);
                    }
                    send(&self.buf[start..i]);
                    send(&scratch);
                    scratch.clear();
                    i+=take;
                    start=i;
                } else {i+=1;}
            }
            send(&self.buf[start..i]);
            self.buf.drain(..i);
        }
        pub(super) fn finish_batch(mut self,st:&mut Stats,emit:&mut impl FnMut(&[Rec])) {
            self.drain(self.buf.len(),emit);
            let mut f=self.out;
            let t=self.saved.iter().map(|s|s.t).sum::<u64>();
            if self.interior {
                f.out_ccx=st.out_ccx-self.removed+self.added;
            } else {
                assert_eq!((st.depth,st.out_hmr,st.out_ccz),(f.depth,f.out_hmr,f.out_ccz));
            }
            assert_eq!((st.out_ops,st.out_ccx),(f.out_ops+t,f.out_ccx+t));
            eprintln!("cx_r4 [fuse, bridge] {:?}",self.saved);
            st.out_ops=f.out_ops;
            st.out_ccx=f.out_ccx;
            if !self.interior {st.max_q=f.max_q;st.max_bit=f.max_bit;}
        }
        #[allow(dead_code)]
        pub(super) fn push(&mut self,r:Rec,emit:&mut impl FnMut(Rec)){
            self.single(r,&mut |a|a.iter().copied().for_each(&mut *emit));
        }
        #[allow(dead_code)]
        pub(super) fn finish(self,st:&mut Stats,emit:&mut impl FnMut(Rec)){
            self.finish_batch(st,&mut |a|a.iter().copied().for_each(&mut *emit));
        }
    }
}

/// Opt-in post-fold reductions for wide ladders, repeated products and ripples.
mod cx_r5 {
    use super::{Rec, Stats, CascadeEngine, NONE};
    const BLOCK: usize = 32768;
    const SPAN: usize = 8192;
    const EMPTY: Rec = Rec {kind:0, a:NONE, b:NONE, c:NONE, cond:NONE};
    const MAX: usize = 32;

    fn valid(g: Rec) -> bool {
        g.cond == NONE && match g.kind {
            6 => g.a < 624,
            8 => g.a < 624 && g.b < 624 && g.a != g.b,
            13 => g.a < 624 && g.b < 624 && g.c < 624
                && g.a != g.b && g.a != g.c && g.b != g.c,
            _ => false,
        }
    }

    fn other(r: Rec, q: u16) -> Option<u16> {
        if r.a == q { Some(r.b) } else if r.b == q { Some(r.a) } else { None }
    }

    #[derive(Default,Clone,Copy)]
    struct Mask([u64;10]);
    impl Mask {
        fn has(&self, q: u16) -> bool { self.0[q as usize/64] >> (q%64) & 1 != 0 }
        fn flip(&mut self, q: u16) { self.0[q as usize/64] ^= 1 << (q%64); }
        fn fresh(&mut self, q: u16) -> bool {
            if self.has(q) {return false;}
            self.flip(q);
            true
        }
    }

    #[derive(Default,Debug)]
    struct Saved { hits:u64, ops:u64, t:u64, longest:usize, beyond24:u64 }
    impl Saved {
        fn add(&mut self,n:usize,ops:usize,t:usize) {
            assert!(ops > 0 && t > 0);
            self.hits+=1;
            self.ops+=ops as u64;
            self.t+=t as u64;
            self.longest=self.longest.max(n);
            self.beyond24+=u64::from(n>24);
        }
    }

    // A run of identical products is translation by (a*b)*v.
    // A following linear map transports v by exactly its own CX sequence.
    fn fan(w:&[Rec], stat:&mut Saved, emit:&mut impl FnMut(Rec)) -> Option<usize> {
        let p=w[0];
        let same=|r:Rec| r.kind==13 && r.a==p.a && r.b==p.b;
        if w.len()<2 || !same(w[1]) {return None;}
        let mut v=Mask::default();
        let mut cost=0;
        let mut size=0;
        let mut best=0;
        let mut stop=0;
        let mut keep=v;
        for (i,&r) in w.iter().take(512).enumerate() {
            if !valid(r) {break;}
            let z=match r.kind {
                13 if same(r) => {cost+=1; r.c}
                13 if !v.has(r.a) && !v.has(r.b) && r.c!=p.a && r.c!=p.b => continue,
                8 if r.b!=p.a && r.b!=p.b => {
                    if !v.has(r.a) {continue;}
                    r.b
                }
                6 if r.a!=p.a && r.a!=p.b => continue,
                _ => break,
            };
            if v.has(z) {size-=1;} else {size+=1;}
            v.flip(z);
            if cost>size+best {
                best=cost-size;
                stop=i+1;
                keep=v;
            }
        }
        if best==0 {return None;}
        for &g in &w[..stop] {if !same(g) {emit(g);}}
        for (i,mut word) in keep.0.into_iter().enumerate() {
            while word!=0 {
                emit(Rec::ccx(p.a,p.b,(64*i+word.trailing_zeros() as usize) as u16));
                word &= word-1;
            }
        }
        stat.add(stop,best,best);
        Some(stop)
    }

    // Recognize two full walks starting at the base. For m rungs,
    // each is a 4(m-1) gate implementation of one multi-control toggle.
    fn wide(w:&[Rec], stat:&mut Saved, emit:&mut impl FnMut(Rec)) -> Option<usize> {
        let a=w[0];
        if w.len()<16 || w[1].kind!=13 || other(w[1],a.c).is_none() {return None;}
        let mut used=Mask::default();
        let mut work=Mask::default();
        used.flip(a.a);
        used.flip(a.b);
        used.flip(a.c);
        work.flip(a.c);
        let mut m=1;
        while m<MAX {
            let g=*w.get(m)?;
            if g.kind!=13 || !valid(g) {return None;}
            let q=other(g,w[m-1].c)?;
            if !used.fresh(q) || !used.fresh(g.c) {return None;}
            m+=1;
            if m>=3 && w.get(m)==Some(&w[m-2]) {break;}
            work.flip(g.c);
        }
        let h=2*m-2;
        let n=2*h;
        if w.len()<2*n || w[..h]!=w[h..n] {return None;}
        for i in m..h { if w[i]!=w[h-i] {return None;} }
        // The last pulse is outside the common prefix. Neither its control
        // nor its target is restricted in the gap.
        let last=w[m-1];
        if work.has(last.c) {return None;}
        used.flip(last.c);
        used.flip(other(last,w[m-2].c)?);
        for i in n..=w.len()-n {
            let g=w[i];
            if !valid(g) {break;}
            if g==a && w[i..i+n]==w[..n] {
                // Rotate both walks to L P L P and P L P L. The gap
                // commutes with each gate of P, so the two middle P cancel.
                for side in 0..2 {
                    if side==1 {for &r in &w[n..i] {emit(r);}}
                    emit(last);
                    for &r in w[1..m-1].iter().rev() {emit(r);}
                    for &r in &w[..m-1] {emit(r);}
                    emit(last);
                }
                stat.add(i+n,n-2,n-2);
                return Some(i+n);
            }
            let blocked=match g.kind {
                6=>used.has(g.a),
                8=>work.has(g.a) || used.has(g.b),
                _=>work.has(g.a) || work.has(g.b) || used.has(g.c),
            };
            if blocked {break;}
        }
        None
    }

    // P_i D P_i, D = A B A. Across a monotone ripple, share D by
    // shielding each later product x_j*y_j with (1+x_j)*d until its turn.
    fn ripple(w:&[Rec], stat:&mut Saved, emit:&mut impl FnMut(Rec)) -> Option<usize> {
        if w.len()<34 {return None;}
        // An odd number of blocks may have a balancing D at either
        // edge. Permit a single intervening X disjoint from D.
        let lead=if w[0]==w[4] && w[1]==w[3] {0}
            else if w[0]==w[2] && w[3].kind==6 && valid(w[3])
                && w[..3]==w[5..8] && w[4]==w[8] {4}
            else {return None;};
        let input=w;
        let w=&input[lead..];
        let (a,b)=(w[1],w[2]);
        if a.kind!=13 || b.kind!=13 || !valid(a) || !valid(b) {return None;}
        let d=a.c;
        let e=other(a,b.c)?;
        let mut seen=Mask::default();
        for q in [d,e,b.a,b.b,b.c] {if !seen.fresh(q) {return None;}}
        if lead!=0 && seen.has(input[3].a) {return None;}
        let mut x=[NONE;MAX];
        let mut y=[NONE;MAX];
        let mut at=[0usize;MAX];
        let mut reverse=false;
        let mut n=0;
        let mut pos=0;
        while n<MAX && pos+5<=w.len() {
            let p=w[pos];
            if p.kind!=13 || !valid(p) || p!=w[pos+4] || w[pos+1..pos+4]!=w[1..4] {break;}
            let Some(q)=other(p,d) else {break};
            if !seen.fresh(q) || !seen.fresh(p.c) {break;}
            x[n]=q;
            y[n]=p.c;
            at[n]=pos;
            if n!=0 {
                let gap=&w[at[n-1]+5..pos];
                let fw=Rec::ccx(q,p.c,x[n-1]);
                let rv=Rec::ccx(x[n-1],y[n-1],q);
                if n==1 {reverse=gap.contains(&rv);}
                let need=if reverse {rv} else {fw};
                if !gap.contains(&need) || !gap.iter().all(|&r| r==need ||
                    (r.kind==6 && valid(r) && [y[n-1],p.c,need.c].contains(&r.a))) {break;}
            }
            n+=1;
            pos+=5;
            if pos+1>=w.len() {break;}
            pos+=if w[pos].kind==6 || w[pos+1].kind==6 {2} else {1};
        }
        if n<5 || (lead!=0 && n%2==0) {return None;}
        let mut end=at[n-1]+5;
        let tail=lead==0 && n%2==1 && w.get(end..end+3)==Some(&w[1..4]);
        if tail {end+=3;} else if lead==0 && n%2==1 {
            n-=1;
            end=at[n-1]+5;
        }
        let t=3*(n+usize::from(tail || lead!=0)-2);
        if t<=2*(n-1) {return None;}
        let ops=t-2*(n-1);
        // Build the forward word once. Reversing the list implements
        // its exact inverse, including the order of the intervening Xs.
        let mut out=Vec::with_capacity(end+lead-ops);
        let idx=|i| if reverse {n-1-i} else {i};
        for i in 0..n {
            let j=idx(i);
            out.push(w[at[j]]);
            if i!=0 {out.push(Rec::cx(d,y[j],NONE));}
        }
        out.extend_from_slice(&w[1..4]);
        for i in 0..n {
            let j=idx(i);
            out.push(w[at[j]]);
            if i+1<n {
                if reverse {out.extend(w[at[j-1]+5..at[j]].iter().rev().copied());}
                else {out.extend_from_slice(&w[at[j]+5..at[j+1]]);}
            }
        }
        out.extend_from_slice(&w[1..4]);
        for i in 1..n {out.push(Rec::cx(d,y[idx(i)],NONE));}
        assert_eq!(out.len()+usize::from(lead!=0),end+lead-ops);
        if reverse {out.reverse();}
        if lead!=0 {emit(input[3]);}
        for g in out {emit(g);}
        stat.add(end+lead,ops,t);
        Some(end+lead)
    }

    pub(super) struct Pass {
        pub(super) interior:bool,
        removed:u64, added:u64,
        buf:Vec<Rec>,
        saved:[Saved;3],
        out:Stats,
    }
    impl Pass {
        pub(super) fn new() -> Self {
            Self {interior:false,removed:0,added:0,buf:Vec::with_capacity(BLOCK),saved:Default::default(),out:Stats::default()}
        }
        pub(super) fn single(&mut self,g:Rec,emit:&mut impl FnMut(&[Rec])) {
            self.buf.push(g);
            if self.buf.len()==BLOCK {self.drain(BLOCK-SPAN+1,emit);}
        }

        pub(super) fn extend(&mut self,mut input:&[Rec],emit:&mut impl FnMut(&[Rec])) {
            while !input.is_empty() {
                let n=input.len().min(BLOCK-self.buf.len());
                self.buf.extend_from_slice(&input[..n]);
                input=&input[n..];
                if self.buf.len()==BLOCK {self.drain(BLOCK-SPAN+1,emit);}
            }
        }
        fn drain(&mut self,stop:usize,emit:&mut impl FnMut(&[Rec])) {
            let mut start=0;
            let mut scratch=Vec::new();
            let mut send=|part:&[Rec]| {
                if !part.is_empty() {
                    if self.interior {self.out.out_ops+=part.len() as u64;}
                    else {for r in part {CascadeEngine::account(&mut self.out,r);}}
                    emit(part);
                }
            };
            let mut i=0;
            while i<stop {
                let mut put=|g:Rec|scratch.push(g);
                let w=&self.buf[i..self.buf.len().min(i+SPAN)];
                let take='matched: {
                    if w[0].kind==13 && valid(w[0]) {
                        let n=fan(w,&mut self.saved[0],&mut put)
                            .or_else(||ripple(w,&mut self.saved[1],&mut put))
                            .or_else(||wide(w,&mut self.saved[2],&mut put));
                        if let Some(n)=n {break 'matched n;}
                    }
                    0
                };
                if take!=0 {
                    if self.interior {
                        self.removed+=CascadeEngine::nct_count(&self.buf[i..i+take]);
                        self.added+=CascadeEngine::nct_count(&scratch);
                    }
                    send(&self.buf[start..i]);
                    send(&scratch);
                    scratch.clear();
                    i+=take;
                    start=i;
                } else {i+=1;}
            }
            send(&self.buf[start..i]);
            self.buf.drain(..i);
        }
        pub(super) fn finish_batch(mut self,st:&mut Stats,emit:&mut impl FnMut(&[Rec])) {
            self.drain(self.buf.len(),emit);
            let mut f=self.out;
            let t=self.saved.iter().map(|s|s.t).sum::<u64>();
            let ops=self.saved.iter().map(|s|s.ops).sum::<u64>();
            if self.interior {
                f.out_ccx=st.out_ccx-self.removed+self.added;
            } else {
                assert_eq!((st.depth,st.out_hmr,st.out_ccz),(f.depth,f.out_hmr,f.out_ccz));
            }
            assert_eq!((st.out_ops,st.out_ccx),(f.out_ops+ops,f.out_ccx+t));
            eprintln!("cx_r5 [fan, ripple, wide] {:?}",self.saved);
            st.out_ops=f.out_ops;
            st.out_ccx=f.out_ccx;
            if !self.interior {st.max_q=f.max_q;st.max_bit=f.max_bit;}
        }
        #[allow(dead_code)]
        pub(super) fn push(&mut self,r:Rec,emit:&mut impl FnMut(Rec)){
            self.single(r,&mut |a|a.iter().copied().for_each(&mut *emit));
        }
        #[allow(dead_code)]
        pub(super) fn finish(self,st:&mut Stats,emit:&mut impl FnMut(Rec)){
            self.finish_batch(st,&mut |a|a.iter().copied().for_each(&mut *emit));
        }
    }
}

/// Opt-in reordered dirty ladder fusion.
mod cx_r6 {
    use super::{Rec, Stats, CascadeEngine, NONE};
    const BLOCK: usize = 32768;
    const SPAN: usize = 8192;
    const EMPTY: Rec = Rec {kind:0, a:NONE, b:NONE, c:NONE, cond:NONE};
    const MAX: usize = 16;

    fn valid(g: Rec) -> bool {
        g.cond == NONE && match g.kind {
            6 => g.a < 624,
            8 => g.a < 624 && g.b < 624 && g.a != g.b,
            13 => g.a < 624 && g.b < 624 && g.c < 624
                && g.a != g.b && g.a != g.c && g.b != g.c,
            _ => false,
        }
    }

    fn other(r: Rec, q: u16) -> Option<u16> {
        if r.a == q { Some(r.b) } else if r.b == q { Some(r.a) } else { None }
    }

    #[derive(Default,Clone,Copy)]
    struct Mask([u64;10]);
    impl Mask {
        fn has(&self, q: u16) -> bool { self.0[q as usize/64] >> (q%64) & 1 != 0 }
        fn mark(&mut self, q: u16) { self.0[q as usize/64] |= 1 << (q%64); }
        fn flip(&mut self, q: u16) { self.0[q as usize/64] ^= 1 << (q%64); }
        fn fresh(&mut self, q: u16) -> bool {
            if self.has(q) {return false;}
            self.flip(q);
            true
        }
    }

    #[derive(Default,Debug)]
    struct Saved { hits:u64, ops:u64, t:u64, longest:usize, beyond24:u64 }
    impl Saved {
        fn add(&mut self,n:usize,ops:usize,t:usize) {
            assert!(ops > 0 && t > 0);
            self.hits+=1;
            self.ops+=ops as u64;
            self.t+=t as u64;
            self.longest=self.longest.max(n);
            self.beyond24+=u64::from(n>24);
        }
    }

    // Logical controls may be permuted, and each ladder restores any
    // distinct dirty work pool. A full word commutes with every rung.
    struct Ladder {
        m:usize,
        end:usize,
        ctrl:[u16;MAX+1],
        work:[u16;MAX],
        flips:[Rec;8],
        nx:usize,
    }
    fn parse(w:&[Rec]) -> Option<Ladder> {
        if w.len()<4 || w[0].kind!=13 || w[1].kind==8 {return None;}
        if w[1].kind==13 && other(w[1],w[0].c).is_some()==other(w[0],w[1].c).is_some() {
            return None;
        }
        let mut r=[EMPTY;4*MAX];
        let mut l=Ladder{m:0,end:0,ctrl:[NONE;MAX+1],work:[NONE;MAX],flips:[EMPTY;8],nx:0};
        let mut n=0;
        let mut prev_up=false;
        let mut turn=0;
        let mut period=0;
        for &g in w.iter().take(4*(MAX-1)+8) {
            if !valid(g) {return None;}
            l.end+=1;
            if g.kind==6 {
                if r[..n].iter().any(|&p|other(p,g.a).is_some()) {return None;}
                *l.flips.get_mut(l.nx)?=g;
                l.nx+=1;
                continue;
            }
            if g.kind!=13 || n==4*(MAX-1) {return None;}
            if n>0 {
                let p=r[n-1];
                let up=other(g,p.c).is_some();
                if up==other(p,g.c).is_some() {return None;}
                if n>=2 && up!=prev_up {
                    if turn==0 {turn=n;}
                    else if period==0 {period=2*(n-turn);}
                }
                prev_up=up;
            }
            r[n]=g;
            n+=1;
            if period==0 || n<2*period {continue;}
            let h=period;
            if n!=2*h || r[..h]!=r[h..n] {return None;}
            let m=h/2+1;
            for k in 0..h {
                let at=|i:usize|r[(i+k)%h];
                if other(at(1),at(0).c).is_none() || other(at(h-1),at(0).c).is_none() {
                    continue;
                }
                let mut seen=Mask::default();
                l.ctrl[0]=at(0).a;
                l.ctrl[1]=at(0).b;
                l.work[0]=at(0).c;
                seen.mark(l.ctrl[0]);
                seen.mark(l.ctrl[1]);
                seen.mark(l.work[0]);
                for i in 1..m {
                    let g=at(i);
                    if i<m-1 && at(h-i)!=g {return None;}
                    let q=other(g,at(i-1).c)?;
                    if !seen.fresh(q) || !seen.fresh(g.c) {return None;}
                    l.ctrl[i+1]=q;
                    l.work[i]=g.c;
                }
                l.m=m;
                return Some(l);
            }
            return None;
        }
        None
    }

    fn exchange(a:&Ladder,b:&Ladder,touched:Mask,mut written:Mask)
        -> Option<(usize,[u16;MAX+1],[u16;MAX])> {
        for g in &b.flips[..b.nx] {written.mark(g.a);}
        let mut controls=[NONE;MAX+1];
        let mut work=[NONE;MAX];
        let mut common=0;
        for &q in &a.ctrl[..=a.m] {
            if !written.has(q) && b.ctrl[..=b.m].contains(&q) {
                controls[common]=q;
                common+=1;
            }
        }
        if common<2 {return None;}
        let limit=(common-1).min(a.m.min(b.m)-1);
        let mut k=0;
        for (p,other) in [(a,b),(b,a)] {
            for &q in &p.work[..p.m-1] {
                if touched.has(q) || b.flips[..b.nx].iter().any(|g|g.a==q)
                    || other.ctrl[..=other.m].contains(&q) || q==other.work[other.m-1]
                    || work[..k].contains(&q) {continue;}
                work[k]=q;
                k+=1;
                if k==limit {return Some((k,controls,work));}
            }
        }
        if k==0 {None} else {Some((k,controls,work))}
    }

    // Select identical lower rungs first. Keep the old target as the
    // last rung. Complete each suffix with its own unused labels.
    fn reduced(l:&Ladder,k:usize,mut ctrl:[u16;MAX+1],mut work:[u16;MAX],
               emit:&mut impl FnMut(Rec)) {
        let mut i=k+1;
        for &q in &l.ctrl[..=l.m] {
            if !ctrl[..=k].contains(&q) {ctrl[i]=q;i+=1;}
        }
        i=k;
        for &q in &l.work[..l.m-1] {
            if i==l.m-1 {break;}
            if !work[..k].contains(&q) {work[i]=q;i+=1;}
        }
        work[l.m-1]=l.work[l.m-1];
        let rung=|i:usize|Rec::ccx(if i==0 {ctrl[0]} else {work[i-1]},ctrl[i+1],work[i]);
        for side in 0..2 {
            if side==1 {
                for i in (1..k).rev() {emit(rung(i));}
                for i in 0..k {emit(rung(i));}
            }
            for i in k..l.m {emit(rung(i));}
            for i in (k..l.m-1).rev() {emit(rung(i));}
        }
    }

    // Positions of the non-linear gates in this drain. In a matching
    // window the first two direction changes fix the period. Precheck
    // the repeated first rung before constructing the full ladder.
    fn index(buf:&[Rec])->Vec<(usize,Ladder)> {
        let mut pos=Vec::with_capacity(buf.len()/2);
        for (i,g) in buf.iter().enumerate() {
            if g.kind==13 {pos.push(i as u16);}
        }
        let mut out=Vec::new();
        let mut first=0;
        let mut second=0;
        let mut prev=false;
        for j in (0..pos.len().saturating_sub(1)).rev() {
            let i=pos[j] as usize;
            let g=buf[i];
            let up=other(buf[pos[j+1] as usize],g.c).is_some();
            // A change between links j->j+1 and j+1->j+2
            // is detected on reading CCX number j+2.
            if j+2<pos.len() && up!=prev {second=first;first=j+2;}
            prev=up;
            if second==0 {continue;}
            let h=2*(second-first);
            if h>2*(MAX-1) || j+2*h>pos.len() || second>=j+2*h {continue;}
            if buf[pos[j+h] as usize]!=g {continue;}
            let w=&buf[i..];

            if let Some(l)=parse(w) {out.push((i,l));}
        }
        out.reverse();
        out
    }

    fn fuse(w:&[Rec],list:&[(usize,Ladder)],stat:&mut Saved,emit:&mut impl FnMut(Rec))->Option<usize>{
        let (at,a)=list.first()?;
        if a.end>w.len() {return None;}
        let mut cursor=1;
        while cursor<list.len() && list[cursor].0<at+a.end {cursor+=1;}
        if cursor==list.len() || list[cursor].0-at+4>w.len() {return None;}
        let mut touched=Mask::default();
        let mut written=Mask::default();
        let mut left=a.m+1;
        // Bound repeated scans when a stream is dense with incompatible
        // ladders. Every failed trial leaves the original buffer intact.
        let mut budget=32;

        let mut done=a.end;
        for (start,b) in &list[cursor..] {
            let i=start-at;
            if i+4>w.len() {break;}
            if i+b.end>w.len() {continue;}

            if budget==0 {break;}
            budget-=1;
            // Failed control-intersection trials must still consume
            // their original budget. Defer gap work until needed.
            if a.ctrl[..=a.m].iter().filter(|&&q|b.ctrl[..=b.m].contains(&q)).take(2).count()<2 {continue;}
            for i in done..i {
                let g=w[i];
                if !valid(g) {return None;}
                touched.mark(g.a);
                if g.kind!=6 {touched.mark(g.b);}
                if g.kind==13 {touched.mark(g.c);}
                let z=match g.kind {6=>g.a,8=>g.b,_=>g.c};
                if written.fresh(z) && a.ctrl[..=a.m].contains(&z) {
                    left-=1;
                    if left<2 {return None;}
                }
            }
            done=i;
            if let Some((k,c,d))=exchange(a,b,touched,written) {
                for &g in &a.flips[..a.nx] {emit(g);}
                reduced(a,k,c,d,emit);
                for &g in &w[a.end..i] {emit(g);}
                for &g in &b.flips[..b.nx] {emit(g);}
                reduced(b,k,c,d,emit);
                stat.add(i+b.end,4*k-2,4*k-2);
                return Some(i+b.end);
            }
        }
        None
    }
    pub(super) struct Pass {
        pub(super) interior:bool,
        removed:u64, added:u64,
        buf:Vec<Rec>,
        saved:[Saved;1],
        out:Stats,
    }
    impl Pass {
        pub(super) fn new() -> Self {
            Self {interior:false,removed:0,added:0,buf:Vec::with_capacity(BLOCK),saved:Default::default(),out:Stats::default()}
        }
        pub(super) fn single(&mut self,g:Rec,emit:&mut impl FnMut(&[Rec])) {
            self.buf.push(g);
            if self.buf.len()==BLOCK {self.drain(BLOCK-SPAN+1,emit);}
        }

        pub(super) fn extend(&mut self,mut input:&[Rec],emit:&mut impl FnMut(&[Rec])) {
            while !input.is_empty() {
                let n=input.len().min(BLOCK-self.buf.len());
                self.buf.extend_from_slice(&input[..n]);
                input=&input[n..];
                if self.buf.len()==BLOCK {self.drain(BLOCK-SPAN+1,emit);}
            }
        }
        fn drain(&mut self,stop:usize,emit:&mut impl FnMut(&[Rec])) {
            let mut start=0;
            let mut scratch=Vec::new();
            let mut send=|part:&[Rec]| {
                if !part.is_empty() {
                    if self.interior {self.out.out_ops+=part.len() as u64;}
                    else {for r in part {CascadeEngine::account(&mut self.out,r);}}
                    emit(part);
                }
            };
            let list=index(&self.buf);
            let mut cursor=0;
            let mut i=0;
            while i<stop {
                let mut put=|g:Rec|scratch.push(g);
                while cursor<list.len() && list[cursor].0<i {cursor+=1;}
                if cursor==list.len() || list[cursor].0>=stop {i=stop;break;}
                i=list[cursor].0;
                let w=&self.buf[i..self.buf.len().min(i+SPAN)];
                let take={
                    fuse(w,&list[cursor..],&mut self.saved[0],&mut put).unwrap_or(0)
                };
                if take!=0 {
                    if self.interior {
                        self.removed+=CascadeEngine::nct_count(&self.buf[i..i+take]);
                        self.added+=CascadeEngine::nct_count(&scratch);
                    }
                    send(&self.buf[start..i]);
                    send(&scratch);
                    scratch.clear();
                    i+=take;
                    start=i;
                } else {i+=1;}
            }
            send(&self.buf[start..i]);
            self.buf.drain(..i);
        }
        pub(super) fn finish_batch(mut self,st:&mut Stats,emit:&mut impl FnMut(&[Rec])) {
            self.drain(self.buf.len(),emit);
            let mut f=self.out;
            let t=self.saved.iter().map(|s|s.t).sum::<u64>();
            let ops=self.saved.iter().map(|s|s.ops).sum::<u64>();
            if self.interior {
                f.out_ccx=st.out_ccx-self.removed+self.added;
            } else {
                assert_eq!((st.depth,st.out_hmr,st.out_ccz),(f.depth,f.out_hmr,f.out_ccz));
            }
            assert_eq!((st.out_ops,st.out_ccx),(f.out_ops+ops,f.out_ccx+t));
            eprintln!("cx_r6 [reordered] {:?}",self.saved);
            st.out_ops=f.out_ops;
            st.out_ccx=f.out_ccx;
            if !self.interior {st.max_q=f.max_q;st.max_bit=f.max_bit;}
        }
        #[allow(dead_code)]
        pub(super) fn push(&mut self,r:Rec,emit:&mut impl FnMut(Rec)){
            self.single(r,&mut |a|a.iter().copied().for_each(&mut *emit));
        }
        #[allow(dead_code)]
        pub(super) fn finish(self,st:&mut Stats,emit:&mut impl FnMut(Rec)){
            self.finish_batch(st,&mut |a|a.iter().copied().for_each(&mut *emit));
        }
    }
}

/// Opt-in four-step fanout reduction.
mod cx_r7 {
    use super::{Rec, Stats, CascadeEngine, NONE};
    const BLOCK: usize = 8192;
    const SPAN: usize = 384;


    fn valid(g: Rec) -> bool {
        g.cond == NONE && match g.kind {
            6 => g.a < 624,
            8 => g.a < 624 && g.b < 624 && g.a != g.b,
            13 => g.a < 624 && g.b < 624 && g.c < 624
                && g.a != g.b && g.a != g.c && g.b != g.c,
            _ => false,
        }
    }

    fn other(r: Rec, q: u16) -> Option<u16> {
        if r.a == q { Some(r.b) } else if r.b == q { Some(r.a) } else { None }
    }

    #[derive(Default,Debug)]
    struct Saved { hits:u64, ops:u64, t:u64, longest:usize, beyond24:u64 }
    impl Saved {
        fn add(&mut self,n:usize,ops:usize,t:usize) {
            assert!(ops > 0 && t > 0);
            self.hits+=1;
            self.ops+=ops as u64;
            self.t+=t as u64;
            self.longest=self.longest.max(n);
            self.beyond24+=u64::from(n>24);
        }
    }

    // Each piece restores a,u,v,w. Its outputs are linear combinations
    // of u+av, u+a(v+w), v, w with masks p,q,r,s respectively.
    #[derive(Default,Clone,Copy)]
    struct Piece { start:usize, end:usize, p:u16, q:u16, r:u16, s:u16 }

    struct Table {
        a:u16, u:u16, v:u16, w:u16,
        dest:[u16;16],
        n:usize,
    }
    impl Table {
        fn new(g:&[Rec]) -> Option<Self> {
            if g.len()<5 || g[1].kind!=8 {return None;}
            let first=g[0];
            let mid=*g.iter().take(64).skip(1).find(|r|r.kind!=8)?;
            if !valid(mid) || mid.kind!=13 || mid.c!=first.c || mid==first {return None;}
            let a=if other(mid,first.a).is_some() {first.a} else {first.b};
            let v=other(first,a)?;
            let w=other(mid,a)?;
            Some(Self{a,u:first.c,v,w,dest:[NONE;16],n:0})
        }
        fn bit(&mut self,y:u16)->Option<u16> {
            if [self.a,self.u,self.v,self.w].contains(&y) {return None;}
            if let Some(i)=self.dest[..self.n].iter().position(|&q|q==y) {
                return Some(1<<i);
            }
            *self.dest.get_mut(self.n)?=y;
            self.n+=1;
            Some(1<<(self.n-1))
        }
        fn read(&mut self,g:&[Rec],start:usize)->Option<Piece> {
            let base=Rec::ccx(self.a,self.v,self.u);
            if *g.get(start)?!=base {return None;}
            let mut piece=Piece{start,..Default::default()};
            let (mut mix,mut shift,mut second)=(false,false,false);
            let switch=Rec::cx(self.w,self.v,NONE);
            for i in start+1..g.len().min(start+70) {
                let r=g[i];
                if !valid(r) {return None;}
                if r.kind==13 {
                    if mix || !shift {return None;}
                    if !second && r==Rec::ccx(self.a,self.w,self.u) {
                        second=true;
                    } else if second && r==base && *g.get(i+1)?==switch {
                        piece.end=i+2;
                        return Some(piece);
                    } else {return None;}
                } else if r==switch && !mix && !shift {
                    shift=true;
                } else if r==Rec::cx(self.v,self.u,NONE) {
                    mix=!mix;
                } else if r.kind==8 {
                    let bit=self.bit(r.b)?;
                    if r.a==self.u {
                        if second {piece.q^=bit;} else {piece.p^=bit;}
                        if mix {piece.r^=bit; if shift {piece.s^=bit;}}
                    } else if r.a==self.v {
                        piece.r^=bit;
                        if shift {piece.s^=bit;}
                    } else if r.a==self.w {piece.s^=bit;}
                    else {return None;}
                } else {return None;}
            }
            None
        }
        fn fan(&self,x:u16,mut bits:u16,out:&mut Vec<Rec>) {
            while bits!=0 {
                out.push(Rec::cx(x,self.dest[bits.trailing_zeros() as usize],NONE));
                bits&=bits-1;
            }
        }
        fn mixed(&self,p:u16,z:u16,out:&mut Vec<Rec>) {
            self.fan(self.u,p^z,out);
            if z!=0 {
                let c=Rec::cx(self.v,self.u,NONE);
                out.push(c);
                self.fan(self.u,z,out);
                out.push(c);
            }
        }
        fn write(&self,f:Piece,delta:u16,out:&mut Vec<Rec>) -> usize {
            let (p,q)=(f.p^delta,f.q^delta);
            let (mut r,mut s)=(f.r,f.s);
            let v=Rec::ccx(self.a,self.v,self.u);
            let w=Rec::ccx(self.a,self.w,self.u);
            let shift=Rec::cx(self.w,self.v,NONE);
            let share=|z:u16| if z.count_ones()>2 {z} else {0};
            if p==q {
                if p!=0 {
                    self.fan(self.u,p,out);
                    out.push(w);
                    self.fan(self.u,p,out);
                    out.push(w);
                }
                self.fan(self.v,r,out);
                self.fan(self.w,s,out);
                return if p==0 {0} else {2};
            }
            if p!=0 {
                let z=share(p & r & !s);
                r^=z;
                out.push(v);
                self.mixed(p,z,out);
            }
            if q==0 {
                out.push(v);
                self.fan(self.v,r,out);
                self.fan(self.w,s,out);
                return 2;
            }
            let z=share(q & r & s);
            r^=z;
            s^=z;
            self.fan(self.v,r & !s,out);
            self.fan(self.w,s & !r,out);
            out.push(shift);
            self.fan(self.v,r & s,out);
            out.push(if p==0 {v} else {w});
            self.mixed(q,z,out);
            out.push(v);
            out.push(shift);
            2+usize::from(p!=0)
        }
        // Gaps 0 and 2 each change w by d. Gap 1 flips d once.
        // Hence w0+w1+w2+w3=1. No gap may consume an output value.
        fn four(&mut self,g:&[Rec],p:&mut [Piece;4])->Option<()> {
            let d=g.get(p[0].end)?.a;
            let add=Rec::cx(d,self.w,NONE);
            if d>=624 || [self.a,self.u,self.v,self.w].contains(&d) || g[p[0].end]!=add {
                return None;
            }
            for i in 1..4 {
                let start=p[i-1].end;
                let pos=(start..g.len().min(start+13)).find(|&j|g[j]==g[0])?;
                p[i]=self.read(g,pos)?;
            }
            for i in 0..3 {
                let mut parity=false;
                for &r in &g[p[i].end..p[i+1].start] {
                    if !valid(r) || [r.a,r.b,r.c].iter().any(|q|self.dest[..self.n].contains(q)) {
                        return None;
                    }
                    let z=match r.kind {6=>r.a,8=>r.b,_=>r.c};
                    if z==self.a {return None;}
                    if i==1 {
                        if z==d {
                            if r!=Rec::x(d,NONE) {return None;}
                            parity=!parity;
                        }
                    } else {
                        if z==d {return None;}
                        if z==self.w {
                            if r!=add {return None;}
                            parity=!parity;
                        }
                    }
                }
                if !parity {return None;}
            }
            Some(())
        }
    }

    // In a balanced pair v starts as f, visits f+b*w0 and f+b*w1
    // and returns to f. The second pair uses !d in place of d.
    // Therefore sum(v_i)=b, sum(w_i)=1 and sum(u+a*v_i)=a*b.
    fn balanced(g:&[Rec],stat:&mut Saved,emit:&mut impl FnMut(Rec))->Option<usize>{
        if g.len()<32 || g[1].kind!=13 || other(g[1],g[0].c).is_none() {return None;}
        let outer=g[0];
        let g=&g[1..];
        if !valid(g[0]) {return None;}
        let mut tab=Table::new(g)?;
        if outer.c!=tab.v {return None;}
        let b=other(outer,tab.w)?;
        if [tab.a,tab.u].contains(&b) {return None;}
        let mut p=[Piece::default();4];
        p[0]=tab.read(g,0)?;
        tab.four(g,&mut p)?;
        let end=p[3].end;
        if *g.get(end)?!=outer {return None;}
        let d=g[p[0].end].a;
        if b==d {return None;}
        let center=&g[p[1].end..p[2].start];
        if center.len()!=5 || center[0]!=outer || center[4]!=outer
            || center[1]!=Rec::cx(d,tab.w,NONE) || center[2]!=Rec::x(d,NONE)
            || center[3].kind!=8 || center[3].b!=tab.w {return None;}
        let step=Rec::ccx(b,d,tab.v);
        for i in [0,2] {
            let gap=&g[p[i].end..p[i+1].start];
            if gap.len()<2 || gap[0]!=Rec::cx(d,tab.w,NONE) || *gap.last()?!=step {return None;}
            if !gap[1..gap.len()-1].iter().all(|r|r.kind==8 && r.a==d &&
                ![b,d,tab.a,tab.u,tab.v,tab.w].contains(&r.b)) {return None;}
        }
        // No need to emit candidates whose exact T price loses.
        // Check operation count on the fully materialized replacements.
        let mut best=Vec::new();
        let mut candidate=Vec::with_capacity(end+2);
        let mut best_t=0;
        let mut sig=[0u16;5];
        for i in 0..4 {sig[i+1]=p[i].p^p[i].q;}
        for j in 0..5 {
            let sigma=sig[j];
            if sig[..j].contains(&sigma) {continue;}
            let mut masks=[0u16;9];
            let mut rho=[0u16;5];
            for i in 0..4 {
                masks[2*i+1]=p[i].p^sigma;
                masks[2*i+2]=p[i].q;
                if sig[i+1]==sigma {rho[i+1]=p[i].r;}
            }
            for k in 0..5 {
                let shift=rho[k];
                if rho[..k].contains(&shift) {continue;}
                let mut tiles=p;
                let mut live=[false;4];
                for i in 0..4 {
                    tiles[i].p^=sigma;
                    tiles[i].r^=shift;
                    live[i]=tiles[i].p!=tiles[i].q || tiles[i].r!=0;
                }
                let mut fixed=usize::from(sigma!=0);
                for i in [0,2] {
                    fixed+=match (live[i],live[i+1]) {
                        (true,true)=>3, (false,false)=>0, _=>2,
                    };
                }
                for h in 0..9 {
                    let delta=masks[h];
                    if masks[..h].contains(&delta) {continue;}
                    let mut price=fixed;
                    for f in &tiles {
                        price+=if f.p==delta && f.q==delta {0}
                            else if f.p==delta || f.q==delta || f.p==f.q {2} else {3};
                    }
                    if price>=18 || price+best_t>18 {continue;}
                    candidate.clear();
                    let mut t=0;
                    for i in [0,2] {
                        if i!=0 {candidate.extend_from_slice(&center[1..4]);}
                        if live[i] {candidate.push(outer);t+=1;}
                        t+=tab.write(tiles[i],delta,&mut candidate);
                        if live[i] && !live[i+1] {candidate.push(outer);t+=1;}
                        candidate.extend_from_slice(&g[p[i].end..p[i+1].start-1]);
                        if live[i+1] {candidate.push(if live[i] {step} else {outer});t+=1;}
                        t+=tab.write(tiles[i+1],delta,&mut candidate);
                        if live[i+1] {candidate.push(outer);t+=1;}
                    }
                    tab.fan(tab.a,delta,&mut candidate);
                    tab.fan(b,shift,&mut candidate);
                    if sigma!=0 {
                        // Conjugate one product by a CX fan to dirty outputs.
                        let pivot=tab.dest[sigma.trailing_zeros() as usize];
                        let rest=sigma&(sigma-1);
                        tab.fan(pivot,rest,&mut candidate);
                        candidate.push(Rec::ccx(tab.a,b,pivot));
                        tab.fan(pivot,rest,&mut candidate);
                        t+=1;
                    }
                    assert_eq!(t,price);
                    if candidate.len()>=end+2 {continue;}
                    let saved=18-t;
                    if saved>best_t || saved==best_t && candidate.len()<best.len() {
                        best_t=saved;
                        std::mem::swap(&mut best,&mut candidate);
                    }
                }
            }
        }
        if best_t==0 {return None;}
        stat.add(end+2,end+2-best.len(),best_t);
        for r in best {emit(r);}
        Some(end+2)
    }
    pub(super) struct Pass {
        pub(super) interior:bool,
        removed:u64, added:u64,
        buf:Vec<Rec>,
        saved:[Saved;1],
        out:Stats,
    }
    impl Pass {
        pub(super) fn new() -> Self {
            Self {interior:false,removed:0,added:0,buf:Vec::with_capacity(BLOCK),saved:Default::default(),out:Stats::default()}
        }
        pub(super) fn single(&mut self,g:Rec,emit:&mut impl FnMut(&[Rec])) {
            self.buf.push(g);
            if self.buf.len()==BLOCK {self.drain(BLOCK-SPAN+1,emit);}
        }

        pub(super) fn extend(&mut self,mut input:&[Rec],emit:&mut impl FnMut(&[Rec])) {
            while !input.is_empty() {
                let n=input.len().min(BLOCK-self.buf.len());
                self.buf.extend_from_slice(&input[..n]);
                input=&input[n..];
                if self.buf.len()==BLOCK {self.drain(BLOCK-SPAN+1,emit);}
            }
        }
        fn drain(&mut self,stop:usize,emit:&mut impl FnMut(&[Rec])) {
            let mut start=0;
            let mut scratch=Vec::new();
            let mut send=|part:&[Rec]| {
                if !part.is_empty() {
                    if self.interior {self.out.out_ops+=part.len() as u64;}
                    else {for r in part {CascadeEngine::account(&mut self.out,r);}}
                    emit(part);
                }
            };
            let mut i=0;
            while i<stop {
                let mut put=|g:Rec|scratch.push(g);
                let w=&self.buf[i..self.buf.len().min(i+SPAN)];
                let take='matched: {
                    if w[0].kind==13 && valid(w[0]) {
                        let n=balanced(w,&mut self.saved[0],&mut put);
                        if let Some(n)=n {break 'matched n;}
                    }
                    0
                };
                if take!=0 {
                    if self.interior {
                        self.removed+=CascadeEngine::nct_count(&self.buf[i..i+take]);
                        self.added+=CascadeEngine::nct_count(&scratch);
                    }
                    send(&self.buf[start..i]);
                    send(&scratch);
                    scratch.clear();
                    i+=take;
                    start=i;
                } else {i+=1;}
            }
            send(&self.buf[start..i]);
            self.buf.drain(..i);
        }
        pub(super) fn finish_batch(mut self,st:&mut Stats,emit:&mut impl FnMut(&[Rec])) {
            self.drain(self.buf.len(),emit);
            let mut f=self.out;
            let t=self.saved.iter().map(|s|s.t).sum::<u64>();
            let ops=self.saved.iter().map(|s|s.ops).sum::<u64>();
            if self.interior {
                f.out_ccx=st.out_ccx-self.removed+self.added;
            } else {
                assert_eq!((st.depth,st.out_hmr,st.out_ccz),(f.depth,f.out_hmr,f.out_ccz));
            }
            assert_eq!((st.out_ops,st.out_ccx),(f.out_ops+ops,f.out_ccx+t));
            eprintln!("cx_r7 [balanced] {:?}",self.saved);
            st.out_ops=f.out_ops;
            st.out_ccx=f.out_ccx;
            if !self.interior {st.max_q=f.max_q;st.max_bit=f.max_bit;}
        }
        #[allow(dead_code)]
        pub(super) fn push(&mut self,r:Rec,emit:&mut impl FnMut(Rec)){
            self.single(r,&mut |a|a.iter().copied().for_each(&mut *emit));
        }
        #[allow(dead_code)]
        pub(super) fn finish(self,st:&mut Stats,emit:&mut impl FnMut(Rec)){
            self.finish_batch(st,&mut |a|a.iter().copied().for_each(&mut *emit));
        }
    }
}

/// Opt-in carry cancellation, restored-control ladders and table synthesis.
mod cx_r8 {
    use super::{Rec, Stats, CascadeEngine, NONE};
    const BLOCK: usize = 16384;
    const SPAN: usize = 4096;


    fn valid(g: Rec) -> bool {
        g.cond == NONE && match g.kind {
            6 => g.a < 624,
            8 => g.a < 624 && g.b < 624 && g.a != g.b,
            13 => g.a < 624 && g.b < 624 && g.c < 624
                && g.a != g.b && g.a != g.c && g.b != g.c,
            _ => false,
        }
    }

    fn other(r: Rec, q: u16) -> Option<u16> {
        if r.a == q { Some(r.b) } else if r.b == q { Some(r.a) } else { None }
    }

    #[derive(Default,Debug)]
    struct Saved { hits:u64, ops:u64, t:u64, longest:usize, beyond24:u64 }
    impl Saved {
        fn add(&mut self,n:usize,ops:usize,t:usize) {
            assert!(ops > 0 && t > 0);
            self.hits+=1;
            self.ops+=ops as u64;
            self.t+=t as u64;
            self.longest=self.longest.max(n);
            self.beyond24+=u64::from(n>24);
        }
    }

    // W(x,y,z) commutes with y ^= d*(1+x). Pair each pulse
    // with its matching fanout, then commute W through the gap.
    fn carry(w:&[Rec],stat:&mut Saved,emit:&mut impl FnMut(Rec))->Option<usize> {
        if w.len()<8 || w[1].kind!=13 || w[2].kind!=13 || w[3].kind!=13 {return None;}
        let x=other(w[0],w[1].c)?;
        let d=other(w[1],x)?;
        if w[2].c!=x || other(w[2],w[3].c).is_none() {return None;}
        let mut used=[false;624];
        used[w[0].c as usize]=true;
        let mut prev=w[0].c;
        let mut n=0;
        while 2*n+1<w.len() {
            let (g,p)=(w[2*n],w[2*n+1]);
            if g.kind!=13 || p.kind!=13 || g.c!=prev {break;}
            let Some(q)=other(g,p.c) else {break};
            if other(p,q)!=Some(d) {break;}
            if !valid(g) || !valid(p) || used[q as usize] || used[p.c as usize] {return None;}
            used[q as usize]=true;
            used[p.c as usize]=true;
            prev=q;
            n+=1;
        }
        if n<2 || used[d as usize] {return None;}
        let mut j=2*n;
        // Optional separate low bit pulse.
        if w.get(j)?.kind==13 {
            let r=w[j];
            if !valid(r) || other(r,d).is_none() || [r.a,r.b,r.c].iter().any(|&q|used[q as usize]) {return None;}
            if *w.get(j+1)?!=Rec::cx(d,r.c,NONE) {return None;}
            j+=2;
        }
        for i in (0..n).rev() {
            if *w.get(j)?!=Rec::cx(d,w[2*i+1].c,NONE) {return None;}
            j+=1;
        }
        while *w.get(j)?!=w[2*n-2] {
            let r=w[j];
            if !valid(r) || used[r.a as usize] || r.kind!=6 && used[r.b as usize]
                || r.kind==13 && used[r.c as usize] {return None;}
            j+=1;
        }
        for i in 0..n {
            if *w.get(j+i)?!=w[2*(n-i-1)] {return None;}
        }
        stat.add(j+n,2*n,2*n);
        for i in 0..n {emit(w[2*i+1]);}
        for &r in &w[2*n..j] {emit(r);}
        Some(j+n)
    }

    // Wide ladders with temporary control writes in the gap.
    const EMPTY: Rec = Rec {kind:0, a:NONE, b:NONE, c:NONE, cond:NONE};
    const MAX: usize = 144;

    #[derive(Default,Clone,Copy)]
    struct Mask([u64;10]);
    impl Mask {
        fn has(&self, q: u16) -> bool { self.0[q as usize/64] >> (q%64) & 1 != 0 }
        fn mark(&mut self, q: u16) { self.0[q as usize/64] |= 1 << (q%64); }
        fn flip(&mut self, q: u16) { self.0[q as usize/64] ^= 1 << (q%64); }
        fn fresh(&mut self, q: u16) -> bool {
            if self.has(q) {return false;}
            self.flip(q);
            true
        }
    }

    // Logical controls may be permuted, and each ladder restores any
    // distinct dirty work pool. A full word commutes with every rung.
    struct Ladder {
        m:usize,
        end:usize,
        ctrl:[u16;MAX+1],
        work:[u16;MAX],
        flips:[Rec;MAX],
        nx:usize,
        tap:usize,
    }
    fn parse(w:&[Rec]) -> Option<Ladder> {
        if w.len()<4 || w[0].kind!=13 || w[1].kind==8 {return None;}
        if w[1].kind==13 && other(w[1],w[0].c).is_some()==other(w[0],w[1].c).is_some() {
            return None;
        }
        let mut read=Mask::default();
        let mut r=[EMPTY;4*MAX];
        let mut l=Ladder{m:0,end:0,ctrl:[NONE;MAX+1],work:[NONE;MAX],flips:[EMPTY;MAX],nx:0,tap:0};
        let mut taps=[0;2];
        let mut nt=0;
        let mut tap:Option<Rec>=None;
        let mut n=0;
        let mut prev_up=false;
        let mut turn=0;
        let mut period=0;
        for &g in w.iter().take(4*(MAX-1)+MAX+2) {
            if !valid(g) {return None;}
            l.end+=1;
            if g.kind==6 {
                if tap.is_some_and(|v|v.a==g.a) {return None;}
                if read.has(g.a) {return None;}
                *l.flips.get_mut(l.nx)?=g;
                l.nx+=1;
                continue;
            }
            if g.kind==8 {
                if n==0 || nt==2 || g.a!=r[n-1].c || tap.is_some() && tap!=Some(g) {return None;}
                taps[nt]=n-1;
                nt+=1;
                tap=Some(g);
                continue;
            }
            if g.kind!=13 || n==4*(MAX-1) {return None;}
            if n>0 {
                let p=r[n-1];
                let up=other(g,p.c).is_some();
                if up==other(p,g.c).is_some() {return None;}
                if n>=2 && up!=prev_up {
                    if turn==0 {turn=n;}
                    else if period==0 {period=2*(n-turn);}
                }
                prev_up=up;
            }
            read.mark(g.a);
            read.mark(g.b);
            r[n]=g;
            n+=1;
            if period==0 || n<2*period {continue;}
            let h=period;
            if n!=2*h || r[..h]!=r[h..n] {return None;}
            let m=h/2+1;
            for k in 0..h {
                let at=|i:usize|r[(i+k)%h];
                if other(at(1),at(0).c).is_none() || other(at(h-1),at(0).c).is_none() {
                    continue;
                }
                let mut seen=Mask::default();
                l.ctrl[0]=at(0).a;
                l.ctrl[1]=at(0).b;
                l.work[0]=at(0).c;
                seen.mark(l.ctrl[0]);
                seen.mark(l.ctrl[1]);
                seen.mark(l.work[0]);
                for i in 1..m {
                    let g=at(i);
                    if i<m-1 && at(h-i)!=g {return None;}
                    let q=other(g,at(i-1).c)?;
                    if !seen.fresh(q) || !seen.fresh(g.c) {return None;}
                    l.ctrl[i+1]=q;
                    l.work[i]=g.c;
                }
                if let Some(g)=tap {
                    if nt!=2 || taps[0]+h!=taps[1] || g.b!=l.work[m-1] {return None;}
                    let i=(taps[0]+h-k)%h;
                    if i==0 || i>=m-1 {return None;}
                    l.tap=i;
                }
                l.m=m;
                return Some(l);
            }
            return None;
        }
        None
    }

    fn exchange(a:&Ladder,b:&Ladder,touched:Mask,mut written:Mask)
        -> Option<(usize,[u16;MAX+1],[u16;MAX])> {
        for g in &b.flips[..b.nx] {written.mark(g.a);}
        let mut controls=[NONE;MAX+1];
        let mut work=[NONE;MAX];
        let mut common=0;
        for &q in &a.ctrl[..=a.m] {
            if !written.has(q) && b.ctrl[..=b.m].contains(&q) {
                controls[common]=q;
                common+=1;
            }
        }
        if common<2 {return None;}
        let limit=(common-1).min(a.m.min(b.m)-1);
        let mut k=0;
        for (p,other) in [(a,b),(b,a)] {
            for &q in &p.work[..p.m-1] {
                if touched.has(q) || b.flips[..b.nx].iter().any(|g|g.a==q)
                    || other.ctrl[..=other.m].contains(&q) || q==other.work[other.m-1]
                    || work[..k].contains(&q) {continue;}
                work[k]=q;
                k+=1;
                if k==limit {return Some((k,controls,work));}
            }
        }
        if k==0 {None} else {Some((k,controls,work))}
    }

    // Select identical lower rungs first. Keep the old target as the
    // last rung. Complete each suffix with its own unused labels.
    fn reduced(l:&Ladder,k:usize,mut ctrl:[u16;MAX+1],mut work:[u16;MAX],
               emit:&mut impl FnMut(Rec)) {
        let mut i=k+1;
        for &q in &l.ctrl[..=l.m] {
            if !ctrl[..=k].contains(&q) {ctrl[i]=q;i+=1;}
        }
        i=k;
        for &q in &l.work[..l.m-1] {
            if i==l.m-1 {break;}
            if !work[..k].contains(&q) {work[i]=q;i+=1;}
        }
        work[l.m-1]=l.work[l.m-1];
        let rung=|i:usize|Rec::ccx(if i==0 {ctrl[0]} else {work[i-1]},ctrl[i+1],work[i]);
        for side in 0..2 {
            if side==1 {
                for i in (1..k).rev() {emit(rung(i));}
                for i in 0..k {emit(rung(i));}
            }
            for i in k..l.m {emit(rung(i));}
            for i in (k..l.m-1).rev() {emit(rung(i));}
        }
    }


    // Two CX taps immediately after the same ascending rung
    // contribute a shorter prefix product to the final target.
    fn prefix(l:&Ladder,emit:&mut impl FnMut(Rec)) {
        let k=l.tap;
        if k==0 {return;}
        for _ in 0..2 {
            emit(Rec::ccx(l.ctrl[0],l.ctrl[1],l.work[0]));
            for i in 1..k {emit(Rec::ccx(l.work[i-1],l.ctrl[i+1],l.work[i]));}
            emit(Rec::ccx(l.work[k-1],l.ctrl[k+1],l.work[l.m-1]));
            for i in (1..k).rev() {emit(Rec::ccx(l.work[i-1],l.ctrl[i+1],l.work[i]));}
        }
    }
    // A restored control can be reused even if the gap wrote it.
    // The top index names an exact wire value. Pop only for the
    // same XOR term at identical control versions. No hash equality.
    #[derive(Clone,Copy)]
    struct Change { pred:u16, av:u16, bv:u16 }
    fn starts(w:&[Rec])->bool {
        if w.len()<12 || w[0].kind!=13 {return false;}
        let mut j=1;
        let mut q=w[0].c;
        for _ in 1..4 {
            if w[j].kind==6 {j+=1;}
            if w[j].kind!=13 || other(w[j],q).is_none() {return false;}
            q=w[j].c;
            j+=1;
        }
        true
    }
    // Positions of the non-linear gates in this drain. In a matching
    // window the first two direction changes fix the period. Precheck
    // the repeated first rung before constructing the full ladder.
    fn index(buf:&[Rec])->Vec<(usize,Ladder)> {
        let mut pos=Vec::with_capacity(buf.len()/2);
        for (i,g) in buf.iter().enumerate() {
            if g.kind==13 {pos.push(i as u16);}
        }
        let mut raw=Vec::new();
        let mut first=0;
        let mut second=0;
        let mut prev=false;
        for j in (0..pos.len().saturating_sub(1)).rev() {
            let i=pos[j] as usize;
            let g=buf[i];
            let up=other(buf[pos[j+1] as usize],g.c).is_some();
            // A change between links j->j+1 and j+1->j+2
            // is detected on reading CCX number j+2.
            if j+2<pos.len() && up!=prev {second=first;first=j+2;}
            prev=up;
            if second==0 {continue;}
            let h=2*(second-first);
            if h>2*(MAX-1) || j+2*h>pos.len() || second>=j+2*h {continue;}
            if buf[pos[j+h] as usize]!=g {continue;}
            let w=&buf[i..];
            if !starts(w) {continue;}
            raw.push(i);
        }
        let mut out=Vec::new();
        if raw.is_empty() {return out;}
        // The previous-rung guard is waived only for B placed
        // immediately after A. Include those ends before filtering.
        let mut ends=vec![false;buf.len()+1];
        for i in raw.into_iter().rev() {
            let start=i==0 || buf[i-1].kind!=13 || other(buf[i],buf[i-1].c).is_none();
            if !start && !ends[i] {continue;}
            if let Some(l)=parse(&buf[i..]) {
                if start && l.m>=5 {ends[i+l.end]=true;}
                out.push((i,l));
            }
        }
        out
    }
    fn restored(w:&[Rec],list:&[(usize,Ladder)],stat:&mut Saved,emit:&mut impl FnMut(Rec))->Option<usize>{
        let (at,a)=list.first()?;
        if a.end>w.len() || a.m<5 {return None;}
        let mut cursor=1;
        while cursor<list.len() && list[cursor].0<at+a.end {cursor+=1;}
        if cursor==list.len() || list[cursor].0-at+12>w.len() {return None;}
        let mut touched=Mask::default();
        let mut written=Mask::default();
        let mut top=[0u16;624];
        let mut changes=Vec::<Change>::new();
        let mut budget=24;

        let mut done=a.end;
        for (start,b) in &list[cursor..] {
            let i=start-at;
            if i+12>w.len() {break;}
            if i+b.end>w.len() {continue;}
            if i!=a.end && w[i-1].kind==13 && other(w[i],w[i-1].c).is_some() {continue;}
            if budget==0 {break;}
            budget-=1;
            // Failed control-intersection trials must still consume
            // their original budget. Defer gap work until needed.
            let need=a.tap+b.tap+3;
            if need>a.m.min(b.m) || a.ctrl[..=a.m].iter().filter(|&&q|b.ctrl[..=b.m].contains(&q)).take(need).count()<need {continue;}
            for i in done..i {
                let g=w[i];
                if !valid(g) {return None;}
                touched.mark(g.a);
                if g.kind!=6 {touched.mark(g.b);}
                if g.kind==13 {touched.mark(g.c);}
                let z=match g.kind {6=>g.a,8=>g.b,_=>g.c};
                let pred=top[z as usize];
                let av=if g.kind!=6 {top[g.a as usize]} else {0};
                let bv=if g.kind==13 {top[g.b as usize]} else {0};
                let mut next=(changes.len()+1) as u16;
                if pred!=0 && w[a.end+pred as usize-1]==g {
                    let old=changes[pred as usize-1];
                    if av==old.av && bv==old.bv {next=old.pred;}
                }
                changes.push(Change{pred,av,bv});
                top[z as usize]=next;
                if (pred==0)!=(next==0) {written.flip(z);}
            }
            done=i;
            if let Some((k,c,d))=exchange(a,b,touched,written) {
                let price=4*(a.tap+b.tap);
                if 4*k-2>price+4 {
                    for &g in &a.flips[..a.nx] {emit(g);}
                    prefix(a,emit);
                    reduced(a,k,c,d,emit);
                    for &g in &w[a.end..i] {emit(g);}
                    for &g in &b.flips[..b.nx] {emit(g);}
                    reduced(b,k,c,d,emit);
                    prefix(b,emit);
                    let extra=2*(usize::from(a.tap>0)+usize::from(b.tap>0));
                    stat.add(i+b.end,4*k-2-price+extra,4*k-2-price);
                    return Some(i+b.end);
                }
            }
        }
        None
    }

    // Seven independent bits represented by their complete truth tables,
    // plus a linear bit for each dirty output. No products of outputs.
    #[derive(Default,Clone,Copy,PartialEq,Eq)]
    struct Form { bits:u128, linear:u16 }
    const fn variables()->[u128;7] {
        let mut v=[0;7];
        let mut k=0;
        while k<128 {
            let mut i=0;
            while i<7 {v[i]|=(((k>>i)&1) as u128)<<k;i+=1;}
            k+=1;
        }
        v
    }
    struct Table {
        slot:[u8;624],
        labels:[u16;23],
        n:usize,
    }
    impl Table {
        fn index(&mut self,q:u16)->Option<usize> {
            let slot=self.slot.get_mut(q as usize)?;
            if *slot!=255 {return Some(*slot as usize);}
            *self.labels.get_mut(self.n)?=q;
            *slot=self.n as u8;
            self.n+=1;
            Some(self.n-1)
        }
        fn signature(&mut self,g:&[Rec])->Option<[Form;23]> {
            const INPUT:[u128;7]=variables();
            let mut q=[Form::default();23];
            for i in 0..7 {q[i].bits=INPUT[i];}
            for i in 7..23 {q[i].linear=1<<(i-7);}
            for &r in g {
                if !valid(r) {return None;}
                let i=self.index(r.a)?;
                if r.kind==6 {q[i].bits^=!0;continue;}
                let j=self.index(r.b)?;
                if r.kind==8 {
                    q[j].bits^=q[i].bits;
                    q[j].linear^=q[i].linear;
                } else {
                    if q[i].linear!=0 || q[j].linear!=0 {return None;}
                    q[self.index(r.c)?].bits^=q[i].bits&q[j].bits;
                }
            }
            Some(q)
        }
        fn inject(&self,a:u16,b:u16,mut mask:u16,out:&mut Vec<Rec>) {
            if mask==0 {return;}
            let pivot=self.labels[7+mask.trailing_zeros() as usize];
            if b!=NONE {mask&=mask-1;}
            let fan=|mut bits:u16,out:&mut Vec<Rec>| {
                while bits!=0 {
                    let z=self.labels[7+bits.trailing_zeros() as usize];
                    out.push(Rec::cx(if b!=NONE {pivot} else {a},z,NONE));
                    bits&=bits-1;
                }
            };
            fan(mask,out);
            if b!=NONE {out.push(Rec::ccx(a,b,pivot));fan(mask,out);}
        }
        fn synth(&self,m:&[u16;128],omit:usize,shift:usize,max_t:usize)->Option<Vec<Rec>> {
            let [a,b,d,e,u,v,w]=self.labels[..7].try_into().unwrap();
            // Three corners of the square v+b*(w+i*d+j*e).
            let path=[omit^1,omit^3,omit^2];
            let corners=|x:u16,y:u16,z:u16| {
                let h=[x^y^z,y,z,0];
                path.map(|p|h[p]^h[omit])
            };
            let [p,q,r]=corners(m[16],m[7],m[11]);
            let [x,y,z]=corners(m[32],m[6],m[10]);
            let mut masks=[p,q,r,m[3],m[65],m[5],m[9],m[1],m[2],m[4],m[8],m[16],m[64],x,y,z];
            // Invertible row operations preserve each nonzero mask.
            if 4+masks[..7].iter().filter(|&&m|m!=0).count()>max_t {return None;}
            let mut constant=m[0];
            let mut ops=Vec::with_capacity(96);
            let mut row=[0u32;16];
            let size=self.n-7;
            for (j,&mask) in masks.iter().enumerate() {
                let flag=(if j<7 {65537} else {1})<<j;
                let mut bits=mask;
                while bits!=0 {
                    row[bits.trailing_zeros() as usize]|=flag;
                    bits&=bits-1;
                }
            }
            // The cost of a nonlinear mask of weight k is 2*k-1.
            // Cache all row gains. Each step changes one row only.
            let mut gains=[0u32;16];
            let mut weights=row.map(u32::count_ones);
            let mut dirty=(1u32<<size)-1;
            while dirty!=0 {
                let mut best=0u32;
                for i in 0..size {
                    if dirty>>i&1!=0 {
                        let mut entry=0;
                        if weights[i]>2 {
                            for j in 0..size {
                                if i==j {continue;}
                                let g=weights[i].saturating_sub((row[i]^row[j]).count_ones());
                                if g>2 {entry=entry.max((g<<8)|(255-(16*i+j) as u32));}
                            }
                        }
                        gains[i]=entry;
                    }
                    best=best.max(gains[i]);
                }
                if best==0 {break;}
                let i=15-(best as usize>>4&15);
                let j=15-(best as usize&15);
                row[i]^=row[j];
                weights[i]=row[i].count_ones();
                dirty=1<<i;
                for k in 0..size {
                    if k==i {continue;}
                    if gains[k]!=0 && 15-(gains[k] as usize&15)==i {dirty|=1<<k;continue;}
                    let g=weights[k].saturating_sub((row[k]^row[i]).count_ones());
                    if g>2 {gains[k]=gains[k].max((g<<8)|(255-(16*k+i) as u32));}
                }
                constant^=((constant>>j)&1)<<i;
                ops.push(Rec::cx(self.labels[7+j],self.labels[7+i],NONE));
                for mask in &mut masks {*mask^=((*mask>>j)&1)<<i;}
            }
            let n=ops.len();
            for i in 0..size {
                if constant>>i&1!=0 {ops.push(Rec::x(self.labels[7+i],NONE));}
            }
            for (i,ctrl) in [a,b,d,e,u,w].into_iter().enumerate() {
                self.inject(ctrl,NONE,masks[i+7],&mut ops);
            }
            for (i,ctrl) in [b,w,d,e].into_iter().enumerate() {
                self.inject(a,ctrl,masks[i+3],&mut ops);
            }
            let adjust=|k:usize,ops:&mut Vec<Rec>| {
                if k&1!=0 {ops.push(Rec::cx(d,w,NONE));}
                if k&2!=0 {ops.push(Rec::cx(e,w,NONE));}
            };
            adjust(path[0],&mut ops);
            ops.push(Rec::ccx(b,w,v));
            for i in 0..3 {
                if i>0 {
                    let ctrl=if path[i]^path[i-1]==1 {d} else {e};
                    ops.push(Rec::ccx(b,ctrl,v));
                }
                self.inject(v,NONE,masks[i+13],&mut ops);
                self.inject(a,v,masks[i],&mut ops);
            }
            adjust(path[0]^path[2],&mut ops);
            ops.push(Rec::ccx(b,w,v));
            adjust(path[2]^shift,&mut ops);
            ops.push(Rec::x(d,NONE));
            for i in (0..n).rev() {ops.push(ops[i]);}
            Some(ops)
        }
    }

    fn table(w:&[Rec],mid:usize,stat:&mut Saved,emit:&mut impl FnMut(Rec))->Option<usize>{
        if mid<3 || mid>128 || w[mid].kind!=6 || w[mid+1].kind!=8 {return None;}
        let d=w[mid].a;
        let e=w[mid+1].a;
        let z=w[mid+1].b;
        if d<3 || d>=624 || e!=d-1 || z>=624 || z==d || z==e {return None;}
        let mark=Rec::cx(d,z,NONE);
        if w[mid-1]!=mark {return None;}
        let start=usize::from(w[0]==Rec::ccx(d,e,z));
        if start==0 && w[0]!=w[mid+1] {return None;}
        let end=(mid+2..w.len().min(160)).filter(|&j|w[j]==mark).nth(1)?+1;
        let g=&w[start..end];
        let a=d-3;
        let b=d-2;
        let find=|x,y|g.iter().find(|r|r.kind==13 && other(**r,x)==Some(y)).map(|r|r.c);
        let v=find(b,z)?;
        let u=find(a,v)?;
        let mut t=Table{slot:[255;624],labels:[NONE;23],n:0};
        for q in [a,b,d,e,u,v,z] {t.index(q)?;}
        if t.n!=7 {return None;}
        let sig=t.signature(g)?;
        let mut m=[0u16;128];
        for i in 7..t.n {
            const INPUT:[u128;7]=variables();
            let mut p=sig[i].bits;
            for j in 0..7 {p^=(p<<(1<<j))&INPUT[j];}
            while p!=0 {m[p.trailing_zeros() as usize]|=1<<(i-7);p&=p-1;}
        }
        const W:u128=variables()[6];
        let shift=if sig[6].bits==W {0} else {2};
        let price=|s:&[Rec]|s.iter().filter(|r|r.kind==13).count();
        let cost=price(g);
        let mut best=None;
        let mut bound=(cost,g.len());
        for omit in 0..4 {
            let Some(candidate)=t.synth(&m,omit,shift,bound.0.min(cost.saturating_sub(1))) else {continue};
            let key=(price(&candidate),candidate.len());
            if key<bound && key.0<cost && key.1<g.len() {
                bound=key;
                best=Some(candidate);
            }
        }
        let out=best?;
        // Exact equality on all assignments and all dirty output columns.
        if t.signature(&out)?!=sig {return None;}
        stat.add(end,g.len()-out.len(),cost-bound.0);
        if start==1 {emit(w[0]);}
        for r in out {emit(r);}
        Some(end)
    }


    pub(super) struct Pass {
        pub(super) interior:bool,
        removed:u64, added:u64,
        buf:Vec<Rec>,
        previous:Rec,
        saved:[Saved;3],
        out:Stats,
    }
    impl Pass {
        pub(super) fn new() -> Self {
            Self {interior:false,removed:0,added:0,buf:Vec::with_capacity(BLOCK),previous:EMPTY,saved:Default::default(),out:Stats::default()}
        }
        pub(super) fn single(&mut self,g:Rec,emit:&mut impl FnMut(&[Rec])) {
            self.buf.push(g);
            if self.buf.len()==BLOCK {self.drain(BLOCK-SPAN+1,emit);}
        }

        pub(super) fn extend(&mut self,mut input:&[Rec],emit:&mut impl FnMut(&[Rec])) {
            while !input.is_empty() {
                let n=input.len().min(BLOCK-self.buf.len());
                self.buf.extend_from_slice(&input[..n]);
                input=&input[n..];
                if self.buf.len()==BLOCK {self.drain(BLOCK-SPAN+1,emit);}
            }
        }
        fn drain(&mut self,stop:usize,emit:&mut impl FnMut(&[Rec])) {
            let mut start=0;
            let mut scratch=Vec::new();
            let mut send=|part:&[Rec]| {
                if !part.is_empty() {
                    if self.interior {self.out.out_ops+=part.len() as u64;}
                    else {for r in part {CascadeEngine::account(&mut self.out,r);}}
                    emit(part);
                }
            };
            let list=index(&self.buf);
            let mut cursor=0;
            let mut i=0;
            let mut anchor=0;
            while i<stop {
                let mut put=|g:Rec|scratch.push(g);
                let prev=if i>0 {self.buf[i-1]} else {self.previous};
                while cursor<list.len() && list[cursor].0<i {cursor+=1;}
                let w=&self.buf[i..self.buf.len().min(i+SPAN)];
                let take='matched: {
                    if w[0].kind==13 && valid(w[0]) {
                        let n=carry(w,&mut self.saved[0],&mut put)
                            .or_else(|| {
                                if cursor==list.len() || list[cursor].0!=i || prev.kind==13 && other(w[0],prev.c).is_some() {return None;}
                                restored(w,&list[cursor..],&mut self.saved[1],&mut put)
                            });
                        if let Some(n)=n {break 'matched n;}
                    }
                    if anchor<=i {
                        anchor=i+1;
                        while anchor+1<self.buf.len() && self.buf[anchor].kind!=6 {anchor+=1;}
                    }
                    if anchor+1<self.buf.len() && anchor-i<=128 {
                        if let Some(n)=table(w,anchor-i,&mut self.saved[2],&mut put) {break 'matched n;}
                    }
                    0
                };
                if take!=0 {
                    if self.interior {
                        self.removed+=CascadeEngine::nct_count(&self.buf[i..i+take]);
                        self.added+=CascadeEngine::nct_count(&scratch);
                    }
                    send(&self.buf[start..i]);
                    send(&scratch);
                    scratch.clear();
                    i+=take;
                    start=i;
                } else {i+=1;}
            }
            if i!=0 {self.previous=self.buf[i-1];}
            send(&self.buf[start..i]);
            self.buf.drain(..i);
        }
        pub(super) fn finish_batch(mut self,st:&mut Stats,emit:&mut impl FnMut(&[Rec])) {
            self.drain(self.buf.len(),emit);
            let mut f=self.out;
            let t=self.saved.iter().map(|s|s.t).sum::<u64>();
            let ops=self.saved.iter().map(|s|s.ops).sum::<u64>();
            if self.interior {
                f.out_ccx=st.out_ccx-self.removed+self.added;
            } else {
                assert_eq!((st.depth,st.out_hmr,st.out_ccz),(f.depth,f.out_hmr,f.out_ccz));
            }
            assert_eq!((st.out_ops,st.out_ccx),(f.out_ops+ops,f.out_ccx+t));
            eprintln!("cx_r8 [carry, restored, table] {:?}",self.saved);
            st.out_ops=f.out_ops;
            st.out_ccx=f.out_ccx;
            if !self.interior {st.max_q=f.max_q;st.max_bit=f.max_bit;}
        }
        #[allow(dead_code)]
        pub(super) fn push(&mut self,r:Rec,emit:&mut impl FnMut(Rec)){
            self.single(r,&mut |a|a.iter().copied().for_each(&mut *emit));
        }
        #[allow(dead_code)]
        pub(super) fn finish(self,st:&mut Stats,emit:&mut impl FnMut(Rec)){
            self.finish_batch(st,&mut |a|a.iter().copied().for_each(&mut *emit));
        }
    }
}

/// R9 strictly reduces both counts unless the additional trade flag is set.
mod cx_r9 {
    use super::{Rec, Stats, CascadeEngine, NONE};
    const BLOCK: usize = 8192;
    const SPAN: usize = 2304;
    const MAX: usize = 192;

    fn valid(g: Rec) -> bool {
        g.cond == NONE && match g.kind {
            6 => g.a < 624,
            8 => g.a < 624 && g.b < 624 && g.a != g.b,
            13 => g.a < 624 && g.b < 624 && g.c < 624
                && g.a < g.b && g.a != g.c && g.b != g.c,
            _ => false,
        }
    }

    fn other(r: Rec, q: u16) -> Option<u16> {
        if r.a == q { Some(r.b) } else if r.b == q { Some(r.a) } else { None }
    }

    #[derive(Default,Clone,Copy)]
    struct Mask([u64;10]);
    impl Mask {
        fn has(&self, q: u16) -> bool { self.0[q as usize/64] >> (q%64) & 1 != 0 }
        fn flip(&mut self, q: u16) { self.0[q as usize/64] ^= 1 << (q%64); }
        fn fresh(&mut self, q: u16) -> bool {
            if self.has(q) {return false;}
            self.flip(q);
            true
        }
    }

    // Truth tables on seven address bits. All other wires are
    // represented as affine functions of independent entry variables.
    const fn inputs()->[u128;7] {
        let mut table=[0u128;7];
        let mut i=0;
        while i<128 {
            let mut j=0;
            while j<7 {table[j]|=(((i>>j)&1) as u128)<<i;j+=1;}
            i+=1;
        }
        table
    }
    fn anf(mut v:u128)->u128 {
        const IN:[u128;7]=inputs();
        for j in 0..7 {v^=(v<<(1<<j))&IN[j];}
        v
    }
    // Exact borrowed-bit multi-control toggle through degree four.
    fn product(q:&[u16],y:u16,work:&[u16],o:&mut Vec<Rec>) {
        match q.len() {
            0=>o.push(Rec::x(y,NONE)),
            1=>o.push(Rec::cx(q[0],y,NONE)),
            2=>o.push(Rec::ccx(q[0],q[1],y)),
            3|4=>{
                for _ in 0..2 {
                    o.push(Rec::ccx(q[0],q[1],work[0]));
                    if q.len()==3 {o.push(Rec::ccx(work[0],q[2],y));}
                    else {
                        o.push(Rec::ccx(work[0],q[2],work[1]));
                        o.push(Rec::ccx(work[1],q[3],y));
                        o.push(Rec::ccx(work[0],q[2],work[1]));
                    }
                }
            }
            _=>unreachable!()
        }
    }
    struct Rom {
        x:[u16;7],y:[u16;6],work:[u16;4],
        mask:[u16;128],
    }
    impl Rom {
        fn inject(&self,a:u16,b:u16,mut mask:u16,o:&mut Vec<Rec>){
            if mask==0 {return;}
            let pivot=self.y[mask.trailing_zeros() as usize];
            if b!=NONE {mask&=mask-1;}
            let fan=|mut bits:u16,o:&mut Vec<Rec>|{
                while bits!=0 {
                    let y=self.y[bits.trailing_zeros() as usize];
                    if b!=NONE {o.push(Rec::cx(pivot,y,NONE));}
                    else if a!=NONE {o.push(Rec::cx(a,y,NONE));}
                    else {o.push(Rec::x(y,NONE));}
                    bits&=bits-1;
                }
            };
            fan(mask,o);
            if b!=NONE {o.push(Rec::ccx(a,b,pivot));fan(mask,o);}
        }
        fn power(&self,k:usize,y:u16,w:&[u16],o:&mut Vec<Rec>){
            let mut q=[NONE;4];let mut n=0;
            for i in 0..7 {if k>>i&1!=0 {q[n]=self.x[i];n+=1;}}
            product(&q[..n],y,w,o);
        }
        fn translate(&self,o:&mut Vec<Rec>){
            let high=[3,5,6,7];
            // Constant and products linear in each half.
            for h in [0usize,1,2,4] {for l in [0usize,8,16,32,64] {
                let a=if h==0 {NONE} else {self.x[h.trailing_zeros() as usize]};
                let b=if l==0 {NONE} else {self.x[l.trailing_zeros() as usize]};
                let m=self.mask[h+l];
                if a==NONE {self.inject(b,NONE,m,o);} else {self.inject(a,b,m,o);}
            }}
            for stage in 0..2 {
                // Visit the four high products first at their arbitrary
                // offsets and then offset XOR product. Restore at exit.
                for (i,&h) in high.iter().enumerate() {
                    let u=self.work[i];
                    self.inject(u,NONE,self.mask[h],o);
                    for j in 3..7 {self.inject(u,self.x[j],self.mask[h+(1<<j)],o);}
                }
                for l in 1usize..16 {
                    if l.count_ones()<2 {continue;}
                    let k=l*8;
                    // The temporary low product can borrow an address
                    // bit from the other half, different on each visit.
                    let v=self.x[stage];
                    for _ in 0..2 {
                        self.power(k,v,&self.work,o);
                        for (i,&h) in high.iter().enumerate() {
                            self.inject(v,self.work[i],self.mask[h+k],o);
                        }
                        if stage==0 {
                            self.inject(v,NONE,self.mask[k],o);
                            self.inject(v,self.x[1],self.mask[2+k],o);
                            self.inject(v,self.x[2],self.mask[4+k],o);
                        } else {self.inject(v,self.x[0],self.mask[1+k],o);}
                    }
                }
                for (i,&h) in high.iter().enumerate() {
                    self.power(h,self.work[i],&self.x[3..],o);
                }
            }
        }
    }
    fn rom(w:&[Rec],trade:bool,s:&mut Saved,emit:&mut impl FnMut(Rec))->Option<usize>{
        if w.len()<960 || !matches!(w[1].kind,6|8) || !matches!(w[2].kind,6|8) {return None;}
        let start=(3..=8).find(|&i|w[i].kind==13)?;
        if w[start+1].kind!=13 && w[start+3].kind!=13 {return None;}
        let mut lo=NONE;
        let mut hi=0;
        let mut far=0;
        let mut mid=NONE;
        let mut count=0;
        for (i,&r) in w[..544].iter().enumerate() {
            if r.kind==13 {
                if !valid(r) {return None;}
                lo=lo.min(r.a);hi=hi.max(r.a);
                if hi-lo>6 {return None;}
                far=far.max(r.b.max(r.c));
                count+=1;
            }
            if i==31 && count<12 {return None;}
        }
        if count<300 || hi-lo!=6 || far<lo+18 {return None;}
        for &r in &w[..544] {
            if r.kind==13 {
                for q in [r.b,r.c] {if q>lo+10 {mid=mid.min(q);}}
            }
        }
        if mid==NONE || mid+5>=far {return None;}
        let x=std::array::from_fn(|i|lo+i as u16);
        let y=[lo+7,lo+8,lo+9,lo+10,far-1,far];
        let work=std::array::from_fn(|i|mid+i as u16);
        let mut index=[255u8;624];
        for (i,&q) in x.iter().chain(&y).chain(&work).enumerate(){index[q as usize]=i as u8;}
        index[mid as usize+4]=17;
        let mut f=[[0u128;12];18];
        const IN:[u128;7]=inputs();
        for i in 0..7 {f[i][0]=IN[i];}
        for i in 7..18 {f[i][i-6]=!0;}
        let mut end=0;
        let mut n=0;
        let mut seen=Mask::default();
        for &g in w {
            if !valid(g) {break;}
            let a=index[g.a as usize] as usize;
            let b=if g.kind!=6 {index[g.b as usize] as usize} else {0};
            let c=if g.kind==13 {index[g.c as usize] as usize} else {0};
            if a>=18 || b>=18 || c>=18 {break;}
            if g.kind==13 {
                if a>=7 || c<7 {break;}
                for j in 0..12 {f[c][j]^=f[a][0]&f[b][j];}
                n+=1;
            } else if g.kind==8 {
                if b<7 && a>=7 {break;}
                for j in 0..12 {f[b][j]^=f[a][j];}
            } else {f[a][0]^=!0;}
            end+=1;
            seen.fresh(g.a);
            if g.kind!=6 {seen.fresh(g.b);}
            if g.kind==13 {seen.fresh(g.c);}
        }
        if end<960 || n<600 || !x.iter().chain(&y).chain(&work).all(|&q|seen.has(q)) {return None;}
        let mut flips=vec![];
        for i in 0..7 {
            match f[i][0]^IN[i] {0=>{},u128::MAX=>flips.push(Rec::x(x[i],NONE)),_=>return None}
        }
        for i in 7..18 {f[i][i-6]^=!0;}
        let mut o=Vec::with_capacity(end);
        // Only feed old output values to other outputs. Reject cycles.
        let mut todo=63u16;
        for _ in 0..6 {
            let i=(0..6).find(|&i|todo>>i&1!=0 && (0..6).all(|j|todo>>j&1==0 || f[7+j][1+i]==0))?;
            todo^=1<<i;
            for j in 0..11 {
                let mut poly=anf(f[7+i][1+j]);
                if poly!=0 && j>=6 {return None;}
                while poly!=0 {
                    let k=poly.trailing_zeros();
                    if k.count_ones()>2 {return None;}
                    let mut q=vec![y[j]];
                    for h in 0..7 {if k>>h&1!=0 {q.push(x[h]);}}
                    product(&q,y[i],&work,&mut o);
                    poly&=poly-1;
                }
            }
        }
        let mut rom=Rom{x,y,work,mask:[0;128]};
        for i in 0..6 {
            let mut p=anf(f[i+7][0]);
            while p!=0 {rom.mask[p.trailing_zeros() as usize]|=1<<i;p&=p-1;}
        }
        rom.translate(&mut o);
        for i in 13..18 {
            if f[i][1..].iter().any(|&v|v!=0) {return None;}
            let mut p=anf(f[i][0]);
            while p!=0 {
                let k=p.trailing_zeros() as usize;
                if k.count_ones()>2 {return None;}
                rom.power(k,mid+(i-13) as u16,&[],&mut o);
                p&=p-1;
            }
        }
        o.extend(flips);
        let price=o.iter().filter(|r|r.kind==13).count();
        if price>=n {return None;}
        let t=n-price;
        let extra=(o.len()+t).saturating_sub(end);
        if o.len()>=end && (!trade || 2*extra>5*t) {return None;}
        s.add(end,t,extra,trade);
        s.ops+=end.saturating_sub(o.len()+t) as i64;
        for r in o {emit(r);}
        Some(end)
    }

    #[derive(Default,Debug)]
    struct Saved { hits:u64, ops:i64, t:u64, longest:usize }
    impl Saved {
        fn add(&mut self,n:usize,t:usize,linear:usize,trade:bool) {
            assert!(t>0 && (linear<t || trade && 2*linear<=5*t));
            self.hits+=1;
            self.ops+=t as i64-linear as i64;
            self.t+=t as u64;
            self.longest=self.longest.max(n);
        }
    }
    fn ripple(w:&[Rec],s:&mut Saved,emit:&mut impl FnMut(Rec))->Option<usize>{
        if w.len()<23 || w[0]!=w[2] || w[1].kind!=13 || !valid(w[1]) {return None;}
        let r=w[1];
        let d=r.c;
        let mut seen=Mask::default();
        for q in [r.a,r.b,r.c] {seen.flip(q);}
        let mut n=0;
        let mut reverse=false;
        while n<MAX && 4*n+2<w.len() {
            let p=w[4*n];
            if p.kind!=13 || p!=w[4*n+2] || w[4*n+1]!=r || !valid(p) {break;}
            let Some(x)=other(p,d) else {break};
            if !seen.fresh(x) || !seen.fresh(p.c) {break;}
            if n>0 {
                let prev=w[4*n-4];
                let a=other(prev,d)?;
                let f=Rec::ccx(x,p.c,a);
                let b=Rec::ccx(a,prev.c,x);
                if n==1 {reverse=w[3]==b;}
                if w[4*n-1]!=if reverse {b} else {f} {break;}
            }
            n+=1;
        }
        if n<6 {return None;}
        let tail=n%2==1 && w.get(4*n-1)==Some(&r);
        if n%2==1 && !tail {n-=1;}
        if n<6 {return None;}
        let end=4*n-1+usize::from(tail);
        s.add(end,n+usize::from(tail)-2,2*(n-1),true);
        let mut out=Vec::with_capacity(5*n);
        let idx=|i|if reverse {n-1-i} else {i};
        for i in 0..n {
            let p=w[4*idx(i)];
            out.push(p);
            if i>0 {out.push(Rec::cx(d,p.c,NONE));}
        }
        out.push(r);
        for i in 0..n {
            let j=idx(i);
            out.push(w[4*j]);
            if i+1<n {out.push(w[if reverse {4*j-1} else {4*j+3}]);}
        }
        out.push(r);
        for i in 1..n {out.push(Rec::cx(d,w[4*idx(i)].c,NONE));}
        if reverse {out.reverse();}
        for g in out {emit(g);}
        Some(end)
    }
    fn fan(w:&[Rec],trade:bool,s:&mut Saved,emit:&mut impl FnMut(Rec))->Option<usize>{
        let g=w[0];
        let same=|p:Rec|p.kind==13 && p.a==g.a && p.b==g.b;
        if w.len()<2 || !same(w[1]) {return None;}
        let mut v=Mask::default();
        let mut size=0usize;
        let mut cost=0usize;
        let mut keep=(0,0,0,v);
        for (i,&r) in w.iter().take(128).enumerate(){
            if !valid(r) {break;}
            let q=match r.kind {
                13 if same(r)=>{cost+=1;r.c}
                13 if !v.has(r.a)&& !v.has(r.b) && r.c!=g.a && r.c!=g.b=>continue,
                8 if r.b!=g.a && r.b!=g.b=>{if !v.has(r.a){continue;}r.b}
                6 if r.a!=g.a && r.a!=g.b=>continue,
                _=>break
            };
            if v.has(q) {size-=1;} else {size+=1;}
            v.flip(q);
            let price=usize::from(size>0);
            let extra=2*size.saturating_sub(1);
            if cost>price && (extra<cost-price || trade && 2*extra<=5*(cost-price)) &&
                (cost-price>keep.1 || cost-price==keep.1 && extra<keep.2) {
                keep=(i+1,cost-price,extra,v);
            }
        }
        let (n,t,e,v)=keep;
        if n==0 {return None;}
        s.add(n,t,e,trade);
        for &p in &w[..n] {if !same(p) {emit(p);}}
        let mut pivot=NONE;
        for pass in 0..2 {
            for (i,mut z) in v.0.into_iter().enumerate(){
                while z!=0 {
                    let q=(64*i+z.trailing_zeros() as usize) as u16;
                    if pivot==NONE {pivot=q;}
                    if q!=pivot {emit(Rec::cx(pivot,q,NONE));}
                    z&=z-1;
                }
            }
            if pass==0 && pivot!=NONE {emit(Rec::ccx(g.a,g.b,pivot));}
        }
        Some(n)
    }
    fn pair(w:&[Rec],trade:bool,s:&mut Saved,emit:&mut impl FnMut(Rec))->Option<usize>{
        let p=w[0];
        for (i,&q) in w.iter().enumerate().take(if trade {64} else {8}).skip(1) {
            if !valid(q) {break;}
            if q.kind==13 {
                let bridge=if q==p {None} else if trade && p.a==q.a && p.b==q.b {
                    Some(Rec::cx(p.c,q.c,NONE))
                } else if trade && p.c==q.c && other(q,p.a).is_some() {
                    Some(Rec::cx(other(q,p.a)?,p.b,NONE))
                } else if trade && p.c==q.c && other(q,p.b).is_some() {
                    Some(Rec::cx(other(q,p.b)?,p.a,NONE))
                } else if q.c==p.a || q.c==p.b || other(q,p.c).is_some() {break;} else {continue;};
                for &r in &w[1..i] {emit(r);}
                if let Some(g)=bridge {
                    s.add(i+1,1,2,trade);emit(g);emit(p);emit(g);
                } else {s.add(i+1,2,0,trade);}
                return Some(i+1);
            }
            let z=if q.kind==6 {q.a} else {q.b};
            if z==p.a || z==p.b {
                // T(x,y,t), two common toggles x+=d,y+=d, T(x,y,t)
                // add d*(1+x+y) into t. Commute only across safe gates.
                if !trade || q.kind!=8 || q.a==p.c || i+2>=w.len() {break;}
                let y=other(p,z)?;
                if q.a==y || w[i+1]!=Rec::cx(q.a,y,NONE) {break;}
                for j in i+2..w.len().min(i+10) {
                    let r=w[j];
                    if r==p {
                        for &g in &w[1..i] {emit(g);}
                        let mix=Rec::cx(z,y,NONE);
                        emit(mix);emit(q);emit(Rec::ccx(q.a,y,p.c));emit(mix);
                        emit(Rec::cx(q.a,p.c,NONE));
                        for &g in &w[i+2..j] {emit(g);}
                        s.add(j+1,1,2,true);
                        return Some(j+1);
                    }
                    if !valid(r) || r.kind==13 || [p.a,p.b,p.c].contains(&r.a)
                        || r.kind==8 && [p.a,p.b,p.c].contains(&r.b) {break;}
                }
                break;
            }
            if q.kind==8 && q.a==p.c {break;}
        }
        None
    }
    // In the enabled branch, x*(y+1+x)=x*y. In the other
    // branch the entire first excursion acts only by X gates.
    fn fold_carry(w:&[Rec],s:&mut Saved,emit:&mut impl FnMut(Rec))->Option<usize>{
        if w.len()<19 || w[1]!=Rec::x(w[0].c,NONE) || w[2].kind!=6 || w[3].kind!=13 {return None;}
        let mut n=1;
        while 2*n+1<w.len() && n<MAX {
            let p=w[2*n+1];
            if p.kind!=13 || w[2*n].kind!=6 || !valid(p) || !valid(w[2*n]) {return None;}
            let prev=if n==1 {w[0].c} else {w[2*n-1].c};
            if other(p,prev)!=Some(w[2*n].a) {break;}
            n+=1;
        }
        let k=2*n;
        let end=k+6+4*n;
        if n<2 || n==MAX || w.len()<end {return None;}
        let y=w[k].a;
        let top=w[k-1].c;
        let a=w[k+1];
        let b=w[k+2];
        let d=other(a,y)?;
        if !valid(b) || b.kind!=13 || w[k+3]!=a || w[k+4]!=b ||
            other(b,top)!=Some(a.c) || w[k+5]!=Rec::ccx(top,d,y) {return None;}
        let mut seen=Mask::default();
        for q in [y,top,d,a.c,b.c] {if !seen.fresh(q) {return None;}}
        for i in (0..n).rev() {
            let g=w[if i==0 {0} else {2*i+1}];
            let j=k+6+2*(n-1-i);
            let l=k+6+2*n+2*i;
            if w[j]!=g || w[l+1]!=g || w[l].kind!=6 || !valid(w[l]) {return None;}
            let v=w[l].a;
            let x=other(g,v)?;
            if !seen.fresh(x) || !seen.fresh(v) || w[j+1]!=Rec::ccx(x,d,v) {return None;}
            if i>0 && v!=w[2*i].a {return None;}
        }
        emit(w[1]);
        for i in 0..n {
            let j=k+6+2*(n-1-i);
            let l=k+6+2*n+2*i;
            if i==0 {emit(w[l]);}
            let c=Rec::cx(d,w[l].a,NONE);
            emit(c);emit(w[j]);emit(c);emit(w[j+1]);
        }
        for &g in &w[k..k+6] {emit(g);}
        s.add(end,2*n,2,false);
        Some(end)
    }


    // When J = u + x*z only feeds leaves a*J, replace it by
    // u + x*(z+a). Its own and all dependent masks each gain a*x.
    // Try dropping one independent leaf a*x with these corrections.
    fn shear(a:u16,init:&mut Vec<Rec>,leaf:&[(u16,u16)],basis:&mut Vec<(u16,u16,u16)>,
        mask:impl Fn(u16)->u16)->Option<(u16,u16)> {
        if basis.len()<2 || init.len()>5 {return None;}
        let mut best=None;
        let mut best_cost=u32::MAX;
        for (idx,&(_,x,y)) in basis.iter().enumerate() {
            let mut options=[(0,0,0);5];
            let mut n=0;
            for (i,&r) in init.iter().enumerate() {
                let Some(z)=other(r,x) else {continue};
                if z==a || init[i+1..].iter().any(|&p|other(p,r.c).is_some()) {continue;}
                let mut m=mask(r.c);
                for &(v,t) in leaf {if v==r.c {m^=mask(t);}}
                if m!=0 {options[n]=(i,z,m);n+=1;}
            }
            if n==0 {continue;}
            let mut piv=[0u16;11];
            let mut p=0;
            for &(_,_,q) in basis.iter() {
                if q==y {continue;}
                let mut v=mask(q);
                for &u in &piv[..p] {v=v.min(v^u);}
                piv[p]=v;p+=1;
            }
            let reduce=|mut v:u16|{for &u in &piv[..p] {v=v.min(v^u);}v};
            if leaf.iter().any(|&(_,q)|q!=y && reduce(mask(q))!=0) {continue;}
            for bits in 1u32..(1<<n) {
                let cost=bits.count_ones();
                if cost>=best_cost {continue;}
                let mut v=mask(y);
                let mut shift=[NONE;5];
                for j in 0..n {
                    let (i,z,m)=options[j];
                    if bits>>j&1!=0 {v^=m;shift[i]=z;}
                }
                if reduce(v)==0 {best=Some((idx,shift,v));best_cost=cost;}
            }
        }
        let (idx,shift,v)=best?;
        let (_,_,y)=basis.remove(idx);
        let mut out=Vec::with_capacity(init.len()+2*best_cost as usize);
        for (i,&r) in init.iter().enumerate() {
            if shift[i]!=NONE {out.push(Rec::cx(a,shift[i],NONE));}
            out.push(r);
            if shift[i]!=NONE {out.push(Rec::cx(a,shift[i],NONE));}
        }
        *init=out;
        Some((y,v))
    }


    // Reversible table load, intervening payload, identical unload.
    // Group leaves that share a control and reduce their fanout masks
    // to a basis. Input and work labels are private across the payload.
    fn rank_table(w:&[Rec],trade:bool,s:&mut Saved,emit:&mut impl FnMut(Rec))->Option<usize>{
        if w.len()<32 || w[1].kind!=13 || w[2].kind!=13 || w[3].kind!=13 {return None;}
        let a=w[0].a;
        if other(w[1],a).is_none() || other(w[3],a)!=Some(w[2].c) {return None;}
        let mut pool=[NONE;16];
        let mut m=0;
        let mut base=Mask::default();
        let mut leaf=Vec::new();
        let mut init=Vec::new();
        let mut dest=[NONE;16];
        let mut n=0;
        let mut masks=[0u16;16];
        for &r in w.iter().take(11) {
            if r.kind!=13 || !valid(r) || base.has(r.c) {return None;}
            for q in [r.a,r.b,r.c] {
                if !base.has(q) {base.flip(q);*pool.get_mut(m)?=q;m+=1;}
            }
        }
        for (i,&r) in w[..11].iter().enumerate() {
            if w[i+1..11].iter().any(|&p|other(p,r.c).is_some()) {
                init.push(r);
            } else {
                let x=other(r,a)?;
                leaf.push((x,r.c));
            }
        }
        let mut j=11;
        while j<w.len() && j<192 && w[j].kind==8 && valid(w[j]) && base.has(w[j].a) {
            let r=w[j];
            if base.has(r.b) {return None;}
            let k=if let Some(h)=dest[..n].iter().position(|&z|z==r.b) {h}
                else {*dest.get_mut(n)?=r.b;n+=1;n-1};
            masks[pool[..m].iter().position(|&z|z==r.a)?]^=1<<k;
            j+=1;
        }
        if j==11 {return None;}
        let mut k=j;
        while k<w.len() {
            let r=w[k];
            if !valid(r) {return None;}
            if base.has(r.a) || r.kind!=6 && base.has(r.b) || r.kind==13 && base.has(r.c) {break;}
            k+=1;
        }
        if w.get(k..k+j-11)?!=&w[11..j] || !w.get(k+j-11..k+j)?.iter().rev().eq(&w[..11]) {return None;}
        let mut basis:Vec<(u16,u16,u16)>=vec![];
        for (x,y) in leaf.iter().copied() {
            let mut mask=masks[pool[..m].iter().position(|&z|z==y)?];
            for &(v,_,_) in &basis {mask=mask.min(mask^v);}
            if mask!=0 {basis.push((mask,x,y));}
        }
        let correction=shear(a,&mut init,&leaf,&mut basis,
            |q|masks[pool[..m].iter().position(|&v|v==q).unwrap()]);
        if basis.len()==leaf.len() {return None;}
        // Express each dependent mask in the original independent
        // masks, so the original fanout also carries the dirty terms.
        let mut coeff=[0u16;16];
        let mut spans=Vec::<(u16,u16)>::new();
        for (i,&(_,_,y)) in basis.iter().enumerate() {
            let mut mask=masks[pool[..m].iter().position(|&z|z==y)?];
            let mut e=1<<i;
            for &(v,b) in &spans {if mask^v<mask {mask^=v;e^=b;}}
            spans.push((mask,e));
        }
        for (h,&(_,y)) in leaf.iter().enumerate() {
            let mut mask=masks[pool[..m].iter().position(|&z|z==y)?];
            if let Some((q,v))=correction {if q==y {mask=v;}}
            for &(v,b) in &spans {if mask^v<mask {mask^=v;coeff[h]^=b;}}
            if mask!=0 {return None;}
        }
        let mut steps=vec![];
        for (i,&(_,x,y)) in basis.iter().enumerate() {
            let start=steps.len();
            let mut seen=Mask::default();
            for (h,&(z,t)) in leaf.iter().enumerate() {
                if t!=y && coeff[h]>>i&1!=0 {
                    if x==z || !seen.fresh(z) {return None;}
                    steps.push(Rec::cx(z,x,NONE));
                }
            }
            let end=steps.len();
            steps.push(Rec::ccx(a,x,y));
            for h in (start..end).rev() {steps.push(steps[h]);}
        }
        init.extend(steps);
        // XOR source i into source j, compensating row i by row j.
        // The entire input basis is restored after the second fanout.
        loop {
            let mut best=(1,0,0);
            for i in 0..m {for j in 0..m {
                if i==j {continue;}
                let gain=masks[i].count_ones().saturating_sub((masks[i]^masks[j]).count_ones());
                if gain>best.0 {best=(gain,i,j);}
            }}
            if best.0<=1 {break;}
            let (_,i,j)=best;
            masks[i]^=masks[j];
            init.push(Rec::cx(pool[i],pool[j],NONE));
        }
        let mut lines=vec![];
        for i in 0..m {
            let mut word=masks[i];
            while word!=0 {
                lines.push(Rec::cx(pool[i],dest[word.trailing_zeros() as usize],NONE));
                word&=word-1;
            }
        }
        let saved=2*(leaf.len()-basis.len());
        let len=2*(init.len()+lines.len());
        let extra=(len+saved).saturating_sub(2*j);
        if len>=2*j && (!trade || 2*extra>5*saved) {return None;}
        s.add(k+j,saved,extra,trade);
        s.ops+=(2*j).saturating_sub(len+saved) as i64;
        for &r in &init {emit(r);}
        for &r in &lines {emit(r);}
        for &r in &w[j..k] {emit(r);}
        for &r in &lines {emit(r);}
        for &r in init.iter().rev() {emit(r);}
        Some(k+j)
    }


    // Seven independent bits represented by their complete truth tables,
    // plus a linear bit for each dirty output. No products of outputs.
    #[derive(Default,Clone,Copy,PartialEq,Eq)]
    struct Form { bits:u128, linear:u16 }
    struct Table {
        slot:[u8;624],
        labels:[u16;23],
        n:usize,
    }
    impl Table {
        fn index(&mut self,q:u16)->Option<usize> {
            let slot=self.slot.get_mut(q as usize)?;
            if *slot!=255 {return Some(*slot as usize);}
            *self.labels.get_mut(self.n)?=q;
            *slot=self.n as u8;
            self.n+=1;
            Some(self.n-1)
        }
        fn signature(&mut self,g:&[Rec])->Option<[Form;23]> {
            const INPUT:[u128;7]=inputs();
            let mut q=[Form::default();23];
            for i in 0..7 {q[i].bits=INPUT[i];}
            for i in 7..23 {q[i].linear=1<<(i-7);}
            for &r in g {
                if !valid(r) {return None;}
                let i=self.index(r.a)?;
                if r.kind==6 {q[i].bits^=!0;continue;}
                let j=self.index(r.b)?;
                if r.kind==8 {
                    q[j].bits^=q[i].bits;
                    q[j].linear^=q[i].linear;
                } else {
                    if q[i].linear!=0 || q[j].linear!=0 {return None;}
                    q[self.index(r.c)?].bits^=q[i].bits&q[j].bits;
                }
            }
            Some(q)
        }
        fn inject(&self,a:u16,b:u16,mut mask:u16,out:&mut Vec<Rec>) {
            if mask==0 {return;}
            let pivot=self.labels[7+mask.trailing_zeros() as usize];
            if b!=NONE {mask&=mask-1;}
            let fan=|mut bits:u16,out:&mut Vec<Rec>| {
                while bits!=0 {
                    let z=self.labels[7+bits.trailing_zeros() as usize];
                    out.push(Rec::cx(if b!=NONE {pivot} else {a},z,NONE));
                    bits&=bits-1;
                }
            };
            fan(mask,out);
            if b!=NONE {out.push(Rec::ccx(a,b,pivot));fan(mask,out);}
        }
        fn synth(&self,m:&[u16;128],omit:usize,reduce:bool,max_t:usize)->Option<Vec<Rec>> {
            let [a,b,d,e,u,v,w]=self.labels[..7].try_into().unwrap();
            // Three corners of the square v+b*(w+i*d+j*e).
            let path=[omit^1,omit^3,omit^2];
            let corners=|x:u16,y:u16,z:u16| {
                let h=[x^y^z,y,z,0];
                path.map(|p|h[p]^h[omit])
            };
            let [p,q,r]=corners(m[16],m[7],m[11]);
            let [x,y,z]=corners(m[32],m[6],m[10]);
            let mut masks=[p,q,r,m[3],m[65],m[5],m[9],m[1],m[2],m[4],m[8],m[16],m[64],x,y,z];
            // Absorb dependent masks into linear changes of the
            // second factor of earlier products with the same a.
            let mut mix=[0u8;7];
            if reduce {
                for i in 3..7 {
                    if masks[i]==0 {continue;}
                    // Visit subsets in the same numerical order.
                    let mut sums=[0u16;64];
                    for set in 1usize..(1<<i) {
                        sums[set]=sums[set&(set-1)]^masks[set.trailing_zeros() as usize];
                        if sums[set]==masks[i] {
                            for j in 0..i {if set>>j&1!=0 {mix[j]|=1<<(i-3);}}
                            masks[i]=0;
                            break;
                        }
                    }
                }
            }
            // Invertible row changes preserve nonzero masks.
            if 3+masks[..7].iter().filter(|&&m|m!=0).count()>max_t {return None;}
            let shift=|i:usize,q:u16,out:&mut Vec<Rec>|{
                for (j,x) in [b,w,d,e].into_iter().enumerate() {
                    if mix[i]>>j&1!=0 {out.push(Rec::cx(x,q,NONE));}
                }
            };
            if reduce && mix==[0;7] {return None;}
            let mut constant=m[0];
            let mut ops=Vec::with_capacity(96);
            let mut row=[0u32;16];
            let size=self.n-7;
            for (j,&mask) in masks.iter().enumerate() {
                let flag=(if j<7 {65537} else {1})<<j;
                let mut bits=mask;
                while bits!=0 {
                    row[bits.trailing_zeros() as usize]|=flag;
                    bits&=bits-1;
                }
            }
            // The cost of a nonlinear mask of weight k is 2*k-1.
            // Cache all row gains. Each step changes one row only.
            let mut gains=[0u32;16];
            let mut weights=row.map(u32::count_ones);
            let mut dirty=(1u32<<size)-1;
            while dirty!=0 {
                let mut best=0u32;
                for i in 0..size {
                    if dirty>>i&1!=0 {
                        let mut entry=0;
                        if weights[i]>2 {
                            for j in 0..size {
                                if i==j {continue;}
                                let g=weights[i].saturating_sub((row[i]^row[j]).count_ones());
                                if g>2 {entry=entry.max((g<<8)|(255-(16*i+j) as u32));}
                            }
                        }
                        gains[i]=entry;
                    }
                    best=best.max(gains[i]);
                }
                if best==0 {break;}
                let i=15-(best as usize>>4&15);
                let j=15-(best as usize&15);
                row[i]^=row[j];
                weights[i]=row[i].count_ones();
                dirty=1<<i;
                for k in 0..size {
                    if k==i {continue;}
                    if gains[k]!=0 && 15-(gains[k] as usize&15)==i {dirty|=1<<k;continue;}
                    let g=weights[k].saturating_sub((row[k]^row[i]).count_ones());
                    if g>2 {gains[k]=gains[k].max((g<<8)|(255-(16*k+i) as u32));}
                }
                constant^=((constant>>j)&1)<<i;
                ops.push(Rec::cx(self.labels[7+j],self.labels[7+i],NONE));
                for mask in &mut masks {*mask^=((*mask>>j)&1)<<i;}
            }
            let n=ops.len();
            for i in 0..size {
                if constant>>i&1!=0 {ops.push(Rec::x(self.labels[7+i],NONE));}
            }
            for (i,ctrl) in [a,b,d,e,u,w].into_iter().enumerate() {
                self.inject(ctrl,NONE,masks[i+7],&mut ops);
            }
            for (i,ctrl) in [b,w,d,e].into_iter().enumerate() {
                shift(i+3,ctrl,&mut ops);
                self.inject(a,ctrl,masks[i+3],&mut ops);
                shift(i+3,ctrl,&mut ops);
            }
            let adjust=|k:usize,ops:&mut Vec<Rec>| {
                if k&1!=0 {ops.push(Rec::cx(d,w,NONE));}
                if k&2!=0 {ops.push(Rec::cx(e,w,NONE));}
            };
            adjust(path[0],&mut ops);
            ops.push(Rec::ccx(b,w,v));
            adjust(path[0],&mut ops);
            for i in 0..3 {
                if i>0 {
                    let ctrl=if path[i]^path[i-1]==1 {d} else {e};
                    ops.push(Rec::ccx(b,ctrl,v));
                }
                self.inject(v,NONE,masks[i+13],&mut ops);
                shift(i,v,&mut ops);
                self.inject(a,v,masks[i],&mut ops);
                if i<2 {shift(i,v,&mut ops);}
            }
            for i in (0..n).rev() {ops.push(ops[i]);}
            Some(ops)
        }
    }

    // Keep the last internal product across the payload. Only the
    // output translations must agree at the cut. The final residual
    // is independently checked as an X and CX on private inputs.
    fn corner(w:&[Rec],trade:bool,s:&mut Saved,emit:&mut impl FnMut(Rec))->Option<usize>{
        let outer=w[0];
        let (e,d,z)=(outer.a,outer.b,outer.c);
        if w.len()<60 || e<2 || d!=e+1 || w[1].kind!=8 {return None;}
        let a=e-2;
        let b=e-1;
        // A paired control marker around two table visits.
        let j=(32..w.len().min(360)).find(|&j|w[j]==outer)?;
        let g=&w[1..j];
        let v=g.iter().find(|&&r|r.kind==13 && other(r,b)==Some(z))?.c;
        let u=g.iter().find(|&&r|r.kind==8 && r.a!=v && r.a!=z &&
            r.a==v.wrapping_sub(2))?.a;
        let core=[a,b,d,e,u,v,z];
        let mut t=Table{slot:[255;624],labels:[NONE;23],n:0};
        for q in core {if q>=624 {return None;} t.index(q)?;}
        if t.n!=7 {return None;}
        let mut observed=Mask::default();
        let mut cut=0;
        let mut tail=0;
        for (i,&r) in g.iter().enumerate() {
            if !valid(r) {return None;}
            observed.fresh(r.a);
            if r.kind!=6 {observed.fresh(r.b);}
            if r.kind==13 {observed.fresh(r.c);}
            if r.kind==13 && other(r,a).is_none() && other(r,b).is_none() {
                if cut==0 {cut=i.checked_sub(2)?;}
                tail=i+3;
            }
        }
        if cut<8 || tail+8>g.len() || !observed.has(a) {return None;}
        for &r in &g[cut..tail] {
            if core.contains(&r.a) || core.contains(&r.b) || core.contains(&r.c) {return None;}
        }
        let sig=t.signature(&g[..cut])?;
        let mut both=g[..cut].to_vec();
        both.extend_from_slice(&g[tail..]);
        let residual=[Rec::cx(e,z,NONE),Rec::x(d,NONE)];
        if t.signature(&both)?!=t.signature(&residual)? {return None;}
        // A private bit must never acquire output dependence.
        if sig[..7].iter().any(|r|r.linear!=0) {return None;}
        let mut m=[0u16;128];
        for i in 7..t.n {
            let mut p=anf(sig[i].bits);
            while p!=0 {m[p.trailing_zeros() as usize]|=1<<(i-7);p&=p-1;}
        }
        let price=|g:&[Rec]|g.iter().filter(|r|r.kind==13).count();
        let cost=price(&both);
        let mut best=None;
        let mut bound=(cost,usize::MAX);
        for omit in 0..4 {for reduce in [false,true] {
            let Some(candidate)=t.synth(&m,omit,reduce,cost.saturating_sub(1).min(bound.0)/2) else {continue};
            let key=(2*price(&candidate),2*candidate.len()+2);
            if key>=bound || key.0>=cost {continue;}
            if key.1>=both.len() && (!trade || 2*(key.1-both.len())>3*(cost-key.0)) {continue;}
            let check=t.signature(&candidate)?;
            if check[7..]!=sig[7..] || check[..7].iter().any(|r|r.linear!=0) {continue;}
            bound=key;
            best=Some(candidate);
        }}
        let out=best?;
        let saved=cost-bound.0;
        s.add(j+1,saved,(bound.1+saved).saturating_sub(both.len()),trade);
        s.ops+=both.len().saturating_sub(bound.1+saved) as i64;
        emit(outer);
        for &r in &out {emit(r);}
        for &r in &g[cut..tail] {emit(r);}
        for &r in out.iter().rev() {emit(r);}
        for r in residual {emit(r);}
        emit(outer);
        Some(j+1)
    }

    fn select(w:&[Rec],trade:bool,s:&mut [Saved;7],emit:&mut impl FnMut(Rec))->Option<usize>{
        if w.len()<2 {return None;}
        if w[1].kind==6 {
            if let Some(n)=fold_carry(w,&mut s[3],emit){return Some(n);}
        }
        if w[1].kind==8 && w[0].b==w[0].a+1 {
            if let Some(n)=corner(w,trade,&mut s[6],emit) {return Some(n);}
        }
        if w[1].kind==13 {
            if other(w[1],w[0].a).is_some() {
                if let Some(n)=rank_table(w,trade,&mut s[4],emit) {return Some(n);}
            }
            if trade && w.len()>=23 && w[0]==w[2] {
                if let Some(n)=ripple(w,&mut s[0],emit){return Some(n);}
            }
            if w[0].a==w[1].a && w[0].b==w[1].b {
                if let Some(n)=fan(w,trade,&mut s[1],emit){return Some(n);}
            }
        }
        pair(w,trade,&mut s[2],emit)
    }

    pub(super) struct Pass {
        pub(super) interior:bool,
        removed:u64, added:u64,
        buf:Vec<Rec>,
        trade:bool,
        saved:[Saved;7],
        out:Stats,
    }
    impl Pass {
        pub(super) fn with_trade(trade:bool) -> Self {
            Self {interior:false,removed:0,added:0,buf:Vec::with_capacity(BLOCK),trade,saved:Default::default(),out:Stats::default()}
        }
        pub(super) fn new() -> Self {
            Self::with_trade(std::env::var("Q624_CX_R9_TRADE").as_deref()==Ok("1"))
        }
        pub(super) fn single(&mut self,g:Rec,emit:&mut impl FnMut(&[Rec])) {
            self.buf.push(g);
            if self.buf.len()==BLOCK {self.drain(BLOCK-SPAN+1,emit);}
        }

        pub(super) fn extend(&mut self,mut input:&[Rec],emit:&mut impl FnMut(&[Rec])) {
            while !input.is_empty() {
                let n=input.len().min(BLOCK-self.buf.len());
                self.buf.extend_from_slice(&input[..n]);
                input=&input[n..];
                if self.buf.len()==BLOCK {self.drain(BLOCK-SPAN+1,emit);}
            }
        }
        fn drain(&mut self,stop:usize,emit:&mut impl FnMut(&[Rec])) {
            let mut start=0;
            let mut scratch=Vec::new();
            let mut send=|part:&[Rec]| {
                if !part.is_empty() {
                    if self.interior {self.out.out_ops+=part.len() as u64;}
                    else {for r in part {CascadeEngine::account(&mut self.out,r);}}
                    emit(part);
                }
            };
            let mut i=0;
            while i<stop {
                let mut put=|g:Rec|scratch.push(g);
                let w=&self.buf[i..self.buf.len().min(i+SPAN)];
                let take='matched: {
                    if w[0].kind==13 && valid(w[0]) {
                        if let Some(n)=select(w,self.trade,&mut self.saved,&mut put) {break 'matched n;}
                    }
                    if matches!(w[0].kind,6|8) && w.len()>=960 && matches!(w[1].kind,6|8) && matches!(w[2].kind,6|8) {
                        if let Some(n)=rom(w,self.trade,&mut self.saved[5],&mut put) {break 'matched n;}
                    }
                    0
                };
                if take!=0 {
                    if self.interior {
                        self.removed+=CascadeEngine::nct_count(&self.buf[i..i+take]);
                        self.added+=CascadeEngine::nct_count(&scratch);
                    }
                    send(&self.buf[start..i]);
                    send(&scratch);
                    scratch.clear();
                    i+=take;
                    start=i;
                } else {i+=1;}
            }
            send(&self.buf[start..i]);
            self.buf.drain(..i);
        }
        pub(super) fn finish_batch(mut self,st:&mut Stats,emit:&mut impl FnMut(&[Rec])) {
            self.drain(self.buf.len(),emit);
            let mut f=self.out;
            let t=self.saved.iter().map(|s|s.t).sum::<u64>();
            let ops=self.saved.iter().map(|s|s.ops).sum::<i64>();
            if self.interior {
                f.out_ccx=st.out_ccx-self.removed+self.added;
            } else {
                assert_eq!((st.depth,st.out_hmr,st.out_ccz),(f.depth,f.out_hmr,f.out_ccz));
            }
            assert_eq!(st.out_ops as i64,f.out_ops as i64+ops);
            assert_eq!(st.out_ccx,f.out_ccx+t);
            eprintln!("cx_r9 [ripple, fan, pair, carry, rank, rom, corner] {:?}",self.saved);
            st.out_ops=f.out_ops;
            st.out_ccx=f.out_ccx;
            if !self.interior {st.max_q=f.max_q;st.max_bit=f.max_bit;}
        }
        #[allow(dead_code)]
        pub(super) fn push(&mut self,r:Rec,emit:&mut impl FnMut(Rec)){
            self.single(r,&mut |a|a.iter().copied().for_each(&mut *emit));
        }
        #[allow(dead_code)]
        pub(super) fn finish(self,st:&mut Stats,emit:&mut impl FnMut(Rec)){
            self.finish_batch(st,&mut |a|a.iter().copied().for_each(&mut *emit));
        }
    }
}

/// R10 strictly reduces both counts unless the additional trade flag is set.
mod cx_r10 {
    use super::{Rec, Stats, CascadeEngine, NONE};
    const BLOCK: usize = 4096;
    const SPAN: usize = 512;


    fn valid(g: Rec) -> bool {
        g.cond == NONE && match g.kind {
            6 => g.a < 624,
            8 => g.a < 624 && g.b < 624 && g.a != g.b,
            13 => g.a < 624 && g.b < 624 && g.c < 624
                && g.a < g.b && g.a != g.c && g.b != g.c,
            _ => false,
        }
    }

    fn other(r: Rec, q: u16) -> Option<u16> {
        if r.a == q { Some(r.b) } else if r.b == q { Some(r.a) } else { None }
    }

    #[derive(Default,Debug)]
    struct Saved { hits:u64, ops:i64, t:u64, longest:usize }
    impl Saved {
        fn add(&mut self,n:usize,t:usize,linear:usize,trade:bool) {
            assert!(t>0 && (linear<t || trade && 2*linear<=5*t));
            self.hits+=1;
            self.ops+=t as i64-linear as i64;
            self.t+=t as u64;
            self.longest=self.longest.max(n);
        }
    }
    // Two identical three-control toggles around a payload. Use the
    // preceding gate's existing wire to hold a dirty offset across it.
    fn bridge(w:&[Rec],s:&mut Saved,emit:&mut impl FnMut(Rec))->Option<usize>{
        if w.len()<11 || w[1].kind!=13 || !valid(w[1]) {return None;}
        let prior=w[0];let w=&w[1..];
        if w.len()<10 || w[1].kind!=13 || w[2].kind!=13 ||
            w[3]!=w[1] || w[4]!=w[2] || !valid(w[1]) || !valid(w[2]) {return None;}
        let (c,d)=(w[1],w[2]);
        let a=other(c,d.c)?;
        if [d.a,d.b].contains(&a) || [d.a,d.b].contains(&c.c) {return None;}
        let j=(5..=w.len()-4).find(|&j|w[j..j+4]==w[1..5])?;
        let mut used=[false;624];
        for q in [c.a,c.b,c.c,d.a,d.b] {used[q as usize]=true;}
        for &r in &w[5..j] {
            if !valid(r) {return None;}
            used[r.a as usize]=true;
            if r.kind!=6 {used[r.b as usize]=true;}
            if r.kind==13 {used[r.c as usize]=true;}
            let t=if r.kind==6 {r.a} else if r.kind==8 {r.b} else {r.c};
            if t==d.a || t==d.b {return None;}
        }
        let p=w[0];
        let v=[prior.a,prior.b,prior.c].into_iter().find(|&q|!used[q as usize])?;
        let cc=Rec::ccx(a,v,c.c);
        let dd=Rec::ccx(d.a,d.b,v);
        emit(prior);emit(p);
        for r in [cc,dd,cc] {emit(r);}
        for &r in &w[5..j] {emit(r);}
        for r in [cc,dd,cc] {emit(r);}
        s.add(j+5,2,0,false);
        Some(j+5)
    }

    // Slide the two external toggles into a factored pair with
    // the first and/or last gate of the dirty triple implementation.
    fn outer(w:&[Rec],trade:bool,s:&mut Saved,emit:&mut impl FnMut(Rec))->Option<usize> {
        if w.len()<11 || w[1].kind!=8 || !valid(w[1]) {return None;}
        let p=w[0];
        let x=w[1].a;
        let a=other(p,x)?;
        let y=w[1].b;
        if y==a || y==p.c {return None;}
        let h=(2..w.len().min(196)).find(|&i|w[i].kind==13)?;
        if !valid(w[h]) {return None;}
        let v=other(w[h],a)?;
        if [p.c,x,y].contains(&v) {return None;}
        let j=(h..w.len()-3).find(|&j|w[j].kind==13 && w[j].c==p.c)?;
        let c=w[j];
        let d=w[j+1];
        if !valid(c) || d.kind!=13 || !valid(d) || d!=Rec::ccx(x,y,d.c) || other(c,a)!=Some(d.c)
            || [v,p.c,a].contains(&d.c) || w[j+2]!=c || w[j+3]!=d {return None;}
        let k=(j+4..w.len()-3).find(|&k|w[k..k+4]==w[j..j+4])?;
        let end=if trade {k+4+w[k+4..].iter().position(|&g|g==p)?} else {k+4};
        for &r in w[1..j].iter().chain(&w[k+4..end]) {
            if !valid(r) {return None;}
            let t=if r.kind==6 {r.a} else if r.kind==8 {r.b} else {r.c};
            if t==v || t==a || [r.a,r.b,r.c].contains(&p.c) {return None;}
        }
        for &r in &w[j+4..k] {
            if !valid(r) || [r.a,r.b,r.c].contains(&v) {return None;}
            let t=if r.kind==6 {r.a} else if r.kind==8 {r.b} else {r.c};
            if t==x || t==y {return None;}
        }
        let mix=Rec::cx(x,v,NONE);
        let cc=Rec::ccx(a,v,p.c);
        let dd=Rec::ccx(x,y,v);
        for r in [mix,cc,mix] {emit(r);}
        for &r in &w[1..j] {emit(r);}
        emit(dd);emit(cc);
        for &r in &w[j+4..k] {emit(r);}
        emit(cc);emit(dd);
        if trade {
            for &r in &w[k+4..end] {emit(r);}
            for r in [mix,cc,mix] {emit(r);}
            s.add(end+1,4,4,true);
            Some(end+1)
        } else {
            emit(cc);
            s.add(end,3,2,false);
            Some(end)
        }
    }

    pub(super) struct Pass {
        buf:Vec<Rec>,
        trade:bool,
        saved:[Saved;2],
        out:Stats,
    }
    impl Pass {
        pub(super) fn with_trade(trade:bool) -> Self {
            Self {buf:Vec::with_capacity(BLOCK),trade,saved:Default::default(),out:Stats::default()}
        }
        pub(super) fn new() -> Self {
            Self::with_trade(std::env::var("Q624_CX_R10_TRADE").as_deref()==Ok("1"))
        }
        pub(super) fn single(&mut self,g:Rec,emit:&mut impl FnMut(&[Rec])) {
            self.buf.push(g);
            if self.buf.len()==BLOCK {self.drain(BLOCK-SPAN+1,emit);}
        }

        pub(super) fn extend(&mut self,mut input:&[Rec],emit:&mut impl FnMut(&[Rec])) {
            while !input.is_empty() {
                let n=input.len().min(BLOCK-self.buf.len());
                self.buf.extend_from_slice(&input[..n]);
                input=&input[n..];
                if self.buf.len()==BLOCK {self.drain(BLOCK-SPAN+1,emit);}
            }
        }
        fn drain(&mut self,stop:usize,emit:&mut impl FnMut(&[Rec])) {
            let mut start=0;
            let mut scratch=Vec::new();
            let mut send=|part:&[Rec]| {
                if !part.is_empty() {
                    for r in part {CascadeEngine::account(&mut self.out,r);}
                    emit(part);
                }
            };
            let mut i=0;
            while i<stop {
                let mut put=|g:Rec|scratch.push(g);
                let w=&self.buf[i..self.buf.len().min(i+SPAN)];
                let take='matched: {
                    if w[0].kind==13 && valid(w[0]) {
                        if w.len()>=11 && w[1].kind==8 && (w[2].kind==8 || w[2].kind==13) {
                            if self.trade {
                                if let Some(n)=outer(w,true,&mut self.saved[1],&mut put) {break 'matched n;}
                            }
                            if let Some(n)=outer(w,false,&mut self.saved[1],&mut put) {break 'matched n;}
                        }
                        if w.len()>=11 && w[2]==w[4] {
                            if let Some(n)=bridge(w,&mut self.saved[0],&mut put) {break 'matched n;}
                        }
                    }
                    0
                };
                if take!=0 {
                    send(&self.buf[start..i]);
                    send(&scratch);
                    scratch.clear();
                    i+=take;
                    start=i;
                } else {i+=1;}
            }
            send(&self.buf[start..i]);
            self.buf.drain(..i);
        }
        pub(super) fn finish_batch(mut self,st:&mut Stats,emit:&mut impl FnMut(&[Rec])) {
            self.drain(self.buf.len(),emit);
            let f=self.out;
            let t=self.saved.iter().map(|s|s.t).sum::<u64>();
            let ops=self.saved.iter().map(|s|s.ops).sum::<i64>();
            assert_eq!((st.depth,st.out_hmr,st.out_ccz),(f.depth,f.out_hmr,f.out_ccz));
            assert_eq!(st.out_ops as i64,f.out_ops as i64+ops);
            assert_eq!(st.out_ccx,f.out_ccx+t);
            eprintln!("cx_r10 [bridge, outer] {:?}",self.saved);
            st.out_ops=f.out_ops;
            st.out_ccx=f.out_ccx;
            st.max_q=f.max_q;
            st.max_bit=f.max_bit;
        }
        #[allow(dead_code)]
        pub(super) fn push(&mut self,r:Rec,emit:&mut impl FnMut(Rec)){
            self.single(r,&mut |a|a.iter().copied().for_each(&mut *emit));
        }
        #[allow(dead_code)]
        pub(super) fn finish(self,st:&mut Stats,emit:&mut impl FnMut(Rec)){
            self.finish_batch(st,&mut |a|a.iter().copied().for_each(&mut *emit));
        }
    }
}

pub struct OpFoldSink<F: FnMut(&Op)> {
    const_val: [u8; NQ],
    val_stack: Vec<[u8; NQ]>,
    stage_a_killed: u64,
    eng: CascadeEngine,
    r3: Option<cx_r3::Pass>,
    r4: Option<cx_r4::Pass>,
    r5: Option<cx_r5::Pass>,
    r6: Option<cx_r6::Pass>,
    r7: Option<cx_r7::Pass>,
    r8: Option<cx_r8::Pass>,
    r9: Option<cx_r9::Pass>,
    r10: Option<cx_r10::Pass>,
    sink: F,
}

impl<F: FnMut(&Op)> OpFoldSink<F> {
    pub fn new(sink: F) -> Self {
        let mut fold=Self {
            const_val: [0; NQ],
            val_stack: Vec::new(),
            stage_a_killed: 0,
            eng: CascadeEngine::new(DEFAULT_CAP, DEFAULT_KK, true),
            r3: match std::env::var("Q624_CX_R3").as_deref() {
                Ok("1") => Some(cx_r3::Pass::new()),
                Ok("focused") => Some(cx_r3::Pass::with_mode(true)),
                _ => None,
            },
            r4: (std::env::var("Q624_CX_R4").as_deref() == Ok("1")).then(cx_r4::Pass::new),
            r5: (std::env::var("Q624_CX_R5").as_deref() == Ok("1")).then(cx_r5::Pass::new),
            r6: (std::env::var("Q624_CX_R6").as_deref() == Ok("1")).then(cx_r6::Pass::new),
            r7: (std::env::var("Q624_CX_R7").as_deref() == Ok("1")).then(cx_r7::Pass::new),
            r8: (std::env::var("Q624_CX_R8").as_deref() == Ok("1")).then(cx_r8::Pass::new),
            r9: (std::env::var("Q624_CX_R9").as_deref() == Ok("1")).then(cx_r9::Pass::new),
            r10: (std::env::var("Q624_CX_R10").as_deref() == Ok("1")).then(cx_r10::Pass::new),
            sink,
        };
        // R4..R10 change only X/CX/CCX records. Inner stages can
        // propagate count deltas instead of rescanning unchanged spans.
        // The last enabled stage always recounts and checks the output.
        let mut later=fold.r10.is_some();
        if let Some(p)=&mut fold.r9 {p.interior=later;later=true;}
        if let Some(p)=&mut fold.r8 {p.interior=later;later=true;}
        if let Some(p)=&mut fold.r7 {p.interior=later;later=true;}
        if let Some(p)=&mut fold.r6 {p.interior=later;later=true;}
        if let Some(p)=&mut fold.r5 {p.interior=later;later=true;}
        if let Some(p)=&mut fold.r4 {p.interior=later;later=true;}
        if let Some(p)=&mut fold.r3 {p.interior=p.focused && later;}
        fold
    }

    /// Zero-env production constructor for `Q624-RC1-0MBU`: enables
    /// `r3 = focused`, `r4..r10 = on`, `r9.trade = true`, `r10.trade = true`
    /// with zero `std::env::var` reads (leaves `OpFoldSink::new` untouched for Q=625/unit tests).
    pub fn new_q624_prod(sink: F) -> Self {
        let mut fold=Self {
            const_val: [0; NQ],
            val_stack: Vec::new(),
            stage_a_killed: 0,
            eng: CascadeEngine::new(DEFAULT_CAP, DEFAULT_KK, true),
            r3: Some(cx_r3::Pass::with_mode(true)),
            r4: Some(cx_r4::Pass::new()),
            r5: Some(cx_r5::Pass::new()),
            r6: Some(cx_r6::Pass::new()),
            r7: Some(cx_r7::Pass::new()),
            r8: Some(cx_r8::Pass::new()),
            r9: Some(cx_r9::Pass::with_trade(true)),
            r10: Some(cx_r10::Pass::with_trade(true)),
            sink,
        };
        let mut later=fold.r10.is_some();
        if let Some(p)=&mut fold.r9 {p.interior=later;later=true;}
        if let Some(p)=&mut fold.r8 {p.interior=later;later=true;}
        if let Some(p)=&mut fold.r7 {p.interior=later;later=true;}
        if let Some(p)=&mut fold.r6 {p.interior=later;later=true;}
        if let Some(p)=&mut fold.r5 {p.interior=later;later=true;}
        if let Some(p)=&mut fold.r4 {p.interior=later;later=true;}
        if let Some(p)=&mut fold.r3 {p.interior=p.focused && later;}
        fold
    }

    pub fn push_rows(&mut self, rows: &[Row]) {
        let sink = &mut self.sink;
        let r3 = &mut self.r3;
        let r4 = &mut self.r4;
        let r5 = &mut self.r5;
        let r6 = &mut self.r6;
        let r7 = &mut self.r7;
        let r8 = &mut self.r8;
        let r9 = &mut self.r9;
        let r10 = &mut self.r10;
        let mut final_r10 = |rows: &[Rec]| {for r in rows {sink(&r.to_op());}};
        let mut final_r9 = |r: &[Rec]| match r10 {
            Some(pass) => pass.extend(r, &mut final_r10),
            None => final_r10(r),
        };
        let mut final_r8 = |r: &[Rec]| match r9 {
            Some(pass) => pass.extend(r, &mut final_r9),
            None => final_r9(r),
        };
        let mut final_r7 = |r: &[Rec]| match r8 {
            Some(pass) => pass.extend(r, &mut final_r8),
            None => final_r8(r),
        };
        let mut final_r6 = |r: &[Rec]| match r7 {
            Some(pass) => pass.extend(r, &mut final_r7),
            None => final_r7(r),
        };
        let mut final_r5 = |r: &[Rec]| match r6 {
            Some(pass) => pass.extend(r, &mut final_r6),
            None => final_r6(r),
        };
        let mut final_r4 = |r: &[Rec]| match r5 {
            Some(pass) => pass.extend(r, &mut final_r5),
            None => final_r5(r),
        };
        let mut final_r3 = |r: &[Rec]| match r4 {
            Some(pass) => pass.extend(r, &mut final_r4),
            None => final_r4(r),
        };
        let mut emit = |r: Rec| match r3 {
            Some(pass) => pass.single(r, &mut final_r3),
            None => final_r3(std::slice::from_ref(&r)),
        };
        for &row in rows {
            let rec = Rec::from_row(row);
            match stage_a_step(&mut self.const_val, &mut self.val_stack, rec) {
                Some(r) => self.eng.push(r, &mut emit),
                None => self.stage_a_killed += 1,
            }
        }
    }

    pub fn finish(mut self) -> Stats {
        let sink = &mut self.sink;
        let r3 = &mut self.r3;
        let r4 = &mut self.r4;
        let r5 = &mut self.r5;
        let r6 = &mut self.r6;
        let r7 = &mut self.r7;
        let r8 = &mut self.r8;
        let r9 = &mut self.r9;
        let r10 = &mut self.r10;
        let mut final_r10 = |rows: &[Rec]| {for r in rows {sink(&r.to_op());}};
        let mut final_r9 = |r: &[Rec]| match r10 {
            Some(pass) => pass.extend(r, &mut final_r10),
            None => final_r10(r),
        };
        let mut final_r8 = |r: &[Rec]| match r9 {
            Some(pass) => pass.extend(r, &mut final_r9),
            None => final_r9(r),
        };
        let mut final_r7 = |r: &[Rec]| match r8 {
            Some(pass) => pass.extend(r, &mut final_r8),
            None => final_r8(r),
        };
        let mut final_r6 = |r: &[Rec]| match r7 {
            Some(pass) => pass.extend(r, &mut final_r7),
            None => final_r7(r),
        };
        let mut final_r5 = |r: &[Rec]| match r6 {
            Some(pass) => pass.extend(r, &mut final_r6),
            None => final_r6(r),
        };
        let mut final_r4 = |r: &[Rec]| match r5 {
            Some(pass) => pass.extend(r, &mut final_r5),
            None => final_r5(r),
        };
        let mut final_r3 = |r: &[Rec]| match r4 {
            Some(pass) => pass.extend(r, &mut final_r4),
            None => final_r4(r),
        };
        let mut emit = |r: Rec| match r3 {
            Some(pass) => pass.single(r, &mut final_r3),
            None => final_r3(std::slice::from_ref(&r)),
        };
        // This sink is consumed. Walk the same global list in order,
        // without unlinking each wire from a graph about to be dropped.
        let mut id=self.eng.gh;
        while id!=NIL {
            let rec=self.eng.slots[id as usize].rec;
            self.eng.record_out_stats(&rec);
            emit(rec);
            id=self.eng.slots[id as usize].gn;
        }
        let mut st = self.eng.stats;
        if let Some(pass) = self.r3 {
            pass.finish_batch(&mut st, &mut final_r3);
        }
        if let Some(pass) = self.r4 {
            pass.finish_batch(&mut st, &mut final_r4);
        }
        if let Some(pass) = self.r5 {
            pass.finish_batch(&mut st, &mut final_r5);
        }
        if let Some(pass) = self.r6 {
            pass.finish_batch(&mut st, &mut final_r6);
        }
        if let Some(pass) = self.r7 {
            pass.finish_batch(&mut st, &mut final_r7);
        }
        if let Some(pass) = self.r8 {
            pass.finish_batch(&mut st, &mut final_r8);
        }
        if let Some(pass) = self.r9 {
            pass.finish_batch(&mut st, &mut final_r9);
        }
        if let Some(pass) = self.r10 {
            pass.finish_batch(&mut st, &mut final_r10);
        }
        st.stage_a_killed = self.stage_a_killed;
        st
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
            [12, 3, 2, NONE],          // conditional Hmr(q3 -> b2): q3 is |0> INSIDE Push(b1)!
            [7, 3, NONE, NONE],        // dead inside Push(b1) (when b1=1 q3=|0>; when b1=0 skipped)!
            [16, NONE, NONE, NONE],    // Pop: q3 reverts to Unknown!
            [7, 3, NONE, NONE],        // MUST survive AFTER Pop (when b1=0 q3 may be |1>)!
            [6, 2, NONE, NONE],        // X(2): q2 becomes |1>
            [13, 2, 4, 3],             // simplifies to CX(4,3) (not killed, -1 CCX)!
        ];
        let (ap1, _, raw_t1, opt_t1) = verify_equiv(&rows1);
        assert_eq!(ap1.stage_a_killed, 5);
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

        // 5. Multi-phase (3..=5 Z/CZ) + CX;CCX;CX + CX;CCZ;CX exact checks!
        let rows5: Vec<Row> = vec![
            // 3-phase (0 CCZ): CCX(0,1,2) ; Z(2) ; CZ(2,0) ; CZ(2,1) ; CCX(0,1,2) -> -2 CCX!
            [13, 0, 1, 2], [7, 2, NONE, NONE], [9, 2, 0, NONE], [9, 2, 1, NONE], [13, 0, 1, 2],
            // 3-phase (1 CCZ): CCX(0,1,2) ; Z(2) ; CZ(2,0) ; CZ(2,3) ; CCX(0,1,2) -> 1 CCZ (-1 T)!
            [13, 0, 1, 2], [7, 2, 1, NONE], [9, 2, 0, NONE], [9, 2, 3, NONE], [13, 0, 1, 2],
            // CX(0,1) ; CCX(0,1,2) ; CX(0,1) -> CCX(0,1,2) ; CX(0,2) (-1 op)!
            [8, 0, 1, NONE], [13, 0, 1, 2], [8, 0, 1, NONE],
            // CX(0,1) ; [CCX(0,1,4);CZ(4,3);CCX(0,1,4) -> CCZ(0,1,3)] ; CX(0,1) -> CCZ(0,1,3) ; CZ(0,3)!
            [8, 0, 1, NONE], [13, 0, 1, 4], [9, 4, 3, NONE], [13, 0, 1, 4], [8, 0, 1, NONE],
        ];
        let (_, f5, raw_t5, opt_t5) = verify_equiv(&rows5);
        assert!(opt_t5 < raw_t5, "rows5 failed to reduce T: raw={raw_t5} opt={opt_t5} f5={:?}", f5);

        // 6. Randomized adversarial fuzz (250 cases) over 6 qubits & 4 bits with scopes/Hmr/BitInvert
        let mut rng: u64 = 0x9e37_79b9_7f4a_7c15;
        let mut next_u64 = || -> u64 {
            rng ^= rng << 13;
            rng ^= rng >> 7;
            rng ^= rng << 17;
            rng
        };
        for _case in 0..250 {
            let mut r = Vec::new();
            let mut depth = 0usize;
            for _ in 0..65 {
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

    #[test]
    fn test_algebra_and_transfer2_adversarial_fuzz() {
        use crate::point_add::algebra;
        use crate::point_add::row_a_post::cleanup;
        // 512 declared inputs (0..512), 114 clean ancillas (512..626); test 200 adversarial NCT+Hmr+Z+CZ+Push/Pop
        // circuits on qubits {0..6, 512..516} verifying bit-for-bit identical (qubits, bits, phase) on stock Simulator!
        let declared: Vec<usize> = (0..512).collect();
        let active_q: [u16; 10] = [0, 1, 2, 3, 4, 5, 512, 513, 514, 515];
        let mut rng: u64 = 0x517c_c1b7_2722_0a95;
        let mut next = || -> u64 {
            rng ^= rng << 13;
            rng ^= rng >> 7;
            rng ^= rng << 17;
            rng
        };
        let mut total_late = 0u64;
        let mut total_early = 0u64;
        let mut total_alg_live = 0u64;
        let mut total_join_eq = 0u64;
        let mut total_join_mrg = 0u64;
        let mut total_join_ph = 0u64;
        for case in 0..200usize {
            let mut rows: Vec<Row> = Vec::new();
            let mut depth = 0usize;
            for _ in 0..160 {
                let qa = active_q[(next() as usize) % active_q.len()];
                let mut qb = active_q[(next() as usize) % active_q.len()];
                if qb == qa { qb = active_q[((next() as usize) + 1) % active_q.len()]; if qb == qa { qb = active_q[0]; if qb == qa { qb = active_q[1]; } } }
                let mut qc = active_q[(next() as usize) % active_q.len()];
                while qc == qa || qc == qb { qc = active_q[(next() as usize) % active_q.len()]; }
                let bit = (next() % 4) as u16;
                let cond = if (next() & 3) == 0 { bit } else { NONE };
                match next() % 12 {
                    0 => rows.push([6, qa, NONE, NONE]),
                    1 => rows.push([7, qa, cond, NONE]),
                    2 | 3 => rows.push([8, qa, qb, NONE]),
                    4 => rows.push([9, qa, qb, cond]),
                    5..=8 => rows.push([13, qa, qb, qc]),
                    9 => rows.push([12, qa, bit, NONE]),
                    10 if depth < 2 => { depth += 1; rows.push([15, bit, NONE, NONE]); }
                    11 if depth > 0 => { depth -= 1; rows.push([16, NONE, NONE, NONE]); }
                    _ => rows.push([13, qa, qb, qc]),
                }
            }
            while depth > 0 {
                depth -= 1;
                rows.push([16, NONE, NONE, NONE]);
            }
            let mut alg = algebra::Reduce::new(&declared);
            let mut alg_out = Vec::new();
            alg.block(&rows, &mut alg_out);
            alg.finish();
            total_alg_live += alg.stats.ccx_live;

            cleanup::OPS_NO_JOIN_MERGE.store(false, std::sync::atomic::Ordering::Relaxed);
            let mut cl = cleanup::Cleanup::new_with_limits_bit(&declared, 0, 626, 4_200_000_000, 65_500);
            let mut cl_out = Vec::new();
            cl.block(&alg_out, &mut cl_out);
            cl.finish(&mut cl_out);
            total_late += cl.transfer.tx.late;
            total_early += cl.transfer.tx.early;
            total_join_eq += cl.join.equal;
            total_join_mrg += cl.join.merged;
            total_join_ph += cl.join.phase;

            cleanup::OPS_NO_JOIN_MERGE.store(true, std::sync::atomic::Ordering::Relaxed);
            let mut cl_nomrg = cleanup::Cleanup::new_with_limits_bit(&declared, 0, 626, 4_200_000_000, 65_500);
            let mut cl_nomrg_out = Vec::new();
            cl_nomrg.block(&alg_out, &mut cl_nomrg_out);
            cl_nomrg.finish(&mut cl_nomrg_out);
            cleanup::OPS_NO_JOIN_MERGE.store(false, std::sync::atomic::Ordering::Relaxed);

            let mut q_init = vec![0u64; 626];
            let mut b_init = vec![0u64; 8];
            for shot in 0..64u64 {
                for i in 0..6 {
                    if ((shot >> i) & 1) != 0 {
                        q_init[i] |= 1u64 << shot;
                    }
                }
                let bm = shot ^ (shot >> 2);
                for b in 0..4 {
                    if ((bm >> b) & 1) != 0 {
                        b_init[b] |= 1u64 << shot;
                    }
                }
            }
            let run = |rs: &[Row]| -> (Vec<u64>, Vec<u64>, u64) {
                let mut h = Shake256::default();
                sha3::digest::Update::update(&mut h, &[(case as u8).wrapping_add(7); 32]);
                let mut xof = h.finalize_xof();
                let mut sim = Simulator::new(626, 8, &mut xof);
                sim.qubits.copy_from_slice(&q_init);
                sim.bits.copy_from_slice(&b_init);
                let ops: Vec<Op> = rs.iter().map(|&r| row_to_op(r)).collect();
                let mut st = SimExecState::new();
                sim.apply_chunk(&mut st, ops.iter());
                (sim.qubits, sim.bits, sim.phase)
            };
            let ref_res = run(&rows);
            let alg_res = run(&alg_out);
            let cl_res = run(&cl_out);
            let cl_nm_res = run(&cl_nomrg_out);
            assert_eq!(ref_res, alg_res, "algebra::Reduce mismatch on fuzz case {case}");
            assert_eq!(ref_res, cl_res, "Cleanup+join(merge)+transfer2 mismatch on fuzz case {case}");
            assert_eq!(ref_res, cl_nm_res, "Cleanup+join(nomrg)+transfer2 mismatch on fuzz case {case}");
        }
        eprintln!(
            "[M] FUZZ 200/200 PASS (64 shots each = 12,800/12,800 exact) | alg_live={} tx_late={} tx_early={} join(eq={},mrg={},ph={})",
            total_alg_live, total_late, total_early, total_join_eq, total_join_mrg, total_join_ph
        );
    }

    #[test]
    fn test_q625_winwin_postpass_fuzz() {
        use std::sync::atomic::Ordering;
        use crate::point_add::{algebra, post_pass, row_a_post::cleanup};

        let mut q_init6 = [0u64; 6];
        let mut b_init4 = [0u64; 4];
        for shot in 0..64u64 {
            for q in 0..6 {
                if ((shot >> q) & 1) != 0 { q_init6[q] |= 1u64 << shot; }
            }
            let bm = shot ^ (shot >> 2);
            for b in 0..4 {
                if ((bm >> b) & 1) != 0 { b_init4[b] |= 1u64 << shot; }
            }
        }

        // 1. Explicit exactness + firing checks for EVERY new strict win-win rule!
        let schn_unit_cases: &[(&str, Vec<Row>, usize)] = &[
            ("cx_ccx_same_ctrls", vec![[8, 0, 1, NONE], [13, 0, 1, 2], [8, 0, 1, NONE]], 2),
            ("ccx_cx_cond_same_ctrls", vec![[13, 0, 1, 2], [8, 1, 0, 0], [13, 0, 1, 2]], 2),
            ("ccx_ccx_targ_shared", vec![[13, 0, 1, 2], [13, 0, 2, 3], [13, 0, 1, 2]], 2),
            ("ccx_ccx_ctrl_shared", vec![[13, 0, 1, 2], [13, 1, 3, 0], [13, 0, 1, 2]], 2),
            (
                "non_adj_swap_pair",
                vec![
                    [8, 0, 1, NONE], [6, 4, NONE, NONE], [8, 1, 0, NONE], [7, 5, NONE, NONE], [8, 0, 1, NONE],
                    [8, 1, 0, NONE], [8, 0, 1, NONE], [8, 1, 0, NONE],
                ],
                2,
            ),
        ];
        post_pass::ENABLE_UNCOND_SWAP.store(true, Ordering::Relaxed);
        for (name, rows, max_out) in schn_unit_cases {
            let out = post_pass::run_tail_schn_swp(rows.clone(), 12);
            assert!(out.len() <= *max_out, "schn unit {} did not fire: in={} out={}", name, rows.len(), out.len());
            assert!(out.iter().all(|r| r[0] != 10 && r[0] != 14));
            let r1 = run_ops_on_sim(&rows.iter().map(|&r| row_to_op(r)).collect::<Vec<_>>(), &q_init6, &b_init4, 42);
            let r2 = run_ops_on_sim(&out.iter().map(|&r| row_to_op(r)).collect::<Vec<_>>(), &q_init6, &b_init4, 42);
            assert_eq!((r1.0, r1.1, r1.2), (r2.0, r2.1, r2.2), "schn unit {} semantic mismatch", name);
        }

        // 2. Unit check for Clean (dirty 4-ctrl MCX 8 CCX -> 5 clean CCX using clean q7,q8 = |0>)!
        let mut q_init10 = [0u64; 10];
        for shot in 0..64u64 {
            for q in 0..6 {
                if ((shot >> q) & 1) != 0 { q_init10[q] |= 1u64 << shot; }
            }
            if ((shot ^ (shot >> 3)) & 1) != 0 { q_init10[6] |= 1u64 << shot; }
        }
        // Controls [0,1,2,3], dirty [4,5], target 6 (8 CCX -> 5 CCX using clean q7,q8 = |0>!)
        let dirty4_ok: Vec<Row> = vec![
            [13, 0, 1, 4], [13, 4, 2, 5], [13, 5, 3, 6], [13, 4, 2, 5],
            [13, 0, 1, 4], [13, 4, 2, 5], [13, 5, 3, 6], [13, 4, 2, 5],
        ];
        let mut clp = post_pass::ladder::clean::Clean::new_declared(10, 1024, &[0, 1, 2, 3, 4, 5, 6]);
        let mut clp_out = Vec::new();
        clp.block(&dirty4_ok, &mut clp_out);
        clp.finish(&mut |_| {});
        assert_eq!(clp_out.len(), 5, "Clean must shrink 4-ctrl dirty ladder 8 -> 5 CCX, got {}", clp_out.len());
        let run_sim10 = |rows_in: &[Row]| -> (Vec<u64>, Vec<u64>, u64) {
            let ops: Vec<Op> = rows_in.iter().map(|&r| row_to_op(r)).collect();
            let mut h = Shake256::default();
            sha3::digest::Update::update(&mut h, &[77u8; 32]);
            let mut xof = h.finalize_xof();
            let mut sim = Simulator::new(10, 4, &mut xof);
            sim.qubits.copy_from_slice(&q_init10);
            sim.bits.copy_from_slice(&b_init4);
            let mut st = SimExecState::new();
            sim.apply_chunk(&mut st, ops.iter());
            (sim.qubits, sim.bits, sim.phase)
        };
        assert_eq!(run_sim10(&dirty4_ok), run_sim10(&clp_out), "Clean 4-ctrl ladder semantic mismatch");

        // 2b. Unit check for Peel+KG 1-clean-ancilla fallback in Clean (5-ctrl dirty 12 CCX -> 7 CCX + 4 X = 11 ops using ONLY 1 clean wire q9 = |0>!)
        let dirty5_ok: Vec<Row> = vec![
            [13, 0, 1, 5], [13, 5, 2, 6], [13, 6, 3, 7], [13, 7, 4, 8], [13, 6, 3, 7], [13, 5, 2, 6],
            [13, 0, 1, 5], [13, 5, 2, 6], [13, 6, 3, 7], [13, 7, 4, 8], [13, 6, 3, 7], [13, 5, 2, 6],
        ];
        let mut clp5 = post_pass::ladder::clean::Clean::new_declared(10, 1024, &[0, 1, 2, 3, 4, 5, 6, 7, 8]);
        let mut clp5_out = Vec::new();
        clp5.block(&dirty5_ok, &mut clp5_out);
        clp5.finish(&mut |_| {});
        let ccx5 = clp5_out.iter().filter(|r| r[0] == 13).count();
        assert_eq!(ccx5, 7, "Clean+KG must shrink 5-ctrl dirty 12 CCX -> 7 CCX with 1 clean wire, got {}", ccx5);
        assert_eq!(clp5_out.len(), 11, "Clean+KG 5-ctrl total ops must be 11, got {}", clp5_out.len());
        assert_eq!(run_sim10(&dirty5_ok), run_sim10(&clp5_out), "Clean+KG 5-ctrl ladder semantic mismatch");

        // 3. 200-case (12,800-shot) adversarial NCT+Hmr+Z+CZ+condCX+Push/Pop+dirty-ladders fuzz through FULL chain!
        let declared: Vec<usize> = (0..512).collect();
        let active_q: [u16; 12] = [0, 1, 2, 3, 4, 5, 6, 7, 512, 513, 514, 515];
        let mut rng: u64 = 0x9e37_79b9_7f4a_7c15;
        let mut next = || -> u64 {
            rng ^= rng << 13;
            rng ^= rng >> 7;
            rng ^= rng << 17;
            rng
        };
        let mut tot_in = 0usize;
        let mut tot_out = 0usize;
        let mut tot_clean_repl = 0u64;
        let mut tot_clean_saved = 0u64;
        post_pass::set_pp_ops_clean(true);
        post_pass::ENABLE_LADDER.store(true, Ordering::Relaxed);
        post_pass::ENABLE_UNCOND_SWAP.store(true, Ordering::Relaxed);
        post_pass::ENABLE_CLEAN_STAGE.store(1, Ordering::Relaxed);
        for case in 0..200usize {
            let mut rows: Vec<Row> = Vec::new();
            let mut depth = 0usize;
            for _ in 0..140 {
                let qa = active_q[(next() as usize) % active_q.len()];
                let mut qb = active_q[(next() as usize) % active_q.len()];
                while qb == qa { qb = active_q[(next() as usize) % active_q.len()]; }
                let mut qc = active_q[(next() as usize) % active_q.len()];
                while qc == qa || qc == qb { qc = active_q[(next() as usize) % active_q.len()]; }
                let bit = (next() % 4) as u16;
                let cond = if (next() & 3) == 0 { bit } else { NONE };
                match next() % 15 {
                    0 => rows.push([6, qa, NONE, NONE]),
                    1 => rows.push([7, qa, cond, NONE]),
                    2..=4 => rows.push([8, qa, qb, NONE]),
                    5 => rows.push([8, qa, qb, cond]),
                    6 => rows.push([9, qa, qb, cond]),
                    7..=9 => rows.push([13, qa, qb, qc]),
                    10 => rows.push([12, qa, bit, NONE]),
                    11 if depth < 2 => { depth += 1; rows.push([15, bit, NONE, NONE]); }
                    12 if depth > 0 => { depth -= 1; rows.push([16, NONE, NONE, NONE]); }
                    13 => {
                        // Inject 3-control dirty ladder (4 CCX) to exercise Ladder + Rotation + Group + Clean!
                        let mut p = [0u16; 5];
                        for idx in 0..5 {
                            loop {
                                let cand = active_q[(next() as usize) % 8];
                                if !p[..idx].contains(&cand) { p[idx] = cand; break; }
                            }
                        }
                        rows.extend([
                            [13, p[0], p[1], p[3]], [13, p[3], p[2], p[4]],
                            [13, p[0], p[1], p[3]], [13, p[3], p[2], p[4]],
                        ]);
                    }
                    _ => {
                        // Inject 4-control dirty ladder (8 CCX)!
                        let mut p = [0u16; 7];
                        for idx in 0..7 {
                            loop {
                                let cand = active_q[(next() as usize) % 8];
                                if !p[..idx].contains(&cand) { p[idx] = cand; break; }
                            }
                        }
                        rows.extend([
                            [13, p[0], p[1], p[4]], [13, p[4], p[2], p[5]], [13, p[5], p[3], p[6]], [13, p[4], p[2], p[5]],
                            [13, p[0], p[1], p[4]], [13, p[4], p[2], p[5]], [13, p[5], p[3], p[6]], [13, p[4], p[2], p[5]],
                        ]);
                    }
                }
            }
            while depth > 0 {
                depth -= 1;
                rows.push([16, NONE, NONE, NONE]);
            }
            tot_in += rows.len();

            // Full chain: run_chunk_width(Rgp[Ladder+Rot+Grp+Post] -> Ncomp -> Schn(15) -> Swp)
            // -> Algebra -> Cleanup(Clean+Spin+Coat+ExtAlg+Join+Transfer) -> TailSchnSwp(15) -> OpFoldSink
            let sp_out = post_pass::run_chunk_width(rows.clone(), post_pass::RECIPE, 625);
            let mut alg = algebra::Reduce::new(&declared);
            let mut alg_out = Vec::new();
            alg.block(&sp_out, &mut alg_out);
            alg.finish();

            let mut cl = cleanup::Cleanup::new_with_limits_bit_clean(&declared, 0, 625, 4_200_000_000, 65_500, true);
            let mut cl_out = Vec::new();
            cl.block(&alg_out, &mut cl_out);
            cl.finish(&mut cl_out);
            if let Some(cpass) = cl.clean.as_ref() {
                tot_clean_repl += cpass.counts.replaced;
                tot_clean_saved += cpass.counts.saved;
            }

            let tail_out = post_pass::run_tail_schn_swp(cl_out, 12);
            assert!(tail_out.iter().all(|r| r[0] != 10 && r[0] != 14));
            let mut fold_ops: Vec<Op> = Vec::new();
            let mut fold = OpFoldSink::new(|op| fold_ops.push(*op));
            fold.push_rows(&tail_out);
            fold.finish();
            tot_out += fold_ops.len();

            let mut q_init = vec![0u64; 625];
            let mut b_init = vec![0u64; 8];
            for shot in 0..64u64 {
                for i in 0..8 {
                    if ((shot.wrapping_mul(29) >> i) & 1) != 0 { q_init[i] |= 1u64 << shot; }
                }
                let bm = shot ^ (shot >> 2);
                for b in 0..4 {
                    if ((bm >> b) & 1) != 0 { b_init[b] |= 1u64 << shot; }
                }
            }
            let run_ops = |ops: &[Op]| -> (Vec<u64>, Vec<u64>, u64) {
                let mut h = Shake256::default();
                sha3::digest::Update::update(&mut h, &[(case as u8).wrapping_add(19); 32]);
                let mut xof = h.finalize_xof();
                let mut sim = Simulator::new(625, 8, &mut xof);
                sim.qubits.copy_from_slice(&q_init);
                sim.bits.copy_from_slice(&b_init);
                let mut st = SimExecState::new();
                sim.apply_chunk(&mut st, ops.iter());
                (sim.qubits, sim.bits, sim.phase)
            };
            let raw_ops: Vec<Op> = rows.iter().map(|&r| row_to_op(r)).collect();
            let ref_res = run_ops(&raw_ops);
            let new_res = run_ops(&fold_ops);
            assert_eq!(ref_res, new_res, "Q=625 win-win full-chain mismatch on fuzz case {case}");
        }
        post_pass::set_pp_ops_clean(false);
        assert!(tot_clean_repl > 0, "Clean pass never fired in fuzz!");
        eprintln!(
            "[M] Q625_WINWIN_POSTPASS_FUZZ 6/6 unit + 200/200 (12,800/12,800 exact shots) PASS | in={} out={} clean_repl={} clean_saved={}",
            tot_in, tot_out, tot_clean_repl, tot_clean_saved
        );
    }

    #[test]
    fn bench_q625_winwin_ablation() {
        use std::sync::atomic::Ordering;
        use crate::point_add::{
            cuts_625_wire, cuts_628_wire::AlgebraSink,
            post_pass::{self, StreamPostConfig, StreamPostPass, TailSchnSwpSink},
            row_a_post::RowAChainSink,
            walkpair_k5,
        };

        // Entry-accurate 512-qubit declaration prefixes:
        // - W1_625 / ScanIp_625: 0..512 nonzero, 512..625 clean |0> (113 wires)
        // - I2_625 / I4_625: r=0..128, y=256..512, pass=512..623 (495 nonzero) + 128..145 (17 conservative), leaving 145..256 ++ [623,624] clean |0>
        let mut pfx_walk: Vec<Row> = Vec::with_capacity(512);
        for i in 0..256u16 { pfx_walk.push([2, 0, i, NONE]); }
        for i in 0..256u16 { pfx_walk.push([2, 1, 256 + i, NONE]); }
        let mut pfx_big4: Vec<Row> = Vec::with_capacity(512);
        for i in 0..145u16 { pfx_big4.push([2, 0, i, NONE]); }
        for i in 256..623u16 { pfx_big4.push([2, 1, i, NONE]); }
        assert_eq!(pfx_big4.len(), 512);

        // (name, ladder_in_rgp, uncond_swap, clean_stage_c1, tail_spin_coat)
        let ab_variants: &[(&str, bool, bool, u8, bool)] = &[
            ("BASE_CORE",   false, false, 0, false),
            ("POST_WINWIN", true,  true,  1, true),
        ];

        for seg_idx in 0..3usize {
            let (seg_name, pfx, raw_rows): (&str, &[Row], Vec<Row>) = match seg_idx {
                0 => ("I2_625", &pfx_big4, crate::point_add::cuts_big4_wire::wired_i2_625().0),
                1 => ("I4_625", &pfx_big4, crate::point_add::cuts_big4_wire::wired_i4_625_s2spare().0),
                _ => {
                    let mut w1 = Vec::with_capacity(210_000_000);
                    {
                        let mut sink = |r: Row| w1.push(r);
                        let mut e = walkpair_k5::Emit::streaming(&mut sink, 625);
                        walkpair_k5::emit_w1_k5_e19_625(&mut e, cuts_625_wire::resolve_walk_cfg_625());
                    }
                    ("W1_625", &pfx_walk, w1)
                }
            };
            let mut base_ops = 0usize;
            let mut base_t = 0usize;
            for &(vname, lad, usw, cst, tsc) in ab_variants {
                let t0 = std::time::Instant::now();
                post_pass::set_pp_ops_clean(true);
                post_pass::ENABLE_LADDER.store(lad, Ordering::Relaxed);
                post_pass::ENABLE_UNCOND_SWAP.store(usw, Ordering::Relaxed);
                post_pass::ENABLE_CLEAN_STAGE.store(cst, Ordering::Relaxed);
                post_pass::TAIL_SPIN_COAT.store(tsc, Ordering::Relaxed);
                post_pass::set_pp_peep_allow_ctrlxx_half(false);

                let mut sp_cfg = StreamPostConfig::default();
                sp_cfg.max_width = 625;
                sp_cfg.threads = 2;
                sp_cfg.log = false;
                let mut final_ops = 0usize;
                let mut final_t = 0usize;
                let mut max_q = 0u16;
                let (st_sp, st_alg, st_ra, st_tail, _st_fold) = {
                    let mut fold = OpFoldSink::new(|op: &Op| {
                        final_ops += 1;
                        if matches!(op.kind, OperationType::CCX | OperationType::CCZ) {
                            final_t += 1;
                        }
                        if matches!(
                            op.kind,
                            OperationType::X | OperationType::Z | OperationType::CX | OperationType::CZ
                                | OperationType::Hmr | OperationType::CCX | OperationType::CCZ
                        ) {
                            for &q in &[op.q_target, op.q_control1, op.q_control2] {
                                if q != crate::circuit::NO_QUBIT && (q.0 as u16) > max_q {
                                    max_q = q.0 as u16;
                                }
                            }
                        }
                    });
                    let mut tail = TailSchnSwpSink::new_default(|rows: &[Row]| fold.push_rows(rows));
                    let mut rowa = RowAChainSink::new(625, |rows: &[Row]| tail.push_slice(rows));
                    let mut alg = AlgebraSink::new(625, |rows: &[Row]| rowa.push_slice(rows));
                    let mut pp = StreamPostPass::new(sp_cfg, |rows: &[Row]| alg.push_slice(rows));
                    pp.push_slice(pfx);
                    pp.push_row([15, 768, NONE, NONE]);
                    pp.enter_body_scope();
                    pp.push_slice(&raw_rows);
                    pp.enter_finish_scope();
                    pp.push_row([16, 768, NONE, NONE]);
                    let s1 = pp.finish();
                    let (s2, _, _) = alg.finish();
                    let s3 = rowa.finish();
                    let s4 = tail.finish();
                    let s5 = fold.finish();
                    (s1, s2, s3, s4, s5)
                };
                post_pass::set_pp_ops_clean(false);
                post_pass::set_pp_peep_allow_ctrlxx_half(false);
                post_pass::ENABLE_LADDER.store(true, Ordering::Relaxed);
                post_pass::ENABLE_UNCOND_SWAP.store(true, Ordering::Relaxed);
                post_pass::ENABLE_CLEAN_STAGE.store(1, Ordering::Relaxed);
                post_pass::TAIL_SPIN_COAT.store(true, Ordering::Relaxed);

                let body = final_ops.saturating_sub(514);
                if base_ops == 0 {
                    base_ops = body;
                    base_t = final_t;
                }
                let d_ops = body as isize - base_ops as isize;
                let d_t = final_t as isize - base_t as isize;
                let d_eff = d_t + d_ops;
                eprintln!(
                    "WINWIN {:10} {:14} raw={:10} sp={:10} alg={:10} ra={:10} -> FINAL={:10} ({:+9}) T={:10} ({:+9}) dEff(T+O)={:+10} mq={} t={:.1}s",
                    seg_name, vname, raw_rows.len(),
                    st_sp.post_ops, st_alg.out_rows, st_ra.out_rows,
                    body, d_ops, final_t, d_t, d_eff, max_q, t0.elapsed().as_secs_f64()
                );
                let _ = st_tail;
            }
            drop(raw_rows);
        }
    }
}
