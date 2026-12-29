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

#[derive(Clone, Copy, Eq, Debug)]
pub struct Rec {
    pub kind: u16,
    pub a: u16,
    pub b: u16,
    pub c: u16,
    pub cond: u16,
}

impl PartialEq for Rec {
    #[inline(always)]
    fn eq(&self,r:&Self)->bool {
        (self.a==r.a) & (self.b==r.b) & (self.c==r.c)
            & (self.kind==r.kind) & (self.cond==r.cond)
    }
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
            14 => Self::ccz(r[1], r[2], r[3], NONE),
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

    /// Lossless `Op -> Rec` conversion for the 14 active gate/control kinds emitted by this
    /// pipeline: unconditioned `CCX`/`Hmr`, optionally conditioned `X`/`Z`/`CX`/`CZ`/`CCZ`,
    /// classical bit ops, and qubit/classical `AppendToRegister` (`kind == 2`/`18`).
    /// Conditioned `CCX` and conditioned `Hmr` are outside the `Rec` contract and panic.
    #[inline]
    pub fn from_op(o: &Op) -> Option<Self> {
        use OperationType::*;
        let bit = |x: BitId| if x == NO_BIT { NONE } else { x.0 as u16 };
        match o.kind {
            Register => Some(Self {
                kind: 1,
                a: o.r_target.0 as u16,
                b: NONE,
                c: NONE,
                cond: NONE,
            }),
            AppendToRegister => {
                if o.c_target != NO_BIT {
                    Some(Self {
                        kind: 18,
                        a: o.r_target.0 as u16,
                        b: bit(o.c_target),
                        c: NONE,
                        cond: NONE,
                    })
                } else {
                    Some(Self {
                        kind: 2,
                        a: o.r_target.0 as u16,
                        b: o.q_target.0 as u16,
                        c: NONE,
                        cond: NONE,
                    })
                }
            }
            BitInvert | BitStore0 | BitStore1 => Some(Self {
                kind: o.kind as u16,
                a: bit(o.c_target),
                b: bit(o.c_condition),
                c: NONE,
                cond: NONE,
            }),
            X => Some(Self::x(o.q_target.0 as u16, bit(o.c_condition))),
            Z => Some(Self::z(o.q_target.0 as u16, bit(o.c_condition))),
            CX => Some(Self::cx(
                o.q_control1.0 as u16,
                o.q_target.0 as u16,
                bit(o.c_condition),
            )),
            CZ => Some(Self::cz(
                o.q_control1.0 as u16,
                o.q_target.0 as u16,
                bit(o.c_condition),
            )),
            Hmr => {
                assert!(
                    o.c_condition == NO_BIT,
                    "almond_post: conditioned Hmr unsupported (cond={:?})",
                    o.c_condition
                );
                Some(Self {
                    kind: 12,
                    a: o.q_target.0 as u16,
                    b: bit(o.c_target),
                    c: NONE,
                    cond: NONE,
                })
            }
            CCX => {
                assert!(
                    o.c_condition == NO_BIT,
                    "almond_post: conditioned CCX unsupported (cond={:?})",
                    o.c_condition
                );
                Some(Self::ccx(
                    o.q_control2.0 as u16,
                    o.q_control1.0 as u16,
                    o.q_target.0 as u16,
                ))
            }
            CCZ => Some(Self::ccz(
                o.q_control2.0 as u16,
                o.q_control1.0 as u16,
                o.q_target.0 as u16,
                bit(o.c_condition),
            )),
            PushCondition => Some(Self {
                kind: 15,
                a: bit(o.c_condition),
                b: NONE,
                c: NONE,
                cond: NONE,
            }),
            PopCondition => Some(Self {
                kind: 16,
                a: NONE,
                b: NONE,
                c: NONE,
                cond: NONE,
            }),
            _ => None,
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
        1 if r.a >= 0xF000 => { out[0] = (r.a - 0xF000, 2); 1 }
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
// Cache capacity only, never a live graph. At most one 16 MiB
// buffer across all callers, acquired without waiting. Each new row
// overwrites a complete slot before linking.
static SLOT_POOL:std::sync::Mutex<Vec<Slot>>=std::sync::Mutex::new(Vec::new());

#[derive(Clone,Copy)]
struct FlatRow19 {rec:Rec,prev:[u32;3],frm:u32}
static FLAT_POOL:std::sync::Mutex<Vec<FlatRow19>>=std::sync::Mutex::new(Vec::new());
struct CascadeEngine {
    compact:bool,
    flat_rows:Vec<FlatRow19>,
    slots: Vec<Slot>,
    cap: usize,
    kk: usize,
    allow_ccz: bool,
    flg: Vec<u8>,
    gh: u32,
    gt: u32,
    recent: Vec<[u64;2]>,
    qh: Vec<u32>,
    qt: Vec<(u32,u32)>,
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
            compact:cap==DEFAULT_CAP,
            flat_rows:if cap==DEFAULT_CAP {
                FLAT_POOL.try_lock().ok().and_then(|mut buf|{
                    if buf.capacity()==cap {Some(std::mem::take(&mut *buf))}else{None}
                }).unwrap_or_else(||Vec::with_capacity(cap))
            }else{Vec::new()},
            slots: if cap==DEFAULT_CAP {
                SLOT_POOL.try_lock().ok().and_then(|mut cache| {
                    if cache.capacity()==cap {Some(std::mem::take(&mut *cache))} else {None}
                }).unwrap_or_else(||Vec::with_capacity(cap))
            } else {Vec::with_capacity(cap)},
            kk,
            allow_ccz,
            flg: Vec::with_capacity(cap),
            gh: NIL,
            gt: NIL,
            recent: vec![[0;2];NQ],
            qh: vec![NIL; NQ],
            qt: vec![(if cap==DEFAULT_CAP{0}else{NIL},0); NQ],
            free: Vec::with_capacity(cap),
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

    // Allocate a new slot on first use. Recycled indices are
    // always below len, even after middle insertions.
    #[inline]
    fn set_rec(&mut self,s:u32,r:Rec) {
        let (qi,rl,nq)=match r.kind {
            13=>([r.c,r.a,r.b],[1,0,0],3),
            8=>([r.b,r.a,NONE],[1,0,0],2),
            6=>([r.a,NONE,NONE],[1,0,0],1),
            _=>{
                let mut rg=[(NONE,0u8);3];
                let n=roles(&r,&mut rg);
                (rg.map(|x|x.0),rg.map(|x|x.1),n as u8)
            }
        };
        let row=Slot{rec:r,lab:0,frm:0,gn:NIL,gp:NIL,qi,rl,nq,qn:[NIL;3],qp:[NIL;3]};
        if s as usize==self.slots.len() {
            self.slots.push(row);
            self.flg.push(0);
        } else {self.slots[s as usize]=row;}
    }

    #[inline]
    fn link_tail(&mut self,s:u32) {
        let i=s as usize;
        let node=&self.slots[i];
        let labels=node.qi;
        let count=node.nq as usize;
        for j in 0..3 {
            if j>=count {break;}
            let q=labels[j];
            let (p,sp)=self.qt[q as usize];
            self.slots[i].qp[j]=p;
            if p!=NIL {
                debug_assert_eq!(sp as usize,self.slot_of(p,q));
                self.slots[p as usize].qn[sp as usize]=s;
            } else {self.qh[q as usize]=s;}
            self.qt[q as usize]=(s,j as u32);
        }
    }

    fn unlink(&mut self, s: u32) {
        let i = s as usize;
        for j in 0..self.slots[i].nq as usize {
            let q = self.slots[i].qi[j];
            self.recent[q as usize]=[!0;2];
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
                self.qt[q as usize] = (p,if p==NIL {0}else{self.slot_of(p,q) as u32});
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
        // Retire a prefix. Only the first surviving entry in each
        // list needs its backlink reset. No matcher runs during emit.
        let mut heads=[0u64;NQ/64];
        let count=n.min(self.live);
        let all=count==self.live;
        for _ in 0..count {
            let r=self.gh;
            let i=r as usize;
            let node=&self.slots[i];
            if !all {
                for j in 0..node.nq as usize {
                    let q=node.qi[j] as usize;
                    self.qh[q]=node.qn[j];
                    heads[q>>6]|=1<<(q&63);
                }
            }
            self.gh=node.gn;
            let rec=node.rec;
            self.flg[i]=0;
            self.free.push(r);
            self.record_out_stats(&rec);
            out(rec);
        }
        self.live-=count;
        if all {
            self.gt=NIL;
            self.qt.fill((NIL,0));
            self.qh.fill(NIL);
        } else {
            self.slots[self.gh as usize].gp=NIL;
            for (k,mut bits) in heads.into_iter().enumerate() {
                while bits!=0 {
                    let q=64*k+bits.trailing_zeros() as usize;
                    bits&=bits-1;
                    let nn=self.qh[q];
                    if nn!=NIL {
                        let sn=self.slot_of(nn,q as u16);
                        self.slots[nn as usize].qp[sn]=NIL;
                    } else {self.qt[q]=(NIL,0);}
                }
            }
        }
    }

    fn finish<F: FnMut(Rec)>(&mut self, out: &mut F) {
        self.work.clear();
        let n = self.live;
        if self.compact {self.flat_emit19(n,out);}else{self.flush(n + 1, out);}
    }

    fn retire_flat19(&mut self){
        if self.flat_rows.capacity()==DEFAULT_CAP {
            if let Ok(mut cache)=FLAT_POOL.try_lock(){
                if cache.capacity()==0{
                    self.flat_rows.clear();
                    *cache=std::mem::take(&mut self.flat_rows);
                }
            }
        }
    }

    fn retire_storage(&mut self) {
        self.retire_flat19();
        if self.slots.capacity()==DEFAULT_CAP {
            if let Ok(mut cache)=SLOT_POOL.try_lock() {
                if cache.capacity()==0 {
                    self.slots.clear();
                    *cache=std::mem::take(&mut self.slots);
                }
            }
        }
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

    // Before the first possible graph edit, each slot has only
    // backward queries. Store chronological IDs in a fixed ring.
    // Work, labels, frames and the retirement schedule stay unchanged.
    #[inline]
    fn flat_get19(&self,id:u32)->&FlatRow19{
        &self.flat_rows[(id as usize-1)&(DEFAULT_CAP-1)]
    }
    fn flat_emit19(&mut self,n:usize,out:&mut impl FnMut(Rec)){
        for id in self.seq-self.live as u64..self.seq-self.live as u64+n as u64{
            let g=self.flat_get19(id as u32).rec;
            self.record_out_stats(&g);out(g);
        }
        self.live-=n;
    }

    #[cold]
    fn expand19(&mut self){
        self.compact=false;
        self.qt.fill((NIL,0));
        let start=self.seq-self.live as u64;
        for i in 0..self.live{
            let id=start+i as u64;
            let node=*self.flat_get19(id as u32);
            let s=i as u32;
            self.set_rec(s,node.rec);
            self.slots[i].lab=id<<20;
            self.slots[i].frm=node.frm;
            self.slots[i].gp=self.gt;
            self.flg[i]=ALIVE;
            if self.gt!=NIL {self.slots[self.gt as usize].gn=s;}else{self.gh=s;}
            self.gt=s;
            self.link_tail(s);
        }
        self.retire_flat19();
        self.flat_rows=Vec::new();
    }

    // Only X, CX and CCX touch quantum wires on the compact path.
    // Any match must be the nearest equal row in the current frame.
    // There can be at most one distinct noncommuting blocker in total.
    fn plausible19(&self,r:Rec,qs:[u16;3],n:usize)->bool{
        let floor=(self.seq-self.live as u64) as u32;
        let mut found=0;
        let mut blocker=0;
        for (j,&q) in qs[..n].iter().enumerate(){
            let mut id=self.qt[q as usize].0;
            let mut steps=0;
            while id>=floor && id>found{
                if steps>MAX_SCAN {return false;}
                steps+=1;
                let node=self.flat_get19(id);
                let g=node.rec;
                if j==0 && g==r && node.frm==self.stack.last().unwrap().0 {
                    found=id;break;
                }
                let k=if g.kind==13 {
                    if g.c==q{0}else if g.a==q{1}else{2}
                }else if g.kind==8 && g.a==q{1}else{0};
                if (j==0)!=(k==0) {
                    if r.cond!=NONE || (blocker!=0 && blocker!=id){return false;}
                    blocker=id;
                }
                id=node.prev[k];
            }
            if found==0{return false;}
        }
        blocker==0 || conj(&r,&self.flat_get19(blocker).rec,self.allow_ccz).is_some()
    }

    #[inline]
    fn flat19(&mut self,r:Rec,out:&mut impl FnMut(Rec))->bool{
        if self.seq>=u32::MAX as u64{return false;}
        let (t,a,b,n)=match r.kind{
            13 if r.a!=r.b && r.b!=r.c && r.a!=r.c=>(r.c,r.a,r.b,3),
            8 if r.a!=r.b=>(r.b,r.a,NONE,2),
            6=>(r.a,NONE,NONE,1),
            1 if r.a < 0xF000 => (NONE, NONE, NONE, 0),
            3|4|5|15|16|18=>(NONE,NONE,NONE,0),
            _=>return false,
        };
        if self.cap-self.live<64 {self.flat_emit19(self.cap/16,out);}
        let id=self.seq as u32;
        let mut prev=[0u32;3];
        if n!=0 {
            let bit=1u64<<((a.wrapping_mul(13)^b)&63);
            let h=self.recent[t as usize];
            if (h[0]|h[1])&bit!=0 && self.plausible19(r,[t,a,b],n){return false;}
            self.recent[t as usize][0]|=bit;
            prev[0]=std::mem::replace(&mut self.qt[t as usize].0,id);
            if n>1{
                let h=&mut self.recent[a as usize];*h=[0,h[0]];
                prev[1]=std::mem::replace(&mut self.qt[a as usize].0,id);
            }
            if n>2{
                let h=&mut self.recent[b as usize];*h=[0,h[0]];
                prev[2]=std::mem::replace(&mut self.qt[b as usize].0,id);
            }
        }
        let parent=self.stack.last().unwrap().0;
        if n==0{
            match r.kind{
                15=>{self.stack.push((self.nextf,r.a));self.nextf+=1;}
                16=>{if self.stack.len()>1{self.stack.pop();}else{
                    self.stack[0]=(self.nextf,NONE);self.nextf+=1;
                }}
                3|4|5=>{self.lastw[r.a as usize]=self.seq<<20;self.refresh_stack_on_write(r.a);}
                _=>{}
            }
        }
        let frm=if r.kind==15 {parent}else{self.stack.last().unwrap().0};
        let row=FlatRow19{rec:r,prev,frm};
        let pos=(id as usize-1)&(DEFAULT_CAP-1);
        if pos==self.flat_rows.len(){self.flat_rows.push(row);}else{self.flat_rows[pos]=row;}
        self.seq+=1;self.live+=1;self.stats.in_ops+=1;
        true
    }



    fn push<F: FnMut(Rec)>(&mut self, r: Rec, out: &mut F) {
        if self.compact{
            if self.flat19(r,out){return;}
            self.expand19();
        }
        if self.cap-self.live < 64 {
            let n = self.cap / 16;
            self.flush(n, out);
        }
        let s = self.free.pop().unwrap_or(self.slots.len() as u32);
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
        // X/CX/CCX cannot match past two CX/CCX control uses
        // of the target. Keep a conservative hash of writes in
        // the last two intervals. Unlinks and middle insertions
        // poison affected histories. Prefix flush cannot expose
        // an older surviving match. Requeued work never uses this.
        if matches!(r.kind,6|8|13) {
            let [t,a,b]=self.slots[i].qi;
            let bit=1u64<<((a.wrapping_mul(13)^b)&63);
            let h=&mut self.recent[t as usize];
            let maybe=(h[0]|h[1])&bit!=0;
            h[0]|=bit;
            if r.kind!=6 {
                let x=&mut self.recent[a as usize];
                *x=[0,x[0]];
                if r.kind==13 {
                    let y=&mut self.recent[b as usize];
                    *y=[0,y[0]];
                }
            }
            if !maybe {return;}
        }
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
            let mut n = self.qt[q as usize].0;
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
        let s = self.free.pop().unwrap_or(self.slots.len() as u32);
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
            self.recent[q as usize]=[!0;2];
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
                self.qt[q as usize] = (s,j as u32);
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
            if self.cap-self.live < np + 4 {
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
        1 if rec.a >= 0xF000 => {
            let q = (rec.a - 0xF000) as usize;
            if q < NQ {
                const_val[q] = 1;
            }
            Some(rec)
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
            eng.retire_storage();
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
            let mut x_at=0;
            while i<stop {
                if x_at<=i {
                    x_at=i+1;
                    while x_at<self.buf.len() && self.buf[x_at].kind!=6 {x_at+=1;}
                    if self.focused {
                        // Every focused pattern needs X within 30 rows.
                        // Scope bookkeeping still runs in skipped regions.
                        let end=stop.min(if x_at==self.buf.len() {x_at} else {x_at.saturating_sub(30)});
                        if i<end {
                            for row in &self.buf[i..end] {
                                if row.kind==15 {self.guards.push(row.a);}
                                if row.kind==16 {self.guards.pop().expect("R3 scope underflow");}
                            }
                            i=end;
                            if i==stop {break;}
                        }
                    }
                }
                let mut put=|g:Rec|scratch.push(g);
                let w = &self.buf[i..self.buf.len().min(i+SEAM)];
                let g = w[0];
                let mut n = 0;
                if g.kind == 13 {
                    if let Some(len) = short_pair(w,&mut put) {
                        self.saved[5].add(len,3,2);
                        n = len;
                    } else if let Some(len) = (x_at-i<=30).then(||cycle(w,&mut self.saved[6],&mut put)).flatten() {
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
            6 => g.a < 628,
            8 => g.a < 628 && g.b < 628 && g.a != g.b,
            13 => (g.a < 628) & (g.b < 628) & (g.c < 628)
                & (g.a != g.b) & (g.a != g.c) & (g.b != g.c),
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
        if w.len()<8 || w[0].kind!=13 || w[1].kind==8 ||
            w[1].kind==13 && (other(w[1],w[0].c).is_some()==other(w[0],w[1].c).is_some()) ||
            !w[4..w.len().min(13)].contains(&w[0]) {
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
            6 => g.a < 628,
            8 => g.a < 628 && g.b < 628 && g.a != g.b,
            13 => (g.a < 628) & (g.b < 628) & (g.c < 628)
                & (g.a != g.b) & (g.a != g.c) & (g.b != g.c),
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
            let mut turn=0;
            while i<stop {
                let mut put=|g:Rec|scratch.push(g);
                let w=&self.buf[i..self.buf.len().min(i+SPAN)];
                let take='matched: {
                    if w.len()>=2 && w[1].kind==13 && w[0].kind==13 && valid(w[0]) {
                        let n=fan(w,&mut self.saved[0],&mut put)
                            .or_else(||ripple(w,&mut self.saved[1],&mut put))
                            .or_else(|| {
                                if w.len()<16 || other(w[1],w[0].c).is_none() {return None;}
                                // The first two-step repetition fixes the peak.
                                // At MAX an explicit break is no longer required.
                                if turn<i+3 {
                                    turn=i+3;
                                    while turn<self.buf.len() && self.buf[turn]!=self.buf[turn-2] {turn+=1;}
                                }
                                let h=2*((turn-i).min(MAX)-1);
                                if 4*h>w.len() || w[h]!=w[0] {return None;}
                                wide(w,&mut self.saved[2],&mut put)
                            });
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
            6 => g.a < 628,
            8 => g.a < 628 && g.b < 628 && g.a != g.b,
            13 => (g.a < 628) & (g.b < 628) & (g.c < 628)
                & (g.a != g.b) & (g.a != g.c) & (g.b != g.c),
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

    fn exchange(a:&Ladder,b:&Ladder,touched:Mask,mut written:Mask,pool:&[Rec])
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
        // Complete a shared dirty prefix using existing labels from
        // the next NCT rows. Nothing about their values is assumed.
        for &r in pool.iter().take(96) {
            if !valid(r) {break;}
            for q in [r.a,r.b,r.c].into_iter().take(match r.kind {6=>1,8=>2,_=>3}) {
                if q>=628 || touched.has(q) || b.flips[..b.nx].iter().any(|g|g.a==q)
                    || a.ctrl[..=a.m].contains(&q) || b.ctrl[..=b.m].contains(&q)
                    || q==a.work[a.m-1] || q==b.work[b.m-1] || work[..k].contains(&q) {continue;}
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
        let mut out=Vec::new();
        // Reverse CCX ordinal. A turn at original j+2 is now
        // represented by rev, plus two relative to the link endpoint.
        const RING:usize=32;
        let mut pos=[0u16;RING];
        let mut rev=0usize;
        let mut next=Rec::x(0,NONE);
        let (mut first,mut second,mut prev)=(0usize,0usize,false);
        for (i,&g) in buf.iter().enumerate().rev() {
            if g.kind!=13 {continue;}
            let r=rev;
            rev+=1;
            pos[r&(RING-1)]=i as u16;
            let up=other(next,g.c).is_some();
            next=g;
            if r>=2 && up!=prev {second=first;first=r;}
            prev=up;
            let h=2*(first-second);
            if second==0 || h>2*(MAX-1) || 2*h>rev || r+2>=second+2*h {continue;}
            if buf[pos[(r-h)&(RING-1)] as usize]!=g {continue;}
            let w=&buf[i..];

            if let Some(l)=parse(w) {out.push((i,l));}
        }
        out.reverse();
        out
    }

    fn fuse<const LATE:bool>(w:&[Rec],list:&[(usize,Ladder)],stat:&mut Saved,emit:&mut impl FnMut(Rec))->Option<usize>{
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
            if let Some((k,c,d))=exchange(a,b,touched,written,if LATE {&w[i+b.end..]} else {&[]}) {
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
                    fuse::<false>(w,&list[cursor..],&mut self.saved[0],&mut put).unwrap_or(0)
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

    // Recover either spelling of the two cubic updates around the pivot.
    fn turn(w:&[Rec])->Option<(usize,[Rec;6])> {
        if w.len()<10 || w[1].kind!=13 || w[2]!=w[0] {return None;}
        let long=w[3]!=w[1];
        let n=10+usize::from(long);
        let t=&w[..w.len().min(n)];
        if t.len()!=n || t[n-4].kind!=6 || !t.iter().copied().all(valid) {return None;}
        let a=t[n-4].a;
        let b=other(t[0],a)?;
        let c=t[0].c;
        let d=other(t[1],c)?;
        let e=t[1].c;
        let cc=Rec::ccx;
        if t[0]!=cc(a,b,c) || t[1]!=cc(d,c,e) ||
            t[n-3]!=cc(a,e,c) || t[n-2]!=cc(d,c,b) || t[n-1]!=t[n-3] {return None;}
        let pivot=cc(b,d,a);
        if long {
            let f=Rec::cx(e,b,NONE);
            if t[3..7]!=[pivot,f,t[1],f] {return None;}
        } else if t[4..6]!=[pivot,t[n-2]] {return None;}
        let mut seen=Mask::default();
        for q in [a,b,c,d,e] {if !seen.fresh(q) {return None;}}
        let h=cc(a,e,b);
        let k=cc(b,d,e);
        Some((n,[Rec::x(a,NONE),pivot,h,k,h,k]))
    }
    // Combine two quartic translations with the same quadratic factor.
    fn quartic(w:&[Rec])->Option<(usize,[Rec;10])> {
        if w.len()<14 || w[2]!=w[0] || w[4]!=w[0] || w[1]!=w[5] || w[1].kind!=13 {return None;}
        let folded=w[6].kind==8;
        let n=14+usize::from(folded);
        let t=w.get(..n)?;
        if t[n-4]!=t[3] || t[n-5]!=t[n-3] || t[n-3]!=t[n-1] ||
            t[n-6]!=t[n-2] || t[n-2].kind!=13 || t[3].kind!=13 ||
            t[n-1].kind!=13 || !t.iter().copied().all(valid) {return None;}
        let b=t[3].c;
        let c=t[0].c;
        let e=t[1].c;
        let a=other(t[0],b)?;
        let d=other(t[1],c)?;
        let h=other(t[n-1],b)?;
        let i=other(t[n-2],c)?;
        let cc=Rec::ccx;
        if t[n-1]!=cc(h,b,c) || t[n-2]!=cc(i,c,e) {return None;}
        if folded {
            let x=Rec::cx(h,a,NONE);
            let y=Rec::cx(a,h,NONE);
            if t[6..9]!=[x,t[0],x] && t[6..9]!=[y,t[n-1],y] {return None;}
        } else if t[6]!=t[0] || t[7]!=t[n-1] {return None;}
        let mut seen=Mask::default();
        for q in [a,b,c,d,e,h,i,t[3].a,t[3].b] {if !seen.fresh(q) {return None;}}
        let (u,v,k)=(cc(a,d,c),cc(h,i,c),cc(b,c,e));
        Some((n,[k,t[3],k,u,v,k,t[3],k,u,v]))
    }
    fn small(buf:&mut Vec<Rec>,dst:&mut Vec<Rec>)->u64 {
        let mut from=0;
        let mut saved=0;
        dst.clear();
        let mut i=0;
        while i<buf.len() {
            if buf[i].kind==13 && buf.get(i+2)==Some(&buf[i]) {
                if let Some((n,w))=turn(&buf[i..]) {
                    dst.extend_from_slice(&buf[from..i]);
                    from=i+n;
                    saved+=CascadeEngine::nct_count(&buf[i..from])-CascadeEngine::nct_count(&w);
                    dst.extend_from_slice(&w);i+=n;continue;
                }
                if let Some((n,w))=quartic(&buf[i..]) {
                    dst.extend_from_slice(&buf[from..i]);
                    from=i+n;
                    saved+=CascadeEngine::nct_count(&buf[i..from])-CascadeEngine::nct_count(&w);
                    dst.extend_from_slice(&w);i+=n;continue;
                }
            }
            i+=1;
        }
        if from!=0 {
            dst.extend_from_slice(&buf[from..]);
            std::mem::swap(buf,dst);
        }
        saved
    }
    // A transported pulse toggles a small set of bits by u*v,
    // with affine forms u and v in the current wire coordinates.
    #[derive(Clone,Copy)]
    struct Terms { q:[u16;12], n:usize }
    impl Terms {
        fn one(x:u16)->Self {Self{q:[x;12],n:1}}
        fn has(&self,x:u16)->bool {self.q[..self.n].contains(&x)}
        fn toggle(&mut self,x:u16)->Option<()> {
            if let Some(j)=self.q[..self.n].iter().position(|&q|q==x) {
                self.n-=1;self.q[j]=self.q[self.n];
            } else {*self.q.get_mut(self.n)?=x;self.n+=1;}
            Some(())
        }
        fn single(&self,x:u16)->bool {self.n==1 && self.q[0]==x}
    }
    fn pulse(w:&[Rec],trade:bool)->Option<(usize,[Rec;3],usize,usize)> {
        let p=w[0];
        let (mut u,mut v,mut m)=(Terms::one(p.a),Terms::one(p.b),Terms::one(p.c));
        for (i,&g) in w.iter().enumerate().take(160).skip(1) {
            if !valid(g) {return None;}
            let (x,y,z)=(g.a,g.b,g.c);
            if g.kind!=13 {
                let (src,dst)=if g.kind==6 {(NONE,x)} else {(x,y)};
                if u.has(dst) {u.toggle(src)?;}
                if v.has(dst) {v.toggle(src)?;}
                if src!=NONE && m.has(src) {m.toggle(dst)?;}
                continue;
            }
            if u.has(z) || v.has(z) {break;}
            if m.has(x) || m.has(y) {
                let k=if m.has(x) {y} else {x};
                if m.has(k) || !(u.single(k)||v.single(k)) {break;}
                m.toggle(z)?;
                continue;
            }
            // If x or y is a common factor, substitution of 1 for
            // that factor is exact inside the remaining product.
            let shared=if u.single(x) {Some((x,y,v))}
                else if v.single(x) {Some((x,y,u))}
                else if u.single(y) {Some((y,x,v))}
                else if v.single(y) {Some((y,x,u))} else {None};
            let Some((a,b,mut d))=shared else {continue};
            d.toggle(b)?;
            if d.has(a) {d.toggle(a)?;d.toggle(NONE)?;}
            if d.n==0 {
                let mut f=m;
                f.toggle(z)?;
                if f.n==0 {return Some((i+1,[EMPTY;3],0,2));}
                if f.n==1 {return Some((i+1,[Rec::ccx(a,b,f.q[0]),EMPTY,EMPTY],1,1));}
                if trade && f.n==2 {
                    let h=Rec::cx(f.q[0],f.q[1],NONE);
                    return Some((i+1,[h,Rec::ccx(a,b,f.q[0]),h],3,1));
                }
            } else if m.single(z) {
                if d.single(NONE) {return Some((i+1,[Rec::cx(a,z,NONE),EMPTY,EMPTY],1,2));}
                if d.n==1 {return Some((i+1,[Rec::ccx(a,d.q[0],z),EMPTY,EMPTY],1,1));}
                if trade && d.n==2 {
                    let q=d.q[0].min(d.q[1]);
                    let r=d.q[0].max(d.q[1]);
                    let h=if r==NONE {Rec::x(q,NONE)} else {Rec::cx(r,q,NONE)};
                    return Some((i+1,[h,Rec::ccx(a,q,z),h],3,1));
                }
            }
        }
        None
    }
    fn compact(buf:&mut Vec<Rec>,dst:&mut Vec<Rec>,trade:bool) {
        dst.clear();
        // Select nearby two-role repetitions for the more expensive
        // affine search. A skipped candidate simply stays unchanged.
        let mut next=[u16::MAX;8192];
        let hash=|a:u16,b:u16|((a as usize*137)^(b as usize))&8191;
        let mut positions=Vec::new();
        for (i,&g) in buf.iter().enumerate().rev() {
            if g.kind!=13 {continue;}
            let a=hash(g.a,g.b);
            let b=hash(g.c,g.a);
            let c=hash(g.c,g.b);
            if (next[a].min(next[b]).min(next[c]) as usize)<i+160 && valid(g) {
                positions.push(i);
            }
            next[a]=i as u16;
            next[b]=i as u16;
            next[c]=i as u16;
        }
        let mut start=0;
        for i in positions.into_iter().rev() {
            if i<start {continue;}
            if let Some((n,word,k,_))=pulse(&buf[i..],trade) {
                dst.extend_from_slice(&buf[start..i]);
                dst.extend_from_slice(&buf[i+1..i+n-1]);
                dst.extend_from_slice(&word[..k]);
                start=i+n;
            }
        }
        if start==0 {return;}
        dst.extend_from_slice(&buf[start..]);
        std::mem::swap(buf,dst);
    }
    fn adjacent(buf:&mut Vec<Rec>)->u64 {
        let mut saved=0;
        let mut n=0;
        for i in 0..buf.len() {
            let g=buf[i];
            if n>0 && buf[n-1]==g && valid(g) {n-=1;if g.kind==13 {saved+=2;}}
            else {if n!=i {buf[n]=g;}n+=1;}
        }
        buf.truncate(n);
        saved
    }
    fn dense(buf:&mut Vec<Rec>,dst:&mut Vec<Rec>) {
        dst.clear();
        let mut start=0;
        let mut i=0;
        while i<buf.len() {
            if buf[i].kind!=8 {i+=1;continue;}
            let a=i;
            if !valid(buf[i]) {i+=1;continue;}
            let mut src=[NONE;32];
            let mut dest=[NONE;16];
            let mut row=[0u32;16];
            let (mut n,mut m)=(0,0);
            while i<buf.len() && buf[i].kind==8 && i-a<256 {
                let g=buf[i];
                if !valid(g) || src[..n].contains(&g.b) || dest[..m].contains(&g.a) {break;}
                let x=src[..n].iter().position(|&v|v==g.a).unwrap_or(n);
                let y=dest[..m].iter().position(|&v|v==g.b).unwrap_or(m);
                if x==32 || y==16 {break;}
                if x==n {src[n]=g.a;n+=1;}
                if y==m {dest[m]=g.b;m+=1;}
                row[y]^=1<<x;
                i+=1;
            }
            if i-a<24 {continue;}
            dst.extend_from_slice(&buf[start..a]);
            let first=dst.len();
            loop {
                let mut best=(2,0,0);
                for j in 0..m {
                    let weight=row[j].count_ones();
                    for k in 0..m {
                        if k==j {continue;}
                        let gain=weight.saturating_sub((row[j]^row[k]).count_ones());
                        if gain>best.0 {best=(gain,j,k);}
                    }
                }
                let (gain,j,k)=best;
                if gain<=2 {break;}
                row[j]^=row[k];
                dst.push(Rec::cx(dest[k],dest[j],NONE));
            }
            let mid=dst.len();
            for j in 0..m {
                while row[j]!=0 {
                    dst.push(Rec::cx(src[row[j].trailing_zeros() as usize],dest[j],NONE));
                    row[j]&=row[j]-1;
                }
            }
            for j in (first..mid).rev() {dst.push(dst[j]);}
            if dst.len()-first==i-a {dst.truncate(first);dst.extend_from_slice(&buf[a..i]);}
            start=i;
        }
        if start==0 {return;}
        dst.extend_from_slice(&buf[start..]);
        std::mem::swap(buf,dst);
    }

    fn simplify(buf:&mut Vec<Rec>,dst:&mut Vec<Rec>,_trade:bool)->u64 {
        let saved=adjacent(buf);
        saved+small(buf,dst)
    }
    // A tile acts on an arbitrary reversible body U selected by e.
    // The two toggles around U shift its selector before and after
    // the product fan. The second visit is U inverse.
    struct Carry14 {
        p:Rec, a:u16, d:u16, e:u16, body:usize, stop:usize, end:usize,
    }
    fn parse14(w:&[Rec])->Option<Carry14> {
        if w.len()<24 {return None;}
        let wide=w[0].kind==8;
        let i=if wide {7} else {2};
        let p=w[if wide {3} else {0}];
        let h=w[i];
        if p.kind!=13 || h.kind!=13 || w[i+1].kind!=8 || w[i+1].a!=h.c || w[i+2].kind!=13 ||
            !valid(p) || !valid(h) {return None;}
        let d=p.c;
        let a=other(h,d)?;
        let e=h.c;
        let mut seen=Mask::default();
        for q in [p.a,p.b,a,d,e] {if !seen.fresh(q) {return None;}}
        let cx=|x,y|Rec::cx(x,y,NONE);
        let pp=|t|Rec::ccx(p.a,p.b,t);
        let mut j=i+1;
        // Require an unchanged selector and untouched low wires.
        // In the wide spelling two extra targets can only be written.
        let l=w[1].b;
        let z=w[2].b;
        if wide {
            if w[..7]!=[cx(d,e),cx(d,l),cx(d,z),p,cx(d,e),cx(d,l),cx(d,z)] ||
                l>=628 || z>=628 || !seen.fresh(l) || !seen.fresh(z) {return None;}
        } else if w[1]!=pp(e) {return None;}
        while j<w.len().min(400) && w[j]!=h {
            let g=w[j];
            if !valid(g) {return None;}
            for (k,q) in [g.a,g.b,g.c].into_iter().take(match g.kind {6=>1,8=>2,_=>3}).enumerate() {
                let write=k==match g.kind {6=>0,8=>1,_=>2};
                if seen.has(q) && !(q==e && !write || wide && write && (q==l || q==z)) {return None;}
            }
            j+=1;
        }
        if j<i+6 || *w.get(j)?!=h {return None;}
        let k=j+1;
        let t=if wide {
            if w.get(k..k+8)?!=[cx(z,a),pp(z),cx(z,a),cx(d,e),cx(d,l),p,cx(d,e),cx(d,l)] {return None;}
            k+8
        } else {
            if w.get(k..k+5)?!=[cx(a,d),cx(a,e),pp(a),cx(a,d),cx(a,e)] {return None;}
            k+5
        };
        let end=t+k-i;
        if !w.get(t..end)?.iter().rev().eq(&w[i..k]) {return None;}
        Some(Carry14{p,a,d,e,body:i+1,stop:j,end})
    }
    // H = A B A, P = two products into c. HPHP toggles f by
    // (x*y)*P and is its own inverse. Two swaps with the same
    // selector preserve P, so the innermost P pair cancels.
    fn dot15(w:&[Rec],out:&mut Vec<Rec>)->Option<usize> {
        if w.len()<26 || w[0].kind!=13 || w[0]!=w[2] || w[0]!=w[5] || w[3].kind!=13 || w[4].kind!=13 ||
            w[1].kind!=13 || w[..5]!=w[5..10] || w[..10]!=w[16..26] ||
            !w[..16].iter().copied().all(valid) {return None;}
        let (d,f)=(w[1].c,w[0].c);
        let c=other(w[0],d)?;
        if w[3].c!=c || w[4].c!=c {return None;}
        let (a,b,r,s)=(w[3].a,w[3].b,w[4].a,w[4].b);
        let mut seen=Mask::default();
        if ![a,b,r,s,c,d,f,w[1].a,w[1].b].into_iter().all(|q|seen.fresh(q)) {return None;}
        let mut perm=[a,b,r,s];
        for i in [10,13] {
            let (u,v)=(w[i].a,w[i].b);
            if w[i]!=Rec::cx(u,v,NONE) || w[i+1]!=Rec::ccx(v,f,u) || w[i+2]!=w[i] {return None;}
            let h=perm.iter().position(|&q|q==u)?;
            let k=perm.iter().position(|&q|q==v)?;
            perm.swap(h,k);
        }
        if !(perm[..2].contains(&a) && perm[..2].contains(&b) ||
             perm[..2].contains(&r) && perm[..2].contains(&s)) {return None;}
        out.extend_from_slice(&w[..8]);
        out.extend_from_slice(&w[10..16]);
        out.extend(w[..8].iter().rev().copied());
        Some(26)
    }
    fn dual14(w:&[Rec],out:&mut Vec<Rec>)->Option<usize> {
        let f=parse14(w)?;
        let mut pos=f.end;
        // Prove the gap is identity by cancelling only adjacent equal
        // CX gates or equal CXs separated by one CX with the same source.
        let mut stack=[EMPTY;256];
        let mut n=0;
        let g=loop {
            if n==0 && pos+4<w.len() && (w[pos].kind==13 || w[pos+3].kind==13) {
                if let Some(g)=parse14(&w[pos..]) {break g;}
            }
            let x=*w.get(pos)?;
            if x.kind!=8 || !valid(x) || pos-f.end>=256 {return None;}
            if n>0 && stack[n-1]==x {n-=1;}
            else if n>1 && stack[n-2]==x && stack[n-1].a==x.a {
                stack[n-2]=stack[n-1];n-=1;
            } else {stack[n]=x;n+=1;}
            pos+=1;
        };
        let (a,d,e)=(f.a,f.d,f.e);
        if (a,d,e)!=(g.a,g.d,g.e) || w[f.body..f.stop]!=w[pos+g.body..pos+g.stop] {return None;}
        let z=if other(g.p,f.p.a).is_some() {f.p.a} else {f.p.b};
        let x=other(f.p,z)?;
        let y=other(g.p,z)?;
        if x==y {return None;}
        // u = 1+a+d. With P=xz and Q=yz the combined enable is
        // z*((x+u)*(y+u)+u). Use d as a borrowed product bit.
        let cx=|b,c|Rec::cx(b,c,NONE);
        let mix=[cx(d,a),Rec::x(a,NONE),cx(a,x),cx(a,y)];
        let toggle=[Rec::ccx(x,y,d),cx(a,d)];
        let r=Rec::ccx(d,z,e);
        let u=&w[f.body..f.stop];
        let after=pos+g.end;
        let price=u.iter().filter(|r|r.kind==13).count();
        // Two original tiles each cost 2*price + 7 CCX.
        if 2*u.len()+2*mix.len()+2*toggle.len()+4+3>=after || price==0 {return None;}
        out.extend(mix);out.push(r);out.extend(toggle);out.push(r);
        out.extend_from_slice(u);
        out.push(r);out.extend(toggle.into_iter().rev());out.push(r);
        out.extend(u.iter().rev().copied());
        out.extend(mix.into_iter().rev());
        let bridge=cx(x,y);
        out.extend([bridge,Rec::ccx(y,z,a),bridge]);
        Some(after)
    }
    // Exact exits before building the affine supports. If neither
    // CX uses a control as its source, that control still occurs in
    // its own affine form. A CCX targeting it stops the trial.
    #[inline]
    fn stops15(w:&[Rec])->bool {
        let (p,g,h,k)=(w[0],w[1],w[2],w[3]);
        if g.kind!=8 || h.kind!=8 || k.kind!=13 {return false;}
        if (k.c==p.a || k.c==p.b) && g.a!=k.c && h.a!=k.c {return true;}
        // After C->D, the propagated mask is {C,D}. A CX from
        // outside leaves it fixed. Reading both stops transport.
        g.a==p.c && h.a!=p.c && h.a!=g.b &&
            ((k.a==p.c && k.b==g.b) || (k.b==p.c && k.a==g.b))
    }
    fn reduce14(buf:&mut Vec<Rec>,dst:&mut Vec<Rec>,trade:bool,products:bool)->u64 {
        dst.clear();
        let mut temp=Vec::new();
        let mut i=0;
        let mut start=0;
        let mut saved=0;
        while i+4<=buf.len() {
            let w=&buf[i..];
            let p=w[0];
            let mut hit=None;
            if w.len()>=48 && (p.kind==13 && w[1].kind==13 && p.a==w[1].a && p.b==w[1].b ||
                p.kind==8 && w[3].kind==13 && w[4]==p) {
                hit=dual14(w,&mut temp);
                if let Some(n)=hit {
                    let price=|v:&[Rec]|v.iter().filter(|r|r.kind==13).count() as u64;
                    saved+=price(&w[..n])-price(&temp);
                }
            }
            // Reuse affine transport only at a repeated-product seam
            // or the entry to an affine fan. Avoid probing long ladders.
            if hit.is_none() && p.kind==8 && w[2]==p && w[1].kind==13 && w[3].kind==13
                && p.a!=w[1].c && w[3].c==p.b && valid(p) && valid(w[1]) && valid(w[3]) {
                // With b ^= a*s moved first, a*(b+a*s) = a*(b+s).
                if let Some(a)=other(w[1],p.b) {
                    if other(w[3],p.a)==Some(a) {
                        temp.extend([w[3],w[1]]);
                        hit=Some(4);
                    }
                }
            }
            if hit.is_none() && p.kind==13 && w.len()>=6 && (
                w[5].kind==13 && w[5].a==p.a && w[5].b==p.b ||
                w[1].kind==8 && w[2].kind==8 && (w[1].a==p.c || w[1].b==p.a || w[1].b==p.b)
            ) && !stops15(w) && valid(p) {
                if let Some((n,word,k,t))=pulse(w,trade) {
                    temp.extend_from_slice(&w[1..n-1]);
                    temp.extend_from_slice(&word[..k]);
                    saved+=t as u64;
                    hit=Some(n);
                }
            }
            if hit.is_none() && w[1]==p && valid(p) {
                hit=Some(2);
                if p.kind==13 {saved+=2;}
            }
            if products && hit.is_none() && p.kind==13 && w.len()>=26 && w[5]==p {
                hit=dot15(w,&mut temp);
                if hit.is_some() {saved+=4;}
            }
            if let Some(take)=hit {
                dst.extend_from_slice(&buf[start..i]);
                dst.extend_from_slice(&temp);
                temp.clear();
                i+=take;start=i;
            } else {i+=1;}
        }
        if start!=0 {
            dst.extend_from_slice(&buf[start..]);
            std::mem::swap(buf,dst);
        }
        saved
    }
    // Joint controlled increment. D*E toggles a borrowed control B.
    // Pre-flip F so L and K both use B*(1+F), then merge their
    // touching occurrences by changing basis on A,G.
    fn walk17(w:&[Rec],out:&mut Vec<Rec>)->bool {
        if w.len()<15 || w[0]!=w[2] || w[4]!=w[6] || w[1]!=w[7] {return false;}
        let (p,j,k,l)=(w[0],w[1],w[4],w[12]);
        if [p,j,k,l].iter().any(|&r|r.kind!=13 || !valid(r)) {return false;}
        let (b,c,d,e,g)=(j.c,p.c,j.a,j.b,k.c);
        let (Some(a),Some(f))=(other(p,b),other(k,b)) else {return false;};
        let mut ids=Mask::default();
        for q in [a,b,c,d,e,f,g] {if !ids.fresh(q) {return false;}}
        let n=Rec::ccx(a,g,c);
        if l!=Rec::ccx(b,f,a) || w[..15]!=[p,j,p,Rec::ccx(d,e,a),k,n,k,j,k,n,k,j,l,j,l] {
            return false;
        }
        let flip=Rec::x(f,NONE);
        let cx=Rec::cx(g,a,NONE);
        out.extend([flip,l,j,cx,k,cx,n,k,j,k,n,k,flip,Rec::ccx(d,e,c)]);
        true
    }

    // Two traversals of the same private word expose the same
    // change P in a product. Leave P on the first dirty wire and
    // clear it using the second wire's change through a CX basis.
    fn share17(w:&[Rec],out:&mut Vec<Rec>)->Option<(usize,u64)> {
        let (p,l)=(w[0],w[1]);
        if !valid(p) || !valid(l) || l.kind!=13 || p.kind!=13 || w[2]!=p {return None;}
        let (s,d)=(p.c,l.c);
        let b=other(l,s)?;
        let mut reserved=Mask::default();
        for q in [s,d,b,p.a,p.b] {if !reserved.fresh(q) {return None;}}
        let both=|r:Rec,m:Mask|m.has(r.a) || r.kind!=6 && m.has(r.b) || r.kind==13 && m.has(r.c);
        let mut private=Mask::default();
        private.mark(p.a);private.mark(p.b);
        let mut fixed=Mask::default();
        fixed.mark(b);fixed.mark(s);fixed.mark(d);
        let mut j=3;
        while j<w.len().min(1024) && w[j]!=p {
            let r=w[j];
            if !valid(r) || both(r,fixed) {return None;}
            private.mark(r.a);
            if r.kind!=6 {private.mark(r.b);}
            if r.kind==13 {private.mark(r.c);}
            j+=1;
        }
        if j<=3 || w.get(j)!=Some(&p) || w.get(j+1)!=Some(&l) {return None;}
        let plain=*w.get(j+2)?==p;
        let h=j+2+usize::from(plain);
        let k=*w.get(h+3)?;
        if k.kind!=13 || !valid(k) || k.c!=d {return None;}
        let c=other(k,b)?;
        if c==s || private.has(c) {return None;}
        private.mark(c);private.mark(s);
        for &r in &w[h..h+3] {if !valid(r) || both(r,private) {return None;}}
        let m=Rec::ccx(p.a,p.b,c);
        let t=h+4;
        let u=if plain {
            if w.get(t)!=Some(&m) {return None;}
            t+1
        } else {
            let add=Rec::cx(s,c,NONE);
            if w.get(t..t+3)?!=[add,p,add] {return None;}
            t+3
        };
        let end=u+j-3;
        if w.get(end..end+2)?!=[m,k] || !w[u..end].iter().rev().eq(&w[3..j]) {return None;}
        let basis=Rec::cx(c,s,NONE);
        out.extend([basis,l,p]);
        out.extend_from_slice(&w[3..j+2]);
        out.extend_from_slice(&w[h..t]);
        out.push(m);
        out.extend_from_slice(&w[u..end+2]);
        out.push(basis);
        Some((end+2,if plain {2}else{1}))
    }

    fn reduce17(buf:&mut Vec<Rec>,dst:&mut Vec<Rec>)->u64 {
        dst.clear();
        let (mut start,mut i,mut saved)=(0,0,0);
        let mut tmp=vec![];
        while i+14<=buf.len() {
            if buf[i].kind==13 && buf[i]==buf[i+2] {
                if walk17(&buf[i..],&mut tmp) {
                    dst.extend_from_slice(&buf[start..i]);
                    dst.append(&mut tmp);
                    saved+=5;i+=15;start=i;
                    continue;
                }
                if let Some((n,t))=share17(&buf[i..],&mut tmp) {
                    dst.extend_from_slice(&buf[start..i]);
                    dst.append(&mut tmp);
                    saved+=t;i+=n;start=i;
                    continue;
                }
            }
            i+=1;
        }
        if start!=0 {
            dst.extend_from_slice(&buf[start..]);
            std::mem::swap(buf,dst);
        }
        saved
    }


    // Evaluate a bounded Boolean word in the basis after all X gates.
    // Each term is a square-free product of input labels. Abort on
    // overflow of either budget, without committing any partial result.
    #[derive(Clone,Copy)]
    struct Poly18 { terms:[u128;16], n:usize }
    impl Poly18 {
        fn toggle(&mut self,t:u128)->Option<()> {
            if let Some(p)=self.terms[..self.n].iter().position(|&x|x==t) {
                self.n-=1;self.terms[p]=self.terms[self.n];
            } else {
                *self.terms.get_mut(self.n)?=t;self.n+=1;
            }
            Some(())
        }
    }

    fn tap18(prefix:Rec,w:&[Rec],dst:&mut Vec<Rec>)->Option<u64> {
        if !valid(prefix) || prefix.kind!=8 || w.len()<32 || w.len()>512 {return None;}
        let mut ids=[u8::MAX;628];
        let mut q=[NONE;96];
        let mut n=0;
        let mut flips=0u128;
        let mut cost=0;
        for &g in w {
            if !valid(g) {return None;}
            for x in [g.a,g.b,g.c].into_iter().take(if g.kind==13 {3}else if g.kind==8 {2}else{1}) {
                if ids[x as usize]==u8::MAX {
                    *q.get_mut(n)?=x;
                    ids[x as usize]=n as u8;
                    n+=1;
                }
            }
            if g.kind==6 {flips^=1u128<<ids[g.a as usize];}
            cost+=usize::from(g.kind==13);
        }
        let mut p=[Poly18{terms:[0;16],n:0};96];
        for (i,r) in p[..n].iter_mut().enumerate() {
            r.toggle(1u128<<i)?;
            if flips>>i&1!=0 {r.toggle(0)?;}
        }
        for &g in w {
            let a=ids[g.a as usize] as usize;
            if g.kind==6 {p[a].toggle(0)?;continue;}
            let b=ids[g.b as usize] as usize;
            if g.kind==8 {
                for j in 0..p[a].n {let x=p[a].terms[j];p[b].toggle(x)?;}
            } else {
                let c=ids[g.c as usize] as usize;
                for j in 0..p[a].n {for k in 0..p[b].n {
                    let x=p[a].terms[j]|p[b].terms[k];
                    p[c].toggle(x)?;
                }}
            }
        }
        let mut target=None;
        for (i,r) in p[..n].iter_mut().enumerate() {
            r.toggle(1u128<<i)?;
            if r.n!=0 {
                if target.is_some() {return None;}
                target=Some(i);
            }
        }
        let y=target?;
        let len=p[y].n;
        let terms=&mut p[y].terms[..len];
        terms.sort_unstable_by_key(|t|t.count_ones());
        let full=terms[len-1];
        let depth=full.count_ones() as usize;
        if depth<4 || full>>y&1!=0 || terms[0].count_ones()<2 {return None;}
        let mut prev=0;
        let mut ctrl=[NONE;96];
        let mut h=0;
        for &u in terms.iter() {
            if u&prev!=prev {return None;}
            let mut added=u^prev;
            while added!=0 {
                ctrl[h]=q[added.trailing_zeros() as usize];h+=1;
                added&=added-1;
            }
            prev=u;
        }
        let mut work=[NONE;96];
        let mut k=0;
        for i in 0..n {
            if i!=y && full>>i&1==0 {work[k]=q[i];k+=1;}
        }
        // The prefix stays in place. At most two more dirty labels
        // may be borrowed from its support, after its execution.
        for v in [prefix.a,prefix.b] {
            if k<depth-2 && ids[v as usize]==u8::MAX {work[k]=v;k+=1;}
        }
        let price=4*(depth-2);
        let size=price+2*(len-1)+flips.count_ones() as usize;
        if k<depth-2 || price>=cost || size>=w.len() {return None;}
        for i in 0..n {if flips>>i&1!=0 {dst.push(Rec::x(q[i],NONE));}}
        // The second traversal sees the difference introduced by
        // the first base toggle. All dirty offsets cancel pairwise.
        for _ in 0..2 {
            for i in 1..depth-2 {dst.push(Rec::ccx(work[i-1],ctrl[i+1],work[i]));}
            for &u in &terms[..len-1] {
                dst.push(Rec::cx(work[u.count_ones() as usize-2],q[y],NONE));
            }
            dst.push(Rec::ccx(work[depth-3],ctrl[depth-1],q[y]));
            for i in (1..depth-2).rev() {dst.push(Rec::ccx(work[i-1],ctrl[i+1],work[i]));}
            dst.push(Rec::ccx(ctrl[0],ctrl[1],work[0]));
        }
        Some((cost-price) as u64)
    }

    fn cone18(w:&[Rec],dst:&mut Vec<Rec>)->Option<(usize,u64)> {
        let y=w[1].b;
        if !valid(w[1]) || w[1].kind!=8 {return None;}
        let off=if w[2].kind==13 {3}else{2};
        if w[off].kind!=8 || w[off].b!=y || w[off+1].kind!=13 ||
           w[off+1].c!=y || w[off+2].kind!=13 || w[off+3].kind!=13 {return None;}
        let stop=w[2..].windows(2).take(513).position(|r|r[0].kind==8 && r[0].a==y && r[1].kind==8 && r[1].a==y)?+2;
        if stop<33 {return None;}
        let saved=tap18(w[0],&w[2..stop],dst)?;
        Some((stop,saved))
    }




    fn reduce18(buf:&mut Vec<Rec>,dst:&mut Vec<Rec>)->u64 {
        dst.clear();
        let (mut start,mut i,mut saved)=(0,0,0);
        let mut tmp=vec![];
        while i+35<=buf.len() {
            if buf[i].kind==8 && buf[i+1].kind==8 {
                if let Some((take,n))=cone18(&buf[i..],&mut tmp) {
                    dst.extend_from_slice(&buf[start..i+2]);dst.append(&mut tmp);
                    i+=take;start=i;saved+=n;continue;
                }
            }
            i+=1;
        }
        if start!=0 {
            dst.extend_from_slice(&buf[start..]);
            std::mem::swap(buf,dst);
        }
        saved
    }

    // An exact sparse ANF for output XOR input. One entry per set
    // monomial per wire. Label indices are local to the candidate.
    #[derive(Default)]
    struct Word19 {
        keys:Vec<u16>,
        terms:Vec<(u16,u64)>,
    }
    impl Word19 {
        fn bit(&mut self,q:u16)->Option<u64>{
            if let Some(i)=self.keys.iter().position(|&v|v==q){return Some(1<<i);}
            if self.keys.len()==64{return None;}
            self.keys.push(q);Some(1<<(self.keys.len()-1))
        }
        fn xor(&mut self,v:(u16,u64))->Option<()> {
            if let Some(i)=self.terms.iter().position(|&x|x==v){self.terms.swap_remove(i);}
            else if self.terms.len()>=64{return None;}
            else{self.terms.push(v);}
            Some(())
        }
        fn step(&mut self,g:Rec,left:bool)->Option<()> {
            let (q,m)=match g.kind {
                6=>(g.a,0),8=>(g.b,self.bit(g.a)?),
                _=>(g.c,self.bit(g.a)?|self.bit(g.b)?),
            };
            if left {
                // Precompose. Substitute q XOR m into each old term.
                let bit=self.bit(q)?;
                let mut pending=[(0,0);64];
                let mut n=0;
                for &(t,x) in &self.terms {
                    if x&bit!=0{pending[n]=(t,(x^bit)|m);n+=1;}
                }
                for &v in &pending[..n]{self.xor(v)?;}
                self.xor((q,m))
            } else {
                // Postcompose. Expand each control as input XOR delta.
                let mut a=[0;65];let mut b=[0;65];
                let (mut na,mut nb)=(1,1);
                if g.kind!=6 {
                    a[0]=self.bit(g.a)?;
                    if g.kind==13{b[0]=m^a[0];}
                    for &(t,x) in &self.terms {
                        if t==g.a{a[na]=x;na+=1;}
                        if g.kind==13 && t==g.b{b[nb]=x;nb+=1;}
                    }
                }
                if na*nb>128{return None;}
                for &x in &a[..na]{for &y in &b[..nb]{self.xor((q,x|y))?;}}
                Some(())
            }
        }
        fn residual(&self)->Option<Option<Rec>>{
            match self.terms.as_slice() {
                []=>Some(None),
                &[(q,0)]=>Some(Some(Rec::x(q,NONE))),
                &[(q,m)] if m.is_power_of_two()=>{
                    let a=self.keys[m.trailing_zeros() as usize];
                    (a!=q).then_some(Some(Rec::cx(a,q,NONE)))
                }
                _=>None,
            }
        }
    }
    fn target19(g:Rec)->u16{match g.kind {6=>g.a,8=>g.b,_=>g.c}}
    fn reads19(g:Rec,q:u16)->bool{(g.kind!=6 && g.a==q)||(g.kind==13 && g.b==q)}
    fn safe19(g:Rec,c:u16,y:u16)->bool{
        valid(g)&&target19(g)!=c&&target19(g)!=y&&!reads19(g,y)
    }

    // Drop writes outside the backward dependency cone. A dirty
    // difference is also invisible when its only reads are two
    // identical toggles with invariant other control and unread target.
    fn prune19(f:&mut Vec<Rec>,observable:&[bool;628]){
        let mut live=*observable;
        f.reverse();
        f.retain(|&g|{
            if !live[target19(g) as usize]{return false;}
            if g.kind!=6{live[g.a as usize]=true;}
            if g.kind==13{live[g.b as usize]=true;}
            true
        });
        f.reverse();
        for j in f.len().saturating_sub(32)..f.len().saturating_sub(5) {
            let q=target19(f[j]);let a=f[j+1];
            if observable[q as usize] || a.kind!=13 || !reads19(a,q) || a!=f[j+5]{continue;}
            let b=a.a^a.b^q;
            if f[j+2..j+5].iter().any(|&g| reads19(g,q)||reads19(g,a.c)||target19(g)==b){continue;}
            if f[j+6..].iter().any(|&g|reads19(g,q)){continue;}
            f.remove(j);break;
        }
    }
    fn simplify19(f:&mut Vec<Rec>,live:&[bool;628]) {
        for _ in 0..3 {
            let n=f.len();
            prune19(f,live);
            let mut j=0;
            while j+2<f.len(){
                let g=f[j];let h=f[j+1];
                if g.kind==13 && h.kind==8 && g==f[j+2] && reads19(g,h.b) && h.a!=g.c {
                    f[j]=Rec::ccx(g.a^g.b^h.b,h.a,g.c);
                    f.remove(j+2);
                }
                j+=1;
            }
            let mut k=0;
            for j in 0..f.len(){
                if k>0 && f[k-1]==f[j]{k-=1;}else{f[k]=f[j];k+=1;}
            }
            f.truncate(k);
            if f.len()==n{break;}
        }
    }

    // Match a controlled tap, n complemented inputs and two equal
    // dirty ladders around a controlled toggle. The ladders have no
    // net side effects. Restoring the middle toggle gives a pure oracle.
    fn cone19(w:&[Rec],t:usize)->Option<(usize,usize,Vec<Rec>,u64)> {
        let first=w[t];let y=first.c;
        let n=w[t+1..].iter().take(7).take_while(|r|r.kind==6).count();
        if !(2..=6).contains(&n){return None;}
        let h=t+6*n+4;
        let mid=w.get(t..h)?;
        let pivot=mid[3*n+2];
        if first.kind!=13 || pivot.kind!=13 || !mid.iter().copied().all(valid){return None;}
        let c=if reads19(first,pivot.a){pivot.a}else{pivot.b};
        if !reads19(first,c){return None;}
        let a=first.a^first.b^c;let d=pivot.a^pivot.b^c;
        let mut live=[false;628];let mut used=[false;628];
        for q in [a,c,d,y,pivot.c] {
            if std::mem::replace(&mut used[q as usize],true){return None;}
        }
        live[a as usize]=true;live[d as usize]=true;
        let run=&mid[n+1..3*n+2];
        if run!=&mid[3*n+3..5*n+4] || mid[1..n+1]!=mid[5*n+4..]{return None;}
        let mut p=pivot.c;
        for i in 0..n{
            let b=mid[i+1].a;
            if std::mem::replace(&mut used[b as usize],true){return None;}
            live[b as usize]=true;
            let g=run[i];
            if g.kind!=13 || g!=run[2*n-i] || g!=Rec::ccx(p,if i==0{a}else{mid[i].a},g.c)
                || std::mem::replace(&mut used[g.c as usize],true){return None;}
            p=g.c;
        }
        if run[n]!=Rec::ccx(p,mid[n].a,y){return None;}

        let mut word=Word19::default();
        word.step(pivot,false)?;
        let (mut l,mut r)=(t,h);
        let mut best=None;
        for _ in 0..768 {
            if l==0 || r==w.len(){break;}
            let (x,z)=(w[l-1],w[r]);
            if !safe19(x,c,y)||!safe19(z,c,y){break;}
            if word.step(x,true).is_none(){break;}
            l-=1;
            if let Some(fix)=word.residual(){best=Some((l,r,fix));}
            if word.step(z,false).is_none(){break;}
            r+=1;
            if let Some(fix)=word.residual(){best=Some((l,r,fix));}
        }
        let (l,r,fix)=best?;
        if t-l<32{return None;}
        // On c=0 the middle oracle vanishes. On c=1 specialize
        // every use of c before computing its observable controls.
        let mut f=Vec::with_capacity(t-l);
        for &g in &w[l..t]{
            f.push(if reads19(g,c) {
                if g.kind==8 {Rec::x(g.b,NONE)} else {Rec::cx(g.a^g.b^c,g.c,NONE)}
            }else{g});
        }
        simplify19(&mut f,&live);
        let old=w[l..r].iter().filter(|g|g.kind==13).count();
        let price=2*f.iter().filter(|g|g.kind==13).count()+4*n+5;
        let size=2*f.len()+mid.len()+1+usize::from(fix.is_some());
        if price>=old || size>=r-l{return None;}
        let mut out=Vec::with_capacity(size);
        out.extend_from_slice(&f);
        out.extend_from_slice(mid);
        out.push(pivot);
        out.extend(f.into_iter().rev());
        out.extend(fix);
        Some((l,r,out,(old-price)as u64))
    }

    fn reduce19(buf:&mut Vec<Rec>,dst:&mut Vec<Rec>)->u64 {
        dst.clear();
        let (mut start,mut i,mut saved)=(0,0,0);
        while i+16<=buf.len(){
            if buf[i+1].kind==6 && buf[i+2].kind==6 && buf[i].kind==13 {
                if let Some((a,b,z,n))=cone19(&buf[start..],i-start) {
                    dst.extend_from_slice(&buf[start..start+a]);
                    dst.extend_from_slice(&z);saved+=n;
                    start+=b;i=start;continue;
                }
            }
            i+=1;
        }
        if start!=0{dst.extend_from_slice(&buf[start..]);std::mem::swap(buf,dst);}
        saved
    }


    // Four biased suffix updates on a 34-bit word. The net carry into
    // bit 11 is Boolean even though the second update subtracts.
    // Logical labels 0..33=data, 34=enable, 35..66=arbitrary scratch.
    mod carry20 {
        use super::*;
        fn x(q:u16)->Rec {Rec::x(q,NONE)}
        fn c(a:u16,b:u16)->Rec {Rec::cx(a,b,NONE)}
        fn t(a:u16,b:u16,d:u16)->Rec {Rec::ccx(a,b,d)}

        // Two excursions over the dirty difference ladder. p and q
        // toggle its seed, either side of the second (or first) visit.
        fn ripple(v:&mut Vec<Rec>,lo:u16,end:u16,w:u16,mask:u64,sub:bool,p:&[Rec],q:&[Rec]){
            let n=end-lo-1;
            let mix=|i|c(w+i,lo+i);
            let rung=|i|t(lo+i,w+i,if i+1==n {end-1}else{w+i+1});
            if sub {v.extend((0..n).map(mix));}
            else {v.extend((1..n).rev().map(mix));}
            for i in (1..n).rev(){v.push(c(w+i-1,w+i));}
            if sub {v.extend_from_slice(p);}
            for i in 0..n {
                if i!=0 || sub {v.push(mix(i));}
                if mask>>(lo+i)&1!=0 {v.push(x(lo+i));}
                v.push(rung(i));
            }
            v.extend((0..n-1).rev().map(rung));
            v.extend_from_slice(if sub {q}else{p});
            v.extend((0..n).map(rung));
            for i in (0..n).rev(){
                if i+1<n {v.push(rung(i));}
                if i!=0 || !sub {v.push(mix(i));}
            }
            if !sub {v.extend_from_slice(q);}
            for i in 1..n {v.push(c(w+i-1,w+i));}
            if sub {v.extend((1..n).map(mix));}
            else {v.extend((0..n).rev().map(mix));}
        }

        fn word(m:bool,hi:u64,end:u16)->Vec<Rec> {
            let mut v=Vec::with_capacity(if end==34 {1085}else{210});
            for (k,mask) in [(10,hi),(6,1024),(4,if m {64}else{96}),(0,30)] {
                let mut p=Vec::with_capacity(3);
                if k!=6 && !m {p.push(c(34,k));}
                if matches!(k,10|0)==m {p.push(x(k));}
                if k==10 && end==12 {
                    v.extend(p);v.push(t(34,k,11));continue;
                }
                let seed=t(34,k,35);
                p.push(seed);
                let q=[seed,c(34,k)];
                ripple(&mut v,k+1,end,35,mask,k==6,&p,&q[..1+usize::from(k==6)]);
            }
            v
        }

        fn rename(g:Rec,r:&[u16;67])->Rec {
            let a=r[g.a as usize];
            if g.kind==6 {return x(a);}
            let b=r[g.b as usize];
            if g.kind==8 {c(a,b)}else{t(a,b,r[g.c as usize])}
        }

        // Difference of two dirty evaluations gives the exact carry
        // predicate. Only the first evaluation has the affine offsets.
        fn predicate(m:bool)->Vec<Rec> {
            let mut v:Vec<_>=(0..11).filter(|&i|!m || (i!=5 && i!=6)).map(x).collect();
            let flips=v.len();
            for affine in [true,false] {
                let start=v.len();
                if affine {v.push(t(0,1,35));}
                for i in 2..11 {
                    v.push(t(i,i+33,i+34));
                    if affine && matches!(i,3|4|5|9) {v.push(x(i+34));}
                }
                let stop=v.len();
                v.push(t(34,44,45));
                for j in (start..stop).rev(){v.push(v[j]);}
            }
            for j in (0..flips).rev(){v.push(v[j]);}
            v
        }

        pub(super) fn replacement(m:bool,hi:u64)->Vec<Rec>{
            let mut low=word(m,0,12);
            let mut map=std::array::from_fn(|i|i as u16);
            map[11]=45;
            for g in &mut low {*g=rename(*g,&map);}
            let mut v=Vec::with_capacity(494);
            ripple(&mut v,11,34,45,hi,false,&predicate(m),&low);
            v
        }

        // Bind every logical label, then check every complete record
        // including unused fields and condition. Require an injection.
        pub(super) fn bind(src:&[Rec],pat:&[Rec])->Option<[u16;67]> {
            let mut r=[NONE;67];
            for (&g,&z) in pat.iter().zip(src.get(..pat.len())?) {
                if g.kind!=z.kind || z.a==NONE || (g.kind!=6 && z.b==NONE) || (g.kind==13 && z.c==NONE) {return None;}
                let (mut a,mut b)=(z.a,z.b);
                let i=g.a as usize;
                if g.kind!=6 {
                    let j=g.b as usize;
                    if g.kind==13 {
                        if r[i]==b || r[j]==a {std::mem::swap(&mut a,&mut b);}
                        if r[g.c as usize]==NONE {r[g.c as usize]=z.c;}
                    }
                    if r[j]==NONE {r[j]=b;}
                }
                if r[i]==NONE {r[i]=a;}
                if rename(g,&r)!=z {return None;}
            }
            for i in 0..67 {
                if r[i] as usize>=super::super::NQ || r[..i].contains(&r[i]) {return None;}
            }
            Some(r)
        }
        pub(super) fn pattern(m:bool,hi:u64)->Vec<Rec>{word(m,hi,34)}
        pub(super) fn run(buf:&mut Vec<Rec>,dst:&mut Vec<Rec>)->u64 {
            let (mut start,mut i,mut saved)=(0,0,0);
            dst.clear();
            while i+1080<=buf.len() {
                let s=&buf[i..];
                if s[42].kind==6 && s[45].kind==6 && s[43].kind==13 && s[0].kind==8
                    && s[41].kind==8 && s[41].b==s[20].a && s[1].a==s[21].a {
                    let extra=usize::from(s[63].kind==6);
                    let hi=(1u64<<(18+extra))-2048;
                    let m=s[113+extra].kind==6;
                    let pat=pattern(m,hi);
                    if let Some(r)=bind(s,&pat) {
                        dst.extend_from_slice(&buf[start..i]);
                        dst.extend(replacement(m,hi).into_iter().map(|g|rename(g,&r)));
                        saved+=225;
                        i+=pat.len();start=i;continue;
                    }
                }
                i+=1;
            }
            if start!=0 {dst.extend_from_slice(&buf[start..]);std::mem::swap(buf,dst);}
            saved
        }
    }




    // Replace a pair of selected dirty ripples, preserving a middle
    // word that can touch the selector but no other bound label.
    mod dual21 {
        use super::{Rec,NONE,valid};
        const N:usize=128;
        const RIGHT:usize=906;
        const MIN:usize=1047+RIGHT;
        fn c(a:u16,b:u16)->Rec {Rec::cx(a,b,NONE)}
        fn t(a:u16,b:u16,d:u16)->Rec {Rec::ccx(a,b,d)}

        pub(super) struct Word {
            pub a:[u16;N], pub y:[u16;N+2],
            pub g:u16, pub p:u16, pub q:u16, pub flips:usize,
        }

        // Increment three high bits controlled by one or two bits.
        // The two spare labels may start in either state. Differencing
        // visits removes their dirty contributions and restores both.
        fn inc(v:&mut Vec<Rec>,hi:[u16;3],a:u16,b:Option<u16>,q:u16,r:u16) {
            let [l,m,h]=hi;
            if let Some(b)=b {
                let f=t(a,b,q);
                let j=t(l,q,r);
                let z=t(m,r,h);
                let s=t(l,q,m);
                v.extend([f,j,z,j,f,j,z,j, f,s,f,s, t(a,b,l)]);
            } else {
                let f=t(a,l,q);
                let j=t(m,q,h);
                v.extend([f,j,f,j,t(a,l,m),c(a,l)]);
            }
        }

        impl Word {
            // The source pattern in the forward direction. The
            // reversed CNOT layers have distinct lower endpoints.
            pub fn original(&self,left:bool)->Vec<Rec>{
                let Self{a,y,g,p,q,flips}=*self;
                let mut v=Vec::with_capacity(1048);
                let fan=||y[..=N].iter().map(|&b|c(g,b));
                let mix=||(1..N).rev().map(|i|c(a[i],y[i]));
                if left {v.extend(fan());v.extend(mix());}
                v.extend([t(g,a[0],y[0]),t(g,a[N-1],y[N])]);
                for i in (2..N).rev(){v.push(c(a[i-1],a[i]));}
                let rung=|i:usize|t(y[i],a[i],a[i+1]);
                for i in 0..N {
                    if i!=0 {v.push(t(g,a[i],y[i]));}
                    if left && i<flips {v.push(Rec::x(y[i],NONE));}
                    if i+1<N {v.push(rung(i));}
                }
                let x=t(p,a[N-1],y[N]);
                let r=t(y[N-1],g,p);
                let s=t(y[N],p,q);
                let z=t(q,a[N-1],y[N+1]);
                v.extend([x,r,x,s,z,s,r,s,z,s]);
                v.extend((0..N-1).rev().map(rung));
                for i in 2..N {v.push(c(a[i-1],a[i]));}
                let e=t(p,a[N-1],y[N+1]);
                let f=t(y[N],g,p);
                v.extend([e,f,e,f]);
                if !left {v.extend(mix());}
                v.extend(fan());
                if !left {v.push(c(g,y[N+1]));}
                v
            }

            // Conceptually subtract A from (Y,p) then add it back,
            // with selector complements at the two cuts. The common
            // linear input basis commutes with the intervening flips,
            // so both copies cancel. Only the adder suffix is needed.
            pub fn replacement(&self,mid:&[Rec])->Vec<Rec>{
                let Self{a,y,g,p,q,flips}=*self;
                let b=|i:usize|if i==0 {p}else{y[i-1]};
                let rung=|i:usize|t(a[i],b(i),a[i+1]);
                let hi=[y[N-1],y[N],y[N+1]];
                let mut add=Vec::with_capacity(670);
                add.extend((0..N-1).map(rung));
                inc(&mut add,hi,a[N-1],Some(b(N-1)),q,a[0]);
                for i in (0..N).rev(){
                    add.push(c(a[i],b(i)));
                    if i>0 {add.push(rung(i-1));}
                }
                for i in 1..N {add.push(c(a[i-1],a[i]));}
                for k in hi {add.push(c(a[N-1],k));}
                inc(&mut add,hi,a[N-1],None,q,a[0]);
                for i in 0..N {add.push(c(a[i],b(i)));}
                let flip=||(0..N+3).map(|i|c(g,b(i)));
                let mut v=Vec::with_capacity(1726+mid.len());
                for &k in &y[..flips] {v.push(Rec::x(k,NONE));}
                v.extend(flip());
                v.extend(add.iter().rev().copied());
                v.extend(flip());
                v.extend_from_slice(mid);
                v.extend(flip());
                v.extend(add);
                v.push(c(g,p));
                v
            }
        }

        // Extract a candidate binding, then compare both complete
        // spellings, including conditions, targets and unused fields.
        fn find(w:&[Rec])->Option<(usize,Vec<Rec>)> {
            let g=w[0].a;
            let flips=if w[384+3*13].kind==6 {14}else{13};
            let top=638+flips;
            let mut a=[0;N];
            let mut y=[0;N+2];
            for i in 0..=N {y[i]=w[i].b;}
            y[N+1]=w[top+4].c;
            for i in 1..N {a[i]=w[256-i].a;}
            a[0]=w[256].a^w[256].b^g;
            let p=w[top].a^w[top].b^a[N-1];
            let q=w[top+3].c;
            let mut used=[false;628];
            for i in a.into_iter().chain(y).chain([g,p,q]) {
                if i>=628 || used[i as usize] {return None;}
                used[i as usize]=true;
            }
            let word=Word{a,y,g,p,q,flips};
            let left=word.original(true);
            if !w.starts_with(&left) {return None;}
            let right=word.original(false);
            used[g as usize]=false;
            for j in left.len()..=left.len()+96 {
                if w.len()<j+RIGHT {return None;}
                if w[j]==right[0] && w[j..].starts_with(&right) {
                    return Some((j+right.len(),word.replacement(&w[left.len()..j])));
                }
                let z=w[j];
                if !valid(z) || used[z.a as usize] || (z.kind!=6 && used[z.b as usize])
                    || (z.kind==13 && used[z.c as usize]) {return None;}
            }
            None
        }

        pub(super) fn run(buf:&mut Vec<Rec>,dst:&mut Vec<Rec>)->u64 {
            let (mut start,mut i,mut saved)=(0,0,0);
            dst.clear();
            while i+MIN<=buf.len() {
                let s=&buf[i..];
                // The first 129 rows must be CX with one control.
                // If position N fails, every start through i+N fails.
                // Otherwise a mismatch at j<N rules out i..=i+j,
                // since all those windows contain both j and N.
                let g=s[N].a;
                if s[N].kind!=8 {i+=N+1;continue;}
                let mut j=N;
                while j>0 && s[j-1].kind==8 && s[j-1].a==g {j-=1;}
                if j>0 {i+=j;continue;}
                if s[N+1].kind==8 && s[N+1].a==g {
                    // A valid binding changes control at 129.
                    // Skip a long same-control fan up to its last 129 rows.
                    let mut end=N+2;
                    while end<s.len() && s[end].kind==8 && s[end].a==g {end+=1;}
                    i+=end-(N+1);continue;
                }
                if s[256].kind==13 && s[129].b==s[127].b {
                    if let Some((n,v))=find(s) {
                        dst.extend_from_slice(&buf[start..i]);
                        dst.extend(v);
                        saved+=250;
                        i+=n;start=i;continue;
                    }
                }
                i+=1;
            }
            if start!=0 {dst.extend_from_slice(&buf[start..]);std::mem::swap(buf,dst);}
            saved
        }
    }


    // Exact conjugated equality test for an odd product. Only the
    // matched input set matters, since both arms are uncomputed.
    mod odd22 {
        use super::{Rec,NONE};
        fn c(a:u16,b:u16)->Rec {Rec::cx(a,b,NONE)}
        fn t(a:u16,b:u16,d:u16)->Rec {Rec::ccx(a,b,d)}
        fn x(a:u16)->Rec {Rec::x(a,NONE)}
        const FLIP:[usize;5]=[4,6,7,8,9];

        struct Word {
            n:usize, a:[u16;18], y:[u16;20], z:[u16;20],
            root:Rec, target:u16,
        }
        impl Word {
            // Product Y*(1+2A) mod 2^n. In the fused spelling the last
            // low product of each row also seeds the next carry.
            fn original(&self,fused:bool)->Vec<Rec> {
                let Self{n,a,y,z,root,target}=*self;
                let mut v=Vec::with_capacity(2240);
                if !fused {v.push(t(y[n-2],a[0],y[n-1]));}
                for i in (0..n-2).rev() {
                    let b=&y[i+1..n];
                    let l=b.len();
                    let mix=||(1..l).map(|j|c(a[j],b[j]));
                    let diff=||(2..l).map(|j|c(a[j-1],a[j]));
                    let rung=|j:usize|t(b[j],a[j],a[j+1]);
                    let sum=|j:usize|t(y[i],a[j],b[j]);
                    v.extend(mix());
                    v.extend(diff().rev());
                    if fused {
                        v.extend([c(b[1],a[1]),t(b[0],a[0],b[1]),c(b[1],a[1])]);
                    } else {v.push(rung(0));}
                    v.extend((1..l-1).map(rung));
                    v.push(sum(l-1));
                    for j in (1..l-1).rev(){v.extend([rung(j),sum(j)]);}
                    v.push(rung(0));
                    v.extend(diff());
                    if !fused || i==0 {v.push(sum(0));}
                    v.extend(mix());
                }
                let end=v.len();
                for pass in 0..2 {
                    v.push(root);
                    let link=|j:usize|t(y[j],z[j],z[j+1]);
                    for j in 0..n {
                        if pass==0 && FLIP.contains(&j){v.push(x(y[j]));}
                        v.push(link(j));
                    }
                    v.push(t(y[n],z[n],target));
                    v.extend((0..n).rev().map(link));
                }
                // The inverse delays polarity restoration to the
                // last write before each bit's first use as a control.
                for j in ((if fused {4}else{3})..end).rev() {
                    let g=v[j];v.push(g);
                    if g.kind==13 && (g.a==y[0] || g.b==y[0])
                        && FLIP.iter().any(|&k|y[k]==g.c) {v.push(x(g.c));}
                }
                v.extend([c(a[1],y[n-1]),t(y[n-2],a[0],a[1])]);
                v
            }

            // For i>=1 add Y_i*A-floor(A/2) at weight 2^(i+1).
            // A negative row is an ordinary add on complemented bits.
            // Consecutive rows share the A differences and combine
            // their adjacent sign and addend masks on the overlap.
            fn replacement(&self,center:&[Rec])->Vec<Rec> {
                let Self{n,a,y,..}=*self;
                let mut v=Vec::with_capacity(1720);
                let diff=||(2..n-1).map(|j|c(a[j-1],a[j]));
                v.extend(diff().rev());
                for i in (1..n-1).rev() {
                    let b=&y[i..n];
                    let l=b.len()-1;
                    if l>=2 {
                        v.push(c(b[0],b[1]));
                        for j in 2..l {v.extend([c(b[1],b[j]),c(a[j],b[j])]);}
                        v.extend([c(a[1],b[1]),x(b[1])]);
                    }
                    v.push(c(a[l],b[l]));
                    let rung=|j:usize|t(a[j],b[j],a[j+1]);
                    v.extend((0..l-1).map(rung));
                    v.push(t(a[l-1],b[l-1],b[l]));
                    for j in (1..l).rev(){v.extend([c(a[j],b[j]),rung(j-1)]);}
                }
                v.extend(diff());
                for j in 1..n-2 {v.extend([c(a[j],y[1+j]),c(y[1],y[1+j]),x(y[1+j])]);}
                // Even Y always fails. For odd Y the signed result is
                // Y*(1+2A)-2*A_0. The tested constant ends in binary 11.
                v.push(c(a[0],y[1]));
                let end=v.len();
                v.extend_from_slice(center);
                v.extend(FLIP.map(|j|x(y[j])));
                for i in (0..end).rev(){v.push(v[i]);}
                v
            }
        }

        // Exact multiplication even off the accepting fiber. Include
        // row zero, then undo the aggregate +2*floor(A/2) offset.
        fn full23(a:&[u16;18],y:&[u16;20],n:usize)->Vec<Rec> {
            let diff=||(2..n-1).map(|j|c(a[j-1],a[j]));
            let mut v=Vec::with_capacity(960);
            v.extend(diff().rev());
            for i in (0..n-1).rev() {
                let b=&y[i..n];
                let l=b.len()-1;
                if l>=2 {
                    v.push(c(b[0],b[1]));
                    for j in 2..l {v.extend([c(b[1],b[j]),c(a[j],b[j])]);}
                    v.extend([c(a[1],b[1]),x(b[1])]);
                }
                // At i=0 the two identical high masks cancel.
                if i!=0 {v.push(c(a[l],b[l]));}
                let start=v.len();
                let rung=|j:usize|t(a[j],b[j],a[j+1]);
                v.extend((0..l-1).map(rung));
                v.push(t(a[l-1],b[l-1],b[l]));
                for j in (1..l).rev(){v.extend([c(a[j],b[j]),rung(j-1)]);}
                if i==0 {
                    let end=v.len();
                    for j in 1..l {v.extend([c(y[0],y[j]),x(y[j])]);}
                    // Inverse add without the two carry-in gates.
                    for j in (start+1..end-1).rev(){v.push(v[j]);}
                }
            }
            v.extend(diff());
            for j in 1..n-1 {v.push(c(a[j],y[j]));}
            v
        }

        pub(super) fn arms23(w:&[Rec],fused:bool)->Option<(usize,Vec<Rec>,u64)> {
            let left=if fused {953}else{937};
            let right=left+252;
            let tail=if fused {1075}else{1059};
            if w.len()<right+tail {return None;}
            if !w[left..right].iter().all(|&g|super::valid(g)) {return None;}
            let s=&w[right..];
            let mut a=[0;18];let mut y=[0;20];
            for i in 1..18 {a[i]=s[17-i].a;y[i+1]=s[17-i].b;}
            y[0]=w[left+3].a^w[left+3].b^w[left+2].c;
            y[1]=s[17].c;
            a[0]=s[17].a^s[17].b^y[0];
            let mut used=[false;628];
            for &q in a.iter().chain(&y[..19]){
                if q>=628 || used[q as usize]{return None;}
                used[q as usize]=true;
            }
            // Reuse R22's source generator. Only the two outer arms
            // are compared. Every intermediate record is copied as is.
            let original=|n|Word{a,y,n,z:[0;20],root:w[left+2],target:0}.original(fused);
            if w[..left]!=original(18)[..left] {return None;}
            let back=original(19);
            if s[..tail]!=back[back.len()-tail..] {return None;}
            let mut v=full23(&a,&y,18);
            v.extend_from_slice(&w[left..right]);
            v.extend(FLIP.map(|j|x(y[j])));
            v.extend(full23(&a,&y,19).into_iter().rev());
            Some((right+tail,v,if fused {192}else{224}))
        }

        // Bind from the dirty AND and final row, then require equality
        // of every record, including all conditions and unused fields.
        fn find(buf:&[Rec],p:usize,n:usize,start:usize)->Option<(usize,usize,Vec<Rec>,u64)> {
            let s=&buf[p..];
            let root=s[0];
            if root.kind!=13 || root!=s[2*n+7] {return None;}
            let mut a=[0;18];let mut y=[0;20];let mut z=[0;20];
            z[0]=root.c;
            let mut k=1;
            for j in 0..=n {
                if FLIP.contains(&j){k+=1;}
                y[j]=s[k].a^s[k].b^z[j];
                if j<n {z[j+1]=s[k].c;k+=1;}
            }
            let target=s[k].c;
            for j in 1..n-1 {a[j]=buf[p-(n-1-j)].a;}
            let g=buf[p-(n-1)];
            a[0]=g.a^g.b^y[0];
            let mut used=[false;628];
            for q in a[..n-1].iter().chain(&y[..=n]).chain(&z[..=n]).copied()
                .chain([target,root.a,root.b]) {
                if q>=628 || used[q as usize] {return None;}
                used[q as usize]=true;
            }
            if root!=t(root.a,root.b,z[0]) {return None;}
            let word=Word{n,a,y,z,root,target};
            for fused in [false,true] {
                let arm=match (n,fused) {(18,false)=>937,(18,true)=>953,(19,false)=>1055,_=>1072};
                if p-start<arm {continue;}
                let left=p-arm;
                let old=word.original(fused);
                if !buf[left..].starts_with(&old) {continue;}
                let new=word.replacement(&s[..4*n+9]);
                let count=|v:&[Rec]|v.iter().filter(|g|g.kind==13).count() as u64;
                let saved=count(&old)-count(&new);
                return Some((left,left+old.len(),new,saved));
            }
            None
        }
        pub(super) fn run(buf:&mut Vec<Rec>,dst:&mut Vec<Rec>)->u64 {
            let (mut start,mut p,mut saved)=(0,937,0);
            dst.clear();
            while p+1022<=buf.len() {
                // First pass has four X gates at offsets 8,10,12,14.
                // A missing pair rules out eight consecutive centers.
                if buf[p+14].kind!=6 && buf[p+15].kind!=6 {p+=8;continue;}
                if buf[p+14].kind==6 && buf[p+12].kind==6 && buf[p+8].kind==6 {
                    if let Some((l,r,v,t))=find(buf,p,18,start).or_else(||find(buf,p,19,start)) {
                        dst.extend_from_slice(&buf[start..l]);dst.extend(v);
                        start=r;p=r+937;saved+=t;continue;
                    }
                }
                p+=1;
            }
            if start!=0 {dst.extend_from_slice(&buf[start..]);std::mem::swap(buf,dst);}
            saved
        }
    }

    // Overlapping 110-bit controlled ripples. Share the
    // differenced basis across rows to fund product pairs per row.
    mod red23 {
        use super::{Rec,NONE,valid,odd22};
        const N:usize=110;
        const WIDTH:[usize;15]=[0,0,36,48,54,58,60,62,64,64,66,66,66,68,68];
        const ROWS:usize=14;
        fn c(a:u16,b:u16)->Rec{Rec::cx(a,b,NONE)}
        fn t(a:u16,b:u16,z:u16)->Rec{Rec::ccx(a,b,z)}
        struct Row<'a,const N:usize>{
            u:[u16;N],y:[u16;N],a:[u16;N],
            g:u16,p:u16,q:u16,mid:&'a [Rec],
        }
        fn fan(v:&mut Vec<Rec>,p:u16,q:u16,b:&[u16],stride:usize){
            let copy=||b.iter().step_by(stride).skip(1).map(|&j|c(b[0],j));
            v.extend(copy());v.push(t(p,q,b[0]));v.extend(copy());
        }
        impl<'a,const N:usize> Row<'a,N>{
            fn read(w:&'a [Rec],mid_len:Option<usize>)->Option<(Self,usize)>{
                if w.len()<1128 && mid_len.is_none() {return None;}
                let b=if let Some(m)=mid_len {3*N-1+m}else if w[357].kind==13 && w[358].kind==8 {357}else{358};
                if w.len()<b+7*N+1 || w[b+2*N].kind!=13 || w[b+2*N]!=w[b+6*N]{return None;}
                let g=w[b+2*N].c;
                let p=w[b+2*N].a;let q=w[b+2*N].b;
                let u=std::array::from_fn(|i|w[b+2*i].a^w[b+2*i].b^g);
                let y=std::array::from_fn(|i|w[b+2*i].c);
                let a=std::array::from_fn(|i|w[3*i+1].c);
                let mut used=[false;628];
                for x in a.into_iter().chain(y).chain([u[0],p,q,g]){
                    if x>=628 || used[x as usize]{return None;}
                    used[x as usize]=true;
                }
                if u[1..]!=a[..N-1] {return None;}
                let mut k=0;
                for i in 0..N{
                    if w[k]!=c(a[i],y[i]){return None;} k+=1;
                    if i>0 {if w[k]!=c(a[i],u[i]){return None;} k+=1;}
                    if w[k]!=t(u[i],y[i],a[i]){return None;} k+=1;
                }
                let mid=&w[k..b];
                k=b;
                for i in 0..N {
                    if w[k]!=t(g,u[i],y[i]) || w[k+1]!=c(g,y[i]){return None;} k+=2;
                }
                if w[k]!=t(p,q,g){return None;} k+=1;
                for i in (0..N).rev(){
                    if w[k]!=t(u[i],y[i],a[i]) || w[k+1]!=t(g,u[i],y[i]){return None;} k+=2;
                    if i>0 {if w[k]!=c(a[i],u[i]){return None;} k+=1;}
                    if w[k]!=c(a[i],y[i]){return None;} k+=1;
                }
                if w[k]!=t(p,q,g){return None;} k+=1;
                for j in y {if w[k]!=c(g,j){return None;} k+=1;}
                Some((Self{u,y,a,g,p,q,mid},k))
            }

            fn core(&self,v:&mut Vec<Rec>,width:usize){
                let Self{u,y,a,g,p,q,mid}=*self;
                let rung=|i:usize|t(u[i],y[i],a[i]);
                v.extend((0..N).map(rung));
                v.extend_from_slice(mid);
                // With h=p*q, the three products are (x+h)z,
                // (x+h)(z+h), x(z+h). XOR the middle into both
                // outputs to write h*!x and h*!z before unwinding.
                let prod=|k:usize|(0..width).step_by(2).map(move |i|t(u[i],u[i+1],y[i+k]));
                let mix=||(0..width).step_by(2).map(|i|c(y[i],y[i+1]));
                fan(v,p,q,&u[..width],2);v.extend(prod(0));
                fan(v,p,q,&u[1..width],2);v.extend(mix());v.extend(prod(0));v.extend(mix());
                fan(v,p,q,&u[..width],2);v.extend(prod(1));
                fan(v,p,q,&u[1..width],2);
                for i in width..N {v.extend([t(g,u[i],y[i]),c(g,y[i])]);}
                v.push(t(p,q,g));
                for i in (0..N).rev(){
                    v.push(rung(i));
                    if i>=width {v.push(t(g,u[i],y[i]));}
                }
                v.push(t(p,q,g));
                for &j in &y[width..]{v.push(c(g,j));}
                fan(v,p,q,&y[..width],1);
            }
        }
        fn group<const N:usize>(w:&[Rec],mids:&[usize])->Option<(usize,Vec<Rec>,u64)>{
            let mut rows=Vec::with_capacity(ROWS);
            let mut end=0;
            while rows.len()<ROWS {
                let pos=end+usize::from(end!=0);
                if pos>=w.len(){break;}
                let Some((r,len))=Row::<N>::read(&w[pos..],mids.get(rows.len()).copied()) else {break;};
                end=pos+len;
                let sep=Rec::x(r.y[N-1],NONE);
                rows.push(r);
                if w.get(end)!=Some(&sep) {break;}
            }
            let count=rows.len();
            if count<2 {return None;}
            let width=WIDTH[count];
            let first=&rows[0];let a=&first.a;
            let mut used=[false;628];
            for x in first.u.into_iter().chain(first.y).chain([a[N-1]]) {used[x as usize]=true;}
            for (i,r) in rows.iter().enumerate().skip(1) {
                if r.a!=*a || r.u!=first.u || r.y[1..]!=rows[i-1].y[..N-1]
                    || used[r.y[0] as usize] {return None;}
                used[r.y[0] as usize]=true;
            }
            // The top carry may be read and inverted an even number
            // of times. No other encoded bit may
            // enter the middle, including preloaded future low bits.
            used[a[N-1] as usize]=false;
            for r in &rows{
                if [r.g,r.p,r.q].into_iter().any(|x|used[x as usize]) {return None;}
                let mut inverted=false;
                for &z in r.mid{
                    if !valid(z) || used[z.a as usize] || (z.kind!=6 && used[z.b as usize])
                        || (z.kind==13 && used[z.c as usize]){return None;}
                    match z.kind {
                        6 if z.a==a[N-1]=>inverted=!inverted,
                        8 if z.b==a[N-1]=>return None,
                        13 if z.c==a[N-1]=>return None,
                        _=>{}
                    }
                }
                if inverted {return None;}
                used[r.y[N-1] as usize]=false;
            }
            let mut v=Vec::with_capacity(end);
            let mix=|y:[u16;N]|(0..N).map(move |j|c(a[j],y[j]));
            let diff=||(1..N).map(|j|c(a[j],a[j-1]));
            v.extend(mix(first.y));
            for r in &rows[1..]{v.push(c(a[0],r.y[0]));}
            v.extend(diff());
            for (i,r) in rows.iter().enumerate(){
                if i>0 {
                    let high=rows[i-1].y[N-1];
                    v.extend([c(a[N-1],high),Rec::x(high,NONE)]);
                    for j in 1..N {v.push(c(a[j-1],r.y[j]));}
                }
                r.core(&mut v,width);
            }
            v.extend(diff().rev());v.extend(mix(rows[count-1].y));
            Some((end,v,(count*(width/2-5)) as u64))
        }
        // A reversed three-row family has 111 positions and one
        // additional low carry mask. It commutes with the first CX.
        pub(super) fn reverse24(w:&[Rec])->Option<(usize,Vec<Rec>,u64)> {
            for (len,mids) in [(3402,[11,29,29]),(3406,[12,30,31])] {
                if w.len()<len || w[len-1].kind!=8 || w[len-2].kind!=8 {continue;}
                let mut a:Vec<_>=w[..len].iter().rev().copied().collect();
                let low=a.remove(1);
                if low!=c(a[0].a,a[1].a^a[1].b^a[0].b){continue;}
                if let Some((n,mut out,t))=group::<111>(&a,&mids) {
                    if n+1!=len {continue;}
                    out.reverse();out.push(low);
                    return Some((len,out,t));
                }
            }
            None
        }

        pub(super) fn run(buf:&mut Vec<Rec>,dst:&mut Vec<Rec>)->u64{
            let (mut start,mut i,mut saved)=(0,0,0);
            dst.clear();
            while i+2248<=buf.len(){
                let w=&buf[i..];
                // Any start in the next eight positions needs either
                // matching CX controls at 1126 and 1127, or an X at
                // 953 or 954 (969 or 970 in the fused spelling).
                let possible=(w[1126].a==w[1127].a) & (w[1127].kind==8);
                if !(possible | (w[953].kind==6) | (w[954].kind==6)
                      | (w[969].kind==6) | (w[970].kind==6)) {i+=8;continue;}
                let hit=if w.len()>=2257 && w[1050].a==w[1051].a &&
                    w[1050].a==w[1052].a && w[1050].kind==8 && w[0].kind==8 &&
                    w[1].kind==13 && w[0].a==w[1].c {group::<N>(w,&[])}
                else if w[953].kind==6 && w[951].kind==6 && w[949].kind==6 && w[947].kind==6 && w[944].kind==6 {
                    odd22::arms23(w,false)
                } else if w[969].kind==6 && w[967].kind==6 && w[965].kind==6 && w[963].kind==6 && w[960].kind==6 {
                    odd22::arms23(w,true)
                } else {None};
                if let Some((n,v,t))=hit {
                    dst.extend_from_slice(&buf[start..i]);dst.extend(v);
                    i+=n;start=i;saved+=t;
                } else {i+=1;}
            }
            if start!=0 {dst.extend_from_slice(&buf[start..]);std::mem::swap(buf,dst);}
            saved
        }
    }

    // Collapse seven controlled rotations to eight reflections.
    // In the even ring, preserve intervening zero tests by exchanging
    // only the bits crossing each test boundary.
    mod red24 {
        use super::{Rec,NONE,red23};
        type Edge=(usize,usize);
        fn x(i:u16)->Rec {Rec::x(i,NONE)}
        fn c(i:u16,j:u16)->Rec {Rec::cx(i,j,NONE)}
        fn t(i:u16,j:u16,k:u16)->Rec {Rec::ccx(i,j,k)}

        struct Ring {
            d:[u16;129],z:[u16;32],s:[u16;7],
            a:u16,b:u16,n:usize,
        }
        impl Ring {
            // Recover a possible renaming from the first reflection,
            // the roots and first writes of the dirty work labels.
            fn bind(w:&[Rec],n:usize)->Option<Self>{
                let even=n==102;
                let mut d=[0;129];let mut z=[0;32];
                let roots=if even {[101,516,934,1363,1814,2309,2892]}
                    else {std::array::from_fn(|i|130+519*i)};
                let root=w[roots[0]];
                z[0]=w[roots[0]-1].c;z[1]=root.c;
                let s=roots.map(|j|w[j-1].a^w[j-1].b^z[1]);
                if even {
                    for i in 0..51 {d[i]=w[203+i].b;d[101-i]=w[203+i].a;}
                    for (i,j) in [412,1244,1673,1675,1677,1679,2128,2130,2132,2134,2136,2138,2140,2142]
                        .into_iter().enumerate(){z[i+2]=w[j].c;}
                    for i in 0..16 {z[i+16]=w[2631+2*i].c;}
                } else {
                    d[0]=w[260].a;
                    for i in 0..64 {d[i+1]=w[i].b;d[128-i]=w[i].a;}
                }
                let mut used=[false;628];
                for k in d[..n].iter().chain(&z[..if even {32}else{2}]).copied()
                    .chain(s).chain([root.a,root.b]) {
                    if k>=628 || used[k as usize]{return None;}
                    used[k as usize]=true;
                }
                Some(Self{d,z,s,a:root.a,b:root.b,n})
            }
            // Reflection j -> base + shift - j modulo n. Order the
            // transpositions to agree with the input scheduler.
            fn edges(&self,shift:usize)->Vec<Edge>{
                let n=self.n;
                let (base,start)=if n==102 {(100,shift.saturating_sub(1))}else{(0,shift.max(1))};
                let mut used=[false;129];
                let mut e=Vec::with_capacity(n/2);
                for i in 0..n{
                    let j=(i+start)%n;
                    let k=(n+base+shift-j)%n;
                    if j!=k && !used[j] {used[j]=true;used[k]=true;e.push((k,j));}
                }
                e
            }
            fn layer(&self,v:&mut Vec<Rec>,edges:&[Edge],i:usize,gray:bool,flip:bool,bias:usize,omit:usize){
                let d=&self.d;let s=self.s[i];let g=self.z[0];let f=self.z[1];
                let mix=|&(j,k):&Edge|c(d[j],d[k]);
                let product=|&(j,k):&Edge|t(g,d[k],d[j]);
                v.extend(edges.iter().map(mix));
                for e in edges {
                    if e.1<bias {v.push(x(d[e.1]));}
                    v.push(product(e));
                }
                if flip {v.push(x(s));}
                if gray {v.push(c(self.s[i+1],s));}
                v.extend([t(s,f,g),t(self.a,self.b,f),t(s,f,g)]);
                if gray {v.push(c(self.s[i+1],s));}
                v.extend(edges.iter().map(product));
                v.extend(edges[..edges.len()-omit].iter().map(mix));
            }
            // The scheduled spelling sinks some CNOTs into this
            // ladder and the closing Xs into the next reflection.
            fn test(&self,v:&mut Vec<Rec>,i:usize,normalized:bool){
                let m=1<<(i-1);
                let d=&self.d;let z=&self.z;let dst=self.s[i-1];
                if m==1 {
                    let h=t(d[0],z[2],dst);
                    v.extend([x(d[0]),h,t(self.a,self.b,z[2]),h]);
                    if normalized {v.push(x(d[0]));}
                    return;
                }
                let lead=|j:usize|c(d[m-2-j],d[j]);
                let rung=|j:usize|t(d[m-1-j],z[j],if j+1==m {dst}else{z[j+1]});
                let root=t(self.a,self.b,z[0]);
                if normalized {v.extend((0..m/2-1).map(lead));}
                v.push(root);
                for j in (0..m).rev() {
                    v.push(if j<m/2-1 {lead(j)}else{x(d[j])});
                    v.push(rung(m-1-j));
                }
                v.extend((0..m-1).rev().map(rung));
                v.push(root);
                v.extend((0..m).map(rung));
                v.extend((0..m-1).rev().map(rung));
                if normalized {v.extend(d[..m].iter().map(|&j|x(j)));}
            }
            fn word(&self,fast:bool)->Vec<Rec>{
                let mut v=Vec::with_capacity(3633);
                let even=self.n==102;
                let first=self.edges(0);
                if !fast {
                    for i in 0..7 {
                        let m=(1<<i)/2;
                        if even && i>0 {self.test(&mut v,i,false);}
                        self.layer(&mut v,&first,i,false,!even,if even {m}else{0},0);
                        self.layer(&mut v,&self.edges(1<<i),i,false,false,0,if even && m>0 {m-1}else{0});
                    }
                    return v;
                }
                for i in 0..7 {
                    if !even {v.push(x(self.s[i]));}
                    if i==0 {self.layer(&mut v,&first,0,false,false,0,0);continue;}
                    let prev=self.edges((1<<i)-1);
                    self.layer(&mut v,&prev,i-1,true,false,0,0);
                    if even {
                        let m=1<<(i-1);
                        let bridge=|v:&mut Vec<Rec>|{
                            for &(j,k) in &prev {
                                if (j<m)!=(k<m) {
                                    let a=self.d[j];let b=self.d[k];
                                    v.extend([c(a,b),t(self.s[i],b,a),c(a,b)]);
                                }
                            }
                        };
                        bridge(&mut v);self.test(&mut v,i,true);bridge(&mut v);
                    }
                }
                self.layer(&mut v,&self.edges(127),6,false,false,0,0);
                // The input ends before the last 31 CNOTs.
                if even {for j in 0..31 {v.push(c(self.d[62-j],self.d[j]));}}
                v
            }
        }
        impl Ring {
            fn read31(w:&[Rec],n:usize)->Option<Self>{
                let even=n==102;
                let mut d=[0;129];let mut z=[0;32];
                let root=w[if even {101}else{130}];
                let s=if even {
                    // F(1) on this ring has no fixed point.
                    for j in 0..51 {d[j]=w[203+j].b;d[101-j]=w[203+j].a;}
                    z[0]=w[100].c;z[1]=root.c;
                    for (j,k) in [417,866,1128,1130,1132,1134,1460,1462,1464,1466,1468,
                                  1470,1472,1474].into_iter().enumerate(){z[j+2]=w[k].c;}
                    for j in 0..16 {z[j+16]=w[1928+2*j].c;}
                    [w[100].a^w[100].b^z[1],w[305].a,w[525].a,w[746].a,
                     w[992].a,w[1288].a,w[1684].a]
                }else{
                    d[0]=w[261].a;
                    for j in 0..64 {d[j+1]=w[j+1].b;d[128-j]=w[j+1].a;}
                    z[0]=w[129].c;z[1]=root.c;
                    [0,260,522,784,1046,1308,1570].map(|i|w[i].a)
                };
                let mut used=[false;628];
                for q in d[..n].iter().chain(&z[..if even {32}else{2}]).copied()
                    .chain(s).chain([root.a,root.b]){
                    if q>=628 || used[q as usize]{return None;}
                    used[q as usize]=true;
                }
                let r=Self{d,z,s,a:root.a,b:root.b,n};
                let src=r.word(true);
                (w==src).then_some(r)
            }
            // Toggle dst by a*b*q. The dirty z[1] also toggles by a*b.
            fn product31(&self,q:u16,dst:u16)->[Rec;3]{
                let h=t(q,self.z[1],dst);
                [h,t(self.a,self.b,self.z[1]),h]
            }
            fn direct31(&self,v:&mut Vec<Rec>,axis:usize,q:u16){
                let e=self.edges(axis);
                let mix=|&(j,k):&Edge|c(self.d[j],self.d[k]);
                v.extend(e.iter().map(mix));
                v.extend(e.iter().map(|&(j,k)|t(q,self.d[k],self.d[j])));
                v.extend(e.iter().map(mix));
            }
            // Use the desired Gray bit on a*b=1 and the common s[1]
            // otherwise. Undo the basis change after the reflection.
            fn switch31(&self,v:&mut Vec<Rec>,axis:usize,u:u16,y:Option<u16>){
                let q=self.s[1];
                let start=v.len();
                if let Some(j)=y {v.push(c(j,u));}
                v.extend([c(u,q),c(q,u)]);v.extend(self.product31(q,u));
                let end=v.len();
                self.direct31(v,axis,u);
                for i in (start..end).rev(){v.push(v[i]);}
            }
            fn odd31(&self,v:&mut Vec<Rec>){
                let s=self.s;let q=s[1];
                v.extend(s.map(x));
                self.direct31(v,0,q);
                let basis=[c(q,s[3]),c(q,s[5])];
                v.extend(basis);
                let step=|v:&mut Vec<Rec>,i:usize,j:usize|{
                    if i!=j {v.push(c(s[j],s[i]));}
                    v.extend(self.product31(s[i],q));
                    if i!=j {v.push(c(s[j],s[i]));}
                };
                // The disabled sequence rotates by 45+4+16+64 = 129.
                // Only the axis 46 reflection needs the full product.
                step(v,0,0);self.direct31(v,45,q);
                let e=self.edges(46);
                let mix=|&(j,k):&Edge|c(self.d[j],self.d[k]);
                let dot=|&(j,k):&Edge|t(self.z[0],self.d[k],self.d[j]);
                let pulse=self.product31(q,self.z[0]);
                v.extend(e.iter().map(mix));v.extend(e.iter().map(dot));v.extend(pulse);
                v.extend(e.iter().map(dot));v.extend(e.iter().map(mix));v.extend(pulse);
                for (axis,i,j) in [(3,0,2),(7,3,3),(15,2,4),(31,3,5),(63,4,6)]{
                    step(v,i,j);self.direct31(v,axis,q);
                }
                step(v,5,6);v.extend(basis.into_iter().rev());
                v.push(t(self.a,self.b,self.z[1]));
                self.switch31(v,127,s[6],None);
            }
            fn even31(&self,v:&mut Vec<Rec>){
                // Alternating weights 2+4+32+64 sum to the ring length.
                let order=[1,0,2,3,5,4,6];
                let s=self.s;
                let swap=|v:&mut Vec<Rec>,j:usize,k:usize,q:u16|{
                    let (a,b)=(self.d[j],self.d[k]);
                    v.extend([c(a,b),t(q,b,a),c(a,b)]);
                };
                self.direct31(v,0,s[1]);
                let h=self.product31(s[0],s[1]);
                v.extend(h);self.direct31(v,2,s[1]);v.extend(h);
                for i in 2..=6 {
                    let axis=if i==5 {47}else{(1<<i)-1};
                    let q=s[order[i]];
                    self.switch31(v,axis,s[order[i-1]],Some(q));
                    if i==5 {continue;}
                    // Adjacent tests can share the same boundary swaps.
                    if i==2 {
                        swap(v,0,1,q);swap(v,2,101,q);swap(v,0,2,s[1]);
                        self.test(v,1,true);
                        swap(v,0,2,s[1]);swap(v,2,101,q);swap(v,0,1,q);
                        self.test(v,2,true);
                        continue;
                    }
                    let m=1<<(i-1);
                    let edges=self.edges(axis);
                    let bridge=|v:&mut Vec<Rec>|{
                        for &(j,k) in &edges {
                            if (j<m)!=(k<m){swap(v,j,k,q);}
                        }
                    };
                    bridge(v);
                    if i==6 {
                        for j in 0..16 {swap(v,j,j+32,s[5]);}
                        self.test(v,5,true);
                        for j in 0..16 {swap(v,j,j+32,s[5]);}
                    }
                    self.test(v,i,true);bridge(v);
                }
                self.switch31(v,127,s[6],None);
                for j in 0..31 {v.push(c(self.d[62-j],self.d[j]));}
            }
        }
        pub(super) fn run31(buf:&mut Vec<Rec>,pending:&mut Vec<Rec>,last:bool)->(u64,usize){
            if !pending.is_empty(){pending.append(buf);std::mem::swap(buf,pending);}
            let (mut i,mut saved,mut ops)=(0,0,0);
            while i+100<=buf.len(){
                let w=&buf[i..];
                // Mandatory CX at offsets 1..49 and CCX at 65..99.
                if w[49].kind!=8 {i+=49;continue;}
                if w[99].kind!=13 {i+=35;continue;}
                if w[24].kind!=8 {i+=24;continue;}
                if w[1].kind!=8 || w[65].kind!=13 {i+=1;continue;}
                if w.len()<197 {break;}
                // A preceding chunk boundary can leave the original
                // fourteen reflections intact. Verify either whole word.
                let (n,len,t,early)=if w[50].kind==8 && w[0].kind==6 && w[1]==w[196] {
                    (129,2091,374,false)
                }else if w[50].kind==8 && w[0].kind==8 && w[0]==w[196] {
                    (129,3633,1160,true)
                }else if w[50].kind==13 && w[0].kind==8 && w[0]==w[153] {
                    if w.len()<306 {break;}
                    if w[305].kind==8 {(102,2416,382,false)}else{(102,3166,882,true)}
                }else{i+=1;continue;};
                if w.len()<len {
                    if !last {break;}
                    i+=1;continue;
                }
                let hit=if early {
                    Ring::bind(w,n).filter(|r|w[..len]==r.word(false))
                }else{Ring::read31(&w[..len],n)};
                if let Some(r)=hit{
                    let mut v=Vec::with_capacity(2070);
                    if n==129 {r.odd31(&mut v);}else{r.even31(&mut v);}
                    let end=i+v.len();
                    buf[i..end].copy_from_slice(&v);buf.copy_within(i+len..,end);
                    buf.truncate(buf.len()-(len-v.len()));
                    i=end;saved+=t;ops+=len-v.len();
                }else{i+=1;}
            }
            if !last {
                while i<buf.len() && !matches!(buf[i].kind,6|8){i+=1;}
                pending.extend_from_slice(&buf[i..]);buf.truncate(i);
            }
            (saved,ops)
        }
        fn reflect(w:&[Rec],n:usize)->Option<(usize,Vec<Rec>,u64)>{
            if w.len()<(if n==102 {3166}else{3633}) {return None;}
            let ring=Ring::bind(w,n)?;
            let old=ring.word(false);
            if !w.starts_with(&old){return None;}
            let v=ring.word(true);
            let cost=|s:&[Rec]|s.iter().filter(|g|g.kind==13).count() as u64;
            let saved=cost(&old)-cost(&v);
            Some((old.len(),v,saved))
        }
        pub(super) fn run(buf:&mut Vec<Rec>,dst:&mut Vec<Rec>)->u64 {
            let (mut start,mut i,mut saved)=(0,0,0);
            dst.clear();
            while i+3166<=buf.len(){
                let w=&buf[i..];
                // All three templates begin with at least 50 CXs.
                if w[49].kind!=8 {i+=50;continue;}
                if w[24].kind!=8 {i+=25;continue;}
                let hit=if w[50].kind==13 && w[101]==w[306] {
                    reflect(w,102)
                } else if w[64].kind==13 && w[130]==w[389] {
                    reflect(w,129)
                } else if w[0].a==w[110].a && w[111].kind==13 && w[111].c==w[0].a {
                    red23::reverse24(w)
                } else {None};
                if let Some((n,v,t))=hit {
                    dst.extend_from_slice(&buf[start..i]);dst.extend(v);
                    start=i+n;i=start;saved+=t;
                } else {i+=1;}
            }
            if start!=0 {dst.extend_from_slice(&buf[start..]);std::mem::swap(buf,dst);}
            saved
        }
    }

    // Two overlapping dirty-prefix XOR translations commute. Visit the
    // four selector pairs around a rectangle instead of cleaning each
    // ladder separately. Only the product of the two changes survives.
    mod red25 {
        use super::{Rec,NONE};
        fn x(a:u16)->Rec {Rec::x(a,NONE)}
        fn c(a:u16,b:u16)->Rec {Rec::cx(a,b,NONE)}
        fn t(a:u16,b:u16,d:u16)->Rec {Rec::ccx(a,b,d)}

        // One rung per product of length 2 through bits.len().
        fn rungs(bits:&[u16],work:&[u16],last:u16)->Vec<Rec>{
            let mut out=Vec::with_capacity(bits.len()-1);
            let mut prev=bits[0];
            for (i,&b) in bits[1..].iter().enumerate(){
                let dst=if i+2==bits.len(){last}else{work[i]};
                out.push(t(prev,b,dst));
                prev=dst;
            }
            out
        }
        // Conjugating the first product by the rest adds a prefix to
        // each dirty bit. A linear tap also adds the length-eight term.
        fn shift(v:&mut Vec<Rec>,r:&[Rec],tap:bool){
            let extra=c(r[6].c,r.last().unwrap().c);
            if tap {v.push(extra);}
            v.extend(r[1..].iter().rev());
            v.extend_from_slice(r);
            if tap {v.push(extra);}
        }
        fn clean(v:&mut Vec<Rec>,r:&[Rec]){
            v.extend_from_slice(r);
            v.extend(r[..r.len()-1].iter().rev());
            v.extend_from_slice(&r[1..]);
            v.extend(r[1..r.len()-1].iter().rev());
        }
        fn match_word(w:&[Rec])->Option<(usize,Vec<Rec>,u64)> {
            // Some parents use a short borrowed ladder on y before
            // differencing. The opening still binds the same selectors.
            let borrowed=w[139].c==w[8].a || w[139].c==w[8].b;
            let skip=if borrowed {22}else{0};
            let fused=w[1203-skip].kind==8;
            let n=(if fused {2175}else{2165})-skip;
            if w.len()<n {return None;}
            let (a,b,j,k)=(w[3].a,w[0].a,w[3].b,w[0].b);
            let (z,h)=(w[7].c,w[if borrowed {139}else{145}].c);
            let l=w[8].a^w[8].b^h;
            let u:[u16;110]=std::array::from_fn(|i|w[29+i].a);
            let y:[u16;111]=std::array::from_fn(|i|match i {
                109=>w[874-skip].a,110=>w[876-skip].a,_=>w[657-skip+i].b,
            });
            let d:[u16;109]=std::array::from_fn(|i|w[766-skip+i+usize::from(i==108)].c);
            let mut used=[false;628];
            for q in u.iter().chain(&y).chain(&d).copied().chain([a,b,j,k,z,h,l]) {
                if q>=628 || used[q as usize] {return None;}
                used[q as usize]=true;
            }
            let (e,f)=(d[0],d[1]);
            let swaps=[c(b,k),t(k,z,b),c(b,k),c(a,j),t(j,z,a),c(a,j)];
            let m=t(h,l,e);
            let tri=[t(e,f,z),m,t(e,f,z)];
            let (p,q)=(t(a,b,f),t(j,k,f));
            let mut gate=Vec::with_capacity(28);
            for pair in [[p,q],[q,p]] {
                gate.extend(swaps);gate.extend(tri);gate.extend(pair);gate.extend(tri);
            }
            let mut opening=gate.clone();
            opening.insert(6,x(l));
            let mut masks:Vec<Rec>=u.iter().copied().map(x).collect();
            masks.extend((0..109).map(|i|c(u[(i+9)%110],y[i])));
            let short=rungs(&u[..8],&d,h);
            // The source borrows the low two work bits again at its top.
            let mut ws=d[2..108].to_vec();
            ws.extend([e,f]);
            let long=rungs(&u,&ws,h);
            let mut upper=Vec::new();
            upper.extend_from_slice(&long[106..]);
            upper.extend(long[106..108].iter().rev());
            upper.extend(long[..106].iter().rev());
            upper.extend_from_slice(&long[1..]);
            upper.extend(long[106..108].iter().rev());
            let mut left=Vec::new();
            if borrowed {
                shift(&mut left,&rungs(&u[..8],&y,h),false);
            }else{
                clean(&mut left,&short);
            }
            let mut right=Vec::new();
            shift(&mut right,&rungs(&u[..8],&[y[1],y[0],y[2],y[3],y[4],y[5]],h),false);
            let yr=rungs(&y,&d,l);
            let mut tail=Vec::new();
            clean(&mut tail,&yr);
            let mut old=Vec::with_capacity(n);
            old.extend(&opening);old.extend(&masks[..110]);
            old.extend(&left);old.extend(&upper);old.extend(&gate);
            old.extend(&upper);old.extend(&left);
            old.extend(&masks[110..]);
            old.extend(&tail[..108]);old.push(x(y[109]));old.push(tail[108]);old.push(x(y[110]));
            old.extend(&tail[109..tail.len()-1]);
            if fused {
                old.extend(swaps);old.push(x(l));
                old.extend([c(b,y[2]),t(y[2],e,f),c(b,y[2]),t(a,f,z),t(b,e,f),m,
                    t(b,e,f),t(a,f,z),c(k,b),t(b,e,f),c(k,b),t(j,f,z),t(k,e,f),m,
                    t(k,e,f),t(j,f,z),t(k,e,f)]);
                old.extend(swaps);old.extend(tri);old.extend([p,q]);old.extend(tri);old.extend([p,q]);
            }else{
                old.push(*tail.last().unwrap());old.extend(opening);
            }
            old.extend(&right);old.extend(&upper);old.extend(&gate);
            old.extend(&upper);old.extend(&right);old.extend(&tail);
            if old.len()!=n || !w.starts_with(&old){return None;}
            let mut v=Vec::with_capacity(1211);
            v.extend(masks);v.extend([x(y[109]),x(y[110])]);
            let ur=rungs(&u,&d,h);
            for _ in 0..2 {
                v.extend(&gate);shift(&mut v,&ur,true);
                v.extend(&gate);shift(&mut v,&yr,false);v.push(x(l));
            }
            let count=|s:&[Rec]|s.iter().filter(|g|g.kind==13).count() as u64;
            let saved=count(&old)-count(&v);
            Some((n,v,saved))
        }
        // The outer product is evaluated twice on identical bits.
        // Use commuting prefix translations instead of restoring the
        // whole ladder after each visit. Keep d[0] exact for the carry.
        fn borrowed(bits:&[u16],d:&[u16],flag:u16)->Vec<Rec>{
            let n=bits.len();
            let r=rungs(&bits[..n-2],&d[1..],d[n-3]);
            let top=t(bits[n-2],d[n-3],d[0]);
            let cap=[top,t(bits[n-1],d[0],flag),top];
            let mut v=Vec::with_capacity(2*n-1);
            v.extend(cap);v.extend(r[1..].iter().rev());v.extend(r);v.extend(cap);
            v
        }
        fn distinct(labels:impl Iterator<Item=u16>)->bool{
            let mut used=[false;628];
            for q in labels {
                if q>=628 || used[q as usize] {return false;}
                used[q as usize]=true;
            }
            true
        }
        fn splice(w:&[Rec],old:Vec<Rec>,masks:&[Rec],middle:&[Rec],end:&[Rec],arm:&[Rec])
            ->Option<(usize,Vec<Rec>,u64)> {
            if !w.starts_with(&old){return None;}
            let mut v=Vec::with_capacity(old.len());
            v.extend(masks);v.extend(arm);v.extend(middle);v.extend(end);v.extend(arm);
            // Every omitted record is a CCX.
            let saved=(old.len()-v.len()) as u64;
            Some((old.len(),v,saved))
        }
        fn one_carry(w:&[Rec])->Option<(usize,Vec<Rec>,u64)>{
            if w.len()<1639 || w[218]!=w[434] {return None;}
            let u:[u16;110]=std::array::from_fn(|i|w[987+i].a);
            let y:[u16;110]=std::array::from_fn(|i|w[987+i].b);
            let d:[u16;108]=std::array::from_fn(|i|w[2*i+2].c);
            let (h,z,a,b)=(w[218].c,w[543].c,w[654].a,w[654].b);
            if !distinct(u.iter().chain(&y).chain(&d).copied().chain([h,z,a,b])){return None;}
            let r=rungs(&u,&d,h);
            let mut full=Vec::new();clean(&mut full,&r);
            let mut old=Vec::with_capacity(1639);
            let mut masks=vec![x(u[0])];
            old.push(masks[0]);
            for i in 1..110 {
                let g=if i<108 {x(u[i])}else{c(u[i-1],u[i])};
                masks.push(g);old.extend([g,r[i-1]]);
            }
            old.extend(&full[109..]);
            let mut mid=vec![x(h),t(u[109],h,z),c(h,z)];
            let diff=|i:usize|c(u[i],u[i+1]);
            let carry=|i:usize|t(u[i],y[i],u[i+1]);
            mid.extend((0..109).rev().map(diff));
            mid.extend([t(a,b,u[0]),x(u[0])]);
            mid.extend((0..109).map(carry));
            mid.extend([t(y[109],h,d[0]),t(u[109],d[0],z),t(y[109],h,d[0])]);
            mid.extend((0..109).rev().map(carry));
            mid.push(t(a,b,u[0]));
            mid.extend((0..109).map(diff));
            mid.extend((0..110).map(|i|c(u[i],y[i])));
            old.extend(&mid);
            old.push(x(u[0]));
            for i in 1..110 {old.extend([x(u[i]),r[i-1]]);}
            old.extend(&full[109..]);
            splice(w,old,&masks,&mid,&u.map(x),&borrowed(&u,&d,h))
        }
        fn three_carries(w:&[Rec])->Option<(usize,Vec<Rec>,u64)>{
            if w.len()<3545 || w[216]!=w[436] {return None;}
            let u:[u16;110]=std::array::from_fn(|i|w[655-i].a);
            let y:[u16;110]=std::array::from_fn(|i|w[655-i].b);
            let d:[u16;109]=std::array::from_fn(|i|w[327+i].c);
            let (h,l,b)=(w[216].c,w[988].c,w[325].a);
            let a=w[765].a^w[765].b^b;
            let (j,k,m)=(w[2204].a,w[2204].b,w[2214].b);
            if !distinct(u.iter().chain(&y).chain(&d).copied().chain([h,l,a,b,j,k,m])){return None;}
            let mut bits=vec![b];bits.extend(y);
            let r=rungs(&bits,&d,h);
            let mut full=Vec::new();
            full.extend(&r[1..]);full.extend(r[1..109].iter().rev());
            full.extend(&r);full.extend(r[..109].iter().rev());
            let arm=borrowed(&bits,&d,h);
            let mut old=Vec::with_capacity(3545);
            let mut masks=Vec::with_capacity(110);
            for i in 1..109 {masks.push(x(y[i]));old.extend([x(y[i]),r[i]]);}
            old.extend(&full[108..217]);
            masks.extend([x(b),x(y[0])]);
            old.extend([x(b),x(y[0])]);old.extend(&full[217..]);
            let row=|first:bool|{
                let mix=|i:usize|c(u[i],y[i]);
                let diff=|i:usize|c(u[i],u[i+1]);
                let carry=|i:usize|t(u[i],y[i],u[i+1]);
                let mut v=Vec::with_capacity(774);
                v.extend((0..110).rev().map(mix));
                v.extend((0..109).rev().map(diff));v.push(t(a,b,u[0]));
                if first {v.push(x(u[0]));}
                for i in 0..109 {
                    if first {v.push(x(y[i]));}
                    v.push(carry(i));
                }
                if first {v.push(x(y[109]));}
                let g=t(y[109],h,d[0]);
                v.extend([x(h),g,t(u[109],d[0],l),g]);
                v.extend((0..109).rev().map(carry));
                v.push(t(a,b,u[0]));v.extend((0..109).map(diff));
                v.push(t(u[109],h,l));v.extend((0..110).rev().map(mix));
                v
            };
            let mut mid=row(true);
            let sweep=row(false);
            mid.extend(&arm);mid.extend(&sweep);
            for (i,q) in [k,m].into_iter().enumerate() {
                let f=t(q,d[0],h);let g=t(if i==0 {m}else{k},l,d[0]);
                mid.extend([c(j,q),f]);
                if i==1 {mid.push(x(k));}
                mid.extend([g,c(h,j),t(q,d[0],j),g,f,c(j,q),c(h,q),c(h,j)]);
            }
            mid.extend(&arm);mid.extend(sweep);
            old.extend(&mid);old.extend(full);
            splice(w,old,&masks,&mid,&[],&arm)
        }

        // Two dirty taps share the same cubic term. Copy only the
        // change in y, then inject the residual v*h on x.
        fn tap27(w:&[Rec])->Option<[Rec;6]>{
            let (d,y,h,x)=(w[1].c,w[0].c,w[3].c,w[4].c);
            let g=w[0].a^w[0].b^d;
            let u=w[3].a^w[3].b^g;
            let v=w[1].a^w[1].b^u;
            let labels=[d,y,h,x,g,u,v];
            if labels.iter().enumerate().any(|(i,q)|*q>=628 || labels[..i].contains(q)){return None;}
            let a=t(d,g,y);let b=t(u,v,d);let f=t(u,g,h);let r=t(v,h,x);
            if w[..6]!=[a,b,a,f,r,f]{return None;}
            Some([c(y,x),a,b,a,c(y,x),r])
        }
        // Match the entire word including the 21-gate payload. Two
        // outer prefix translations cancel. The ordinary sweeps share
        // a carry basis across the payload (independent of h and d0).
        fn fuse27(w:&[Rec])->Option<Vec<Rec>>{
            let u:[u16;110]=std::array::from_fn(|i|w[330-i].a);
            let y:[u16;110]=std::array::from_fn(|i|w[330-i].b);
            let d:[u16;109]=std::array::from_fn(|i|if i==0 {w[0].c}else{w[109+i].c});
            let (h,l,b)=(w[1].c,w[663].c,w[110].a^w[110].b^y[0]);
            let a=w[440].a^w[440].b^b;
            let (j,k,m)=(w[1879].a,w[1879].b,w[1889].b);
            word27(u,y,d,h,l,a,b,j,k,m,Some(w))
        }
        fn word27(u:[u16;110],y:[u16;110],d:[u16;109],h:u16,l:u16,
            a:u16,b:u16,j:u16,k:u16,m:u16,source:Option<&[Rec]>)->Option<Vec<Rec>>{
            if !distinct(u.iter().chain(&y).chain(&d).copied().chain([h,l,a,b,j,k,m])){return None;}
            let mut bits=vec![b];bits.extend(y);
            let arm=borrowed(&bits,&d,h);
            let row=|first:bool|{
                let mix=|i:usize|c(u[i],y[i]);
                let diff=|i:usize|c(u[i],u[i+1]);
                let carry=|i:usize|t(u[i],y[i],u[i+1]);
                let mut v=Vec::with_capacity(774);
                v.extend((0..110).rev().map(mix));
                v.extend((0..109).rev().map(diff));v.push(t(a,b,u[0]));
                if first {v.push(x(u[0]));}
                for i in 0..109 {
                    if first {v.push(x(y[i]));}
                    v.push(carry(i));
                }
                if first {v.push(x(y[109]));}
                let g=t(y[109],h,d[0]);
                v.extend([x(h),g,t(u[109],d[0],l),g]);
                v.extend((0..109).rev().map(carry));
                v.push(t(a,b,u[0]));v.extend((0..109).map(diff));
                v.push(t(u[109],h,l));v.extend((0..110).rev().map(mix));
                v
            };
            let mut mid=row(true);
            let sweep=row(false);
            mid.extend(&arm);mid.extend(&sweep);
            for (i,q) in [k,m].into_iter().enumerate() {
                let f=t(q,d[0],h);let g=t(if i==0 {m}else{k},l,d[0]);
                mid.extend([c(j,q),f]);
                if i==1 {mid.push(x(k));}
                mid.extend([g,c(h,j),t(q,d[0],j),g,f,c(j,q),c(h,q),c(h,j)]);
            }
            mid.extend(&arm);mid.extend(&sweep);
            if let Some(w)=source {
                if w[..221]!=arm || w[221..2784]!=mid || w[2784..3005]!=arm
                    || w[3005..3558]!=sweep[..553] {return None;}
            }
            let mut v=Vec::with_capacity(2458);
            v.extend_from_slice(&mid[..995]);
            v.extend([sweep[329],sweep[552]]);
            v.extend_from_slice(&sweep[..329]);
            v.extend_from_slice(&sweep[330..333]);
            v.extend_from_slice(&mid[1658..1679]);
            v.extend_from_slice(&sweep[329..]);
            v.extend(arm);v.extend_from_slice(&sweep[..553]);
            debug_assert_eq!(v.len(),2458);
            Some(v)
        }
        // R28 uses the same XOR translation for both predicates.
        fn shift28(xs:&[u16],work:&[u16],flag:u16)->Vec<Rec>{
            let r=rungs(xs,work,flag);
            let mut v=Vec::with_capacity(2*r.len()-1);
            v.extend(r[1..].iter().rev());v.extend(r);v
        }
        fn carry28(w:&[Rec])->Option<Vec<Rec>>{
            let u:[u16;110]=std::array::from_fn(|i|w[109-i].a);
            let y:[u16;110]=std::array::from_fn(|i|w[109-i].b);
            let d:[u16;109]=std::array::from_fn(|i|if i==0 {w[441].c}else{w[883+i].c});
            let (h,l,b)=(w[440].a,w[442].c,w[884].a^w[884].b^y[0]);
            let a=w[219].a^w[219].b^b;
            let (j,k,m)=(w[1329].a,w[1329].b,w[1339].b);
            let src=word27(u,y,d,h,l,a,b,j,k,m,None)?;
            if !w.starts_with(&src){return None;}
            // The payload becomes one controlled XOR in this basis.
            let basis=[x(k),x(j),t(j,k,m),t(j,m,k),x(j)];
            let tap=[t(l,d[0],j),t(h,k,d[0]),t(l,d[0],j)];
            let mut bits=vec![b];bits.extend(y);
            let mut p=shift28(&bits,&d,h);p.push(x(h));
            let forward=&src[997..1326];
            let mut q=vec![c(u[109],l)];
            q.extend(forward);q.push(t(u[109],y[109],l));q.extend(forward.iter().rev());
            let mut v=Vec::with_capacity(2004);
            v.extend(u.map(x));v.extend(basis);v.push(t(k,l,j));
            for _ in 0..2 {v.extend(tap);v.extend(&p);v.extend(tap);v.extend(&q);}
            v.extend(basis.iter().rev());v.push(x(k));v.extend(&src[..110]);
            Some(v)
        }

        // The two middle spellings restore all four borrowed wires.
        // Check the whole adder and both exchange layers, including
        // the polarity changes and the alternate low-degree tap.
        fn middle28(w:&[Rec],a:u16,b:u16,r:u16,work:&[u16],xs:&[u16])->Option<usize>{
            let (d,e,f,g)=(work[0],work[1],work[2],work[3]);
            let alt=w[37].kind==8;
            let n=if alt {269}else{268};
            let (h,l)=(w[31].c,w[n-1].a);
            let low=w[if alt {54}else{52}];
            let mut u:[u16;16]=std::array::from_fn(|i|w[15-i].a);
            u[0]=low.a^low.b^f;
            let y:[u16;16]=std::array::from_fn(|i|if i==0 {w[30].b}else{w[15-i].b});
            if !distinct(xs.iter().chain(work).chain(&u).chain(&y).copied().chain([h,l,r])){return None;}
            let mut z=Vec::with_capacity(n);
            let mix=|i:usize|c(u[i],y[i]);
            let diff=|i:usize|c(u[i],u[i+1]);
            let carry=|i:usize|t(u[i],y[i],u[i+1]);
            let fan=|i:usize|c(f,y[i]);
            let root=|q|[t(q,e,f),t(r,d,e),t(a,b,d),t(r,d,e),t(q,e,f)];
            z.extend((1..16).rev().map(mix));z.extend((0..16).rev().map(fan));
            z.push(t(u[15],f,h));z.extend(root(l));
            if alt {z.extend([c(u[15],d),t(d,f,h),c(u[15],d)]);}
            else {z.push(t(u[15],f,h));}
            z.extend((1..15).rev().map(diff));
            for i in 0..16 {
                if i==15 {z.push(x(u[i]));}
                z.push(t(u[i],f,y[i]));
                if i==0 {z.push(x(y[i]));}
                if i<15 {z.push(carry(i));}
            }
            if !alt {z.push(t(d,f,h));}
            z.extend([t(y[15],u[15],d),t(d,f,h)]);z.extend(root(l));
            z.extend((0..16).rev().map(fan));
            z.extend((0..16).rev().map(|i|t(u[i],f,y[i])));
            z.extend([c(h,l),t(d,f,h),t(y[15],u[15],d),t(d,f,h),c(h,l),t(u[15],g,l)]);
            z.extend(root(h));z.extend([t(y[15],f,g),t(u[15],g,l),t(y[15],f,g)]);
            z.extend((0..15).rev().map(carry));z.extend((1..15).map(diff));
            z.extend([x(u[15]),t(u[15],f,l)]);z.extend(root(h));z.push(t(u[15],f,l));
            z.extend((1..16).rev().map(mix));
            for row in 0..2 {
                let mut pairs=vec![(h,l)];
                if row==0 {pairs.clear();}
                for i in 0..8 {pairs.push((y[i],if i==0 && row==0 {h}else{y[16-row-i]}));}
                let parity=|&(p,q):&(u16,u16)|c(q,p);
                z.extend(pairs.iter().map(parity));
                for &(p,q) in &pairs {
                    if p==y[1] || (row==0 && p==y[0]) {z.push(x(p));}
                    z.push(t(p,d,q));
                }
                z.extend([t(r,e,d),t(a,b,e),t(r,e,d)]);
                for &(p,q) in &pairs {z.push(t(p,d,q));}
                if row==1 {pairs.rotate_left(1);}
                z.extend(pairs.iter().map(parity));
            }
            (z.len()==n && w.starts_with(&z)).then_some(n)
        }
        fn pair28(w:&[Rec],n:usize)->Option<(usize,Vec<Rec>,u64)>{
            // An arm has 5..7 outer controls, with the rest on the
            // shorter central ladder. Each arm adds the same product.
            let outer=n-6;
            let len=2*n+1;
            let (a,b)=(w[n].a,w[n].b);
            let mut xs=vec![a,b];
            let mut work=vec![w[n].c];
            let mut prev=w[n].c;
            for i in (2*outer-1..n).rev(){
                xs.push(w[i].a^w[i].b^prev);
                prev=w[i].c;work.push(prev);
            }
            let split=xs.len();
            for g in &w[..outer] {
                xs.push(g.a^g.b^prev);prev=g.c;
            }
            let r=prev;
            let mut dirty:Vec<_>=w[..outer-1].iter().map(|g|g.c).collect();
            dirty.extend(&work);
            let mut bits=vec![*work.last()?];bits.extend_from_slice(&xs[split..]);
            // The outer chain begins on the last work bit of the inner chain.
            let mut arm=rungs(&bits,&dirty,r);
            arm.extend_from_within(..outer-1);
            arm[outer..].reverse();
            let inner=shift28(&xs[..split],&work,*work.last()?);
            let mut word=arm.clone();word.extend(inner);word.extend(arm);
            if !w.starts_with(&word){return None;}
            let mid=middle28(&w[len..],a,b,r,&dirty,&xs)?;
            let at=len+mid;
            let k=w[at..].iter().take(outer).take_while(|g|g.kind==6).count();
            if !matches!((outer,k),(5,2..=5)|(6,6)|(7,7)){return None;}
            for i in 0..k {if w[at+i]!=x(xs[split+i]) {return None;}}
            if !w[at+k..].starts_with(&word){return None;}
            // All changed controls agree on either enabled branch.
            // Keep the equalities fixed and toggle only the last bit.
            let pivot=xs[split];
            let mut masks=Vec::new();
            for &q in &xs[split+1..split+k] {masks.push(c(pivot,q));}
            for &q in &xs[split+1..split+k] {masks.push(x(q));}
            xs[split..].rotate_left(1);
            let p=shift28(&xs,&dirty,r);
            let mut v=masks.clone();v.extend(&p);v.extend(&w[len..at]);
            v.push(x(pivot));v.extend(&p);v.extend(masks.iter().rev());
            Some((at+k+len,v,(2*len-30) as u64))
        }
        // R29. A dot product before and after a prefix translation
        // contributes a nested polynomial. Evaluate it in the data
        // register and restore all coefficients. The two skipped work
        // translations cancel across a checked carry row.
        struct Lookup29 {
            u:[u16;127], work:[u16;126], y:[u16;127],
            flag:u16, side:u16, wide:bool,
        }
        impl Lookup29 {
            fn parse(w:&[Rec])->Option<Self>{
                if w.len()<626 {return None;}
                let wide=w[372].kind==8;
                let n=if wide {628}else{626};
                if w.len()<n {return None;}
                let (root,low)=(w[372+usize::from(wide)],w[n-1]);
                let work:[u16;126]=std::array::from_fn(|j|if j==0 {w[371].a}else{w[n-253+j].c});
                let mut u=[0;127];
                u[0]=if low.a==root.a || low.b==root.a {root.a}else{root.b};
                u[1]=root.a^root.b^u[0];
                for j in 2..127 {
                    let g=w[n-254+j];
                    u[j]=g.a^g.b^work[j-2];
                }
                let y=std::array::from_fn(|j|if j==0 {low.a^low.b^u[0]}else{
                    let g=w[n-128+j];g.a^g.b^work[j-1]
                });
                let (flag,side)=(low.c,w[371].b);
                if !distinct(u.iter().chain(&work).chain(&y).copied().chain([flag,side])){return None;}
                let mut src=Vec::with_capacity(n);
                let dot=|j:usize|t(work[j-1],y[j],flag);
                for j in 1..127 {
                    if j==8 || j==125 {src.push(x(y[j]));}
                    src.push(dot(j));
                }
                let rung=|j:usize|t(u[j],work[j-2],work[j-1]);
                for j in (2..127).rev(){
                    if j>=9 {src.push(x(u[j]));}
                    src.push(rung(j));
                }
                let a=c(work[0],side);
                if wide {
                    let b=c(side,work[0]);
                    src.extend([a,b,t(u[0],u[1],side),b,a]);
                }else{
                    src.extend([a,t(u[0],u[1],work[0]),a]);
                }
                src.extend((2..127).map(rung));
                src.extend((1..127).map(dot));
                src.push(t(u[0],y[0],flag));
                if !w.starts_with(&src){return None;}
                Some(Self{u,work,y,flag,side,wide})
            }
            fn emit(&self,dst:&mut Vec<Rec>){
                let (u,y)=(&self.u,&self.y);
                dst.extend([x(y[8]),x(y[125])]);
                dst.extend((9..127).rev().map(|j|x(u[j])));
                let step=|j:usize|t(u[j],y[j],y[j-1]);
                dst.extend((1..127).rev().map(step));
                dst.push(t(u[0],y[0],self.flag));
                dst.extend((1..127).map(step));
                if !self.wide {dst.push(t(u[0],u[1],self.side));}
            }
            fn bridge(&self,w:&[Rec])->bool{
                // The middle never observes any missing translation.
                // Outside the ripple only X can write selector bits.
                // At some upstream block boundaries a carry rung
                // is split. Normalize only for checking. The actual
                // records stay byte-identical in the emitted middle.
                let mut normalized;
                let w=if matches!(w.len(),1348|1349) {
                    let Some(i)=(383..635).step_by(2).find(|&i|w[i].kind==8) else{return false;};
                    let g=w[i+3];
                    let prev=self.u[(i-383)/2];
                    let mask=c(g.a^g.b^prev,g.c);
                    if w[i]!=mask || w[i+2]!=mask {return false;}
                    normalized=w.to_vec();
                    normalized[i]=g;
                    normalized.drain(i+2..i+4);
                    &normalized[..]
                }else{w};
                let u=&self.u;
                let mut dirty=[false;628];
                let mut sel=[false;628];
                let mut flipped=[false;628];
                for &q in &self.work {dirty[q as usize]=true;}
                for &q in u {sel[q as usize]=true;}
                let safe=|q:u16|q<628 && !dirty[q as usize];
                for (i,&g) in w.iter().enumerate(){
                    if g.cond!=NONE || !safe(g.a){return false;}
                    let target=match g.kind {
                        6 if g==x(g.a)=>g.a,
                        8 if safe(g.b) && g.a!=g.b && g==c(g.a,g.b)=>g.b,
                        13 if safe(g.b) && safe(g.c) && g.a<g.b && g.a!=g.c && g.b!=g.c=>g.c,
                        _=>return false,
                    } as usize;
                    if !(255..891).contains(&i) && sel[target] {
                        if g.kind!=6 {return false;}
                        flipped[target]^=true;
                    }
                }
                if u.iter().enumerate().any(|(j,&q)|flipped[q as usize]!=(j<9)){return false;}
                let v:[u16;127]=std::array::from_fn(|j|w[383+2*j].c);
                let (f,z)=(w[383].a^w[383].b^u[0],w[637].c);
                if !distinct(u.iter().chain(&v).copied().chain([f,z])){return false;}
                for j in 1..126 {
                    let g=c(u[j],u[j+1]);
                    if w[380-j]!=g || w[765+j]!=g {return false;}
                }
                if w[380..383]!=[x(u[0]),x(u[1]),x(v[0])]{return false;}
                for j in 0..127 {
                    if w[383+2*j]!=t(u[j],f,v[j]) {return false;}
                    if j<126 {
                        // The return uses the same factors. The peak
                        // changes neither input of any returning gate.
                        let g=t(u[j],v[j],u[j+1]);
                        if w[384+2*j]!=g || w[765-j]!=g {return false;}
                    }
                }
                let a=t(v[126],z,f);let b=t(u[126],f,z);
                w[636..640]==[a,b,a,b]
            }
        }
        fn double29(w:&[Rec])->Option<(usize,Vec<Rec>,u64)>{
            let first=Lookup29::parse(w)?;
            let p=if first.wide {628}else{626};
            // Standard short and long roots, the split carry,
            // and the two longer exchange sequences.
            for (span,wide) in [(1346,true),(1347,false),(1348,true),(1349,false),
                                (1354,false),(1359,false)] {
                let q=p+span;
                if w[q].kind!=13 || w[q+7].kind!=6 {continue;}
                let Some(second)=Lookup29::parse(&w[q..]) else {continue;};
                if second.wide!=wide || first.u!=second.u || first.work!=second.work ||
                    !first.bridge(&w[p..q]) {continue;}
                let mut out=Vec::with_capacity(2107);
                first.emit(&mut out);
                out.extend_from_slice(&w[p..q]);
                second.emit(&mut out);
                return Some((q+if wide {628}else{626},out,500+first.wide as u64+wide as u64));
            }
            None
        }
        // Match the exact six input stages modulo injective wire renaming.
        fn rotate30(w:&[Rec])->Option<Vec<Rec>>{
            let u=[w[5].a,w[5].b,w[8].a^w[8].b^w[0].a,w[0].a,w[16].a,
                   w[38].a,w[64].a,w[94].a,w[128].a];
            let y=[w[2].b,w[1].a,w[17].a,w[39].a,w[65].a,w[95].a,w[129].a];
            let d=[w[5].c,w[8].c,w[14].c,w[23].a,w[45].a,w[71].a,w[101].a];
            if !distinct(u.into_iter().chain(y).chain(d)){return None;}
            let mut src=[
                x(u[3]),x(y[1]),c(y[1],y[0]),c(y[0],y[1]),
                t(y[1],d[0],y[0]),t(u[0],u[1],d[0]),t(y[1],d[0],y[0]),t(y[0],d[1],y[1]),
                t(u[2],u[3],d[1]),t(y[0],d[1],y[1]),t(y[1],d[0],y[0]),t(u[0],u[1],d[0]),
                t(y[1],d[0],y[0]),t(y[0],d[2],y[1]),t(u[2],u[3],d[2]),t(y[0],d[2],y[1]),
                x(u[4]),x(y[2]),c(y[2],y[1]),c(y[1],y[2]),
                t(y[0],y[2],y[1]),t(u[0],u[1],y[0]),t(y[0],y[2],y[1]),c(d[3],d[0]),
                t(y[1],d[0],y[2]),t(u[4],d[1],d[0]),t(u[2],u[3],d[1]),t(u[4],d[1],d[0]),
                t(y[1],d[0],y[2]),t(y[0],y[2],y[1]),t(u[0],u[1],y[0]),t(y[0],y[2],y[1]),
                t(y[1],d[3],y[2]),t(u[4],d[1],d[3]),t(u[2],u[3],d[1]),t(u[4],d[1],d[3]),
                t(y[1],d[3],y[2]),c(d[3],d[0]),x(u[5]),x(y[3]),
                c(y[3],y[2]),c(y[2],y[3]),t(y[1],y[3],y[2]),t(u[0],u[1],y[1]),
                t(y[1],y[3],y[2]),c(d[4],d[0]),t(y[2],d[0],y[3]),t(u[5],d[3],d[0]),
                t(u[4],d[1],d[3]),t(u[2],u[3],d[1]),t(u[4],d[1],d[3]),t(u[5],d[3],d[0]),
                t(y[2],d[0],y[3]),t(y[1],y[3],y[2]),t(u[0],u[1],y[1]),t(y[1],y[3],y[2]),
                t(y[2],d[4],y[3]),t(u[5],d[3],d[4]),t(u[4],d[1],d[3]),t(u[2],u[3],d[1]),
                t(u[4],d[1],d[3]),t(u[5],d[3],d[4]),t(y[2],d[4],y[3]),c(d[4],d[0]),
                x(u[6]),x(y[4]),c(y[4],y[3]),c(y[3],y[4]),
                t(y[2],y[4],y[3]),t(u[0],u[1],y[2]),t(y[2],y[4],y[3]),c(d[5],d[0]),
                t(y[3],d[0],y[4]),t(u[6],d[4],d[0]),t(u[5],d[3],d[4]),t(u[4],d[1],d[3]),
                t(u[2],u[3],d[1]),t(u[4],d[1],d[3]),t(u[5],d[3],d[4]),t(u[6],d[4],d[0]),
                t(y[3],d[0],y[4]),t(y[2],y[4],y[3]),t(u[0],u[1],y[2]),t(y[2],y[4],y[3]),
                t(y[3],d[5],y[4]),t(u[6],d[4],d[5]),t(u[5],d[3],d[4]),t(u[4],d[1],d[3]),
                t(u[2],u[3],d[1]),t(u[4],d[1],d[3]),t(u[5],d[3],d[4]),t(u[6],d[4],d[5]),
                t(y[3],d[5],y[4]),c(d[5],d[0]),x(u[7]),x(y[5]),
                c(y[5],y[4]),c(y[4],y[5]),t(y[3],y[5],y[4]),t(u[0],u[1],y[3]),
                t(y[3],y[5],y[4]),c(d[6],d[0]),t(y[4],d[0],y[5]),t(u[7],d[5],d[0]),
                t(u[6],d[4],d[5]),t(u[5],d[3],d[4]),t(u[4],d[1],d[3]),t(u[2],u[3],d[1]),
                t(u[4],d[1],d[3]),t(u[5],d[3],d[4]),t(u[6],d[4],d[5]),t(u[7],d[5],d[0]),
                t(y[4],d[0],y[5]),t(y[3],y[5],y[4]),t(u[0],u[1],y[3]),t(y[3],y[5],y[4]),
                t(y[4],d[6],y[5]),t(u[7],d[5],d[6]),t(u[6],d[4],d[5]),t(u[5],d[3],d[4]),
                t(u[4],d[1],d[3]),t(u[2],u[3],d[1]),t(u[4],d[1],d[3]),t(u[5],d[3],d[4]),
                t(u[6],d[4],d[5]),t(u[7],d[5],d[6]),t(y[4],d[6],y[5]),c(d[6],d[0]),
                x(u[8]),x(y[6]),c(y[6],y[5]),c(y[5],y[6]),
                t(y[6],y[4],y[5]),t(u[0],u[1],y[4]),t(y[6],y[4],y[5]),t(u[8],d[6],d[0]),
                t(y[5],d[0],y[6]),t(u[8],d[6],d[0]),t(u[7],d[5],d[6]),t(u[6],d[4],d[5]),
                t(u[5],d[3],d[4]),t(u[4],d[1],d[3]),t(u[2],u[3],d[1]),t(u[4],d[1],d[3]),
                t(u[5],d[3],d[4]),t(u[6],d[4],d[5]),t(u[7],d[5],d[6]),t(u[8],d[6],d[0]),
                t(y[5],d[0],y[6]),t(u[8],d[6],d[0]),t(y[6],y[4],y[5]),t(u[0],u[1],y[4]),
                t(y[6],y[4],y[5]),t(u[4],d[2],d[0]),t(u[5],d[0],d[1]),t(u[6],d[1],d[3]),
                t(u[7],d[3],d[4]),t(u[8],d[4],d[5]),t(y[5],d[5],y[6]),t(u[8],d[4],d[5]),
                t(u[7],d[3],d[4]),t(u[6],d[1],d[3]),t(u[5],d[0],d[1]),t(u[4],d[2],d[0]),
                t(u[2],u[3],d[2]),t(u[4],d[2],d[0]),t(u[5],d[0],d[1]),t(u[6],d[1],d[3]),
                t(u[7],d[3],d[4]),t(u[8],d[4],d[5]),t(y[5],d[5],y[6]),t(u[8],d[4],d[5]),
                t(u[7],d[3],d[4]),t(u[6],d[1],d[3]),t(u[5],d[0],d[1]),t(u[4],d[2],d[0]),
            ];
            if w[21].c==d[2] {
                for j in [20,29] {
                    let g=t(d[2],y[2],y[1]);
                    src[j..j+3].copy_from_slice(&[g,t(u[0],u[1],d[2]),g]);
                }
            }
            if !w.starts_with(&src){return None;}
            Some(shear30(u,y,d))
        }
        // Without the table pass the same action borrows one fewer
        // dirty wire. The third pair can borrow two earlier outputs.
        fn long30(w:&[Rec])->Option<Vec<Rec>>{
            let u=[w[5].a,w[5].b,w[8].a^w[8].b^w[0].a,w[0].a,w[17].a,
                   w[41].a,w[69].a,w[101].a,w[137].a];
            let y=[w[2].b,w[1].a,w[18].a,w[42].a,w[70].a,w[102].a,w[138].a];
            let d=[w[5].c,w[8].c,w[37].c,w[63].c,w[93].c,w[127].c,y[1]];
            if !distinct(u.into_iter().chain(y).chain(d[..6].iter().copied())){return None;}
            let src=[
                x(u[3]),x(y[1]),c(y[1],y[0]),c(y[0],y[1]),
                t(y[1],d[0],y[0]),t(u[0],u[1],d[0]),t(y[1],d[0],y[0]),t(y[0],d[1],y[1]),
                t(u[2],u[3],d[1]),t(y[0],d[1],y[1]),t(y[1],d[0],y[0]),t(u[0],u[1],d[0]),
                t(y[1],d[0],y[0]),t(u[2],u[3],d[0]),t(y[0],d[0],y[1]),t(u[2],u[3],d[0]),
                t(y[0],d[0],y[1]),x(u[4]),x(y[2]),c(y[2],y[1]),
                c(y[1],y[2]),t(u[0],u[1],d[0]),t(y[2],d[0],y[1]),t(u[0],u[1],d[0]),
                t(y[2],d[0],y[1]),t(u[4],d[1],d[0]),t(y[1],d[0],y[2]),t(u[4],d[1],d[0]),
                t(u[2],u[3],d[1]),t(u[4],d[1],d[0]),t(y[1],d[0],y[2]),t(u[4],d[1],d[0]),
                t(u[0],u[1],d[0]),t(y[2],d[0],y[1]),t(u[0],u[1],d[0]),t(y[2],d[0],y[1]),
                t(y[1],d[2],y[2]),t(u[4],d[1],d[2]),t(u[2],u[3],d[1]),t(u[4],d[1],d[2]),
                t(y[1],d[2],y[2]),x(u[5]),x(y[3]),c(y[3],y[2]),
                c(y[2],y[3]),t(u[0],u[1],d[0]),t(y[3],d[0],y[2]),t(u[0],u[1],d[0]),
                t(y[3],d[0],y[2]),t(u[5],d[2],d[0]),t(y[2],d[0],y[3]),t(u[5],d[2],d[0]),
                t(u[4],d[1],d[2]),t(u[2],u[3],d[1]),t(u[4],d[1],d[2]),t(u[5],d[2],d[0]),
                t(y[2],d[0],y[3]),t(u[5],d[2],d[0]),t(u[0],u[1],d[0]),t(y[3],d[0],y[2]),
                t(u[0],u[1],d[0]),t(y[3],d[0],y[2]),t(y[2],d[3],y[3]),t(u[5],d[2],d[3]),
                t(u[4],d[1],d[2]),t(u[2],u[3],d[1]),t(u[4],d[1],d[2]),t(u[5],d[2],d[3]),
                t(y[2],d[3],y[3]),x(u[6]),x(y[4]),c(y[4],y[3]),
                c(y[3],y[4]),t(u[0],u[1],d[0]),t(y[4],d[0],y[3]),t(u[0],u[1],d[0]),
                t(y[4],d[0],y[3]),t(u[6],d[3],d[0]),t(y[3],d[0],y[4]),t(u[6],d[3],d[0]),
                t(u[5],d[2],d[3]),t(u[4],d[1],d[2]),t(u[2],u[3],d[1]),t(u[4],d[1],d[2]),
                t(u[5],d[2],d[3]),t(u[6],d[3],d[0]),t(y[3],d[0],y[4]),t(u[6],d[3],d[0]),
                t(u[0],u[1],d[0]),t(y[4],d[0],y[3]),t(u[0],u[1],d[0]),t(y[4],d[0],y[3]),
                t(y[3],d[4],y[4]),t(u[6],d[3],d[4]),t(u[5],d[2],d[3]),t(u[4],d[1],d[2]),
                t(u[2],u[3],d[1]),t(u[4],d[1],d[2]),t(u[5],d[2],d[3]),t(u[6],d[3],d[4]),
                t(y[3],d[4],y[4]),x(u[7]),x(y[5]),c(y[5],y[4]),
                c(y[4],y[5]),t(u[0],u[1],d[0]),t(y[5],d[0],y[4]),t(u[0],u[1],d[0]),
                t(y[5],d[0],y[4]),t(u[7],d[4],d[0]),t(y[4],d[0],y[5]),t(u[7],d[4],d[0]),
                t(u[6],d[3],d[4]),t(u[5],d[2],d[3]),t(u[4],d[1],d[2]),t(u[2],u[3],d[1]),
                t(u[4],d[1],d[2]),t(u[5],d[2],d[3]),t(u[6],d[3],d[4]),t(u[7],d[4],d[0]),
                t(y[4],d[0],y[5]),t(u[7],d[4],d[0]),t(u[0],u[1],d[0]),t(y[5],d[0],y[4]),
                t(u[0],u[1],d[0]),t(y[5],d[0],y[4]),t(y[4],d[5],y[5]),t(u[7],d[4],d[5]),
                t(u[6],d[3],d[4]),t(u[5],d[2],d[3]),t(u[4],d[1],d[2]),t(u[2],u[3],d[1]),
                t(u[4],d[1],d[2]),t(u[5],d[2],d[3]),t(u[6],d[3],d[4]),t(u[7],d[4],d[5]),
                t(y[4],d[5],y[5]),x(u[8]),x(y[6]),c(y[6],y[5]),
                c(y[5],y[6]),t(u[0],u[1],d[0]),t(y[6],d[0],y[5]),t(u[0],u[1],d[0]),
                t(y[6],d[0],y[5]),t(u[8],d[5],d[0]),t(y[5],d[0],y[6]),t(u[8],d[5],d[0]),
                t(u[7],d[4],d[5]),t(u[6],d[3],d[4]),t(u[5],d[2],d[3]),t(u[4],d[1],d[2]),
                t(u[2],u[3],d[1]),t(u[4],d[1],d[2]),t(u[5],d[2],d[3]),t(u[6],d[3],d[4]),
                t(u[7],d[4],d[5]),t(u[8],d[5],d[0]),t(y[5],d[0],y[6]),t(u[8],d[5],d[0]),
                t(u[0],u[1],d[0]),t(y[6],d[0],y[5]),t(u[0],u[1],d[0]),t(y[6],d[0],y[5]),
                t(u[2],u[3],d[0]),t(u[4],d[0],d[1]),t(u[5],d[1],d[2]),t(u[6],d[2],d[3]),
                t(u[7],d[3],d[4]),t(u[8],d[4],d[5]),t(y[5],d[5],y[6]),t(u[8],d[4],d[5]),
                t(u[7],d[3],d[4]),t(u[6],d[2],d[3]),t(u[5],d[1],d[2]),t(u[4],d[0],d[1]),
                t(u[2],u[3],d[0]),t(u[4],d[0],d[1]),t(u[5],d[1],d[2]),t(u[6],d[2],d[3]),
                t(u[7],d[3],d[4]),t(u[8],d[4],d[5]),t(y[5],d[5],y[6]),t(u[8],d[4],d[5]),
                t(u[7],d[3],d[4]),t(u[6],d[2],d[3]),t(u[5],d[1],d[2]),t(u[4],d[0],d[1]),
            ];
            if !w.starts_with(&src){return None;}
            Some(shear30(u,y,d))
        }
        fn shear30(u:[u16;9],y:[u16;7],d:[u16;7])->Vec<Rec>{
            let mut v=Vec::with_capacity(120);
            v.extend(u[3..].iter().chain(&y[1..]).copied().map(x));
            // Read two nested complemented prefixes together. Each
            // shear is applied on both sides of the same translation.
            let ds=[d[0],d[1],d[2],d[3],d[4],d[5],d[6],y[0]];
            for i in [3,5,7] {
                let (p,q,h)=(y[i-3],y[i-2],y[i-1]);
                let (s,r)=(ds[i-1],ds[i]);
                let mut f=shift28(&u[..i+2],&ds,r);
                f.extend([x(s),x(r)]);
                let a=[t(q,s,p),t(q,r,h)];
                let b=[t(p,s,q),t(h,r,q)];
                v.extend(a);v.extend(&f);v.extend(a);v.push(c(q,h));
                v.extend(b);v.extend(f);v.extend(b);v.push(c(q,h));
            }
            v
        }

        // Dirty multi-control XOR. Difference the unseeded and seeded ladders.
        fn mc30(v:&mut Vec<Rec>,bits:&[u16],d:&[u16],r:u16){
            let g=rungs(bits,d,r);
            for start in [1,0]{
                v.extend(&g[start..]);
                v.extend(g[start..g.len()-1].iter().rev());
            }
        }
        fn select30(w:&[Rec])->Option<(usize,Vec<Rec>,u64)>{
            let (a,b,r)=(w[19].a,w[19].b,w[12].c);
            let p=w[0].a;
            let q=[p,w[0].b,w[1].b,w[2].b,w[3].b,w[4].b,w[5].b];
            let xs=[a,b,p,q[1],q[2],q[3],q[4],q[5],q[6]];
            let mut d:[u16;7]=std::array::from_fn(|j|w[19+j].c);
            if !distinct(xs.into_iter().chain(d).chain([r])){return None;}
            d[4..].sort_unstable();
            let short=shift28(&[q[1],q[2],q[3],q[4],q[5],q[6],p],&d,r);
            let mut v=Vec::with_capacity(18013);
            let mut i=0;
            for j in 0..32usize {
                let k=if j==0 {6}else{1+j.trailing_zeros() as usize};
                let mut mask=Vec::with_capacity(2*k);
                mask.extend(q[1..=k].iter().map(|&s|c(p,s)));
                mask.extend(q[1..=k].iter().map(|&s|x(s)));
                if !w[i..].starts_with(&mask){return None;}
                v.extend(&mask);i+=mask.len();
                // Each pair may permute the six selector factors and
                // the three high scratch wires. Check both sets.
                let arm=w.get(i..i+15)?;
                let mut work:[u16;7]=std::array::from_fn(|h|arm[7+h].c);
                let mut bits=xs;
                for h in 0..7 {bits[h+2]=arm[8+h].a^arm[8+h].b^work[h];}
                if bits[8]!=p || !distinct(bits.into_iter()) ||
                    !bits[2..8].iter().all(|s|q[1..].contains(s)){return None;}
                let old=shift28(&bits,&work,r);
                work[4..].sort_unstable();
                if work!=d || arm!=old {return None;}
                for side in 0..2 {
                    if !w[i..].starts_with(&old){return None;}
                    v.extend(&short);i+=15;
                    if side==1 {
                        for &g in mask.iter().rev(){
                            if w.get(i)!=Some(&g){return None;}
                            v.push(g);i+=1;
                        }
                        if j==31 {break;}
                    }
                    // The bridge commutes with scratch translations
                    // and, on a*b=0, with a toggle of the flag itself.
                    let n=middle28(w.get(i..i+269)?,a,b,r,&d,&xs)?;
                    v.extend(&w[i..i+n]);i+=n;
                    if w.get(i)!=Some(&x(p)){return None;}
                    v.push(x(p));i+=1;
                }
            }
            // In the final mask basis, restore the disabled branch by
            // (1+ab) * (q6 + (1+p)q1 q2 q3 q4 q5).
            v.push(c(q[6],r));
            mc30(&mut v,&[a,b,q[6]],&d,r);
            v.push(x(p));
            mc30(&mut v,&q[..6],&d,r);
            mc30(&mut v,&xs[..8],&d,r);
            v.push(x(p));
            Some((i,v,212))
        }
        // The R30 batch has 64 selectors and 63 intervening arithmetic
        // blocks. With both controls on, their exchanges can read r
        // directly. With either off, undo one shift of the whole ring.
        fn sweep32(w:&[Rec])->Option<(usize,Vec<Rec>)>{
            let (a,b,r)=(w[57].a,w[57].b,w[12].c);
            let p=w[0].a;
            let q=[p,w[0].b,w[1].b,w[2].b,w[3].b,w[4].b,w[5].b];
            let xs=[a,b,p,q[1],q[2],q[3],q[4],q[5],q[6]];
            let mut d=[w[17].c,w[18].c,w[19].c,w[20].c,w[21].c,0];
            if !distinct(xs.into_iter().chain(d[..5].iter().copied()).chain([r])){return None;}
            let factors=[q[1],q[2],q[3],q[4],q[5],q[6],p];
            let short=shift28(&factors,&d,r);
            let mut arms=[0;64];
            let mut bridges=[(0,0);63];
            let mut ring=[0;80];
            let mut u=[0;16];
            let mut i=0;
            for j in 0..32usize {
                let k=if j==0 {6}else{1+j.trailing_zeros() as usize};
                let mut mask=Vec::with_capacity(2*k);
                mask.extend(q[1..=k].iter().map(|&s|c(p,s)));
                mask.extend(q[1..=k].iter().map(|&s|x(s)));
                if !w[i..].starts_with(&mask){return None;}
                i+=mask.len();
                for side in 0..2 {
                    let h=2*j+side;
                    arms[h]=i;
                    if !w[i..].starts_with(&short){return None;}
                    i+=11;
                    if side==1 {
                        for &g in mask.iter().rev(){
                            if w.get(i)!=Some(&g){return None;}
                            i+=1;
                        }
                        if h==63 {break;}
                    }
                    let m=w.get(i..i+269)?;
                    let n=middle28(m,a,b,r,&d[..5],&xs)?;
                    let low=m[if n==269 {54}else{52}];
                    let u0=low.a^low.b^d[2];
                    if h==0 {
                        u[0]=u0;ring[0]=m[30].b;ring[16]=m[31].c;
                        for t in 1..16 {u[t]=m[15-t].a;ring[t]=m[15-t].b;}
                    }else if m[..32]!=w[23..55] || u0!=u[0] {return None;}
                    ring[17+h]=m[n-1].a;
                    bridges[h]=(i,n);
                    i+=n;
                    if w.get(i)!=Some(&x(p)){return None;}
                    i+=1;
                }
            }
            let tail=w.get(i..i+47)?;
            d[5]=tail[26].c;
            if !distinct(xs.into_iter().chain(d).chain(u).chain(ring).chain([r])){return None;}
            let mut fix=vec![c(q[6],r)];
            mc30(&mut fix,&[a,b,q[6]],&d,r);
            fix.push(x(p));mc30(&mut fix,&q[..6],&d,r);
            mc30(&mut fix,&xs[..8],&d,r);fix.push(x(p));
            if tail!=fix {return None;}

            // The two longer arms agree below the final pivot rung.
            // Borrow the second incoming bit only over even-numbered
            // bridges. Each odd bridge sees it fully restored.
            let mut work=d.to_vec();work.push(ring[18]);
            let mut bits=vec![a,b];bits.extend(factors);
            let arm=shift28(&bits,&work,r);
            let mut v=Vec::with_capacity(i+47-888);
            let mut cursor=0;
            for h in 0..64 {
                v.extend(&w[cursor..arms[h]]);v.extend(&arm);
                cursor=arms[h]+11;
                if h==63 {break;}
                let (start,n)=bridges[h];
                let mut j=start+n-77;
                v.extend(&w[cursor..j]);
                // Keep the parity basis changes and the polarity
                // corrections. One product per transposition suffices.
                for size in [8,9] {
                    v.extend(&w[j..j+size]);j+=size;
                    for _ in 0..size {
                        if w[j].kind==6 {v.push(w[j]);j+=1;}
                        let g=w[j];j+=1;
                        v.push(t(g.a^g.b^d[0],r,g.c));
                    }
                    j+=size+3;
                    v.extend(&w[j..j+size]);j+=size;
                }
                cursor=j;
            }
            v.extend(&w[cursor..i]);
            // A disabled step with r=1 is a left shift conjugated
            // by X on positions 1..14. The 63 steps shift the whole
            // ring left by 63. Reflections at 0 and 63 shift it back.
            let mask=||ring[1..15].iter().copied().map(x);
            v.extend(mask());
            let root=[c(r,d[0]),t(r,d[1],d[0]),t(a,b,d[1]),t(r,d[1],d[0])];
            for axis in [0,63] {
                let pairs=|| (0..80).filter_map(|j|{
                    let k=(80+axis-j)%80;
                    (j<k).then_some((ring[j],ring[k]))
                });
                let mix=||pairs().map(|(j,k)|c(j,k));
                let dot=||pairs().map(|(j,k)|t(d[0],k,j));
                v.extend(mix());v.extend(dot());v.extend(root);
                v.extend(dot());v.extend(mix());
            }
            v.extend(mask());
            Some((i+47,v))
        }
        // Keep a carry basis across the payload. The tap on the
        // raw basis moves before the first carry excursion.
        #[cold]
        fn fold33(w:&[Rec])->Option<(usize,Vec<Rec>,usize)>{
            let (n,nx,np,nd,nm,len)=if w[106].kind==6 {(106,3,11,10,30,703)}else{(107,2,7,4,26,690)};
            let w=w.get(..len)?;
            if w[n].kind!=6 || w[2*n+nx+np-1]!=w[0] {return None;}
            let a=&w[..n];
            if a.windows(2).any(|g|g[0].c!=g[1].a && g[0].c!=g[1].b){return None;}
            let rest=&w[n..];
            let (flips,rest)=rest.split_at(nx);
            let (p,rest)=rest.split_at(np);
            let (q,rest)=rest.split_at(n);
            let (basis,rest)=rest.split_at(n+1);
            let (raw,rest)=rest.split_at(nd);
            let (mid,rest)=rest.split_at(nm);
            let (inv,rest)=rest.split_at(n+1);
            if !q.iter().eq(a.iter().rev()) || !inv.iter().eq(basis.iter().rev())
                || !rest.iter().eq(a.iter().chain(p).chain(q)) {return None;}
            for &g in w {
                if g.a>=628 || match g.kind {
                    6=>g!=x(g.a),
                    8=>g.b>=628 || g.a==g.b || g!=c(g.a,g.b),
                    13=>g.b>=628 || g.c>=628 || g.a>=g.b || g.c==g.a || g.c==g.b || g!=t(g.a,g.b,g.c),
                    _=>true
                } {return None;}
            }
            let mut used=[false;628];
            for &g in a.iter().chain(basis){
                if g.kind==6 {return None;}
                used[g.a as usize]=true;used[g.b as usize]=true;
                if g.kind==13 {used[g.c as usize]=true;}
            }
            for &g in flips.iter().chain(mid){
                if used[g.a as usize] || (g.kind!=6 && used[g.b as usize])
                    || (g.kind==13 && used[g.c as usize]){return None;}
            }
            if flips.iter().any(|g|g.kind!=6) || a.iter().any(|g|g.kind!=13){return None;}
            // Both pulses translate the same flag. Their temporary
            // work effects must also commute on arbitrary input.
            let y=a[n-1].c;
            let (j,k)=(flips[0].a,flips[1].a);
            let (l,h)=if nx==3 {(k,flips[2].a)}else{(p[3].a,p[3].b)};
            let g=p[0].c;let f=p[1].c;
            let z=p[0].a^p[0].b^j;
            let mut ext=vec![j,l,h,g,z,f];
            if nx==3 {
                let s=p[1].a^p[1].b^g;
                let b=p[2].c;
                ext.extend([s,b]);
                if p!=[t(j,z,g),t(s,g,f),t(y,f,b),t(s,g,f),t(j,z,g),t(l,h,z),
                        t(j,z,g),t(s,g,f),t(y,f,b),t(s,g,f),t(j,z,g)]
                    || raw!=[t(j,g,f),t(y,f,b),t(j,g,f),t(l,h,g),t(j,g,f),t(y,f,b),
                             t(j,g,f),c(b,g),t(l,h,b),c(b,g)] {return None;}
            }else if p!=[t(j,z,g),t(y,g,f),t(j,z,g),t(l,h,z),t(j,z,g),t(y,g,f),t(j,z,g)]
                || raw!=[t(y,z,f),t(l,h,z),t(y,z,f),c(k,f)] || (k!=l && k!=h) {return None;}
            if !distinct(ext.iter().copied()) || ext.iter().any(|&x|used[x as usize]) {return None;}
            // Restrict to the certified register widths.
            for &g in w {
                used[g.a as usize]=true;
                if g.kind!=6 {used[g.b as usize]=true;}
                if g.kind==13 {used[g.c as usize]=true;}
            }
            if used.into_iter().filter(|&v|v).count()!=226+nx {return None;}
            let v=flips.iter().chain(basis).chain(raw).chain(inv).chain(a).chain(p)
                .chain(mid).chain(p).chain(q).copied().collect();
            Some((len,v,2*n))
        }
        #[inline(never)]
        // Trade a fan of dirty-control taps for three products per
        // pair. The four translations of the alternating inputs also
        // restore the borrowed bit in the cubic-control case.
        fn pair34(v:&mut Vec<Rec>,u:&[u16],y:&[u16],root:Rec,extra:Option<(u16,u16)>,neg:bool){
            let mask=|v:&mut Vec<Rec>,k:usize|{
                let copy=||u[k..].iter().step_by(2).skip(1).map(|&j|c(u[k],j));
                v.extend(copy());
                if let Some((s,d))=extra {
                    let e=t(s,d,u[k]);v.extend([e,root,e]);
                }else{v.push(t(root.a,root.b,u[k]));}
                v.extend(copy());
            };
            let dot=|k:usize|(0..u.len()).step_by(2).map(move |i|t(u[i],u[i+1],y[i+k]));
            let mix=||y.chunks_exact(2).map(|p|c(p[0],p[1]));
            mask(v,0);
            if neg {v.extend(dot(0));mask(v,1);} else {v.extend(dot(1));mask(v,0);}
            v.extend(mix());v.extend(dot(0));v.extend(mix());
            if neg {mask(v,0);v.extend(dot(1));} else {mask(v,1);v.extend(dot(0));}
            mask(v,1);
        }

        #[cold]
        fn arm34(w:&[Rec],i:usize)->Option<(usize,usize,Vec<Rec>,usize)>{
            let root=w[i];let g=root.c;
            if w[i-1].kind!=13 || w[i+1].kind!=13 {return None;}
            let mut n=0;
            while n<128 && i+1+n<w.len(){
                let e=w[i+1+n];
                if e.kind!=13 || (g!=e.a && g!=e.b){break;}
                n+=1;
                if n>=54 && e==w[i-1] {break;}
            }
            if !matches!(n,54|55|64|127){return None;}
            let taps=&w[i+1..i+1+n];
            let mut u=[0;127];let mut y=u;
            let mut j=i;
            for k in (0..n).rev(){
                let e=taps[k];
                u[k]=e.a^e.b^g;y[k]=e.c;
                if j==0 || w[j-1]!=e || e!=t(u[k],g,e.c){return None;}
                j-=1;
                if j>0 && w[j-1]==x(u[k]) {j-=1;}
            }
            if !distinct(u[..n].iter().chain(&y[..n]).copied().chain([g,root.a,root.b]))
                || root!=t(root.a,root.b,g){return None;}
            let m=n&!1;
            let mut v=Vec::with_capacity(8*n);
            v.extend(w[j..i].iter().filter(|e|e.kind==6));
            pair34(&mut v,&u[..m],&y[..m],root,None,false);
            v.extend(&taps[m..]);v.push(root);v.extend(&taps[m..]);
            Some((j,i+n+1,v,m/2-4))
        }

        // The return products read u*y. Adding h*(1+u) to y
        // before the return leaves all these products unchanged.
        fn walk34(w:&[Rec],i:usize,n:usize,width:usize,rev:bool)->Option<(usize,usize,Vec<Rec>,usize)>{
            let right=n*width+if width==3 {17}else{0};
            let (lo,hi)=if rev {(right,2*n)}else{(2*n,right)};
            if i<lo || w.len()<=i+hi {return None;}
            let get=|k:usize|if rev {w[i+2*n-k]}else{w[i-2*n+k]};
            let root=w[i];let g=root.c;
            if get(2*n+1).kind!=13 || get(2*n+2).kind!=13 ||
                (width==2 && get(2*n+3).kind!=13) || get(0).kind!=13 || get(1).kind!=8 {return None;}
            let mut u=[0;108];let mut y=u;
            for k in 0..n {
                let e=get(2*k);
                u[k]=e.a^e.b^g;y[k]=e.c;
                if e.kind!=13 || e!=t(g,u[k],y[k]) || get(2*k+1)!=c(g,y[k]) {return None;}
            }
            let high=get(2*n+1).c;
            if !distinct(u[..n].iter().chain(&y[..n]).copied().chain([high,g,root.a,root.b]))
                || root!=t(root.a,root.b,g){return None;}
            let mut j=2*n+1;
            let mut v=Vec::with_capacity(11*n);
            v.push(root);
            pair34(&mut v,&u[..n],&y[..n],root,None,true);
            for k in (0..n).rev(){
                let dst=if k==n-1 {high}else{u[k+1]};
                let carry=t(u[k],y[k],dst);
                if get(j)!=carry || get(j+1)!=t(g,u[k],y[k]) {return None;}
                v.extend([carry,c(g,y[k])]);j+=2;
                if width>2 {
                    if get(j)!=c(dst,u[k]) {return None;}
                    v.push(get(j));j+=1;
                    if width==4 || k>=n-17 {
                        if get(j)!=c(dst,y[k]) {return None;}
                        v.push(get(j));j+=1;
                    }
                }
            }
            if rev {v.reverse();}
            Some((i-lo,i+hi+1,v,n/2-4))
        }

        // Low carries under a cubic difference. The high arithmetic
        // can use the terminal carry but cannot disturb any low pair.
        #[cold]
        fn cubic34(w:&[Rec],i:usize)->Option<(usize,usize,Vec<Rec>,usize)>{
            const N:usize=104;
            if i<218 || w[i-2]!=w[i] || w[i-1].kind!=13 {return None;}
            let root=w[i-1];let d=root.c;
            let g=w[i].c;let s=w[i].a^w[i].b^d;
            if w[i]!=t(s,d,g) || root!=t(root.a,root.b,d){return None;}
            let mut m=0;
            while m<=109 && i+m+1<w.len() && w[i+m+1].kind==8 && w[i+m+1].a==g {m+=1;}
            if !(107..=109).contains(&m) || w.len()<=i+2*m {return None;}
            let taps=&w[i+1+m..i+1+2*m];
            let start=(i.saturating_sub(224)..=i-218).find(|&j|w[j]==taps[m-1])?;
            let mut u=[0;N];let mut y=u;
            let high=w[start+2*N-1].c;
            for k in 0..N {
                let e=taps[m-1-k];u[k]=e.a^e.b^g;y[k]=e.c;
                if e.kind!=13 || e!=t(u[k],g,y[k]) || w[start+2*k]!=e
                    || w[i+m-k]!=c(g,y[k]) {return None;}
                if k>0 && w[start+2*k-1]!=t(u[k-1],y[k-1],u[k]) {return None;}
            }
            if w[start+2*N-1]!=t(u[N-1],y[N-1],high)
                || !distinct(u.into_iter().chain(y).chain([high,d,s,g,root.a,root.b])){return None;}
            let mut low=[false;628];
            for q in u.into_iter().chain(y){low[q as usize]=true;}
            let mid=&w[start+2*N..i-2];
            let pre=&w[i+1..i+1+m-N];let post=&taps[..m-N];
            for &e in mid.iter().chain(pre).chain(post){
                if !super::valid(e) || low[e.a as usize] || (e.kind!=6 && low[e.b as usize])
                    || (e.kind==13 && low[e.c as usize]) {return None;}
                let target=match e.kind {6=>e.a,8=>e.b,_=>e.c};
                if [g,s,root.a,root.b].contains(&target){return None;}
            }
            let mut v=Vec::with_capacity(920);
            for k in 0..N {v.extend([c(g,y[k]),w[start+2*k+1]]);}
            v.extend(&w[start+2*N..=i]);v.extend(pre);v.extend(post);
            pair34(&mut v,&u,&y,root,Some((s,d)),true);
            Some((start,i+2*m+1,v,40))
        }
        fn tail34(w:&[Rec],i:usize,rev:bool)->Option<(usize,usize,Vec<Rec>,usize)>{
            for n in [74,62,56,52,50,48,46,44,42]{
                if let Some(hit)=walk34(w,i,n,2,rev){return Some(hit);}
            }
            walk34(w,i,108,4,rev).or_else(||walk34(w,i,108,3,rev))
        }
        #[inline(never)]
        pub(super) fn run34(buf:&mut Vec<Rec>,pending:&mut Vec<Rec>,last:bool)->(u64,usize){
            // A root can use 432 earlier and 432 later records.
            if !pending.is_empty(){pending.append(buf);std::mem::swap(buf,pending);}
            let mut out=Vec::new();
            let mut from=0;let mut saved=0;let mut added=0;
            let limit=buf.len().saturating_sub(if last {50}else{432});
            let mut i=54;
            while i<limit {
                let r=buf[i];let g=r.c;
                let e=buf[i+2];
                let b=buf[i+10];
                if (r.kind!=13) | (g>=628) | ((e.a!=g) & (e.b!=g)) | ((b.a!=g) & (b.b!=g)){
                    i+=1;continue;
                }
                let w=&buf[from..];let j=i-from;
                let hit=if buf[i-1].kind==8 {
                    tail34(w,j,false)
                }else if buf[i+1].kind==8 {
                    if j>=2 && buf[i-2]==r {cubic34(w,j)}else{tail34(w,j,true)}
                }else{arm34(w,j)};
                if let Some((start,end,v,t))=hit {
                    let gain=v.len()-(end-start);
                    assert!(gain<=14*t);
                    if out.is_empty(){out.reserve(buf.len()+v.len());}
                    out.extend(&w[..start]);out.extend(v);
                    saved+=t as u64;added+=gain;from+=end;i=from+54;
                }else{i+=1;}
            }
            let stop=if last {buf.len()}else{from.max(limit.saturating_sub(432))};
            pending.extend_from_slice(&buf[stop..]);
            if from==0 {buf.truncate(stop);}else{
                out.extend(&buf[from..stop]);*buf=out;
            }
            (saved,added)
        }

        // Count long arithmetic runs without a per-record dispatch
        // through the scope, measurement and classical cases.
        pub(super) fn account34(out:&mut super::Stats,w:&[Rec]){
            let mut gates=0u64;let mut products=0u64;let mut high=0u16;
            for g in w {
                if (g.cond==NONE) & ((g.kind==6) | (g.kind==8) | (g.kind==13)) {
                    gates+=1;products+=u64::from(g.kind==13);
                    let b=if g.kind==6 {0}else{g.b};
                    let d=if g.kind==13 {g.c}else{0};
                    high=high.max(g.a.max(b).max(d));
                }else{super::CascadeEngine::account(out,g);}
            }
            out.out_ops+=gates;out.out_ccx+=products;out.max_q=out.max_q.max(high);
        }
        // R35. Role numbers in these templates are local variables.
        // A match must reproduce every unconditional record under one
        // injective assignment. No offsets or wire IDs from the input
        // corpus participate in the acceptance check.
        const SIZE35:[usize;12]=[2378,5071,436,442,542,547,552,552,547,132,131,131];
        fn word35(id:usize)->&'static [Rec]{
            use std::sync::OnceLock;
            static WORDS:[OnceLock<Vec<Rec>>;12]=[const {OnceLock::new()};12];
            WORDS[id].get_or_init(||{
                let mut w:Vec<Rec>=Vec::new();
                match id {
            0 => { // merge, 2378 -> 2127 records
                for i in 0..108{w.extend([c(2*i,1+2*i)]);}
                for i in 0..107{w.extend([c(2+2*i,2*i)]);}
                w.extend([x(216),x(217),t(216,217,214),x(214)]);
                for i in 0..107{w.extend([t(214-2*i,215-2*i,212-2*i)]);}
                w.extend([t(218,219,220),x(221),t(220,221,222),t(222,223,224),x(1),t(1,224,225),t(0,225,226)]);
                w.extend([t(1,224,225),t(222,223,224),t(220,221,222),t(218,219,220),x(227),t(227,228,219)]);
                for j in (331..337).rev(){w.push(w[j]);}
                for j in (338..342).rev(){w.push(w[j]);}
                for i in 0..108{w.extend([t(2+2*i,3+2*i,2*i)]);}
                for j in (108..215).rev(){w.push(w[j]);}
                w.extend([t(220,221,222),t(222,223,224),t(0,224,226)]);
                w.extend_from_within(345..349);
                for j in (564..570).rev(){w.push(w[j]);}
                w.extend_from_within(0..108);
                w.extend([x(221),t(220,221,226),t(218,219,220),t(227,228,219),t(218,219,220),t(220,221,226),x(218)]);
                w.extend([t(3,229,219),t(1,219,220),t(218,220,222),t(222,227,230),t(218,220,222),t(1,219,220),t(3,229,219)]);
                w.extend([t(5,231,229)]);
                for i in 0..102{w.extend([t(7+2*i,232+i,231+i)]);}
                w.extend([t(211,225,333),t(213,224,225),t(215,217,224)]);
                for j in (692..804).rev(){w.push(w[j]);}
                w.extend([c(221,227),c(223,218)]);
                w.extend_from_within(577..685);
                w.extend([c(223,221),c(0,223)]);
                for j in (349..564).rev(){w.push(w[j]);}
                w.extend([t(0,1,223),t(218,223,221),x(230),t(230,334,219),t(219,228,220),t(220,227,222),t(221,222,226)]);
                w.extend([t(220,227,222),t(219,228,220),t(230,334,219)]);
                for j in (1027..1246).rev(){w.push(w[j]);}
                w.extend([t(230,335,219),t(219,221,226),t(230,335,219),t(228,334,335),t(230,335,219),t(219,221,226),t(230,335,219)]);
                w.extend_from_within(917..1027);
                w.extend_from_within(692..1480);
                w.extend([x(0)]);
                for i in 0..217{w.extend([x(2+i)]);}
                w.extend([x(227),t(230,334,219)]);
                for j in (1590..1815).rev(){w.push(w[j]);}
                w.extend([t(230,334,219),c(334,219),x(218),t(218,227,219),x(218),t(219,228,220),t(220,335,226)]);
                w.extend([t(219,228,220),t(220,335,226),c(221,335)]);
                w.extend_from_within(1815..2144);
                w.extend([t(221,227,335)]);
                for j in (2833..3162).rev(){w.push(w[j]);}
                w.extend_from_within(2828..2832);
                w.extend_from_within(2597..3496);
                for j in (4281..4391).rev(){w.push(w[j]);}
            }
            1 => { // shift, 5071 -> 4182 records
                for i in 0..110{w.extend([c(2*i,1+2*i)]);}
                w.extend([c(218,220),c(217,218)]);
                for i in 0..108{w.extend([c(215-2*i,217-2*i)]);}
                w.extend([x(221),t(221,222,1)]);
                for i in 0..108{w.extend([x(2*i),t(2*i,1+2*i,3+2*i)]);}
                w.extend([x(216),t(216,217,218),x(219),t(218,219,220),t(216,217,218)]);
                for i in 0..108{w.extend([t(214-2*i,215-2*i,217-2*i)]);}
                w.extend([t(221,222,1)]);
                for j in (111..220).rev(){w.push(w[j]);}
                for i in 0..109{w.extend([c(1+2*i,2*i)]);}
                w.extend([c(218,219)]);
                for i in 0..108{w.extend([c(2*i,3+2*i)]);}
                w.extend([c(216,218),t(216,219,223)]);
                for i in 0..108{w.extend([c(214-2*i,216-2*i)]);}
                w.extend([x(1),x(221),t(1,221,0),x(0)]);
                for i in 0..108{w.extend([t(2*i,3+2*i,2+2*i)]);}
                w.extend([t(216,217,223),t(218,219,217),t(216,217,223)]);
                for i in 0..15{w.extend([c(224+2*i,225+2*i)]);}
                w.extend([c(227,224)]);
                for i in 0..13{w.extend([c(229+2*i,227+2*i)]);}
                w.extend([x(254),t(254,255,253),x(253)]);
                for i in 0..13{w.extend([x(252-2*i),t(252-2*i,253-2*i,251-2*i)]);}
                w.extend([x(226),t(226,227,224),x(256),x(257),x(225),x(223),t(220,223,258)]);
                w.extend([t(256,258,259),t(257,259,260),t(225,260,261),t(224,261,262),t(225,260,261),t(226,227,224)]);
                for i in 0..14{w.extend([t(228+2*i,229+2*i,227+2*i)]);}
                for j in (1119..1133).rev(){w.push(w[j]);}
                w.extend([t(224,260,262),t(257,259,260),t(256,258,259),t(220,223,258)]);
                for j in (993..1104).rev(){w.push(w[j]);}
                w.extend([t(1,221,0)]);
                for j in (771..989).rev(){w.push(w[j]);}
                w.extend([c(219,223)]);
                for j in (1174..1203).rev(){w.push(w[j]);}
                w.extend_from_within(1167..1207);
                for j in (552..771).rev(){w.push(w[j]);}
                w.extend([x(221),t(221,222,1),x(1)]);
                for j in (442..551).rev(){w.push(w[j]);}
                w.extend_from_within(440..661);
                w.extend([c(218,220)]);
                w.extend_from_within(1607..1717);
                w.extend_from_within(771..1104);
                w.extend_from_within(1538..1607);
                w.extend_from_within(1207..1607);
                w.extend([c(262,257)]);
                for i in 0..108{w.extend([x(2+2*i)]);}
                w.extend([x(221),x(0)]);
                for i in 0..109{w.extend([x(1+2*i)]);}
                w.extend([x(218),x(256),x(257),t(256,257,262),t(257,262,256),x(257),t(220,256,257)]);
                w.extend([t(220,258,257),t(223,256,258),t(220,258,257),t(219,263,223)]);
                for i in 0..104{w.extend([t(216-2*i,264+i,263+i)]);}
                w.extend([t(8,261,367),t(6,260,261),t(4,259,260),t(2,258,259),t(0,221,258)]);
                for j in (3302..3411).rev(){w.push(w[j]);}
                w.extend([x(223),t(220,258,257),t(223,256,258),t(220,258,257)]);
                w.extend_from_within(2159..2270);
                for j in (1939..2159).rev(){w.push(w[j]);}
                for j in (3526..3855).rev(){w.push(w[j]);}
                w.extend_from_within(3299..4185);
                w.extend_from_within(0..110);
                w.extend_from_within(111..441);
                w.extend_from_within(4742..5071);
                w.extend_from_within(1104..1207);
                w.extend_from_within(2270..2603);
                w.extend([t(218,219,217)]);
                for j in (6053..6273).rev(){w.push(w[j]);}
                for j in (5943..6052).rev(){w.push(w[j]);}
                w.extend_from_within(3003..3072);
                w.extend_from_within(4411..5071);
                w.extend_from_within(6606..6675);
                w.extend_from_within(5943..6675);
                w.extend([c(262,257)]);
                w.extend_from_within(3293..3521);
                w.extend_from_within(3522..4407);
                w.extend([t(220,258,257),t(223,256,258),t(220,258,257)]);
            }
            2 => { // tail, 436 -> 918 records
                w.extend([t(0,1,2)]);
                for i in 0..107{w.extend([c(1,2+2*i),t(1,3+2*i,4+2*i)]);}
                w.extend([c(1,216),t(217,218,1),t(1,219,220),t(221,222,219),t(1,221,222),t(0,2,221),t(0,1,2)]);
                w.extend([t(3,4,0)]);
                for i in 0..106{w.extend([t(1,3+2*i,4+2*i),t(5+2*i,6+2*i,3+2*i)]);}
                w.extend([t(1,215,216),t(217,218,1)]);
                for i in 0..53{w.extend([c(0,5+4*i)]);}
                w.extend([t(217,218,0)]);
                w.extend_from_within(437..490);
                w.extend([t(0,3,2)]);
                for i in 0..53{w.extend([t(5+4*i,7+4*i,6+4*i)]);}
                for i in 0..53{w.extend([c(3,7+4*i)]);}
                w.extend([t(217,218,3)]);
                w.extend_from_within(598..651);
                for i in 0..54{w.extend([c(2+4*i,4+4*i)]);}
                w.extend_from_within(544..598);
                w.extend_from_within(705..759);
                w.extend_from_within(437..544);
                w.extend([t(0,3,4)]);
                for i in 0..53{w.extend([t(5+4*i,7+4*i,8+4*i)]);}
                w.extend_from_within(598..705);
                w.extend_from_within(217..221);
                w.extend([c(1,2),t(3,4,0)]);
                for i in 0..106{w.extend([c(1,4+2*i),t(5+2*i,6+2*i,3+2*i)]);}
                w.extend([c(1,216)]);
            }
            3 => { // tail, 442 -> 933 records
                w.extend([t(0,1,2)]);
                for i in 0..109{w.extend([c(1,2+2*i),t(1,3+2*i,4+2*i)]);}
                w.extend([c(1,220),t(221,222,1),t(1,223,224),t(0,2,223),t(0,1,2),t(3,4,0)]);
                for i in 0..108{w.extend([t(1,3+2*i,4+2*i),t(5+2*i,6+2*i,3+2*i)]);}
                w.extend([t(1,219,220),t(221,222,1)]);
                for i in 0..54{w.extend([c(0,5+4*i)]);}
                w.extend([t(221,222,0)]);
                w.extend_from_within(443..497);
                w.extend([t(0,3,2)]);
                for i in 0..54{w.extend([t(5+4*i,7+4*i,6+4*i)]);}
                for i in 0..54{w.extend([c(3,7+4*i)]);}
                w.extend([t(221,222,3)]);
                w.extend_from_within(607..661);
                for i in 0..55{w.extend([c(2+4*i,4+4*i)]);}
                w.extend_from_within(552..607);
                w.extend_from_within(716..771);
                w.extend_from_within(443..552);
                w.extend([t(0,3,4)]);
                for i in 0..54{w.extend([t(5+4*i,7+4*i,8+4*i)]);}
                w.extend_from_within(607..716);
                w.extend([t(1,223,224),t(0,2,223),c(1,2),t(3,4,0)]);
                for i in 0..108{w.extend([c(1,4+2*i),t(5+2*i,6+2*i,3+2*i)]);}
                w.extend([c(1,220)]);
            }
            4 => { // bank, 542 -> 1023 records
                w.extend([t(0,1,2),x(2),t(0,2,3)]);
                for i in 0..105{w.extend([t(1,3+2*i,4+2*i),x(4+2*i),t(3+2*i,4+2*i,5+2*i)]);}
                w.extend([x(213),t(1,213,214),t(213,215,216),x(214),t(1,214,215),t(213,215,216),t(1,214,215)]);
                w.extend([t(215,217,1),t(218,219,215),t(215,217,1)]);
                for i in 0..107{w.extend([c(1,214-2*i)]);}
                for i in 0..106{w.extend([t(1,213-2*i,214-2*i)]);}
                w.extend([t(0,1,2),c(1,2),x(2),t(0,2,3)]);
                for i in 0..105{w.extend([c(1,4+2*i),x(4+2*i),t(3+2*i,4+2*i,5+2*i)]);}
                w.extend_from_within(318..329);
                w.extend([t(1,213,214)]);
                for i in 0..52{w.extend([c(0,5+4*i)]);}
                w.extend([t(215,217,0),t(218,219,215),t(215,217,0)]);
                w.extend_from_within(872..924);
                w.extend([t(0,3,2)]);
                for i in 0..52{w.extend([t(5+4*i,7+4*i,6+4*i)]);}
                for i in 0..52{w.extend([c(3,7+4*i)]);}
                w.extend([t(215,217,3),t(218,219,215),t(215,217,3)]);
                w.extend_from_within(1032..1084);
                for i in 0..53{w.extend([c(2+4*i,4+4*i)]);}
                w.extend_from_within(979..1032);
                w.extend_from_within(1139..1192);
                w.extend_from_within(872..979);
                w.extend([t(0,3,4)]);
                for i in 0..52{w.extend([t(5+4*i,7+4*i,8+4*i)]);}
                w.extend_from_within(1032..1139);
            }
            5 => { // bank, 547 -> 1028 records
                w.extend([t(0,1,2),x(2),t(0,2,3)]);
                for i in 0..106{w.extend([t(1,3+2*i,4+2*i),x(4+2*i),t(3+2*i,4+2*i,5+2*i)]);}
                w.extend([x(215),t(1,215,216),t(215,217,218),x(216),t(1,216,217),t(215,217,218),t(1,216,217)]);
                w.extend([t(217,219,1),t(220,221,217),t(217,219,1)]);
                for i in 0..108{w.extend([c(1,216-2*i)]);}
                for i in 0..107{w.extend([t(1,215-2*i,216-2*i)]);}
                w.extend([t(0,1,2),c(1,2),x(2),t(0,2,3)]);
                for i in 0..105{w.extend([c(1,4+2*i),x(4+2*i),t(3+2*i,4+2*i,5+2*i)]);}
                w.extend_from_within(318..333);
                w.extend([t(1,215,216),t(1,213,214)]);
                for i in 0..52{w.extend([c(0,5+4*i)]);}
                w.extend([t(217,219,0),t(220,221,217),t(217,219,0)]);
                w.extend_from_within(882..934);
                w.extend([t(0,3,2)]);
                for i in 0..52{w.extend([t(5+4*i,7+4*i,6+4*i)]);}
                for i in 0..52{w.extend([c(3,7+4*i)]);}
                w.extend([t(217,219,3),t(220,221,217),t(217,219,3)]);
                w.extend_from_within(1042..1094);
                for i in 0..53{w.extend([c(2+4*i,4+4*i)]);}
                w.extend_from_within(989..1042);
                w.extend_from_within(1149..1202);
                w.extend_from_within(882..989);
                w.extend([t(0,3,4)]);
                for i in 0..52{w.extend([t(5+4*i,7+4*i,8+4*i)]);}
                w.extend_from_within(1042..1149);
            }
            6 => { // bank, 552 -> 1033 records
                for i in 0..108{w.extend([t(0,1+2*i,2+2*i),x(2+2*i),t(1+2*i,2+2*i,3+2*i)]);}
                w.extend([x(217),t(0,217,218),t(217,219,220),x(218),t(0,218,219),t(217,219,220),t(0,218,219)]);
                w.extend([t(219,221,0),t(222,223,219),t(219,221,0)]);
                for i in 0..109{w.extend([c(0,218-2*i)]);}
                for i in 0..109{w.extend([t(0,217-2*i,218-2*i)]);}
                for i in 0..106{w.extend([c(0,2+2*i),x(2+2*i),t(1+2*i,2+2*i,3+2*i)]);}
                w.extend_from_within(318..337);
                w.extend([t(0,217,218),t(0,215,216),t(0,213,214)]);
                for i in 0..52{w.extend([c(1,5+4*i)]);}
                w.extend([t(219,221,1),t(222,223,219),t(219,221,1)]);
                w.extend_from_within(892..944);
                for i in 0..53{w.extend([t(1+4*i,3+4*i,2+4*i)]);}
                for i in 0..52{w.extend([c(3,7+4*i)]);}
                w.extend([t(219,221,3),t(222,223,219),t(219,221,3)]);
                w.extend_from_within(1052..1104);
                for i in 0..53{w.extend([c(2+4*i,4+4*i)]);}
                w.extend_from_within(999..1052);
                w.extend_from_within(1159..1212);
                w.extend_from_within(892..999);
                for i in 0..53{w.extend([t(1+4*i,3+4*i,4+4*i)]);}
                w.extend_from_within(1052..1159);
            }
            7 => { // bank, 552 -> 1033 records
                for i in 0..108{w.extend([t(0,1+2*i,2+2*i),x(2+2*i),t(1+2*i,2+2*i,3+2*i)]);}
                w.extend([x(217),t(0,217,218),t(217,219,220),x(218),t(0,218,219),t(217,219,220),t(0,218,219)]);
                w.extend([t(219,221,0),t(222,223,219),t(219,221,0)]);
                for i in 0..109{w.extend([c(0,218-2*i)]);}
                for i in 0..109{w.extend([t(0,217-2*i,218-2*i)]);}
                for i in 0..106{w.extend([c(0,2+2*i),x(2+2*i),t(1+2*i,2+2*i,3+2*i)]);}
                w.extend_from_within(318..337);
                w.extend([t(0,217,218),t(0,215,216),t(0,213,214)]);
                for i in 0..52{w.extend([c(1,5+4*i)]);}
                w.extend([t(219,221,1),t(222,223,219),t(219,221,1)]);
                w.extend_from_within(892..944);
                for i in 0..53{w.extend([t(1+4*i,3+4*i,2+4*i)]);}
                for i in 0..52{w.extend([c(3,7+4*i)]);}
                w.extend([t(219,221,3),t(222,223,219),t(219,221,3)]);
                w.extend_from_within(1052..1104);
                for i in 0..53{w.extend([c(2+4*i,4+4*i)]);}
                w.extend_from_within(999..1052);
                w.extend_from_within(1159..1212);
                w.extend_from_within(892..999);
                for i in 0..53{w.extend([t(1+4*i,3+4*i,4+4*i)]);}
                w.extend_from_within(1052..1159);
            }
            8 => { // walk, 547 -> 948 records
                w.extend([c(0,1),c(0,2),t(2,3,1),t(1,2,0),c(4,5),c(4,0),t(0,3,5)]);
                w.extend([t(0,5,4)]);
                for i in 0..89{w.extend([c(6+2*i,7+2*i),c(6+2*i,4+2*i),t(3,4+2*i,7+2*i),t(4+2*i,7+2*i,6+2*i)]);}
                w.extend([t(184,185,3)]);
                for i in 0..89{w.extend([c(3,183-2*i),t(3,180-2*i,183-2*i)]);}
                w.extend([c(3,5),t(0,3,5),c(3,1),t(2,3,1),c(0,1),c(0,2),c(4,5)]);
                w.extend([c(4,0)]);
                for i in 0..88{w.extend([c(6+2*i,7+2*i),c(6+2*i,4+2*i)]);}
                w.extend([c(3,1),t(1,2,0),c(3,5),t(0,5,4)]);
                for i in 0..88{w.extend([c(3,7+2*i),t(4+2*i,7+2*i,6+2*i)]);}
                w.extend_from_within(360..367);
                for i in 0..44{w.extend([c(2,4+4*i)]);}
                w.extend([t(184,185,2)]);
                w.extend_from_within(914..958);
                w.extend([t(0,2,1)]);
                for i in 0..44{w.extend([t(4+4*i,6+4*i,7+4*i)]);}
                for i in 0..44{w.extend([c(0,6+4*i)]);}
                w.extend([t(184,185,0)]);
                w.extend_from_within(1048..1092);
                w.extend([c(1,5)]);
                for i in 0..44{w.extend([c(7+4*i,9+4*i)]);}
                w.extend_from_within(1003..1048);
                w.extend_from_within(1137..1182);
                w.extend_from_within(914..1003);
                for i in 0..45{w.extend([t(4*i,2+4*i,5+4*i)]);}
                w.extend_from_within(1048..1137);
            }
            9 => { // port, 132 -> 417 records
                w.extend([t(0,1,2)]);
                for i in 0..62{w.extend([t(1,3+2*i,4+2*i)]);}
                w.extend([x(127),t(1,127,128),c(1,129),t(130,131,1),c(1,129)]);
                w.extend_from_within(0..63);
                w.extend([t(1,127,128),x(127)]);
                for i in 0..32{w.extend([c(2+4*i,4+4*i)]);}
                w.extend([t(0,3,2)]);
                for i in 0..31{w.extend([t(5+4*i,7+4*i,6+4*i)]);}
                w.extend_from_within(133..165);
                for i in 0..31{w.extend([c(0,5+4*i)]);}
                w.extend([t(130,131,0)]);
                w.extend_from_within(229..260);
                w.extend([t(0,3,4)]);
                for i in 0..31{w.extend([t(5+4*i,7+4*i,8+4*i)]);}
                w.extend_from_within(261..292);
                for i in 0..32{w.extend([c(0,3+4*i)]);}
                w.extend_from_within(260..292);
                w.extend_from_within(355..387);
                w.extend_from_within(165..197);
                for i in 0..31{w.extend([c(3,7+4*i)]);}
                w.extend([t(130,131,3)]);
                w.extend_from_within(483..514);
                w.extend([c(1,129),t(130,131,1),c(1,129)]);
            }
            10 => { // port, 131 -> 416 records
                w.extend([t(0,1,2)]);
                for i in 0..63{w.extend([t(1,3+2*i,4+2*i)]);}
                w.extend([c(1,129),t(130,131,1),c(1,129)]);
                w.extend_from_within(0..64);
                for i in 0..32{w.extend([c(2+4*i,4+4*i)]);}
                w.extend([t(0,3,2)]);
                for i in 0..31{w.extend([t(5+4*i,7+4*i,6+4*i)]);}
                w.extend_from_within(131..163);
                for i in 0..31{w.extend([c(0,5+4*i)]);}
                w.extend([t(130,131,0)]);
                w.extend_from_within(227..258);
                w.extend([t(0,3,4)]);
                for i in 0..31{w.extend([t(5+4*i,7+4*i,8+4*i)]);}
                w.extend_from_within(259..290);
                for i in 0..32{w.extend([c(0,3+4*i)]);}
                w.extend_from_within(258..290);
                w.extend_from_within(353..385);
                w.extend_from_within(163..195);
                for i in 0..31{w.extend([c(3,7+4*i)]);}
                w.extend([t(130,131,3)]);
                w.extend_from_within(481..512);
                w.extend([c(1,129),t(130,131,1),c(1,129)]);
            }
            11 => { // triple, 131 -> 423 records
                w.extend([t(0,1,2)]);
                for i in 0..63{w.extend([t(1,3+2*i,4+2*i)]);}
                w.extend([t(129,130,1),t(131,132,130),t(129,130,1)]);
                w.extend_from_within(0..64);
                for i in 0..32{w.extend([c(2+4*i,4+4*i)]);}
                w.extend([t(0,3,2)]);
                for i in 0..31{w.extend([t(5+4*i,7+4*i,6+4*i)]);}
                w.extend_from_within(131..163);
                for i in 0..31{w.extend([c(0,5+4*i)]);}
                w.extend([t(129,130,0),t(131,132,130),t(129,130,0)]);
                w.extend_from_within(227..258);
                w.extend([t(0,3,4)]);
                for i in 0..31{w.extend([t(5+4*i,7+4*i,8+4*i)]);}
                w.extend_from_within(261..292);
                for i in 0..32{w.extend([c(0,3+4*i)]);}
                w.extend_from_within(258..292);
                w.extend_from_within(355..387);
                w.extend_from_within(163..195);
                for i in 0..31{w.extend([c(3,7+4*i)]);}
                w.extend([t(129,130,3),t(131,132,130),t(129,130,3)]);
                w.extend_from_within(485..516);
                w.extend([t(131,132,130),t(129,130,1),t(131,132,130),t(129,130,1)]);
            }
                    _=>unreachable!()
                }
                w
            })
        }
        #[cold]
        fn bind35(id:usize,src:&[Rec])->Option<(Vec<Rec>,u64)>{
            let (a,b)=word35(id).split_at(SIZE35[id]);
            let mut map=[NONE;628];
            let mut used=[false;628];
            let set=|map:&mut [u16;628],used:&mut [bool;628],role:u16,bit:u16|{
                if bit>=628{return false;}
                let p=&mut map[role as usize];
                if *p==NONE && !used[bit as usize] {*p=bit;used[bit as usize]=true;}
                *p==bit
            };
            let mut cost=0;
            for (&g,&h) in a.iter().zip(src){
                if g.kind!=h.kind || h.cond!=NONE{return None;}
                if g.kind==13 {
                    cost+=1;
                    if !set(&mut map,&mut used,g.c,h.c){return None;}
                }else if !set(&mut map,&mut used,g.a,h.a) ||
                    (g.kind==8 && !set(&mut map,&mut used,g.b,h.b)){return None;}
            }
            // Once a control is known its partner is forced. Isolated
            // pairs can use either order and are checked again below.
            for both in [false,false,true] {
                for (&g,&h) in a.iter().zip(src) {
                    if g.kind!=13 {continue;}
                    let (p,q)=(map[g.a as usize],map[g.b as usize]);
                    let ok=if p!=NONE {set(&mut map,&mut used,g.b,h.a^h.b^p)}
                        else if q!=NONE {set(&mut map,&mut used,g.a,h.a^h.b^q)}
                        else {!both || (set(&mut map,&mut used,g.a,h.a)&&set(&mut map,&mut used,g.b,h.b))};
                    if !ok{return None;}
                }
            }
            let rename=|g:&Rec| {
                let f=|q:u16|map[q as usize];
                match g.kind {6=>x(f(g.a)),8=>c(f(g.a),f(g.b)),_=>t(f(g.a),f(g.b),f(g.c))}
            };
            if !a.iter().map(rename).eq(src[..a.len()].iter().copied()){return None;}
            let ans:Vec<_>=b.iter().map(rename).collect();
            assert!(ans.iter().all(|&g|super::valid(g)));
            let next=ans.iter().filter(|g|g.kind==13).count();
            assert!(next<cost && ans.len()<=a.len()+14*(cost-next));
            Some((ans,(cost-next) as u64))
        }
        #[inline(always)]
        fn mask35(w:&[Rec])->u16 {
            let n=w.len();
            match (w[0].kind,w[1].kind) {
                (8,8) if w[2].kind==8 && w[3].kind==8=>{
                    if n>=2378 && w[214].kind==8 && w[215].kind==6 {1}
                    else if n>=5071 && w[219].kind==8 && w[220].kind==6 {2}
                    else {0}
                }
                (13,8) if n>=436 && w[2].kind==13 && w[3].kind==8 && w[1].a==w[3].a=>{
                    if w[215].kind==8 && w[217].kind==13 {4}
                    else if w[219].kind==8 && w[221].kind==13 {8}
                    else {0}
                }
                (13,6) if n>=542 && w[2].kind==13 && w[4].kind==6 && w[316].kind==6 =>240,
                (8,8) if n>=547 && w[2].kind==13 && w[3].kind==13 && w[364].kind==13 && w[365].kind==8=>256,
                (13,13) if w[2].kind==13 && w[62].kind==13=>{
                    if w[63].kind==6 && w[65].kind==8 && w[68]==w[0] {512}
                    else if w[64].kind==8 && w[67]==w[0] {1024}
                    else if w[67]==w[0] && w[64]==w[66] {2048}
                    else {0}
                }
                _=>0
            }
        }
        #[inline(never)]
        pub(super) fn run35(buf:&mut Vec<Rec>,pending:&mut Vec<Rec>,last:bool)->(u64,i64){
            if !last && pending.len()+buf.len()<5071 {pending.append(buf);return (0,0);}
            if !pending.is_empty() {
                pending.append(buf);
                std::mem::swap(pending,buf);
            }
            let before=buf.len();
            let (mut i,mut from,mut saved)=(0,0,0u64);
            let mut out=Vec::new();
            'scan:while i+131<=before {
                let w=&buf[i..];
                if !last && w.len()<5071 {break;}
                // For any start 0..34 the three triples fall in
                // periodic regions. The periods all divide 12. Port
                // words have a short break between 63 and 67, so a
                // late triple that might cross that break is skipped.
                let a=w[34];let b=w[35];let k=w[36].kind;
                if (a.kind!=w[58].kind) | (b.kind!=w[59].kind) | (k!=w[60].kind) {
                    i+=35;continue;
                }
                if (a.kind!=w[106].kind) | (b.kind!=w[107].kind) | (k!=w[108].kind) {
                    i+=35;continue;
                }
                if a.kind==b.kind && a.kind==k {
                    if a.kind==13 {
                        if (a.a!=b.a)&(a.a!=b.b)&(a.b!=b.a)&(a.b!=b.b) {i+=35;continue;}
                    }else if a.kind!=8 || a.a==b.a || a.a==b.b || a.b==b.a || a.b==b.b {i+=35;continue;}
                }
                let mut mask=mask35(w);
                while mask!=0 {
                    let id=mask.trailing_zeros() as usize;
                    mask&=mask-1;
                    if w.len()<SIZE35[id]{continue;}
                    if let Some((v,gain))=bind35(id,w) {
                        if out.is_empty(){out.reserve(before+v.len());}
                        out.extend_from_slice(&buf[from..i]);
                        out.extend(v);saved+=gain;
                        i+=SIZE35[id];from=i;continue 'scan;
                    }
                }
                i+=1;
            }
            if last {i=before;}else{pending.extend_from_slice(&buf[i..]);}
            if from==0 {buf.truncate(i);}else{out.extend_from_slice(&buf[from..i]);*buf=out;}
            (saved,buf.len() as i64-i as i64)
        }

        // R36. Role numbers in these templates are local variables.
        // A match must reproduce every unconditional record under one
        // injective assignment. No offsets or wire IDs from the input
        // corpus participate in the acceptance check.
        const SIZE36:[usize;7]=[146,138,1038,1038,1043,1038,145];
        fn word36(id:usize)->&'static [Rec]{
            use std::sync::OnceLock;
            static WORDS:[OnceLock<Vec<Rec>>;7]=[const {OnceLock::new()};7];
            WORDS[id].get_or_init(||{
                let mut w:Vec<Rec>=Vec::new();
                match id {
            0 => { // bridge, 146 -> 144 records
                w.extend([t(0,1,2),t(3,4,1),t(5,6,4),t(7,8,6),t(5,6,4),t(3,4,1),c(0,6)]);
                w.extend([t(1,6,2),c(0,6),c(9,0)]);
                for i in 0..13{w.extend([c(10+i,9+i)]);}
                w.extend([t(1,23,24),x(24)]);
                for i in 0..14{w.extend([t(23-i,24+i,22-i),t(1,22-i,25+i)]);}
                w.extend([t(9,38,0),x(0),t(0,1,39),t(0,39,6),t(1,6,2)]);
                for j in (1..6).rev(){w.push(w[j]);}
                for i in 0..16{w.extend([c(1,39-i)]);}
                w.extend([t(0,1,39)]);
                for i in 0..15{w.extend([t(1,9+i,38-i)]);}
                w.extend([c(2,3),t(1,6,2),t(0,39,6),t(1,6,2),c(2,3),t(0,40,3),t(2,4,1)]);
                w.extend([t(5,6,4),t(7,8,6),t(5,6,4),t(2,4,1),t(1,39,40),t(0,40,3),t(1,39,40)]);
                w.extend([t(9,38,0)]);
                for i in 0..14{w.extend([t(10+i,37-i,9+i)]);}
                for j in (9..23).rev(){w.push(w[j]);}
                w.extend([x(0),t(0,1,3)]);
                for j in (101..106).rev(){w.push(w[j]);}
                w.extend([t(0,1,3),c(0,40),t(1,40,2)]);
                for j in (58..63).rev(){w.push(w[j]);}
                w.extend([t(1,40,2),c(0,40)]);
                w.extend_from_within(9..56);
                w.extend([t(0,39,40)]);
                for j in (148..154).rev(){w.push(w[j]);}
                w.extend([c(2,3),t(1,40,2),c(2,3)]);
                w.extend_from_within(63..95);
                for j in (140..145).rev(){w.push(w[j]);}
                w.extend([t(1,40,3),t(0,39,40)]);
                w.extend_from_within(109..139);
                w.extend([c(0,40)]);
                for j in (244..250).rev(){w.push(w[j]);}
                w.extend([t(1,40,3),c(0,40)]);
            }
            1 => { // short, 138 -> 136 records
                w.extend([t(0,1,2),t(3,4,1),t(5,6,4),t(3,4,1),c(0,4),t(1,4,2),c(0,4)]);
                w.extend([c(7,0)]);
                for i in 0..13{w.extend([c(8+i,7+i)]);}
                w.extend([t(1,21,22),x(22)]);
                for i in 0..14{w.extend([t(21-i,22+i,20-i),t(1,20-i,23+i)]);}
                w.extend([t(7,36,0),x(0),t(0,1,37),t(0,37,4),t(1,4,2),t(3,4,1),t(5,6,4)]);
                w.extend([t(3,4,1)]);
                for i in 0..16{w.extend([c(1,37-i)]);}
                w.extend([t(0,1,37)]);
                for i in 0..15{w.extend([t(1,7+i,36-i)]);}
                w.extend([c(2,3),t(1,4,2),t(0,37,4),t(1,4,2),c(2,3),t(0,38,3),t(2,4,1)]);
                w.extend([t(5,6,4),t(2,4,1),t(1,37,38),t(0,38,3),t(1,37,38),t(7,36,0)]);
                for i in 0..14{w.extend([t(8+i,35-i,7+i)]);}
                for j in (7..21).rev(){w.push(w[j]);}
                w.extend([x(0),t(0,1,3),t(2,4,1),t(5,6,4),t(2,4,1),t(0,1,3),c(0,38)]);
                w.extend([t(1,38,2),t(3,4,1),t(5,6,4),t(3,4,1),t(1,38,2),c(0,38)]);
                w.extend_from_within(7..54);
                w.extend([t(0,37,38)]);
                for j in (140..144).rev(){w.push(w[j]);}
                w.extend([c(2,3),t(1,38,2),c(2,3)]);
                w.extend_from_within(59..91);
                w.extend([t(2,4,1),t(5,6,4),t(2,4,1),t(1,38,3),t(0,37,38)]);
                w.extend_from_within(103..133);
                w.extend([c(0,38)]);
                for j in (232..236).rev(){w.push(w[j]);}
                w.extend([t(1,38,3),c(0,38)]);
            }
            2 => { // bank4, 1038 -> 1040 records
                for i in 0..23{w.extend([c(0,1+i)]);}
                w.extend([t(24,25,0)]);
                w.extend_from_within(0..23);
                for i in 0..24{w.extend([t(i,26+2*i,27+2*i)]);}
                for i in 0..23{w.extend([c(26,28+2*i)]);}
                w.extend([t(24,25,26)]);
                w.extend_from_within(71..94);
                for i in 0..24{w.extend([c(27+2*i,74+i)]);}
                w.extend_from_within(47..71);
                w.extend_from_within(118..142);
                w.extend_from_within(0..47);
                for i in 0..24{w.extend([t(i,26+2*i,74+i)]);}
                w.extend_from_within(71..118);
                w.extend([t(24,25,98)]);
                for i in 0..30{w.extend([c(99,100+i)]);}
                w.extend([t(24,25,99)]);
                w.extend_from_within(309..339);
                for i in 0..31{w.extend([t(99+i,130+2*i,131+2*i)]);}
                for i in 0..30{w.extend([c(130,132+2*i)]);}
                w.extend([t(24,25,130)]);
                w.extend_from_within(401..431);
                for i in 0..31{w.extend([c(131+2*i,192+i)]);}
                w.extend_from_within(370..401);
                w.extend_from_within(462..493);
                w.extend_from_within(309..370);
                for i in 0..31{w.extend([t(99+i,130+2*i,192+i)]);}
                w.extend_from_within(401..462);
                w.extend([t(190,222,223)]);
                for i in 0..30{w.extend([c(98,222-i),t(129-i,191-2*i,190-2*i),c(98,191-2*i),t(188-2*i,221-i,129-i)]);}
                w.extend([c(98,192),t(99,131,130),c(98,131),t(72,97,99)]);
                for i in 0..23{w.extend([t(23-i,73-2*i,72-2*i),t(70-2*i,96-i,23-i)]);}
                w.extend([t(0,27,26),t(24,25,98)]);
                for i in 0..31{w.extend([c(98,131+2*i),c(98,192+i)]);}
                for i in 0..23{w.extend([c(27,74+i),c(27,29+2*i)]);}
                w.extend([c(27,97),t(24,25,27)]);
                w.extend_from_within(943..990);
                w.extend_from_within(214..237);
                for i in 0..31{w.extend([c(0,99+i)]);}
                w.extend_from_within(213..237);
                w.extend_from_within(1061..1092);
                w.extend_from_within(142..166);
                w.extend_from_within(493..524);
                w.extend_from_within(285..308);
                for i in 0..31{w.extend([c(26,130+2*i)]);}
                w.extend_from_within(284..308);
                w.extend_from_within(1225..1256);
                w.extend_from_within(166..190);
                w.extend_from_within(524..555);
                w.extend_from_within(1147..1202);
                w.extend_from_within(1311..1366);
                w.extend_from_within(1038..1147);
                w.extend_from_within(237..261);
                w.extend_from_within(616..647);
                w.extend_from_within(1202..1311);
                w.extend([t(190,222,223)]);
                for i in 0..30{w.extend([t(129-i,191-2*i,190-2*i),t(188-2*i,221-i,129-i)]);}
                w.extend([t(99,131,130)]);
                w.extend_from_within(832..880);
                w.extend_from_within(991..1038);
                for i in 0..31{w.extend([c(27,131+2*i),c(27,192+i)]);}
                w.extend_from_within(990..1038);
                w.extend_from_within(1906..1968);
            }
            3 => { // bank, 1038 -> 1040 records
                for i in 0..32{w.extend([c(0,1+i)]);}
                w.extend([t(33,34,0)]);
                w.extend_from_within(0..32);
                for i in 0..33{w.extend([t(i,35+2*i,36+2*i)]);}
                for i in 0..32{w.extend([c(35,37+2*i)]);}
                w.extend([t(33,34,35)]);
                w.extend_from_within(98..130);
                for i in 0..33{w.extend([c(36+2*i,101+i)]);}
                w.extend_from_within(65..98);
                w.extend_from_within(163..196);
                w.extend_from_within(0..65);
                for i in 0..33{w.extend([t(i,35+2*i,101+i)]);}
                w.extend_from_within(98..163);
                w.extend([t(33,34,134)]);
                for i in 0..21{w.extend([c(135,136+i)]);}
                w.extend([t(33,34,135)]);
                w.extend_from_within(426..447);
                for i in 0..22{w.extend([t(135+i,157+2*i,158+2*i)]);}
                for i in 0..21{w.extend([c(157,159+2*i)]);}
                w.extend([t(33,34,157)]);
                w.extend_from_within(491..512);
                for i in 0..22{w.extend([c(158+2*i,201+i)]);}
                w.extend_from_within(469..491);
                w.extend_from_within(534..556);
                w.extend_from_within(426..469);
                for i in 0..22{w.extend([t(135+i,157+2*i,201+i)]);}
                w.extend_from_within(491..534);
                w.extend([t(199,222,223)]);
                for i in 0..21{w.extend([c(134,222-i),t(156-i,200-2*i,199-2*i),c(134,200-2*i),t(197-2*i,221-i,156-i)]);}
                w.extend([c(134,201),t(135,158,157),c(134,158),t(99,133,135)]);
                for i in 0..32{w.extend([t(32-i,100-2*i,99-2*i),t(97-2*i,132-i,32-i)]);}
                w.extend([t(0,36,35),t(33,34,134)]);
                for i in 0..22{w.extend([c(134,158+2*i),c(134,201+i)]);}
                for i in 0..32{w.extend([c(36,101+i),c(36,38+2*i)]);}
                w.extend([c(36,133),t(33,34,36)]);
                w.extend_from_within(907..972);
                w.extend_from_within(295..327);
                for i in 0..22{w.extend([c(0,135+i)]);}
                w.extend_from_within(294..327);
                w.extend_from_within(1070..1092);
                w.extend_from_within(196..229);
                w.extend_from_within(556..578);
                w.extend_from_within(393..425);
                for i in 0..22{w.extend([c(35,157+2*i)]);}
                w.extend_from_within(392..425);
                w.extend_from_within(1234..1256);
                w.extend_from_within(229..262);
                w.extend_from_within(578..600);
                w.extend_from_within(1147..1202);
                w.extend_from_within(1311..1366);
                w.extend_from_within(1038..1147);
                w.extend_from_within(327..360);
                w.extend_from_within(643..665);
                w.extend_from_within(1202..1311);
                w.extend([t(199,222,223)]);
                for i in 0..21{w.extend([t(156-i,200-2*i,199-2*i),t(197-2*i,221-i,156-i)]);}
                w.extend([t(135,158,157)]);
                w.extend_from_within(796..862);
                w.extend_from_within(973..1038);
                for i in 0..22{w.extend([c(36,158+2*i),c(36,201+i)]);}
                w.extend_from_within(972..1038);
                w.extend_from_within(1924..1968);
            }
            4 => { // inverse, 1043 -> 1049 records
                for i in 0..47{w.extend([c(0,1+i)]);}
                w.extend([t(48,49,0)]);
                w.extend_from_within(0..47);
                for i in 0..63{w.extend([c(50,51+i)]);}
                w.extend([t(48,49,50),t(0,114,115)]);
                for i in 0..47{w.extend([t(47-i,115+i,116+i)]);}
                w.extend([t(50,162,113)]);
                for i in 0..62{w.extend([t(113-i,162+i,163+i),c(50,112-i)]);}
                w.extend([t(51,224,225)]);
                for i in 0..30{w.extend([c(164,224-2*i)]);}
                w.extend([t(48,49,164)]);
                w.extend_from_within(333..363);
                for i in 0..31{w.extend([t(223-2*i,224-2*i,51+2*i)]);}
                for i in 0..30{w.extend([c(163,223-2*i)]);}
                w.extend([t(48,49,163)]);
                w.extend_from_within(425..455);
                for i in 0..31{w.extend([c(52+2*i,51+2*i)]);}
                for i in 0..31{w.extend([t(223-2*i,224-2*i,52+2*i)]);}
                w.extend_from_within(486..517);
                w.extend_from_within(333..394);
                w.extend_from_within(517..548);
                w.extend_from_within(425..486);
                w.extend([t(48,49,50),c(50,113),t(50,162,113)]);
                for i in 0..23{w.extend([c(115,161-2*i)]);}
                w.extend([t(48,49,115)]);
                w.extend_from_within(735..758);
                for i in 0..24{w.extend([t(160-2*i,161-2*i,1+2*i)]);}
                for i in 0..23{w.extend([c(114,160-2*i)]);}
                w.extend([t(48,49,114)]);
                w.extend_from_within(806..829);
                for i in 0..23{w.extend([c(2+2*i,1+2*i)]);}
                w.extend([c(0,47)]);
                for i in 0..23{w.extend([t(160-2*i,161-2*i,2+2*i)]);}
                w.extend([t(114,115,0)]);
                w.extend_from_within(853..877);
                w.extend_from_within(735..782);
                w.extend_from_within(877..901);
                w.extend_from_within(806..853);
                for i in 0..63{w.extend([c(0,51+i)]);}
                w.extend_from_within(0..48);
                w.extend_from_within(1043..1153);
                w.extend_from_within(158..207);
                for i in 0..63{w.extend([t(113-i,162+i,163+i)]);}
                w.extend([c(50,0),t(50,114,0),t(48,49,50),c(50,0),t(50,114,0)]);
                for i in 0..54{w.extend([c(116,224-2*i)]);}
                w.extend([t(48,49,116)]);
                w.extend_from_within(1381..1435);
                for i in 0..32{w.extend([t(223-2*i,224-2*i,51+2*i)]);}
                for i in 0..23{w.extend([t(159-2*i,160-2*i,2+2*i)]);}
                for i in 0..54{w.extend([c(115,223-2*i)]);}
                w.extend([t(48,49,115)]);
                w.extend_from_within(1545..1599);
                w.extend_from_within(548..579);
                w.extend([c(1,113)]);
                for i in 0..23{w.extend([c(3+2*i,2+2*i)]);}
                w.extend_from_within(640..671);
                for i in 0..24{w.extend([t(161-2*i,162-2*i,1+2*i)]);}
                w.extend_from_within(1654..1709);
                w.extend_from_within(1381..1490);
                w.extend_from_within(1709..1764);
                w.extend_from_within(1545..1654);
            }
            5 => { // bank, 1038 -> 1040 records
                for i in 0..33{w.extend([c(0,1+i)]);}
                w.extend([t(34,35,0)]);
                w.extend_from_within(0..33);
                for i in 0..34{w.extend([t(i,36+2*i,37+2*i)]);}
                for i in 0..33{w.extend([c(36,38+2*i)]);}
                w.extend([t(34,35,36)]);
                w.extend_from_within(101..134);
                for i in 0..34{w.extend([c(37+2*i,104+i)]);}
                w.extend_from_within(67..101);
                w.extend_from_within(168..202);
                w.extend_from_within(0..67);
                for i in 0..34{w.extend([t(i,36+2*i,104+i)]);}
                w.extend_from_within(101..168);
                w.extend([t(34,35,138)]);
                for i in 0..20{w.extend([c(139,140+i)]);}
                w.extend([t(34,35,139)]);
                w.extend_from_within(439..459);
                for i in 0..21{w.extend([t(139+i,160+2*i,161+2*i)]);}
                for i in 0..20{w.extend([c(160,162+2*i)]);}
                w.extend([t(34,35,160)]);
                w.extend_from_within(501..521);
                for i in 0..21{w.extend([c(161+2*i,202+i)]);}
                w.extend_from_within(480..501);
                w.extend_from_within(542..563);
                w.extend_from_within(439..480);
                for i in 0..21{w.extend([t(139+i,160+2*i,202+i)]);}
                w.extend_from_within(501..542);
                w.extend([t(200,222,223)]);
                for i in 0..20{w.extend([c(138,222-i),t(159-i,201-2*i,200-2*i),c(138,201-2*i),t(198-2*i,221-i,159-i)]);}
                w.extend([c(138,202),t(139,161,160),c(138,161),t(102,137,139)]);
                for i in 0..33{w.extend([t(33-i,103-2*i,102-2*i),t(100-2*i,136-i,33-i)]);}
                w.extend([t(0,37,36),t(34,35,138)]);
                for i in 0..21{w.extend([c(138,161+2*i),c(138,202+i)]);}
                for i in 0..33{w.extend([c(37,104+i),c(37,39+2*i)]);}
                w.extend([c(37,137),t(34,35,37)]);
                w.extend_from_within(903..970);
                w.extend_from_within(304..337);
                for i in 0..21{w.extend([c(0,139+i)]);}
                w.extend_from_within(303..337);
                w.extend_from_within(1071..1092);
                w.extend_from_within(202..236);
                w.extend_from_within(563..584);
                w.extend_from_within(405..438);
                for i in 0..21{w.extend([c(36,160+2*i)]);}
                w.extend_from_within(404..438);
                w.extend_from_within(1235..1256);
                w.extend_from_within(236..270);
                w.extend_from_within(584..605);
                w.extend_from_within(1147..1202);
                w.extend_from_within(1311..1366);
                w.extend_from_within(1038..1147);
                w.extend_from_within(337..371);
                w.extend_from_within(646..667);
                w.extend_from_within(1202..1311);
                w.extend([t(200,222,223)]);
                for i in 0..20{w.extend([t(159-i,201-2*i,200-2*i),t(198-2*i,221-i,159-i)]);}
                w.extend([t(139,161,160)]);
                w.extend_from_within(792..860);
                w.extend_from_within(971..1038);
                for i in 0..21{w.extend([c(37,161+2*i),c(37,202+i)]);}
                w.extend_from_within(970..1038);
                w.extend_from_within(1926..1968);
            }
            6 => { // direct, 145 -> 144 records
                w.extend([t(0,1,2),t(3,4,1),t(5,6,4),t(7,8,6),t(5,6,4),t(3,4,1),t(0,1,2)]);
                w.extend([c(9,0)]);
                for i in 0..13{w.extend([c(10+i,9+i)]);}
                w.extend([t(1,23,24),x(24)]);
                for i in 0..14{w.extend([t(23-i,24+i,22-i),t(1,22-i,25+i)]);}
                w.extend([t(9,38,0),x(0),t(0,1,39),t(1,6,2),t(0,39,6),t(1,6,2)]);
                for j in (1..6).rev(){w.push(w[j]);}
                for i in 0..16{w.extend([c(1,39-i)]);}
                w.extend([t(0,1,39)]);
                for i in 0..15{w.extend([t(1,9+i,38-i)]);}
                w.extend([c(2,3),t(1,6,2),t(0,39,6),t(1,6,2),c(2,3),t(0,40,3),t(2,4,1)]);
                w.extend([t(5,6,4),t(7,8,6),t(5,6,4),t(2,4,1),t(1,39,40),t(0,40,3),t(1,39,40)]);
                w.extend([t(9,38,0)]);
                for i in 0..14{w.extend([t(10+i,37-i,9+i)]);}
                for j in (7..21).rev(){w.push(w[j]);}
                w.extend([x(0),t(0,1,3)]);
                for j in (100..105).rev(){w.push(w[j]);}
                w.extend([t(0,1,3),c(0,40),t(1,40,2)]);
                for j in (57..62).rev(){w.push(w[j]);}
                w.extend([t(1,40,2),c(0,40)]);
                w.extend_from_within(7..54);
                w.extend([t(0,39,40)]);
                for j in (147..153).rev(){w.push(w[j]);}
                w.extend([c(2,3),t(1,40,2),c(2,3)]);
                w.extend_from_within(62..94);
                for j in (139..144).rev(){w.push(w[j]);}
                w.extend([t(1,40,3),t(0,39,40)]);
                w.extend_from_within(108..138);
                w.extend([c(0,40)]);
                for j in (243..249).rev(){w.push(w[j]);}
                w.extend([t(1,40,3),c(0,40)]);
            }
                    _=>unreachable!()
                }
                w
            })
        }
        // Precompute one observation per role. Direct observations
        // read field 0, 1 or 2. Partner observations use the XOR of
        // two controls and a previously bound role.
        type Plan36=(Vec<(u16,u16,u16)>,u64);
        fn plan36(id:usize,a:&[Rec],b:&[Rec])->&'static Plan36{
            use std::sync::OnceLock;
            static P:[OnceLock<Plan36>;7]=[const {OnceLock::new()};7];
            P[id].get_or_init(||{
                let mut seq=Vec::new();
                let mut known=[false;628];
                let mut add=|k:usize,q:u16,f:u16,seen:&mut [bool;628]|{
                    if !seen[q as usize]{seq.push((k as u16,q,f));seen[q as usize]=true;}
                };
                for (i,g) in a.iter().enumerate(){
                    if g.kind==13{add(i,g.c,2,&mut known);}
                    else{
                        add(i,g.a,0,&mut known);
                        if g.kind==8{add(i,g.b,1,&mut known);}
                    }
                }
                for last in [false,false,true]{
                    for (i,g) in a.iter().enumerate().filter(|(_,g)|g.kind==13){
                        if known[g.a as usize]{add(i,g.b,g.a+3,&mut known);}
                        else if known[g.b as usize]{add(i,g.a,g.b+3,&mut known);}
                        else if last{add(i,g.a,0,&mut known);add(i,g.b,1,&mut known);}
                    }
                }
                let count=|v:&[Rec]|v.iter().filter(|g|g.kind==13).count();
                let gain=count(a).checked_sub(count(b)).unwrap();
                assert!(gain>0 && b.len()<=a.len()+14*gain);
                assert!(b.iter().all(|&g|super::valid(g) && [g.a,g.b,g.c].iter().all(|&q|q==NONE || known[q as usize])));
                (seq,gain as u64)
            })
        }
        fn bind36(id:usize,src:&[Rec],unchanged:&[Rec],out:&mut Vec<Rec>)->Option<u64>{
            let (a,b)=word36(id).split_at(SIZE36[id]);
            let (seq,gain)=plan36(id,a,b);
            let mut map=[NONE;628];
            let mut used=[false;628];
            for &(i,role,f) in seq{
                let h=src[i as usize];
                let q=match f {0=>h.a,1=>h.b,2=>h.c,_=>h.a^h.b^map[(f-3) as usize]};
                if q>=628 || used[q as usize]{return None;}
                used[q as usize]=true;map[role as usize]=q;
            }
            let rename=|g:&Rec| {
                let f=|q:u16|map[q as usize];
                match g.kind {6=>x(f(g.a)),8=>c(f(g.a),f(g.b)),_=>t(f(g.a),f(g.b),f(g.c))}
            };
            if !a.iter().map(rename).eq(src[..a.len()].iter().copied()){return None;}
            out.extend_from_slice(unchanged);
            out.extend(b.iter().map(rename));
            Some(*gain)
        }
        #[inline(always)]
        fn mask36(w:&[Rec])->u16 {
            if w[0].kind==13 && w[1].kind==13 {
                if w[1]==w[5] && w[24].kind==6 {1}
                else if w[1]==w[5] && w[22].kind==6 {64}
                else if w[1]==w[3] && w[22].kind==6 {2}
                else {0}
            } else if w[0].kind==8 && w[0].a==w[1].a && w[0].a==w[20].a {
                if w[23].kind==13 && w[0]==w[24] {4}
                else if w[32].kind==13 && w[0]==w[33] {8}
                else if w[33].kind==13 && w[0]==w[34] {32}
                else if w[47].kind==13 && w[0]==w[48] {16}
                else {0}
            } else {0}
        }
        #[inline(never)]
        pub(super) fn run36(buf:&mut Vec<Rec>,pending:&mut Vec<Rec>,last:bool)->(u64,i64){
            if !last && pending.len()+buf.len()<138 {pending.append(buf);return (0,0);}
            if !pending.is_empty() {
                pending.append(buf);
                std::mem::swap(pending,buf);
            }
            let before=buf.len();
            let (mut i,mut from,mut saved)=(0,0,0u64);
            let mut out=Vec::new();
            'scan:while i+138<=before {
                let w=&buf[i..];
                // Test 20 starts at once. Fans have a common source.
                // A bridge has a CX chain for starts 0..10 or a common
                // mask for starts 11..19, plus a product in both cases.
                let fan=w[20].kind==8 && w[20].a==w[21].a;
                let chain=w[20].kind==8 && w[20].b==w[19].a;
                let common=w[82].kind==8 && w[82].a==w[83].a;
                if !fan && !(w[44].kind==13 && (chain || common)) {
                    i+=20;continue;
                }
                let mut mask=mask36(w);
                while mask!=0 {
                    let id=mask.trailing_zeros() as usize;
                    mask&=mask-1;
                    if w.len()<SIZE36[id]{if !last {break 'scan;} continue;}
                    if let Some(gain)=bind36(id,w,&buf[from..i],&mut out) {
                        saved+=gain;
                        i+=SIZE36[id];from=i;continue 'scan;
                    }
                }
                i+=1;
            }
            if last {i=before;}else{pending.extend_from_slice(&buf[i..]);}
            if from==0 {buf.truncate(i);}else{out.extend_from_slice(&buf[from..i]);*buf=out;}
            (saved,buf.len() as i64-i as i64)
        }

        // R37. Role numbers in these templates are local variables.
        // A match must reproduce every unconditional record under one
        // injective assignment. No offsets or wire IDs from the input
        // corpus participate in the acceptance check.
        const SIZE37:[usize;9]=[28,28,30,31,31,30,21,23,2847];
        fn word37(id:usize)->&'static [Rec]{
            use std::sync::OnceLock;
            static WORDS:[OnceLock<Vec<Rec>>;9]=[const {OnceLock::new()};9];
            WORDS[id].get_or_init(||{
                let mut w:Vec<Rec>=Vec::new();
                match id {
            0 => { // middle, 28 -> 37 records
                w.extend([x(0),t(1,2,3),t(0,3,4),c(4,2),t(2,5,6),c(4,2),t(0,3,4)]);
                w.extend([t(1,2,3),t(0,3,4),t(4,5,6),t(0,3,4),x(0),x(5),x(1)]);
                w.extend([x(0),t(0,3,1),t(2,6,3),c(4,1),t(0,3,4),c(4,1),t(1,4,5)]);
                w.extend([t(0,3,4),t(2,6,3),t(0,3,4),t(1,4,5),t(0,3,4),x(0),t(2,6,5)]);
                w.extend([c(2,6),x(0),x(5),c(5,1),t(1,6,5),c(5,1),x(5)]);
                w.extend([c(1,6),t(2,6,5)]);
                for j in (32..36).rev(){w.push(w[j]);}
                w.extend([c(5,6),t(0,6,5)]);
                for j in (32..42).rev(){w.push(w[j]);}
                w.extend([c(5,6),t(0,6,5),c(5,6),c(5,1),x(5),x(0),t(2,5,6)]);
                w.extend([t(2,6,5),c(2,5),c(2,6),x(5),x(1)]);
            }
            1 => { // first, 28 -> 33 records
                w.extend([t(0,1,2),x(0),x(3),t(1,4,5),t(3,5,6),t(0,6,2),t(3,5,6)]);
                w.extend_from_within(3..7);
                w.extend([x(3),x(0),x(4),x(3),t(3,5,4),t(1,2,5),c(6,4)]);
                w.extend([t(3,5,6),c(6,4),t(4,6,0),t(3,5,6),t(1,2,5),t(3,5,6),t(4,6,0)]);
                w.extend([t(3,5,6),x(3),t(1,2,0),x(3),c(0,4),t(2,4,0),c(0,4)]);
                w.extend([c(2,4),t(1,4,0)]);
                for j in (29..33).rev(){w.push(w[j]);}
                w.extend([c(0,2),c(0,4),t(2,3,0)]);
                for j in (29..40).rev(){w.push(w[j]);}
                for j in (38..43).rev(){w.push(w[j]);}
                w.extend([x(3),t(0,1,2),t(1,2,0),x(4)]);
            }
            2 => { // last, 30 -> 36 records
                w.extend([x(0),t(1,2,3),t(0,3,4),c(4,2),t(2,5,6),c(4,2),t(0,3,4)]);
                w.extend([t(1,2,3),t(0,3,4),t(4,5,6),t(0,3,4),x(0),x(5),x(1)]);
                w.extend([t(1,3,5),t(2,6,3),t(1,3,5),t(2,6,1),t(0,3,4),t(1,4,5),t(0,3,4)]);
                w.extend([t(2,6,3),t(0,3,4),t(1,4,5),t(0,3,4),x(1),t(2,6,3),t(0,3,1)]);
                w.extend([t(2,6,3),t(0,3,1),c(2,6),x(0),x(5),c(5,1),t(1,6,5)]);
                w.extend([c(5,1),x(5),c(1,6),t(2,6,5)]);
                for j in (34..38).rev(){w.push(w[j]);}
                w.extend([c(5,6),t(0,6,5)]);
                for j in (34..44).rev(){w.push(w[j]);}
                w.extend([c(5,6),t(0,6,5),c(5,6),c(5,1),x(5),x(0),t(2,5,6)]);
                w.extend([t(2,6,5),c(2,5),c(2,6),x(5)]);
            }
            3 => { // inverse, 31 -> 36 records
                w.extend([t(0,1,2),t(3,4,0),c(5,2),t(0,1,5),c(5,2),t(2,5,6),t(0,1,5)]);
                w.extend([t(3,4,0),t(0,1,5),t(2,5,6),t(0,1,5),t(3,4,2),t(0,2,6),t(3,4,0)]);
                w.extend([t(0,2,6),t(3,4,0),x(2),x(6),x(1),t(0,1,5),t(5,6,4)]);
                w.extend([t(0,1,5),t(2,3,0),t(0,1,5),c(5,3),t(3,6,4),c(5,3),t(0,1,5)]);
                w.extend([t(2,3,0),x(1),c(3,4),x(2),x(6),c(3,4),c(3,6)]);
                w.extend([t(3,4,6),t(3,6,4),x(1),x(6),c(6,2),c(6,4),t(1,4,6)]);
                w.extend([c(6,4),t(2,4,6),c(6,2),x(6),c(2,4),t(3,4,6)]);
                for j in (40..47).rev(){w.push(w[j]);}
                for j in (43..52).rev(){w.push(w[j]);}
                w.extend([c(6,2),x(6),x(1)]);
            }
            4 => { // flip, 31 -> 36 records
                w.extend([t(0,1,2),t(3,4,0),c(2,5),t(0,1,2),c(2,5),t(2,5,6),t(0,1,5)]);
                w.extend([t(3,4,0),t(0,1,5),t(2,5,6),t(0,1,5),t(3,4,2),t(0,2,6),t(3,4,0)]);
                w.extend([t(0,2,6),t(3,4,0),x(2),x(6),x(1),t(0,1,5),t(5,6,4)]);
                w.extend([t(0,1,5),t(2,3,0),t(0,1,5),c(5,3),t(3,6,4),c(5,3),t(0,1,5)]);
                w.extend([t(2,3,0),x(1),c(3,4),x(6),x(2),c(3,4),c(3,6)]);
                w.extend([t(3,4,6),t(3,6,4),x(1),x(6),c(6,2),c(6,4),t(1,4,6)]);
                w.extend([c(6,4),c(6,2),x(6),c(2,6),t(4,6,2),c(2,6),t(2,3,6)]);
                for j in (38..48).rev(){w.push(w[j]);}
                for j in (45..52).rev(){w.push(w[j]);}
                w.extend([x(1)]);
            }
            5 => { // boundary, 30 -> 27 records
                w.extend([t(0,1,2),t(3,4,0),c(5,2),t(0,1,5),c(5,2),t(2,5,6),t(0,1,5)]);
                w.extend([t(3,4,0),t(0,1,5),t(2,5,6),t(0,1,5),t(3,4,2),t(0,2,6),t(3,4,0)]);
                w.extend([t(0,2,6),t(3,4,0),x(2),x(6),x(1),t(0,1,5),t(5,6,3)]);
                w.extend([t(0,1,5),t(2,4,0)]);
                w.extend_from_within(19..23);
                w.extend([x(1),x(6),t(4,6,3),x(2),t(3,4,6),t(4,6,3),x(1)]);
                w.extend([c(6,2),c(6,3),t(1,3,6),c(6,3),t(2,3,6),c(6,2),c(2,3)]);
                w.extend([t(3,4,6)]);
                for j in (35..41).rev(){w.push(w[j]);}
                for j in (38..45).rev(){w.push(w[j]);}
                w.extend([c(6,2),x(1)]);
            }
            6 => { // left, 21 -> 11 records
                w.extend([t(0,1,2),t(3,4,1),t(5,6,4),t(3,4,1),t(0,1,7),c(2,7)]);
                for j in (0..4).rev(){w.push(w[j]);}
                w.extend([c(7,0),c(2,0),c(2,7),t(4,7,1),t(0,1,3),t(4,7,1),t(5,6,4)]);
                w.extend_from_within(13..17);
                w.extend([c(7,3),t(0,3,7),c(7,3),t(5,6,4),t(4,7,3),t(5,6,4),t(4,7,3)]);
                w.extend([c(7,3),t(0,3,7),c(7,3),c(7,0)]);
            }
            7 => { // right, 23 -> 12 records
                w.extend([t(0,1,2),t(3,4,1),t(5,6,4),t(3,4,1),t(0,1,7),c(2,7)]);
                for j in (0..4).rev(){w.push(w[j]);}
                w.extend([c(7,0),c(7,3),c(2,0),c(2,3),c(2,7),t(4,7,1),t(0,1,3)]);
                w.extend([t(4,7,1),t(5,6,4)]);
                w.extend_from_within(15..19);
                w.extend([c(7,3),t(0,3,7),c(7,3),t(5,6,4),t(4,7,3),t(5,6,4),t(4,7,3)]);
                w.extend([c(7,3),t(0,3,7),c(7,3),c(7,3),c(7,0)]);
            }
            8 => { // tensor, 2847 -> 3091 records
                w.extend([t(0,1,2),c(2,3),c(2,4),c(2,5),c(6,3),c(6,4),c(6,2)]);
                w.extend([t(1,7,6),c(6,2),c(6,5),c(6,8),t(1,9,6),c(6,3),c(6,4)]);
                w.extend([c(6,5),c(6,10),c(6,8),c(1,3),c(1,6),c(11,1),t(11,12,1)]);
                w.extend([c(13,11),c(14,13),t(14,15,11),t(11,12,1),c(16,5),c(16,10),c(16,8)]);
                w.extend([c(16,6),t(0,1,16),c(16,4),c(16,10),c(16,6),t(1,7,16),c(16,5)]);
                w.extend([c(16,8),c(16,4),t(1,9,16),c(16,4),c(11,1),c(11,16),c(11,3)]);
                w.extend([c(11,17),c(10,3),t(0,1,10),c(10,3),c(6,3),c(6,4),c(6,10)]);
                w.extend([c(6,8),t(1,7,6),c(6,8),c(6,5)]);
                w.extend_from_within(11..16);
                w.extend([c(1,3),c(1,10),c(1,8),c(11,1),c(13,11),c(13,2),t(12,13,1)]);
                w.extend([c(16,6),c(16,18),c(16,17),t(0,1,16),c(16,6),c(16,18),c(16,17)]);
                w.extend([c(6,4),c(6,5),c(6,2),c(6,10),t(1,7,6),c(6,5),c(6,10)]);
                w.extend([c(6,8),t(1,9,6),c(6,8),c(1,5),c(1,6),c(11,1),c(11,18)]);
                w.extend([c(11,10),c(8,5),c(8,10),t(0,1,8),c(8,5),c(8,10),c(16,2)]);
                w.extend([c(16,8),t(1,7,16),c(16,2),c(16,8),c(6,5),c(6,10),t(1,9,6)]);
                w.extend([c(6,5),c(6,2),c(1,4),c(1,16),c(1,3),c(11,1),t(11,12,1)]);
                w.extend([c(13,11),t(13,15,11),c(14,13),c(19,14),t(19,20,13),t(13,15,11),t(11,12,1)]);
                w.extend([c(8,2),t(0,1,8),c(8,2),c(16,5),c(16,10),c(16,8),c(16,17)]);
                w.extend([t(1,7,16),c(16,3),c(16,10),c(16,17),c(6,8),t(1,9,6),c(6,4)]);
                w.extend([c(6,10)]);
                w.extend_from_within(81..85);
                w.extend([c(11,4),c(11,17),c(11,18),c(11,8),c(16,4),c(16,2),c(16,6)]);
                w.extend([t(0,1,16),c(16,5),c(16,8),c(16,6),c(6,3),c(6,2)]);
                w.extend_from_within(48..52);
                w.extend([c(6,4),t(1,9,6),c(6,3),c(6,4),c(6,2),c(6,10),c(1,3)]);
                w.extend([c(1,16),c(11,1),c(13,11),t(12,13,1),c(16,3),c(16,10),c(16,6)]);
                w.extend([t(0,1,16),c(16,3),c(16,2),c(16,6),c(16,8),t(1,7,16),c(16,4)]);
                w.extend([c(16,10),c(16,8),c(16,3),c(16,2),t(1,9,16),c(1,8),c(1,6)]);
                w.extend([c(1,16),c(1,3),c(11,1),c(11,2),c(8,3),c(8,2),t(0,1,8)]);
                w.extend([c(8,3),c(8,2),c(16,4)]);
                w.extend_from_within(118..123);
                w.extend([c(16,2),c(16,17),c(6,4),c(6,5),c(6,10),t(1,9,6),c(6,4)]);
                w.extend([c(6,5),c(6,10),c(1,4),c(1,5),c(1,8),c(1,17)]);
                w.extend_from_within(19..25);
                w.extend([c(17,8),c(17,18),t(0,1,17),c(17,8),c(17,18),c(16,5),c(16,18)]);
                w.extend([c(16,17),t(1,7,16),c(16,4),c(16,5),c(16,10),c(16,8),c(16,3)]);
                w.extend([t(1,9,16),c(16,3),c(16,18),c(16,17),c(1,5),c(1,8),c(11,1)]);
                w.extend([c(11,18),c(16,5)]);
                w.extend_from_within(138..142);
                w.extend([c(16,2),c(16,6)]);
                w.extend_from_within(152..156);
                w.extend([t(1,7,6),c(6,4),c(6,5),c(6,8),t(1,9,6),c(6,5),c(6,10)]);
                w.extend([c(6,8),c(1,4),c(1,6)]);
                w.extend_from_within(157..161);
                w.extend([c(8,10),t(0,1,8),c(8,10),c(16,8),t(1,7,16),c(16,8),c(6,8)]);
                w.extend([t(1,9,6),c(6,2),c(6,8),c(1,6),c(1,18),c(1,17),c(1,16)]);
                w.extend([c(11,1),c(11,4),c(8,2),t(0,1,8),c(8,2),c(16,2),c(16,10)]);
                w.extend([c(16,8),t(1,7,16),c(16,2),c(6,10),t(1,9,6),c(6,3),c(6,10)]);
                w.extend([c(1,3),c(1,2),c(1,16),c(1,10)]);
                w.extend_from_within(105..110);
                w.extend([t(14,20,13),c(19,14),t(19,21,14),c(22,19),c(23,22),t(23,24,19),t(19,21,14)]);
                w.extend([t(14,20,13),t(13,15,11),t(11,12,1),c(17,3),c(17,4),c(17,8),c(17,18)]);
                w.extend([t(0,1,17)]);
                w.extend_from_within(306..310);
                w.extend_from_within(217..221);
                w.extend_from_within(223..230);
                w.extend([c(11,1),c(11,18),c(11,6),c(11,8),c(11,5),c(17,4),c(17,2)]);
                w.extend([c(17,8),t(0,1,17),c(17,4),c(17,2),c(17,8),c(16,2)]);
                w.extend_from_within(188..192);
                w.extend([c(16,8),c(16,3),t(1,9,16),c(16,5),c(16,17),c(1,4),c(1,2)]);
                w.extend([c(1,17),c(11,1),c(13,11),t(12,13,1),c(16,4),c(16,6),t(0,1,16)]);
                w.extend([c(16,3),c(16,10),c(16,6),c(17,3),c(17,5),c(17,18),t(1,7,17)]);
                w.extend([c(17,3),c(17,5),c(17,18),t(1,9,16),c(16,2),c(1,6),c(1,16)]);
                w.extend([c(11,1),c(11,4),c(11,10),c(16,10),c(16,6),c(16,17),t(0,1,16)]);
                w.extend([c(16,10),c(16,6),c(16,17),c(16,3),c(16,2),c(16,8),t(1,7,16)]);
                w.extend([c(16,3)]);
                w.extend_from_within(144..148);
                w.extend([t(1,9,6)]);
                w.extend_from_within(386..390);
                w.extend([c(1,3),c(1,6),c(1,17),c(1,16),c(1,8)]);
                w.extend_from_within(206..212);
                w.extend([c(17,3),c(17,8),t(0,1,17),c(17,3),c(17,8),c(16,5),c(16,10)]);
                w.extend([c(16,17),t(1,7,16),c(16,5),c(16,2)]);
                w.extend_from_within(319..324);
                w.extend([c(16,4),c(16,17),c(1,8),c(1,18),c(1,17),c(11,1),c(11,10)]);
                w.extend([c(11,4),c(16,8),c(16,6),t(0,1,16),c(16,8),c(16,6),c(17,3)]);
                w.extend([c(17,5),c(17,2)]);
                w.extend_from_within(362..366);
                w.extend([c(17,2),c(17,18),c(16,3),c(16,4),c(16,5),c(16,2),c(16,10)]);
                w.extend([t(1,9,16),c(16,3),c(16,4),c(16,2),c(1,16),c(1,5),c(11,1)]);
                w.extend([c(13,11),c(13,5),t(12,13,1),c(16,8)]);
                w.extend_from_within(65..69);
                w.extend_from_within(25..29);
                w.extend([c(16,17),c(17,3),c(17,5),c(17,8),c(17,6)]);
                w.extend_from_within(438..442);
                w.extend([c(17,8),c(17,6),c(17,18),c(16,3),c(16,4),c(16,2),c(16,17)]);
                w.extend([t(1,9,16),c(16,4),c(16,18),c(16,17),c(1,4),c(1,2),c(1,6)]);
                w.extend([c(11,1),c(11,18),c(17,5),c(17,2),c(17,8),t(0,1,17),c(17,5)]);
                w.extend([c(17,2),c(17,8),c(16,5),c(16,10),c(16,8),t(1,7,16),c(16,3)]);
                w.extend([c(16,2)]);
                w.extend_from_within(35..39);
                w.extend([c(16,10),c(1,3),c(1,8),c(1,17),c(1,16),c(1,5)]);
                w.extend_from_within(105..114);
                w.extend([c(8,3),c(8,4),c(8,5),c(8,2),c(8,10),t(0,1,8)]);
                w.extend_from_within(525..530);
                w.extend([c(17,4),c(17,8),c(17,6),t(1,7,17),c(17,4),c(17,8),t(1,9,16)]);
                w.extend([c(1,2)]);
                w.extend_from_within(513..517);
                w.extend([c(11,10),c(18,4),c(18,10),c(18,8),t(0,1,18),c(18,4),c(18,10)]);
                w.extend([c(18,8),c(17,5),c(17,2),t(1,7,17),c(17,5),c(17,2),c(17,6)]);
                w.extend([c(16,10),c(16,17),t(1,9,16),c(16,5),c(16,10),c(16,17),c(1,3)]);
                w.extend_from_within(424..428);
                w.extend([c(13,11),t(12,13,1),c(18,6),t(0,1,18),c(18,6),c(17,5),c(17,8)]);
                w.extend([c(17,6),t(1,7,17),c(17,5),c(17,8),c(17,6),c(16,2),c(16,17)]);
                w.extend([t(1,9,16),c(16,2),c(16,17),c(1,4),c(1,17),c(11,1),c(11,6)]);
                w.extend([c(18,2),c(18,8),t(0,1,18),c(17,5),c(17,2),c(17,10)]);
                w.extend_from_within(579..583);
                w.extend_from_within(598..602);
                w.extend([c(16,10),c(16,17),t(1,9,16),c(16,10),c(16,17),c(1,18)]);
                w.extend_from_within(205..212);
                w.extend([c(18,10),c(18,6),t(0,1,18),c(18,2),c(18,10),c(18,6),c(17,6)]);
                w.extend([t(1,7,17),c(17,6),c(16,17),t(1,9,16),c(16,17),c(1,10),c(1,8)]);
                w.extend([c(1,17),c(11,1),c(18,5),t(0,1,18),c(18,5),c(18,8),c(17,5)]);
                w.extend([c(17,2)]);
                w.extend_from_within(601..605);
                w.extend([c(17,6),c(16,5),c(16,2)]);
                w.extend_from_within(562..568);
                w.extend([c(1,5)]);
                w.extend_from_within(570..578);
                w.extend([c(17,4),c(17,5)]);
                w.extend_from_within(599..603);
                w.extend_from_within(665..670);
                w.extend([c(16,17),t(1,9,16),c(16,17),c(1,4),c(1,2),c(1,8),c(1,17)]);
                w.extend([c(11,1),c(11,6),c(18,5),c(18,10),c(18,8),t(0,1,18),c(18,5)]);
                w.extend([c(18,10),c(18,8),c(17,3),c(17,4),c(17,2),c(17,8),c(17,6)]);
                w.extend([t(1,7,17)]);
                w.extend_from_within(692..697);
                w.extend([c(16,5),c(16,10),c(16,17),t(1,9,16),c(16,2),c(16,10),c(1,3)]);
                w.extend([c(1,5),c(1,10)]);
                w.extend_from_within(613..618);
                w.extend_from_within(294..298);
                w.extend([c(22,19),t(21,22,14),t(14,20,13),t(13,15,11),t(11,12,1),c(16,3),c(16,18)]);
                w.extend([t(0,1,16),c(16,3),c(16,18),c(16,17)]);
                w.extend_from_within(536..540);
                w.extend([c(17,8),c(16,4),t(1,9,16)]);
                w.extend_from_within(544..548);
                w.extend([c(11,4)]);
                w.extend_from_within(182..187);
                w.extend([c(17,2),c(17,10),c(17,8),t(1,7,17),c(16,2),c(16,10),t(1,9,16)]);
                w.extend([c(16,5),c(16,10),c(1,3),c(1,18),c(1,17),c(1,10),c(1,16)]);
                w.extend([c(1,2),c(11,1),c(13,11),t(12,13,1),c(18,3),c(18,5),c(18,8)]);
                w.extend([t(0,1,18),c(18,3),c(18,5),c(18,8)]);
                w.extend_from_within(360..365);
                w.extend([c(17,4)]);
                w.extend_from_within(603..608);
                w.extend([c(17,18),c(16,3),c(16,18),c(16,17),t(1,9,16),c(16,2),c(16,18)]);
                w.extend([c(16,17),c(1,10),c(1,8),c(1,18),c(11,1),c(11,6),c(11,5)]);
                w.extend([c(11,3)]);
                w.extend_from_within(525..536);
                w.extend([c(17,3),c(17,2),c(17,18),t(1,7,17),c(17,2),c(17,18),c(16,10)]);
                w.extend([t(1,9,16),c(16,10),c(1,8),c(1,16),c(1,4)]);
                w.extend_from_within(104..108);
                w.extend([c(14,13),t(14,15,11),t(11,12,1),c(18,3),c(18,4),c(18,5),c(18,2)]);
                w.extend([c(18,10),c(18,8),t(0,1,18)]);
                w.extend_from_within(830..836);
                w.extend([c(17,6),t(1,7,17),c(17,3),c(17,6),c(16,17),t(1,9,16),c(1,3)]);
                w.extend([c(1,5),c(1,10),c(1,17),c(11,1),c(11,18),c(11,2)]);
                w.extend_from_within(415..419);
                w.extend([c(16,6),c(16,18),t(0,1,16),c(16,3)]);
                w.extend_from_within(465..469);
                w.extend([t(1,7,16),c(16,5),c(16,2),c(17,3),c(17,5),c(17,2),c(17,10)]);
                w.extend([c(17,6),c(17,18),t(1,9,17),c(17,6),c(17,18),c(1,6),c(11,1)]);
                w.extend([c(13,11),c(13,8),t(12,13,1),c(17,8),t(0,1,17)]);
                w.extend_from_within(871..875);
                w.extend([c(17,8),c(16,3),c(16,6),c(16,17),t(1,7,16),c(16,3),c(16,6)]);
                w.extend([c(16,18),c(16,17),c(16,5),c(16,2),t(1,9,16),c(16,4),c(1,4)]);
                w.extend([c(1,16),c(1,2),c(11,1),c(11,10),c(11,6)]);
                w.extend_from_within(831..837);
                w.extend_from_within(910..915);
                w.extend([c(16,17),t(1,7,16),c(16,2),c(16,17),c(17,3),c(17,10),c(17,6)]);
                w.extend([t(1,9,17),c(17,3),c(17,6),c(1,18)]);
                w.extend_from_within(513..525);
                w.extend([c(17,4),c(17,5),c(17,2),c(17,8),c(17,18),t(0,1,17)]);
                w.extend_from_within(779..784);
                w.extend([c(17,18),c(16,18),t(1,7,16),c(16,3),c(16,17),t(1,9,16),c(16,17)]);
                w.extend([c(1,3),c(1,8),c(1,6),c(1,18),c(11,1),c(11,10),c(11,2)]);
                w.extend([c(17,3),c(17,4),c(17,10),c(17,8),t(0,1,17)]);
                w.extend_from_within(969..973);
                w.extend([c(16,4)]);
                w.extend_from_within(857..861);
                w.extend_from_within(503..507);
                w.extend([c(16,6),c(16,18),c(16,17),t(1,9,16),c(16,4),c(16,5),c(16,10)]);
                w.extend([c(16,17),c(1,4),c(1,5)]);
                w.extend_from_within(658..662);
                w.extend([c(17,8),c(17,6),c(17,18),t(0,1,17),c(17,8),c(17,6),c(17,18)]);
                w.extend([c(16,6),c(16,18),t(1,7,16),c(16,4),c(16,5),c(16,2),c(16,17)]);
                w.extend([t(1,9,16),c(16,6),c(16,17),c(1,4),c(1,5),c(1,2),c(11,1)]);
                w.extend([c(11,6),c(17,3),c(17,4),c(17,5)]);
                w.extend_from_within(972..976);
                w.extend([c(17,5),c(17,8),c(16,3),t(1,7,16),c(16,4),c(16,5),c(16,18)]);
                w.extend([c(16,10),c(16,17),t(1,9,16),c(16,3),c(16,2),c(16,10),c(16,17)]);
                w.extend([c(1,3)]);
                w.extend_from_within(711..717);
                w.extend([c(14,13),t(14,15,11),t(11,12,1),c(17,10),c(17,8),c(17,18),t(0,1,17)]);
                w.extend([c(17,10),c(17,8),c(17,18),c(16,4),c(16,5)]);
                w.extend_from_within(1009..1013);
                w.extend([c(16,3),c(16,17),t(1,9,16),c(16,3),c(16,18),c(1,3),c(1,8)]);
                w.extend([c(1,18),c(11,1),c(11,4),c(18,3),c(18,5),c(18,10),c(18,8)]);
                w.extend([c(18,6),t(0,1,18)]);
                w.extend_from_within(1077..1082);
                w.extend([c(16,4),c(16,2),t(1,7,16),c(16,4),c(16,2),c(16,17)]);
                w.extend_from_within(698..703);
                w.extend([t(1,9,17)]);
                w.extend_from_within(1094..1099);
                w.extend([c(1,17)]);
                w.extend_from_within(255..259);
                w.extend([c(16,5),c(16,6),c(16,17),t(0,1,16),c(16,5),c(16,3),c(16,4)]);
                w.extend([c(16,18),t(1,7,16),c(16,4),c(16,6),c(16,18),c(16,17),c(16,2)]);
                w.extend([t(1,9,16),c(16,3),c(1,3),c(1,10),c(1,6),c(1,16),c(11,1)]);
                w.extend([c(11,5),c(6,3),c(6,8),t(0,1,6),c(6,3),c(6,8),c(16,4)]);
                w.extend_from_within(1008..1012);
                w.extend([c(16,2),c(16,18)]);
                w.extend_from_within(974..978);
                w.extend([c(17,18),t(1,9,17)]);
                w.extend_from_within(1144..1149);
                w.extend([c(1,4),c(1,2),c(1,8)]);
                w.extend_from_within(18..22);
                w.extend_from_within(294..300);
                w.extend([t(22,24,19),c(23,22),x(23),c(25,22),t(22,24,19)]);
                w.extend_from_within(302..306);
                w.extend([c(16,5),c(16,17),t(0,1,16),c(16,17),c(18,3),c(18,2),c(18,10)]);
                w.extend([c(18,8),c(18,6),t(1,7,18),c(18,10),c(17,3),c(17,4)]);
                w.extend_from_within(781..785);
                w.extend([t(1,9,17),c(17,2),c(1,18),c(1,17),c(1,6)]);
                w.extend_from_within(545..549);
                w.extend([c(16,4),t(0,1,16),c(16,4),c(18,4),c(18,5),t(1,7,18)]);
                w.extend_from_within(837..841);
                w.extend([c(18,8),c(18,6)]);
                w.extend_from_within(1149..1154);
                w.extend([c(17,6),c(1,4)]);
                w.extend_from_within(569..575);
                w.extend_from_within(66..72);
                w.extend_from_within(1083..1088);
                w.extend([t(1,7,18)]);
                w.extend_from_within(1234..1239);
                w.extend_from_within(778..786);
                w.extend([t(1,9,17),c(17,3),c(17,2),c(17,6),c(1,4),c(1,10),c(1,16)]);
                w.extend([c(11,1),c(11,18),c(6,4),c(6,8),t(0,1,6),c(6,4),c(6,8)]);
                w.extend([c(16,3),c(16,2),c(16,18),t(1,7,16),c(16,2),c(16,18),c(17,6)]);
                w.extend([t(1,9,17)]);
                w.extend_from_within(1249..1253);
                w.extend([c(1,3),c(1,5)]);
                w.extend_from_within(399..406);
                w.extend([c(6,3),t(0,1,6),c(6,3),c(18,4),c(18,6),t(1,7,18),c(18,4)]);
                w.extend([c(18,6),c(17,6),c(17,18),t(1,9,17),c(17,4),c(17,5),c(17,6)]);
                w.extend([c(17,18),c(1,18),c(11,1),c(16,4),c(16,8),c(16,6),c(16,17)]);
                w.extend([t(0,1,16),c(16,3),c(16,4),c(16,5),c(16,8),c(16,6),c(16,17)]);
                w.extend([c(18,4),c(18,2),c(18,8),t(1,7,18),c(18,4),c(18,2),c(18,8)]);
                w.extend([c(17,5),c(17,10),c(17,6),t(1,9,17),c(17,10),c(1,3),c(1,2)]);
                w.extend([c(1,10),c(1,8),c(1,17)]);
                w.extend_from_within(254..258);
                w.extend([c(13,6),c(13,5),t(12,13,1),c(8,3),c(8,4),t(0,1,8),c(8,3)]);
                w.extend([c(8,4),c(18,5),c(18,8),t(1,7,18),c(18,8),c(17,2),c(17,8)]);
                w.extend([t(1,9,17),c(17,8),c(1,4),c(1,8),c(1,17),c(11,1),c(11,16)]);
                w.extend([c(11,10),c(8,4),c(8,5),c(8,10),t(0,1,8),c(8,4),c(8,5)]);
                w.extend([c(8,10),c(18,4),c(18,2),c(18,10),c(18,8),t(1,7,18)]);
                w.extend_from_within(1210..1214);
                w.extend([c(17,4),c(17,10),t(1,9,17),c(17,4),c(17,5),c(17,2),c(1,2)]);
                w.extend([c(1,17),c(1,6)]);
                w.extend_from_within(290..296);
                w.extend_from_within(940..944);
                w.extend([c(8,10),t(0,1,8),c(8,10),c(18,8),t(1,7,18),c(18,10),c(18,8)]);
                w.extend([c(17,8),t(1,9,17),c(17,8),c(1,5),c(1,17),c(11,1),c(11,16)]);
                w.extend([c(11,6),c(8,4),c(8,5),t(0,1,8),c(8,4),c(8,5),c(18,2)]);
                w.extend([c(18,8),t(1,7,18),c(18,2),c(17,2),t(1,9,17),c(17,10),c(1,4)]);
                w.extend([c(1,8),c(1,17),c(1,6)]);
                w.extend_from_within(763..767);
                w.extend([t(0,1,8),c(18,3)]);
                w.extend_from_within(1206..1212);
                w.extend([c(18,8),c(17,8),t(1,9,17),c(17,2),c(17,8),c(17,6),c(1,3)]);
                w.extend([c(1,17),c(1,16),c(11,1),c(11,8),c(16,3),c(16,4),c(16,2)]);
                w.extend([c(16,10)]);
                w.extend_from_within(460..464);
                w.extend([c(16,4),c(16,2),c(16,18),c(16,5),t(1,7,16),c(16,5),c(16,6)]);
                w.extend([c(16,17),c(16,4),c(16,8),c(16,18),t(1,9,16),c(16,18),c(1,18)]);
                w.extend_from_within(1282..1286);
                w.extend([c(14,2)]);
                w.extend_from_within(1286..1291);
                w.extend([c(18,3),c(18,4),c(18,6),t(1,7,18),c(18,3),c(18,4)]);
                w.extend_from_within(1244..1248);
                w.extend_from_within(1251..1255);
                w.extend([c(17,18),c(1,18),c(11,1),c(11,3),t(0,1,16),c(16,4),c(18,4)]);
                w.extend([c(18,2),c(18,6),t(1,7,18),c(18,4),c(18,2),c(18,6),c(17,2)]);
                w.extend([c(17,10)]);
                w.extend_from_within(1297..1301);
                w.extend_from_within(873..877);
                w.extend([c(1,4),c(1,18),c(1,16),c(1,8),c(1,10),c(11,1),c(13,11)]);
                w.extend([c(13,6),t(12,13,1)]);
                for i in 0..4{w.extend([c(18,3+i)]);}
                w.extend_from_within(836..840);
                w.extend([c(18,6),c(16,2),c(16,18)]);
                w.extend_from_within(120..124);
                w.extend([c(16,8),c(16,18),c(16,17),c(17,5),c(17,2),c(17,6),t(1,9,17)]);
                w.extend([c(17,5),c(17,2),c(17,6),c(11,1),c(11,17),c(11,18),c(11,5)]);
                w.extend([c(16,6),t(0,1,16),c(16,2),c(16,6),c(16,3),c(16,5),c(16,10)]);
                w.extend([c(16,8),c(16,18),t(1,7,16),c(16,10),c(16,18),c(16,4),c(16,17)]);
                w.extend([t(1,9,16),c(16,8),c(1,16),c(1,17),c(1,5)]);
                w.extend_from_within(822..827);
                w.extend_from_within(717..726);
                w.extend([c(18,3),c(18,2),c(18,10),c(18,6),t(0,1,18)]);
                w.extend_from_within(1588..1592);
                w.extend([c(16,2),c(16,10),c(16,6),t(1,7,16),c(16,3),c(16,5),c(16,2)]);
                w.extend([c(16,10),c(16,6),c(16,17),c(17,4),c(17,8),c(17,18),t(1,9,17)]);
                w.extend([c(17,18),c(11,1),c(11,4),c(11,8),c(11,2),c(16,8),t(0,1,16)]);
                w.extend([c(18,3),c(18,2),c(18,8),t(1,7,18),c(18,3),c(18,2),c(18,8)]);
                w.extend([c(17,3)]);
                w.extend_from_within(1507..1511);
                w.extend_from_within(1188..1193);
                w.extend([c(17,18),c(1,3),c(1,16),c(1,8)]);
                w.extend_from_within(158..162);
                w.extend([c(16,5),c(16,6),t(0,1,16),c(16,3)]);
                w.extend_from_within(1062..1066);
                w.extend([c(16,6),c(16,18),c(16,3)]);
                w.extend_from_within(1012..1016);
                w.extend([c(16,3),c(16,5),c(1,16),c(11,1),c(11,6),t(0,1,18),c(16,4)]);
                w.extend([c(16,6),t(1,7,16),c(16,2)]);
                w.extend_from_within(467..471);
                w.extend_from_within(874..878);
                w.extend_from_within(1670..1675);
                w.extend([c(1,3),c(1,2),c(1,8)]);
                w.extend_from_within(1469..1474);
                w.extend([t(14,15,11),t(11,12,1),c(16,3),c(16,5),c(16,10)]);
                w.extend_from_within(1308..1312);
                w.extend([c(16,18),t(1,7,16),c(16,5),c(16,17)]);
                for j in (418..422).rev(){w.push(w[j]);}
                w.extend([c(16,18),c(1,4)]);
                w.extend_from_within(425..429);
                w.extend([c(11,2),c(17,4)]);
                w.extend_from_within(1677..1681);
                w.extend([t(0,1,17)]);
                w.extend_from_within(1713..1718);
                w.extend([c(16,4),c(16,5),c(16,2),c(16,6)]);
                w.extend_from_within(219..224);
                w.extend([c(16,17),c(16,3),c(16,18),t(1,9,16),c(16,3),c(16,2),c(1,5)]);
                w.extend_from_within(1638..1642);
                w.extend([c(17,8),c(17,6),t(0,1,17),c(17,8),c(17,6),c(16,8),c(16,17)]);
                w.extend([t(1,7,16),c(16,17),c(16,3),c(16,2),t(1,9,16),c(16,3),c(16,2)]);
                w.extend([c(16,8),c(16,18),c(1,2),c(1,10),c(1,8),c(1,6),c(1,17)]);
                w.extend([c(11,1),c(11,5)]);
                w.extend_from_within(1631..1636);
                w.extend([t(0,1,17)]);
                w.extend_from_within(1767..1772);
                w.extend_from_within(411..415);
                w.extend_from_within(378..382);
                w.extend([c(16,8),c(16,18),t(1,9,16),c(16,3),c(16,8),c(1,4)]);
                w.extend_from_within(1684..1688);
                w.extend_from_within(1388..1394);
                w.extend_from_within(1113..1117);
                w.extend_from_within(338..343);
                w.extend([c(16,2),c(16,8),c(16,17),c(17,3),c(17,6),t(1,9,17),c(17,6)]);
                w.extend([c(1,17),c(11,1),c(11,6),c(11,5),t(0,1,16),c(16,3),c(16,10)]);
                w.extend_from_within(1511..1515);
                w.extend_from_within(777..783);
                w.extend([c(16,2),c(16,6),c(16,17),t(1,9,16),c(16,2),c(1,10),c(1,16)]);
                w.extend([c(1,17),c(1,4),c(11,1),c(13,11),c(13,18),t(12,13,1),c(16,5)]);
                w.extend([t(0,1,16),c(16,5),c(16,17),c(16,3)]);
                w.extend_from_within(501..505);
                w.extend_from_within(358..362);
                w.extend([c(17,2),c(17,6),t(1,9,17),c(17,2)]);
                w.extend_from_within(1444..1448);
                w.extend([c(11,10),c(11,4)]);
                w.extend_from_within(885..889);
                w.extend([c(17,8),c(17,6),c(16,5),c(16,2),c(16,17)]);
                w.extend_from_within(1699..1703);
                w.extend_from_within(448..452);
                w.extend([c(16,8),c(1,5),c(1,6)]);
                w.extend_from_within(1047..1054);
                w.extend([c(16,5),t(0,1,16),c(16,5),c(17,3),c(17,2),c(17,10),c(17,3)]);
                w.extend([c(17,2),c(17,10),c(16,3),c(16,4),c(16,6),c(16,17)]);
                w.extend_from_within(449..453);
                for j in (396..400).rev(){w.push(w[j]);}
                w.extend([c(11,1),c(11,18),c(11,2),c(16,8)]);
                w.extend_from_within(377..381);
                w.extend([c(17,3),c(17,2),c(17,10),t(7,11,17),c(17,2),c(16,3),c(16,4)]);
                w.extend([c(16,2)]);
                w.extend_from_within(1911..1915);
                w.extend([c(11,1),c(13,11),c(13,10),c(13,4)]);
                w.extend_from_within(1847..1851);
                w.extend([c(16,18),c(17,5)]);
                w.extend_from_within(472..477);
                w.extend([c(17,10)]);
                w.extend_from_within(478..486);
                w.extend([c(16,8),c(16,17),c(1,5),c(1,8)]);
                w.extend_from_within(270..274);
                w.extend([c(11,3),c(16,5),c(16,6),c(16,18),t(0,1,16),c(16,2)]);
                w.extend_from_within(187..193);
                w.extend([c(16,4),c(16,6),c(16,17),c(17,3),c(17,4),c(17,10),c(17,6)]);
                w.extend([t(1,9,17),c(17,6),c(1,6),c(1,17)]);
                w.extend_from_within(1574..1583);
                w.extend_from_within(298..306);
                w.extend([c(6,10),c(6,8),t(0,1,6),c(6,10),c(6,8)]);
                w.extend_from_within(1949..1953);
                w.extend([c(17,4),c(17,10),c(17,6),c(17,18),t(1,9,16),c(16,10),c(16,18)]);
                w.extend_from_within(425..430);
                w.extend([c(16,3),c(16,4),c(16,17),t(0,1,16),c(16,5),c(16,17),c(16,2)]);
                w.extend([c(16,6),c(16,18)]);
                w.extend_from_within(1981..1985);
                w.extend_from_within(1143..1152);
                w.extend([c(17,8),c(17,18),c(1,3),c(1,6)]);
                w.extend_from_within(762..767);
                w.extend([c(18,5),c(18,8)]);
                w.extend_from_within(638..643);
                w.extend_from_within(602..606);
                w.extend([c(16,5),c(16,18),c(16,17),t(1,9,16),c(16,5),c(16,2),c(16,8)]);
                w.extend([c(16,18),c(16,17),c(1,3),c(1,18),c(1,16),c(11,1),c(11,8)]);
                w.extend([c(11,2),c(18,10),c(18,6),t(0,1,18),c(18,10)]);
                w.extend_from_within(1244..1250);
                w.extend_from_within(1829..1835);
                w.extend_from_within(987..991);
                w.extend([c(16,6),c(16,18),c(16,17),c(1,4),c(1,5),c(1,10),c(1,16)]);
                w.extend_from_within(824..843);
                w.extend_from_within(2094..2105);
                w.extend_from_within(444..449);
                w.extend([c(16,8),c(16,18)]);
                w.extend_from_within(1910..1914);
                w.extend([c(16,10),c(16,18),c(16,17)]);
                w.extend_from_within(2084..2088);
                w.extend([c(11,6),c(11,5),c(11,3)]);
                w.extend_from_within(1078..1083);
                w.extend_from_within(2167..2171);
                w.extend_from_within(2137..2141);
                w.extend_from_within(2102..2109);
                w.extend([c(1,10)]);
                for j in (269..273).rev(){w.push(w[j]);}
                w.extend([c(1,5)]);
                w.extend_from_within(61..65);
                w.extend([c(16,3),c(16,10),t(0,1,16),c(16,5),c(16,8),c(16,18),c(16,17)]);
                w.extend([c(16,4),t(1,7,16)]);
                w.extend_from_within(1448..1453);
                w.extend([c(18,3),c(18,4),c(18,10),c(18,8),c(18,6),t(1,9,18)]);
                w.extend_from_within(2211..2216);
                w.extend([c(1,6),c(1,18),c(1,17),c(11,1),c(6,4),c(6,10),c(6,8)]);
                w.extend([t(0,1,6),c(6,4),c(6,10),c(6,8),c(17,5),c(17,2),c(17,10)]);
                w.extend([c(17,18)]);
                w.extend_from_within(2179..2183);
                w.extend([c(17,18),c(16,5),c(16,8),c(16,6),c(16,18),t(1,9,16),c(16,5)]);
                w.extend([c(16,6),c(16,18),c(1,4),c(1,5),c(1,10)]);
                w.extend_from_within(1890..1895);
                w.extend_from_within(1796..1802);
                w.extend_from_within(2206..2210);
                w.extend([t(0,1,16),c(16,4),c(16,8)]);
                w.extend_from_within(1536..1541);
                w.extend([c(16,18),c(16,17)]);
                w.extend_from_within(2129..2135);
                w.extend([c(18,6),t(1,9,18),c(18,3),c(18,2),c(18,6),c(1,18),c(1,8)]);
                w.extend([c(1,17),c(1,16),c(1,2),c(11,1),c(11,6),c(11,10),c(11,4)]);
                w.extend([t(0,1,18),c(18,4)]);
                w.extend_from_within(689..693);
                w.extend_from_within(2233..2238);
                w.extend_from_within(2303..2308);
                w.extend([c(16,4),c(16,8),c(16,17),t(1,9,16),c(16,2),c(16,8),c(16,17)]);
                w.extend([c(1,3),c(1,17),c(1,16),c(1,4),c(11,1),c(13,11),t(12,13,1)]);
                w.extend([c(8,3)]);
                w.extend_from_within(803..807);
                w.extend([c(8,2),c(8,10)]);
                w.extend_from_within(2141..2147);
                w.extend([c(16,10),c(16,6),c(16,18),t(1,9,16)]);
                w.extend_from_within(2042..2046);
                w.extend([c(11,1),c(11,8),c(11,2),c(11,5),c(11,3)]);
                w.extend_from_within(1371..1375);
                w.extend_from_within(915..919);
                w.extend([c(18,8),t(7,11,17)]);
                w.extend_from_within(2335..2340);
                w.extend_from_within(2078..2083);
                w.extend([t(1,9,16)]);
                w.extend_from_within(2370..2374);
                w.extend([c(1,18)]);
                w.extend_from_within(933..938);
                w.extend_from_within(1688..1692);
                w.extend([c(16,4),t(0,1,16),c(16,3),c(16,5),c(16,10)]);
                w.extend_from_within(985..990);
                w.extend([t(1,7,16)]);
                w.extend_from_within(2375..2379);
                w.extend([c(18,3),c(18,5),c(18,10),t(1,9,18),c(18,3),c(18,5),c(18,10)]);
                w.extend([c(1,10),c(1,17),c(1,16),c(11,1),c(17,3),t(0,1,17),c(17,3)]);
                w.extend([c(16,3),c(16,10),t(1,7,16),c(16,3),c(16,10),c(16,2),c(16,8)]);
                w.extend([c(16,18),t(1,9,16),c(16,2),c(16,18),c(1,2),c(11,1),c(13,11)]);
                w.extend([c(13,6),c(13,4),t(12,13,1)]);
                w.extend_from_within(1692..1696);
                w.extend([c(16,5)]);
                w.extend_from_within(1668..1673);
                w.extend_from_within(1951..1955);
                w.extend([c(16,3),c(16,2)]);
                w.extend_from_within(2372..2377);
                w.extend([c(16,17),c(1,2),c(1,16),c(11,1),c(11,5)]);
                w.extend_from_within(1100..1104);
                w.extend_from_within(309..313);
                w.extend([c(17,2),c(17,8),c(17,18),c(16,5)]);
                w.extend_from_within(893..899);
                w.extend([c(16,8),t(1,9,16),c(16,8),c(1,8)]);
                for j in (2112..2116).rev(){w.push(w[j]);}
                w.extend_from_within(1576..1588);
                w.extend_from_within(275..279);
                w.extend([c(16,6),t(1,7,16),c(16,4),c(16,6),c(18,3),c(18,2),c(18,10)]);
                w.extend([t(1,9,18),c(18,3),c(18,2),c(18,10),c(1,6),c(1,16),c(11,1)]);
                w.extend([c(11,10),c(6,5),c(6,10),c(6,8),t(0,1,6),c(6,5),c(6,10)]);
                w.extend([c(6,8)]);
                w.extend_from_within(1563..1567);
                w.extend([c(18,3),c(18,2),c(18,6),t(1,9,18),c(1,8),c(1,18),c(1,6)]);
                w.extend([c(1,2),c(1,3),c(1,16),c(1,17),c(1,5),c(11,1),c(13,11)]);
                w.extend([c(13,17),t(12,13,1),c(10,5),t(0,1,10),c(10,5),c(16,8)]);
                w.extend_from_within(1665..1669);
                w.extend_from_within(2405..2410);
                w.extend([c(18,2),c(18,10),c(18,6),c(1,18),c(1,16),c(11,1),c(11,10)]);
                w.extend([c(11,8)]);
                w.extend_from_within(72..76);
                w.extend([t(0,1,6)]);
                w.extend_from_within(2566..2570);
                w.extend([c(16,4),c(16,10)]);
                w.extend_from_within(1008..1013);
                w.extend([c(16,18),c(18,3),c(18,4),c(18,5),t(1,9,18),c(18,3),c(18,4)]);
                w.extend([c(18,5),c(1,4),c(1,2),c(1,16),c(1,17),c(1,6)]);
                w.extend_from_within(1281..1288);
                w.extend([c(16,2),t(0,1,16),c(16,10),c(16,3),c(16,4),t(1,7,16),c(16,4)]);
                w.extend([c(16,8),c(16,5),c(16,10),c(16,18),t(1,9,16),c(16,5),c(16,2)]);
                w.extend([c(16,18),c(16,17),c(1,16),c(11,1),c(11,6),c(11,10),c(16,4)]);
                w.extend([t(0,1,16),c(16,3)]);
                w.extend_from_within(806..811);
                w.extend([t(1,7,8)]);
                w.extend_from_within(2625..2630);
                w.extend([c(18,4),c(18,2),t(1,9,18),c(18,4),c(18,2),c(1,8)]);
                w.extend_from_within(455..460);
                w.extend([t(0,1,16),c(16,10),c(16,3),c(16,2),t(1,7,16),c(16,4),c(16,6)]);
                w.extend([c(16,10),c(16,18)]);
                w.extend_from_within(2374..2378);
                w.extend([c(1,2)]);
                w.extend_from_within(1045..1049);
                w.extend([c(11,3),t(0,1,2)]);
                w.extend_from_within(2472..2477);
                w.extend([c(16,10),c(16,17)]);
                w.extend_from_within(2212..2217);
                w.extend([c(18,10),c(18,8),c(1,8),c(1,18),c(1,6),c(1,4)]);
                w.extend_from_within(2115..2119);
                w.extend_from_within(2258..2264);
                w.extend([c(10,3),c(10,2),t(0,1,10),c(10,3),c(10,2)]);
                w.extend_from_within(1805..1809);
                w.extend_from_within(1010..1014);
                w.extend([c(16,8)]);
                w.extend_from_within(2506..2512);
                w.extend([c(18,4),c(18,2),c(18,10),c(18,6),c(1,4),c(1,5)]);
                w.extend_from_within(1682..1686);
                w.extend([c(6,8),t(0,1,6),c(6,8)]);
                w.extend_from_within(896..900);
                w.extend([t(1,7,16),c(16,10),c(16,18),c(16,17),c(18,5),c(18,2),t(1,9,18)]);
                w.extend([c(18,2)]);
                w.extend_from_within(1105..1110);
                w.extend([c(8,2),c(8,10),t(0,1,8),c(8,2)]);
                w.extend_from_within(91..97);
                w.extend([c(18,4),c(18,10),t(1,9,18),c(18,10),c(1,3),c(1,2),c(11,1)]);
                w.extend([c(11,17),c(11,5),c(8,3),c(8,10),t(0,1,8),c(8,3),c(8,10)]);
                w.extend([c(8,4),t(1,7,8),t(1,9,18),c(18,4)]);
                w.extend_from_within(2596..2602);
                w.extend_from_within(1730..1734);
                w.extend_from_within(1309..1313);
                w.extend([c(16,10),c(16,17),c(8,10),t(1,7,8),c(8,10)]);
                w.extend_from_within(2756..2760);
                w.extend([c(1,8),c(1,4),c(11,1),c(11,16),c(8,5),t(0,1,8)]);
                w.extend_from_within(2627..2631);
                w.extend([c(8,4)]);
                w.extend_from_within(2635..2640);
                w.extend([c(18,5)]);
                w.extend_from_within(1739..1743);
                w.extend([c(13,10),t(12,13,1),t(0,1,8),c(8,2),c(8,5),c(8,10),t(1,7,8)]);
                w.extend([c(8,5),c(8,10),c(18,10),t(1,9,18),c(18,2),c(18,10),c(1,16)]);
                w.extend([c(11,1),c(11,8),t(0,1,8)]);
                w.extend_from_within(1804..1809);
                w.extend([t(1,7,16),c(16,8),c(16,6),t(1,9,18),c(1,3),c(1,4),c(1,2)]);
                w.extend([c(11,1)]);
                w.extend_from_within(0..114);
                w.extend([c(16,8),c(16,10),c(6,10),c(16,4),c(6,4),c(16,3),c(1,16)]);
                for j in (1760..1764).rev(){w.push(w[j]);}
                w.extend([c(1,5),c(1,3)]);
                for j in (1601..1606).rev(){w.push(w[j]);}
                w.extend([t(0,1,16)]);
                w.extend_from_within(2974..2979);
                w.extend([c(1,11),c(17,8),c(17,2),c(17,5),t(7,11,17),c(17,8),c(17,2)]);
                w.extend([c(17,5),c(1,11),c(1,13),c(16,6),c(16,10),c(16,4),t(7,13,16)]);
                w.extend([c(16,6),c(16,10),c(16,4),c(1,13),c(7,0)]);
                w.extend_from_within(2980..2984);
                w.extend([t(0,11,16)]);
                w.extend_from_within(3004..3008);
                w.extend([c(7,0),c(8,5),t(9,11,8),c(8,5),c(7,9),c(6,10),c(6,4)]);
                w.extend([t(9,13,6),c(6,10),c(6,4),c(7,9),c(11,13),c(1,13),c(9,0)]);
                w.extend([c(8,2),c(8,3),t(0,13,8),c(8,2),c(8,3),c(9,0),c(11,13)]);
                w.extend([c(1,13),t(12,13,1),c(1,13),c(8,2),c(8,5),c(8,3),t(9,13,8)]);
                w.extend([c(8,2),c(8,5),c(8,3),c(1,13),c(9,0),c(16,6),t(0,1,16)]);
                w.extend([c(16,6),c(9,0),c(1,13),c(17,2),c(17,3),t(7,13,17),c(17,2)]);
                w.extend([c(17,3),c(1,13),c(11,16),c(1,16),c(13,17),c(1,17),c(11,18)]);
                w.extend([c(1,6),c(13,8),c(11,8),c(1,8),c(11,10),c(1,10),c(13,2)]);
                w.extend([c(1,2),c(13,5),c(11,5),c(1,5),c(13,4),c(11,3),c(13,11)]);
                w.extend_from_within(2774..2780);
                w.extend([c(1,16),c(1,6),c(1,10),c(1,2),c(1,5),c(1,4),c(1,3)]);
                w.extend([c(9,0),c(7,0),c(16,17),c(16,18)]);
                for j in (237..241).rev(){w.push(w[j]);}
                w.extend_from_within(3091..3096);
                w.extend([c(9,0),c(7,0),c(11,13),c(16,6),c(16,2),t(9,13,16),c(16,6)]);
                w.extend([c(16,2),c(11,13),c(9,0),c(5,4),t(0,11,5),c(5,4),c(9,0)]);
                w.extend([c(7,9),c(16,8),c(16,3),t(9,13,16),c(16,8),c(16,3),c(7,9)]);
                w.extend([c(9,0),c(7,0),c(16,6),c(16,8),c(16,4),t(0,11,16),c(16,6)]);
                w.extend([c(16,8),c(16,4),c(9,0),c(7,0),c(11,13),c(1,13),c(10,3)]);
                w.extend([t(7,13,10),c(10,3),c(11,13),c(1,13),c(11,13),c(1,13),t(0,13,10)]);
                w.extend_from_within(3033..3037);
                w.extend([c(9,0),c(7,0),c(8,10),c(8,2),t(0,13,8),c(8,10),c(8,2)]);
                w.extend([c(9,0),c(7,0),c(1,13),c(1,11),c(7,0),t(0,11,8),c(7,0)]);
                w.extend([c(1,11),c(13,16),c(1,17),c(11,18),c(1,18),c(11,6),c(1,6)]);
                w.extend([c(11,8),c(1,8),c(13,10),c(13,2),c(1,2),c(13,4),c(13,3)]);
                w.extend([c(13,11)]);
                w.extend_from_within(1997..2011);
                w.extend([c(16,10),c(16,2),c(16,4),c(1,17),c(1,2),c(1,4),t(0,13,17)]);
                w.extend([c(1,13),c(9,0),t(0,13,10)]);
                for j in (3023..3027).rev(){w.push(w[j]);}
                w.extend([c(17,2),c(17,5),c(17,3),t(9,13,17),c(17,2),c(17,5),c(17,3)]);
                w.extend([c(7,9),c(11,13),c(11,13),c(1,13),c(7,9),c(18,2),t(9,13,18)]);
                w.extend([c(18,2)]);
                for j in (3201..3205).rev(){w.push(w[j]);}
                w.extend([c(7,0),c(18,10),c(18,4),t(0,11,18),c(18,10),c(18,4),c(9,0)]);
                w.extend([c(7,0),c(1,11),c(18,10),c(18,2),c(18,3),t(0,11,18),c(18,10)]);
                w.extend([c(18,2),c(18,3),c(1,11),c(9,0),c(17,18),c(17,6),c(17,8)]);
                w.extend([c(17,2),c(17,5),t(0,13,17)]);
                w.extend_from_within(3242..3247);
                w.extend([c(9,0),t(12,13,1),c(18,6)]);
                for j in (2170..2174).rev(){w.push(w[j]);}
                w.extend([c(18,10),c(18,5),c(1,13),c(7,0),c(16,17),c(16,18),c(16,5)]);
                w.extend([t(0,13,16),c(16,17),c(16,18),c(16,5),c(7,0),c(1,13),c(1,11)]);
                w.extend([c(9,0),c(16,6),c(16,10),c(16,2),c(16,3)]);
                w.extend_from_within(3008..3012);
                w.extend([c(16,3),c(9,0),c(1,11),c(13,16),c(11,16),c(13,17),c(1,17)]);
                w.extend([c(11,18),c(13,6),c(13,8),c(13,10),c(11,10),c(11,2),c(1,2)]);
                w.extend([c(11,5),c(13,4),c(13,3),c(11,3),c(1,3)]);
                w.extend_from_within(3075..3081);
                for j in (2705..2709).rev(){w.push(w[j]);}
                for j in (1966..1970).rev(){w.push(w[j]);}
                w.extend([c(1,10),c(1,5),c(1,11),c(17,18),c(17,5),t(7,11,17),c(17,18)]);
                w.extend([c(17,5),c(1,11),c(9,0),c(16,10),c(16,4),t(0,13,16),c(16,10)]);
                w.extend([c(16,4),c(9,0),c(7,0)]);
                for j in (1977..1981).rev(){w.push(w[j]);}
                w.extend([c(16,3),t(0,1,16)]);
                w.extend_from_within(3333..3338);
                w.extend([c(7,0),c(17,10),c(17,2),c(17,5),t(1,9,17),c(17,10),c(17,2)]);
                w.extend([c(17,5),c(1,13)]);
                for j in (2860..2864).rev(){w.push(w[j]);}
                w.extend([t(0,13,6)]);
                w.extend_from_within(3353..3357);
                w.extend([c(1,13),c(11,13),c(17,6),c(17,8),c(17,10),c(17,3),t(7,13,17)]);
                w.extend_from_within(3364..3368);
                w.extend([c(11,13),t(12,13,1),c(1,11),c(7,9),c(2,3),t(9,11,2),c(2,3)]);
                w.extend([c(7,9),c(1,11)]);
                for j in (2556..2560).rev(){w.push(w[j]);}
                w.extend([t(1,7,18)]);
                w.extend_from_within(3382..3386);
                w.extend([c(9,0),c(17,18),c(17,10),c(17,5),t(0,1,17),c(17,18),c(17,10)]);
                w.extend([c(17,5),c(9,0),c(11,13),c(1,13),c(7,0),c(16,17),c(16,6)]);
                w.extend([c(16,2),t(0,13,16),c(16,17),c(16,6),c(16,2),c(7,0),c(11,13)]);
                w.extend([c(1,13),c(13,16),c(1,16),c(13,17),c(11,17),c(1,17),c(13,18)]);
                w.extend_from_within(3061..3066);
                w.extend([c(1,2),c(1,5),c(11,4),c(1,4)]);
                w.extend_from_within(3299..3305);
                w.extend_from_within(2955..2961);
                w.extend([c(18,8),c(18,2),c(16,5),c(1,16),c(1,18)]);
                for j in (2054..2058).rev(){w.push(w[j]);}
                w.extend([c(17,10),c(17,5)]);
                for j in (2464..2468).rev(){w.push(w[j]);}
                w.extend([c(17,10),c(17,5),c(17,3),c(9,0),c(18,6),c(18,8),c(18,2)]);
                w.extend([t(0,13,18),c(18,6),c(18,8),c(18,2),c(9,0),c(16,18),c(16,5)]);
                w.extend([t(9,13,16),c(16,18),c(16,5),c(11,13),c(7,9),c(17,10),c(17,5)]);
                w.extend([t(9,13,17),c(17,10),c(17,5),c(7,9),c(11,13),c(1,11),c(9,0)]);
                w.extend([c(17,10),t(0,11,17),c(17,10),c(9,0),c(1,11),c(7,0),c(17,2)]);
                w.extend([c(17,4),t(0,11,17),c(17,2),c(17,4),c(7,0),c(1,11),c(8,2)]);
                w.extend([c(8,5),c(8,4),t(7,11,8),c(8,2),c(8,5),c(8,4),c(1,11)]);
                w.extend([t(12,13,1),c(7,9),c(6,8),c(6,10),t(1,9,6),c(6,8),c(6,10)]);
                w.extend([c(7,9),c(1,13),c(9,0),c(7,0),c(6,8),c(6,2),t(0,13,6)]);
                w.extend([c(6,8),c(6,2),c(9,0),c(7,0),c(1,13),c(13,17),c(13,18)]);
                w.extend([c(1,18),c(13,6),c(11,6),c(11,10),c(11,2),c(1,4)]);
                w.extend_from_within(3074..3081);
                w.extend([c(16,17),c(18,8),c(18,2),c(16,5)]);
                w.extend_from_within(3314..3318);
                w.extend([c(18,6),t(0,13,18),c(18,6)]);
                for j in (1100..1105).rev(){w.push(w[j]);}
                w.extend([t(7,13,17)]);
                w.extend_from_within(3549..3554);
                w.extend([c(16,2),c(16,5),t(9,13,16),c(16,2),c(16,5),c(6,2),c(6,5)]);
                w.extend([t(0,1,6),c(6,2),c(6,5),c(7,9),c(10,2),c(10,5),t(1,9,10)]);
                w.extend([c(10,2),c(10,5),c(7,9),c(8,10),c(8,5),c(8,4),c(8,3)]);
                w.extend([t(7,11,8)]);
                w.extend_from_within(3577..3581);
                w.extend([c(1,11),c(7,0),t(0,11,10),c(7,0),c(1,11),t(12,13,1),c(10,2)]);
                w.extend([c(10,5),c(10,3),t(1,7,10),c(10,2),c(10,5),c(10,3),c(1,13)]);
                w.extend([c(6,8),t(0,13,6),c(6,8),c(1,13),c(1,13),c(9,0),c(10,5)]);
                w.extend([t(0,13,10),c(10,5),c(9,0)]);
                w.extend_from_within(3522..3528);
                w.extend([c(1,8),c(13,10),c(11,10),c(1,10),c(1,2),c(13,5),c(1,5)]);
                w.extend_from_within(3427..3436);
                w.extend_from_within(719..830);
                w.extend([c(17,10),c(16,5),c(16,4),c(16,3),c(17,3),c(1,17),c(1,6)]);
                w.extend([c(1,5),c(1,3),c(17,3),t(1,9,17),c(17,3),c(17,8),c(17,2)]);
                w.extend([c(17,5),c(17,3),t(0,13,17)]);
                w.extend_from_within(3755..3759);
                w.extend([c(9,0),c(7,0),c(17,18),c(17,10),c(17,4),t(0,11,17),c(17,18)]);
                w.extend([c(17,10),c(17,4),c(9,0),c(7,0),c(11,13)]);
                for j in (3692..3696).rev(){w.push(w[j]);}
                w.extend([t(9,13,17)]);
                w.extend_from_within(3776..3780);
                w.extend([c(11,13),c(18,6),c(18,4),c(18,3),t(7,13,18),c(18,6),c(18,4)]);
                w.extend([c(18,3),c(1,13),c(7,9)]);
                for j in (1448..1455).rev(){w.push(w[j]);}
                w.extend([t(9,13,16)]);
                w.extend_from_within(3795..3802);
                w.extend([c(7,9),c(1,13),c(1,11),c(16,17),c(16,6),c(16,10),c(16,5)]);
                w.extend([t(0,11,16)]);
                w.extend_from_within(3813..3817);
                w.extend([c(1,11),t(12,13,1),c(11,13),c(1,13),c(17,18),c(17,10),c(17,4)]);
                w.extend([c(17,3),t(0,13,17)]);
                w.extend_from_within(3826..3830);
                w.extend([c(11,13),c(1,13),c(7,9),c(18,6)]);
                for j in (2278..2282).rev(){w.push(w[j]);}
                w.extend([t(1,9,18)]);
                w.extend_from_within(3838..3843);
                w.extend([c(7,9),c(1,13),c(16,17),c(16,18),c(16,5),t(9,13,16),c(16,17)]);
                w.extend([c(16,18),c(16,5),c(1,13),c(13,16),c(11,16)]);
                w.extend_from_within(3415..3419);
                w.extend([c(1,18)]);
                w.extend_from_within(3291..3296);
                w.extend([c(13,5),c(11,5),c(1,5),c(1,4)]);
                w.extend_from_within(3431..3440);
                w.extend([c(17,10),c(16,5),c(1,17),c(1,18),c(1,6),c(1,8),c(1,5)]);
                w.extend([c(1,4),c(1,3),c(18,2),c(18,5),c(18,3),t(0,1,18)]);
                w.extend_from_within(3388..3392);
                w.extend([c(10,5),t(0,11,10),c(10,5),c(9,0),c(10,2),c(10,4),c(10,3)]);
                w.extend([t(9,11,10),c(10,2),c(10,4),c(10,3)]);
                for j in (1040..1044).rev(){w.push(w[j]);}
                w.extend([t(9,13,16)]);
                w.extend_from_within(3912..3916);
                w.extend([c(7,0)]);
                for j in (1310..1315).rev(){w.push(w[j]);}
                w.extend([t(0,13,16)]);
                w.extend_from_within(3922..3927);
                w.extend([c(7,0),c(16,17),c(16,6),t(0,13,16),c(16,17),c(16,6),c(11,13)]);
                w.extend([c(1,13),c(18,6),c(18,8),c(18,2),t(7,13,18),c(18,6),c(18,8)]);
                w.extend([c(18,2),c(11,13),c(1,13),c(7,9)]);
                for j in (2216..2220).rev(){w.push(w[j]);}
                w.extend([c(18,10),c(18,4),c(18,3),c(7,9),t(12,13,1),t(0,1,10),c(1,11)]);
                w.extend([c(18,10),c(18,2),t(7,11,18),c(18,10),c(18,2),c(1,11),c(9,0)]);
                w.extend([c(7,0),c(18,6),c(18,10)]);
                for j in (1529..1534).rev(){w.push(w[j]);}
                w.extend_from_within(3971..3975);
                w.extend([c(9,0),c(7,0),c(13,17),c(1,17),c(13,18),c(11,18),c(1,18)]);
                w.extend([c(13,6),c(11,6),c(13,10),c(1,10),c(11,2),c(1,2),c(11,5)]);
                w.extend_from_within(3425..3434);
                w.extend([c(14,13),t(14,15,11),t(11,12,1),c(16,6)]);
                w.extend_from_within(2188..2192);
                w.extend([c(1,8),c(1,3),c(16,8),c(16,4),t(0,13,16),c(16,8),c(16,4)]);
                w.extend([c(7,0),c(16,6)]);
                w.extend_from_within(3925..3929);
                w.extend([c(16,4),c(16,3),c(7,0)]);
                w.extend_from_within(3835..3840);
                w.extend([c(18,3),t(9,13,18),c(18,6),c(18,2),c(18,3),c(7,9),c(11,13)]);
                w.extend([c(1,13),c(1,13),c(16,6),c(16,8),c(16,4),c(16,3),t(9,13,16)]);
                w.extend_from_within(4042..4046);
                w.extend([c(1,13),c(18,10),c(18,5),t(0,11,18),c(18,10),c(18,5),c(7,0)]);
                w.extend([c(17,6),c(17,5),c(17,3),t(0,1,17),c(17,6),c(17,5),c(17,3)]);
                w.extend([c(7,0),c(10,3),t(9,11,10),c(10,3),t(12,13,1),c(16,17),c(16,18)]);
                w.extend([c(16,5)]);
                for j in (1453..1457).rev(){w.push(w[j]);}
                w.extend([c(16,5),c(16,4),c(9,0),c(18,6),c(18,8)]);
                w.extend_from_within(3973..3977);
                w.extend([c(18,8),c(18,4),c(18,3),c(9,0),c(1,13)]);
                w.extend_from_within(3912..3921);
                w.extend([c(1,13),c(1,11),c(17,2),c(17,3),t(7,11,17),c(17,2),c(17,3)]);
                w.extend([c(1,11),c(11,16),c(1,16),c(11,17),c(13,6)]);
                w.extend_from_within(3420..3424);
                w.extend([c(1,10),c(13,2),c(11,2),c(13,5),c(11,5),c(13,4),c(1,4)]);
                w.extend_from_within(3626..3634);
                w.extend_from_within(1166..1177);
                w.extend([c(16,6),c(16,5),c(17,5),c(17,4),c(16,3),c(1,16)]);
                w.extend_from_within(2969..2974);
                w.extend([c(16,8),c(16,2),t(0,11,16),c(16,8),c(16,2),c(17,10),c(17,4)]);
                w.extend([t(1,7,17),c(17,10),c(17,4),c(7,9),c(18,5),t(9,11,18),c(18,5)]);
                w.extend([c(7,9),c(9,0),c(7,0)]);
                for j in (3694..3699).rev(){w.push(w[j]);}
                w.extend_from_within(3247..3251);
                w.extend([c(17,10),c(17,2),c(9,0),c(7,0),c(1,13),c(7,0),c(17,5)]);
                w.extend([t(0,13,17),c(17,5),c(7,0),c(1,13),c(11,13),c(1,13),t(9,13,2)]);
                w.extend_from_within(3144..3148);
                w.extend([c(7,0)]);
                for j in (2279..2283).rev(){w.push(w[j]);}
                w.extend([t(0,13,18)]);
                w.extend_from_within(4198..4202);
                w.extend([c(7,0),c(1,13)]);
                w.extend_from_within(3339..3343);
                w.extend_from_within(3338..3343);
                w.extend([c(1,11),c(9,0),c(7,0),c(2,3),t(0,11,2),c(2,3),c(9,0)]);
                w.extend([c(7,0),c(1,11),c(11,13),c(1,13)]);
                for j in (2394..2398).rev(){w.push(w[j]);}
                w.extend([c(16,4),t(7,13,16)]);
                w.extend_from_within(4229..4234);
                w.extend([c(11,13),c(1,13),c(1,16),c(11,17),c(13,18),c(13,8),c(1,8)]);
                w.extend([c(11,10),c(1,10)]);
                w.extend_from_within(3621..3626);
                w.extend_from_within(4001..4007);
                w.extend([c(17,6),c(17,10),c(18,10)]);
                w.extend_from_within(4143..4148);
                w.extend_from_within(4009..4013);
                w.extend_from_within(4149..4153);
                w.extend([c(11,13),t(0,13,5),c(11,13),c(9,0),c(7,0),c(18,2),t(0,11,18)]);
                w.extend([c(18,2),c(9,0),c(7,0),c(1,11),c(16,17),t(0,11,16),c(16,17)]);
                w.extend([c(1,11)]);
                for j in (3693..3697).rev(){w.push(w[j]);}
                w.extend([t(9,13,17)]);
                w.extend_from_within(4291..4295);
                w.extend([c(1,11),c(9,0),c(18,4),t(0,11,18),c(18,4),c(9,0),c(1,11)]);
                w.extend([c(11,13),c(1,13),c(18,10),c(18,2),c(18,5),t(7,13,18),c(18,10)]);
                w.extend([c(18,2),c(18,5),c(11,13),c(1,13),c(7,0)]);
                for j in (2167..2176).rev(){w.push(w[j]);}
                w.extend([c(7,0),t(12,13,1),c(1,11),c(2,5),c(2,4),c(2,3),t(0,11,2)]);
                w.extend([c(2,5),c(2,4),c(2,3),c(1,11)]);
                w.extend_from_within(3147..3151);
                w.extend([c(8,4),t(0,13,8),c(8,10),c(8,4)]);
                w.extend_from_within(4181..4185);
                w.extend([c(8,2),t(0,1,8),c(8,2),c(7,0),c(13,16),c(13,17),c(1,6)]);
                w.extend([c(11,8),c(1,8),c(13,2)]);
                w.extend_from_within(3871..3875);
                w.extend_from_within(4253..4257);
                w.extend_from_within(3878..3884);
                w.extend([c(17,6),c(16,8),c(16,10),c(17,10),c(18,10),c(16,4),c(16,3)]);
                w.extend([c(1,6),c(1,8),c(1,10),c(1,5),c(1,4),c(17,6),t(1,9,17)]);
                w.extend([c(17,6),t(7,13,18),c(8,10),t(7,11,8),c(8,10),c(1,13),c(17,6)]);
                w.extend([c(17,8),c(17,5),c(17,4),t(9,13,17)]);
                w.extend_from_within(4395..4399);
                w.extend([c(1,13),c(1,13),c(7,9),c(2,5),c(2,4),t(9,13,2),c(2,5)]);
                w.extend([c(2,4),c(7,9),c(1,13),c(9,0),c(8,10),t(0,11,8),c(8,10)]);
                w.extend([c(9,0),c(1,11),c(7,0),c(10,5),c(10,4),t(0,11,10),c(10,5)]);
                w.extend([c(10,4),c(7,0),c(1,11),t(12,13,1),c(8,2),c(8,3),t(1,7,8)]);
                w.extend([c(8,2),c(8,3),t(0,1,8)]);
                w.extend_from_within(3221..3225);
                for j in (2394..2399).rev(){w.push(w[j]);}
                w.extend([t(0,13,16)]);
                w.extend_from_within(4439..4444);
                w.extend_from_within(3132..3136);
                w.extend([c(11,16),c(1,16)]);
                w.extend_from_within(3416..3420);
                w.extend([c(1,18),c(11,6)]);
                w.extend_from_within(3063..3068);
                w.extend_from_within(3530..3536);
                w.extend([c(14,2),t(14,15,11),t(11,12,1)]);
                for j in (117..121).rev(){w.push(w[j]);}
                w.extend([c(1,16),c(1,17),c(1,5),c(7,9),c(10,5),t(9,11,10),c(10,5)]);
                w.extend([c(7,9),c(10,2),c(10,3),t(1,9,10),c(10,2),c(10,3),c(7,0)]);
                for j in (2150..2154).rev(){w.push(w[j]);}
                w.extend([c(16,4),t(0,13,16)]);
                w.extend_from_within(4494..4499);
                w.extend([c(7,0),c(16,8),t(9,13,16),c(16,8),c(2,3),t(1,7,2),c(2,3)]);
                w.extend([c(11,13),c(1,13)]);
                for j in (464..469).rev(){w.push(w[j]);}
                w.extend([c(16,3),t(0,13,16)]);
                w.extend_from_within(4514..4520);
                w.extend([c(11,13),c(1,13),c(9,0),c(18,5),c(18,4),t(0,11,18),c(18,5)]);
                w.extend([c(18,4),c(9,0),t(12,13,1),c(16,6),c(16,8),t(1,7,16),c(16,6)]);
                w.extend([c(16,8),c(1,11),c(7,9),c(16,17)]);
                for j in (2706..2710).rev(){w.push(w[j]);}
                w.extend([t(9,11,16)]);
                w.extend_from_within(4544..4549);
                w.extend([c(7,9),c(1,11),c(11,13),c(1,13),c(16,17),c(16,18)]);
                w.extend_from_within(4443..4447);
                w.extend([c(16,2)]);
                w.extend_from_within(3411..3415);
                w.extend([c(11,17),c(1,17),c(13,18),c(13,6),c(11,5),c(1,5),c(13,4)]);
                w.extend([c(11,4),c(1,4),c(13,3)]);
                w.extend_from_within(3626..3639);
                w.extend([c(16,17),c(16,8),c(16,5),c(16,3),c(1,16),c(1,8),c(1,3)]);
                w.extend([c(17,10),c(17,5),t(0,1,17),c(17,10),c(17,5),c(11,13),c(16,18)]);
                w.extend([c(16,10),c(16,2),t(9,13,16),c(16,18),c(16,10),c(16,2),c(11,13)]);
                w.extend([t(0,11,16),c(7,9),c(8,2),c(8,5),t(9,11,8),c(8,2),c(8,5)]);
                w.extend([c(7,9),c(18,5),c(18,3),t(7,13,18),c(18,5),c(18,3)]);
                w.extend_from_within(4487..4493);
                w.extend([c(7,9)]);
                w.extend_from_within(3400..3404);
                w.extend_from_within(3098..3102);
                w.extend([c(16,3)]);
                w.extend_from_within(4444..4448);
                w.extend([c(16,2),c(16,5)]);
                w.extend_from_within(4026..4030);
                w.extend([t(12,13,1),c(1,11),c(17,18),c(17,10),c(17,5),c(17,4),c(17,3)]);
                w.extend([t(9,11,17)]);
                w.extend_from_within(4655..4660);
                w.extend([c(1,11),c(7,0),c(17,18),c(17,2),t(0,1,17),c(17,18),c(17,2)]);
                w.extend([c(7,0),c(11,13),c(1,13),c(9,0)]);
                for j in (1725..1729).rev(){w.push(w[j]);}
                w.extend_from_within(4519..4523);
                w.extend([c(16,2),c(16,5),c(16,3),c(9,0)]);
                w.extend_from_within(4452..4456);
                w.extend_from_within(3984..3990);
                w.extend([c(13,8),c(11,8),c(1,8),c(13,2)]);
                w.extend_from_within(4577..4584);
                w.extend([c(14,13),t(14,15,11),t(11,12,1),c(16,18),c(16,8),c(16,5),c(16,4)]);
                for j in (1965..1969).rev(){w.push(w[j]);}
                w.extend([c(1,4)]);
                w.extend_from_within(3332..3336);
                w.extend([c(16,2),c(16,4),t(0,13,16)]);
                w.extend_from_within(4723..4728);
                w.extend([c(7,0),c(9,0),c(7,0),c(8,2),t(0,11,8),c(8,2),c(9,0)]);
                w.extend([c(7,0),c(18,8),c(18,3),t(0,13,18),c(18,8),c(18,3)]);
                w.extend_from_within(2981..2985);
                for j in (446..450).rev(){w.push(w[j]);}
                w.extend([c(16,3),c(1,13),c(9,0),c(16,6),c(16,8),c(16,5)]);
                w.extend_from_within(3926..3931);
                w.extend([c(16,3),c(9,0),c(1,13)]);
                w.extend_from_within(3940..3944);
                w.extend([c(18,4)]);
                w.extend_from_within(3944..3948);
                w.extend([c(18,4),c(1,13),t(12,13,1),c(11,13),c(1,13),c(9,0),c(6,5)]);
                w.extend([t(0,13,6),c(6,5),c(9,0),c(11,13),c(1,13),c(9,0),t(0,1,2)]);
                w.extend([c(9,0),c(1,11),c(8,4),t(7,11,8),c(8,4),c(1,11),c(7,0)]);
                for j in (2298..2302).rev(){w.push(w[j]);}
                w.extend([c(18,10),c(18,5),c(18,4),c(7,0)]);
                w.extend_from_within(4693..4697);
                w.extend([c(1,6)]);
                w.extend_from_within(4463..4467);
                w.extend([c(11,2),c(1,2),c(13,5),c(13,4),c(11,4)]);
                w.extend_from_within(3874..3884);
                w.extend([c(16,10),c(16,2),c(16,5),c(1,16),c(1,17),c(1,6),c(1,2)]);
                w.extend([c(1,3),c(2,4),t(0,1,2),c(2,4),c(7,0),c(10,2),c(10,5)]);
                w.extend([c(10,3),t(0,1,10),c(10,2),c(10,5),c(10,3),c(7,0),c(6,8)]);
                w.extend([c(6,10),t(7,13,6),c(6,8),c(6,10),c(1,11),c(8,10),c(8,4)]);
                w.extend([t(7,11,8),c(8,10),c(8,4),c(1,11),c(2,5),t(9,11,2),c(2,5)]);
                w.extend([c(11,13),c(1,13),c(7,9),c(16,10),c(16,4),c(16,3),t(9,13,16)]);
                w.extend([c(16,10),c(16,4),c(16,3),c(7,9)]);
                w.extend_from_within(4651..4655);
                w.extend([t(7,11,2),c(1,11),c(1,11),c(9,0)]);
                for j in (1602..1607).rev(){w.push(w[j]);}
                w.extend([c(16,4)]);
                w.extend_from_within(3817..3821);
                w.extend([c(16,2),c(16,5),c(16,4)]);
                w.extend_from_within(4305..4309);
                w.extend([c(9,0),c(8,10),t(0,13,8),c(8,10),c(9,0),c(11,13),c(1,13)]);
                w.extend([c(1,13),c(7,0)]);
                for j in (1952..1956).rev(){w.push(w[j]);}
                w.extend([t(0,13,17)]);
                w.extend_from_within(4911..4915);
                w.extend([c(7,0)]);
                w.extend_from_within(3056..3060);
                w.extend([c(11,17),c(13,18)]);
                w.extend_from_within(4697..4702);
                w.extend([c(13,10)]);
                w.extend_from_within(4814..4822);
                w.extend_from_within(4706..4713);
                w.extend_from_within(1898..2011);
                w.extend([c(16,18),c(16,8),c(16,10),c(17,10),c(16,5),c(17,4),c(17,3)]);
                w.extend_from_within(4008..4014);
                w.extend([c(1,11)]);
                w.extend_from_within(4236..4240);
                w.extend([c(16,3),t(9,11,16)]);
                w.extend_from_within(5075..5080);
                w.extend([c(1,11)]);
                w.extend_from_within(3560..3565);
                w.extend_from_within(4634..4640);
                for j in (221..225).rev(){w.push(w[j]);}
                w.extend_from_within(4642..4647);
                w.extend_from_within(5098..5103);
                w.extend([c(7,0),c(11,13),c(1,13),c(17,4),c(17,3),t(1,7,17),c(17,4)]);
                w.extend([c(17,3),c(9,0),c(18,8),t(0,1,18),c(18,8)]);
                w.extend_from_within(3331..3335);
                w.extend_from_within(5100..5105);
                w.extend_from_within(3929..3934);
                w.extend([c(1,13),c(7,9),c(17,18),c(17,6),c(17,2),c(17,5),t(9,13,17)]);
                w.extend_from_within(5140..5144);
                w.extend([c(7,9),c(1,13),t(12,13,1),c(1,11),c(10,2),t(9,11,10),c(10,2)]);
                w.extend([c(1,11),c(9,0)]);
                for j in (2518..2525).rev(){w.push(w[j]);}
                w.extend([c(9,0),c(11,13),c(1,13),c(4,3),t(7,13,4),c(4,3),c(11,13)]);
                w.extend([c(1,13),c(13,16),c(1,18),c(11,6),c(13,8),c(13,10)]);
                w.extend_from_within(4116..4121);
                w.extend([c(1,5),c(13,4),c(1,4)]);
                w.extend_from_within(3300..3309);
                w.extend([c(1,18),c(1,10),c(1,5),c(11,13),c(10,5),c(10,4),t(0,13,10)]);
                w.extend([c(10,5),c(10,4),c(11,13),c(1,11),c(9,0),c(16,10),c(16,2)]);
                w.extend([t(0,11,16),c(16,10),c(16,2),c(9,0),c(1,11),c(7,9),c(16,18)]);
                w.extend([c(16,8),t(9,13,16),c(16,18),c(16,8)]);
                w.extend_from_within(3511..3515);
                w.extend([c(17,6),c(17,4),c(17,3),t(0,13,17),c(17,6),c(17,4),c(17,3)]);
                w.extend([c(9,0),c(7,0),c(1,13),t(7,11,10),c(10,2),t(1,9,10),c(10,2)]);
                w.extend_from_within(4674..4678);
                w.extend([c(16,10),t(0,13,16),c(16,17),c(16,10),c(9,0),c(11,13),c(1,13)]);
                w.extend([c(1,11),c(17,6),t(7,11,17),c(17,6),c(1,11),t(12,13,1),c(1,11)]);
                w.extend([c(7,0),c(17,18),c(17,10),c(17,2),t(0,11,17),c(17,18),c(17,10)]);
                w.extend([c(17,2),c(7,0)]);
                w.extend_from_within(4338..4342);
                w.extend_from_within(5098..5104);
                w.extend_from_within(5269..5274);
                w.extend([c(9,0)]);
                w.extend_from_within(4188..4192);
                w.extend([c(6,2),t(7,13,6),c(6,2),c(11,13),c(1,13),c(11,16),c(13,17)]);
                w.extend([c(11,17),c(1,18),c(13,6),c(11,8)]);
                w.extend_from_within(5177..5182);
                w.extend_from_within(4575..4579);
                w.extend_from_within(4365..4375);
                w.extend_from_within(2264..2388);
                w.extend([c(16,17),c(16,4),c(1,16),c(1,6),c(1,2),c(1,5),c(17,18)]);
                w.extend([c(17,10),c(17,2),t(7,13,17),c(17,18),c(17,10),c(17,2)]);
                for j in (1397..1401).rev(){w.push(w[j]);}
                w.extend([c(18,10),c(1,11),c(6,8),t(0,11,6),c(6,8),c(1,11),t(9,13,6)]);
                w.extend_from_within(4756..4760);
                w.extend([t(0,13,16),c(16,6),c(16,8),c(9,0),c(1,13),c(9,0),c(6,10)]);
                w.extend([c(6,2),t(0,11,6),c(6,10),c(6,2),c(9,0),c(1,11),c(7,9)]);
                w.extend([c(17,2),c(17,3),t(9,11,17),c(17,2),c(17,3),c(7,9),c(1,11)]);
                w.extend([t(12,13,1)]);
                w.extend_from_within(3401..3405);
                w.extend([c(16,10),c(16,2)]);
                w.extend_from_within(4681..4685);
                w.extend_from_within(3918..3922);
                w.extend([c(1,13),c(1,11),c(7,9),c(18,2),c(18,5),c(18,3),t(9,11,18)]);
                w.extend([c(18,2),c(18,5),c(18,3)]);
                w.extend_from_within(4555..4559);
                w.extend([c(18,10),c(18,4),t(0,13,18),c(18,10),c(18,4),c(11,13),c(1,13)]);
                w.extend([c(13,16),c(11,16),c(1,17),c(1,18),c(13,6)]);
                w.extend_from_within(4929..4937);
                w.extend_from_within(4939..4945);
                w.extend_from_within(4584..4593);
                w.extend_from_within(3928..3932);
                w.extend_from_within(4268..4273);
                w.extend([c(1,5),c(11,13),c(9,0),c(7,0),c(2,5),c(2,4),t(0,13,2)]);
                w.extend([c(2,5),c(2,4),c(9,0),c(7,0),c(11,13)]);
                for j in (1593..1597).rev(){w.push(w[j]);}
                w.extend([t(9,13,18)]);
                w.extend_from_within(5573..5577);
                w.extend([c(16,18),c(16,2),t(7,13,16),c(16,18),c(16,2),c(7,0),c(6,8)]);
                w.extend([c(6,10),c(6,5),t(0,11,6),c(6,8),c(6,10),c(6,5),c(7,0)]);
                for j in (1291..1296).rev(){w.push(w[j]);}
                w.extend([c(2,5),t(0,1,2),c(2,5),c(11,13),c(1,13),c(9,0),c(6,10)]);
                w.extend([t(0,13,6),c(6,10)]);
                w.extend_from_within(3032..3036);
                w.extend([c(9,0),c(6,2),c(6,4),t(0,1,6),c(6,2),c(6,4),c(9,0)]);
                w.extend([c(1,11),c(7,9),t(9,11,10),c(7,9),c(1,11),c(18,2),c(18,4)]);
                w.extend([t(1,7,18),c(18,2),c(18,4)]);
                w.extend_from_within(3163..3167);
                w.extend([c(13,6)]);
                w.extend_from_within(5531..5535);
                w.extend([c(13,2),c(1,2)]);
                w.extend_from_within(5301..5305);
                w.extend_from_within(3532..3539);
                w.extend([c(18,6),c(16,8),c(16,10),c(16,5),c(18,4),c(1,16),c(1,8)]);
                w.extend([c(1,10),c(1,5),c(1,3),c(6,5),c(6,4),t(9,11,6),c(6,5)]);
                w.extend([c(6,4)]);
                w.extend_from_within(5092..5096);
                w.extend_from_within(5242..5246);
                w.extend([c(7,0),c(11,13),c(1,13),c(1,13),c(17,8),c(17,2),t(0,13,17)]);
                w.extend([c(17,8),c(17,2),c(1,13),c(16,18),c(16,3),t(9,13,16),c(16,18)]);
                w.extend([c(16,3),c(9,0),c(16,17)]);
                w.extend_from_within(3335..3340);
                w.extend([c(16,10)]);
                w.extend_from_within(5278..5282);
                w.extend([t(0,13,3),c(7,0),t(12,13,1),c(1,13),c(9,0),c(16,8),c(16,10)]);
                w.extend_from_within(5273..5277);
                w.extend([c(16,3),c(9,0),c(1,13),c(1,11),c(17,8),c(17,10),c(17,3)]);
                w.extend([t(0,11,17),c(17,8),c(17,10),c(17,3),c(1,11),c(7,0),t(0,1,17)]);
                w.extend([c(7,0),c(1,11)]);
                w.extend_from_within(3148..3152);
                w.extend([c(8,5),c(8,4),t(0,11,8)]);
                w.extend_from_within(5732..5736);
                w.extend([c(9,0),c(7,0),c(1,11),c(13,16)]);
                w.extend_from_within(4691..4696);
                w.extend([c(13,6)]);
                w.extend_from_within(4245..4249);
                w.extend_from_within(4936..4940);
                w.extend_from_within(4252..4257);
                w.extend_from_within(5309..5315);
                w.extend([c(18,6),c(16,5),c(18,5),c(18,4),c(8,4)]);
                w.extend_from_within(4266..4270);
                w.extend([c(1,8),c(1,2),c(18,2),t(9,13,18),c(18,2)]);
                for j in (2900..2905).rev(){w.push(w[j]);}
                w.extend_from_within(5784..5788);
                w.extend([c(1,11)]);
                for j in (241..245).rev(){w.push(w[j]);}
                w.extend([t(0,11,6)]);
                w.extend_from_within(5794..5798);
                w.extend([c(1,11)]);
                w.extend_from_within(4500..4504);
                w.extend([c(16,5),t(7,11,16)]);
                w.extend_from_within(5804..5809);
                w.extend([c(11,13),c(9,0),c(2,4),t(0,13,2),c(2,4)]);
                w.extend_from_within(3399..3403);
                w.extend([t(0,13,8),c(7,0),c(1,13),c(17,18),c(17,2)]);
                for j in (437..441).rev(){w.push(w[j]);}
                w.extend([c(17,3),t(12,13,1)]);
                for j in (1088..1093).rev(){w.push(w[j]);}
                w.extend([c(9,0),t(0,1,10),c(9,0),c(1,13),c(10,2),c(10,3),t(0,13,10)]);
                w.extend([c(10,2),c(10,3),c(1,13),c(11,16),c(13,17),c(1,2),c(13,5)]);
                w.extend([c(11,5)]);
                w.extend_from_within(4000..4008);
                w.extend([c(16,10),c(16,2),c(18,5),c(16,4),c(8,4),c(1,2),c(1,5)]);
                w.extend([c(1,3)]);
                for j in (3900..3905).rev(){w.push(w[j]);}
                w.extend_from_within(4521..4525);
                for j in (1306..1310).rev(){w.push(w[j]);}
                w.extend([c(16,10),c(10,4),t(1,7,10),c(10,4),c(1,11),c(9,0),c(7,0)]);
                w.extend([c(10,2),c(10,4),t(0,11,10),c(10,2),c(10,4),c(9,0),c(7,0)]);
                w.extend([c(1,11),c(7,0),t(0,13,8),c(7,0),t(9,13,18),c(11,13),c(16,6)]);
                w.extend([t(7,13,16),c(16,6),c(11,13),t(12,13,1),c(7,9),c(10,2),t(1,9,10)]);
                w.extend([c(10,2),c(7,9),c(16,6),c(16,2),c(16,5),t(1,7,16),c(16,6)]);
                w.extend([c(16,2),c(16,5),c(1,11),t(0,11,2),c(1,11),c(11,16),c(1,16)]);
                w.extend([c(11,6),c(1,6),c(13,8)]);
                w.extend_from_within(5637..5641);
                w.extend([c(11,2),c(11,5),c(13,4),c(13,3),c(13,11)]);
            }
                    _=>unreachable!()
                }
                w
            })
        }
        // Precompute one observation per role. Direct observations
        // read field 0, 1 or 2. Partner observations use the XOR of
        // two controls and a previously bound role.
        type Plan37=(Vec<(u16,u16,u16)>,u64);
        fn plan37(id:usize,a:&[Rec],b:&[Rec])->&'static Plan37{
            use std::sync::OnceLock;
            static P:[OnceLock<Plan37>;9]=[const {OnceLock::new()};9];
            P[id].get_or_init(||{
                let mut seq=Vec::new();
                let mut known=[false;628];
                let mut add=|k:usize,q:u16,f:u16,seen:&mut [bool;628]|{
                    if !seen[q as usize]{seq.push((k as u16,q,f));seen[q as usize]=true;}
                };
                for (i,g) in a.iter().enumerate(){
                    if g.kind==13{add(i,g.c,2,&mut known);}
                    else{
                        add(i,g.a,0,&mut known);
                        if g.kind==8{add(i,g.b,1,&mut known);}
                    }
                }
                for last in [false,false,true]{
                    for (i,g) in a.iter().enumerate().filter(|(_,g)|g.kind==13){
                        if known[g.a as usize]{add(i,g.b,g.a+3,&mut known);}
                        else if known[g.b as usize]{add(i,g.a,g.b+3,&mut known);}
                        else if last{add(i,g.a,0,&mut known);add(i,g.b,1,&mut known);}
                    }
                }
                let count=|v:&[Rec]|v.iter().filter(|g|g.kind==13).count();
                let gain=count(a).checked_sub(count(b)).unwrap();
                assert!(gain>0 && b.len()<=a.len()+14*gain);
                assert!(b.iter().all(|&g|super::valid(g) && [g.a,g.b,g.c].iter().all(|&q|q==NONE || known[q as usize])));
                (seq,gain as u64)
            })
        }
        fn bind37(id:usize,src:&[Rec],unchanged:&[Rec],out:&mut Vec<Rec>)->Option<u64>{
            let (a,b)=word37(id).split_at(SIZE37[id]);
            let (seq,gain)=plan37(id,a,b);
            let mut map=[NONE;628];
            let mut used=[false;628];
            for &(i,role,f) in seq{
                let h=src[i as usize];
                let q=match f {0=>h.a,1=>h.b,2=>h.c,_=>h.a^h.b^map[(f-3) as usize]};
                if q>=628 || used[q as usize]{return None;}
                used[q as usize]=true;map[role as usize]=q;
            }
            let rename=|g:&Rec| {
                let f=|q:u16|map[q as usize];
                match g.kind {6=>x(f(g.a)),8=>c(f(g.a),f(g.b)),_=>t(f(g.a),f(g.b),f(g.c))}
            };
            if !a.iter().map(rename).eq(src[..a.len()].iter().copied()){return None;}
            out.extend_from_slice(unchanged);
            out.extend(b.iter().map(rename));
            Some(*gain)
        }
        #[inline(always)]
        fn mask37(w:&[Rec])->u16 {
            if w[6].kind==8 {
                return if w[0].kind==13 && w[7].kind==13 && w[1].kind==8 {256}else{0};
            }
            if w[6].kind!=13 {return 0;}
            match w[0].kind {
                6 if w[2]==w[6] && w[1]==w[7] => 5,
                13 if w[1].kind==6 && w[3]==w[7] => 2,
                13 if w[2].kind==8 && w[5]==w[9] => 56,
                13 if w[1]==w[3] && w[2]==w[7] => 192,
                _ => 0
            }
        }
        #[inline(never)]
        pub(super) fn run37(buf:&mut Vec<Rec>,pending:&mut Vec<Rec>,last:bool)->(u64,i64){
            if !last && pending.len()+buf.len()<21 {pending.append(buf);return (0,0);}
            if !pending.is_empty() {
                pending.append(buf);
                std::mem::swap(pending,buf);
            }
            let before=buf.len();
            let (mut i,mut from,mut saved)=(0,0,0u64);
            let mut out=Vec::new();
            'scan:while i+21<=before {
                let w=&buf[i..];
                // Every source repeats the complete seventh gate two records later.
                if w[6]!=w[8] {i+=1;continue;}
                let mut mask=mask37(w);
                while mask!=0 {
                    let id=mask.trailing_zeros() as usize;
                    mask&=mask-1;
                    if w.len()<SIZE37[id]{if !last {break 'scan;} continue;}
                    if let Some(gain)=bind37(id,w,&buf[from..i],&mut out) {
                        saved+=gain;
                        i+=SIZE37[id];from=i;continue 'scan;
                    }
                }
                i+=1;
            }
            if last {i=before;}else{pending.extend_from_slice(&buf[i..]);}
            if from==0 {buf.truncate(i);}else{out.extend_from_slice(&buf[from..i]);*buf=out;}
            (saved,buf.len() as i64-i as i64)
        }

        // R38. Role numbers in these templates are local variables.
        // A match must reproduce every unconditional record under one
        // injective assignment. No offsets or wire IDs from the input
        // corpus participate in the acceptance check.
        const SIZE38:[usize;12]=[28,28,33,33,38,38,69,85,101,2550,3130,324];
        fn word38(id:usize)->&'static [Rec]{
            use std::sync::OnceLock;
            static WORDS:[OnceLock<Vec<Rec>>;12]=[const {OnceLock::new()};12];
            WORDS[id].get_or_init(||{
                let mut w:Vec<Rec>=Vec::new();
                match id {
            0 => { // arm, 28 -> 25 records
                w.extend([t(0,1,2),c(3,0),c(4,3),t(5,6,4),t(1,4,7),t(4,7,3),t(1,3,8)]);
                w.extend([t(3,8,0),t(0,1,9),t(0,10,2),t(1,9,10),t(0,10,2),t(2,10,11),t(0,11,12)]);
                w.extend([t(2,10,11),t(1,9,10),t(2,10,11),t(0,11,12),t(2,10,11),t(3,8,0),t(4,7,3)]);
                w.extend([t(5,6,4),c(4,3),c(3,0),t(0,10,12),t(1,2,10),t(0,10,12),t(1,2,10)]);
                w.extend([t(1,10,2),c(0,10)]);
                w.extend_from_within(1..9);
                w.extend([t(0,9,10),t(1,10,2),t(10,11,12),t(1,2,11),t(10,11,12),t(0,9,10)]);
                w.extend_from_within(19..24);
                w.extend([c(0,10),t(10,11,12),t(1,2,11),t(10,11,12)]);
            }
            1 => { // rev, 28 -> 25 records
                w.extend([t(0,1,2),t(2,3,4),t(0,1,2),t(2,3,4),c(5,3),c(6,5),t(7,8,6)]);
                w.extend([t(6,9,5),t(5,10,3),t(0,2,11),t(3,11,4),t(0,2,11),t(1,12,2),t(0,2,11)]);
                w.extend([t(3,11,4),t(0,2,11),t(2,3,0),t(1,12,2),t(2,3,0),t(1,3,12),t(5,10,3)]);
                w.extend([t(1,5,10),t(6,9,5),t(1,6,9),t(7,8,6),c(6,5),c(5,3),t(1,3,0)]);
                w.extend([t(2,11,4),t(0,1,11),t(2,11,4),c(3,2)]);
                w.extend_from_within(4..9);
                w.extend([t(3,12,2),t(2,11,4),t(0,1,11),t(2,11,4),t(1,2,0),t(3,12,2)]);
                w.extend_from_within(19..27);
                w.extend([c(3,2),t(1,2,0)]);
            }
            2 => { // arm, 33 -> 30 records
                w.extend([t(0,1,2),c(3,0),c(4,3),c(5,4)]);
                for i in 0..3{w.extend([t(6-i,7+i,5-i),t(1,5-i,8+i)]);}
                w.extend([t(3,10,0),t(0,1,11),t(0,12,2),t(1,11,12),t(0,12,2),t(2,12,13),t(0,13,14)]);
                w.extend([t(2,12,13),t(1,11,12),t(2,12,13),t(0,13,14),t(2,12,13),t(3,10,0),t(4,9,3)]);
                w.extend([t(5,8,4)]);
                for j in (1..5).rev(){w.push(w[j]);}
                w.extend([t(0,12,14),t(1,2,12),t(0,12,14),t(1,2,12),t(1,12,2),c(0,12)]);
                w.extend_from_within(1..12);
                w.extend([t(0,11,12),t(1,12,2),t(12,13,14),t(1,2,13),t(12,13,14),t(0,11,12)]);
                w.extend_from_within(22..29);
                w.extend([c(0,12),t(12,13,14),t(1,2,13),t(12,13,14)]);
            }
            3 => { // rev, 33 -> 30 records
                w.extend([t(0,1,2),t(2,3,4),t(0,1,2),t(2,3,4),c(5,3),c(6,5),c(7,6)]);
                w.extend([t(8,9,7),t(7,10,6),t(6,11,5),t(5,12,3),t(0,2,13),t(3,13,4),t(0,2,13)]);
                w.extend([t(1,14,2),t(0,2,13),t(3,13,4),t(0,2,13),t(2,3,0),t(1,14,2),t(2,3,0)]);
                w.extend([t(1,3,14),t(5,12,3)]);
                for i in 0..3{w.extend([t(1,5+i,12-i),t(6+i,11-i,5+i)]);}
                w.extend([c(7,6),c(6,5),c(5,3),t(1,3,0),t(2,13,4),t(0,1,13),t(2,13,4)]);
                w.extend([c(3,2)]);
                w.extend_from_within(4..11);
                w.extend([t(3,14,2),t(2,13,4),t(0,1,13),t(2,13,4),t(1,2,0),t(3,14,2)]);
                w.extend_from_within(21..32);
                w.extend([c(3,2),t(1,2,0)]);
            }
            4 => { // arm, 38 -> 35 records
                w.extend([t(0,1,2),c(3,0),c(4,3),c(5,4),c(6,5)]);
                for i in 0..4{w.extend([t(7-i,8+i,6-i),t(1,6-i,9+i)]);}
                w.extend([t(3,12,0),t(0,1,13),t(0,14,2),t(1,13,14),t(0,14,2),t(2,14,15),t(0,15,16)]);
                w.extend([t(2,14,15),t(1,13,14),t(2,14,15),t(0,15,16),t(2,14,15),t(3,12,0)]);
                for i in 0..4{w.extend([t(4+i,11-i,3+i)]);}
                for j in (1..5).rev(){w.push(w[j]);}
                w.extend([t(0,14,16),t(1,2,14),t(0,14,16),t(1,2,14),t(1,14,2),c(0,14)]);
                w.extend_from_within(1..15);
                w.extend([t(0,13,14),t(1,14,2),t(14,15,16),t(1,2,15),t(14,15,16),t(0,13,14)]);
                w.extend_from_within(25..34);
                w.extend([c(0,14),t(14,15,16),t(1,2,15),t(14,15,16)]);
            }
            5 => { // rev, 38 -> 35 records
                w.extend([t(0,1,2),t(2,3,4),t(0,1,2),t(2,3,4),c(5,3),c(6,5),c(7,6)]);
                w.extend([c(8,7)]);
                for i in 0..4{w.extend([t(9-i,10+i,8-i)]);}
                w.extend([t(5,14,3),t(0,2,15),t(3,15,4),t(0,2,15),t(1,16,2),t(0,2,15),t(3,15,4)]);
                w.extend([t(0,2,15),t(2,3,0),t(1,16,2),t(2,3,0),t(1,3,16),t(5,14,3)]);
                for i in 0..4{w.extend([t(1,5+i,14-i),t(6+i,13-i,5+i)]);}
                for j in (4..8).rev(){w.push(w[j]);}
                w.extend([t(1,3,0),t(2,15,4),t(0,1,15),t(2,15,4),c(3,2)]);
                w.extend_from_within(4..13);
                w.extend([t(3,16,2),t(2,15,4),t(0,1,15),t(2,15,4),t(1,2,0),t(3,16,2)]);
                w.extend_from_within(23..37);
                w.extend([c(3,2),t(1,2,0)]);
            }
            6 => { // core, 69 -> 53 records
                w.extend([t(0,1,2),c(3,0),c(4,3),t(5,6,4),t(1,4,7),t(4,7,3),t(1,3,8)]);
                w.extend([t(3,8,0),t(0,1,9),t(0,10,2),t(1,9,10),t(0,10,2),t(0,11,12),t(2,10,11)]);
                w.extend([t(1,9,10),t(2,10,11),t(0,11,12),t(3,8,0),t(4,7,3),t(5,6,4),c(4,3)]);
                w.extend([c(3,0),t(0,10,12),t(1,2,10),t(0,10,12),x(12),t(12,13,14),x(15)]);
                w.extend([x(16),t(12,17,10),t(10,15,11),t(11,16,14),t(10,15,11),t(12,17,10),t(13,18,17)]);
                for j in (29..34).rev(){w.push(w[j]);}
                w.extend([x(15),x(16),t(13,18,17)]);
                for j in (0..26).rev(){w.push(w[j]);}
                w.extend([x(2),t(10,11,12),t(1,2,11),t(10,11,12),c(0,10)]);
                for j in (61..68).rev(){w.push(w[j]);}
                w.extend([x(9),t(0,9,10),t(10,11,12),t(1,2,11),t(10,11,12)]);
                w.extend_from_within(25..44);
                for j in (69..86).rev(){w.push(w[j]);}
            }
            7 => { // core, 85 -> 65 records
                w.extend([t(0,1,2),c(3,0),c(4,3),c(5,4)]);
                for i in 0..3{w.extend([t(6-i,7+i,5-i),t(1,5-i,8+i)]);}
                w.extend([t(3,10,0),t(0,1,11),t(0,12,2),t(1,11,12),t(0,12,2),t(0,13,14),t(2,12,13)]);
                w.extend([t(1,11,12),t(2,12,13),t(0,13,14),t(3,10,0),t(4,9,3),t(5,8,4)]);
                for j in (1..5).rev(){w.push(w[j]);}
                w.extend([t(0,12,14),t(1,2,12),t(0,12,14),x(14),t(14,15,16),x(17),x(18)]);
                w.extend([x(19),t(14,20,12),t(12,17,13),t(13,18,21),t(19,21,16),t(13,18,21),t(12,17,13)]);
                w.extend([t(14,20,12),t(15,22,20)]);
                for j in (35..42).rev(){w.push(w[j]);}
                w.extend([x(17),x(18),x(19),t(15,22,20)]);
                for j in (0..31).rev(){w.push(w[j]);}
                w.extend([x(2),t(12,13,14),t(1,2,13),t(12,13,14),c(0,12)]);
                for j in (74..84).rev(){w.push(w[j]);}
                w.extend([x(11),t(0,11,12),t(12,13,14),t(1,2,13),t(12,13,14)]);
                w.extend_from_within(30..55);
                for j in (85..105).rev(){w.push(w[j]);}
            }
            8 => { // core, 101 -> 77 records
                w.extend([t(0,1,2),c(3,0),c(4,3),c(5,4),c(6,5)]);
                for i in 0..4{w.extend([t(7-i,8+i,6-i),t(1,6-i,9+i)]);}
                w.extend([t(3,12,0),t(0,1,13),t(0,14,2),t(1,13,14),t(0,14,2),t(0,15,16),t(2,14,15)]);
                w.extend([t(1,13,14),t(2,14,15),t(0,15,16),t(3,12,0)]);
                for i in 0..4{w.extend([t(4+i,11-i,3+i)]);}
                for j in (1..5).rev(){w.push(w[j]);}
                w.extend([t(0,14,16),t(1,2,14),t(0,14,16),x(16),t(16,17,18)]);
                for i in 0..4{w.extend([x(19+i)]);}
                w.extend([t(16,23,14),t(14,19,15),t(15,20,24),t(21,24,25),t(22,25,18)]);
                for j in (41..45).rev(){w.push(w[j]);}
                w.extend([t(17,26,23)]);
                for j in (41..50).rev(){w.push(w[j]);}
                w.extend_from_within(37..41);
                w.extend([t(17,26,23)]);
                for j in (0..36).rev(){w.push(w[j]);}
                w.extend([x(2),t(14,15,16),t(1,2,15),t(14,15,16),c(0,14)]);
                for j in (87..100).rev(){w.push(w[j]);}
                w.extend([x(13),t(0,13,14),t(14,15,16),t(1,2,15),t(14,15,16)]);
                w.extend_from_within(35..66);
                for j in (101..124).rev(){w.push(w[j]);}
            }
            9 => { // ring, 2550 -> 2596 records
                let lib=[
                c(0,1),c(2,3),c(4,5),c(6,7),c(8,9),c(10,11),c(12,13),c(14,15),
                c(16,17),c(18,19),c(20,21),c(22,23),c(24,25),c(26,27),c(28,29),c(30,1),
                c(30,3),c(30,5),c(30,7),c(30,9),c(30,11),c(30,13),c(30,15),c(30,17),
                c(30,19),c(30,21),c(30,23),c(30,25),c(30,27),c(30,29),c(30,31),c(0,32),
                t(30,32,33),t(34,35,30),t(36,37,35),c(2,0),c(4,2),c(6,4),c(8,6),c(10,8),
                c(12,10),c(14,12),c(16,14),c(18,16),c(20,18),c(22,20),c(24,22),c(26,24),
                c(28,26),t(30,38,31),x(31),t(31,38,28),t(28,30,29),t(28,29,26),t(26,30,27),t(26,27,24),
                t(24,30,25),t(24,25,22),t(22,30,23),t(22,23,20),t(20,30,21),t(20,21,18),t(18,30,19),t(18,19,16),
                t(16,30,17),t(16,17,14),t(14,30,15),t(14,15,12),t(12,30,13),t(12,13,10),t(10,30,11),t(10,11,8),
                t(8,30,9),t(8,9,6),t(6,30,7),t(6,7,4),t(4,30,5),t(4,5,2),t(2,30,3),t(2,3,0),
                x(0),t(0,30,1),t(0,1,32),c(33,34),t(33,35,30),t(30,32,34),c(33,31),c(1,29),
                c(3,27),c(5,25),c(7,23),c(9,21),c(11,19),c(13,17),t(31,35,33),x(29),
                t(29,35,1),t(27,35,3),t(25,35,5),t(23,35,7),t(21,35,9),t(19,35,11),t(17,35,13),c(34,33),
                c(1,31),c(3,29),c(5,27),c(7,25),c(9,23),c(11,21),c(13,19),c(15,17),
                t(33,35,34),t(31,35,1),t(29,35,3),t(27,35,5),t(25,35,7),t(23,35,9),t(21,35,11),t(19,35,13),
                t(17,35,15),t(35,39,30),c(33,39),t(30,32,39),c(39,33),t(33,35,39),t(35,40,30),c(33,40),
                t(30,32,40),c(40,33),t(33,35,40),t(35,41,30),c(33,41),t(30,32,41),c(41,33),t(33,35,41),
                t(35,42,30),c(33,42),t(30,32,42),c(42,33),t(33,35,42),t(35,43,30),c(33,43),t(30,32,43),
                c(43,33),t(33,35,43),t(35,44,30),c(33,44),t(30,32,44),c(44,33),t(33,35,44),t(35,45,30),
                c(33,45),t(30,32,45),c(45,33),t(33,35,45),t(35,46,30),c(33,46),t(30,32,46),c(46,33),
                t(33,35,46),t(35,47,30),c(33,47),t(30,32,47),c(47,33),t(33,35,47),t(31,36,33),t(29,36,1),
                t(27,36,3),t(25,36,5),t(23,36,7),t(21,36,9),t(19,36,11),t(17,36,13),t(33,36,34),t(31,36,1),
                t(29,36,3),t(27,36,5),t(25,36,7),t(23,36,9),t(21,36,11),t(19,36,13),t(17,36,15),t(33,36,39),
                t(33,36,40),t(33,36,41),t(33,36,42),t(33,36,43),t(33,36,44),t(33,36,45),t(33,36,46),t(33,36,47),
                x(27),x(25),x(23),x(21),x(19),x(17),x(15),x(13),
                x(11),x(9),x(7),x(5),x(3),x(37),c(29,47),c(27,46),
                c(25,45),c(23,44),c(21,43),c(19,42),c(17,41),c(15,40),c(13,39),c(11,34),
                c(9,33),c(7,1),c(5,3),c(29,27),c(25,23),c(21,19),c(17,15),c(13,11),
                c(9,7),t(46,47,29),t(44,45,25),t(42,43,21),t(40,41,17),t(34,39,13),t(1,33,9),t(3,47,5),
                c(47,45),c(47,43),c(47,41),c(47,39),t(36,37,47),t(46,47,27),t(44,45,23),t(42,43,19),
                t(40,41,15),t(34,39,11),t(1,33,7),c(47,46),c(47,44),c(47,42),c(47,40),c(47,34),
                c(47,1),c(46,44),c(46,42),c(46,40),c(46,34),c(46,1),t(36,37,46),c(31,11),
                c(29,13),c(27,15),c(25,17),c(23,19),c(9,47),c(7,46),c(5,45),c(3,44),
                c(1,43),c(34,41),c(39,40),c(31,29),c(27,25),c(23,9),c(7,5),c(3,1),
                t(11,13,31),t(15,17,27),t(19,47,23),t(45,46,7),t(43,44,3),t(41,42,33),t(11,40,39),c(11,15),
                c(11,46),c(11,44),c(11,42),t(36,37,11),t(11,13,29),t(15,17,25),t(19,47,9),t(45,46,5),
                t(43,44,1),t(41,42,34),c(11,13),c(11,17),c(11,47),c(11,45),c(11,43),c(11,41),
                c(13,47),c(13,45),c(13,43),c(13,41),t(36,37,13),
                ];
                let codes:&[u16]=&[
                0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,
                32,33,34,33,32,31,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,
                61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,32,33,34,33,83,32,83,15,16,17,
                18,19,20,21,22,23,24,25,26,27,28,29,30,81,78,76,74,72,70,68,66,64,62,60,58,56,54,52,49,84,34,84,
                85,82,79,77,75,73,71,69,67,65,63,61,59,57,55,53,51,48,47,46,45,44,43,42,41,40,39,38,37,36,35,80,
                31,85,84,34,84,85,31,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,86,87,88,89,90,91,92,93,50,94,
                95,96,97,98,99,100,101,102,34,94,96,97,98,99,100,101,102,86,87,88,89,90,91,92,93,103,104,105,106,107,108,109,
                110,111,112,113,95,114,115,116,117,118,119,120,34,112,113,114,115,116,117,118,119,120,104,105,106,107,108,109,110,111,103,0,
                1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,
                121,34,121,32,31,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,
                62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,32,121,34,121,122,32,122,15,16,17,18,
                19,20,21,22,23,24,25,26,27,28,29,30,81,78,76,74,72,70,68,66,64,62,60,58,56,54,52,49,84,34,84,123,
                82,79,77,75,73,71,69,67,65,63,61,59,57,55,53,51,48,47,46,45,44,43,42,41,40,39,38,37,36,35,80,31,
                123,84,34,84,123,31,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,86,87,88,89,90,91,92,93,50,94,95,
                96,97,98,99,100,101,102,34,94,96,97,98,99,100,101,102,86,87,88,89,90,91,92,93,124,104,105,106,107,108,109,110,
                111,125,113,95,114,115,116,117,118,119,120,34,125,113,114,115,116,117,118,119,120,104,105,106,107,108,109,110,111,124,0,1,
                2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,126,
                34,126,32,31,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,
                63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,32,126,34,126,127,32,127,15,16,17,18,19,
                20,21,22,23,24,25,26,27,28,29,30,81,78,76,74,72,70,68,66,64,62,60,58,56,54,52,49,84,34,84,128,82,
                79,77,75,73,71,69,67,65,63,61,59,57,55,53,51,48,47,46,45,44,43,42,41,40,39,38,37,36,35,80,31,128,
                84,34,84,128,31,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,86,87,88,89,90,91,92,93,50,94,95,96,
                97,98,99,100,101,102,34,94,96,97,98,99,100,101,102,86,87,88,89,90,91,92,93,129,104,105,106,107,108,109,110,111,
                130,113,95,114,115,116,117,118,119,120,34,130,113,114,115,116,117,118,119,120,104,105,106,107,108,109,110,111,129,0,1,2,
                3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,131,34,
                131,32,31,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,
                64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,32,131,34,131,132,32,132,15,16,17,18,19,20,
                21,22,23,24,25,26,27,28,29,30,81,78,76,74,72,70,68,66,64,62,60,58,56,54,52,49,84,34,84,133,82,79,
                77,75,73,71,69,67,65,63,61,59,57,55,53,51,48,47,46,45,44,43,42,41,40,39,38,37,36,35,80,31,133,84,
                34,84,133,31,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,86,87,88,89,90,91,92,93,50,94,95,96,97,
                98,99,100,101,102,34,94,96,97,98,99,100,101,102,86,87,88,89,90,91,92,93,134,104,105,106,107,108,109,110,111,135,
                113,95,114,115,116,117,118,119,120,34,135,113,114,115,116,117,118,119,120,104,105,106,107,108,109,110,111,134,0,1,2,3,
                4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,136,34,136,
                32,31,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,
                65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,32,136,34,136,137,32,137,15,16,17,18,19,20,21,
                22,23,24,25,26,27,28,29,30,81,78,76,74,72,70,68,66,64,62,60,58,56,54,52,49,84,34,84,138,82,79,77,
                75,73,71,69,67,65,63,61,59,57,55,53,51,48,47,46,45,44,43,42,41,40,39,38,37,36,35,80,31,138,84,34,
                84,138,31,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,86,87,88,89,90,91,92,93,50,94,95,96,97,98,
                99,100,101,102,34,94,96,97,98,99,100,101,102,86,87,88,89,90,91,92,93,139,104,105,106,107,108,109,110,111,140,113,
                95,114,115,116,117,118,119,120,34,140,113,114,115,116,117,118,119,120,104,105,106,107,108,109,110,111,139,0,1,2,3,4,
                5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,141,34,141,32,
                31,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,
                66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,32,141,34,141,142,32,142,15,16,17,18,19,20,21,22,
                23,24,25,26,27,28,29,30,81,78,76,74,72,70,68,66,64,62,60,58,56,54,52,49,84,34,84,143,82,79,77,75,
                73,71,69,67,65,63,61,59,57,55,53,51,48,47,46,45,44,43,42,41,40,39,38,37,36,35,80,31,143,84,34,84,
                143,31,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,86,87,88,89,90,91,92,93,50,94,95,96,97,98,99,
                100,101,102,34,94,96,97,98,99,100,101,102,86,87,88,89,90,91,92,93,144,104,105,106,107,108,109,110,111,145,113,95,
                114,115,116,117,118,119,120,34,145,113,114,115,116,117,118,119,120,104,105,106,107,108,109,110,111,144,0,1,2,3,4,5,
                6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,146,34,146,32,31,
                35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,
                67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,32,146,34,146,147,32,147,15,16,17,18,19,20,21,22,23,
                24,25,26,27,28,29,30,81,78,76,74,72,70,68,66,64,62,60,58,56,54,52,49,84,34,84,148,82,79,77,75,73,
                71,69,67,65,63,61,59,57,55,53,51,48,47,46,45,44,43,42,41,40,39,38,37,36,35,80,31,148,84,34,84,148,
                31,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,86,87,88,89,90,91,92,93,50,94,95,96,97,98,99,100,
                101,102,34,94,96,97,98,99,100,101,102,86,87,88,89,90,91,92,93,149,104,105,106,107,108,109,110,111,150,113,95,114,
                115,116,117,118,119,120,34,150,113,114,115,116,117,118,119,120,104,105,106,107,108,109,110,111,149,0,1,2,3,4,5,6,
                7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,151,34,151,32,31,35,
                36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,
                68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,32,151,34,151,152,32,152,15,16,17,18,19,20,21,22,23,24,
                25,26,27,28,29,30,81,78,76,74,72,70,68,66,64,62,60,58,56,54,52,49,84,34,84,153,82,79,77,75,73,71,
                69,67,65,63,61,59,57,55,53,51,48,47,46,45,44,43,42,41,40,39,38,37,36,35,80,31,153,84,34,84,153,31,
                0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,86,87,88,89,90,91,92,93,50,94,95,96,97,98,99,100,101,
                102,34,94,96,97,98,99,100,101,102,86,87,88,89,90,91,92,93,154,104,105,106,107,108,109,110,111,155,113,95,114,115,
                116,117,118,119,120,34,155,113,114,115,116,117,118,119,120,104,105,106,107,108,109,110,111,154,0,1,2,3,4,5,6,7,
                8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,156,34,156,32,31,35,36,
                37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,
                69,70,71,72,73,74,75,76,77,78,79,80,81,82,32,156,34,156,157,32,157,15,16,17,18,19,20,21,22,23,24,25,
                26,27,28,29,30,81,78,76,74,72,70,68,66,64,62,60,58,56,54,52,49,84,34,84,158,82,79,77,75,73,71,69,
                67,65,63,61,59,57,55,53,51,48,47,46,45,44,43,42,41,40,39,38,37,36,35,80,31,158,84,34,84,158,31,0,
                1,2,3,4,5,6,7,8,9,10,11,12,13,14,86,87,88,89,90,91,92,93,50,94,95,96,97,98,99,100,101,102,
                34,94,96,97,98,99,100,101,102,86,87,88,89,90,91,92,93,159,104,105,106,107,108,109,110,111,160,113,95,114,115,116,
                117,118,119,120,34,160,113,114,115,116,117,118,119,120,104,105,106,107,108,109,110,111,159,0,1,2,3,4,5,6,7,8,
                9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,161,34,161,32,31,35,36,37,
                38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,
                70,71,72,73,74,75,76,77,78,79,80,81,82,32,161,34,161,162,32,162,15,16,17,18,19,20,21,22,23,24,25,26,
                27,28,29,30,81,78,76,74,72,70,68,66,64,62,60,58,56,54,52,49,84,34,84,163,82,79,77,75,73,71,69,67,
                65,63,61,59,57,55,53,51,48,47,46,45,44,43,42,41,40,39,38,37,36,35,80,31,163,84,34,84,163,31,0,1,
                2,3,4,5,6,7,8,9,10,11,12,13,14,86,87,88,89,90,91,92,93,50,94,95,96,97,98,99,100,101,102,34,
                94,96,97,98,99,100,101,102,86,87,88,89,90,91,92,93,164,104,105,106,107,108,109,110,111,165,113,95,114,115,116,117,
                118,119,120,34,165,113,114,115,116,117,118,119,120,104,105,106,107,108,109,110,111,164,0,1,2,3,4,5,6,7,8,9,
                10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,33,32,31,35,36,37,38,
                39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,
                71,72,73,74,75,76,77,78,79,80,81,82,32,33,34,33,83,32,83,15,16,17,18,19,20,21,22,23,24,25,26,27,
                28,29,30,81,78,76,74,72,70,68,66,64,62,60,58,56,54,52,49,84,34,84,85,82,79,77,75,73,71,69,67,65,
                63,61,59,57,55,53,51,48,47,46,45,44,43,42,41,40,39,38,37,36,35,80,31,85,84,34,84,85,31,0,1,2,
                3,4,5,6,7,8,9,10,11,12,13,14,86,87,88,89,90,91,92,93,50,166,95,167,168,169,170,171,172,173,86,87,
                88,89,90,91,92,93,103,104,105,106,107,108,109,110,111,174,175,95,176,177,178,179,180,181,182,104,105,106,107,108,109,110,
                111,103,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,
                30,31,32,121,34,121,32,31,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,
                59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,32,121,34,121,122,32,122,15,
                16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,81,78,76,74,72,70,68,66,64,62,60,58,56,54,52,49,84,
                34,84,123,82,79,77,75,73,71,69,67,65,63,61,59,57,55,53,51,48,47,46,45,44,43,42,41,40,39,38,37,36,
                35,80,31,123,84,34,84,123,31,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,86,87,88,89,90,91,92,93,
                50,166,95,167,168,169,170,171,172,173,86,87,88,89,90,91,92,93,124,104,105,106,107,108,109,110,111,183,175,95,176,177,
                178,179,180,181,182,104,105,106,107,108,109,110,111,124,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,
                18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,126,34,126,32,31,35,36,37,38,39,40,41,42,43,44,45,46,
                47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,
                79,80,81,82,32,126,34,126,127,32,127,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,81,78,76,74,72,
                70,68,66,64,62,60,58,56,54,52,49,84,34,84,128,82,79,77,75,73,71,69,67,65,63,61,59,57,55,53,51,48,
                47,46,45,44,43,42,41,40,39,38,37,36,35,80,31,128,84,34,84,128,31,0,1,2,3,4,5,6,7,8,9,10,
                11,12,13,14,86,87,88,89,90,91,92,93,50,166,95,167,168,169,170,171,172,173,86,87,88,89,90,91,92,93,129,104,
                105,106,107,108,109,110,111,184,175,95,176,177,178,179,180,181,182,104,105,106,107,108,109,110,111,129,0,1,2,3,4,5,
                6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,131,34,131,32,31,
                35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,
                67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,32,131,34,131,132,32,132,15,16,17,18,19,20,21,22,23,
                24,25,26,27,28,29,30,81,78,76,74,72,70,68,66,64,62,60,58,56,54,52,49,84,34,84,133,82,79,77,75,73,
                71,69,67,65,63,61,59,57,55,53,51,48,47,46,45,44,43,42,41,40,39,38,37,36,35,80,31,133,84,34,84,133,
                31,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,86,87,88,89,90,91,92,93,50,166,95,167,168,169,170,171,
                172,173,86,87,88,89,90,91,92,93,134,104,105,106,107,108,109,110,111,185,175,95,176,177,178,179,180,181,182,104,105,106,
                107,108,109,110,111,134,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,
                26,27,28,29,30,31,32,136,34,136,32,31,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,
                55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,32,136,34,136,
                137,32,137,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,81,78,76,74,72,70,68,66,64,62,60,58,56,
                54,52,49,84,34,84,138,82,79,77,75,73,71,69,67,65,63,61,59,57,55,53,51,48,47,46,45,44,43,42,41,40,
                39,38,37,36,35,80,31,138,84,34,84,138,31,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,86,87,88,89,
                90,91,92,93,50,166,95,167,168,169,170,171,172,173,86,87,88,89,90,91,92,93,139,104,105,106,107,108,109,110,111,186,
                175,95,176,177,178,179,180,181,182,104,105,106,107,108,109,110,111,139,0,1,2,3,4,5,6,7,8,9,10,11,12,13,
                14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,141,34,141,32,31,35,36,37,38,39,40,41,42,
                43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,
                75,76,77,78,79,80,81,82,32,141,34,141,142,32,142,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,81,
                78,76,74,72,70,68,66,64,62,60,58,56,54,52,49,84,34,84,143,82,79,77,75,73,71,69,67,65,63,61,59,57,
                55,53,51,48,47,46,45,44,43,42,41,40,39,38,37,36,35,80,31,143,84,34,84,143,31,0,1,2,3,4,5,6,
                7,8,9,10,11,12,13,14,86,87,88,89,90,91,92,93,50,166,95,167,168,169,170,171,172,173,86,87,88,89,90,91,
                92,93,144,104,105,106,107,108,109,110,111,187,175,95,176,177,178,179,180,181,182,104,105,106,107,108,109,110,111,144,0,1,
                2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,146,
                34,146,32,31,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,
                63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,32,146,34,146,147,32,147,15,16,17,18,19,
                20,21,22,23,24,25,26,27,28,29,30,81,78,76,74,72,70,68,66,64,62,60,58,56,54,52,49,84,34,84,148,82,
                79,77,75,73,71,69,67,65,63,61,59,57,55,53,51,48,47,46,45,44,43,42,41,40,39,38,37,36,35,80,31,148,
                84,34,84,148,31,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,86,87,88,89,90,91,92,93,50,166,95,167,
                168,169,170,171,172,173,86,87,88,89,90,91,92,93,149,104,105,106,107,108,109,110,111,188,175,95,176,177,178,179,180,181,
                182,104,105,106,107,108,109,110,111,149,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,
                22,23,24,25,26,27,28,29,30,31,32,151,34,151,32,31,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,
                51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,
                32,151,34,151,152,32,152,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,81,78,76,74,72,70,68,66,64,
                62,60,58,56,54,52,49,84,34,84,153,82,79,77,75,73,71,69,67,65,63,61,59,57,55,53,51,48,47,46,45,44,
                43,42,41,40,39,38,37,36,35,80,31,153,84,34,84,153,31,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,
                86,87,88,89,90,91,92,93,50,166,95,167,168,169,170,171,172,173,86,87,88,89,90,91,92,93,154,104,105,106,107,108,
                109,110,111,189,175,95,176,177,178,179,180,181,182,104,105,106,107,108,109,110,111,154,0,1,2,3,4,5,6,7,8,9,
                10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,156,34,156,32,31,35,36,37,38,
                39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,
                71,72,73,74,75,76,77,78,79,80,81,82,32,156,34,156,157,32,157,15,16,17,18,19,20,21,22,23,24,25,26,27,
                28,29,30,81,78,76,74,72,70,68,66,64,62,60,58,56,54,52,49,84,34,84,158,82,79,77,75,73,71,69,67,65,
                63,61,59,57,55,53,51,48,47,46,45,44,43,42,41,40,39,38,37,36,35,80,31,158,84,34,84,158,31,0,1,2,
                3,4,5,6,7,8,9,10,11,12,13,14,86,87,88,89,90,91,92,93,50,166,95,167,168,169,170,171,172,173,86,87,
                88,89,90,91,92,93,159,104,105,106,107,108,109,110,111,190,175,95,176,177,178,179,180,181,182,104,105,106,107,108,109,110,
                111,159,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,
                30,31,32,161,34,161,32,31,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,
                59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,32,161,34,161,162,32,162,15,
                16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,81,78,76,74,72,70,68,66,64,62,60,58,56,54,52,49,84,
                34,84,163,82,79,77,75,73,71,69,67,65,63,61,59,57,55,53,51,48,47,46,45,44,43,42,41,40,39,38,37,36,
                35,80,31,163,84,34,84,163,31,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,86,87,88,89,90,91,92,93,
                50,166,95,167,168,169,170,171,172,173,86,87,88,89,90,91,92,93,164,104,105,106,107,108,109,110,111,191,175,95,176,177,
                178,179,180,181,182,104,105,106,107,108,109,110,111,164,95,192,193,194,195,196,197,198,199,200,201,202,203,204,205,206,207,208,
                209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,224,225,226,227,228,229,230,219,220,221,222,223,224,231,232,233,234,
                235,164,236,164,235,234,233,232,231,237,238,239,240,241,242,232,233,234,235,164,243,244,245,246,247,248,236,248,247,246,245,244,
                243,164,235,234,233,232,225,226,227,228,229,230,249,250,251,252,253,254,253,252,251,250,249,206,207,208,209,210,211,212,213,214,
                215,216,217,218,255,256,257,258,259,260,261,262,263,264,137,265,266,267,268,269,270,271,83,272,273,274,275,276,277,267,268,269,
                270,271,83,278,279,92,280,281,282,283,282,281,280,92,279,278,284,285,286,287,288,289,279,92,280,281,282,290,291,292,293,294,
                295,283,295,294,293,292,291,290,282,281,280,92,279,272,273,274,275,276,277,93,296,297,298,299,300,299,298,297,296,93,255,256,
                257,258,259,260,261,262,263,264,137,265,266,205,95,192,193,194,195,196,197,198,199,200,201,202,203,204,
                ];
                w.extend(codes.iter().map(|&i|lib[i as usize]));
            }
            10 => { // tensor, 3130 -> 3011 records
                let lib=[
                c(0,1),c(2,3),c(2,4),c(2,5),c(2,6),c(2,7),t(1,8,2),c(6,9),
                t(1,10,6),c(6,11),t(1,12,6),c(1,6),c(1,7),c(13,0),t(13,14,1),t(1,8,5),
                c(6,15),c(6,5),c(1,15),c(1,5),c(1,11),c(1,9),c(0,7),c(5,3),
                c(5,4),c(5,15),c(6,3),c(6,4),c(1,3),t(0,14,1),c(16,13),t(16,17,0),
                c(2,15),c(2,9),c(2,11),t(1,10,2),t(1,12,2),c(0,2),c(0,3),c(9,3),
                t(1,8,9),c(13,5),c(2,18),c(0,18),c(0,9),c(11,15),c(11,9),t(1,8,11),
                c(1,4),c(1,2),t(13,17,0),c(19,16),t(19,20,13),c(1,0),c(7,11),c(7,5),
                c(7,15),t(0,10,7),c(1,13),t(10,13,2),c(10,8),t(0,8,2),t(0,12,11),c(10,12),
                t(12,13,6),c(0,13),c(12,8),c(11,5),c(11,3),t(8,13,11),t(12,13,11),c(7,3),
                t(10,13,7),c(13,7),c(13,11),c(0,11),c(13,15),c(0,15),c(13,4),t(12,13,2),
                c(15,4),t(0,8,15),t(10,13,9),t(8,13,9),t(0,8,11),c(13,2),c(1,18),c(0,6),
                c(13,9),c(13,3),t(16,20,13),t(19,21,16),c(22,19),c(23,22),t(23,24,19),t(8,13,7),
                t(12,13,7),c(18,5),t(12,13,18),c(18,9),c(18,4),t(0,8,18),c(18,3),c(7,18),
                c(7,6),c(18,6),c(18,15),t(1,8,18),t(8,13,2),c(13,6),c(0,5),c(7,9),
                t(1,12,7),t(8,13,6),t(0,12,5),t(1,10,18),t(1,8,7),c(13,18),c(0,4),c(18,11),
                t(8,13,18),t(0,8,7),c(7,4),c(11,4),t(0,10,11),t(1,8,6),c(9,5),c(9,15),
                t(1,12,9),t(0,8,9),t(1,10,9),t(21,22,16),t(1,10,7),t(10,13,18),t(1,12,18),c(9,4),
                t(0,12,9),t(0,10,18),t(22,24,19),x(23),c(25,22),t(0,12,18),t(12,13,5),t(0,8,5),
                t(8,13,15),t(1,10,11),c(16,5),t(1,10,5),t(0,12,2),t(0,12,7),t(10,13,6),t(0,10,5),
                c(4,3),t(10,13,4),t(0,10,9),t(0,8,6),t(8,13,5),t(0,12,6),t(8,13,3),t(0,10,2),
                c(16,2),c(16,18),c(16,9),c(16,4),c(16,3),t(0,10,6),c(1,16),t(12,16,6),
                c(13,16),t(8,16,2),t(10,16,2),c(15,3),t(8,16,5),t(1,12,4),c(0,16),t(10,16,5),
                t(12,16,2),t(8,16,11),t(8,16,9),t(8,16,3),c(16,7),c(16,11),t(12,16,3),t(8,16,18),
                t(10,16,18),c(16,6),c(16,15),t(10,16,7),t(8,13,4),t(10,16,6),t(12,16,9),t(8,16,7),
                t(12,16,5),t(8,16,6),t(1,12,5),t(12,16,7),t(12,13,9),t(12,16,11),t(0,10,4),t(10,13,5),
                t(12,16,18),t(12,16,15),
                ];
                let codes:&[u16]=&[
                0,1,2,3,4,5,6,3,4,5,7,8,9,10,9,11,12,0,13,14,15,16,8,16,17,9,10,17,9,18,19,20,
                11,21,0,22,23,24,25,15,23,24,25,26,27,17,8,17,16,9,10,26,27,16,7,9,28,11,0,29,13,30,31,29,
                32,33,34,4,6,2,33,4,35,32,34,2,36,2,0,37,38,22,39,40,39,26,27,7,9,8,9,16,10,26,27,16,
                7,28,21,20,0,13,41,14,4,42,5,6,4,42,5,27,16,17,7,8,16,7,9,10,9,18,11,0,43,44,45,46,
                47,45,46,3,34,35,3,34,16,7,10,16,17,48,49,28,0,29,13,50,30,51,52,50,29,34,33,7,2,27,1,49,
                11,20,21,19,18,28,4,33,3,32,1,6,4,33,3,32,1,53,54,55,56,57,54,55,56,53,58,4,33,2,59,4,
                33,2,58,60,4,33,3,32,61,4,33,3,32,60,45,62,45,63,7,27,64,7,27,63,65,58,66,67,68,69,67,68,
                66,65,58,14,58,67,45,68,70,67,45,68,58,66,4,6,4,66,58,55,71,72,55,71,58,37,49,73,12,43,11,74,
                75,20,44,21,41,19,76,77,18,78,38,13,29,13,30,31,29,2,49,11,21,19,18,48,28,66,60,5,42,4,3,32,
                6,5,42,4,3,32,66,60,65,4,3,79,4,3,65,66,80,81,80,66,63,34,1,79,34,1,63,66,60,4,34,2,
                61,4,34,2,66,60,65,58,39,82,39,65,58,65,58,83,65,58,14,58,66,60,46,67,69,46,67,66,60,58,53,60,
                84,60,53,85,12,43,86,87,11,75,20,88,41,19,78,89,13,29,13,50,30,90,51,91,92,93,94,91,90,50,29,33,
                3,2,12,19,48,95,58,66,83,66,58,65,63,55,56,71,96,55,56,71,63,65,65,58,63,97,98,97,63,65,58,66,
                60,99,100,101,99,100,66,60,53,99,97,102,101,99,97,102,53,66,103,104,54,55,56,95,103,104,54,55,56,66,14,105,
                99,106,107,105,99,106,58,60,5,42,32,108,5,42,32,60,58,53,66,4,33,3,1,61,4,33,3,1,66,53,85,37,
                73,12,43,109,74,88,44,110,19,77,78,89,38,28,13,29,13,30,31,29,34,3,32,2,49,12,86,20,21,18,53,103,
                56,57,103,56,53,66,33,2,108,33,2,66,60,5,34,33,2,1,6,5,34,33,2,1,60,111,55,56,112,111,55,56,
                58,9,7,16,27,113,9,7,16,27,58,65,104,54,111,71,72,104,54,111,71,65,14,53,63,23,114,23,63,53,99,97,
                106,102,115,99,97,106,102,66,103,111,56,116,103,111,56,66,65,58,60,5,4,3,108,5,4,3,60,65,58,85,49,73,
                22,12,117,43,11,74,75,20,19,18,118,48,89,38,28,13,29,13,50,30,51,52,50,29,119,97,32,49,86,11,28,103,
                54,111,56,71,116,103,54,111,56,71,66,105,119,97,120,105,119,97,66,42,32,79,42,32,65,63,111,56,96,111,56,63,
                65,53,66,111,121,111,66,53,60,55,122,121,55,122,60,53,67,45,123,124,67,45,123,53,14,63,9,7,10,9,7,63,
                58,66,60,9,17,113,9,17,66,60,58,73,117,86,109,87,44,110,48,38,13,29,13,30,31,29,5,119,97,32,86,20,
                21,18,105,120,105,104,54,55,122,71,72,104,54,55,122,71,3,32,79,3,32,17,16,125,17,16,63,126,127,128,126,127,
                63,46,45,123,68,124,46,45,123,68,53,60,129,60,53,14,126,127,39,130,126,127,39,58,9,113,9,58,58,66,127,83,
                127,66,58,73,117,86,109,87,20,88,44,21,19,76,18,48,89,38,28,13,29,13,50,30,90,51,92,131,90,50,29,1,
                42,6,1,42,5,122,54,104,132,54,2,36,12,49,18,0,118,68,67,47,68,67,55,111,54,132,3,33,36,32,33,28,
                86,12,21,49,19,0,13,14,102,106,119,107,102,106,119,71,56,103,132,71,122,56,55,111,54,104,103,1,42,5,36,3,
                42,5,21,20,86,0,87,77,38,68,123,45,67,46,47,68,123,45,67,46,71,55,103,132,55,103,33,36,33,20,49,48,
                28,0,29,13,30,31,29,111,32,2,1,71,12,11,18,28,71,112,71,54,55,56,71,95,54,55,56,71,66,60,103,111,
                122,121,103,111,122,66,60,65,111,55,56,122,96,111,55,56,122,65,105,100,102,133,105,100,102,58,63,5,42,4,33,3,
                2,1,79,5,42,4,33,3,2,1,63,58,53,5,4,33,32,61,5,4,33,32,53,14,65,58,103,111,122,71,95,103,
                111,122,71,65,58,63,105,97,106,100,102,134,105,97,106,100,102,63,58,5,42,32,79,5,42,32,58,85,37,73,22,12,
                117,86,109,74,88,44,110,76,77,18,48,13,29,13,50,30,51,52,50,29,111,32,12,86,11,20,18,48,28,97,106,102,
                107,97,106,102,66,127,129,127,66,126,135,39,136,126,135,39,5,33,3,1,79,5,33,3,1,60,4,34,32,2,1,108,
                4,34,32,2,1,60,5,4,108,5,4,65,58,105,119,97,133,105,119,97,65,58,63,99,100,102,134,99,100,102,63,14,
                40,53,99,97,137,99,97,53,66,60,105,99,106,100,102,107,105,99,106,100,102,66,60,73,12,117,43,86,109,87,88,21,
                110,19,77,18,118,48,89,38,28,13,29,13,30,31,29,4,49,12,86,11,20,28,34,2,108,34,2,60,4,2,1,108,
                4,2,1,60,65,58,63,105,97,102,98,105,97,102,63,65,58,58,4,34,2,1,79,4,34,2,1,58,99,106,101,99,
                106,60,104,56,71,116,104,56,71,60,39,136,39,14,5,42,32,2,6,5,42,32,2,66,105,119,100,102,107,105,119,100,
                102,66,58,5,33,3,1,79,5,33,3,1,58,53,55,71,57,55,71,53,37,49,22,109,11,74,75,20,21,41,110,76,
                77,78,48,28,13,29,13,50,30,90,51,91,92,138,93,139,140,138,91,90,50,29,4,32,56,122,1,49,20,21,19,18,
                28,34,3,61,34,3,111,122,132,111,122,63,106,141,106,63,66,60,103,104,54,111,55,95,103,104,54,111,55,66,60,58,
                60,56,95,56,60,58,65,58,142,65,58,14,58,60,99,97,106,100,120,99,97,106,100,60,58,5,34,33,2,6,5,34,
                33,2,53,66,60,23,143,23,66,60,53,65,58,42,4,34,3,2,59,42,4,34,3,2,65,58,49,22,117,74,20,44,
                21,76,18,48,89,38,13,29,13,30,31,29,104,111,99,32,56,122,1,49,12,86,11,20,21,19,18,28,65,144,65,66,
                60,97,101,97,66,60,53,5,61,5,53,54,111,55,56,96,54,111,55,56,53,66,100,101,100,66,53,65,58,99,97,106,
                133,99,97,106,65,58,60,105,119,99,106,107,105,119,99,106,60,14,53,25,24,23,143,25,24,23,53,58,66,60,46,123,
                69,46,123,66,60,58,60,67,47,67,60,85,73,11,75,20,41,76,77,18,48,38,13,29,13,50,30,51,52,50,29,104,
                34,33,111,99,2,1,11,20,21,18,48,104,112,104,133,46,124,46,58,104,54,56,122,96,104,54,56,122,58,58,63,25,
                24,142,25,24,63,58,66,46,84,46,66,53,60,127,135,129,127,135,60,53,14,67,68,145,67,68,47,65,58,66,60,5,
                42,4,34,3,108,5,42,4,34,3,66,60,65,58,37,49,22,12,117,43,86,87,74,75,20,44,21,48,38,13,29,13,
                30,146,31,29,5,34,33,32,49,12,18,63,127,136,127,63,126,39,128,126,39,60,5,42,34,33,2,108,5,42,34,33,
                2,60,34,79,34,23,147,23,65,58,5,4,34,33,32,1,108,5,4,34,33,32,1,65,58,66,106,100,101,106,100,66,
                14,4,34,35,4,34,53,63,5,4,34,3,32,148,5,4,34,3,32,63,53,65,58,5,42,3,108,5,42,3,65,58,
                85,49,22,12,117,109,77,18,78,118,48,89,28,13,29,13,50,30,90,51,92,131,90,50,29,5,34,32,1,49,20,28,
                111,56,116,111,56,65,42,33,3,79,42,33,3,65,61,63,67,45,62,67,45,63,106,102,133,106,102,63,126,39,128,126,
                39,63,65,58,60,5,42,4,3,32,1,108,5,42,4,3,32,1,60,65,58,14,53,103,111,56,122,71,149,103,111,56,
                122,71,53,60,103,55,116,103,55,60,65,58,66,5,4,3,32,1,108,5,4,3,32,1,66,65,58,37,49,12,117,43,
                86,109,87,74,75,20,41,118,48,89,28,13,29,13,30,31,29,42,34,32,2,12,86,20,18,48,60,5,34,33,3,2,
                108,5,34,33,3,2,60,66,60,67,84,67,66,60,119,102,120,119,102,33,3,32,1,36,33,3,32,1,58,66,4,34,
                32,1,108,4,34,32,1,66,58,58,105,119,97,100,133,105,119,97,100,58,14,65,58,66,16,113,16,66,65,58,66,15,
                66,53,123,124,123,53,60,99,106,100,107,99,106,100,60,12,117,43,86,11,75,20,44,21,110,19,76,78,118,48,13,29,
                13,50,30,51,52,50,29,33,3,32,49,12,11,19,28,24,15,24,60,126,127,39,40,126,127,39,60,9,7,150,9,7,
                53,46,123,124,46,123,53,25,114,25,65,58,63,33,2,1,79,33,2,1,63,65,58,14,53,151,53,53,66,5,4,33,
                3,32,2,61,5,4,33,3,32,2,66,53,65,58,66,46,69,46,66,65,58,58,60,104,111,56,71,95,104,111,56,71,
                60,58,37,49,73,22,117,109,87,74,75,20,88,44,21,110,19,76,78,118,48,28,13,29,13,30,31,29,32,6,32,71,
                55,111,71,55,111,1,2,4,5,36,1,2,3,20,49,12,11,0,43,110,34,6,33,4,5,71,55,111,57,55,1,2,
                3,36,1,2,3,0,13,88,78,14,32,6,32,42,56,104,103,132,71,56,111,104,103,1,2,3,5,36,2,34,5,18,
                20,86,12,49,0,38,32,4,42,6,3,2,33,34,5,35,1,2,4,5,71,122,111,104,112,104,11,12,48,28,0,29,
                13,50,30,90,51,91,92,93,94,91,90,50,29,42,34,33,111,32,122,71,49,12,86,11,20,28,53,4,34,3,2,1,
                148,4,34,3,2,1,53,3,32,79,3,32,65,58,60,5,42,4,34,33,32,2,1,108,5,42,4,34,33,32,2,1,
                60,65,58,122,71,132,122,71,66,119,107,119,66,60,5,34,32,2,1,108,5,34,32,2,1,60,58,63,103,104,55,56,
                96,103,104,55,56,63,58,14,53,126,136,126,53,66,9,7,16,125,9,7,16,66,65,58,152,153,152,65,58,85,86,87,
                74,88,21,41,110,76,77,18,78,48,38,28,13,29,13,30,31,29,34,86,21,18,65,127,135,83,127,135,65,53,66,33,
                3,61,33,3,66,53,63,42,34,79,42,34,63,58,66,60,104,122,71,95,104,122,71,66,60,58,154,126,128,126,65,58,
                66,5,33,108,5,33,66,65,58,53,104,57,104,53,14,53,60,103,111,55,121,103,111,55,60,53,58,66,60,34,33,32,
                2,1,108,34,33,32,2,1,66,60,58,65,58,17,150,17,65,58,37,73,22,86,109,75,88,21,41,110,76,18,78,118,
                48,38,13,29,13,50,30,51,52,50,29,1,2,3,33,6,2,34,42,5,35,1,33,42,5,102,100,106,97,99,119,105,
                134,102,97,105,86,20,12,49,19,0,87,44,118,107,100,106,99,119,71,56,55,111,103,132,71,56,55,111,103,2,34,5,
                36,3,34,5,28,12,49,48,0,13,14,68,67,46,47,68,67,46,71,122,56,55,111,1,33,4,42,36,1,2,4,42,
                0,75,110,77,38,100,106,97,119,107,100,106,97,119,57,71,122,56,55,111,32,3,34,42,5,36,3,34,42,5,86,49,
                18,0,29,13,30,31,29,5,2,49,11,19,18,103,111,55,72,103,111,55,119,99,115,119,99,53,9,155,9,53,64,58,
                66,4,34,108,4,34,66,58,66,7,17,155,7,17,66,53,63,55,71,149,55,71,63,53,14,58,60,5,4,33,3,1,
                108,5,4,33,3,1,60,58,53,63,97,106,102,141,97,106,102,63,53,65,58,99,100,120,99,100,65,58,85,37,12,86,
                109,74,75,20,88,44,21,110,19,118,48,28,13,29,13,50,30,90,51,92,131,90,50,29,4,34,32,2,12,86,11,20,
                21,18,65,66,60,25,24,156,25,24,66,60,65,105,99,97,102,98,105,99,97,102,42,3,59,42,3,60,9,7,16,155,
                9,7,16,60,105,100,115,105,100,25,15,25,65,58,66,7,113,7,66,65,58,14,66,17,27,125,17,27,66,53,63,136,
                63,53,97,100,115,97,100,85,12,43,86,109,20,88,44,21,41,19,18,78,118,48,13,29,13,30,31,29,5,105,34,33,
                32,100,49,20,21,18,28,16,27,157,16,27,65,58,60,5,33,108,5,33,60,65,58,58,54,55,95,54,55,58,42,1,
                79,42,1,66,5,33,2,1,6,5,33,2,1,66,60,158,60,14,58,66,34,33,1,108,34,33,1,66,58,53,54,111,
                71,121,54,111,71,53,60,116,60,53,66,60,46,67,45,123,84,46,67,45,123,66,60,53,85,37,49,12,117,43,109,74,
                20,44,21,19,76,78,118,89,38,13,29,13,50,30,51,52,50,29,105,32,106,100,123,1,49,12,86,20,19,97,98,97,
                7,16,27,26,10,7,16,27,26,53,7,17,27,26,155,7,17,27,26,53,5,42,34,33,32,159,5,42,34,33,32,65,
                66,24,156,24,66,65,58,60,69,60,58,103,55,71,132,103,55,71,14,3,2,35,3,2,66,40,66,58,126,39,83,126,
                39,58,37,73,19,76,77,28,13,29,13,30,31,29,4,33,3,106,2,123,19,18,28,66,127,129,127,66,5,4,34,33,
                6,5,4,34,33,135,130,135,53,66,60,126,135,129,126,135,66,60,53,60,69,60,98,65,4,59,4,65,14,63,126,128,
                126,63,4,3,32,35,4,3,32,53,143,53,37,49,87,11,74,88,44,21,41,110,77,78,89,13,1,27,7,160,161,162,
                146,163,164,85,73,117,109,41,44,38,12,11,48,17,16,27,165,16,17,166,9,167,27,9,166,0,168,166,5,4,33,3,
                169,3,33,4,5,168,32,2,170,2,166,58,4,59,32,58,0,13,66,60,80,171,81,171,80,14,20,19,18,28,168,166,
                25,24,23,172,23,24,25,60,66,166,168,0,15,0,29,13,30,31,22,43,75,118,38,126,127,136,127,126,29,20,21,28,
                173,0,46,47,46,58,66,60,32,1,108,1,32,4,60,66,58,0,13,174,25,175,25,174,14,49,11,21,19,18,48,28,
                99,107,99,58,5,4,2,108,2,5,66,60,34,32,108,32,34,60,58,0,58,33,108,33,4,66,58,0,29,13,50,30,
                51,52,50,29,1,27,33,7,34,160,162,146,163,164,85,73,74,88,76,89,37,43,75,44,77,118,38,49,11,20,21,19,
                18,48,28,63,34,33,1,176,34,63,53,66,68,84,68,53,58,142,54,55,122,71,72,71,122,55,54,58,65,168,60,67,
                45,177,45,67,66,168,58,168,4,32,2,169,1,2,32,33,4,60,168,65,58,14,49,12,11,20,21,19,18,48,53,55,
                71,57,71,55,53,174,166,67,45,68,177,68,45,67,174,66,4,34,3,32,2,1,169,1,2,32,3,34,4,166,13,29,
                13,30,31,43,87,75,67,45,123,68,84,68,123,45,67,29,49,11,21,19,18,48,28,60,5,42,4,3,32,6,32,42,
                5,66,166,39,178,39,60,166,65,168,34,33,2,1,169,3,34,168,63,79,1,2,63,79,33,4,58,65,168,179,168,58,
                14,12,86,11,20,19,66,60,126,40,126,60,66,58,70,58,13,29,13,50,30,90,51,91,92,93,94,91,90,50,29,32,
                33,34,160,180,161,181,164,117,109,74,88,41,76,37,43,75,44,118,38,12,19,48,99,97,102,134,99,58,168,63,182,63,
                168,58,65,5,4,34,79,4,5,65,53,60,101,102,97,60,53,14,12,19,28,166,27,26,167,26,27,166,63,33,32,36,
                63,58,5,42,4,3,108,32,34,65,2,59,2,3,33,42,5,65,58,53,60,32,61,32,4,60,174,119,99,102,183,102,
                99,119,174,53,13,29,13,30,60,103,111,56,95,56,111,103,60,31,22,43,75,118,38,29,49,12,86,20,21,18,66,5,
                4,32,1,6,32,5,66,53,174,105,119,97,106,100,184,100,106,97,119,105,174,53,58,63,33,3,79,3,63,58,65,66,
                5,2,108,1,2,33,4,5,65,14,49,12,11,20,19,18,48,28,60,42,4,32,2,1,6,2,32,42,166,170,1,166,
                53,174,5,33,3,2,169,2,3,33,60,66,174,53,65,58,168,1,169,1,4,5,168,65,58,13,29,13,50,30,51,52,
                50,29,5,180,161,185,162,186,164,74,88,41,76,89,87,44,110,38,49,12,86,11,20,19,18,28,174,55,187,55,174,63,
                54,149,54,63,166,119,100,102,183,102,100,119,166,58,66,60,67,45,123,69,123,45,67,60,58,34,33,3,176,3,33,34,
                65,188,66,65,53,54,111,55,56,122,149,122,56,55,111,54,53,14,86,20,19,48,9,7,125,7,9,58,168,174,66,60,
                126,178,126,60,174,168,58,13,29,13,30,31,87,44,38,29,86,20,21,18,58,17,16,113,16,66,9,7,27,26,150,26,
                27,17,9,58,63,10,7,53,65,46,45,123,68,69,46,65,168,174,60,177,68,123,45,60,174,168,53,14,86,20,21,19,
                18,48,28,9,10,63,58,66,7,16,113,66,168,17,26,189,26,16,17,7,9,168,58,13,29,13,50,30,90,51,92,131,
                90,50,29,33,111,5,160,180,161,185,181,162,186,73,117,88,76,89,22,43,44,110,77,118,86,20,19,28,168,166,63,126,
                190,126,166,168,0,58,5,42,34,33,3,108,3,33,34,42,5,58,0,13,14,49,86,21,18,168,166,60,191,60,34,33,
                32,169,32,33,166,168,58,103,56,71,96,71,56,103,63,58,0,58,60,5,42,2,1,108,1,2,34,42,60,4,33,59,
                33,4,5,58,166,66,25,23,172,23,25,166,0,29,13,30,31,37,22,44,110,77,60,17,26,155,26,17,60,174,3,169,
                66,174,29,12,11,18,28,4,33,32,6,32,3,33,166,66,60,126,127,178,126,66,65,168,39,190,39,127,166,168,65,58,
                63,42,33,2,1,79,1,2,63,58,53,111,56,121,56,111,60,53,14,12,86,18,48,166,66,103,111,122,71,191,71,122,
                111,103,66,166,53,3,148,3,33,4,42,53,65,58,105,97,106,100,102,133,102,100,106,97,105,65,58,13,29,13,50,30,
                51,52,50,29,32,111,185,181,146,186,163,73,117,74,88,41,76,78,89,43,87,110,77,118,38,12,86,11,20,18,48,28,
                5,34,3,2,108,2,3,5,60,42,33,169,33,34,4,42,60,53,66,105,119,99,106,100,101,100,106,99,119,105,66,53,
                126,127,135,128,135,127,126,174,63,24,23,192,23,24,63,166,66,60,9,7,17,27,26,193,7,9,60,166,174,65,97,102,
                120,102,97,65,14,12,86,21,19,18,48,28,99,97,107,99,166,60,16,193,26,27,16,17,60,66,166,53,129,53,13,29,
                13,30,106,133,106,97,31,37,22,75,110,77,66,104,111,56,121,56,111,104,29,49,12,86,11,20,28,105,97,102,107,102,
                97,105,65,58,60,103,55,56,95,56,55,103,60,66,65,168,5,42,4,34,3,32,2,1,176,1,2,32,3,34,4,42,
                5,168,58,14,49,11,20,21,48,28,5,42,4,34,33,3,2,36,2,33,4,42,58,1,108,1,3,34,5,104,56,71,
                72,71,56,104,58,53,60,17,16,155,16,17,60,53,13,29,13,50,30,90,51,91,92,138,93,139,140,138,91,90,50,29,
                111,99,4,104,160,180,146,186,85,73,117,74,88,41,89,22,87,77,118,38,49,20,21,19,63,25,114,25,63,174,66,99,
                183,66,174,60,105,102,120,102,99,105,60,66,54,55,56,122,191,56,55,54,66,174,166,104,111,191,122,111,104,166,174,58,
                142,65,127,135,82,135,127,65,58,14,49,20,21,48,28,53,23,114,23,53,65,58,168,5,42,4,34,32,2,169,2,32,
                42,5,168,33,3,59,3,33,34,4,65,58,13,29,13,30,31,75,77,38,174,9,7,17,16,26,193,26,16,17,7,9,
                174,29,49,12,86,11,20,21,19,18,28,105,119,97,100,115,97,119,105,65,127,82,127,58,5,4,34,33,32,2,108,2,
                32,33,34,4,5,65,63,98,100,63,58,14,11,20,18,48,53,65,66,24,156,24,66,65,53,58,46,67,45,68,69,68,
                45,67,46,168,60,123,177,123,60,168,63,46,67,70,67,46,63,58,13,29,13,50,30,51,52,50,29,1,2,32,111,99,
                104,5,160,161,185,146,163,164,85,109,74,78,89,37,43,87,77,38,11,20,21,18,48,174,127,135,190,135,127,63,25,24,
                194,24,25,63,58,168,66,60,45,123,177,123,45,66,174,46,177,46,60,168,58,14,49,86,18,48,5,4,34,33,3,1,
                6,1,34,5,65,58,66,60,42,32,108,32,3,42,66,65,5,34,59,34,168,3,1,169,33,5,168,58,13,29,13,30,
                42,34,32,79,42,31,22,77,118,66,33,61,1,32,3,33,34,4,60,66,29,49,12,18,104,54,111,122,71,116,71,53,
                60,32,2,61,60,53,65,168,55,56,195,122,56,55,111,54,104,168,58,168,33,170,2,32,33,168,63,126,39,196,39,126,
                63,65,58,14,49,12,18,48,28,66,5,42,3,6,3,42,5,66,65,58,168,103,104,54,55,187,55,54,104,103,168,63,
                105,119,106,98,106,119,105,63,65,58,13,29,13,50,30,90,51,92,131,90,50,29,1,2,42,5,161,186,163,109,74,41,
                76,78,89,37,87,77,49,86,18,48,28,33,32,2,59,33,53,111,56,149,56,111,53,174,5,4,1,170,1,4,5,174,
                53,66,42,3,61,32,3,42,66,53,174,119,97,183,97,174,60,105,99,102,107,102,99,119,105,166,63,5,42,1,176,1,
                2,42,5,63,166,14,49,12,18,28,166,66,103,55,191,55,103,60,66,166,65,58,5,42,4,34,33,32,79,32,33,65,
                3,2,1,108,1,34,4,42,5,58,13,29,13,30,32,59,3,31,43,75,44,110,118,174,66,172,174,60,24,143,24,60,
                66,29,12,86,20,18,48,63,9,7,17,10,17,7,9,63,58,168,42,4,34,33,1,169,1,2,32,33,34,4,42,168,
                60,99,100,120,100,99,58,14,12,86,11,20,21,19,48,166,123,197,123,166,58,168,119,99,106,183,106,99,119,60,168,58,
                53,66,9,17,16,27,155,27,16,17,9,66,53,13,29,13,50,30,51,52,50,29,71,122,33,111,34,180,185,162,117,74,
                88,76,89,37,22,87,77,38,49,12,11,20,21,18,48,66,67,45,123,68,47,68,123,45,66,166,46,177,67,46,166,174,
                63,126,127,39,190,39,127,126,174,53,33,148,33,63,53,14,49,21,18,48,28,53,174,5,4,34,3,32,2,1,176,2,
                32,34,174,53,65,58,168,33,169,33,5,168,60,156,65,104,56,122,95,122,56,104,46,67,45,123,70,123,45,67,46,58,
                13,29,13,30,66,5,32,108,1,32,3,4,5,60,66,31,22,43,87,110,118,104,56,122,71,121,29,49,18,58,66,54,
                111,55,95,56,55,111,54,66,58,0,126,127,128,127,126,0,13,14,49,11,19,28,63,105,97,106,134,106,97,105,63,168,
                166,195,71,122,104,166,168,0,58,66,5,4,2,1,108,1,4,66,58,34,3,6,34,5,166,4,33,170,2,3,33,4,
                166,0,29,13,50,30,90,51,91,92,93,94,91,90,50,29,71,122,32,33,111,42,180,185,162,146,186,163,85,73,109,87,
                110,77,38,49,12,86,11,28,183,63,103,104,55,56,122,71,195,71,122,56,55,104,103,63,66,9,17,16,27,26,125,26,
                27,16,17,9,66,60,99,97,106,100,102,101,102,100,106,97,99,53,66,5,4,3,61,3,4,5,66,53,58,168,7,193,
                60,168,58,14,86,21,18,48,28,53,152,198,152,174,111,55,122,71,195,55,111,174,53,58,96,71,122,168,66,9,16,193,
                16,7,9,66,168,58,13,29,13,30,31,37,22,75,110,118,38,5,34,33,3,32,2,1,148,3,33,29,86,21,18,126,
                135,39,40,39,135,126,166,60,7,193,60,166,58,63,27,26,64,26,7,63,58,14,86,21,18,48,17,16,125,27,16,17,
                60,4,6,4,5,60,53,174,33,176,1,2,32,33,34,174,53,65,58,106,100,120,100,106,168,184,168,65,58,13,29,13,
                50,30,51,52,50,29,2,32,33,34,5,160,185,181,162,73,117,109,88,41,78,89,22,43,87,75,110,77,118,86,21,18,
                48,28,99,106,100,141,100,106,99,24,199,24,58,4,33,3,2,1,108,3,33,4,58,5,36,1,2,5,4,33,35,33,
                4,166,66,60,103,104,191,104,103,60,166,0,100,115,100,0,13,14,49,12,86,18,48,58,104,54,55,56,122,71,95,71,
                122,56,55,66,58,103,116,54,104,103,0,168,166,126,178,126,166,168,0,29,13,30,66,5,42,4,34,108,34,4,42,5,
                31,37,75,44,110,118,60,119,99,101,119,60,66,29,49,11,19,18,53,105,101,99,105,63,103,104,54,71,149,71,54,104,
                103,63,174,60,7,17,193,17,7,60,174,58,168,66,42,3,169,42,66,168,58,53,14,12,86,20,21,19,48,28,58,60,
                5,4,33,1,108,1,3,33,4,5,60,53,174,99,100,183,100,99,174,53,65,168,63,97,106,102,200,102,106,97,63,168,
                65,58,13,29,13,50,30,90,51,92,131,90,50,29,4,34,32,2,12,86,11,20,21,18,65,66,60,25,24,156,25,24,
                66,60,65,105,99,97,102,98,105,99,97,102,42,3,59,42,3,60,9,7,16,155,9,7,16,60,105,100,115,105,100,25,
                15,25,65,58,66,7,113,7,66,65,58,14,66,17,27,125,17,27,66,53,63,136,63,53,97,100,115,97,100,85,12,43,
                86,109,20,88,44,21,41,19,18,78,118,48,13,29,13,30,31,29,5,105,34,33,32,100,49,20,21,18,28,16,27,157,
                16,27,65,58,60,5,33,108,5,33,60,65,58,58,54,55,95,54,55,58,42,1,79,42,1,66,5,33,2,1,6,5,
                33,2,1,66,60,158,60,14,58,66,34,33,1,108,34,33,1,66,58,53,54,111,71,121,54,111,71,53,60,116,60,53,
                66,60,46,67,45,123,84,46,67,45,123,66,60,53,85,37,49,12,117,43,109,74,20,44,21,19,76,78,118,89,38,13,
                29,13,50,30,51,52,50,29,1,2,100,32,3,33,4,105,181,162,146,163,164,73,74,88,41,76,78,89,37,87,44,110,
                77,118,49,12,86,11,20,21,18,4,34,3,32,2,1,35,32,4,5,42,148,1,166,4,32,176,2,32,3,34,166,174,
                60,46,177,46,60,174,53,63,148,4,42,5,63,66,9,7,17,26,155,26,17,7,9,53,65,168,60,126,178,126,60,66,
                168,65,14,19,28,63,128,63,58,4,59,23,156,23,58,13,29,13,30,3,59,3,4,31,37,87,44,110,77,29,19,18,
                28,66,5,4,34,32,6,66,166,33,2,176,2,32,33,34,4,5,168,63,80,201,80,63,166,53,66,60,25,24,143,24,
                25,60,66,53,14,49,11,21,166,126,190,126,166,168,53,174,172,168,4,33,32,170,32,33,4,174,168,53,13,
                ];
                w.extend(codes.iter().map(|&i|lib[i as usize]));
            }
            11 => { // paired, 324 -> 679 records
                let lib=[
                c(0,1),c(2,3),c(4,5),c(6,7),c(8,9),c(10,11),c(12,13),c(14,15),
                c(16,17),c(18,19),c(20,21),c(22,23),c(24,25),c(26,27),c(28,29),c(30,31),
                c(32,33),c(34,35),c(36,37),c(38,39),c(40,41),c(42,43),c(44,45),c(46,47),
                c(48,49),c(50,51),c(52,53),c(54,55),c(56,57),c(58,59),c(60,61),c(62,63),
                c(64,65),c(66,67),c(68,69),c(70,71),c(72,73),c(74,75),c(76,77),t(1,78,0),
                t(3,78,2),t(5,78,4),t(7,78,6),t(9,78,8),t(11,78,10),t(13,78,12),t(15,78,14),t(17,78,16),
                t(19,78,18),t(21,78,20),t(23,78,22),t(25,78,24),t(27,78,26),t(29,78,28),t(31,78,30),t(33,78,32),
                t(35,78,34),t(37,78,36),t(39,78,38),t(41,78,40),t(43,78,42),t(45,78,44),t(47,78,46),t(49,78,48),
                t(51,78,50),t(53,78,52),t(55,78,54),t(57,78,56),t(59,78,58),t(61,78,60),t(63,78,62),t(65,78,64),
                t(67,78,66),t(69,78,68),t(71,78,70),t(73,78,72),t(75,78,74),t(77,78,76),c(79,78),t(79,80,78),
                t(81,82,80),c(83,33),c(0,35),c(2,37),c(4,39),c(6,41),c(8,43),c(10,45),
                c(12,47),c(14,49),c(16,51),c(18,53),c(20,55),c(22,57),c(24,59),c(26,61),
                c(28,63),c(30,65),c(32,67),c(34,69),c(36,71),c(38,73),c(40,75),c(42,77),
                c(44,84),c(46,76),c(48,74),c(50,72),c(52,70),c(54,68),c(56,66),c(58,64),
                c(60,62),c(31,1),c(29,3),c(27,5),c(25,7),c(23,9),c(21,11),c(19,13),
                c(17,15),t(33,78,83),t(35,78,0),t(37,78,2),t(39,78,4),t(41,78,6),t(43,78,8),t(45,78,10),
                t(47,78,12),t(49,78,14),t(51,78,16),t(53,78,18),t(55,78,20),t(57,78,22),t(59,78,24),t(61,78,26),
                t(63,78,28),t(65,78,30),t(67,78,32),t(69,78,34),t(71,78,36),t(73,78,38),t(75,78,40),t(77,78,42),
                t(78,84,44),t(76,78,46),t(74,78,48),t(72,78,50),t(70,78,52),t(68,78,54),t(66,78,56),t(64,78,58),
                t(62,78,60),t(1,78,31),t(3,78,29),t(5,78,27),t(7,78,25),t(9,78,23),t(11,78,21),t(13,78,19),
                t(15,78,17),c(0,2),c(4,6),c(8,10),c(12,14),c(16,18),c(20,22),c(24,26),
                c(28,30),c(32,34),c(36,38),c(40,42),c(44,46),c(48,50),c(52,54),c(56,58),
                c(64,66),c(68,70),c(72,74),t(1,3,0),t(5,7,4),t(9,11,8),t(13,15,12),t(17,19,16),
                t(21,23,20),t(25,27,24),t(29,31,28),t(33,35,32),t(37,39,36),t(41,43,40),t(45,47,44),t(49,51,48),
                t(53,55,52),t(57,59,56),t(61,63,60),t(65,67,64),t(69,71,68),t(73,75,72),t(1,77,76),c(1,5),
                c(1,9),c(1,13),c(1,17),c(1,21),c(1,25),c(1,29),c(1,33),c(1,37),
                c(1,41),c(1,45),c(1,49),c(1,53),c(1,57),c(1,61),c(1,65),c(1,69),
                c(1,73),c(79,1),t(79,80,1),t(1,3,2),t(5,7,6),t(9,11,10),t(13,15,14),t(17,19,18),
                t(21,23,22),t(25,27,26),t(29,31,30),t(33,35,34),t(37,39,38),t(41,43,42),t(45,47,46),t(49,51,50),
                t(53,55,54),t(57,59,58),t(61,63,62),t(65,67,66),t(69,71,70),t(73,75,74),c(1,3),c(1,7),
                c(1,11),c(1,15),c(1,19),c(1,23),c(1,27),c(1,31),c(1,35),c(1,39),
                c(1,43),c(1,47),c(1,51),c(1,55),c(1,59),c(1,63),c(1,67),c(1,71),
                c(1,75),c(3,7),c(3,11),c(3,15),c(3,19),c(3,23),c(3,27),c(3,31),
                c(3,35),c(3,39),c(3,43),c(3,47),c(3,51),c(3,55),c(3,59),c(3,63),
                c(3,67),c(3,71),c(3,75),c(79,3),t(79,80,3),c(83,0),c(2,4),c(6,8),
                c(10,12),c(14,16),c(18,20),c(22,24),c(26,28),c(30,32),c(34,36),c(38,40),
                c(42,44),c(46,48),c(50,52),c(54,56),c(58,60),c(31,29),c(27,25),c(23,21),
                c(19,17),t(33,35,83),t(37,39,2),t(41,43,6),t(45,47,10),t(49,51,14),t(53,55,18),t(57,59,22),
                t(61,63,26),t(65,67,30),t(69,71,34),t(73,75,38),t(77,84,42),t(74,76,46),t(70,72,50),t(66,68,54),
                t(62,64,58),t(1,3,31),t(5,7,27),t(9,11,23),t(13,15,19),c(33,37),c(33,41),c(33,45),
                c(33,49),c(33,53),c(33,57),c(33,61),c(33,65),c(33,69),c(33,73),c(33,77),
                c(33,76),c(33,72),c(33,68),c(33,64),c(33,1),c(33,5),c(33,9),c(33,13),
                c(79,33),t(79,80,33),t(33,35,0),t(37,39,4),t(41,43,8),t(45,47,12),t(49,51,16),t(53,55,20),
                t(57,59,24),t(61,63,28),t(65,67,32),t(69,71,36),t(73,75,40),t(77,84,44),t(74,76,48),t(70,72,52),
                t(66,68,56),t(62,64,60),t(1,3,29),t(5,7,25),t(9,11,21),t(13,15,17),c(33,35),c(33,39),
                c(33,43),c(33,47),c(33,51),c(33,55),c(33,59),c(33,63),c(33,67),c(33,71),
                c(33,75),c(33,84),c(33,74),c(33,70),c(33,66),c(33,62),c(33,3),c(33,7),
                c(33,11),c(33,15),c(35,39),c(35,43),c(35,47),c(35,51),c(35,55),c(35,59),
                c(35,63),c(35,67),c(35,71),c(35,75),c(35,84),c(35,74),c(35,70),c(35,66),
                c(35,62),c(35,3),c(35,7),c(35,11),c(35,15),c(79,35),t(79,80,35),
                ];
                let codes:&[u16]=&[
                0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,
                32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,
                64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,79,39,40,41,42,43,44,45,46,47,48,49,50,51,52,
                53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,0,1,2,3,4,5,6,
                7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,
                81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,
                113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,
                145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,160,78,79,80,79,121,122,123,124,125,126,127,128,129,130,131,132,
                133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,160,81,82,83,84,
                85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,
                117,118,119,120,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,
                28,29,30,31,32,33,34,35,36,37,38,161,162,163,164,165,166,167,168,169,170,171,172,173,174,175,112,176,177,178,179,180,
                181,182,183,184,185,186,187,188,189,190,191,192,193,194,195,196,197,161,162,163,164,165,166,167,168,169,170,171,172,173,174,175,
                112,176,177,178,198,199,200,201,202,203,204,205,206,207,208,209,210,211,212,213,214,215,216,217,218,80,218,216,215,214,213,212,
                211,210,209,208,207,206,205,204,203,202,201,200,199,198,219,220,221,222,223,224,225,226,227,228,229,230,231,232,233,234,235,236,
                237,199,200,201,202,203,204,205,206,207,208,209,210,211,212,213,214,215,216,238,239,240,241,242,243,244,245,246,247,248,249,250,
                251,252,253,254,255,256,217,218,80,218,256,255,254,253,252,251,250,249,248,247,246,245,244,243,242,241,240,239,238,216,215,214,
                213,212,211,210,209,208,207,206,205,204,203,202,201,200,199,179,180,181,182,183,184,185,186,187,188,189,190,191,192,193,194,195,
                196,197,257,258,259,260,261,262,263,264,265,266,267,268,269,270,271,272,273,274,275,276,80,276,274,273,272,271,270,269,268,267,
                266,265,264,263,262,261,260,259,258,257,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,
                22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,
                96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,277,278,279,280,281,282,283,
                284,285,286,287,288,289,290,291,292,293,294,295,296,297,298,299,300,301,302,303,304,305,306,307,308,309,310,311,312,313,314,315,
                316,277,278,279,280,281,282,283,284,285,286,287,288,289,290,291,292,293,294,295,296,317,318,319,320,321,322,323,324,325,326,327,
                328,329,330,331,332,333,334,335,336,337,80,337,335,334,333,332,331,330,329,328,327,326,325,324,323,322,321,320,319,318,317,338,
                339,340,341,342,343,344,345,346,347,348,349,350,351,352,353,354,355,356,357,317,318,319,320,321,322,323,324,325,326,327,328,329,
                330,331,332,333,334,335,358,359,360,361,362,363,364,365,366,367,368,369,370,371,372,373,374,375,376,377,336,337,80,337,377,376,
                375,374,373,372,371,370,369,368,367,366,365,364,363,362,361,360,359,358,335,334,333,332,331,330,329,328,327,326,325,324,323,322,
                321,320,319,318,317,297,298,299,300,301,302,303,304,305,306,307,308,309,310,311,312,313,314,315,316,378,379,380,381,382,383,384,
                385,386,387,388,389,390,391,392,393,394,395,396,397,398,80,398,396,395,394,393,392,391,390,389,388,387,386,385,384,383,382,381,
                380,379,378,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,
                110,111,112,113,114,115,116,117,118,119,120,
                ];
                w.extend(codes.iter().map(|&i|lib[i as usize]));
            }
                    _=>unreachable!()
                }
                w
            })
        }
        // Precompute one observation per role. Direct observations
        // read field 0, 1 or 2. Partner observations use the XOR of
        // two controls and a previously bound role.
        type Plan38=(Vec<(u16,u16,u16)>,u64);
        fn plan38(id:usize,a:&[Rec],b:&[Rec])->&'static Plan38{
            use std::sync::OnceLock;
            static P:[OnceLock<Plan38>;12]=[const {OnceLock::new()};12];
            P[id].get_or_init(||{
                let mut seq=Vec::new();
                let mut known=[false;628];
                let mut add=|k:usize,q:u16,f:u16,seen:&mut [bool;628]|{
                    if !seen[q as usize]{seq.push((k as u16,q,f));seen[q as usize]=true;}
                };
                for (i,g) in a.iter().enumerate(){
                    if g.kind==13{add(i,g.c,2,&mut known);}
                    else{
                        add(i,g.a,0,&mut known);
                        if g.kind==8{add(i,g.b,1,&mut known);}
                    }
                }
                for last in [false,false,true]{
                    for (i,g) in a.iter().enumerate().filter(|(_,g)|g.kind==13){
                        if known[g.a as usize]{add(i,g.b,g.a+3,&mut known);}
                        else if known[g.b as usize]{add(i,g.a,g.b+3,&mut known);}
                        else if last{add(i,g.a,0,&mut known);add(i,g.b,1,&mut known);}
                    }
                }
                let count=|v:&[Rec]|v.iter().filter(|g|g.kind==13).count();
                let gain=count(a).checked_sub(count(b)).unwrap();
                assert!(gain>0 && b.len()<=a.len()+14*gain);
                assert!(b.iter().all(|&g|super::valid(g) && [g.a,g.b,g.c].iter().all(|&q|q==NONE || known[q as usize])));
                (seq,gain as u64)
            })
        }
        fn bind38(id:usize,src:&[Rec],unchanged:&[Rec],out:&mut Vec<Rec>)->Option<u64>{
            let (a,b)=word38(id).split_at(SIZE38[id]);
            let (seq,gain)=plan38(id,a,b);
            let mut map=[NONE;628];
            let mut used=[false;628];
            for &(i,role,f) in seq{
                let h=src[i as usize];
                let q=match f {0=>h.a,1=>h.b,2=>h.c,_=>h.a^h.b^map[(f-3) as usize]};
                if q>=628 || used[q as usize]{return None;}
                used[q as usize]=true;map[role as usize]=q;
            }
            let rename=|g:&Rec| {
                let f=|q:u16|map[q as usize];
                match g.kind {6=>x(f(g.a)),8=>c(f(g.a),f(g.b)),_=>t(f(g.a),f(g.b),f(g.c))}
            };
            if !a.iter().map(rename).eq(src[..a.len()].iter().copied()){return None;}
            out.extend_from_slice(unchanged);
            out.extend(b.iter().map(rename));
            Some(*gain)
        }
        #[inline(never)]
        pub(super) fn run38(buf:&mut Vec<Rec>,pending:&mut Vec<Rec>,last:bool)->(u64,i64){
            if !last && pending.len()+buf.len()<28 {pending.append(buf);return (0,0);}
            if !pending.is_empty() {
                pending.append(buf);
                std::mem::swap(pending,buf);
            }
            let before=buf.len();
            let (mut i,mut from,mut saved)=(0,0,0u64);
            let mut out=Vec::new();
            // Every source has an ABA anchor. Check necessary header
            // conditions only there, then visit candidate starts in order.
            // Keep 81 records until the latest anchor is fully visible.
            let mut candidates=Vec::new();
            for p in 0..before.saturating_sub(2) {
                if buf[p]!=buf[p+2] {continue;}
                let g=buf[p];
                if g.kind==8 {
                    if p>=12 && buf[p-12].kind==8 && buf[p-11].a==buf[p-10].a
                        && buf[p-11].a==buf[p-9].a && buf[p-6].kind==13 && buf[p-1].kind==13 {
                        candidates.push((p-12,1024u16));
                    }
                    continue;
                }
                if g.kind!=13 || buf[p+1].kind!=13 {continue;}
                if p+4<before && buf[p+1]==buf[p+3] && buf[p+4].kind==8 {
                    candidates.push((p,42));
                }
                if p>=9 && buf[p-9].kind==13 && buf[p-8].kind==8 && buf[p-8].a==buf[p-7].b && buf[p-6].kind==13 {
                    candidates.push((p-9,65));
                }
                if p>=12 && buf[p-12].kind==13 && buf[p-11].kind==8 && buf[p-11].a==buf[p-10].b && buf[p-9].kind==8 {
                    candidates.push((p-12,132));
                }
                if p>=15 && buf[p-15].kind==13 && buf[p-14].kind==8 && buf[p-14].a==buf[p-13].b && buf[p-11].kind==8 {
                    candidates.push((p-15,272));
                }
                if p>=33 && buf[p-33].kind==8 && buf[p-18].a==buf[p-7].a && buf[p-33].b==buf[p-18].b {
                    candidates.push((p-33,512));
                }
                if p>=79 && buf[p-79].kind==8 && buf[p-40].c==buf[p-79].a && buf[p-1].kind==8 {
                    candidates.push((p-79,2048));
                }
            }
            candidates.sort_unstable();
            let limit=if last {before} else {before.saturating_sub(81)};
            'scan:for (start,mut mask) in candidates {
                if start<i || start>=limit {continue;}
                i=start;
                let w=&buf[i..];
                while mask!=0 {
                    let id=mask.trailing_zeros() as usize;
                    mask&=mask-1;
                    if w.len()<SIZE38[id]{if !last {pending.extend_from_slice(&buf[i..]);break 'scan;} continue;}
                    if let Some(gain)=bind38(id,w,&buf[from..i],&mut out) {
                        saved+=gain;
                        i+=SIZE38[id];from=i;continue 'scan;
                    }
                }
                i+=1;
            }
            if pending.is_empty() {i=i.max(limit);pending.extend_from_slice(&buf[i..]);}
            if from==0 {buf.truncate(i);}else{out.extend_from_slice(&buf[from..i]);*buf=out;}
            (saved,buf.len() as i64-i as i64)
        }

        // R40. Role numbers in these templates are local variables.
        // A match must reproduce every unconditional record under one
        // injective assignment. No offsets or wire IDs from the input
        // corpus participate in the acceptance check.
        const SIZE40:[usize;29]=[13,13,32,32,32,32,67,38,38,38,38,81,44,44,44,44,95,413,350,818,348,2822,111,95,95,770,57,58,28];
        fn word40(id:usize)->&'static [Rec]{
            use std::sync::OnceLock;
            static WORDS:[OnceLock<Vec<Rec>>;29]=[const {OnceLock::new()};29];
            WORDS[id].get_or_init(||{
                let mut w:Vec<Rec>=Vec::new();
                match id {
            0 => { // high, 13 -> 11 records
                w.extend([t(0,1,2),t(2,3,4),t(0,1,3),t(2,3,4),t(0,1,3),t(2,3,5),t(4,5,6)]);
                w.extend([t(2,3,5)]);
                w.extend_from_within(4..8);
                w.extend([t(0,1,3),t(0,1,2),c(4,5),t(2,3,4),t(0,1,3),t(2,3,4),c(4,5)]);
                for j in (6..11).rev(){w.push(w[j]);}
            }
            1 => { // undo, 13 -> 11 records
                w.extend([t(0,1,2),t(2,3,4),t(4,5,6),t(2,3,4),t(0,1,2),t(2,3,4),t(4,5,6)]);
                w.extend([t(2,3,4),t(0,1,2),t(2,3,5),t(0,1,2),t(2,3,5),t(0,1,3)]);
                for j in (2..7).rev(){w.push(w[j]);}
                w.extend([c(5,4),t(2,3,5),t(0,1,2),t(2,3,5),c(5,4),t(0,1,3)]);
            }
            2 => { // outer, 32 -> 37 records
                w.extend([t(0,1,2),x(0),c(1,0),c(3,4),c(5,6),c(7,8),t(1,9,10)]);
                w.extend([t(1,11,0),c(3,11),c(5,3),c(7,5)]);
                for i in 0..3{w.extend([t(9-2*i,10-2*i,7-2*i),t(1,7-2*i,8-2*i)]);}
                w.extend([t(3,4,11),t(1,11,0),t(11,12,2),t(0,1,12),t(11,12,2),t(3,4,11),t(5,6,3)]);
                w.extend([t(7,8,5)]);
                for j in (8..12).rev(){w.push(w[j]);}
                w.extend([t(11,12,2),t(0,1,12),t(11,12,2),x(0),c(1,2)]);
                w.extend_from_within(2..18);
                w.extend([x(11),t(1,11,0),c(1,0)]);
                for j in (29..33).rev(){w.push(w[j]);}
                w.extend_from_within(22..29);
                w.extend([x(11),t(11,12,2),t(0,1,12),t(11,12,2),x(0)]);
            }
            3 => { // back, 32 -> 37 records
                w.extend([t(0,1,2),t(3,4,1),t(0,1,2),c(5,0),c(6,5),c(7,6),t(8,9,7)]);
                w.extend([t(7,10,6),t(6,11,5),t(5,12,0),t(0,1,2),t(3,4,1),t(0,1,2),t(0,4,3)]);
                w.extend([t(5,12,0)]);
                for i in 0..3{w.extend([t(4,5+i,12-i),t(6+i,11-i,5+i)]);}
                w.extend([c(7,6),c(6,5),c(5,0),t(0,4,3),t(4,8,9),c(7,10),c(6,11)]);
                w.extend([c(5,12),c(4,3),x(3),t(3,4,2),x(3),t(0,1,2),t(3,4,1)]);
                w.extend([t(0,1,2),x(0)]);
                w.extend_from_within(3..13);
                w.extend([x(3),c(4,3),t(0,4,3),x(0)]);
                w.extend_from_within(14..30);
                w.extend([c(4,2),x(3)]);
            }
            4 => { // outer, 32 -> 36 records
                w.extend([t(0,1,2),c(1,2),c(1,0),c(3,4),c(5,6),c(7,8),t(1,9,10)]);
                w.extend([t(1,11,0),c(3,11),c(5,3),c(7,5)]);
                for i in 0..3{w.extend([t(9-2*i,10-2*i,7-2*i),t(1,7-2*i,8-2*i)]);}
                w.extend([t(3,4,11),t(1,11,0),t(11,12,2),t(0,1,12),t(11,12,2),t(3,4,11),t(5,6,3)]);
                w.extend([t(7,8,5)]);
                for j in (8..12).rev(){w.push(w[j]);}
                w.extend([t(11,12,2),t(0,1,12),t(11,12,2)]);
                w.extend_from_within(1..18);
                w.extend([x(11),t(1,11,0),c(1,0),x(0)]);
                w.extend_from_within(19..29);
                w.extend([x(11),t(11,12,2),t(0,1,12),t(11,12,2),x(0)]);
            }
            5 => { // back, 32 -> 36 records
                w.extend([t(0,1,2),t(3,4,1),t(0,1,2),c(5,0),c(6,5),c(7,6),t(8,9,7)]);
                w.extend([t(7,10,6),t(6,11,5),t(5,12,0),t(0,1,2),t(3,4,1),t(0,1,2),t(0,4,3)]);
                w.extend([t(5,12,0)]);
                for i in 0..3{w.extend([t(4,5+i,12-i),t(6+i,11-i,5+i)]);}
                w.extend([c(7,6),c(6,5),c(5,0),t(0,4,3),t(4,8,9),c(7,10),c(6,11)]);
                w.extend([c(5,12),c(4,3),c(4,2),t(3,4,2),x(3),t(0,1,2),t(3,4,1)]);
                w.extend([t(0,1,2),x(0)]);
                w.extend_from_within(3..13);
                w.extend([x(3),c(4,3),t(0,4,3),x(0)]);
                w.extend_from_within(14..31);
            }
            6 => { // top, 67 -> 67 records
                w.extend([t(0,1,2),c(1,2),c(1,0),c(3,4),c(5,6),c(7,8),t(1,9,10)]);
                w.extend([x(0),t(11,12,2),t(0,1,12),t(11,12,2),c(3,11),c(5,3),c(7,5)]);
                w.extend([t(9,10,7),t(1,7,8),t(7,8,5),t(1,5,6),t(5,6,3),x(4),t(3,4,11)]);
                w.extend([t(11,12,2),t(0,1,12),t(11,12,2),x(2),t(2,13,14),x(15),x(16)]);
                w.extend([t(2,17,11),t(11,15,12),t(12,16,14),t(11,15,12),t(2,17,11),t(13,18,17)]);
                for j in (28..33).rev(){w.push(w[j]);}
                w.extend([x(15),x(16),t(13,18,17)]);
                for j in (0..25).rev(){w.push(w[j]);}
                for j in (46..66).rev(){w.push(w[j]);}
                w.extend([x(11)]);
                w.extend_from_within(21..46);
                for j in (67..88).rev(){w.push(w[j]);}
            }
            7 => { // outer, 38 -> 43 records
                w.extend([t(0,1,2),x(0),c(1,0)]);
                for i in 0..4{w.extend([c(3+2*i,4+2*i)]);}
                w.extend([t(1,11,12),t(1,13,0),c(3,13),c(5,3),c(7,5),c(9,7)]);
                for i in 0..4{w.extend([t(11-2*i,12-2*i,9-2*i),t(1,9-2*i,10-2*i)]);}
                w.extend([t(3,4,13),t(1,13,0),t(13,14,2),t(0,1,14),t(13,14,2),t(3,4,13)]);
                for i in 0..4{w.extend([t(5+2*i,6+2*i,3+2*i)]);}
                for j in (9..13).rev(){w.push(w[j]);}
                w.extend([t(13,14,2),t(0,1,14),t(13,14,2),x(0),c(1,2)]);
                w.extend_from_within(2..22);
                w.extend([x(13),t(1,13,0),c(1,0)]);
                for j in (35..39).rev(){w.push(w[j]);}
                w.extend_from_within(26..35);
                w.extend([x(13),t(13,14,2),t(0,1,14),t(13,14,2),x(0)]);
            }
            8 => { // back, 38 -> 43 records
                w.extend([t(0,1,2),t(3,4,1),t(0,1,2),c(5,0),c(6,5),c(7,6),c(8,7)]);
                for i in 0..4{w.extend([t(9-i,10+i,8-i)]);}
                w.extend([t(5,14,0),t(0,1,2),t(3,4,1),t(0,1,2),t(0,4,3),t(5,14,0)]);
                for i in 0..4{w.extend([t(4,5+i,14-i),t(6+i,13-i,5+i)]);}
                for j in (3..7).rev(){w.push(w[j]);}
                w.extend([t(0,4,3),t(4,9,10)]);
                for i in 0..4{w.extend([c(8-i,11+i)]);}
                w.extend([c(4,3),x(3),t(3,4,2),x(3),t(0,1,2),t(3,4,1),t(0,1,2)]);
                w.extend([x(0)]);
                w.extend_from_within(3..15);
                w.extend([x(3),c(4,3),t(0,4,3),x(0)]);
                w.extend_from_within(16..36);
                w.extend([c(4,2),x(3)]);
            }
            9 => { // outer, 38 -> 42 records
                w.extend([t(0,1,2),c(1,2),c(1,0)]);
                for i in 0..4{w.extend([c(3+2*i,4+2*i)]);}
                w.extend([t(1,11,12),t(1,13,0),c(3,13),c(5,3),c(7,5),c(9,7)]);
                for i in 0..4{w.extend([t(11-2*i,12-2*i,9-2*i),t(1,9-2*i,10-2*i)]);}
                w.extend([t(3,4,13),t(1,13,0),t(13,14,2),t(0,1,14),t(13,14,2),t(3,4,13)]);
                for i in 0..4{w.extend([t(5+2*i,6+2*i,3+2*i)]);}
                for j in (9..13).rev(){w.push(w[j]);}
                w.extend([t(13,14,2),t(0,1,14),t(13,14,2)]);
                w.extend_from_within(1..22);
                w.extend([x(13),t(1,13,0),c(1,0),x(0)]);
                w.extend_from_within(23..35);
                w.extend([x(13),t(13,14,2),t(0,1,14),t(13,14,2),x(0)]);
            }
            10 => { // back, 38 -> 42 records
                w.extend([t(0,1,2),t(3,4,1),t(0,1,2),c(5,0),c(6,5),c(7,6),c(8,7)]);
                for i in 0..4{w.extend([t(9-i,10+i,8-i)]);}
                w.extend([t(5,14,0),t(0,1,2),t(3,4,1),t(0,1,2),t(0,4,3),t(5,14,0)]);
                for i in 0..4{w.extend([t(4,5+i,14-i),t(6+i,13-i,5+i)]);}
                for j in (3..7).rev(){w.push(w[j]);}
                w.extend([t(0,4,3),t(4,9,10)]);
                for i in 0..4{w.extend([c(8-i,11+i)]);}
                w.extend([c(4,3),c(4,2),t(3,4,2),x(3),t(0,1,2),t(3,4,1),t(0,1,2)]);
                w.extend([x(0)]);
                w.extend_from_within(3..15);
                w.extend([x(3),c(4,3),t(0,4,3),x(0)]);
                w.extend_from_within(16..37);
            }
            11 => { // top, 81 -> 81 records
                w.extend([t(0,1,2),c(1,2),c(1,0)]);
                for i in 0..4{w.extend([c(3+2*i,4+2*i)]);}
                w.extend([t(1,11,12),x(0),t(13,14,2),t(0,1,14),t(13,14,2),c(3,13),c(5,3)]);
                w.extend([c(7,5),c(9,7)]);
                for i in 0..3{w.extend([t(11-2*i,12-2*i,9-2*i),t(1,9-2*i,10-2*i)]);}
                w.extend([t(5,6,3),x(4),t(3,4,13),t(13,14,2),t(0,1,14),t(13,14,2),x(2)]);
                w.extend([t(2,15,16),x(17),x(18),x(19),t(2,20,13),t(13,17,14),t(14,18,21)]);
                w.extend([t(19,21,16),t(14,18,21),t(13,17,14),t(2,20,13),t(15,22,20)]);
                for j in (33..40).rev(){w.push(w[j]);}
                w.extend([x(17),x(18),x(19),t(15,22,20)]);
                for j in (0..29).rev(){w.push(w[j]);}
                for j in (56..80).rev(){w.push(w[j]);}
                w.extend([x(13)]);
                w.extend_from_within(25..56);
                for j in (81..106).rev(){w.push(w[j]);}
            }
            12 => { // outer, 44 -> 49 records
                w.extend([t(0,1,2),x(0),c(1,0)]);
                for i in 0..5{w.extend([c(3+2*i,4+2*i)]);}
                w.extend([t(1,13,14),t(1,15,0),c(3,15)]);
                for i in 0..4{w.extend([c(5+2*i,3+2*i)]);}
                for i in 0..5{w.extend([t(13-2*i,14-2*i,11-2*i),t(1,11-2*i,12-2*i)]);}
                w.extend([t(3,4,15),t(1,15,0),t(15,16,2),t(0,1,16),t(15,16,2),t(3,4,15)]);
                for i in 0..5{w.extend([t(5+2*i,6+2*i,3+2*i)]);}
                for j in (10..15).rev(){w.push(w[j]);}
                w.extend([t(15,16,2),t(0,1,16),t(15,16,2),x(0),c(1,2)]);
                w.extend_from_within(2..26);
                w.extend([x(15),t(1,15,0),c(1,0)]);
                for j in (41..45).rev(){w.push(w[j]);}
                w.extend_from_within(30..41);
                w.extend([x(15),t(15,16,2),t(0,1,16),t(15,16,2),x(0)]);
            }
            13 => { // back, 44 -> 49 records
                w.extend([t(0,1,2),t(3,4,1),t(0,1,2),c(5,0)]);
                for i in 0..4{w.extend([c(6+i,5+i)]);}
                for i in 0..5{w.extend([t(10-i,11+i,9-i)]);}
                w.extend([t(5,16,0),t(0,1,2),t(3,4,1),t(0,1,2),t(0,4,3),t(5,16,0)]);
                for i in 0..5{w.extend([t(4,5+i,16-i),t(6+i,15-i,5+i)]);}
                for j in (3..8).rev(){w.push(w[j]);}
                w.extend([t(0,4,3),t(4,10,11)]);
                for i in 0..5{w.extend([c(9-i,12+i)]);}
                w.extend([c(4,3),x(3),t(3,4,2),x(3),t(0,1,2),t(3,4,1),t(0,1,2)]);
                w.extend([x(0)]);
                w.extend_from_within(3..17);
                w.extend([x(3),c(4,3),t(0,4,3),x(0)]);
                w.extend_from_within(18..42);
                w.extend([c(4,2),x(3)]);
            }
            14 => { // outer, 44 -> 48 records
                w.extend([t(0,1,2),c(1,2),c(1,0)]);
                for i in 0..5{w.extend([c(3+2*i,4+2*i)]);}
                w.extend([t(1,13,14),t(1,15,0),c(3,15)]);
                for i in 0..4{w.extend([c(5+2*i,3+2*i)]);}
                for i in 0..5{w.extend([t(13-2*i,14-2*i,11-2*i),t(1,11-2*i,12-2*i)]);}
                w.extend([t(3,4,15),t(1,15,0),t(15,16,2),t(0,1,16),t(15,16,2),t(3,4,15)]);
                for i in 0..5{w.extend([t(5+2*i,6+2*i,3+2*i)]);}
                for j in (10..15).rev(){w.push(w[j]);}
                w.extend([t(15,16,2),t(0,1,16),t(15,16,2)]);
                w.extend_from_within(1..26);
                w.extend([x(15),t(1,15,0),c(1,0),x(0)]);
                w.extend_from_within(27..41);
                w.extend([x(15),t(15,16,2),t(0,1,16),t(15,16,2),x(0)]);
            }
            15 => { // back, 44 -> 48 records
                w.extend([t(0,1,2),t(3,4,1),t(0,1,2),c(5,0)]);
                for i in 0..4{w.extend([c(6+i,5+i)]);}
                for i in 0..5{w.extend([t(10-i,11+i,9-i)]);}
                w.extend([t(5,16,0),t(0,1,2),t(3,4,1),t(0,1,2),t(0,4,3),t(5,16,0)]);
                for i in 0..5{w.extend([t(4,5+i,16-i),t(6+i,15-i,5+i)]);}
                for j in (3..8).rev(){w.push(w[j]);}
                w.extend([t(0,4,3),t(4,10,11)]);
                for i in 0..5{w.extend([c(9-i,12+i)]);}
                w.extend([c(4,3),c(4,2),t(3,4,2),x(3),t(0,1,2),t(3,4,1),t(0,1,2)]);
                w.extend([x(0)]);
                w.extend_from_within(3..17);
                w.extend([x(3),c(4,3),t(0,4,3),x(0)]);
                w.extend_from_within(18..43);
            }
            16 => { // top, 95 -> 95 records
                w.extend([t(0,1,2),c(1,2),c(1,0)]);
                for i in 0..5{w.extend([c(3+2*i,4+2*i)]);}
                w.extend([t(1,13,14),x(0),t(15,16,2),t(0,1,16),t(15,16,2),c(3,15)]);
                for i in 0..4{w.extend([c(5+2*i,3+2*i)]);}
                for i in 0..4{w.extend([t(13-2*i,14-2*i,11-2*i),t(1,11-2*i,12-2*i)]);}
                w.extend([t(5,6,3),x(4),t(3,4,15),t(15,16,2),t(0,1,16),t(15,16,2),x(2)]);
                w.extend([t(2,17,18)]);
                for i in 0..4{w.extend([x(19+i)]);}
                w.extend([t(2,23,15),t(15,19,16),t(16,20,24),t(21,24,25),t(22,25,18)]);
                for j in (38..42).rev(){w.push(w[j]);}
                w.extend([t(17,26,23)]);
                for j in (38..47).rev(){w.push(w[j]);}
                w.extend_from_within(34..38);
                w.extend([t(17,26,23)]);
                for j in (0..33).rev(){w.push(w[j]);}
                for j in (66..94).rev(){w.push(w[j]);}
                w.extend([x(15)]);
                w.extend_from_within(29..66);
                for j in (95..124).rev(){w.push(w[j]);}
            }
            17 => { // bank, 413 -> 415 records
                for i in 0..31{w.extend([c(0,1+i)]);}
                w.extend([t(32,33,0)]);
                w.extend_from_within(0..31);
                for i in 0..32{w.extend([t(i,34+2*i,35+2*i)]);}
                w.extend_from_within(0..63);
                for i in 0..32{w.extend([c(98+i,35+2*i)]);}
                for i in 0..32{w.extend([t(i,34+2*i,98+i)]);}
                w.extend_from_within(158..190);
                for i in 0..31{w.extend([c(34,36+2*i)]);}
                w.extend([t(32,33,34)]);
                w.extend_from_within(254..285);
                w.extend_from_within(190..222);
                w.extend_from_within(254..317);
                w.extend([t(32,33,130)]);
                w.extend_from_within(158..254);
                w.extend_from_within(0..126);
                for i in 0..32{w.extend([c(0,34+2*i)]);}
                w.extend_from_within(540..572);
                w.extend_from_within(635..667);
                w.extend_from_within(317..380);
                w.extend([c(34,130)]);
                w.extend_from_within(380..412);
                w.extend([c(34,130)]);
            }
            18 => { // bank, 350 -> 352 records
                for i in 0..26{w.extend([c(0,1+i)]);}
                w.extend([t(27,28,0)]);
                w.extend_from_within(0..26);
                for i in 0..27{w.extend([t(i,29+2*i,30+2*i)]);}
                w.extend_from_within(0..53);
                for i in 0..27{w.extend([c(83+i,30+2*i)]);}
                for i in 0..27{w.extend([t(i,29+2*i,83+i)]);}
                w.extend_from_within(133..160);
                for i in 0..26{w.extend([c(29,31+2*i)]);}
                w.extend([t(27,28,29)]);
                w.extend_from_within(214..240);
                w.extend_from_within(160..187);
                w.extend_from_within(214..267);
                w.extend([t(110,111,112),t(27,28,111),t(110,111,112)]);
                w.extend_from_within(133..214);
                w.extend_from_within(0..106);
                for i in 0..27{w.extend([c(0,29+2*i)]);}
                w.extend_from_within(457..484);
                w.extend_from_within(537..564);
                w.extend_from_within(377..404);
                w.extend([t(110,111,112)]);
                w.extend_from_within(321..347);
                w.extend([c(29,111)]);
                w.extend_from_within(320..347);
                w.extend([c(29,111),t(110,111,112)]);
            }
            19 => { // bank, 818 -> 820 records
                for i in 0..62{w.extend([c(0,1+i)]);}
                w.extend([t(63,64,0)]);
                w.extend_from_within(0..62);
                for i in 0..63{w.extend([t(i,65+2*i,66+2*i)]);}
                w.extend_from_within(0..125);
                for i in 0..63{w.extend([c(191+i,66+2*i)]);}
                for i in 0..63{w.extend([t(i,65+2*i,191+i)]);}
                w.extend_from_within(313..376);
                for i in 0..62{w.extend([c(65,67+2*i)]);}
                w.extend([t(63,64,65)]);
                w.extend_from_within(502..564);
                w.extend_from_within(376..439);
                w.extend_from_within(502..627);
                w.extend([t(254,255,256),t(63,64,255),t(254,255,256)]);
                w.extend_from_within(313..502);
                w.extend_from_within(0..250);
                for i in 0..63{w.extend([c(0,65+2*i)]);}
                w.extend_from_within(1069..1132);
                w.extend_from_within(1257..1320);
                w.extend_from_within(881..944);
                w.extend([t(254,255,256)]);
                w.extend_from_within(753..815);
                w.extend([c(65,255)]);
                w.extend_from_within(752..815);
                w.extend([c(65,255),t(254,255,256)]);
            }
            20 => { // bank, 348 -> 350 records
                for i in 0..26{w.extend([c(0,1+i)]);}
                w.extend([t(27,28,0)]);
                w.extend_from_within(0..26);
                for i in 0..27{w.extend([t(i,29+2*i,30+2*i)]);}
                w.extend_from_within(0..53);
                for i in 0..27{w.extend([c(83+i,30+2*i)]);}
                for i in 0..27{w.extend([t(i,29+2*i,83+i)]);}
                w.extend_from_within(133..160);
                for i in 0..26{w.extend([c(29,31+2*i)]);}
                w.extend([t(27,28,29)]);
                w.extend_from_within(214..240);
                w.extend_from_within(160..187);
                w.extend_from_within(214..267);
                w.extend([t(27,28,110)]);
                w.extend_from_within(133..214);
                w.extend_from_within(0..106);
                for i in 0..27{w.extend([c(0,29+2*i)]);}
                w.extend_from_within(455..482);
                w.extend_from_within(535..562);
                w.extend_from_within(267..320);
                w.extend([c(29,110)]);
                w.extend_from_within(320..347);
                w.extend([c(29,110)]);
            }
            21 => { // mask, 2822 -> 2799 records
                let lib=[
                c(0,1),c(2,3),c(2,4),c(5,0),c(5,6),c(5,4),c(5,7),c(5,3),
                c(5,1),c(8,0),c(8,9),c(8,6),c(8,2),c(8,7),c(10,4),c(10,1),
                c(11,9),c(11,2),c(11,3),c(2,7),c(2,12),t(10,13,2),c(11,5),c(2,14),
                t(5,15,2),c(10,11),c(8,5),c(0,9),c(0,2),c(0,4),c(0,7),t(5,16,0),
                c(0,12),c(0,3),t(5,13,0),c(11,8),t(8,13,0),c(8,10),c(15,16),c(13,16),
                c(12,3),c(12,1),t(10,16,12),t(8,17,11),c(11,14),c(11,7),c(11,12),c(11,1),
                c(7,12),c(7,3),c(7,1),t(5,16,7),t(11,16,7),t(10,17,11),c(5,8),t(5,18,10),
                c(10,9),c(10,6),c(10,14),c(10,3),c(4,7),c(4,12),t(10,15,4),c(11,4),
                t(11,15,3),c(14,4),t(11,16,14),t(8,16,0),c(10,5),t(5,13,7),c(11,0),c(6,4),
                t(11,16,6),c(0,14),t(8,18,10),c(19,5),t(19,20,8),c(8,14),c(8,4),c(8,12),
                c(8,1),c(10,0),c(10,12),c(13,15),t(5,15,0),c(11,10),c(14,1),t(10,16,14),
                t(8,15,7),c(9,14),c(9,7),c(9,3),c(9,1),t(8,13,9),c(10,8),c(14,7),
                c(14,12),t(5,16,14),t(10,13,9),c(10,2),c(14,3),c(0,6),t(11,16,0),c(4,1),
                t(5,16,4),t(8,15,0),t(5,16,1),c(11,6),t(11,16,4),t(8,15,14),t(5,20,8),t(19,21,5),
                c(22,19),c(23,22),t(23,24,19),c(5,9),c(5,14),c(6,7),c(6,1),t(11,15,6),
                t(5,15,1),t(10,16,6),c(2,1),t(11,15,0),t(10,16,0),c(6,14),t(5,16,6),c(9,6),
                c(9,4),c(9,12),t(8,16,9),c(6,2),c(6,12),c(6,3),t(5,13,6),c(5,2),
                c(5,12),c(10,7),t(5,13,9),t(10,15,9),t(8,16,14),t(8,16,3),t(11,16,2),t(8,16,2),
                t(8,13,2),t(11,15,2),t(5,13,2),t(21,22,5),t(5,15,4),t(5,16,9),t(8,15,9),t(10,16,2),
                t(10,16,9),t(10,15,0),t(8,13,6),c(8,3),c(4,3),t(11,15,4),t(5,15,7),t(5,16,2),
                t(8,16,6),t(10,16,4),c(9,2),t(22,24,19),x(23),c(25,22),t(10,15,7),t(8,13,4),
                t(11,13,6),t(8,15,6),t(8,16,7),t(11,15,7),t(11,16,9),t(5,15,9),t(8,15,4),t(10,16,7),
                t(5,15,14),c(3,1),t(10,13,3),t(8,15,2),t(10,15,6),t(8,13,7),t(11,13,0),t(5,15,6),
                t(10,15,2),t(8,16,1),t(10,13,14),t(5,13,14),t(11,16,12),t(10,15,12),t(8,13,3),t(11,13,9),
                t(5,16,12),t(8,16,4),t(8,13,14),t(11,13,2),t(11,15,9),t(10,16,3),t(10,13,0),t(11,15,14),
                ];
                let codes:&[u16]=&[
                0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,1,21,20,19,22,23,24,1,23,22,25,
                26,22,27,28,29,30,31,30,29,28,27,26,32,33,34,33,22,35,28,36,32,35,25,37,38,39,40,41,42,41,40,43,
                44,45,46,47,26,22,48,49,50,51,50,49,48,39,38,22,26,25,52,25,53,37,54,55,56,57,58,59,15,60,61,62,
                61,60,53,44,63,47,64,25,65,66,65,35,38,39,32,0,67,0,32,28,39,38,35,25,37,68,48,69,48,68,43,70,
                17,63,45,46,18,47,71,72,71,35,27,28,33,67,33,27,38,39,73,32,67,32,73,39,35,25,35,29,67,29,28,38,
                35,25,53,37,74,54,75,76,74,53,0,1,29,2,73,3,5,6,7,8,9,10,77,78,79,80,81,57,58,14,82,59,
                15,70,17,44,63,45,46,18,47,83,73,29,0,84,73,83,85,38,86,87,86,85,35,88,89,90,91,92,93,92,91,90,
                89,35,94,26,39,95,96,97,96,95,38,26,35,26,28,32,33,31,0,33,32,29,28,39,26,94,35,43,70,16,17,44,
                63,45,46,18,85,90,92,98,92,90,85,68,22,95,96,86,97,86,96,95,68,38,28,73,30,32,33,0,31,0,33,32,
                30,73,28,22,37,53,37,54,55,57,99,58,95,96,100,86,87,86,100,96,95,53,70,17,63,45,46,18,47,39,27,101,
                28,30,32,102,32,101,27,38,22,103,104,103,39,22,94,26,73,29,33,0,31,30,73,26,83,105,0,33,83,105,29,28,
                35,94,26,106,26,35,43,16,107,17,44,45,38,39,60,108,60,39,38,35,109,35,37,53,37,74,54,110,75,111,112,113,
                114,111,110,74,53,32,29,73,3,115,4,116,8,11,12,77,78,13,79,81,57,58,14,59,15,16,45,18,71,117,118,119,
                71,35,26,83,120,83,26,35,94,27,28,73,105,28,27,94,85,39,121,118,117,39,85,43,16,45,47,22,1,122,24,122,
                1,22,83,29,32,123,83,35,27,101,28,30,67,32,73,94,33,36,33,30,29,101,27,94,35,85,39,32,124,32,28,39,
                68,125,71,118,126,118,71,125,68,85,37,53,37,54,39,127,128,129,130,129,128,127,39,55,56,57,58,59,15,53,70,16,
                107,44,63,46,38,27,28,32,0,102,32,27,38,85,68,131,125,117,132,133,134,133,132,117,125,131,68,85,35,83,29,30,
                105,30,83,35,94,38,27,33,67,0,33,29,28,27,94,43,70,16,17,44,45,46,18,47,39,101,28,32,33,0,102,33,
                32,101,22,34,0,22,85,68,27,29,30,33,31,33,30,29,39,38,68,85,94,35,26,0,31,0,28,27,26,94,35,37,
                53,37,74,54,75,76,74,53,27,115,4,135,5,136,8,77,78,13,79,80,99,14,137,15,70,16,107,17,44,45,46,47,
                68,90,138,90,68,83,89,139,89,83,22,125,133,118,126,118,133,125,22,35,38,39,95,96,100,140,100,96,95,39,35,73,
                29,30,84,30,29,73,94,141,38,94,85,89,128,90,129,91,139,91,129,90,128,89,85,43,107,44,45,18,23,2,142,2,
                23,35,26,68,38,39,60,104,60,39,68,26,35,37,53,37,54,55,99,14,15,53,107,44,63,46,35,19,20,143,20,38,
                23,2,1,122,144,122,1,19,23,35,83,145,2,85,94,65,96,100,86,140,65,94,26,68,39,97,86,100,96,39,68,26,
                85,43,107,44,63,45,46,18,47,23,145,83,35,38,2,20,143,38,26,19,122,146,122,20,19,2,23,26,35,37,53,37,
                74,54,110,75,112,147,110,74,53,29,128,27,3,115,4,135,116,5,136,10,11,78,79,80,56,57,14,137,82,59,107,44,
                45,47,26,22,83,60,148,60,22,26,25,35,27,101,73,29,30,67,30,29,73,101,27,35,25,37,43,70,107,63,46,26,
                22,39,149,39,73,29,32,31,32,29,22,26,35,127,129,92,150,92,129,127,83,35,25,35,39,27,101,33,0,67,0,33,
                73,101,39,28,29,36,29,28,27,35,22,38,48,50,51,50,48,22,25,53,37,54,55,81,56,14,137,82,39,19,122,151,
                122,19,39,68,30,31,38,68,53,16,17,46,47,28,29,32,102,32,30,29,22,38,39,60,61,104,60,38,94,26,103,148,
                103,61,22,26,94,35,83,101,29,33,0,105,0,33,83,35,85,128,129,152,129,128,39,85,43,16,107,46,18,22,38,127,
                128,91,92,149,92,91,128,127,38,22,85,30,153,30,29,28,101,85,94,35,131,117,132,133,118,154,118,133,132,117,131,94,
                35,37,53,37,74,54,75,76,74,53,32,128,135,116,6,136,7,10,11,77,78,13,79,155,80,57,99,137,82,59,15,16,
                107,17,44,46,18,47,27,73,30,33,67,33,30,27,39,101,29,31,29,73,28,101,39,85,38,131,125,71,132,133,121,133,
                132,71,125,131,38,85,60,61,156,157,156,61,60,68,83,49,50,158,50,49,83,22,38,39,23,2,19,1,122,159,2,23,
                39,22,68,94,117,118,160,118,117,94,43,16,107,63,45,46,18,47,71,117,72,71,22,39,20,159,122,1,20,19,39,38,
                22,85,161,85,37,53,37,54,132,154,132,117,55,81,56,58,137,82,38,162,128,129,152,129,128,162,53,70,16,107,17,44,
                47,131,117,118,72,118,117,131,94,35,39,127,90,129,130,129,90,127,39,38,94,26,27,101,28,73,30,32,33,0,84,0,
                33,32,30,73,28,101,27,26,35,43,70,17,44,63,18,47,27,101,28,73,29,30,33,123,33,29,28,101,35,0,67,0,
                30,73,27,162,129,92,93,92,129,162,35,85,39,19,20,151,20,19,39,85,37,53,37,74,54,110,75,111,112,163,113,164,
                165,163,111,110,74,53,128,71,28,162,3,115,6,136,9,10,11,77,78,13,80,56,99,82,59,15,70,44,63,45,83,48,
                166,48,83,68,38,71,126,38,68,39,131,118,160,118,71,131,39,38,89,90,129,91,149,129,90,89,38,68,22,162,128,149,
                91,128,162,22,68,35,88,94,61,156,167,156,61,94,35,43,70,44,63,18,47,85,50,166,50,85,94,35,26,27,101,28,
                73,32,33,31,33,32,101,27,26,29,30,36,30,29,73,28,94,35,37,53,37,54,55,58,82,15,68,23,2,19,20,122,
                159,122,20,19,2,23,68,53,70,16,107,17,44,63,45,46,47,131,125,117,133,168,117,125,131,94,61,167,61,35,27,28,
                73,29,32,33,67,33,32,29,73,28,27,94,83,169,133,83,35,43,17,44,46,18,85,94,38,49,170,49,38,94,85,35,
                65,95,96,86,140,86,96,95,65,26,39,100,97,100,39,26,83,65,95,109,95,65,83,35,37,53,37,74,54,75,76,74,
                53,0,33,32,128,71,162,27,3,4,135,6,7,8,9,12,77,155,80,81,57,99,82,15,17,44,63,46,18,68,61,156,
                148,156,61,83,48,49,171,49,48,83,35,26,38,39,96,100,97,100,96,38,68,65,97,65,39,26,35,43,70,107,46,18,
                27,28,73,29,30,0,102,0,73,27,94,35,38,39,101,32,67,32,30,101,38,94,27,73,36,73,26,30,0,31,29,27,
                26,35,37,53,37,54,101,73,32,105,101,55,56,82,59,38,29,124,0,32,30,29,73,28,39,38,53,70,16,46,162,89,
                128,91,92,172,92,85,39,32,33,124,39,85,94,26,90,129,173,91,129,90,128,89,162,26,35,26,29,34,33,32,29,26,
                83,60,103,174,103,60,83,94,35,43,70,16,46,18,47,38,27,101,30,102,30,101,27,38,94,35,26,127,162,89,90,138,
                90,89,162,127,26,83,131,125,132,169,132,125,131,83,94,35,37,53,37,74,54,110,75,112,147,110,74,53,0,33,101,27,
                4,136,7,12,77,13,79,155,80,81,99,82,70,107,46,18,47,29,32,33,36,29,85,128,129,139,129,128,85,68,27,28,
                0,34,0,28,27,68,85,38,101,30,124,32,30,101,38,85,68,125,117,126,117,68,39,131,71,118,72,118,71,125,131,22,
                83,27,101,0,84,0,33,101,27,83,22,43,70,16,46,47,22,38,127,90,149,90,127,39,38,22,94,35,27,101,28,73,
                29,32,105,32,29,94,30,33,0,67,0,73,28,101,27,35,37,53,37,54,32,36,30,55,57,58,14,137,59,68,38,51,
                68,39,49,175,49,39,38,53,16,107,44,46,18,83,23,2,19,145,19,2,23,83,35,26,101,28,73,29,0,31,0,33,
                32,29,73,28,101,26,39,71,133,160,133,71,35,43,16,107,17,44,63,45,18,22,100,176,100,22,35,26,125,71,132,126,
                132,71,125,39,26,35,85,38,23,19,20,1,151,1,20,19,23,38,85,37,53,37,74,54,75,76,74,53,92,91,29,128,
                73,115,135,5,11,77,78,79,80,81,56,99,82,15,70,16,17,44,63,46,18,38,95,96,100,86,66,86,100,96,38,22,
                65,97,95,65,22,68,83,60,61,103,148,103,61,60,68,85,29,153,29,83,85,43,70,63,46,18,47,85,68,27,28,73,
                30,32,33,0,84,33,32,73,68,85,94,35,26,29,31,29,27,26,39,170,94,162,129,91,130,91,129,162,65,95,96,100,
                109,100,96,95,65,35,37,53,37,54,38,27,32,67,0,32,30,28,27,39,38,55,56,57,99,137,59,162,129,91,92,152,
                53,70,46,35,38,89,128,90,130,129,90,128,89,38,35,25,60,61,157,61,60,25,37,43,70,17,45,47,83,131,117,132,
                119,132,117,131,83,26,22,173,92,91,162,22,26,25,35,38,27,28,33,0,67,0,28,38,35,73,30,102,73,27,22,28,
                29,34,33,30,29,28,22,25,53,37,74,54,110,75,111,112,113,114,111,110,74,53,92,91,32,29,128,101,115,135,5,6,
                136,7,9,10,12,99,137,82,15,70,16,107,17,47,126,83,127,162,90,129,91,92,173,92,91,129,90,162,127,83,38,23,
                19,20,1,122,142,122,1,20,19,23,38,39,71,117,132,133,118,121,118,133,132,117,71,85,38,27,28,30,124,30,28,27,
                38,85,35,26,2,159,39,26,35,43,107,63,46,18,47,85,177,178,177,68,128,90,91,92,173,90,128,68,85,35,150,92,
                91,26,38,23,20,159,20,2,23,38,26,35,37,53,37,54,55,81,56,58,137,59,15,27,73,29,30,32,33,0,153,30,
                29,53,107,63,46,60,156,103,108,103,156,60,22,39,2,159,39,22,35,83,1,122,179,122,2,83,35,43,107,63,46,18,
                19,20,142,1,20,19,39,28,102,28,27,39,85,68,29,84,0,33,32,29,73,68,85,94,35,132,133,160,133,132,26,134,
                26,94,35,37,53,37,74,54,75,76,74,53,33,32,29,73,27,3,135,116,5,10,11,12,78,13,155,80,56,57,99,58,
                137,82,59,107,63,46,18,47,71,132,133,180,133,132,71,49,181,49,35,28,29,30,33,0,67,30,29,28,35,27,123,0,
                33,27,28,29,182,29,28,22,38,39,127,162,149,162,127,39,22,25,133,168,133,25,37,43,70,16,107,46,18,35,162,89,
                90,129,91,92,130,92,91,129,90,38,35,127,172,89,162,127,25,26,22,60,104,60,22,26,25,53,37,54,38,27,101,28,
                73,67,73,28,101,27,55,81,58,14,137,59,39,125,71,121,125,39,38,53,70,17,45,46,85,131,121,71,131,83,127,162,
                89,92,139,92,89,162,127,83,68,39,2,19,159,19,2,39,68,35,26,38,101,30,31,101,38,26,35,85,43,16,107,44,
                63,45,18,47,35,39,27,28,29,0,67,0,30,29,28,27,39,85,68,71,133,126,133,71,68,85,94,26,83,117,132,118,
                183,118,132,117,83,26,94,35,37,53,37,74,54,110,75,112,147,110,74,53,28,73,32,33,16,107,17,44,63,46,94,38,
                39,48,49,170,48,49,38,39,94,131,71,117,118,169,131,71,117,118,101,30,36,101,30,39,23,2,20,151,23,2,20,39,
                131,133,168,131,133,48,52,48,94,35,38,2,143,2,38,94,35,43,38,19,1,142,19,1,38,85,83,62,83,85,117,133,
                168,117,133,9,16,57,107,12,44,78,14,63,13,45,46,155,59,18,37,53,37,54,55,53,27,131,73,29,32,133,70,44,
                63,46,47,20,1,184,20,1,94,35,39,27,29,67,27,29,39,94,35,35,89,90,130,89,90,35,101,0,105,101,0,38,
                27,29,33,0,102,27,29,33,0,38,39,185,39,43,35,38,73,29,0,67,73,29,0,38,35,85,89,128,92,152,89,128,
                92,85,39,172,39,85,38,39,65,95,96,100,87,65,95,96,100,38,39,85,9,81,70,16,11,57,12,77,44,14,63,45,
                79,155,59,80,15,37,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,95,96,186,96,95,22,83,
                23,1,24,1,23,83,22,25,27,28,29,30,102,30,29,27,22,187,22,25,37,43,44,45,46,47,38,39,52,39,38,25,
                52,38,39,40,41,188,41,40,39,38,25,53,37,54,55,56,57,58,59,15,68,48,69,48,68,189,53,44,63,47,25,65,
                100,66,100,65,38,39,32,33,0,102,0,33,32,28,39,38,35,190,35,25,37,60,156,62,156,60,43,70,17,63,45,46,
                18,47,27,101,28,29,33,102,33,29,101,27,35,38,39,73,32,67,32,73,39,35,25,29,102,29,28,38,25,53,37,74,
                54,75,76,74,53,0,1,29,2,73,3,5,6,7,8,9,10,77,78,79,80,81,57,58,14,82,59,15,70,17,44,63,
                45,46,18,47,83,73,29,0,84,73,83,85,38,86,87,86,85,35,88,89,90,91,92,93,92,91,90,89,35,94,26,39,
                95,96,97,96,95,38,26,35,26,28,32,33,31,0,33,32,29,28,39,26,94,35,43,70,16,17,44,63,45,46,18,85,
                90,92,98,92,90,85,68,22,95,96,86,97,86,96,95,68,38,28,73,30,32,33,0,31,0,33,32,30,73,28,22,37,
                53,37,54,55,57,99,58,95,96,100,86,87,86,100,96,95,53,70,17,63,45,46,18,47,39,27,101,28,30,32,102,32,
                101,27,38,22,103,104,103,39,22,94,26,73,29,33,0,31,30,73,26,83,105,0,33,83,105,29,28,35,94,26,106,26,
                35,43,16,107,17,44,45,38,39,60,108,60,39,38,35,109,35,37,53,37,74,54,110,75,111,112,113,114,111,110,74,53,
                32,29,73,3,115,4,116,8,11,12,77,78,13,79,81,57,58,14,59,15,16,45,18,22,39,117,126,39,22,35,94,71,
                118,160,118,94,26,38,126,117,26,35,94,39,133,160,133,71,39,38,26,83,127,129,92,173,92,129,127,83,26,94,43,16,
                45,47,162,128,129,92,172,129,128,162,22,127,138,92,127,26,39,73,30,33,0,31,30,39,26,22,35,94,26,38,28,29,
                32,31,0,33,32,29,73,28,26,94,35,37,53,37,54,55,56,57,58,59,15,68,39,23,20,159,20,23,39,68,53,70,
                16,107,44,63,46,22,131,125,133,183,133,125,131,22,85,68,127,162,89,128,149,128,89,162,127,26,48,69,26,68,85,35,
                49,170,49,48,38,39,101,73,29,30,33,0,67,0,33,30,29,73,101,39,35,43,70,16,17,44,45,46,18,47,85,71,
                117,132,118,121,118,132,117,71,68,39,28,0,31,0,28,39,68,85,94,35,26,83,127,128,90,129,92,173,92,129,90,128,
                127,83,26,94,35,37,53,37,74,54,75,76,74,53,27,115,4,135,5,136,8,77,78,13,79,80,99,14,137,15,70,16,
                107,17,44,45,46,47,27,30,84,30,27,89,91,191,91,89,68,22,40,192,40,68,71,132,133,118,126,118,133,132,71,83,
                90,129,173,129,90,83,22,35,94,38,60,61,193,61,38,35,95,194,95,94,43,107,44,45,18,35,23,19,143,19,23,94,
                83,174,60,83,94,35,37,53,37,54,55,99,14,15,68,48,50,51,50,48,68,53,107,44,63,46,23,2,20,1,195,1,
                20,2,23,22,39,159,39,22,35,38,60,61,193,61,60,38,35,85,94,65,95,100,194,100,95,65,94,85,43,107,44,63,
                45,46,18,47,35,23,19,122,143,122,19,23,94,39,60,61,103,193,103,60,39,94,26,148,61,26,35,37,53,37,74,54,
                110,75,112,147,110,74,53,29,128,27,3,115,4,135,116,5,136,10,11,78,79,80,56,57,14,137,82,59,107,44,45,47,
                35,27,101,73,67,73,101,27,35,131,125,118,160,83,132,180,118,132,125,131,83,38,65,95,96,86,97,86,96,95,65,25,
                39,60,108,60,38,25,37,43,70,107,63,46,131,125,117,132,168,132,117,162,89,128,90,196,90,128,89,162,26,22,68,71,
                183,125,131,48,49,51,49,48,68,22,26,35,132,160,132,71,39,35,53,37,54,55,81,56,14,137,82,53,16,17,46,47,
                28,29,32,0,102,0,32,22,68,39,92,149,92,39,68,26,83,101,30,33,84,30,29,83,26,94,38,32,0,67,32,101,
                22,94,43,16,107,46,18,94,35,39,30,67,0,33,38,26,101,29,31,30,29,28,101,39,26,94,2,19,20,144,20,19,
                2,38,130,38,35,37,53,37,74,54,75,76,74,53,32,128,135,116,6,136,7,10,11,77,78,13,79,155,80,57,99,137,
                82,59,15,16,107,17,44,46,18,47,27,73,30,33,67,33,30,27,39,101,29,31,29,73,28,101,39,85,38,131,125,71,
                132,133,121,133,132,71,125,131,38,85,60,61,156,157,156,61,60,68,83,49,50,158,50,49,83,22,38,39,23,2,19,1,
                122,159,2,23,39,22,68,94,117,118,160,118,117,94,43,16,107,63,45,46,18,47,71,117,72,71,22,39,20,159,122,1,
                20,19,39,38,22,85,161,85,37,53,37,54,132,154,132,117,55,81,56,58,137,82,38,162,128,129,152,129,128,162,53,70,
                16,107,17,44,47,131,117,118,72,118,117,131,94,35,39,127,90,129,130,129,90,127,39,38,94,26,27,101,28,73,30,32,
                33,0,84,0,33,32,30,73,28,101,27,26,35,43,70,17,44,63,18,47,27,101,28,73,29,30,33,123,33,29,28,101,
                35,0,67,0,30,73,27,162,129,92,93,92,129,162,35,85,39,19,20,151,20,19,39,85,37,53,37,74,54,110,75,111,
                112,163,113,164,165,163,111,110,74,53,128,71,28,162,3,115,6,136,9,10,11,77,78,13,80,56,99,82,59,15,70,44,
                63,45,83,48,166,48,83,68,38,71,126,38,68,39,131,118,160,118,71,131,39,38,89,90,129,91,149,129,90,89,38,68,
                22,162,128,149,91,128,162,22,68,35,88,94,61,156,167,156,61,94,35,43,70,44,63,18,47,85,50,166,50,85,94,35,
                26,27,101,28,73,32,33,31,33,32,101,27,26,29,30,36,30,29,73,28,94,35,37,53,37,54,55,58,82,15,68,23,
                2,19,20,122,159,122,20,19,2,23,68,53,70,16,107,17,44,63,45,46,47,131,125,117,133,168,117,125,131,94,61,167,
                61,35,27,28,73,29,32,33,67,33,32,29,73,28,27,94,83,169,133,83,35,43,17,44,46,18,85,94,38,49,170,49,
                38,94,85,35,65,95,96,86,140,86,96,95,65,26,39,100,97,100,39,26,83,65,95,109,95,65,83,35,37,53,37,74,
                54,75,76,74,53,0,33,32,128,71,162,27,3,4,135,6,7,8,9,12,77,155,80,81,57,99,82,15,17,44,63,46,
                18,68,61,156,148,156,61,83,48,49,171,49,48,83,35,26,38,39,96,100,97,100,96,38,68,65,97,65,39,26,35,43,
                70,107,46,18,27,28,73,29,30,0,102,0,73,27,94,35,38,39,101,32,67,32,30,101,38,94,27,73,36,73,26,30,
                0,31,29,27,26,35,37,53,37,54,101,73,32,105,101,55,56,82,59,38,29,124,0,32,30,29,73,28,39,38,53,70,
                16,46,162,89,128,91,92,172,92,85,39,32,33,124,39,85,94,26,90,129,173,91,129,90,128,89,162,26,35,26,29,34,
                33,32,29,26,83,60,103,174,103,60,83,94,35,43,70,16,46,18,47,38,27,101,30,102,30,101,27,38,94,35,26,127,
                162,89,90,138,90,89,162,127,26,83,131,125,132,169,132,125,131,83,94,35,37,53,37,74,54,110,75,112,147,110,74,53,
                0,33,101,27,4,136,7,12,77,13,79,155,80,81,99,82,70,107,46,18,47,35,27,28,73,30,33,0,36,27,35,85,
                94,29,32,67,0,32,73,28,94,85,68,38,27,101,31,30,29,27,38,26,28,73,32,0,34,0,33,32,73,28,101,26,
                68,22,83,60,103,148,103,60,22,43,70,16,46,47,85,28,73,33,0,124,0,33,85,22,127,90,173,90,83,22,94,39,
                89,130,89,127,35,27,101,29,32,105,73,28,101,27,94,35,37,53,37,54,55,57,58,14,137,59,38,49,175,49,39,68,
                23,20,1,159,1,20,68,53,16,107,44,46,18,2,19,142,19,2,23,38,35,131,125,117,133,154,133,117,125,131,30,0,
                67,0,32,30,29,35,43,16,107,17,44,63,45,18,23,2,19,122,142,23,22,1,159,122,1,2,83,20,24,20,19,83,
                22,35,26,39,131,125,71,117,126,117,71,125,131,39,26,35,37,53,37,74,54,75,76,74,53,92,91,29,128,73,115,135,
                5,11,77,78,79,80,81,56,99,82,15,70,16,17,44,63,46,18,38,95,96,100,86,66,86,100,96,38,22,65,97,95,
                65,22,68,83,60,61,103,148,103,61,60,68,85,29,153,29,83,85,43,70,63,46,18,47,85,68,27,28,73,30,32,33,
                0,84,33,32,73,68,85,94,35,26,29,31,29,27,26,39,170,94,162,129,91,130,91,129,162,65,95,96,100,109,100,96,
                95,65,35,37,53,37,54,38,27,32,67,0,32,30,28,27,39,38,55,56,57,99,137,59,162,129,91,92,152,53,70,46,
                35,38,89,128,90,130,129,90,128,89,38,35,25,60,61,157,61,60,25,37,43,70,17,45,47,83,131,117,132,119,132,117,
                131,83,26,22,173,92,91,162,22,26,25,35,38,27,28,33,0,67,0,28,38,35,73,30,102,73,27,22,28,29,34,33,
                30,29,28,22,25,53,37,74,54,110,75,111,112,113,114,111,110,74,53,92,91,32,29,128,101,115,135,5,6,136,7,9,
                10,12,99,137,82,15,70,16,107,17,47,22,2,159,2,22,39,131,117,132,133,118,121,118,133,132,117,131,83,127,128,90,
                129,173,129,90,128,127,83,85,38,27,29,30,124,30,29,27,39,85,35,65,95,96,100,86,140,86,100,96,95,65,35,43,
                107,63,46,18,47,60,157,60,22,23,2,20,159,20,2,23,38,22,85,177,178,177,85,37,68,162,90,91,92,173,92,91,
                90,162,68,53,37,54,55,81,56,58,137,59,15,27,73,29,30,32,153,30,29,53,107,63,46,60,108,60,85,38,39,177,
                197,177,39,85,35,2,143,2,38,35,43,107,63,46,18,39,28,102,28,27,39,85,68,29,33,0,84,0,33,32,29,73,
                19,159,68,85,94,20,1,143,1,20,19,35,26,39,133,118,126,118,133,39,26,94,35,37,53,37,74,54,75,76,74,53,
                33,32,29,73,27,3,135,116,5,10,11,12,78,13,155,80,56,57,99,58,137,82,59,107,63,46,18,47,38,39,27,101,
                73,29,30,32,33,124,32,29,73,38,35,26,28,31,101,27,39,68,34,33,28,68,26,38,127,162,89,90,91,92,130,92,
                162,38,94,39,128,130,91,90,128,89,127,94,35,25,83,27,73,123,30,83,25,37,101,28,32,124,32,73,28,101,27,39,
                43,70,16,107,46,18,38,162,89,90,129,91,92,172,92,91,129,38,25,22,127,128,149,90,128,89,162,127,22,25,53,37,
                54,55,81,58,14,137,59,27,101,28,73,30,0,198,0,30,73,28,101,27,53,70,17,45,46,85,38,101,28,29,124,101,
                38,68,26,131,71,126,71,131,26,83,127,89,128,90,92,173,92,90,128,89,127,83,68,85,43,16,107,44,63,45,18,47,
                27,30,0,123,0,27,35,85,83,89,90,129,139,129,90,83,68,38,39,101,73,31,30,29,73,28,101,39,38,68,85,94,
                26,128,91,92,149,91,128,26,94,35,37,38,162,152,92,89,162,38,53,37,74,54,110,75,112,147,110,74,53,33,133,29,
                28,131,27,3,4,135,116,136,7,8,10,11,13,80,57,99,14,16,107,44,63,46,18,22,96,100,86,97,100,96,68,60,
                156,104,156,60,22,68,65,199,86,65,94,26,38,39,61,104,61,39,26,35,94,131,125,118,160,118,125,131,26,39,126,39,
                38,26,35,43,16,107,17,44,63,45,46,131,117,72,117,131,22,39,125,132,133,126,133,132,125,39,22,85,68,38,96,97,
                96,38,68,83,23,2,19,20,1,184,1,20,19,2,23,85,37,53,37,54,55,81,57,14,59,15,162,89,129,91,92,139,
                92,91,129,89,162,83,53,70,44,63,46,47,177,64,177,73,29,30,33,0,102,0,33,30,73,85,38,39,27,124,38,85,
                94,26,28,32,33,34,33,32,29,28,27,26,94,43,70,16,44,63,45,156,108,156,35,27,73,33,0,67,0,33,73,39,
                94,67,27,94,35,85,38,39,30,32,33,0,124,0,33,32,30,39,38,85,37,
                ];
                w.extend(codes.iter().map(|&i|lib[i as usize]));
            }
            22 => { // joint, 111 -> 69 records
                w.extend([t(0,1,2),t(2,3,4),t(0,1,2),t(5,6,1),t(7,8,5),t(5,6,1),t(0,1,2)]);
                w.extend([t(2,3,4),c(0,4),t(1,4,2),c(0,4),c(9,0),c(9,3),c(0,3)]);
                w.extend([t(2,3,9),t(1,4,2),t(5,6,1),t(7,8,5),t(5,6,1),t(1,4,2),t(2,3,9)]);
                w.extend([t(1,4,2),c(9,0)]);
                w.extend_from_within(18..22);
                w.extend_from_within(16..22);
                w.extend([t(5,6,1)]);
                for i in 0..15{w.extend([c(10+2*i,11+2*i)]);}
                w.extend([c(38,6)]);
                for i in 0..14{w.extend([c(36-2*i,38-2*i)]);}
                w.extend([t(40,41,10)]);
                for i in 0..14{w.extend([t(10+2*i,11+2*i,12+2*i)]);}
                w.extend([x(39),t(38,39,6),c(0,3),x(6)]);
                for j in (0..4).rev(){w.push(w[j]);}
                for j in (0..6).rev(){w.push(w[j]);}
                w.extend([t(5,6,1)]);
                w.extend_from_within(11..20);
                w.extend([t(2,3,0),c(9,0)]);
                for j in (96..103).rev(){w.push(w[j]);}
                w.extend([c(0,4),t(3,4,0),c(0,4),t(5,6,1),t(7,8,5),t(5,6,1),t(0,1,4)]);
                w.extend([t(5,6,1),t(7,8,5)]);
                w.extend_from_within(33..81);
                w.extend([x(6)]);
                for j in (112..122).rev(){w.push(w[j]);}
            }
            23 => { // joint, 95 -> 53 records
                w.extend([t(0,1,2),t(2,3,4),t(0,1,2),t(5,6,1),t(7,8,5),t(5,6,1),t(0,1,2)]);
                w.extend([t(2,3,4),c(0,4),t(1,4,2),c(0,4),c(9,0),c(9,3),c(0,3)]);
                w.extend([t(2,3,9),t(1,4,2),t(5,6,1),t(7,8,5),t(5,6,1),t(1,4,2),t(2,3,9)]);
                w.extend([t(1,4,2),c(9,0)]);
                w.extend_from_within(18..22);
                w.extend_from_within(16..22);
                w.extend([t(5,6,1),c(10,6)]);
                for i in 0..14{w.extend([c(11+i,10+i)]);}
                for i in 0..15{w.extend([t(25-i,26+i,24-i)]);}
                w.extend([t(10,41,6),c(0,3),x(6)]);
                for j in (0..4).rev(){w.push(w[j]);}
                for j in (0..6).rev(){w.push(w[j]);}
                w.extend([t(5,6,1)]);
                w.extend_from_within(11..20);
                w.extend([t(2,3,0),c(9,0)]);
                for j in (80..87).rev(){w.push(w[j]);}
                w.extend([c(0,4),t(3,4,0),c(0,4),t(5,6,1),t(7,8,5),t(5,6,1),t(0,1,4)]);
                w.extend([t(5,6,1),t(7,8,5)]);
                w.extend_from_within(33..65);
                w.extend([x(6)]);
                for j in (96..106).rev(){w.push(w[j]);}
            }
            24 => { // across, 95 -> 53 records
                w.extend([t(0,1,2),t(3,4,1),t(5,6,4),t(7,8,5),t(5,6,4),t(3,4,1),t(0,1,9)]);
                w.extend([c(2,9)]);
                for j in (0..6).rev(){w.push(w[j]);}
                w.extend([c(9,0),c(2,0),c(2,9),t(5,6,4),t(4,9,1),t(0,1,3),t(4,9,1)]);
                w.extend([t(5,6,4),t(7,8,5)]);
                for j in (17..22).rev(){w.push(w[j]);}
                w.extend([t(10,11,6),t(12,13,11)]);
                for i in 0..5{w.extend([t(14+2*i,15+2*i,12+2*i)]);}
                w.extend([t(24,25,23)]);
                for i in 0..7{w.extend([t(26+2*i,27+2*i,24+2*i)]);}
                w.extend([t(40,41,39),c(39,36)]);
                for i in 0..6{w.extend([c(36-2*i,34-2*i)]);}
                w.extend([c(24,23),c(23,20)]);
                for i in 0..4{w.extend([c(20-2*i,18-2*i)]);}
                w.extend([c(12,11),c(11,6),c(9,0),x(6),t(5,6,4),t(3,4,1)]);
                for j in (8..14).rev(){w.push(w[j]);}
                w.extend([t(0,1,2),t(3,4,1),t(5,6,4),c(2,9)]);
                for j in (63..71).rev(){w.push(w[j]);}
                w.extend([c(9,0),c(2,0),c(2,9),c(9,3),t(3,4,1),c(9,3)]);
                for j in (18..26).rev(){w.push(w[j]);}
                w.extend([c(9,3),t(0,3,9),c(9,3),t(5,6,4),t(7,8,5),t(5,6,4),t(4,9,3)]);
                w.extend([t(5,6,4),t(7,8,5)]);
                w.extend_from_within(27..59);
                w.extend([x(6)]);
                for j in (95..105).rev(){w.push(w[j]);}
                w.extend([c(9,0)]);
            }
            25 => { // four, 770 -> 728 records
                w.extend([c(0,1),t(1,2,0),c(0,1),c(3,4),t(2,4,3),c(3,4),t(5,6,2)]);
                w.extend([t(7,8,5),t(5,6,2),t(0,3,6),t(1,4,6),t(5,6,2),t(7,8,5),t(5,6,2)]);
                w.extend_from_within(0..9);
                for j in (6..11).rev(){w.push(w[j]);}
                w.extend([c(9,7),t(10,11,7)]);
                for i in 0..100{w.extend([t(12+2*i,13+2*i,11+2*i)]);}
                w.extend([t(9,212,211),t(213,214,9),t(215,216,214),t(217,218,216),t(219,220,218),t(6,221,220),t(5,222,6)]);
                w.extend([t(223,224,5)]);
                for j in (28..137).rev(){w.push(w[j]);}
                w.extend_from_within(0..28);
                w.extend([t(225,226,8),t(11,227,226)]);
                for i in 0..100{w.extend([t(13+2*i,228+i,11+2*i)]);}
                w.extend([t(9,328,211),t(214,329,9),t(216,330,214),t(218,331,216),t(220,332,218),t(6,333,220),t(5,334,6)]);
                w.extend([t(335,336,5)]);
                for j in (275..384).rev(){w.push(w[j]);}
                w.extend([x(8)]);
                w.extend_from_within(0..275);
                w.extend([c(3,4),c(0,1),c(4,3),t(1,3,0),x(4),c(3,0),t(0,4,3)]);
                w.extend([c(3,0),x(1),t(6,8,2),t(5,7,6),t(1,4,5),x(5),t(5,7,6)]);
                w.extend([t(6,8,2),t(0,2,3)]);
                w.extend_from_within(779..785);
                for j in (523..742).rev(){w.push(w[j]);}
                w.extend_from_within(779..792);
                w.extend_from_within(275..495);
                w.extend_from_within(779..1024);
                for j in (770..779).rev(){w.push(w[j]);}
            }
            26 => { // composition, 57 -> 37 records
                w.extend([t(0,1,2),t(3,4,0),t(0,1,2),t(5,6,1),t(7,8,1),t(0,1,2),t(3,4,0)]);
                w.extend([t(0,1,2),c(8,6),t(2,6,8),c(8,6),c(7,5),t(2,5,7),c(7,5)]);
                for j in (0..8).rev(){w.push(w[j]);}
                w.extend_from_within(8..14);
                w.extend([t(9,10,3)]);
                w.extend_from_within(0..28);
                w.extend([c(7,5),c(8,6),c(5,7),t(6,7,8),x(5),c(7,8),t(5,8,7)]);
                w.extend([c(7,8),x(6),t(3,8,7),t(2,4,3),t(1,10,2),t(0,9,1),t(5,6,0)]);
                w.extend([x(0)]);
                for j in (66..70).rev(){w.push(w[j]);}
                w.extend_from_within(67..75);
                for j in (57..66).rev(){w.push(w[j]);}
                w.extend([t(9,10,3)]);
            }
            27 => { // conjunction, 58 -> 50 records
                w.extend([t(0,1,2),t(3,4,0),t(0,1,2),t(5,6,1),t(7,8,1),t(0,1,2),t(3,4,0)]);
                w.extend([t(0,1,2),c(8,5),t(2,5,8),c(8,5),c(7,6),t(2,6,7),c(7,6)]);
                for j in (0..8).rev(){w.push(w[j]);}
                w.extend_from_within(8..14);
                w.extend([t(9,10,4),x(4)]);
                w.extend_from_within(0..28);
                w.extend([c(7,6),c(8,5),c(6,7),t(5,7,8),x(6),c(7,8),t(6,8,7)]);
                w.extend([c(7,8),x(5),t(4,8,7),t(2,3,4),t(0,1,2),t(5,6,0),x(0)]);
                w.extend([t(0,1,2),t(9,10,1),x(1)]);
                w.extend_from_within(69..75);
                w.extend([t(2,3,4)]);
                w.extend_from_within(67..82);
                for j in (58..67).rev(){w.push(w[j]);}
                w.extend([t(9,10,4),x(4)]);
            }
            28 => { // reverse, 28 -> 32 records
                w.extend([t(0,1,2),t(3,4,0),t(0,1,2),t(5,6,1),t(7,8,1),t(0,1,2),t(3,4,0)]);
                w.extend([t(0,1,2),c(8,6),t(2,6,8),c(8,6),c(7,5),t(2,5,7),c(7,5)]);
                for j in (0..8).rev(){w.push(w[j]);}
                w.extend_from_within(8..14);
                w.extend([c(7,5),c(8,6),c(5,7),t(6,7,8),x(5),c(7,8),t(5,8,7)]);
                w.extend([c(7,8),x(6),t(2,8,7),t(1,4,2),t(0,3,1),t(5,6,0),x(0)]);
                w.extend([t(0,3,1),t(1,4,2)]);
                w.extend_from_within(37..44);
                for j in (28..37).rev(){w.push(w[j]);}
            }
                    _=>unreachable!()
                }
                w
            })
        }
        // Precompute one observation per role. Direct observations
        // read field 0, 1 or 2. Partner observations use the XOR of
        // two controls and a previously bound role.
        type Plan40=(Vec<(u16,u16,u16)>,u64);
        fn plan40(id:usize,a:&[Rec],b:&[Rec])->&'static Plan40{
            use std::sync::OnceLock;
            static P:[OnceLock<Plan40>;29]=[const {OnceLock::new()};29];
            P[id].get_or_init(||{
                let mut seq=Vec::new();
                let mut known=[false;628];
                let mut add=|k:usize,q:u16,f:u16,seen:&mut [bool;628]|{
                    if !seen[q as usize]{seq.push((k as u16,q,f));seen[q as usize]=true;}
                };
                for (i,g) in a.iter().enumerate(){
                    if g.kind==13{add(i,g.c,2,&mut known);}
                    else{
                        add(i,g.a,0,&mut known);
                        if g.kind==8{add(i,g.b,1,&mut known);}
                    }
                }
                for last in [false,false,true]{
                    for (i,g) in a.iter().enumerate().filter(|(_,g)|g.kind==13){
                        if known[g.a as usize]{add(i,g.b,g.a+3,&mut known);}
                        else if known[g.b as usize]{add(i,g.a,g.b+3,&mut known);}
                        else if last{add(i,g.a,0,&mut known);add(i,g.b,1,&mut known);}
                    }
                }
                let count=|v:&[Rec]|v.iter().filter(|g|g.kind==13).count();
                let gain=count(a).checked_sub(count(b)).unwrap();
                assert!(gain>0 && b.len()<=a.len()+14*gain);
                assert!(b.iter().all(|&g|super::valid(g) && [g.a,g.b,g.c].iter().all(|&q|q==NONE || known[q as usize])));
                (seq,gain as u64)
            })
        }
        fn bind40(id:usize,src:&[Rec],unchanged:&[Rec],out:&mut Vec<Rec>)->Option<u64>{
            let (a,b)=word40(id).split_at(SIZE40[id]);
            let (seq,gain)=plan40(id,a,b);
            let mut map=[NONE;628];
            let mut used=[false;628];
            for &(i,role,f) in seq{
                let h=src[i as usize];
                let q=match f {0=>h.a,1=>h.b,2=>h.c,_=>h.a^h.b^map[(f-3) as usize]};
                if q>=628 || used[q as usize]{return None;}
                used[q as usize]=true;map[role as usize]=q;
            }
            let rename=|g:&Rec| {
                let f=|q:u16|map[q as usize];
                match g.kind {6=>x(f(g.a)),8=>c(f(g.a),f(g.b)),_=>t(f(g.a),f(g.b),f(g.c))}
            };
            if !a.iter().map(rename).eq(src[..a.len()].iter().copied()){return None;}
            out.extend_from_slice(unchanged);
            out.extend(b.iter().map(rename));
            Some(*gain)
        }
        #[inline(never)]
        pub(super) fn run40(buf:&mut Vec<Rec>,pending:&mut Vec<Rec>,last:bool)->(u64,i64){
            if !last && pending.len()+buf.len()<13 {pending.append(buf);return (0,0);}
            if !pending.is_empty() {
                pending.append(buf);
                std::mem::swap(pending,buf);
            }
            let before=buf.len();
            let (mut i,mut from,mut saved)=(0,0,0u64);
            let mut out=Vec::new();
            let mut candidates:Vec<(usize,u32)>=Vec::new();
            // Every bank or mask has six CX with one control at
            // offsets 3..8. Test five prospective starts at once.
            let mut j=0;
            while j+23<=before {
                if (buf[j+7].a!=buf[j+8].a) | (buf[j+7].kind!=8) {j+=5;continue;}
                let a=buf[j].a;
                if buf[j+22].kind==13 && buf[j+1].a==buf[j+2].a && buf[j+3].a==buf[j+8].a
                    && buf[j+19].a==buf[j+22].c
                    && buf[j+21].a==buf[j+1].a && buf[j+21].a!=a && buf[j+9].a==buf[j+13].a {
                    candidates.push((j,1<<21));
                }
                if j+26<before && a==buf[j+1].a && a==buf[j+20].a && a==buf[j+25].a {
                    for (n,m) in [(26,5<<18),(31,1<<17),(62,1<<19)] {
                        if j+n<before && buf[j+n].kind==13 && buf[j+n].c==a {candidates.push((j,m));}
                    }
                }
                j+=1;
            }
            // All other anchors are CCX triples with equal end gates.
            // Test target and kind before loading the complete records.
            for p in 1..before.saturating_sub(1) {
                let l=buf[p-1];
                let h=buf[p+1];
                if (l.c!=h.c) | (l.kind!=13) | (buf[p].kind!=13) {continue;}
                if l!=h {continue;}
                if p+6<before && l==buf[p+4] && l==buf[p+6] && buf[p]==buf[p+5] {
                    candidates.push((p-1,7<<26));
                    if p>=7 && buf[p-7].kind==8 && buf[p-7]==buf[p-5] {
                        candidates.push((p-7,1<<25));
                    }
                }
                if p+6<before && l==buf[p+5] && buf[p]==buf[p+6] {
                    candidates.push((p-1,3<<22));
                }
                if p>=3 && p+8<before && l==buf[p+6] && l==buf[p+8] && buf[p-3].kind==13 {
                    candidates.push((p-3,1<<24));
                }
                if p>=2 && p+3<before && buf[p-2].kind==13 && buf[p+2].kind==13
                    && (buf[p]==buf[p+2] || l==buf[p+3]) {
                    candidates.push((p-2,3));
                }
                if p+3<before && buf[p+2].kind==8 && buf[p+3].kind==8 {
                    candidates.push((p-1, (1<<3)|(1<<5)|(1<<8)|(1<<10)|(1<<13)|(1<<15)));
                }
                if p>=9 && buf[p-2].kind==6 {
                    for (j,id) in [(9,6),(10,11),(11,16)] {
                        if p>=j && buf[p-j].kind==13 && buf[p-j+1].kind==8 {candidates.push((p-j,1<<id));}
                    }
                }
                if p>=20 && buf[p-2].kind==13 && buf[p-3].kind==13 {
                    for (j,id) in [(20,2),(24,7),(28,12)] {
                        if p>=j && buf[p-j].kind==13 && buf[p-j+2].kind==8 &&
                            (buf[p-j+2].b==buf[p-j].a || buf[p-j+2].b==buf[p-j].b) {candidates.push((p-j,5<<id));}
                    }
                }
            }
            candidates.sort_unstable();
            let limit=if last {before} else {before.saturating_sub(64)};
            'scan:for (start,mut mask) in candidates {
                if start<i || start>=limit {continue;}
                i=start;
                let w=&buf[i..];
                while mask!=0 {
                    let id=mask.trailing_zeros() as usize;
                    mask&=mask-1;
                    if w.len()<SIZE40[id]{if !last {pending.extend_from_slice(&buf[i..]);break 'scan;} continue;}
                    if let Some(gain)=bind40(id,w,&buf[from..i],&mut out) {
                        saved+=gain;
                        i+=SIZE40[id];from=i;continue 'scan;
                    }
                }

            }
            if pending.is_empty() {i=i.max(limit);pending.extend_from_slice(&buf[i..]);}
            if from==0 {buf.truncate(i);}else{out.extend_from_slice(&buf[from..i]);*buf=out;}
            (saved,buf.len() as i64-i as i64)
        }
        // R41. Role numbers in these templates are local variables.
        // A match must reproduce every unconditional record under one
        // injective assignment. No offsets or wire IDs from the input
        // corpus participate in the acceptance check.
        const SIZE41:[usize;5]=[1796,133,5,5,5];
        fn word41(id:usize)->&'static [Rec]{
            use std::sync::OnceLock;
            static WORDS:[OnceLock<Vec<Rec>>;5]=[const {OnceLock::new()};5];
            WORDS[id].get_or_init(||{
                let mut w:Vec<Rec>=Vec::new();
                match id {
            0 => { // two, 1796 -> 1942 records
                w.extend([t(0,1,2),x(3),x(4),c(4,2),c(2,4),t(4,5,2),t(0,6,5)]);
                w.extend([t(4,5,2),t(2,3,4)]);
                w.extend_from_within(5..9);
                for i in 0..12{w.extend([x(7+i)]);}
                w.extend([t(13,19,4),t(13,20,14),t(8,19,20),t(7,21,19),t(3,5,21),t(0,6,5),t(3,5,21)]);
                w.extend([t(7,21,19),t(8,19,20),x(19),x(20),t(13,19,4),t(13,20,14),c(13,14)]);
                w.extend([t(4,19,13),t(14,20,13)]);
                w.extend_from_within(27..36);
                w.extend([t(4,19,13),t(14,20,13),c(13,14),t(15,22,14),t(15,23,16),t(10,22,23),t(9,20,22)]);
                for j in (41..48).rev(){w.push(w[j]);}
                w.extend([t(9,20,22),t(10,22,23),x(22),x(23),t(15,22,14),t(15,23,16),c(15,16)]);
                w.extend([t(14,22,15),t(16,23,15)]);
                w.extend_from_within(55..68);
                w.extend([t(14,22,15),t(16,23,15),c(15,16),t(17,24,16),t(4,17,18),t(12,24,4),t(11,23,24)]);
                for j in (73..84).rev(){w.push(w[j]);}
                w.extend([t(11,23,24),t(12,24,4),x(24),x(4),t(17,24,16),t(4,17,18),c(17,18)]);
                w.extend([t(16,24,17),t(4,18,17)]);
                w.extend_from_within(91..108);
                w.extend([t(16,24,17),t(4,18,17),c(17,18),c(19,25),c(26,19)]);
                for i in 0..115{w.extend([c(27+i,26+i)]);}
                w.extend([c(17,141)]);
                for i in 0..4{w.extend([c(16-i,17-i)]);}
                w.extend([c(4,13),c(2,4),c(1,2),c(142,1),x(141),x(25)]);
                for i in 0..118{w.extend([x(143+i)]);}
                w.extend([t(143,261,25),t(25,144,19),t(19,145,26)]);
                for i in 0..115{w.extend([t(26+i,146+i,27+i)]);}
                w.extend([t(12,141,17)]);
                for i in 0..4{w.extend([t(11-i,17-i,16-i)]);}
                w.extend([t(7,13,4),t(3,4,2),t(0,2,1),t(1,6,18)]);
                for j in (379..505).rev(){w.push(w[j]);}
                for j in (133..259).rev(){w.push(w[j]);}
                w.extend([c(25,261),c(142,18),c(0,1),c(3,2),c(7,4)]);
                for i in 0..5{w.extend([c(8+i,13+i)]);}
                for i in 0..116{w.extend([c(260-i,141-i)]);}
                w.extend([c(144,19),c(143,25),t(18,143,261)]);
                for i in 0..117{w.extend([c(144+i,143+i)]);}
                w.extend([c(12,260)]);
                for i in 0..5{w.extend([c(11-i,12-i)]);}
                w.extend([c(3,7),c(0,3),x(6),x(0),x(142),t(6,18,142),t(6,142,0)]);
                w.extend([t(0,18,1),t(0,1,3),t(3,18,2),t(2,3,7),t(7,18,4),t(4,7,8)]);
                for i in 0..4{w.extend([t(8+i,18,13+i),t(8+i,13+i,9+i)]);}
                w.extend([t(12,18,17),t(12,17,260)]);
                for i in 0..116{w.extend([t(18,260-i,141-i),t(141-i,260-i,259-i)]);}
                w.extend([t(18,144,19),t(19,144,143),t(18,143,25),t(25,261,18),t(18,143,261),t(25,261,18),t(18,143,261)]);
                w.extend([t(19,144,143)]);
                for i in 0..116{w.extend([t(26+i,145+i,144+i)]);}
                w.extend([t(12,17,260)]);
                for i in 0..4{w.extend([t(11-i,16-i,12-i)]);}
                w.extend([t(4,7,8),t(2,3,7),t(0,1,3),t(6,142,0)]);
                for j in (887..1012).rev(){w.push(w[j]);}
                w.extend([t(143,261,18)]);
                for j in (760..886).rev(){w.push(w[j]);}
                w.extend([x(6),x(1),t(1,6,142),c(1,142),x(142),t(6,142,1),c(142,1)]);
                w.extend([x(2),t(1,6,2),c(2,1),t(0,1,2),x(0),t(2,6,1)]);
                w.extend_from_within(0..24);
                w.extend([x(141),t(13,25,4),t(13,20,14),t(8,25,20),t(7,21,25),t(3,5,21),t(0,6,5)]);
                w.extend([t(3,5,21),t(7,21,25),t(8,25,20),x(25),x(20),t(13,25,4),t(13,20,14)]);
                w.extend([c(13,14),t(4,25,13),t(14,20,13)]);
                w.extend_from_within(1690..1699);
                w.extend([t(4,25,13)]);
                w.extend_from_within(51..57);
                for j in (1704..1711).rev(){w.push(w[j]);}
                w.extend_from_within(64..75);
                w.extend_from_within(1720..1731);
                w.extend_from_within(86..90);
                w.extend([t(4,17,141)]);
                for j in (124..128).rev(){w.push(w[j]);}
                for j in (1736..1745).rev(){w.push(w[j]);}
                w.extend_from_within(104..109);
                w.extend([t(4,17,141),c(17,141),t(16,24,17),t(4,141,17)]);
                w.extend_from_within(1754..1771);
                w.extend([t(16,24,17),t(4,141,17),c(17,141)]);
                w.extend_from_within(1663..1668);
                w.extend_from_within(13..25);
                w.extend([c(2,4),c(4,2),t(1,17,18),t(17,19,16),t(15,24,16),t(15,23,14),t(13,22,14)]);
                w.extend([t(13,20,4),t(2,21,4),t(12,19,1),t(11,24,19),t(10,23,24),t(9,22,23),t(8,20,22)]);
                w.extend([t(7,21,20),t(3,5,21),t(0,6,5)]);
                for j in (1822..1829).rev(){w.push(w[j]);}
                w.extend([x(1),x(19),x(24),x(23),x(22),x(20),x(21)]);
                w.extend_from_within(1815..1822);
                w.extend_from_within(1837..1844);
                w.extend([c(17,18),t(1,18,17),c(17,18),c(17,18),t(16,19,17),c(17,18),c(13,14)]);
                w.extend([c(15,14),t(14,22,13),c(15,14),c(13,14),c(13,14),t(4,20,13),c(13,14)]);
                w.extend_from_within(1822..1839);
                w.extend([x(22),x(20)]);
                w.extend_from_within(1858..1872);
                w.extend_from_within(1887..1891);
                w.extend([c(16,15),c(16,17),c(16,18),c(18,15),t(15,24,16)]);
                for j in (1909..1913).rev(){w.push(w[j]);}
                w.extend([c(15,16),c(15,17),c(15,18),t(14,23,15),c(15,18),c(15,17),c(15,16)]);
                for j in (1874..1885).rev(){w.push(w[j]);}
                w.extend([x(24),x(23)]);
                w.extend_from_within(1909..1925);
                w.extend([x(24),x(23),c(4,2)]);
                for i in 0..6{w.extend([c(4,13+i)]);}
                w.extend([c(18,2),t(2,21,4)]);
                for j in (1956..1964).rev(){w.push(w[j]);}
                w.extend([t(3,5,21),t(0,6,5),t(3,5,21),x(21)]);
                for j in (1956..1973).rev(){w.push(w[j]);}
                w.extend([x(21)]);
                w.extend_from_within(133..1267);
                w.extend([c(25,261),t(18,143,25),c(25,261),c(261,18),c(143,25),c(18,143),t(25,143,261)]);
                w.extend([c(18,143),c(143,25),c(143,18),c(261,25),t(25,143,18),c(261,25)]);
                for j in (3132..3138).rev(){w.push(w[j]);}
                w.extend_from_within(1272..1668);
                w.extend_from_within(1676..1688);
                w.extend([c(2,4),c(4,2),t(1,17,141),t(17,25,16)]);
                w.extend_from_within(1846..1851);
                w.extend([t(12,25,1),t(11,24,25)]);
                for j in (1925..1936).rev(){w.push(w[j]);}
                w.extend([t(11,24,25),t(12,25,1),x(1)]);
                for i in 0..4{w.extend([x(25-i)]);}
                w.extend([x(20),x(21)]);
                w.extend_from_within(3558..3565);
                w.extend_from_within(3580..3587);
                w.extend([c(17,141),t(1,141,17),c(17,141),c(17,141),t(16,25,17),c(17,141)]);
                w.extend_from_within(1897..1905);
                w.extend_from_within(3565..3582);
                w.extend([x(22),x(20)]);
                w.extend_from_within(3601..3615);
                w.extend_from_within(3630..3634);
                w.extend([c(16,15),c(16,17),c(16,141),c(141,15),t(15,24,16)]);
                for j in (3652..3656).rev(){w.push(w[j]);}
                w.extend([c(15,16),c(15,17),c(15,141),t(14,23,15),c(15,141)]);
                w.extend_from_within(1923..1940);
                w.extend_from_within(3654..3668);
                w.extend_from_within(1954..1962);
                w.extend([c(4,141),c(141,2),t(2,21,4)]);
                for j in (3699..3707).rev(){w.push(w[j]);}
                w.extend_from_within(1973..1983);
                for j in (3699..3710).rev(){w.push(w[j]);}
                w.extend([x(21)]);
            }
            1 => { // one, 133 -> 207 records
                w.extend([t(0,1,2),x(3),x(4),c(4,2),c(2,4),t(4,5,2),t(0,6,5)]);
                w.extend([t(4,5,2),t(2,3,4)]);
                w.extend_from_within(5..9);
                for i in 0..12{w.extend([x(7+i)]);}
                w.extend([t(13,19,4),t(13,20,14),t(8,19,20),t(7,21,19),t(3,5,21),t(0,6,5),t(3,5,21)]);
                w.extend([t(7,21,19),t(8,19,20),x(19),x(20),t(13,19,4),t(13,20,14),c(13,14)]);
                w.extend([t(4,19,13),t(14,20,13)]);
                w.extend_from_within(27..36);
                w.extend([t(4,19,13),t(14,20,13),c(13,14),t(15,22,14),t(15,23,16),t(10,22,23),t(9,20,22)]);
                for j in (41..48).rev(){w.push(w[j]);}
                w.extend([t(9,20,22),t(10,22,23),x(22),x(23),t(15,22,14),t(15,23,16),c(15,16)]);
                w.extend([t(14,22,15),t(16,23,15)]);
                w.extend_from_within(55..68);
                w.extend([t(14,22,15),t(16,23,15),c(15,16),t(17,24,16),t(4,17,18),t(12,24,4),t(11,23,24)]);
                for j in (73..84).rev(){w.push(w[j]);}
                w.extend([t(11,23,24),t(12,24,4),x(24),x(4),t(17,24,16),t(4,17,18),c(17,18)]);
                w.extend([t(16,24,17),t(4,18,17)]);
                w.extend_from_within(91..108);
                w.extend([t(16,24,17),t(4,18,17),c(17,18)]);
                w.extend_from_within(0..5);
                w.extend_from_within(13..25);
                w.extend([c(2,4),c(4,2),t(1,17,18),t(17,19,16),t(15,24,16),t(15,23,14),t(13,22,14)]);
                w.extend([t(13,20,4),t(2,21,4),t(12,19,1),t(11,24,19),t(10,23,24),t(9,22,23),t(8,20,22)]);
                w.extend([t(7,21,20),t(3,5,21),t(0,6,5)]);
                for j in (159..166).rev(){w.push(w[j]);}
                w.extend([x(1),x(19),x(24),x(23),x(22),x(20),x(21)]);
                w.extend_from_within(152..159);
                w.extend_from_within(174..181);
                w.extend([c(17,18),t(1,18,17),c(17,18),c(17,18),t(16,19,17),c(17,18),c(13,14)]);
                w.extend([c(15,14),t(14,22,13),c(15,14),c(13,14),c(13,14),t(4,20,13),c(13,14)]);
                w.extend_from_within(159..176);
                w.extend([x(22),x(20)]);
                w.extend_from_within(195..209);
                w.extend_from_within(224..228);
                w.extend([c(16,15),c(16,17),c(16,18),c(18,15),t(15,24,16)]);
                for j in (246..250).rev(){w.push(w[j]);}
                w.extend([c(15,16),c(15,17),c(15,18),t(14,23,15),c(15,18),c(15,17),c(15,16)]);
                for j in (211..222).rev(){w.push(w[j]);}
                w.extend([x(24),x(23)]);
                w.extend_from_within(246..262);
                w.extend([x(24),x(23),c(4,2)]);
                for i in 0..6{w.extend([c(4,13+i)]);}
                w.extend([c(18,2),t(2,21,4)]);
                for j in (293..301).rev(){w.push(w[j]);}
                for j in (262..273).rev(){w.push(w[j]);}
                w.extend([x(21)]);
                for j in (293..310).rev(){w.push(w[j]);}
                w.extend([x(21)]);
            }
            2 => { // apex, 5 -> 19 records
                w.extend([t(0,1,2),t(2,3,1),t(0,1,3),t(2,3,1),t(0,1,3),c(2,3),t(0,1,2)]);
                w.extend([c(2,3),c(3,1),c(0,2),c(1,0),t(0,2,3),c(1,0),c(0,2)]);
                w.extend([c(0,1),c(3,2),t(0,2,1),c(3,2)]);
                for j in (8..14).rev(){w.push(w[j]);}
            }
            3 => { // low, 5 -> 10 records
                w.extend([t(0,1,2),t(2,3,4),t(0,1,3),t(2,3,4),t(0,1,3),c(2,3),c(2,4)]);
                w.extend([t(0,1,2),c(2,4),c(2,3),t(2,3,4),c(3,4),t(0,1,3),c(3,4)]);
                w.extend([t(2,3,4)]);
            }
            4 => { // lowrev, 5 -> 10 records
                w.extend([t(0,1,2),t(2,3,4),t(0,1,2),t(2,3,4),t(0,1,3),t(2,3,4),c(2,4)]);
                w.extend([t(0,1,2),c(2,4),t(2,3,4),c(3,2),c(3,4),t(0,1,3),c(3,4)]);
                w.extend([c(3,2)]);
            }
                    _=>unreachable!()
                }
                w
            })
        }
        // Precompute one observation per role. Direct observations
        // read field 0, 1 or 2. Partner observations use the XOR of
        // two controls and a previously bound role.
        type Plan41=(Vec<(u16,u16,u16)>,u64);
        fn plan41(id:usize,a:&[Rec],b:&[Rec])->&'static Plan41{
            use std::sync::OnceLock;
            static P:[OnceLock<Plan41>;5]=[const {OnceLock::new()};5];
            P[id].get_or_init(||{
                let mut seq=Vec::new();
                let mut known=[false;628];
                let mut add=|k:usize,q:u16,f:u16,seen:&mut [bool;628]|{
                    if !seen[q as usize]{seq.push((k as u16,q,f));seen[q as usize]=true;}
                };
                for (i,g) in a.iter().enumerate(){
                    if g.kind==13{add(i,g.c,2,&mut known);}
                    else{
                        add(i,g.a,0,&mut known);
                        if g.kind==8{add(i,g.b,1,&mut known);}
                    }
                }
                for last in [false,false,true]{
                    for (i,g) in a.iter().enumerate().filter(|(_,g)|g.kind==13){
                        if known[g.a as usize]{add(i,g.b,g.a+3,&mut known);}
                        else if known[g.b as usize]{add(i,g.a,g.b+3,&mut known);}
                        else if last{add(i,g.a,0,&mut known);add(i,g.b,1,&mut known);}
                    }
                }
                let count=|v:&[Rec]|v.iter().filter(|g|g.kind==13).count();
                let gain=count(a).checked_sub(count(b)).unwrap();
                assert!(gain>0 && b.len()<=a.len()+14*gain);
                assert!(b.iter().all(|&g|super::valid(g) && [g.a,g.b,g.c].iter().all(|&q|q==NONE || known[q as usize])));
                (seq,gain as u64)
            })
        }
        fn bind41(id:usize,src:&[Rec],unchanged:&[Rec],out:&mut Vec<Rec>)->Option<u64>{
            let (a,b)=word41(id).split_at(SIZE41[id]);
            let (seq,gain)=plan41(id,a,b);
            let mut map=[NONE;628];
            let mut used=[false;628];
            for &(i,role,f) in seq{
                let h=src[i as usize];
                let q=match f {0=>h.a,1=>h.b,2=>h.c,_=>h.a^h.b^map[(f-3) as usize]};
                if q>=628 || used[q as usize]{return None;}
                used[q as usize]=true;map[role as usize]=q;
            }
            let rename=|g:&Rec| {
                let f=|q:u16|map[q as usize];
                match g.kind {6=>x(f(g.a)),8=>c(f(g.a),f(g.b)),_=>t(f(g.a),f(g.b),f(g.c))}
            };
            if !a.iter().map(rename).eq(src[..a.len()].iter().copied()){return None;}
            out.extend_from_slice(unchanged);
            out.extend(b.iter().map(rename));
            Some(*gain)
        }
        #[inline(never)]
        pub(super) fn run41(buf:&mut Vec<Rec>,pending:&mut Vec<Rec>,last:bool)->(u64,i64){
            if !last && pending.len()+buf.len()<13 {pending.append(buf);return (0,0);}
            if !pending.is_empty() {
                pending.append(buf);
                std::mem::swap(pending,buf);
            }
            let before=buf.len();
            let (mut i,mut from,mut saved)=(0,0,0u64);
            let mut out=Vec::new();
            // Every small word and offsets 5..9 of each long word
            // are five consecutive CCX. A miss at the fifth record
            // rules out five successive anchors. Check exact headers
            // only where the target repeats two records later.
            let mut candidates:Vec<(usize,u8)>=Vec::new();
            let mut j=0;
            while j+5<=before {
                if buf[j+4].kind!=13 {j+=5;continue;}
                let w=&buf[j..];
                if w[1].c==w[3].c && w[1]==w[3] {
                    if w[2]==w[4] {candidates.push((j,12));}
                    if w[0]==w[2] {candidates.push((j,16));}
                }
                if j>=5 && j+6<before && w[0].c==w[2].c &&
                    buf[j-4].kind==6 && buf[j-3].kind==6 && w[0]==w[2] && w[1]==w[5] && w[0]==w[6] {
                    candidates.push((j-5,3));
                }
                j+=1;
            }
            candidates.sort_unstable();
            let limit=if last {before} else {before.saturating_sub(11)};
            'scan:for (start,mut mask) in candidates {
                if start<i || start>=limit {continue;}
                i=start;
                let w=&buf[i..];
                while mask!=0 {
                    let id=mask.trailing_zeros() as usize;
                    mask&=mask-1;
                    if w.len()<SIZE41[id]{if !last {pending.extend_from_slice(&buf[i..]);break 'scan;} continue;}
                    if let Some(gain)=bind41(id,w,&buf[from..i],&mut out) {
                        saved+=gain;
                        i+=SIZE41[id];from=i;continue 'scan;
                    }
                }

            }
            if pending.is_empty() {i=i.max(limit);pending.extend_from_slice(&buf[i..]);}
            if from==0 {buf.truncate(i);}else{out.extend_from_slice(&buf[from..i]);*buf=out;}
            (saved,buf.len() as i64-i as i64)
        }

        // R42. Role numbers in these templates are local variables.
        // A match must reproduce every unconditional record under one
        // injective assignment. No offsets or wire IDs from the input
        // corpus participate in the acceptance check.
        const SIZE42:[usize;44]=[331,179,83,68,70,467,249,6,5,90,112,60,57,4,55,60,10,9,10,6,3,4,3,4,5,3,4,5,5,129,106,99,77,83,52,85,105,125,78,86,85,51,65,79];
        fn word42(id:usize)->&'static [Rec]{
            use std::sync::OnceLock;
            static WORDS:[OnceLock<Vec<Rec>>;44]=[const {OnceLock::new()};44];
            WORDS[id].get_or_init(||{
                let mut w:Vec<Rec>=Vec::new();
                match id {
            0 => { // ladder, 331 -> 111 records
                w.extend([x(0)]);
                for i in 0..110{w.extend([t(2*i,1+2*i,2+2*i),x(3+2*i)]);}
                for i in 0..110{w.extend([t(218-2*i,219-2*i,220-2*i)]);}
                w.extend([x(0)]);
                for i in 0..110{w.extend([x(3+2*i)]);}
            }
            1 => { // mirror, 179 -> 209 records
                w.extend([t(0,1,2)]);
                for i in 0..30{w.extend([t(1,3+2*i,4+2*i)]);}
                for i in 0..20{w.extend([c(63+2*i,64+2*i)]);}
                w.extend([c(2,0)]);
                for i in 0..30{w.extend([c(4+2*i,3+2*i)]);}
                w.extend([t(103,104,1),t(105,106,104),t(103,104,1),c(103,1),c(1,103),c(107,1),c(2,0)]);
                w.extend([t(0,107,2),c(2,0)]);
                for i in 0..29{w.extend([c(4+2*i,3+2*i),t(3+2*i,107,4+2*i),c(4+2*i,3+2*i)]);}
                w.extend([c(0,60),c(1,107),t(0,107,2)]);
                for i in 0..29{w.extend([c(1,107),c(1,107),t(3+2*i,107,4+2*i)]);}
                w.extend([c(1,107)]);
                w.extend_from_within(30..89);
                w.extend([c(2,0)]);
                for i in 0..29{w.extend([c(4+2*i,3+2*i),c(4+2*i,3+2*i)]);}
                w.extend([c(0,60)]);
            }
            2 => { // right, 83 -> 87 records
                w.extend([t(0,1,2)]);
                for i in 0..4{w.extend([t(1,3+2*i,4+2*i)]);}
                for i in 0..46{w.extend([c(11+2*i,12+2*i)]);}
                w.extend([c(2,0)]);
                for i in 0..4{w.extend([c(4+2*i,3+2*i)]);}
                w.extend([t(103,104,1),t(105,106,104),t(103,104,1),c(103,1),c(1,103),c(107,1),c(99,100)]);
                w.extend([t(100,107,99),c(99,100),c(101,102),t(102,107,101),c(101,102),c(2,0),t(0,107,2)]);
                w.extend([c(2,0)]);
                for i in 0..3{w.extend([c(4+2*i,3+2*i),t(3+2*i,107,4+2*i),c(4+2*i,3+2*i)]);}
                w.extend([c(9,100),c(7,102),c(5,0),c(1,107),t(0,107,2)]);
                for i in 0..3{w.extend([c(1,107),c(1,107),t(3+2*i,107,4+2*i)]);}
                w.extend([c(1,107)]);
                w.extend_from_within(4..69);
                w.extend([c(2,0)]);
                for i in 0..3{w.extend([c(4+2*i,3+2*i),c(4+2*i,3+2*i)]);}
                w.extend([c(9,100),c(7,102),c(5,0)]);
            }
            3 => { // left, 68 -> 71 records
                w.extend([t(0,1,2),t(1,3,4),t(1,5,6)]);
                for i in 0..48{w.extend([c(7+2*i,8+2*i)]);}
                w.extend([c(2,0),c(4,3),c(6,5),t(103,104,1),t(105,106,104),t(103,104,1),c(103,1)]);
                w.extend([c(1,103),c(107,1),c(2,0),t(0,107,2),c(2,0),c(4,3),t(3,107,4)]);
                w.extend([c(4,3),c(5,0),t(105,106,108),c(1,107),t(0,107,2),c(1,107),c(1,107)]);
                w.extend([t(3,107,4),c(1,107)]);
                w.extend_from_within(2..55);
                w.extend([c(108,104),t(105,106,108),c(108,104)]);
                w.extend_from_within(56..61);
                w.extend([c(2,0),c(4,3),c(4,3),c(5,0)]);
            }
            4 => { // echo, 70 -> 64 records
                w.extend([t(0,1,2),t(3,4,1),t(0,1,2)]);
                for i in 0..64{w.extend([c(5+2*i,6+2*i)]);}
                w.extend_from_within(0..67);
            }
            5 => { // hinge, 467 -> 463 records
                w.extend([t(0,1,2),c(2,1),x(0),t(2,3,1),c(0,2),c(1,3),c(2,0)]);
                w.extend([t(4,5,6),c(7,5),c(8,4)]);
                for i in 0..107{w.extend([c(8+i,7+i)]);}
                for i in 0..107{w.extend([t(115-i,116+i,114-i)]);}
                w.extend([x(4),t(4,8,7),t(5,223,224),t(7,224,225),t(5,223,224),t(226,227,223)]);
                w.extend_from_within(226..230);
                w.extend([t(4,8,7)]);
                for j in (10..224).rev(){w.push(w[j]);}
                w.extend([t(7,223,225),t(226,227,223),t(7,223,225),c(7,5),c(8,4),c(225,223),t(226,227,225)]);
                w.extend([c(225,223),x(4),t(4,5,6),x(225)]);
                for j in (0..7).rev(){w.push(w[j]);}
                w.extend([c(2,1),x(0)]);
                w.extend_from_within(4..463);
                w.extend([x(0),c(2,1)]);
            }
            6 => { // hinge, 249 -> 245 records
                w.extend([t(0,1,2),c(2,1),x(0),t(2,3,1),c(0,2),c(1,3),c(2,0)]);
                w.extend([t(4,5,6),t(6,7,8),t(8,9,10),t(6,7,8),t(4,5,6),t(11,12,5)]);
                for j in (7..12).rev(){w.push(w[j]);}
                w.extend([t(13,14,9),t(15,16,14),t(17,18,15),t(19,20,17),t(21,22,19),t(23,24,22)]);
                for i in 0..7{w.extend([t(25+2*i,26+2*i,23+2*i)]);}
                for i in 0..6{w.extend([t(39+2*i,40+2*i,38+2*i)]);}
                w.extend([t(51,52,49)]);
                for i in 0..3{w.extend([t(53+6*i,54+6*i,51+6*i),t(55+6*i,56+6*i,53+6*i),t(57+6*i,58+6*i,56+6*i)]);}
                for i in 0..5{w.extend([t(71+2*i,72+2*i,70+2*i)]);}
                w.extend([t(81,82,79),t(83,84,81),t(85,86,84),t(87,88,86),t(89,90,88),t(91,92,89)]);
                for i in 0..8{w.extend([t(93+2*i,94+2*i,92+2*i)]);}
                w.extend([t(109,110,107),t(111,112,110),t(113,114,111),t(115,116,113)]);
                for i in 0..24{w.extend([t(117+2*i,118+2*i,116+2*i)]);}
                for i in 0..11{w.extend([t(165+2*i,166+2*i,163+2*i)]);}
                for i in 0..11{w.extend([t(187+2*i,188+2*i,186+2*i)]);}
                for i in 0..9{w.extend([t(209+2*i,210+2*i,207+2*i)]);}
                for i in 0..8{w.extend([c(223-2*i,221-2*i)]);}
                w.extend([c(207,206)]);
                for i in 0..10{w.extend([c(206-2*i,204-2*i)]);}
                w.extend([c(186,183)]);
                for i in 0..10{w.extend([c(183-2*i,181-2*i)]);}
                w.extend([c(163,162)]);
                for i in 0..23{w.extend([c(162-2*i,160-2*i)]);}
                w.extend([c(116,113),c(113,111),c(111,110),c(110,107),c(107,106)]);
                for i in 0..7{w.extend([c(106-2*i,104-2*i)]);}
                w.extend([c(92,89),c(89,88),c(88,86),c(86,84),c(84,81),c(81,79),c(79,78)]);
                for i in 0..5{w.extend([c(78-2*i,76-2*i)]);}
                w.extend([c(68,65),c(65,63),c(63,62),c(62,59),c(59,57),c(57,56),c(56,53)]);
                w.extend([c(53,51),c(51,49),c(49,48)]);
                for i in 0..5{w.extend([c(48-2*i,46-2*i)]);}
                w.extend([c(38,35)]);
                for i in 0..6{w.extend([c(35-2*i,33-2*i)]);}
                w.extend([c(23,22),c(22,19),c(19,17),c(17,15),c(15,14),c(14,9),t(4,6,8)]);
                w.extend([t(8,9,10),t(4,6,8),t(11,12,6),t(4,6,8),t(8,9,10),t(4,6,8),c(10,6)]);
                w.extend([t(11,12,10),c(10,6),x(10)]);
                for j in (0..7).rev(){w.push(w[j]);}
                w.extend([c(2,1),x(0)]);
                w.extend_from_within(4..245);
                w.extend([x(0),c(2,1)]);
            }
            7 => { // mask, 6 -> 4 records
                let lib=[
                t(0,1,2),x(2),x(3),x(4),x(5),
                ];
                let codes:&[u16]=&[
                0,1,2,3,4,0,1,2,3,4,
                ];
                w.extend(codes.iter().map(|&i|lib[i as usize]));
            }
            8 => { // mask, 5 -> 3 records
                let lib=[
                t(0,1,2),x(2),x(3),x(4),
                ];
                let codes:&[u16]=&[
                0,1,2,3,0,1,2,3,
                ];
                w.extend(codes.iter().map(|&i|lib[i as usize]));
            }
            9 => { // walk, 90 -> 92 records
                w.extend([t(0,1,2)]);
                for i in 0..44{w.extend([c(2,3+i)]);}
                for i in 0..20{w.extend([c(47,48+2*i),t(47,49+2*i,48+2*i)]);}
                w.extend([x(88),x(89),c(0,1),c(0,89),t(0,1,89),c(89,2),t(0,1,89)]);
                w.extend([c(89,2),c(0,89)]);
                w.extend_from_within(1..89);
            }
            10 => { // walk, 112 -> 113 records
                w.extend([t(0,1,2)]);
                for i in 0..110{w.extend([c(2,3+i)]);}
                w.extend([t(0,1,113),c(2,113),t(0,1,2),c(2,113)]);
                w.extend_from_within(1..111);
            }
            11 => { // walk, 60 -> 62 records
                w.extend([t(0,1,2)]);
                for i in 0..54{w.extend([c(2,3+i)]);}
                w.extend([x(57),x(58),c(0,1),c(0,57),t(0,1,57),c(2,57),t(0,1,2)]);
                w.extend([c(2,57),c(0,57)]);
                w.extend_from_within(1..59);
            }
            12 => { // walk, 57 -> 58 records
                w.extend([t(0,1,2)]);
                for i in 0..54{w.extend([c(2,3+i)]);}
                w.extend([x(57),t(0,1,58),c(58,2),t(0,1,58),c(58,2)]);
                w.extend_from_within(1..56);
            }
            13 => { // walk, 4 -> 6 records
                w.extend([t(0,1,2),x(0),t(1,3,4),t(0,4,2),x(0),t(1,3,4),c(1,2)]);
                w.extend([c(4,1),t(0,1,2),c(4,1)]);
            }
            14 => { // walk, 55 -> 56 records
                w.extend([t(0,1,2)]);
                for i in 0..53{w.extend([c(3,4+i)]);}
                w.extend([t(0,1,3)]);
                w.extend_from_within(1..54);
                w.extend([c(2,3),t(0,1,2),c(2,3)]);
            }
            15 => { // walk, 60 -> 62 records
                w.extend([t(0,1,2),c(0,2),c(0,1),x(2),x(3)]);
                for i in 0..54{w.extend([c(4,5+i)]);}
                w.extend([t(0,1,4)]);
                w.extend_from_within(1..59);
                w.extend([c(0,2),c(4,2),t(0,1,4),c(4,2)]);
            }
            16 => { // walk, 10 -> 12 records
                w.extend([t(0,1,2),c(0,2),c(0,1),x(2),x(3),t(4,5,6),c(4,6)]);
                w.extend([t(4,7,8),c(4,8),t(0,1,4)]);
                w.extend_from_within(1..9);
                w.extend([c(0,2),c(4,2),t(0,1,4),c(4,2)]);
            }
            17 => { // walk, 9 -> 11 records
                w.extend([t(0,1,2),c(1,2),c(1,0),x(2),t(3,4,5),c(3,5),t(3,6,7)]);
                w.extend([c(3,7),t(0,1,3)]);
                w.extend_from_within(1..8);
                w.extend([c(1,2),c(2,3),t(0,1,2),c(2,3)]);
            }
            18 => { // walk, 10 -> 23 records
                w.extend([t(0,1,2)]);
                for i in 0..8{w.extend([c(2,3+i)]);}
                w.extend_from_within(0..9);
                w.extend([c(10,9),c(10,8),c(10,6),c(10,7),c(10,5),c(10,4),c(10,3)]);
                w.extend([t(0,1,10)]);
                for j in (18..25).rev(){w.push(w[j]);}
            }
            19 => { // walk, 6 -> 8 records
                w.extend([t(0,1,2),x(1),x(3),t(0,4,5),t(3,5,6),t(1,6,2)]);
                w.extend_from_within(1..5);
                w.extend([c(0,2),c(0,6),t(1,6,2),c(0,6)]);
            }
            20 => { // walk, 3 -> 5 records
                w.extend([t(0,1,2),c(0,1),t(1,3,2),c(0,1),c(0,2),c(3,0),t(0,1,2)]);
                w.extend([c(3,0)]);
            }
            21 => { // walk, 4 -> 6 records
                w.extend([t(0,1,2),c(0,1),t(0,3,4),t(1,4,2),c(0,1),t(0,3,4),c(0,2)]);
                w.extend([c(4,0),t(0,1,2),c(4,0)]);
            }
            22 => { // walk, 3 -> 2 records
                w.extend([t(0,1,2),c(3,0),t(0,1,2),c(3,0),t(1,3,2)]);
            }
            23 => { // walk, 4 -> 6 records
                w.extend([t(0,1,2),t(3,4,0),c(3,1),t(1,3,2),c(0,3),t(1,3,2),c(0,3)]);
                w.extend([c(3,2),t(3,4,0),c(3,1)]);
            }
            24 => { // walk, 5 -> 6 records
                w.extend([t(0,1,2),t(3,4,0),t(5,6,3),x(4),t(1,5,2),c(5,0),t(0,1,2)]);
                w.extend([c(5,0),t(3,4,0),t(5,6,3),x(4)]);
            }
            25 => { // walk, 3 -> 5 records
                w.extend([t(0,1,2),c(3,1),t(1,3,2),c(0,3),t(1,3,2),c(0,3),c(3,2)]);
                w.extend([c(3,1)]);
            }
            26 => { // walk, 4 -> 6 records
                w.extend([t(0,1,2),x(1),t(0,3,4),t(1,4,2),x(1),t(0,3,4),c(0,2)]);
                w.extend([c(4,0),t(0,1,2),c(4,0)]);
            }
            27 => { // walk, 5 -> 4 records
                w.extend([t(0,1,2),c(3,4),x(4),c(4,0),t(0,1,2),c(3,4),x(4)]);
                w.extend([c(4,0),t(1,4,2)]);
            }
            28 => { // scan, 5 -> 6 records
                w.extend([t(0,1,2),c(3,1),x(3),c(4,1),t(0,1,2),c(3,4),t(0,4,2)]);
                w.extend([c(3,4),c(3,1),x(3),c(4,1)]);
            }
            29 => { // scan, 129 -> 128 records
                w.extend([t(0,1,2),c(3,1),x(3)]);
                for i in 0..13{w.extend([c(4+2*i,5+2*i),c(6+2*i,4+2*i),t(4+2*i,5+2*i,6+2*i)]);}
                w.extend([c(30,31),t(30,31,32)]);
                for i in 0..13{w.extend([t(28-2*i,29-2*i,30-2*i),c(30-2*i,28-2*i),c(30-2*i,29-2*i)]);}
                w.extend([c(22,8),c(20,12),c(20,24),c(10,6),c(16,18),c(18,10),c(6,20)]);
                w.extend([c(22,14),c(18,22),c(24,16),c(6,14),c(14,20),c(20,10),c(33,20)]);
                w.extend([c(33,16),c(0,8),c(0,6),c(0,24),c(0,14),c(3,10),c(3,8)]);
                w.extend([c(3,6),c(34,10),c(34,20),c(34,16),c(35,12),c(35,18),c(35,22)]);
                w.extend([c(1,12),c(1,14),c(1,18),c(1,16),t(0,33,18),c(24,14),t(1,33,24)]);
                w.extend([c(24,14),c(10,8),c(10,24),t(3,33,10),c(10,8),c(10,24),c(20,22)]);
                w.extend([t(33,34,20),c(20,22),c(3,1)]);
                w.extend_from_within(0..128);
                w.extend([c(0,2)]);
            }
            30 => { // scan, 106 -> 116 records
                w.extend([t(0,1,2),c(2,1),c(2,0),c(3,4),c(5,2)]);
                for i in 0..6{w.extend([c(5,6+i)]);}
                for i in 0..4{w.extend([c(4,7+i)]);}
                w.extend([t(4,12,5),c(13,4),c(4,8),c(4,10),c(13,4),x(13),c(3,4)]);
                w.extend([c(4,7),c(4,9),c(13,4),c(14,15),c(14,16),c(12,17),c(12,11)]);
                w.extend([c(13,4),t(3,13,4),t(18,19,4),c(16,15),c(17,11),c(9,11),c(11,8)]);
                w.extend([c(20,6),c(20,8),c(20,16),c(20,2),c(21,17),c(21,6),c(21,16)]);
                w.extend([c(19,6),c(19,2),c(18,17),c(18,15),c(18,9),c(18,11),c(18,8)]);
                w.extend([c(18,7),c(22,15),c(22,9),c(22,11),c(22,6),c(22,7),c(11,6)]);
                w.extend([c(11,7),t(4,20,11),c(11,6),c(11,7),c(17,16),t(19,20,17),c(17,16)]);
                w.extend([c(9,10),t(18,20,9),c(9,10),c(20,4),t(4,21,5),c(20,4),c(5,8)]);
                w.extend([c(5,10),c(5,7),c(15,11),c(15,10),t(5,20,15),c(15,11),c(15,10)]);
                w.extend([c(20,18),t(18,21,5),c(20,18),c(5,15),c(5,8),c(5,10),c(5,7)]);
                w.extend([c(17,6),c(17,10),c(17,7),t(5,20,17),c(17,6),c(17,10),c(17,7)]);
                w.extend([t(19,21,5),c(5,15),c(5,9),c(21,5),c(17,9),t(5,20,17),c(17,9)]);
                for j in (32..36).rev(){w.push(w[j]);}
                w.extend([c(1,0),c(2,1),t(0,1,2),c(19,20),c(5,20),c(0,20),c(1,20)]);
                w.extend([c(1,0),t(0,20,2)]);
                for j in (106..111).rev(){w.push(w[j]);}
                w.extend([c(0,2)]);
                w.extend_from_within(1..105);
            }
            31 => { // scan, 99 -> 97 records
                w.extend([t(0,1,2),c(3,1),x(1),c(4,5),c(6,4),c(4,7),x(1)]);
                for i in 0..6{w.extend([c(8+2*i,9+2*i),c(10+2*i,8+2*i),t(8+2*i,9+2*i,10+2*i)]);}
                w.extend([c(20,21),c(5,20),t(20,21,5),c(5,22),c(7,5),t(5,22,7),c(7,23)]);
                w.extend([c(4,7),t(7,23,4),c(4,24),c(6,4),t(4,24,6),c(6,25),c(26,6)]);
                w.extend([t(6,25,26),c(26,27),c(28,26),t(26,27,28),c(28,29),c(30,28),t(28,29,31)]);
                w.extend([c(30,28),c(30,29),t(26,27,28),c(28,26),c(28,27),t(6,25,26),c(26,6)]);
                w.extend([c(26,25),t(4,24,6),c(6,4),c(6,24),t(7,23,4),c(4,7),c(4,23)]);
                w.extend([t(5,22,7),c(7,5),c(7,22),t(20,21,5),c(5,20),c(5,21)]);
                for i in 0..6{w.extend([t(18-2*i,19-2*i,20-2*i),c(20-2*i,18-2*i),c(20-2*i,19-2*i)]);}
                w.extend([c(4,7),c(6,4),c(4,5),c(32,5),c(32,18),c(32,20),c(0,5)]);
                w.extend([c(0,7),c(0,20),c(1,10),c(1,16),c(33,4),t(0,32,4),c(1,3)]);
                w.extend([t(0,3,2)]);
                w.extend_from_within(1..98);
            }
            32 => { // scan, 77 -> 89 records
                w.extend([t(0,1,2),c(2,1),c(2,0),c(3,4),c(5,4),c(5,6),c(5,7)]);
                w.extend([c(5,2),c(8,9),c(8,4),c(10,9),c(10,4),c(10,6),c(10,11)]);
                w.extend([c(10,7),c(10,12),c(10,2),c(13,9),c(14,9),c(15,9),c(15,4)]);
                w.extend([c(16,4),c(16,6),c(16,7),c(16,2),c(17,4),c(18,9),c(18,4)]);
                w.extend([c(18,6),c(18,7),c(18,2),c(19,4),c(20,9),c(20,6),c(21,4)]);
                w.extend([c(21,22),c(23,6),c(23,24),t(5,23,3),t(10,21,5),t(10,23,8),t(16,20,10)]);
                w.extend([t(14,23,13),t(16,21,14),t(16,23,15),t(18,23,17),t(20,21,18),t(20,23,19),t(25,26,19)]);
                w.extend([t(26,27,18),t(18,25,17),t(27,28,14),t(26,28,10),t(10,25,8),t(10,27,5),t(5,25,3)]);
                w.extend([c(3,6),c(5,6),c(5,22),c(8,6),c(8,22),c(8,24),c(14,24)]);
                w.extend([c(28,22),c(28,11),c(17,22),c(17,24),c(19,11),c(26,24),c(26,7)]);
                w.extend([c(27,11),c(27,29),c(25,7),c(25,12),c(1,0),c(2,1),t(0,1,2)]);
                w.extend([c(18,16),c(0,16),c(10,16),c(5,16),c(1,16),c(1,0),t(0,16,2)]);
                for j in (77..83).rev(){w.push(w[j]);}
                w.extend([c(0,2)]);
                w.extend_from_within(1..76);
            }
            33 => { // scan, 83 -> 96 records
                w.extend([t(0,1,2),c(2,1),c(2,0),c(3,4),c(5,4),c(5,6),c(7,4)]);
                w.extend([c(7,6),c(7,8),c(9,8),c(10,6),c(10,11),c(12,6),c(12,8)]);
                w.extend([c(13,11),c(14,8),c(14,15),c(16,11),c(16,17),c(18,15),c(18,19)]);
                w.extend([t(5,18,3),t(16,20,5),t(18,20,7),t(10,14,20),t(10,16,9),t(18,21,12),t(14,16,21)]);
                w.extend([t(14,18,13),t(22,23,21),c(24,22),t(22,25,9),c(24,22),t(23,25,20),t(20,22,5)]);
                w.extend([t(22,24,26),t(23,24,13),t(21,24,12),t(9,24,27),t(20,24,7),t(5,24,3),c(12,26)]);
                w.extend([c(26,23),c(23,9),c(21,5),c(22,28),c(13,7),c(9,28),c(5,20)]);
                w.extend([c(13,21),c(21,23),c(20,3),c(28,20),c(7,28),c(7,3),c(24,8)]);
                w.extend([c(24,15),c(24,19),c(24,2),c(24,29),c(22,6),c(22,2),c(22,4)]);
                w.extend([c(26,6),c(23,30),c(23,4),c(13,2),c(21,29),c(12,29),c(25,17)]);
                w.extend([c(25,2),c(28,17),c(28,19),c(9,8),c(27,8),c(20,11),c(20,15)]);
                w.extend([c(5,17),c(3,6),c(3,8),c(1,0),c(2,1)]);
                w.extend_from_within(0..82);
                w.extend([c(24,2),c(22,2),c(25,2),c(13,2),c(0,2),c(1,2),c(22,24)]);
                w.extend([c(25,24),c(13,24),c(0,24),t(0,24,2),c(0,24),c(13,24),c(25,24)]);
                w.extend([c(22,24)]);
            }
            34 => { // scan, 52 -> 60 records
                w.extend([t(0,1,2),c(2,1),c(2,0),c(3,4),c(5,6),c(5,7),c(5,4)]);
                for i in 0..4{w.extend([c(5,8+i)]);}
                w.extend([c(5,2),c(12,6),c(12,9),c(13,7),c(13,10),c(14,4),c(14,11)]);
                w.extend([c(15,8),c(15,16),t(5,15,3),t(14,17,5),t(12,13,17),t(18,19,20),t(18,21,22)]);
                w.extend([t(19,21,23),t(18,23,24),c(24,7),c(24,4),c(24,11),c(22,7),c(22,4)]);
                w.extend([c(22,8),c(22,16),c(21,9),c(21,25),c(26,10),c(26,2),c(20,6)]);
                w.extend([c(20,7),c(20,4),c(19,7),c(19,4),c(19,8),c(19,16),c(18,4)]);
                w.extend([c(18,8),c(18,9),c(18,25),c(1,0),c(2,1),t(0,1,2),c(0,26)]);
                w.extend([c(5,26),c(1,26),c(1,0),t(0,26,2)]);
                for j in (52..56).rev(){w.push(w[j]);}
                w.extend([c(0,2)]);
                w.extend_from_within(1..51);
            }
            35 => { // scan, 85 -> 92 records
                w.extend([t(0,1,2),c(2,1),c(2,0),c(3,4),c(3,5),c(3,6),c(7,4)]);
                w.extend([c(7,5),c(7,8),c(7,9),c(10,11),c(10,12),c(13,14),c(13,2)]);
                w.extend([c(15,16),c(15,4),c(15,5),c(17,4),c(17,5),c(17,8),c(17,9)]);
                w.extend([c(18,5),c(18,8),c(18,11),c(18,12),t(18,19,3),t(10,17,19),t(10,18,7)]);
                w.extend([t(17,18,15),t(20,21,22),c(23,24),t(20,24,19),c(23,24),t(21,24,25),t(20,25,26)]);
                w.extend([t(21,23,27),c(20,22),t(22,23,28),c(20,22),t(23,24,7),c(20,19),t(19,23,3)]);
                w.extend([c(20,19),c(20,25),t(23,25,29),c(20,25),t(23,26,30),c(27,28),c(21,15)]);
                w.extend([c(22,25),c(28,15),c(25,29),c(23,24),c(20,7),c(15,19),c(3,19)]);
                w.extend([c(29,19),c(24,30),c(23,3),c(7,19),c(19,26),c(20,14),c(20,6)]);
                w.extend([c(15,14),c(21,9),c(27,6),c(28,16),c(24,11),c(7,4),c(7,12)]);
                w.extend([c(19,16),c(19,11),c(3,6),c(3,9),c(29,16),c(26,8),c(26,16)]);
                w.extend([c(26,4),c(26,5),c(30,8),c(30,14),c(30,2),c(1,0),c(2,1)]);
                w.extend_from_within(0..84);
                w.extend([c(13,2),c(0,2),c(30,2),c(1,2),c(0,13),c(30,13),t(0,13,2)]);
                w.extend([c(30,13),c(0,13)]);
            }
            36 => { // scan, 105 -> 112 records
                w.extend([t(0,1,2),c(2,1),c(2,0)]);
                for i in 0..4{w.extend([c(3,4+i)]);}
                w.extend([c(8,9),c(10,6),c(10,7),c(10,2),c(11,5),c(11,12),c(13,14)]);
                w.extend([c(15,6),c(16,5),c(17,6),c(18,5),c(19,20),c(19,4),c(17,19)]);
                w.extend([c(21,19),c(13,11),c(11,21),c(8,21),c(16,8),c(15,8),c(22,17)]);
                w.extend([c(23,11),c(23,15),t(3,15,16),c(23,15),c(23,13),c(18,13),t(3,13,21)]);
                w.extend([c(18,13),c(23,13),c(23,24),c(25,24),t(3,24,22),c(25,24),c(23,24)]);
                w.extend([t(3,10,11),t(23,25,18),t(10,13,25),c(3,13),t(13,23,15),c(3,13),t(10,23,24)]);
                w.extend([t(26,27,24),c(28,29),t(26,29,15),c(28,29),t(27,29,25),t(25,26,18),t(27,28,11)]);
                w.extend([c(26,24),t(24,28,22),c(26,24),t(28,29,21),t(15,28,16),t(25,28,17),t(18,28,19)]);
                w.extend([c(11,29),c(15,22),c(11,21),c(24,19),c(22,19),c(29,19),c(18,16)]);
                w.extend([c(27,8),c(28,27),c(16,8),c(19,8),c(28,5),c(28,4),c(28,20)]);
                w.extend([c(26,12),c(26,7),c(26,30),c(26,2),c(8,6),c(8,12),c(27,7)]);
                w.extend([c(27,14),c(22,7),c(29,30),c(21,4),c(21,9),c(21,20),c(15,4)]);
                w.extend([c(16,4),c(25,5),c(25,6),c(25,4),c(17,5),c(17,6),c(17,9)]);
                w.extend([c(17,20),c(17,7),c(18,5),c(19,5),c(1,0),c(2,1)]);
                w.extend_from_within(0..104);
                w.extend([c(26,2),c(10,2),c(0,2),c(1,2),c(10,26),c(0,26),t(0,26,2)]);
                w.extend([c(0,26),c(10,26)]);
            }
            37 => { // scan, 125 -> 135 records
                w.extend([t(0,1,2),c(2,1),c(2,0),c(3,4),c(3,5),c(3,6),c(7,8)]);
                w.extend([c(7,9),c(7,10),c(7,2),c(11,12),c(11,8),c(13,9),c(13,14)]);
                w.extend([c(15,9),c(16,10),c(17,5),c(17,18),c(17,6),c(19,5),c(20,5)]);
                w.extend([c(21,4),c(21,12),c(21,5),c(22,4),c(22,12),c(22,18),c(22,6)]);
                w.extend([c(22,9),c(23,4),c(24,4),c(24,11),c(20,11),c(3,13),c(13,11)]);
                w.extend([c(23,20),c(16,24),c(15,24),c(25,24),c(26,17),c(19,15),c(26,16)]);
                w.extend([t(3,23,24),t(3,21,22),t(3,19,20),t(3,16,17),c(7,25),t(3,25,15),c(7,25)]);
                w.extend([t(3,13,26),t(7,21,23),t(13,16,21),c(3,16),t(7,16,19),c(3,16),t(7,13,25)]);
                w.extend([t(27,28,25),c(29,30),t(27,30,19),c(29,30),t(28,30,21),t(21,27,23),c(23,28)]);
                w.extend([t(28,29,26),c(23,28),c(23,25),t(25,29,15),c(23,25),c(23,30),t(29,30,17)]);
                w.extend([c(23,30),c(27,19),c(23,19),t(19,29,20),c(23,19),c(27,19),c(23,21)]);
                w.extend([t(21,29,22),c(23,21),c(15,17),c(20,29),c(22,17),c(24,17),c(29,23)]);
                w.extend([c(27,26),c(11,19),c(28,19),c(30,23),c(17,19),c(27,17),c(28,30)]);
                w.extend([c(26,29),c(21,17),c(25,21),c(29,5),c(29,14),c(26,10),c(26,2)]);
                w.extend([c(26,8),c(25,10),c(25,12),c(15,18),c(30,18),c(30,12),c(17,6)]);
                w.extend([c(17,5),c(19,9),c(19,10),c(19,14),c(20,5),c(20,12),c(20,8)]);
                w.extend([c(21,4),c(21,9),c(21,8),c(22,12),c(23,5),c(23,4),c(23,10)]);
                w.extend([c(23,18),c(23,2),c(24,4),c(1,0),c(2,1)]);
                w.extend_from_within(0..124);
                w.extend([c(7,2),c(26,2),c(0,2),c(23,2),c(1,2),c(26,7),c(0,7)]);
                w.extend([c(23,7),t(0,7,2),c(23,7),c(0,7),c(26,7)]);
            }
            38 => { // scan, 78 -> 90 records
                w.extend([t(0,1,2),c(2,1),c(2,0)]);
                for i in 0..4{w.extend([c(3,4+i)]);}
                w.extend([c(3,2),c(8,9),c(8,10),c(8,6),c(8,7),c(8,2),c(11,9)]);
                w.extend([c(11,5),c(11,12),c(11,6),c(11,7),c(11,2),c(13,9),c(13,4)]);
                w.extend([c(13,5),c(13,7),c(14,9),c(14,10),c(14,4),c(14,5),c(15,10)]);
                w.extend([c(15,5),c(15,12),c(15,16),c(17,4),c(17,12),c(17,6),c(17,18)]);
                w.extend([t(8,17,3),t(13,15,8),t(13,17,11),t(15,17,14),t(19,20,14),t(19,21,11),t(20,21,8)]);
                w.extend([t(8,19,3),c(3,9),c(3,10),c(3,4),c(3,12),c(8,9),c(8,10)]);
                w.extend([c(8,4),c(8,5),c(8,12),c(8,6),c(11,10),c(11,4),c(11,5)]);
                w.extend([c(11,12),c(21,5),c(21,6),c(21,7),c(21,2)]);
                w.extend_from_within(23..27);
                w.extend([c(20,10),c(20,4),c(20,5),c(20,12),c(20,7),c(19,4),c(19,5)]);
                w.extend([c(19,12),c(19,6),c(19,16),c(1,0),c(2,1),t(0,1,2),c(11,21)]);
                w.extend([c(8,21),c(0,21),c(3,21),c(1,21),c(1,0),t(0,21,2)]);
                for j in (78..84).rev(){w.push(w[j]);}
                w.extend([c(0,2)]);
                w.extend_from_within(1..77);
            }
            39 => { // scan, 86 -> 93 records
                w.extend([t(0,1,2),c(2,1),c(2,0)]);
                for i in 0..4{w.extend([c(3,4+i)]);}
                w.extend([c(8,4),c(8,5),c(8,6),c(8,9),c(8,7),c(8,10),c(11,5)]);
                w.extend([c(11,6),c(11,9),c(11,7),c(12,9),c(12,10),c(12,13),c(12,2)]);
                w.extend([c(14,4),c(14,5),c(14,6),c(14,9),c(15,5),c(15,6),c(15,9)]);
                w.extend([c(15,7),c(15,13),c(16,6),c(16,9),c(16,7),c(16,10),c(16,17)]);
                w.extend([t(8,16,3),t(12,15,8),t(12,16,11),t(15,16,14),t(18,19,14),t(18,20,11),t(19,20,8)]);
                w.extend([t(8,18,3),c(3,4),c(3,5),c(3,6),c(3,9),c(3,7),c(3,10)]);
                w.extend([c(3,13)]);
                w.extend_from_within(9..13);
                w.extend([c(11,4)]);
                w.extend_from_within(13..17);
                w.extend([c(11,10),c(11,17),c(20,9),c(20,7),c(20,10),c(20,13),c(20,21)]);
                w.extend_from_within(21..25);
                w.extend([c(14,7),c(14,10),c(19,7),c(19,10),c(19,13),c(19,17),c(19,2)]);
                w.extend([c(18,5),c(18,6),c(18,9),c(18,10),c(18,13),c(18,21),c(1,0)]);
                w.extend([c(2,1)]);
                w.extend_from_within(0..85);
                w.extend([c(19,2),c(12,2),c(0,2),c(1,2),c(12,19),c(0,19),t(0,19,2)]);
                w.extend([c(0,19),c(12,19)]);
            }
            40 => { // scan, 85 -> 98 records
                w.extend([t(0,1,2),c(2,1),c(2,0)]);
                for i in 0..7{w.extend([c(3,4+i)]);}
                for i in 0..4{w.extend([c(11,6+i)]);}
                for i in 0..6{w.extend([c(12,4+i)]);}
                w.extend([c(12,13)]);
                for i in 0..4{w.extend([c(14,7+i)]);}
                w.extend([c(14,15)]);
                for i in 0..6{w.extend([c(16,4+i)]);}
                w.extend([c(17,8),c(17,9),c(17,10),c(17,13),c(17,2),c(18,5),c(18,6)]);
                w.extend([c(18,7),c(18,9),c(18,10),c(18,15),t(11,18,3),t(14,17,11),t(14,18,12)]);
                w.extend([t(17,18,16),t(19,20,16),t(19,21,12),t(20,21,11),t(11,19,3),c(3,5),c(3,7)]);
                w.extend([c(3,9),c(3,13),c(3,2),c(11,5),c(11,6),c(11,7)]);
                w.extend_from_within(14..20);
                w.extend([c(12,15),c(21,6),c(21,7),c(21,8),c(21,10),c(21,13),c(21,2)]);
                w.extend([c(16,7),c(16,8),c(20,4),c(20,8),c(20,9),c(20,15),c(19,5)]);
                w.extend([c(19,9),c(19,10),c(19,2),c(1,0),c(2,1)]);
                w.extend_from_within(0..84);
                w.extend([c(19,2),c(21,2),c(17,2),c(0,2),c(3,2),c(1,2),c(21,19)]);
                w.extend([c(17,19),c(0,19),c(3,19),t(0,19,2),c(3,19),c(0,19),c(17,19)]);
                w.extend([c(21,19)]);
            }
            41 => { // scan, 51 -> 59 records
                w.extend([t(0,1,2),c(2,1),c(2,0)]);
                for i in 0..6{w.extend([c(3,4+i)]);}
                w.extend([c(3,2),c(10,4),c(10,6),c(10,9),c(11,5),c(11,7),c(11,12)]);
                w.extend([c(13,14),c(13,8),c(13,15),t(13,16,3),t(10,11,16),t(17,18,19),t(17,20,21)]);
                w.extend([t(18,20,16),t(16,17,3),c(3,4),c(3,5),c(3,14),c(16,4),c(16,5)]);
                w.extend([c(16,14),c(21,5),c(21,14),c(20,6),c(20,9),c(20,2),c(19,4)]);
                w.extend([c(19,5),c(19,14),c(19,6),c(18,5),c(18,14),c(18,6),c(18,7)]);
                w.extend([c(17,14),c(17,6),c(17,7),c(17,8),c(1,0),c(2,1),t(0,1,2)]);
                w.extend([c(0,20),c(3,20),c(1,20),c(1,0),t(0,20,2)]);
                for j in (51..55).rev(){w.push(w[j]);}
                w.extend([c(0,2)]);
                w.extend_from_within(1..50);
            }
            42 => { // scan, 65 -> 69 records
                w.extend([t(0,1,2),c(2,1),c(2,0),c(3,4),c(3,5),c(3,6),c(7,4)]);
                w.extend([c(7,5),c(7,6),c(8,5),c(8,6),c(9,10),c(9,11),c(9,2)]);
                w.extend([c(12,4),c(12,5),c(12,6),c(12,10),c(13,5),c(13,6),c(13,10)]);
                w.extend([c(13,14),c(15,6),c(15,10),c(15,14),c(15,16),t(7,15,3),t(9,13,7)]);
                w.extend([t(9,15,8),t(13,15,12),t(17,18,12),t(17,19,8),t(18,19,7),t(7,17,3),c(3,6)]);
                w.extend([c(3,10),c(3,14),c(3,16),c(7,6),c(7,10),c(7,14),c(7,16)]);
                w.extend([c(8,6),c(8,10),c(8,14),c(8,16),c(19,10),c(19,14),c(19,16)]);
                w.extend([c(19,11),c(12,10),c(12,14),c(12,16),c(12,11),c(18,14),c(18,16)]);
                w.extend([c(18,11),c(18,20),c(17,16),c(17,11),c(17,20),c(17,21),c(1,0)]);
                w.extend([c(2,1)]);
                w.extend_from_within(0..64);
                w.extend([c(9,2),c(0,2),c(1,2),c(0,9),t(0,9,2),c(0,9)]);
            }
            43 => { // scan, 79 -> 92 records
                w.extend([t(0,1,2),c(2,1),c(2,0)]);
                for i in 0..4{w.extend([c(3,4+i)]);}
                for i in 0..4{w.extend([c(8,4+i)]);}
                for i in 0..4{w.extend([c(9,4+i)]);}
                w.extend([c(10,5),c(10,6),c(10,7),c(10,11),c(12,5),c(12,6),c(12,7)]);
                w.extend([c(12,11),c(13,6),c(13,7),c(13,11),c(13,14),c(15,7),c(15,11)]);
                w.extend([c(15,14),c(15,16),t(8,15,3),t(10,13,8),t(10,15,9),t(13,15,12),t(17,18,12)]);
                w.extend([t(17,19,9),t(18,19,8),t(8,17,3),c(3,6),c(3,7),c(3,11),c(3,14)]);
                w.extend([c(3,16),c(8,7),c(8,11),c(8,14),c(8,16),c(9,6),c(9,7)]);
                w.extend([c(9,11),c(9,14),c(9,16),c(19,11),c(19,14),c(19,16),c(19,2)]);
                w.extend([c(12,20),c(12,21),c(12,4),c(12,6),c(12,7),c(12,14),c(12,16)]);
                w.extend([c(12,2),c(18,21),c(18,4),c(18,5),c(18,16),c(18,2),c(17,20)]);
                w.extend([c(17,4),c(17,7),c(17,11),c(17,14),c(17,2),c(1,0),c(2,1)]);
                w.extend_from_within(0..78);
                w.extend([c(17,2),c(18,2),c(19,2),c(12,2),c(0,2),c(1,2),c(18,17)]);
                w.extend([c(19,17),c(12,17),c(0,17),t(0,17,2),c(0,17),c(12,17),c(19,17)]);
                w.extend([c(18,17)]);
            }
                    _=>unreachable!()
                }
                w
            })
        }
        // Precompute one observation per role. Direct observations
        // read field 0, 1 or 2. Partner observations use the XOR of
        // two controls and a previously bound role.
        type Plan42=(Vec<(u16,u16,u16)>,u64);
        fn plan42(id:usize,a:&[Rec],b:&[Rec])->&'static Plan42{
            use std::sync::OnceLock;
            static P:[OnceLock<Plan42>;44]=[const {OnceLock::new()};44];
            P[id].get_or_init(||{
                let mut seq=Vec::new();
                let mut known=[false;628];
                let mut add=|k:usize,q:u16,f:u16,seen:&mut [bool;628]|{
                    if !seen[q as usize]{seq.push((k as u16,q,f));seen[q as usize]=true;}
                };
                for (i,g) in a.iter().enumerate(){
                    if g.kind==13{add(i,g.c,2,&mut known);}
                    else{
                        add(i,g.a,0,&mut known);
                        if g.kind==8{add(i,g.b,1,&mut known);}
                    }
                }
                for last in [false,false,true]{
                    for (i,g) in a.iter().enumerate().filter(|(_,g)|g.kind==13){
                        if known[g.a as usize]{add(i,g.b,g.a+3,&mut known);}
                        else if known[g.b as usize]{add(i,g.a,g.b+3,&mut known);}
                        else if last{add(i,g.a,0,&mut known);add(i,g.b,1,&mut known);}
                    }
                }
                let count=|v:&[Rec]|v.iter().filter(|g|g.kind==13).count();
                let gain=count(a).checked_sub(count(b)).unwrap();
                assert!(gain>0 && b.len()<=a.len()+14*gain);
                assert!(b.iter().all(|&g|super::valid(g) && [g.a,g.b,g.c].iter().all(|&q|q==NONE || known[q as usize])));
                (seq,gain as u64)
            })
        }
        fn bind42(id:usize,src:&[Rec],unchanged:&[Rec],out:&mut Vec<Rec>)->Option<u64>{
            let (a,b)=word42(id).split_at(SIZE42[id]);
            let (seq,gain)=plan42(id,a,b);
            let mut map=[NONE;628];
            let mut used=[false;628];
            for &(i,role,f) in seq{
                let h=src[i as usize];
                let q=match f {0=>h.a,1=>h.b,2=>h.c,_=>h.a^h.b^map[(f-3) as usize]};
                if q>=628 || used[q as usize]{return None;}
                used[q as usize]=true;map[role as usize]=q;
            }
            let rename=|g:&Rec| {
                let f=|q:u16|map[q as usize];
                match g.kind {6=>x(f(g.a)),8=>c(f(g.a),f(g.b)),_=>t(f(g.a),f(g.b),f(g.c))}
            };
            if !a.iter().map(rename).eq(src[..a.len()].iter().copied()){return None;}
            out.extend_from_slice(unchanged);
            out.extend(b.iter().map(rename));
            Some(*gain)
        }
        #[inline(never)]
        pub(super) fn run42(buf:&mut Vec<Rec>,pending:&mut Vec<Rec>,last:bool)->(u64,i64){
            if !last && pending.len()+buf.len()<13 {pending.append(buf);return (0,0);}
            if !pending.is_empty() {
                pending.append(buf);
                std::mem::swap(pending,buf);
            }
            let before=buf.len();
            let (mut i,mut from,mut saved)=(0,0,0u64);
            let mut out=Vec::new();
            // Five low-bit kind codes, oldest in bits 0..1. Short
            // patterns permit all continuations. Collisions only cause
            // extra checks. The complete binding decides acceptance.
            const TABLE:[u64;1024]={
                const fn add(t:&mut [u64;1024],mut k:usize,step:usize,id:usize){
                    while k<1024 {t[k]|=1u64<<id;k+=step;}
                }
                let mut tab=[0u64;1024];
                add(&mut tab,614,1024,0);
                add(&mut tab,341,1024,1);
                add(&mut tab,341,1024,2);
                add(&mut tab,21,1024,3);
                add(&mut tab,21,1024,4);
                add(&mut tab,97,1024,5);
                add(&mut tab,97,1024,6);
                add(&mut tab,681,1024,7);
                add(&mut tab,425,1024,8);
                add(&mut tab,1,1024,9);
                add(&mut tab,1,1024,10);
                add(&mut tab,1,1024,11);
                add(&mut tab,1,1024,12);
                add(&mut tab,89,256,13);
                add(&mut tab,1,1024,14);
                add(&mut tab,641,1024,15);
                add(&mut tab,641,1024,16);
                add(&mut tab,385,1024,17);
                add(&mut tab,1,1024,18);
                add(&mut tab,361,1024,19);
                add(&mut tab,17,64,20);
                add(&mut tab,81,256,21);
                add(&mut tab,17,64,22);
                add(&mut tab,69,256,23);
                add(&mut tab,405,1024,24);
                add(&mut tab,17,64,25);
                add(&mut tab,89,256,26);
                add(&mut tab,289,1024,27);
                add(&mut tab,289,1024,28);
                add(&mut tab,33,1024,29);
                add(&mut tab,1,1024,30);
                add(&mut tab,33,1024,31);
                add(&mut tab,1,1024,32);
                add(&mut tab,1,1024,33);
                add(&mut tab,1,1024,34);
                add(&mut tab,1,1024,35);
                add(&mut tab,1,1024,36);
                add(&mut tab,1,1024,37);
                add(&mut tab,1,1024,38);
                add(&mut tab,1,1024,39);
                add(&mut tab,1,1024,40);
                add(&mut tab,1,1024,41);
                add(&mut tab,1,1024,42);
                add(&mut tab,1,1024,43);
                tab
            };
            let limit=if last {before}else{before.saturating_sub(4)};
            let mut hits=Vec::new();
            let mut sig=0usize;
            for (k,g) in buf.iter().take(4).enumerate(){sig|=((g.kind&3) as usize)<<(2*k);}
            // Scan a stream of five-record headers without rebinding any roles.
            for (j,w) in buf.windows(5).enumerate(){
                sig|=((w[4].kind&3) as usize)<<8;
                let mut bits=TABLE[sig];
                sig>>=2;
                let p=w[0];
                bits&=if p.c==w[2].c {u64::MAX}else{!0x2500000u64};
                bits&=if p.c==w[3].c {u64::MAX}else{!0x4a02000u64};
                if bits==0 {continue;}
                if bits==6 {
                    let q=w[2];
                    if (p.a!=q.a)&(p.a!=q.b)&(p.b!=q.a)&(p.b!=q.b){continue;}
                }
                if bits & (1<<9)!=0 {
                    if w[1].a!=w[2].a {continue;}
                    if w[3].a==w[1].a {bits&=0x45e60u64;}else{bits&=!0x45e60u64;}
                }
                hits.push((j,bits));
            }
            if last {
                for j in before.saturating_sub(4)..before.saturating_sub(2){
                    let mut key=0;
                    for (k,g) in buf[j..].iter().enumerate(){key|=((g.kind&3) as usize)<<(2*k);}
                    hits.push((j,TABLE[key]));
                }
            }
            'scan:for (j,mut bits) in hits {
                if j<i {continue;}
                i=j;
                let w=&buf[i..];
                let p=w[0];
                while bits!=0 {
                    let id=bits.trailing_zeros() as usize;
                    bits&=bits-1;
                    let n=SIZE42[id];
                    if w.len()<n {if !last {pending.extend_from_slice(w);break 'scan;} continue;}
                    let end=w[n-1];
                    if 0xfff784401f0u64 & (1u64<<id)!=0 && end!=p {continue;}
                    if 0xffffffc21f0u64 & (1u64<<id)!=0 && end.c!=p.c {continue;}
                    if 0xfff7847dff0u64 & (1u64<<id)!=0 && (end.a!=p.a || end.b!=p.b) {continue;}
                    if id==0 && end!=w[1] {continue;}
                    if id>=1 && id<=3 {
                        let q=w[2];
                        if (p.a!=q.a)&(p.a!=q.b)&(p.b!=q.a)&(p.b!=q.b){continue;}
                        if id==1 && w[31].kind!=8 || id==2 && w[5].kind!=8 {continue;}
                    }
                    if let Some(gain)=bind42(id,w,&buf[from..i],&mut out) {
                        saved+=gain;
                        i+=n;from=i;continue 'scan;
                    }
                }
            }
            if pending.is_empty() {i=i.max(limit);pending.extend_from_slice(&buf[i..]);}
            if from==0 {buf.truncate(i);}else{out.extend_from_slice(&buf[from..i]);*buf=out;}
            (saved,buf.len() as i64-i as i64)
        }

        // R43. Role numbers in these templates are local variables.
        // A match must reproduce every unconditional record under one
        // injective assignment. No offsets or wire IDs from the input
        // corpus participate in the acceptance check.
        const SIZE43:[usize;46]=[1532,1712,7,60,13,23,121,36,480,1033,372,34,13,399,398,233,383,366,56,370,7,7,449,57,56,656,10,7,34,34,7,10,10,39,39,10,17,153,44,44,5,10,17,63,81,11];
        fn word43(id:usize)->&'static [Rec]{
            use std::sync::OnceLock;
            static WORDS:[OnceLock<Vec<Rec>>;46]=[const {OnceLock::new()};46];
            WORDS[id].get_or_init(||{
                let mut w:Vec<Rec>=Vec::new();
                match id {
            0 => { // sign, 1532 -> 1620 records
                w.extend([c(0,1),c(2,0)]);
                for i in 0..13{w.extend([c(3+i,2+i)]);}
                w.extend([c(15,16),t(17,18,16),c(19,17),c(15,17),x(17),c(14,16),t(18,19,15)]);
                w.extend([t(15,17,16),c(15,17),t(18,19,15),c(20,19),c(19,17),c(14,17),c(15,19)]);
                w.extend([x(19),c(13,16),t(18,20,15),t(15,19,14),t(14,17,16),c(14,17),t(15,19,14)]);
                w.extend([c(15,19),t(18,20,15),c(21,20),c(20,19),c(14,19),c(20,17),c(13,17)]);
                w.extend([c(15,20),x(20),c(12,16),t(18,21,15),t(15,20,14),t(14,19,13),t(13,17,16)]);
                w.extend([c(13,17),t(14,19,13),c(14,19),t(15,20,14),c(15,20),t(18,21,15),c(22,21)]);
                w.extend([c(21,20),c(14,20),c(21,19),c(13,19),c(21,17),c(12,17),c(15,21)]);
                w.extend([x(21),c(11,16),t(18,22,15),t(15,21,14),t(14,20,13),t(13,19,12),t(12,17,16)]);
                w.extend([c(12,17)]);
                for i in 0..3{w.extend([t(13+i,19+i,12+i),c(13+i,19+i)]);}
                w.extend([t(18,22,15),c(23,22)]);
                for i in 0..3{w.extend([c(22,21-i),c(14-i,21-i)]);}
                w.extend([c(22,17),c(11,17),c(15,22),x(22),c(10,16),t(18,23,15)]);
                for i in 0..4{w.extend([t(15-i,22-i,14-i)]);}
                w.extend([t(11,17,16),c(11,17)]);
                for i in 0..4{w.extend([t(12+i,19+i,11+i),c(12+i,19+i)]);}
                w.extend([t(18,23,15),c(24,23)]);
                for i in 0..4{w.extend([c(23,22-i),c(14-i,22-i)]);}
                w.extend([c(23,17),c(10,17),c(15,23),x(23),c(9,16),t(18,24,15)]);
                for i in 0..5{w.extend([t(15-i,23-i,14-i)]);}
                w.extend([t(10,17,16),c(10,17)]);
                for i in 0..5{w.extend([t(11+i,19+i,10+i),c(11+i,19+i)]);}
                w.extend([t(18,24,15),c(25,24)]);
                for i in 0..5{w.extend([c(24,23-i),c(14-i,23-i)]);}
                w.extend([c(24,17),c(9,17),c(15,24),x(24),c(8,16),t(18,25,15)]);
                for i in 0..6{w.extend([t(15-i,24-i,14-i)]);}
                w.extend([t(9,17,16),c(9,17)]);
                for i in 0..6{w.extend([t(10+i,19+i,9+i),c(10+i,19+i)]);}
                w.extend([t(18,25,15),c(26,25)]);
                for i in 0..6{w.extend([c(25,24-i),c(14-i,24-i)]);}
                w.extend([c(25,17),c(8,17),c(15,25),x(25),c(7,16),t(18,26,15)]);
                for i in 0..7{w.extend([t(15-i,25-i,14-i)]);}
                w.extend([t(8,17,16),c(8,17)]);
                for i in 0..7{w.extend([t(9+i,19+i,8+i),c(9+i,19+i)]);}
                w.extend([t(18,26,15),c(27,26)]);
                for i in 0..7{w.extend([c(26,25-i),c(14-i,25-i)]);}
                w.extend([c(26,17),c(7,17),c(15,26),x(26),c(6,16),t(18,27,15)]);
                for i in 0..8{w.extend([t(15-i,26-i,14-i)]);}
                w.extend([t(7,17,16),c(7,17)]);
                for i in 0..8{w.extend([t(8+i,19+i,7+i),c(8+i,19+i)]);}
                w.extend([t(18,27,15),c(28,27)]);
                for i in 0..8{w.extend([c(27,26-i),c(14-i,26-i)]);}
                w.extend([c(27,17),c(6,17),c(15,27),x(27),c(5,16),t(18,28,15)]);
                for i in 0..9{w.extend([t(15-i,27-i,14-i)]);}
                w.extend([t(6,17,16),c(6,17)]);
                for i in 0..9{w.extend([t(7+i,19+i,6+i),c(7+i,19+i)]);}
                w.extend([t(18,28,15),c(29,28)]);
                for i in 0..9{w.extend([c(28,27-i),c(14-i,27-i)]);}
                w.extend([c(28,17),c(5,17),c(15,28),x(28),c(4,16),t(18,29,15)]);
                for i in 0..10{w.extend([t(15-i,28-i,14-i)]);}
                w.extend([t(5,17,16),c(5,17)]);
                for i in 0..10{w.extend([t(6+i,19+i,5+i),c(6+i,19+i)]);}
                w.extend([t(18,29,15),c(30,29)]);
                for i in 0..10{w.extend([c(29,28-i),c(14-i,28-i)]);}
                w.extend([c(29,17),c(4,17),c(15,29),x(29),c(3,16),t(18,30,15)]);
                for i in 0..11{w.extend([t(15-i,29-i,14-i)]);}
                w.extend([t(4,17,16),c(4,17)]);
                for i in 0..11{w.extend([t(5+i,19+i,4+i),c(5+i,19+i)]);}
                w.extend([t(18,30,15),c(31,30)]);
                for i in 0..11{w.extend([c(30,29-i),c(14-i,29-i)]);}
                w.extend([c(30,17),c(3,17),c(15,30),x(30),c(2,16),t(18,31,15)]);
                for i in 0..12{w.extend([t(15-i,30-i,14-i)]);}
                w.extend([t(3,17,16),c(3,17)]);
                for i in 0..12{w.extend([t(4+i,19+i,3+i),c(4+i,19+i)]);}
                w.extend([t(18,31,15),c(32,31)]);
                for i in 0..12{w.extend([c(31,30-i),c(14-i,30-i)]);}
                w.extend([c(31,17),c(2,17),c(15,31),x(31),c(0,16),t(18,32,15)]);
                for i in 0..13{w.extend([t(15-i,31-i,14-i)]);}
                w.extend([t(2,17,16),c(2,17)]);
                for i in 0..13{w.extend([t(3+i,19+i,2+i),c(3+i,19+i)]);}
                w.extend([t(18,32,15),c(33,32)]);
                for i in 0..13{w.extend([c(32,31-i),c(14-i,31-i)]);}
                w.extend([c(32,17),c(0,17),c(15,32),x(32),c(1,16),t(18,33,15)]);
                for i in 0..13{w.extend([t(15-i,32-i,14-i)]);}
                w.extend([t(2,19,0),t(0,17,16),c(0,17),t(2,19,0)]);
                for i in 0..13{w.extend([c(2+i,19+i),t(3+i,20+i,2+i)]);}
                w.extend([c(15,32),t(18,33,15)]);
                for j in (0..15).rev(){w.push(w[j]);}
                for i in 0..14{w.extend([c(15-i,32-i),c(33,32-i),x(32-i)]);}
                w.extend([c(0,17),c(33,17),x(17),c(18,33),t(34,35,36),t(36,37,38),t(33,38,39)]);
                w.extend([t(32,39,40),t(31,40,41),x(30),t(30,41,42)]);
                for i in 0..4{w.extend([t(29-i,42+i,43+i),x(28-i)]);}
                for i in 0..7{w.extend([t(25-i,46+i,47+i)]);}
                w.extend([t(17,53,54),t(16,54,55),t(55,56,57)]);
                for j in (738..747).rev(){w.push(w[j]);}
                for i in 0..8{w.extend([t(26+i,45-i,46-i)]);}
                w.extend([t(36,37,38)]);
                w.extend_from_within(723..728);
                for j in (738..762).rev(){w.push(w[j]);}
                for j in (767..776).rev(){w.push(w[j]);}
                w.extend([x(30)]);
                for i in 0..4{w.extend([x(28-i)]);}
                for j in (0..723).rev(){w.push(w[j]);}
                for i in 0..14{w.extend([c(18,15-i)]);}
                w.extend([c(18,0),c(18,1)]);
                for i in 0..15{w.extend([c(18,33-i)]);}
                w.extend([c(18,17),c(18,16)]);
                for j in (1516..1532).rev(){w.push(w[j]);}
                for j in (1511..1515).rev(){w.push(w[j]);}
                w.extend([t(15,17,16),c(15,17)]);
                for j in (1501..1507).rev(){w.push(w[j]);}
                for j in (1495..1500).rev(){w.push(w[j]);}
                for j in (1486..1494).rev(){w.push(w[j]);}
                for j in (1477..1485).rev(){w.push(w[j]);}
                for j in (1466..1476).rev(){w.push(w[j]);}
                for j in (1454..1465).rev(){w.push(w[j]);}
                for j in (1441..1453).rev(){w.push(w[j]);}
                for j in (1426..1440).rev(){w.push(w[j]);}
                for j in (1411..1425).rev(){w.push(w[j]);}
                for j in (1393..1410).rev(){w.push(w[j]);}
                for j in (1376..1392).rev(){w.push(w[j]);}
                for j in (1355..1375).rev(){w.push(w[j]);}
                for j in (1336..1354).rev(){w.push(w[j]);}
                for j in (1312..1335).rev(){w.push(w[j]);}
                for j in (1291..1311).rev(){w.push(w[j]);}
                for j in (1264..1290).rev(){w.push(w[j]);}
                for j in (1241..1263).rev(){w.push(w[j]);}
                for j in (1211..1240).rev(){w.push(w[j]);}
                for j in (1186..1210).rev(){w.push(w[j]);}
                for j in (1153..1185).rev(){w.push(w[j]);}
                for j in (1126..1152).rev(){w.push(w[j]);}
                for j in (1090..1125).rev(){w.push(w[j]);}
                for j in (1061..1089).rev(){w.push(w[j]);}
                for j in (1022..1060).rev(){w.push(w[j]);}
                for j in (991..1021).rev(){w.push(w[j]);}
                w.extend([x(14),c(13,14),c(15,14),c(31,14),c(30,14),c(12,13),c(31,13)]);
                w.extend([c(29,13)]);
                for j in (949..988).rev(){w.push(w[j]);}
                for j in (916..948).rev(){w.push(w[j]);}
                w.extend([c(15,14),c(14,13),c(12,11),c(13,11)]);
                for i in 0..3{w.extend([c(28-i,11-i),c(11-i,10-i),c(28-i,10-i)]);}
                w.extend([c(25,8),x(7)]);
                for i in 0..6{w.extend([c(8-i,7-i),c(25-i,7-i),c(24-i,7-i)]);}
                w.extend([c(2,0),c(19,0),c(17,0)]);
                for j in (877..901).rev(){w.push(w[j]);}
                w.extend([c(13,30),c(14,13),c(14,31),c(15,14),c(15,32)]);
                for j in (810..870).rev(){w.push(w[j]);}
                for j in (1532..1548).rev(){w.push(w[j]);}
                w.extend_from_within(723..809);
                for j in (1532..2299).rev(){w.push(w[j]);}
            }
            1 => { // sign, 1712 -> 1806 records
                w.extend([c(0,1),c(2,0)]);
                for i in 0..14{w.extend([c(3+i,2+i)]);}
                w.extend([c(16,17),t(18,19,17),c(20,18),c(16,18),x(18),c(15,17),t(19,20,16)]);
                w.extend([t(16,18,17),c(16,18),t(19,20,16),c(21,20),c(20,18),c(15,18),c(16,20)]);
                w.extend([x(20),c(14,17),t(19,21,16),t(16,20,15),t(15,18,17),c(15,18),t(16,20,15)]);
                w.extend([c(16,20),t(19,21,16),c(22,21),c(21,20),c(15,20),c(21,18),c(14,18)]);
                w.extend([c(16,21),x(21),c(13,17),t(19,22,16),t(16,21,15),t(15,20,14),t(14,18,17)]);
                w.extend([c(14,18),t(15,20,14),c(15,20),t(16,21,15),c(16,21),t(19,22,16),c(23,22)]);
                w.extend([c(22,21),c(15,21),c(22,20),c(14,20),c(22,18),c(13,18),c(16,22)]);
                w.extend([x(22),c(12,17),t(19,23,16),t(16,22,15),t(15,21,14),t(14,20,13),t(13,18,17)]);
                w.extend([c(13,18)]);
                for i in 0..3{w.extend([t(14+i,20+i,13+i),c(14+i,20+i)]);}
                w.extend([t(19,23,16),c(24,23)]);
                for i in 0..3{w.extend([c(23,22-i),c(15-i,22-i)]);}
                w.extend([c(23,18),c(12,18),c(16,23),x(23),c(11,17),t(19,24,16)]);
                for i in 0..4{w.extend([t(16-i,23-i,15-i)]);}
                w.extend([t(12,18,17),c(12,18)]);
                for i in 0..4{w.extend([t(13+i,20+i,12+i),c(13+i,20+i)]);}
                w.extend([t(19,24,16),c(25,24)]);
                for i in 0..4{w.extend([c(24,23-i),c(15-i,23-i)]);}
                w.extend([c(24,18),c(11,18),c(16,24),x(24),c(10,17),t(19,25,16)]);
                for i in 0..5{w.extend([t(16-i,24-i,15-i)]);}
                w.extend([t(11,18,17),c(11,18)]);
                for i in 0..5{w.extend([t(12+i,20+i,11+i),c(12+i,20+i)]);}
                w.extend([t(19,25,16),c(26,25)]);
                for i in 0..5{w.extend([c(25,24-i),c(15-i,24-i)]);}
                w.extend([c(25,18),c(10,18),c(16,25),x(25),c(9,17),t(19,26,16)]);
                for i in 0..6{w.extend([t(16-i,25-i,15-i)]);}
                w.extend([t(10,18,17),c(10,18)]);
                for i in 0..6{w.extend([t(11+i,20+i,10+i),c(11+i,20+i)]);}
                w.extend([t(19,26,16),c(27,26)]);
                for i in 0..6{w.extend([c(26,25-i),c(15-i,25-i)]);}
                w.extend([c(26,18),c(9,18),c(16,26),x(26),c(8,17),t(19,27,16)]);
                for i in 0..7{w.extend([t(16-i,26-i,15-i)]);}
                w.extend([t(9,18,17),c(9,18)]);
                for i in 0..7{w.extend([t(10+i,20+i,9+i),c(10+i,20+i)]);}
                w.extend([t(19,27,16),c(28,27)]);
                for i in 0..7{w.extend([c(27,26-i),c(15-i,26-i)]);}
                w.extend([c(27,18),c(8,18),c(16,27),x(27),c(7,17),t(19,28,16)]);
                for i in 0..8{w.extend([t(16-i,27-i,15-i)]);}
                w.extend([t(8,18,17),c(8,18)]);
                for i in 0..8{w.extend([t(9+i,20+i,8+i),c(9+i,20+i)]);}
                w.extend([t(19,28,16),c(29,28)]);
                for i in 0..8{w.extend([c(28,27-i),c(15-i,27-i)]);}
                w.extend([c(28,18),c(7,18),c(16,28),x(28),c(6,17),t(19,29,16)]);
                for i in 0..9{w.extend([t(16-i,28-i,15-i)]);}
                w.extend([t(7,18,17),c(7,18)]);
                for i in 0..9{w.extend([t(8+i,20+i,7+i),c(8+i,20+i)]);}
                w.extend([t(19,29,16),c(30,29)]);
                for i in 0..9{w.extend([c(29,28-i),c(15-i,28-i)]);}
                w.extend([c(29,18),c(6,18),c(16,29),x(29),c(5,17),t(19,30,16)]);
                for i in 0..10{w.extend([t(16-i,29-i,15-i)]);}
                w.extend([t(6,18,17),c(6,18)]);
                for i in 0..10{w.extend([t(7+i,20+i,6+i),c(7+i,20+i)]);}
                w.extend([t(19,30,16),c(31,30)]);
                for i in 0..10{w.extend([c(30,29-i),c(15-i,29-i)]);}
                w.extend([c(30,18),c(5,18),c(16,30),x(30),c(4,17),t(19,31,16)]);
                for i in 0..11{w.extend([t(16-i,30-i,15-i)]);}
                w.extend([t(5,18,17),c(5,18)]);
                for i in 0..11{w.extend([t(6+i,20+i,5+i),c(6+i,20+i)]);}
                w.extend([t(19,31,16),c(32,31)]);
                for i in 0..11{w.extend([c(31,30-i),c(15-i,30-i)]);}
                w.extend([c(31,18),c(4,18),c(16,31),x(31),c(3,17),t(19,32,16)]);
                for i in 0..12{w.extend([t(16-i,31-i,15-i)]);}
                w.extend([t(4,18,17),c(4,18)]);
                for i in 0..12{w.extend([t(5+i,20+i,4+i),c(5+i,20+i)]);}
                w.extend([t(19,32,16),c(33,32)]);
                for i in 0..12{w.extend([c(32,31-i),c(15-i,31-i)]);}
                w.extend([c(32,18),c(3,18),c(16,32),x(32),c(2,17),t(19,33,16)]);
                for i in 0..13{w.extend([t(16-i,32-i,15-i)]);}
                w.extend([t(3,18,17),c(3,18)]);
                for i in 0..13{w.extend([t(4+i,20+i,3+i),c(4+i,20+i)]);}
                w.extend([t(19,33,16),c(34,33)]);
                for i in 0..13{w.extend([c(33,32-i),c(15-i,32-i)]);}
                w.extend([c(33,18),c(2,18),c(16,33),x(33),c(0,17),t(19,34,16)]);
                for i in 0..14{w.extend([t(16-i,33-i,15-i)]);}
                w.extend([t(2,18,17),c(2,18)]);
                for i in 0..14{w.extend([t(3+i,20+i,2+i),c(3+i,20+i)]);}
                w.extend([t(19,34,16),c(35,34)]);
                for i in 0..14{w.extend([c(34,33-i),c(15-i,33-i)]);}
                w.extend([c(34,18),c(0,18),c(16,34),x(34),c(1,17),t(19,35,16)]);
                for i in 0..14{w.extend([t(16-i,34-i,15-i)]);}
                w.extend([t(2,20,0),t(0,18,17),c(0,18),t(2,20,0)]);
                for i in 0..14{w.extend([c(2+i,20+i),t(3+i,21+i,2+i)]);}
                w.extend([c(16,34),t(19,35,16)]);
                for j in (0..16).rev(){w.push(w[j]);}
                for i in 0..15{w.extend([c(16-i,34-i),c(35,34-i),x(34-i)]);}
                w.extend([c(0,18),c(35,18),x(18),c(19,35),t(36,37,38),t(38,39,40),t(35,40,41)]);
                w.extend([t(34,41,42),t(33,42,43),x(32),t(32,43,44)]);
                for i in 0..4{w.extend([t(31-i,44+i,45+i),x(30-i)]);}
                for i in 0..8{w.extend([t(27-i,48+i,49+i)]);}
                w.extend([t(18,56,57),t(17,57,58),t(58,59,60)]);
                for j in (826..836).rev(){w.push(w[j]);}
                for i in 0..8{w.extend([t(28+i,47-i,48-i)]);}
                w.extend([t(38,39,40)]);
                w.extend_from_within(811..816);
                for j in (826..852).rev(){w.push(w[j]);}
                for j in (857..866).rev(){w.push(w[j]);}
                w.extend([x(32)]);
                for i in 0..4{w.extend([x(30-i)]);}
                for j in (0..811).rev(){w.push(w[j]);}
                for i in 0..15{w.extend([c(19,16-i)]);}
                w.extend([c(19,0),c(19,1)]);
                for i in 0..16{w.extend([c(19,35-i)]);}
                w.extend([c(19,18),c(19,17)]);
                for j in (1695..1712).rev(){w.push(w[j]);}
                for j in (1690..1694).rev(){w.push(w[j]);}
                w.extend([t(16,18,17),c(16,18)]);
                for j in (1680..1686).rev(){w.push(w[j]);}
                for j in (1674..1679).rev(){w.push(w[j]);}
                for j in (1665..1673).rev(){w.push(w[j]);}
                for j in (1656..1664).rev(){w.push(w[j]);}
                for j in (1645..1655).rev(){w.push(w[j]);}
                for j in (1633..1644).rev(){w.push(w[j]);}
                for j in (1620..1632).rev(){w.push(w[j]);}
                for j in (1605..1619).rev(){w.push(w[j]);}
                for j in (1590..1604).rev(){w.push(w[j]);}
                for j in (1572..1589).rev(){w.push(w[j]);}
                for j in (1555..1571).rev(){w.push(w[j]);}
                for j in (1534..1554).rev(){w.push(w[j]);}
                for j in (1515..1533).rev(){w.push(w[j]);}
                for j in (1491..1514).rev(){w.push(w[j]);}
                for j in (1470..1490).rev(){w.push(w[j]);}
                for j in (1443..1469).rev(){w.push(w[j]);}
                for j in (1420..1442).rev(){w.push(w[j]);}
                for j in (1390..1419).rev(){w.push(w[j]);}
                for j in (1365..1389).rev(){w.push(w[j]);}
                for j in (1332..1364).rev(){w.push(w[j]);}
                for j in (1305..1331).rev(){w.push(w[j]);}
                for j in (1269..1304).rev(){w.push(w[j]);}
                for j in (1240..1268).rev(){w.push(w[j]);}
                for j in (1201..1239).rev(){w.push(w[j]);}
                for j in (1170..1200).rev(){w.push(w[j]);}
                for j in (1128..1169).rev(){w.push(w[j]);}
                for j in (1095..1127).rev(){w.push(w[j]);}
                w.extend([x(15),c(14,15),c(16,15),c(33,15),c(32,15),c(13,14),c(33,14)]);
                w.extend([c(31,14)]);
                for j in (1050..1092).rev(){w.push(w[j]);}
                for j in (1015..1049).rev(){w.push(w[j]);}
                w.extend([c(16,15),c(15,14),c(13,12),c(14,12)]);
                for i in 0..3{w.extend([c(30-i,12-i),c(12-i,11-i),c(30-i,11-i)]);}
                w.extend([c(27,9),x(8)]);
                for i in 0..7{w.extend([c(9-i,8-i),c(27-i,8-i),c(26-i,8-i)]);}
                w.extend([c(2,0),c(20,0),c(18,0)]);
                for j in (973..999).rev(){w.push(w[j]);}
                w.extend([c(14,32),c(15,14),c(15,33),c(16,15),c(16,34)]);
                for j in (902..966).rev(){w.push(w[j]);}
                for j in (1712..1729).rev(){w.push(w[j]);}
                w.extend_from_within(811..901);
                for j in (1712..2570).rev(){w.push(w[j]);}
            }
            2 => { // mixed, 7 -> 8 records
                w.extend([t(0,1,2),c(1,2),x(2),t(0,2,1),c(2,1),x(3),t(0,1,3)]);
                w.extend_from_within(1..6);
                w.extend([c(2,3),t(0,1,2),c(2,3)]);
            }
            3 => { // mixed, 60 -> 61 records
                w.extend([t(0,1,2)]);
                for i in 0..50{w.extend([c(3+2*i,4+2*i)]);}
                w.extend([c(2,0),t(103,104,1),t(105,106,104),t(103,104,1),c(103,1),c(1,103),c(107,1)]);
                w.extend([c(0,2),t(2,107,0),c(1,107),t(0,107,2),c(1,107)]);
                w.extend_from_within(1..59);
            }
            4 => { // mixed, 13 -> 14 records
                w.extend([t(0,1,2),t(2,3,4),x(3),c(3,5),t(5,6,3),c(3,5),c(5,7)]);
                w.extend([t(7,8,5),c(5,7),c(3,9),t(8,9,3),c(3,9),t(0,1,10),c(10,2)]);
                w.extend([t(0,1,10),c(10,2)]);
                w.extend_from_within(1..12);
            }
            5 => { // mixed, 23 -> 24 records
                w.extend([t(0,1,2),t(2,3,4),c(3,4),c(4,3),c(5,4),c(6,7),t(5,7,6)]);
                w.extend([c(6,7),c(8,9),t(5,9,8)]);
                for i in 0..4{w.extend([c(8+2*i,9+2*i),c(10+2*i,11+2*i)]);}
                w.extend([c(16,17),c(18,7),c(17,9),c(15,11),t(0,1,19),c(19,2),t(0,1,19)]);
                w.extend([c(19,2)]);
                w.extend_from_within(1..22);
            }
            6 => { // mixed, 121 -> 122 records
                w.extend([t(0,1,2),t(2,3,4),c(3,4),c(4,3),c(5,4)]);
                for i in 0..30{w.extend([c(6+2*i,7+2*i),c(6+2*i,7+2*i)]);}
                for i in 0..16{w.extend([c(7+2*i,64-2*i),t(64-2*i,66,7+2*i),c(7+2*i,64-2*i)]);}
                for i in 0..7{w.extend([c(35-2*i,7+2*i)]);}
                w.extend([t(0,1,67),c(67,2),t(0,1,67),c(67,2)]);
                w.extend_from_within(1..120);
            }
            7 => { // mixed, 36 -> 37 records
                w.extend([t(0,1,2),t(2,3,4),c(3,4),c(4,3)]);
                for i in 0..31{w.extend([c(5+2*i,6+2*i)]);}
                w.extend([t(0,1,67),c(67,2),t(0,1,67),c(67,2)]);
                w.extend_from_within(1..35);
            }
            8 => { // mixed, 480 -> 478 records
                w.extend([t(0,1,2),c(2,0),t(3,4,5),t(6,7,4),t(8,9,7),t(10,11,9),t(12,13,10)]);
                w.extend([t(14,15,12),t(16,17,15),t(18,19,16),t(20,21,19),t(22,23,21),t(24,25,23),t(26,27,24)]);
                w.extend([t(28,29,26),t(30,31,28),t(32,33,31),t(34,35,32),c(32,31),c(31,28),c(28,26)]);
                w.extend([c(26,24),c(24,23),c(23,21),c(21,19),c(19,16),c(16,15),c(15,12)]);
                w.extend([c(12,10),c(10,9),c(9,7),c(7,4),c(4,5)]);
                for i in 0..109{w.extend([c(36+2*i,37+2*i)]);}
                w.extend([t(252,254,255)]);
                for i in 0..108{w.extend([c(250-2*i,252-2*i)]);}
                w.extend([x(256),t(256,257,36),x(37),x(36)]);
                for i in 0..108{w.extend([t(36+2*i,37+2*i,38+2*i),x(39+2*i)]);}
                w.extend([t(251,252,255),t(253,254,251),t(251,252,255),c(2,1),x(255),x(5),c(2,1)]);
                w.extend([c(2,0)]);
                w.extend_from_within(0..479);
            }
            9 => { // mixed, 1033 -> 1031 records
                w.extend([t(0,1,2),c(2,0),t(3,4,5),t(6,7,4),t(8,9,7),t(10,11,9),t(12,13,10)]);
                w.extend([t(14,15,12),t(16,17,15),t(18,19,16),t(20,21,19),t(22,23,21),t(24,25,23),t(26,27,24)]);
                w.extend([t(28,29,26),t(30,31,28),t(32,33,31),t(34,35,32),c(32,31),c(31,28),c(28,26)]);
                w.extend([c(26,24),c(24,23),c(23,21),c(21,19),c(19,16),c(16,15),c(15,12)]);
                w.extend([c(12,10),c(10,9),c(9,7),c(7,4),c(4,5),t(36,37,38),t(39,40,36)]);
                w.extend([t(36,37,38),t(36,41,37)]);
                for i in 0..108{w.extend([t(42+2*i,43+2*i,41+2*i)]);}
                for i in 0..107{w.extend([c(255-2*i,253-2*i)]);}
                w.extend([c(41,37),t(37,40,38),c(37,39),c(41,36)]);
                for i in 0..107{w.extend([c(43+2*i,42+2*i)]);}
                w.extend([c(40,38),c(257,255)]);
                for i in 0..107{w.extend([c(254-2*i,253-2*i)]);}
                w.extend([c(36,37),c(39,40),c(36,39),c(42,36)]);
                for i in 0..106{w.extend([c(44+2*i,42+2*i)]);}
                w.extend([c(257,254),x(256),t(256,258,257),x(257),t(255,257,254)]);
                for i in 0..106{w.extend([t(253-2*i,254-2*i,252-2*i)]);}
                w.extend([t(41,42,36),t(36,37,39),x(40),t(39,40,259)]);
                for j in (586..695).rev(){w.push(w[j]);}
                w.extend([t(256,258,257)]);
                for j in (474..583).rev(){w.push(w[j]);}
                w.extend_from_within(364..474);
                w.extend([c(2,1),x(38),c(39,259),x(5),c(2,1),c(2,0)]);
                w.extend_from_within(0..1032);
            }
            10 => { // mixed, 372 -> 370 records
                w.extend([t(0,1,2),c(2,0),t(3,4,5),t(6,7,4),t(8,9,7),t(10,11,9),t(12,13,10)]);
                w.extend([t(14,15,12),t(16,17,15),t(18,19,16),t(20,21,19),t(22,23,21),t(24,25,23),t(26,27,24)]);
                w.extend([t(28,29,26),t(30,31,28),t(32,33,31),t(34,35,32),c(32,31),c(31,28),c(28,26)]);
                w.extend([c(26,24),c(24,23),c(23,21),c(21,19),c(19,16),c(16,15),c(15,12)]);
                w.extend([c(12,10),c(10,9),c(9,7),c(7,4),c(4,5)]);
                for i in 0..109{w.extend([c(36+2*i,37+2*i)]);}
                w.extend([t(252,254,255)]);
                for i in 0..108{w.extend([c(250-2*i,252-2*i)]);}
                w.extend([x(256),x(257),t(256,257,36),x(36)]);
                for i in 0..108{w.extend([t(36+2*i,37+2*i,38+2*i)]);}
                w.extend([t(251,252,255),t(253,254,251),t(251,252,255),c(2,1),x(255),x(5),c(2,1)]);
                w.extend([c(2,0)]);
                w.extend_from_within(0..371);
            }
            11 => { // mixed, 34 -> 37 records
                w.extend([t(0,1,2)]);
                for i in 0..31{w.extend([c(2,3+i)]);}
                w.extend([c(34,35),t(0,1,34),c(2,35),c(2,34),t(0,1,2),c(2,34),c(2,35)]);
                w.extend_from_within(1..33);
            }
            12 => { // mixed, 13 -> 14 records
                w.extend([t(0,1,2),x(2),t(3,4,5),x(6),c(7,8),t(8,9,7),c(7,8)]);
                w.extend([x(9),t(6,7,8),c(9,7),c(8,6),c(7,9),t(0,1,5)]);
                w.extend_from_within(1..12);
                w.extend([c(2,5),t(0,1,2),c(2,5)]);
            }
            13 => { // mixed, 399 -> 400 records
                w.extend([t(0,1,2)]);
                for i in 0..21{w.extend([c(3+2*i,4+2*i)]);}
                for i in 0..17{w.extend([x(4+2*i)]);}
                w.extend([x(40)]);
                for i in 0..106{w.extend([x(45+i)]);}
                w.extend([x(44)]);
                for i in 0..10{w.extend([c(3+4*i,5+4*i)]);}
                for i in 0..53{w.extend([c(151+2*i,152+2*i)]);}
                for i in 0..10{w.extend([t(4+4*i,6+4*i,3+4*i)]);}
                for i in 0..53{w.extend([t(45+2*i,46+2*i,151+2*i)]);}
                w.extend_from_within(147..210);
                for i in 0..9{w.extend([c(4,8+4*i)]);}
                for i in 0..53{w.extend([c(4,45+2*i)]);}
                w.extend([t(0,1,4)]);
                w.extend_from_within(1..398);
                w.extend([c(4,2),t(0,1,4),c(4,2)]);
            }
            14 => { // mixed, 398 -> 399 records
                w.extend([t(0,1,2)]);
                for i in 0..20{w.extend([c(3+2*i,4+2*i)]);}
                for i in 0..16{w.extend([x(4+2*i)]);}
                w.extend([x(38)]);
                for i in 0..107{w.extend([x(43+i)]);}
                w.extend([x(42)]);
                for i in 0..9{w.extend([c(3+4*i,5+4*i)]);}
                w.extend([c(39,150)]);
                for i in 0..53{w.extend([c(151+2*i,152+2*i)]);}
                for i in 0..9{w.extend([t(4+4*i,6+4*i,3+4*i)]);}
                w.extend([t(40,43,39)]);
                for i in 0..53{w.extend([t(44+2*i,45+2*i,151+2*i)]);}
                w.extend_from_within(146..209);
                for i in 0..10{w.extend([c(4,8+4*i)]);}
                for i in 0..52{w.extend([c(4,46+2*i)]);}
                w.extend([t(0,1,4)]);
                w.extend_from_within(1..397);
                w.extend([c(4,2),t(0,1,4),c(4,2)]);
            }
            15 => { // mixed, 233 -> 231 records
                w.extend([t(0,1,2),c(2,1),c(2,0),t(3,4,5),t(5,6,7),t(3,4,5),t(8,9,4)]);
                w.extend([t(3,4,5),t(5,6,7),t(3,4,5),t(10,11,6),t(12,13,11),t(14,15,12),t(16,17,15)]);
                w.extend([t(18,19,17),t(20,21,19),t(22,23,20)]);
                for i in 0..7{w.extend([t(24+2*i,25+2*i,23+2*i)]);}
                for i in 0..6{w.extend([t(38+2*i,39+2*i,36+2*i)]);}
                w.extend([t(50,51,49)]);
                for i in 0..3{w.extend([t(52+6*i,53+6*i,51+6*i),t(54+6*i,55+6*i,53+6*i),t(56+6*i,57+6*i,54+6*i)]);}
                for i in 0..5{w.extend([t(70+2*i,71+2*i,68+2*i)]);}
                w.extend([t(80,81,79),t(82,83,81),t(84,85,82),t(86,87,84),t(88,89,86),t(90,91,89)]);
                for i in 0..8{w.extend([t(92+2*i,93+2*i,90+2*i)]);}
                w.extend([t(108,109,107),t(110,111,108),t(112,113,111),t(114,115,113)]);
                for i in 0..24{w.extend([t(116+2*i,117+2*i,114+2*i)]);}
                for i in 0..11{w.extend([t(164+2*i,165+2*i,163+2*i)]);}
                for i in 0..11{w.extend([t(186+2*i,187+2*i,184+2*i)]);}
                for i in 0..9{w.extend([t(208+2*i,209+2*i,207+2*i)]);}
                for i in 0..8{w.extend([c(223-2*i,221-2*i)]);}
                w.extend([c(207,204)]);
                for i in 0..10{w.extend([c(204-2*i,202-2*i)]);}
                w.extend([c(184,183)]);
                for i in 0..10{w.extend([c(183-2*i,181-2*i)]);}
                w.extend([c(163,160)]);
                for i in 0..23{w.extend([c(160-2*i,158-2*i)]);}
                w.extend([c(114,113),c(113,111),c(111,108),c(108,107),c(107,104)]);
                for i in 0..7{w.extend([c(104-2*i,102-2*i)]);}
                w.extend([c(90,89),c(89,86),c(86,84),c(84,82),c(82,81),c(81,79),c(79,76)]);
                for i in 0..5{w.extend([c(76-2*i,74-2*i)]);}
                w.extend([c(66,65),c(65,63),c(63,60),c(60,59),c(59,57),c(57,54),c(54,53)]);
                w.extend([c(53,51),c(51,49),c(49,46)]);
                for i in 0..5{w.extend([c(46-2*i,44-2*i)]);}
                w.extend([c(36,35)]);
                for i in 0..6{w.extend([c(35-2*i,33-2*i)]);}
                w.extend([c(23,20),c(20,19),c(19,17),c(17,15),c(15,12),c(12,11),c(11,6)]);
                w.extend([t(4,6,7),t(8,9,4),t(4,6,7),c(8,7),c(2,0),x(7),c(2,1)]);
                w.extend_from_within(0..232);
            }
            16 => { // mixed, 383 -> 384 records
                w.extend([t(0,1,2),c(3,4),c(5,6),c(7,8),x(3)]);
                for i in 0..14{w.extend([x(9+i)]);}
                w.extend([x(6)]);
                for i in 0..110{w.extend([x(23+i)]);}
                w.extend([x(8),c(4,133)]);
                for i in 0..6{w.extend([c(134+2*i,135+2*i)]);}
                w.extend([c(146,5)]);
                for i in 0..55{w.extend([c(147+2*i,148+2*i)]);}
                w.extend([t(3,9,4)]);
                for i in 0..6{w.extend([t(10+2*i,11+2*i,134+2*i)]);}
                w.extend([t(6,22,146)]);
                for i in 0..55{w.extend([t(23+2*i,24+2*i,147+2*i)]);}
                w.extend_from_within(131..194);
                for i in 0..7{w.extend([c(3,10+2*i)]);}
                for i in 0..55{w.extend([c(3,23+2*i)]);}
                w.extend([t(0,1,3)]);
                w.extend_from_within(1..382);
                w.extend([c(3,2),t(0,1,3),c(3,2)]);
            }
            17 => { // mixed, 366 -> 367 records
                w.extend([t(0,1,2),c(3,4),c(5,6)]);
                for i in 0..110{w.extend([x(7+i)]);}
                w.extend([x(6)]);
                for i in 0..7{w.extend([c(117+2*i,118+2*i)]);}
                w.extend([c(131,3)]);
                for i in 0..55{w.extend([c(132+2*i,133+2*i)]);}
                for i in 0..7{w.extend([t(242+2*i,243+2*i,117+2*i)]);}
                w.extend([t(4,256,131)]);
                for i in 0..55{w.extend([t(7+2*i,8+2*i,132+2*i)]);}
                w.extend_from_within(114..177);
                w.extend([c(242,245),c(242,246),c(242,248),c(242,250),c(242,253),c(242,254),c(242,256)]);
                for i in 0..55{w.extend([c(242,7+2*i)]);}
                w.extend([t(0,1,242)]);
                w.extend_from_within(1..365);
                w.extend([c(242,2),t(0,1,242),c(242,2)]);
            }
            18 => { // mixed, 56 -> 57 records
                w.extend([t(0,1,2)]);
                for i in 0..54{w.extend([c(3,4+i)]);}
                w.extend([t(0,1,3)]);
                w.extend_from_within(1..55);
                w.extend([c(3,2),t(0,1,3),c(3,2)]);
            }
            19 => { // mixed, 370 -> 368 records
                w.extend([t(0,1,2),c(2,0),c(2,1),t(3,4,5),t(6,7,3),t(3,4,5),t(3,8,4)]);
                for i in 0..15{w.extend([t(9+2*i,10+2*i,8+2*i)]);}
                for i in 0..5{w.extend([t(39+2*i,40+2*i,37+2*i)]);}
                for i in 0..5{w.extend([t(49+2*i,50+2*i,48+2*i)]);}
                w.extend([t(59,60,57),t(61,62,60),t(63,64,62),t(65,66,64),t(67,68,65),t(69,70,68)]);
                for i in 0..4{w.extend([t(71+2*i,72+2*i,69+2*i)]);}
                w.extend([t(79,80,78),t(81,82,80),t(83,84,82),t(85,86,83),t(87,88,85),t(89,90,88),t(91,92,90)]);
                for i in 0..7{w.extend([t(93+2*i,94+2*i,91+2*i)]);}
                for i in 0..5{w.extend([t(107+2*i,108+2*i,106+2*i)]);}
                for i in 0..23{w.extend([t(117+2*i,118+2*i,115+2*i)]);}
                for i in 0..12{w.extend([t(163+2*i,164+2*i,162+2*i)]);}
                for i in 0..10{w.extend([t(187+2*i,188+2*i,185+2*i)]);}
                for i in 0..9{w.extend([t(207+2*i,208+2*i,206+2*i)]);}
                for i in 0..8{w.extend([c(222-2*i,220-2*i)]);}
                w.extend([c(206,203)]);
                for i in 0..9{w.extend([c(203-2*i,201-2*i)]);}
                w.extend([c(185,184)]);
                for i in 0..11{w.extend([c(184-2*i,182-2*i)]);}
                w.extend([c(162,159)]);
                for i in 0..22{w.extend([c(159-2*i,157-2*i)]);}
                w.extend([c(115,114)]);
                for i in 0..4{w.extend([c(114-2*i,112-2*i)]);}
                w.extend([c(106,103)]);
                for i in 0..6{w.extend([c(103-2*i,101-2*i)]);}
                w.extend([c(91,90),c(90,88),c(88,85),c(85,83),c(83,82),c(82,80),c(80,78)]);
                w.extend([c(78,75),c(75,73),c(73,71),c(71,69),c(69,68),c(68,65),c(65,64)]);
                w.extend([c(64,62),c(62,60),c(60,57),c(57,56)]);
                for i in 0..4{w.extend([c(56-2*i,54-2*i)]);}
                w.extend([c(48,45)]);
                for i in 0..4{w.extend([c(45-2*i,43-2*i)]);}
                w.extend([c(37,36)]);
                for i in 0..14{w.extend([c(36-2*i,34-2*i)]);}
                w.extend([c(8,4),t(4,7,5),c(4,6),c(8,3)]);
                for i in 0..14{w.extend([c(10+2*i,9+2*i)]);}
                for i in 0..5{w.extend([c(37+2*i,38+2*i)]);}
                for i in 0..5{w.extend([c(48+2*i,47+2*i)]);}
                w.extend([c(57,58),c(60,59),c(62,61),c(64,63),c(65,66),c(68,67)]);
                for i in 0..4{w.extend([c(69+2*i,70+2*i)]);}
                w.extend([c(78,77),c(80,79),c(82,81),c(83,84),c(85,86),c(88,87),c(90,89)]);
                for i in 0..7{w.extend([c(91+2*i,92+2*i)]);}
                for i in 0..5{w.extend([c(106+2*i,105+2*i)]);}
                for i in 0..23{w.extend([c(115+2*i,116+2*i)]);}
                for i in 0..12{w.extend([c(162+2*i,161+2*i)]);}
                for i in 0..10{w.extend([c(185+2*i,186+2*i)]);}
                for i in 0..9{w.extend([c(206+2*i,205+2*i)]);}
                w.extend([c(7,5),c(225,226),c(227,225)]);
                for i in 0..13{w.extend([c(228+i,227+i)]);}
                for i in 0..14{w.extend([t(241-i,242+i,240-i)]);}
                w.extend([t(227,256,225),t(225,257,226),c(2,1),x(226),x(5),c(2,0)]);
                w.extend_from_within(0..369);
            }
            20 => { // walk, 7 -> 12 records
                w.extend([t(0,1,2),c(3,0),c(4,0),x(0),c(5,2),t(1,3,4),t(0,4,2)]);
                w.extend_from_within(1..6);
                w.extend([c(0,2),c(1,2),c(0,4),c(1,0),t(0,4,2),c(1,0),c(0,4)]);
            }
            21 => { // walk, 7 -> 12 records
                w.extend([t(0,1,2),t(3,4,1),c(5,2),x(0),c(1,0),c(3,0),t(0,4,2)]);
                w.extend([c(0,1),c(4,0),t(0,1,2),c(4,0),c(0,1),c(4,2),c(0,2)]);
                w.extend_from_within(1..6);
            }
            22 => { // walk, 449 -> 450 records
                w.extend([t(0,1,2)]);
                for i in 0..109{w.extend([c(3+2*i,4+2*i)]);}
                w.extend([c(2,221),x(222),c(223,222),c(221,222)]);
                for i in 0..109{w.extend([c(221,4+2*i)]);}
                w.extend([c(221,224),t(225,226,221),c(221,224)]);
                w.extend_from_within(113..223);
                w.extend([t(0,221,2),t(2,220,219)]);
                for i in 0..108{w.extend([t(218-2*i,219-2*i,217-2*i)]);}
                w.extend([t(3,222,223),c(224,221),t(0,224,221)]);
                w.extend_from_within(1..448);
                w.extend([c(224,1),t(0,1,221),c(224,1)]);
            }
            23 => { // walk, 57 -> 58 records
                w.extend([t(0,1,2),x(3)]);
                for i in 0..54{w.extend([c(4,5+i)]);}
                w.extend([t(0,1,4)]);
                w.extend_from_within(1..56);
                w.extend([c(2,4),t(0,1,2),c(2,4)]);
            }
            24 => { // walk, 56 -> 59 records
                w.extend([t(0,1,2),c(2,3)]);
                for i in 0..53{w.extend([c(4,5+i)]);}
                w.extend([t(0,1,4)]);
                w.extend_from_within(1..55);
                w.extend([c(2,4),c(2,3),t(0,1,2),c(2,3),c(2,4)]);
            }
            25 => { // walk, 656 -> 667 records
                w.extend([t(0,1,2)]);
                for i in 0..6{w.extend([c(2,3+i)]);}
                w.extend([c(1,9),t(1,10,11),c(4,9),c(4,12),c(4,6),c(4,13),c(11,4)]);
                w.extend([c(4,2),t(0,11,4),c(4,2)]);
                w.extend_from_within(9..13);
                w.extend([c(11,7),c(11,14),t(11,15,16),c(6,7),c(6,17),c(16,6),c(6,4)]);
                w.extend([c(6,12),c(6,8),t(0,16,6),c(6,4),c(6,12),c(6,7),c(6,8)]);
                w.extend([c(6,17),c(16,9),c(16,5),c(16,18),c(16,14),t(16,19,20),c(3,2)]);
                w.extend([c(3,12),c(3,18),c(3,14),c(3,21),c(20,3),c(3,5),c(3,7)]);
                w.extend([c(3,8),t(0,20,3),c(3,2),c(3,12),c(3,5),c(3,18),c(3,7)]);
                w.extend([c(3,14),c(3,8),c(3,21),c(20,22),t(20,23,24),c(4,13),c(4,7)]);
                w.extend([c(4,14),c(24,4),c(4,12),c(4,22),t(0,24,4),c(4,12),c(4,13)]);
                w.extend([c(4,7),c(4,14),c(4,22),c(24,2),c(24,18),c(24,8),c(24,17)]);
                w.extend([c(24,21),t(24,25,26),c(26,3),c(26,2),c(26,9),c(26,5),c(26,8)]);
                w.extend([c(26,17),c(26,27),c(26,28),t(0,26,29),c(29,3),c(29,2),c(29,4)]);
                w.extend([c(29,9),c(29,12),c(29,18),c(29,8),c(29,22),c(29,21),c(29,27)]);
                w.extend([c(29,28),t(0,26,29),t(24,25,26),c(23,25),t(20,25,24),c(23,25),c(3,5)]);
                w.extend([c(3,18),c(3,17),c(3,21),c(24,3),c(3,2),c(3,8),t(0,24,3)]);
                w.extend([c(3,2),c(3,5),c(3,18),c(3,8),c(3,17),c(3,21),c(24,9)]);
                w.extend([c(24,22),t(20,25,24),c(19,23),t(16,23,20),c(19,23),c(20,4),c(20,9)]);
                w.extend([c(20,12),c(20,18),c(20,7),c(20,8),c(20,17),t(20,25,24),c(9,12)]);
                w.extend([c(9,27),c(9,28),c(24,9),c(9,13),c(9,14),c(9,22),c(9,17)]);
                w.extend([t(0,24,9),c(9,12)]);
                w.extend_from_within(136..140);
                w.extend([c(9,27),c(9,28),c(24,3),c(24,2),c(24,6),c(24,18),c(24,7)]);
                w.extend([c(24,21),c(25,0),t(0,20,24),c(25,0),c(24,3),c(24,2),c(24,4)]);
                w.extend([c(24,12),c(24,5),c(24,6),c(24,18),c(24,7),c(24,14),c(24,8)]);
                w.extend([c(24,22),c(24,21),t(0,20,24),c(23,25),t(16,25,20),c(23,25),c(2,6)]);
                w.extend([c(2,7),c(2,22),c(2,17),c(20,2),c(2,3),c(2,12),c(2,13)]);
                w.extend([t(0,20,2),c(2,3),c(2,12),c(2,6),c(2,13),c(2,7),c(2,22)]);
                w.extend([c(2,17),c(20,9),c(20,5),c(20,18),c(20,14),c(20,8),t(16,25,20)]);
                w.extend([c(15,19),t(11,19,16),c(15,19),c(12,13),c(12,7),c(12,17),c(12,21)]);
                w.extend([c(16,12),t(0,16,12)]);
                w.extend_from_within(198..202);
                w.extend([c(16,9),c(16,8),c(16,22),t(16,23,20),c(20,4),c(20,12),c(20,5)]);
                w.extend([c(20,6),c(20,18),c(20,8),c(20,22),c(20,21),t(20,25,24),c(4,7)]);
                w.extend([c(4,14),c(4,8),c(24,4),c(4,5),t(0,24,4),c(4,5),c(4,7)]);
                w.extend([c(4,14),c(4,8),c(24,12),c(24,22),c(24,17)]);
                w.extend_from_within(153..160);
                w.extend([c(24,9)]);
                w.extend_from_within(160..164);
                w.extend([c(24,13),c(24,14),c(24,17)]);
                w.extend_from_within(169..173);
                w.extend([c(20,5),c(20,13),c(20,14),c(20,8),c(20,21),c(24,3),c(24,4)]);
                w.extend([c(24,9),c(24,18),c(24,13),c(24,7),c(24,22),c(24,21),c(21,22)]);
                w.extend([c(21,7),c(21,18),c(21,13),c(21,9),c(21,4),c(21,3),t(0,20,21)]);
                for j in (266..273).rev(){w.push(w[j]);}
                w.extend([t(16,25,20),c(19,23),t(11,23,16),c(19,23),c(16,12),c(16,5),c(16,6)]);
                w.extend([c(16,18),c(16,14),c(16,22),t(16,25,20),c(12,18),c(12,14),c(20,12)]);
                w.extend([c(12,17),c(12,21),t(0,20,12),c(12,18),c(12,14),c(12,17),c(12,21)]);
                w.extend([c(20,3),c(20,2),c(20,5),c(20,8),c(20,22),c(25,0),t(0,16,20)]);
                w.extend([c(25,0),c(20,4),c(20,5),c(20,6)]);
                w.extend_from_within(127..131);
                w.extend([c(20,21),t(0,16,20),c(23,25),t(11,25,16),c(23,25),c(3,6),c(3,14)]);
                w.extend([c(16,3),c(3,12),c(3,5),t(0,16,3),c(3,12),c(3,5),c(3,6)]);
                w.extend([c(3,14),c(16,2),c(16,13),c(16,7),t(11,25,16),c(10,15),t(1,15,11)]);
                w.extend([c(10,15),c(4,12),c(4,18),c(4,7),c(4,14),c(4,22),c(4,17)]);
                w.extend([c(11,4),c(4,2),c(4,5),c(4,6),c(4,8),t(0,11,4),c(4,2)]);
                w.extend([c(4,12),c(4,5),c(4,6),c(4,18),c(4,7),c(4,14),c(4,8)]);
                w.extend([c(4,22),c(4,17),c(11,3),t(11,19,16),c(16,3),c(16,9),c(16,6)]);
                w.extend([c(16,21),t(16,23,20),c(2,13),c(2,22),c(20,2),c(2,6),c(2,17)]);
                w.extend([t(0,20,2),c(2,6),c(2,13),c(2,22),c(2,17),c(20,3)]);
                w.extend_from_within(125..129);
                w.extend([c(20,14),c(20,21),t(20,25,24),c(3,12),c(3,18),c(3,7),c(3,27)]);
                w.extend([c(3,28),c(24,3),c(3,2),c(3,4),c(3,14),c(3,21),t(0,24,3)]);
                w.extend([c(3,2),c(3,4),c(3,12),c(3,18),c(3,7),c(3,14),c(3,21)]);
                w.extend([c(3,27),c(3,28),c(24,9),c(24,5),c(24,13),c(24,8),c(24,17)]);
                w.extend([t(20,25,24),c(23,25),t(16,25,20),c(23,25),c(20,4),c(20,12),c(20,5)]);
                w.extend([c(20,14),c(20,21),t(0,20,24)]);
                w.extend_from_within(241..247);
                w.extend([c(24,7)]);
                w.extend_from_within(166..170);
                w.extend([c(25,0),t(0,16,20),c(25,0),c(20,2),c(20,4),c(20,9),c(20,18)]);
                w.extend([c(20,7),c(20,14),c(20,8),c(20,22),c(20,21),t(0,16,20),c(19,23)]);
                w.extend([t(11,23,16),c(19,23),c(16,3),c(16,12),c(16,6),c(16,13),c(16,14)]);
                w.extend([c(16,8),c(16,17),t(16,25,20),c(4,12),c(4,27),c(4,28),c(20,4)]);
                w.extend([c(4,9),c(4,6),c(4,7),c(4,17),t(0,20,4),c(4,9),c(4,12)]);
                w.extend([c(4,6),c(4,7),c(4,17),c(4,27),c(4,28),c(20,3),c(20,13)]);
                w.extend([c(20,14),c(20,22),c(20,21)]);
                w.extend_from_within(432..437);
                w.extend_from_within(253..257);
                w.extend([c(20,22)]);
                w.extend_from_within(317..322);
                w.extend([c(16,4),c(16,5),c(16,6),c(16,18),c(16,7),c(16,14),c(16,22)]);
                w.extend([c(16,17),t(0,16,20),c(20,3),c(20,2),c(20,4),c(20,12),c(20,18)]);
                w.extend([c(20,13),c(20,7),c(20,8),c(20,22),c(20,17),t(0,16,20),t(11,25,16)]);
                w.extend([c(15,19),t(1,19,11),c(15,19),c(11,3),c(11,12),c(11,18),c(11,22)]);
                w.extend([c(11,17),c(11,21),t(11,23,16)]);
                w.extend_from_within(53..57);
                w.extend([c(16,3),c(3,2),c(3,12),t(0,16,3)]);
                w.extend_from_within(51..57);
                w.extend([c(16,4),c(16,13),c(16,17),c(16,21),t(16,25,20),c(20,9),c(9,12)]);
                w.extend([c(9,7),t(0,20,9),c(9,12),c(9,7),c(20,3),c(20,2),c(20,4)]);
                w.extend([c(20,6),c(20,18),c(20,13),c(20,8),c(20,17),c(20,21),t(16,25,20)]);
                w.extend([c(23,25),t(11,25,16),c(23,25),c(4,9),c(4,17),c(4,21),c(16,4)]);
                w.extend([c(4,2),c(4,13),t(0,16,4),c(4,2)]);
                for i in 0..4{w.extend([c(4,9+4*i)]);}
                w.extend([c(16,3),c(16,12),c(16,7),c(16,14),c(16,8),c(16,22),c(25,0)]);
                w.extend([t(0,11,16),c(25,0),c(16,3),c(16,2),c(16,4),c(16,9),c(16,12)]);
                w.extend([c(16,6),c(16,7),c(16,14),c(16,8),c(16,17),c(16,21),t(0,11,16)]);
                w.extend([c(19,23),t(1,23,11),c(19,23),c(5,7),c(5,14),c(11,5),c(5,18)]);
                w.extend([c(5,8),c(5,17),c(5,21),t(0,11,5),c(5,18),c(5,7),c(5,14)]);
                w.extend([c(5,8),c(5,17),c(5,21),c(11,3),c(11,4),c(11,22),t(11,25,16)]);
                w.extend([c(16,3),c(16,2),c(16,12),c(16,5),c(16,13),c(16,7),c(16,14)]);
                w.extend([c(16,22),t(0,16,20)]);
                w.extend_from_within(310..314);
                w.extend([c(20,13),c(20,14)]);
                w.extend_from_within(315..319);
                w.extend([t(11,25,16),c(23,25),t(1,25,11),c(23,25),c(6,18),c(6,8),c(11,6)]);
                w.extend([c(6,5),t(0,11,6),c(6,5),c(11,3),c(11,2),c(11,4),c(11,7)]);
                w.extend([c(6,7),c(6,14),c(1,6),c(1,8),c(6,2),c(6,9),c(6,17)]);
                w.extend([t(0,1,6)]);
                w.extend_from_within(1..655);
                w.extend([c(5,18),c(5,9),c(5,4),c(5,3),c(5,14),c(5,17),t(0,1,5)]);
                for j in (1310..1316).rev(){w.push(w[j]);}
            }
            26 => { // walk, 10 -> 15 records
                w.extend([t(0,1,2),c(3,4),c(4,0),c(3,4),c(0,5),c(0,6),t(0,3,7)]);
                w.extend([c(7,2),c(7,5),t(1,7,2)]);
                w.extend_from_within(1..9);
                w.extend([c(7,0),c(3,0),c(4,0),t(0,1,2),c(4,0),c(3,0),c(7,0)]);
            }
            27 => { // walk, 7 -> 8 records
                w.extend([t(0,1,2),c(3,4),c(4,0),c(3,4),c(0,5),c(0,6)]);
                w.extend_from_within(0..6);
                w.extend([c(3,4),t(1,4,2),c(3,4)]);
            }
            28 => { // walk, 34 -> 35 records
                w.extend([t(0,1,2),x(3),c(4,5),c(6,7),c(8,9),t(3,10,2),c(11,2)]);
                w.extend([c(2,11),c(11,2),c(9,3),c(3,9),c(9,3),c(7,5),c(5,7)]);
                w.extend([c(7,5),c(9,2),c(2,9),c(9,2),c(7,3),c(3,7),c(7,3)]);
                w.extend([c(12,11),c(10,13),c(13,14),c(10,13),x(14),c(14,2),c(14,3)]);
                w.extend([c(4,5),c(6,7),c(8,9),t(14,15,11),x(3)]);
                w.extend_from_within(0..33);
                w.extend([c(2,11),t(0,1,2),c(2,11)]);
            }
            29 => { // walk, 34 -> 35 records
                w.extend([t(0,1,2),x(3),t(4,5,6),c(7,8),c(9,10),c(11,12),c(5,3)]);
                w.extend([c(5,2),x(5),c(13,14),c(14,5),c(13,14),c(15,6),c(10,3)]);
                w.extend([c(3,10),c(10,3),c(8,2),c(2,8),c(8,2),c(10,12),c(12,10)]);
                w.extend([c(10,12),c(8,3),c(3,8),c(8,3),c(6,2),c(2,6),c(6,2)]);
                w.extend([t(3,13,2),c(7,8),c(9,10),c(11,12),x(3),t(0,1,2),c(2,6)]);
                w.extend([t(0,1,2),c(2,6)]);
                w.extend_from_within(1..33);
            }
            30 => { // walk, 7 -> 8 records
                w.extend([t(0,1,2),c(0,3),c(0,4),c(5,6),c(6,0),c(5,6)]);
                w.extend_from_within(0..6);
                w.extend([c(5,6),t(1,6,2),c(5,6)]);
            }
            31 => { // walk, 10 -> 15 records
                w.extend([t(0,1,2),c(1,3),c(1,2),t(4,5,1),c(4,6),c(4,3),c(5,7)]);
                w.extend([c(7,4),c(5,7),t(0,4,2),c(1,4),c(5,4),c(7,4),t(0,4,2)]);
                w.extend([c(7,4),c(5,4),c(1,4)]);
                w.extend_from_within(1..9);
            }
            32 => { // walk, 10 -> 11 records
                w.extend([t(0,1,2),c(3,4),c(4,0),c(3,4),c(0,5),c(0,6),c(7,8)]);
                w.extend([t(0,9,7),c(7,8)]);
                w.extend_from_within(0..9);
                w.extend([c(4,3),t(1,3,2),c(4,3)]);
            }
            33 => { // walk, 39 -> 40 records
                w.extend([t(0,1,2),x(3)]);
                for i in 0..4{w.extend([c(4+2*i,5+2*i)]);}
                w.extend([t(3,12,2),c(13,2),c(2,13),c(13,2),c(11,3),c(3,11),c(11,3)]);
                w.extend([c(9,5),c(5,9),c(9,5),c(11,2),c(2,11),c(11,2),c(9,3)]);
                w.extend([c(3,9),c(9,3),c(7,5),c(5,7),c(7,5),c(14,13),c(12,15)]);
                w.extend([c(15,16),c(12,15),x(16),c(16,2),c(16,3)]);
                w.extend_from_within(2..6);
                w.extend([t(16,17,13),x(3)]);
                w.extend_from_within(0..38);
                w.extend([c(2,13),t(0,1,2),c(2,13)]);
            }
            34 => { // walk, 39 -> 40 records
                w.extend([t(0,1,2),x(3),t(4,5,6)]);
                for i in 0..4{w.extend([c(7+2*i,8+2*i)]);}
                w.extend([c(5,3),c(5,2),x(5),c(15,16),c(16,5),c(15,16),c(17,6)]);
                w.extend([c(12,14),c(14,12),c(12,14),c(10,3),c(3,10),c(10,3),c(8,2)]);
                w.extend([c(2,8),c(8,2),c(10,14),c(14,10),c(10,14),c(8,3),c(3,8)]);
                w.extend([c(8,3),c(6,2),c(2,6),c(6,2),t(3,15,2)]);
                w.extend_from_within(3..7);
                w.extend([x(3),t(0,1,2),c(2,6),t(0,1,2),c(2,6)]);
                w.extend_from_within(1..38);
            }
            35 => { // walk, 10 -> 11 records
                w.extend([t(0,1,2),c(3,4),t(0,5,3),c(3,4),c(0,6),c(0,7),c(8,9)]);
                w.extend([c(9,0),c(8,9)]);
                w.extend_from_within(0..9);
                w.extend([c(9,8),t(1,8,2),c(9,8)]);
            }
            36 => { // walk, 17 -> 18 records
                w.extend([t(0,1,2),x(3),x(4),c(5,6),c(7,8),c(7,5),c(9,7)]);
                w.extend([t(9,10,7),c(7,8),t(7,8,5),c(5,6),t(5,6,11),t(7,8,5),t(9,10,7)]);
                w.extend([c(0,1),x(1),t(0,1,9)]);
                w.extend_from_within(1..16);
                w.extend([c(2,9),t(0,1,2),c(2,9)]);
            }
            37 => { // walk, 153 -> 154 records
                w.extend([t(0,1,2)]);
                for i in 0..6{w.extend([c(1,3+i)]);}
                w.extend([t(1,9,10),c(2,3),c(10,2),c(2,4),t(0,10,2),c(9,11),t(1,11,10)]);
                w.extend([c(9,11),c(10,2),c(2,5),c(2,3),c(2,4),c(2,5),t(9,10,12)]);
                w.extend([c(3,4),c(3,5),c(12,3),c(3,2),c(12,10),t(0,10,3),c(12,10)]);
                w.extend([c(3,2),c(3,4),c(3,5),t(9,10,12),c(11,13),t(1,13,10),c(11,13)]);
                w.extend([c(10,3),c(10,4),c(10,5),t(9,10,12),c(12,4),c(4,2),t(0,12,4)]);
                w.extend([c(12,5),c(12,6),c(9,11),t(10,11,12),c(9,11),c(2,4),c(4,5)]);
                w.extend([c(12,4),c(4,3),t(0,12,4),c(4,3),c(4,2),c(4,5),c(12,6)]);
                w.extend([t(9,12,14),c(14,3),t(0,14,3),c(14,4),c(14,6),t(9,12,14),t(10,11,12)]);
                w.extend([c(13,15),t(1,15,10),c(13,15),c(10,4),c(10,5),c(10,6),t(9,10,12)]);
                w.extend([c(12,2),c(2,4),t(0,12,2),c(12,3),c(9,11),t(10,11,12),c(9,11)]);
                w.extend([c(4,2),c(2,5),t(9,12,14),c(14,2),c(14,5),c(14,12),t(0,12,2)]);
                w.extend([c(14,12),c(2,5),c(14,6),c(14,7),t(9,12,14),c(11,13),t(10,13,12)]);
                w.extend([c(11,13),c(12,2),c(12,6),c(12,7),c(12,10),t(0,10,3),c(12,10)]);
                w.extend([t(9,12,14),c(2,3),c(14,2),t(0,14,2),c(2,3),c(2,4),c(14,5)]);
                w.extend([c(14,6),c(9,11),t(11,12,14),c(9,11),c(4,5),c(14,4),c(4,2)]);
                w.extend([t(0,14,4),c(4,5),c(14,3),c(14,6),c(16,7),t(9,14,7),t(11,12,14)]);
                w.extend([t(10,13,12),c(15,17),t(1,17,10),c(15,17),c(10,3),c(10,5),c(10,7)]);
                w.extend([t(9,10,12),c(2,4)]);
                w.extend_from_within(49..54);
                for j in (73..77).rev(){w.push(w[j]);}
                w.extend([c(3,2),c(3,5),t(0,12,3),c(3,2),c(3,5),c(12,4),t(9,12,14)]);
                w.extend([c(14,4),c(14,5),t(0,14,6)]);
                w.extend_from_within(88..92);
                w.extend([c(12,4),t(0,12,4)]);
                w.extend_from_within(1..152);
                w.extend([c(12,1),t(0,1,4),c(12,1)]);
            }
            38 => { // walk, 44 -> 45 records
                w.extend([t(0,1,2),x(3)]);
                for i in 0..5{w.extend([c(4+2*i,5+2*i)]);}
                w.extend([t(3,14,2),c(15,2),c(2,15),c(15,2)]);
                for i in 0..3{w.extend([c(13-2*i,3+2*i),c(3+2*i,13-2*i),c(13-2*i,3+2*i)]);}
                w.extend([c(13,2),c(2,13),c(13,2),c(11,3),c(3,11),c(11,3),c(9,5)]);
                w.extend([c(5,9),c(9,5),c(16,15),c(14,17),c(17,18),c(14,17),x(18)]);
                w.extend([c(18,2),c(18,3)]);
                w.extend_from_within(2..7);
                w.extend([t(18,19,15),x(3)]);
                w.extend_from_within(0..43);
                w.extend([c(2,15),t(0,1,2),c(2,15)]);
            }
            39 => { // walk, 44 -> 45 records
                w.extend([t(0,1,2),x(3),t(4,5,6)]);
                for i in 0..5{w.extend([c(7+2*i,8+2*i)]);}
                w.extend([c(5,3),c(5,2),x(5),c(17,18),c(18,5),c(17,18),c(19,6)]);
                w.extend([c(12,16),c(16,12),c(12,16),c(10,3),c(3,10),c(10,3),c(8,2)]);
                w.extend([c(2,8),c(8,2),c(12,14),c(14,12),c(12,14),c(10,16),c(16,10)]);
                w.extend([c(10,16),c(8,3),c(3,8),c(8,3),c(6,2),c(2,6),c(6,2)]);
                w.extend([t(3,17,2)]);
                w.extend_from_within(3..8);
                w.extend([x(3),t(0,1,2),c(2,6),t(0,1,2),c(2,6)]);
                w.extend_from_within(1..43);
            }
            40 => { // walk, 5 -> 6 records
                w.extend([t(0,1,2),c(1,2),c(1,3),t(4,5,1),t(0,5,2),c(1,5),t(0,5,2)]);
                w.extend([c(1,5),c(1,2),c(1,3),t(4,5,1)]);
            }
            41 => { // walk, 10 -> 11 records
                w.extend([t(0,1,2),c(2,3),c(1,2),c(2,4),c(2,5),t(6,7,1),c(3,4)]);
                w.extend([c(3,5),c(3,2),t(0,7,3),c(1,7),t(0,7,2),c(1,7)]);
                w.extend_from_within(1..9);
            }
            42 => { // scan, 17 -> 16 records
                w.extend([t(0,1,2),c(1,2),c(1,3),c(2,4),c(2,5),c(2,6),c(7,1)]);
                w.extend([c(7,2),t(0,7,2),c(1,8),c(1,9),c(1,10),c(2,4),c(2,5)]);
                w.extend([c(2,6),c(1,2)]);
                w.extend_from_within(0..16);
                w.extend([t(0,7,2)]);
            }
            43 => { // scan, 63 -> 67 records
                w.extend([t(0,1,2),c(2,1),c(2,0),c(3,4),t(5,6,7),t(8,9,6),c(3,7)]);
                w.extend([t(5,6,3),c(3,7),c(10,11),c(11,10),t(8,10,6),c(11,10),c(10,11)]);
                w.extend([t(5,9,12),c(13,3),c(10,14),c(10,7),c(9,15),c(9,4),c(8,16)]);
                w.extend([c(8,12),c(5,17),c(5,15),c(3,4),c(10,11),x(9),t(9,10,11)]);
                w.extend([t(18,19,11),c(3,4),c(20,3),c(3,7),c(21,7),c(21,15),c(21,12)]);
                w.extend([c(22,7),c(22,4),c(22,12),c(19,2),c(19,14),c(18,3),t(21,22,3)]);
                w.extend([c(19,11),t(11,22,6),c(6,20),c(18,6),t(6,21,20),c(18,6),t(18,22,6)]);
                w.extend([c(6,20),t(6,21,20),c(19,11),c(18,11),c(11,19),c(11,19),x(19)]);
                w.extend([c(3,7),c(20,3),c(3,4),x(19),c(1,0),c(2,1)]);
                w.extend_from_within(0..62);
                w.extend([c(19,2),c(0,2),c(1,2),c(0,19),t(0,19,2),c(0,19)]);
            }
            44 => { // scan, 81 -> 88 records
                w.extend([t(0,1,2),c(2,1),c(2,0),c(3,4),c(5,3),c(3,6),c(7,6)]);
                w.extend([c(7,8),c(7,9),c(10,6),c(10,4),c(10,9),c(11,2),c(11,12)]);
                w.extend([c(13,3),t(7,10,3),c(11,14),c(15,5),c(13,15),t(7,15,5),c(13,15)]);
                w.extend([t(10,13,15),c(15,5),t(7,15,5),c(11,14),c(13,14),c(14,11),t(10,11,15)]);
                w.extend([c(14,11),c(13,14),x(11),c(3,6),c(5,3),c(3,4),t(11,13,14)]);
                w.extend([t(16,17,14),c(8,12),c(18,19),c(18,2),c(18,20),c(21,12),c(21,19)]);
                w.extend([c(21,20),c(17,9),c(17,8),c(16,8),c(16,19),c(22,9),c(22,8)]);
                w.extend([c(22,12),c(14,9),c(14,8),c(14,12),c(14,6),c(8,19),t(18,21,8)]);
                w.extend([c(8,19),c(17,14),t(14,21,15),c(17,14),c(15,12),c(15,6),c(14,15)]);
                w.extend([t(15,18,12),c(14,15),t(16,21,15),c(15,9),c(15,8),c(14,15),c(16,15)]);
                w.extend([t(15,18,8),c(14,15),c(16,15),t(17,21,15),c(14,15),c(16,15),t(15,18,9)]);
                w.extend([c(8,12),c(1,0),c(2,1)]);
                w.extend_from_within(0..80);
                w.extend([c(18,2),c(11,2),c(1,2),x(2),c(11,18),c(0,18),t(0,18,2)]);
                w.extend([c(0,18),c(11,18)]);
            }
            45 => { // scan, 11 -> 16 records
                w.extend([t(0,1,2),t(0,3,4),c(5,6),t(0,7,5),c(5,6),c(3,1),c(7,1)]);
                w.extend([t(1,8,9),c(9,4),c(9,10),t(0,9,2)]);
                w.extend_from_within(1..10);
                w.extend([c(3,7),c(9,7),c(1,7),t(0,7,2),c(1,7),c(9,7),c(3,7)]);
            }
                    _=>unreachable!()
                }
                w
            })
        }
        // Precompute one observation per role. Direct observations
        // read field 0, 1 or 2. Partner observations use the XOR of
        // two controls and a previously bound role.
        type Plan43=(Vec<(u16,u16,u16)>,u64);
        fn plan43(id:usize,a:&[Rec],b:&[Rec])->&'static Plan43{
            use std::sync::OnceLock;
            static P:[OnceLock<Plan43>;46]=[const {OnceLock::new()};46];
            P[id].get_or_init(||{
                let mut seq=Vec::new();
                let mut known=[false;628];
                let mut add=|k:usize,q:u16,f:u16,seen:&mut [bool;628]|{
                    if !seen[q as usize]{seq.push((k as u16,q,f));seen[q as usize]=true;}
                };
                for (i,g) in a.iter().enumerate(){
                    if g.kind==13{add(i,g.c,2,&mut known);}
                    else{
                        add(i,g.a,0,&mut known);
                        if g.kind==8{add(i,g.b,1,&mut known);}
                    }
                }
                for last in [false,false,true]{
                    for (i,g) in a.iter().enumerate().filter(|(_,g)|g.kind==13){
                        if known[g.a as usize]{add(i,g.b,g.a+3,&mut known);}
                        else if known[g.b as usize]{add(i,g.a,g.b+3,&mut known);}
                        else if last{add(i,g.a,0,&mut known);add(i,g.b,1,&mut known);}
                    }
                }
                let count=|v:&[Rec]|v.iter().filter(|g|g.kind==13).count();
                let gain=count(a).checked_sub(count(b)).unwrap();
                assert!(gain>0 && b.len()<=a.len()+14*gain);
                assert!(b.iter().all(|&g|super::valid(g) && [g.a,g.b,g.c].iter().all(|&q|q==NONE || known[q as usize])));
                (seq,gain as u64)
            })
        }
        fn bind43(id:usize,src:&[Rec],unchanged:&[Rec],out:&mut Vec<Rec>)->Option<u64>{
            let (a,b)=word43(id).split_at(SIZE43[id]);
            let (seq,gain)=plan43(id,a,b);
            let mut map=[NONE;628];
            let mut used=[false;628];
            for &(i,role,f) in seq{
                let h=src[i as usize];
                let q=match f {0=>h.a,1=>h.b,2=>h.c,_=>h.a^h.b^map[(f-3) as usize]};
                if q>=628 || used[q as usize]{return None;}
                used[q as usize]=true;map[role as usize]=q;
            }
            let rename=|g:&Rec| {
                let f=|q:u16|map[q as usize];
                match g.kind {6=>x(f(g.a)),8=>c(f(g.a),f(g.b)),_=>t(f(g.a),f(g.b),f(g.c))}
            };
            if !a.iter().map(rename).eq(src[..a.len()].iter().copied()){return None;}
            out.extend_from_slice(unchanged);
            out.extend(b.iter().map(rename));
            Some(*gain)
        }
        #[inline(never)]
        pub(super) fn run43(buf:&mut Vec<Rec>,pending:&mut Vec<Rec>,last:bool)->(u64,i64){
            if !last && pending.len()+buf.len()<13 {pending.append(buf);return (0,0);}
            if !pending.is_empty() {
                pending.append(buf);
                std::mem::swap(pending,buf);
            }
            let before=buf.len();
            let (mut i,mut from,mut saved)=(0,0,0u64);
            let mut out=Vec::new();
            // Five low-bit kind codes, oldest in bits 0..1. Short
            // patterns permit all continuations. Collisions only cause
            // extra checks. The complete binding decides acceptance.
            const TABLE:[u64;1024]={
                const fn add(t:&mut [u64;1024],mut k:usize,step:usize,id:usize){
                    while k<1024 {t[k]|=1u64<<id;k+=step;}
                }
                let mut tab=[0u64;1024];
                add(&mut tab,0,1024,0);
                add(&mut tab,0,1024,1);
                add(&mut tab,97,1024,2);
                add(&mut tab,1,1024,3);
                add(&mut tab,293,1024,4);
                add(&mut tab,5,1024,5);
                add(&mut tab,5,1024,6);
                add(&mut tab,5,1024,7);
                add(&mut tab,337,1024,8);
                add(&mut tab,337,1024,9);
                add(&mut tab,337,1024,10);
                add(&mut tab,1,1024,11);
                add(&mut tab,153,1024,12);
                add(&mut tab,1,1024,13);
                add(&mut tab,1,1024,14);
                add(&mut tab,321,1024,15);
                add(&mut tab,513,1024,16);
                add(&mut tab,641,1024,17);
                add(&mut tab,1,1024,18);
                add(&mut tab,321,1024,19);
                add(&mut tab,129,1024,20);
                add(&mut tab,133,1024,21);
                add(&mut tab,1,1024,22);
                add(&mut tab,9,1024,23);
                add(&mut tab,1,1024,24);
                add(&mut tab,1,1024,25);
                add(&mut tab,1,1024,26);
                add(&mut tab,1,1024,27);
                add(&mut tab,9,1024,28);
                add(&mut tab,25,1024,29);
                add(&mut tab,1,1024,30);
                add(&mut tab,65,1024,31);
                add(&mut tab,1,1024,32);
                add(&mut tab,9,1024,33);
                add(&mut tab,25,1024,34);
                add(&mut tab,17,1024,35);
                add(&mut tab,41,1024,36);
                add(&mut tab,1,1024,37);
                add(&mut tab,9,1024,38);
                add(&mut tab,25,1024,39);
                add(&mut tab,321,1024,40);
                add(&mut tab,1,1024,41);
                add(&mut tab,1,1024,42);
                add(&mut tab,257,1024,43);
                add(&mut tab,1,1024,44);
                add(&mut tab,69,1024,45);
                tab
            };
            let limit=if last {before}else{before.saturating_sub(4)};
            let mut hits=Vec::new();
            let mut sig=0usize;
            for (k,g) in buf.iter().take(4).enumerate(){sig|=((g.kind&3) as usize)<<(2*k);}
            // Scan a stream of five-record headers without rebinding any roles.
            for (j,w) in buf.windows(5).enumerate(){
                sig|=((w[4].kind&3) as usize)<<8;
                let bits=TABLE[sig];
                sig>>=2;
                if bits==0 {continue;}
                if bits==3 {
                    if w[1].b!=w[0].a || w[2].b!=w[1].a {continue;}
                    if j+17<before && buf[j+16].kind!=13 && buf[j+17].kind!=13 {continue;}
                }
                hits.push((j,bits));
            }
            'scan:for (j,mut bits) in hits {
                if j<i {continue;}
                i=j;
                let w=&buf[i..];
                let p=w[0];
                while bits!=0 {
                    let id=bits.trailing_zeros() as usize;
                    bits&=bits-1;
                    let n=SIZE43[id];
                    if w.len()<n {if !last {pending.extend_from_slice(w);break 'scan;} continue;}
                    let end=w[n-1];
                    if 0x1ccf78088703u64 & (1u64<<id)!=0 && end!=p {continue;}
                    if 0x3dcffc388700u64 & (1u64<<id)!=0 && end.c!=p.c {continue;}
                    if 0x1cdf7b8ffff7u64 & (1u64<<id)!=0 && (end.a!=p.a || end.b!=p.b) {continue;}
                    if 0x1d20c20c8800u64 & (1u64<<id)!=0 && w[1].a!=w[2].a {continue;}
                    if 0x3ffffffffff4u64 & (1u64<<id)!=0 && p.a!=end.a && p.a!=end.b && p.b!=end.a && p.b!=end.b {continue;}
                    if let Some(gain)=bind43(id,w,&buf[from..i],&mut out) {
                        saved+=gain;
                        i+=n;from=i;continue 'scan;
                    }
                }
            }
            if pending.is_empty() {i=i.max(limit);pending.extend_from_slice(&buf[i..]);}
            if from==0 {buf.truncate(i);}else{out.extend_from_slice(&buf[from..i]);*buf=out;}
            (saved,buf.len() as i64-i as i64)
        }

        pub(super) fn run33(buf:&mut Vec<Rec>,pending:&mut Vec<Rec>,last:bool)->(u64,usize){
            if !pending.is_empty(){
                let long=pending.len()>=109;
                pending.append(buf);
                if long && !last && pending.len()<703 {return (0,0);}
                std::mem::swap(buf,pending);
            }
            let (mut i,mut saved)=(0,0);
            let linked=|u:Rec,v:Rec|u.kind==13 && v.kind==13 && (u.c==v.a || u.c==v.b);
            while i+109<=buf.len(){
                let w=&buf[i..];
                if !linked(w[104],w[105]) {i+=105;continue;}
                if !linked(w[52],w[53]) {i+=53;continue;}
                if w.len()>=214 && !linked(w[78],w[79]) {i+=79;continue;}
                if w[107].kind==6 && w[108].kind==6 && linked(w[0],w[1]) {
                    if w.len()<703 && !last {break;}
                    if let Some((len,v,gain))=fold33(w){
                        let end=i+v.len();
                        buf[i..end].copy_from_slice(&v);
                        buf.copy_within(i+len..,end);
                        buf.truncate(buf.len()-gain);
                        i=end;saved+=gain;continue;
                    }
                }
                i+=1;
            }
            if !last {
                // Discard broken chains even at short chunk tails.
                while i<buf.len(){
                    let w=&buf[i..];
                    if w[0].kind!=13 {i+=1;continue;}
                    if let Some(j)=w[..w.len().min(106)].windows(2).rposition(|g|!linked(g[0],g[1])){
                        i+=j+1;continue;
                    }
                    if w.len()>107 && w[107].kind!=6 {i+=1;continue;}
                    break;
                }
                pending.extend_from_slice(&buf[i..]);buf.truncate(i);
            }
            (saved as u64,saved)
        }
        pub(super) fn run32(buf:&mut Vec<Rec>,pending:&mut Vec<Rec>,last:bool)->(u64,usize){
            // Only a candidate awaiting its full span retains at least
            // 54 records. Accumulate it without copying the prefix back.
            if !pending.is_empty(){
                let hold=pending.len()>=54;
                pending.append(buf);
                if hold && !last && pending.len()<18013 {return (0,0);}
                std::mem::swap(buf,pending);
            }
            let (mut i,mut saved,mut ops)=(0,0,0);
            while i+54<=buf.len(){
                let w=&buf[i..];
                // The first bridge requires CX at offsets 23..53.
                if w[53].kind!=8 {i+=31;continue;}
                // Each adjacent control differs up to 37/38,
                // while controls 38..53 are identical.
                if w[52].a!=w[53].a || w[37].kind!=8 || w[37].a==w[38].a {i+=15;continue;}
                if w[12].kind==13 && w[12]==w[22] && w[0].kind==8 && w[5].kind==8
                    && w[5].a==w[0].a && w[6].kind==6 && w[11].kind==6 {
                    if w.len()<18013 && !last {break;}
                    if w.len()>=17950 {
                        if let Some((n,v))=sweep32(w){
                            let end=i+v.len();
                            buf[i..end].copy_from_slice(&v);
                            buf.copy_within(i+n..,end);
                            buf.truncate(buf.len()-(n-v.len()));
                            i=end;saved+=1073;ops+=n-v.len();continue;
                        }
                    }
                }
                i+=1;
            }
            if !last {
                // Retain only viable prefixes at short chunk tails.
                while i<buf.len() {
                    let w=&buf[i..];
                    if w[0].kind==8 && (w.len()<7 || w[6].kind==6) &&
                        (w.len()<13 || w[12].kind==13) &&
                        w[1..w.len().min(6)].iter().all(|g|g.kind==8 && g.a==w[0].a) {break;}
                    i+=1;
                }
                pending.extend_from_slice(&buf[i..]);buf.truncate(i);
            }
            (saved,ops)
        }
        pub(super) fn run30(buf:&mut Vec<Rec>,pending:&mut Vec<Rec>,last:bool)->(u64,usize){
            if !pending.is_empty(){pending.append(buf);std::mem::swap(buf,pending);}
            let (mut i,mut saved,mut ops)=(0,0,0);
            while i+27<=buf.len(){
                let w=&buf[i..];
                // Both words require CCX at 12..16. A skipped start
                // necessarily contains the sampled non-CCX there.
                if w[15].kind!=13 {i+=4;continue;}
                let hit=if w[0].kind==6 && w[1].kind==6 && w[2].kind==8 && w[4]==w[6] {
                    if w.len()<176 {break;}
                    if w[16].kind==13 {
                        if w.len()<188 {break;}
                        long30(w).map(|v|(188,v,74))
                    }else{
                        rotate30(w).map(|v|(176,v,54))
                    }
                }else if w[0].kind==8 && w[5].kind==8 && w[0].a==w[5].a &&
                    w[6].kind==6 && w[11].kind==6 && w[12]==w[26] {
                    if !last && w.len()<18222 {break;}
                    if w.len()>=18159 {select30(w)}else{None}
                }else{None};
                if let Some((n,v,t))=hit {
                    let end=i+v.len();
                    buf[i..end].copy_from_slice(&v);
                    buf.copy_within(i+n..,end);
                    buf.truncate(buf.len()-(n-v.len()));
                    i=end;saved+=t;ops+=n-v.len();
                }else{i+=1;}
            }
            if !last {
                while i<buf.len() && !matches!(buf[i].kind,6|8) {i+=1;}
                pending.extend_from_slice(&buf[i..]);buf.truncate(i);
            }
            (saved,ops)
        }

        pub(super) fn run29(buf:&mut Vec<Rec>,pending:&mut Vec<Rec>,last:bool)->(u64,usize){
            if !pending.is_empty(){pending.append(buf);std::mem::swap(buf,pending);}
            let (mut i,mut saved,mut ops)=(0,0,0);
            while i+125<=buf.len(){
                let w=&buf[i..];
                // Offsets 8 through 124 are a single-target CCX run.
                if w[124].kind!=13 || w[123].c!=w[124].c {i+=116;continue;}
                if w[62].kind!=13 || w[61].c!=w[62].c {i+=54;continue;}
                if w[0].kind==13 && w[7].kind==6 && w[0].c==w[124].c {
                    if w.len()<2613 && !last {break;}
                    if w.len()>=2599 {
                        if let Some((n,v,t))=double29(w){
                            let end=i+v.len();
                            buf[i..end].copy_from_slice(&v);
                            buf.copy_within(i+n..,end);
                            buf.truncate(buf.len()-(n-v.len()));
                            i=end;saved+=t;ops+=n-v.len();continue;
                        }
                    }
                }
                i+=1;
            }
            if !last {
                while i<buf.len() && (buf[i].kind!=13 ||
                    (i+1<buf.len() && buf[i].c!=buf[i+1].c) ||
                    (i+7<buf.len() && buf[i+7].kind!=6)) {i+=1;}
                pending.extend_from_slice(&buf[i..]);buf.truncate(i);
            }
            (saved,ops)
        }
        pub(super) fn run28(buf:&mut Vec<Rec>,pending:&mut Vec<Rec>,last:bool)->(u64,usize){
            if !pending.is_empty(){pending.append(buf);std::mem::swap(buf,pending);}
            let (mut i,mut saved,mut ops)=(0,0,0);
            while i+54<=buf.len(){
                let w=&buf[i..];
                // Both words have only CX from offsets 27 through 53.
                if w[53].kind!=8 {
                    if w.len()>=108 && (w[80].kind!=8) & (w[107].kind!=8) {i+=81;}
                    else {i+=27;}
                    continue;
                }
                if w[45].kind!=8 {i+=19;continue;}
                if w[37].kind!=8 {i+=11;continue;}
                if w[27].kind!=8 {i+=1;continue;}
                let hit=if w[0].kind==13 && w[22].kind==13 {
                    let n=if w[23].kind==8 {11}else if w[25].kind==8 {12}else{13};
                    if w[0]!=w[2*n]{i+=1;continue;}
                    if w.len()<330 && !last {break;}
                    if w.len()>=316 {pair28(w,n)}else{None}
                }else if w[0].kind==8 && w[1].kind==8 && w[2].kind==8 {
                    if w.len()<222 {break;}
                    if w[219].kind!=13 || w[220].kind!=6 || w[221].kind!=6 {i+=1;continue;}
                    if w.len()<2458 && !last {break;}
                    if w.len()>=2458 {carry28(w).map(|v|(2458,v,231))}else{None}
                }else{None};
                if let Some((n,v,t))=hit {
                    let end=i+v.len();
                    buf[i..end].copy_from_slice(&v);
                    buf.copy_within(i+n..,end);
                    buf.truncate(buf.len()-(n-v.len()));
                    i=end;saved+=t;ops+=n-v.len();
                }else{i+=1;}
            }
            if !last {
                // A partial word must still start with CX or CCX.
                while i<buf.len() && !matches!(buf[i].kind,8|13) {i+=1;}
                pending.extend_from_slice(&buf[i..]);buf.truncate(i);
            }
            (saved,ops)
        }

        pub(super) fn run27(buf:&mut Vec<Rec>,pending:&mut Vec<Rec>,
            ready:&mut Vec<Rec>,last:bool)->(u64,usize){
            // The R28 tail has already passed R27. Keep it before
            // the R27 tail, but skip it during pattern recognition.
            let start=ready.len();
            if start!=0 {
                ready.append(pending);
                std::mem::swap(ready,pending);
            }
            if !pending.is_empty(){pending.append(buf);std::mem::swap(buf,pending);}
            let (mut i,mut saved,mut ops)=(start,0,0);
            while i+6<=buf.len(){
                let w=&buf[i..];
                // A non-CCX at position five rules out every start
                // in the first six records. Skip opaque spans in bulk.
                if w[5].kind!=13 {
                    if w.len()>=24 && (w[11].kind!=13) & (w[17].kind!=13) & (w[23].kind!=13) {
                        i+=24;
                    }else{i+=6;}
                    continue;
                }
                // Test six candidate starts together. Both templates
                // start with a CCX repeated at distance two.
                if w.len()>=11 {
                    let possible=|k:usize|(w[k].kind==13) & (w[k].c==w[k+2].c);
                    if !(possible(0)|possible(1)|possible(2)|possible(3)|possible(4)|possible(5)){
                        i+=6;continue;
                    }
                }
                if w[0].kind==13 && w[0].c==w[2].c && w[0]==w[2] {
                    if w[3]==w[5] {
                        if let Some(v)=tap27(w){
                            buf[i..i+6].copy_from_slice(&v);
                            i+=6;saved+=2;continue;
                        }
                    }else if w[1].kind==13 && (w.len()<221 || w[0]==w[220])
                        && (w.len()<222 || w[221].kind==8) {
                        if w.len()<3558 {
                            if !last {break;}
                        }else if let Some(v)=fuse27(w){
                            buf[i..i+2458].copy_from_slice(&v);
                            buf.copy_within(i+3558..,i+2458);
                            buf.truncate(buf.len()-1100);
                            i+=2458;saved+=662;ops+=1100;continue;
                        }
                    }
                }
                i+=1;
            }
            if !last {
                // Do not copy the next block for an impossible tail.
                while i<buf.len() && (buf[i].kind!=13 ||
                    (i+2<buf.len() && buf[i]!=buf[i+2]) ||
                    buf[i..].iter().take(6).any(|g|g.kind!=13)) {i+=1;}
                pending.extend_from_slice(&buf[i..]);
                buf.truncate(i);
            }
            (saved,ops)
        }
        pub(super) fn run(buf:&mut Vec<Rec>,dst:&mut Vec<Rec>,last:bool,r25:bool,r26:bool)
            ->(usize,u64,u64) {
            let (mut start,mut i,mut saved,mut extra)=(0,0,0,0);
            dst.clear();
            let lookahead=if r26 {327}else{139};
            while i+lookahead<=buf.len(){
                let w=&buf[i..];
                // R25 has all X at 29..=138. R26 alternates X and
                // CCX there. Both require an X in each adjacent pair.
                if r26 {
                    if w[138].kind!=6 && w[137].kind!=6 {i+=109;continue;}
                    if w[83].kind!=6 && w[82].kind!=6 {i+=54;continue;}
                }else{
                    if w[138].kind!=6 {i+=110;continue;}
                    if w[83].kind!=6 {i+=55;continue;}
                }
                let prior=w[0].kind==8;
                let hit=if r25 && prior && w[29].kind==6 && w[0]==w[2] && w[3]==w[5] {
                    if w.len()<2175 && !last {break;}
                    if w.len()>=2143 {match_word(w)}else{None}
                }else if r26 && w[0].kind==6 && w[1].kind==6 && w[2].kind==13 && w[2]==w[326] {
                    if w.len()<1639 && !last {break;}
                    one_carry(w)
                }else if r26 && w[0].kind==6 && w[1].kind==13 && w[1]==w[324] {
                    if w.len()<3545 && !last {break;}
                    three_carries(w)
                }else{None};
                if let Some((n,v,t))=hit {
                    dst.extend_from_slice(&buf[start..i]);dst.extend(v);
                    if prior {saved+=t;}else{extra+=t;}
                    i+=n;start=i;
                }else{i+=1;}
            }
            let hold=if last {0}else{buf.len()-i};
            if start!=0 {dst.extend_from_slice(&buf[start..]);std::mem::swap(buf,dst);}
            (hold,saved,extra)
        }
    }

    // Run after the carry and table passes. An early hit can destroy
    // a larger pattern that those stages would have found.
    #[derive(Default)]
    pub(super) struct Late {
        buf:Vec<Rec>,
        dst:Vec<Rec>,
        saved:Saved,
        r17:bool,t17:u64,ops17:usize,
        r18:bool,t18:u64,ops18:usize,
        r19:bool,t19:u64,ops19:usize,
        r20:bool,t20:u64,ops20:usize,
        r21:bool,t21:u64,ops21:usize,
        r22:bool,t22:u64,ops22:usize,
        r23:bool,t23:u64,ops23:usize,
        r24:bool,t24:u64,ops24:usize,
        r25:bool,t25:u64,ops25:usize,pending25:Vec<Rec>,
        r26:bool,t26:u64,
        r27:bool,t27:u64,ops27:usize,pending27:Vec<Rec>,
        r28:bool,t28:u64,ops28:usize,pending28:Vec<Rec>,
        r29:bool,t29:u64,ops29:usize,pending29:Vec<Rec>,
        r30:bool,t30:u64,ops30:usize,pending30:Vec<Rec>,
        r31:bool,t31:u64,ops31:usize,pending31:Vec<Rec>,
        r32:bool,t32:u64,ops32:usize,pending32:Vec<Rec>,
        r33:bool,t33:u64,ops33:usize,pending33:Vec<Rec>,
        r34:bool,t34:u64,ops34:usize,pending34:Vec<Rec>,
        r35:bool,t35:u64,ops35:i64,pending35:Vec<Rec>,
        r36:bool,t36:u64,ops36:i64,pending36:Vec<Rec>,
        r37:bool,t37:u64,ops37:i64,pending37:Vec<Rec>,
        r38:bool,t38:u64,ops38:i64,pending38:Vec<Rec>,
        r40:bool,t40:u64,ops40:i64,pending40:Vec<Rec>,
        r41:bool,t41:u64,ops41:i64,pending41:Vec<Rec>,
        r42:bool,t42:u64,ops42:i64,pending42:Vec<Rec>,
        r43:bool,t43:u64,ops43:i64,pending43:Vec<Rec>,
        ladder:bool, enabled:bool, trade:bool, r14:bool, trade14:bool, r15:bool, t14:u64, ops14:i64, t:u64, ops:i64,
        out:Stats,
    }
    impl Late {
        pub(super) fn selected()->Option<Self> {
            let ladder=std::env::var("Q624_CX_R12").as_deref()==Ok("1");
            let enabled=std::env::var("Q624_CX_R13").as_deref()==Ok("1");
            let trade=std::env::var("Q624_CX_R13_TRADE").as_deref()==Ok("1");
            let r14=std::env::var("Q624_CX_R14").as_deref()==Ok("1");
            let trade14=std::env::var("Q624_CX_R14_TRADE").as_deref()==Ok("1");
            let r15=std::env::var("Q624_CX_R15").as_deref()==Ok("1");
            let r17=std::env::var("Q624_CX_R17").as_deref()==Ok("1");
            let r18=std::env::var("Q624_CX_R18").as_deref()==Ok("1");
            let r19=std::env::var("Q624_CX_R19").as_deref()==Ok("1");
            let r20=std::env::var("Q624_CX_R20").as_deref()==Ok("1");
            let r21=std::env::var("Q624_CX_R21").as_deref()==Ok("1");
            let r22=std::env::var("Q624_CX_R22").as_deref()==Ok("1");
            let r23=std::env::var("Q624_CX_R23").as_deref()==Ok("1");
            let r24=std::env::var("Q624_CX_R24").as_deref()==Ok("1");
            let r25=std::env::var("Q624_CX_R25").as_deref()==Ok("1");
            let r26=std::env::var("Q624_CX_R26").as_deref()==Ok("1");
            let r27=std::env::var("Q624_CX_R27").as_deref()==Ok("1");
            let r28=std::env::var("Q624_CX_R28").as_deref()==Ok("1");
            let r29=std::env::var("Q624_CX_R29").as_deref()==Ok("1");
            let r30=std::env::var("Q624_CX_R30").as_deref()==Ok("1");
            let r31=std::env::var("Q624_CX_R31").as_deref()==Ok("1");
            let r32=std::env::var("Q624_CX_R32").as_deref()==Ok("1");
            let r33=std::env::var("Q624_CX_R33").as_deref()==Ok("1");
            let r34=std::env::var("Q624_CX_R34").as_deref()==Ok("1") && std::env::var("Q624_CX_R34_TRADE").as_deref()==Ok("1");
            let r35=std::env::var("Q624_CX_R35").as_deref()==Ok("1") && std::env::var("Q624_CX_R35_TRADE").as_deref()==Ok("1");
            let r36=std::env::var("Q624_CX_R36").as_deref()==Ok("1") && std::env::var("Q624_CX_R36_TRADE").as_deref()==Ok("1");
            let r37=std::env::var("Q624_CX_R37").as_deref()==Ok("1") && std::env::var("Q624_CX_R37_TRADE").as_deref()==Ok("1");
            let r38=std::env::var("Q624_CX_R38").as_deref()==Ok("1") && std::env::var("Q624_CX_R38_TRADE").as_deref()==Ok("1");
            let r40=std::env::var("Q624_CX_R40").as_deref()==Ok("1") && std::env::var("Q624_CX_R40_TRADE").as_deref()==Ok("1");
            let r41=std::env::var("Q624_CX_R41").as_deref()==Ok("1") && std::env::var("Q624_CX_R41_TRADE").as_deref()==Ok("1");
            let r42=std::env::var("Q624_CX_R42").as_deref()==Ok("1") && std::env::var("Q624_CX_R42_TRADE").as_deref()==Ok("1");
            let r43=std::env::var("Q624_CX_R43").as_deref()==Ok("1") && std::env::var("Q624_CX_R43_TRADE").as_deref()==Ok("1");
            (ladder||enabled||r14||r17||r18||r19||r20||r21||r22||r23||r24||r25||r26||r27||r28||r29||r30||r31||r32||r33||r34||r35||r36||r37||r38||r40||r41||r42||r43).then(||Self{r43,r42,r41,r40,r38,r37,r36,r35,r34,r33,r32,r31,r30,r29,r28,r27,r26,r25,r24,r23,r22,r21,r20,r19,r18,r17,ladder,enabled,trade,r14,trade14,r15,..Self::default()})
        }
        pub(super) fn new_q624_prod()->Self {
            Self{r43:true,r42:true,r41:true,r40:true,r38:true,r37:true,r36:true,r35:true,r34:true,r33:true,r32:true,r31:true,r30:true,r29:true,r28:true,r27:true,r26:true,r25:true,r24:true,r23:true,r22:true,r21:true,r20:true,r19:true,r18:true,r17:true,ladder:true,enabled:true,trade:false,r14:true,trade14:true,r15:true,..Self::default()}
        }
        pub(super) fn new_q624_lean()->Self {
            Self{r43:true,r42:true,r41:true,r40:true,r38:true,r35:true,r34:true,ladder:true,enabled:true,trade:false,r14:true,trade14:true,r15:true,..Self::default()}
        }
        pub(super) fn new_q622_ops_first()->Self {
            Self{ladder:true,enabled:true,trade:false,..Self::default()}
        }
        /// ROI-filtered Q=622 Fortress late pass: keeps high-ROI T/op passes (>= 0.5 T/op) and
        /// drops low-ROI op-bloating passes (r34: -0.098 T/op, r41: -0.20 T/op, r35: -0.075 T/op).
        pub(super) fn new_q622_fortress()->Self {
            Self{r43:true,r42:true,r40:true,r38:true,ladder:true,enabled:true,trade:false,r14:true,trade14:true,r15:true,..Self::default()}
        }
        fn sweep(&mut self)->bool {
            let candidates=index(&self.buf);
            let mut start=0;
            let mut temp=Vec::new();
            self.dst.clear();
            for (j,(i,_)) in candidates.iter().enumerate() {
                let i=*i;
                if i<start {continue;}
                let w=&self.buf[i..self.buf.len().min(i+SPAN)];
                if let Some(n)=fuse::<true>(w,&candidates[j..],&mut self.saved,&mut |r|temp.push(r)) {
                    self.dst.extend_from_slice(&self.buf[start..i]);
                    self.dst.extend_from_slice(&temp);
                    temp.clear();
                    start=i+n;
                }
            }
            if start==0 {return false;}
            self.dst.extend_from_slice(&self.buf[start..]);
            std::mem::swap(&mut self.buf,&mut self.dst);
            true
        }
        fn drain(&mut self,emit:&mut impl FnMut(&[Rec])) {
            if self.buf.is_empty() {return;}
            // Reversing is used only for matching and rewriting NCT
            // words. Barriers stay in order in the final forward stream.
            if self.ladder && self.sweep() {
                self.buf.reverse();
                let hit=self.sweep();
                self.buf.reverse();
                if hit {self.sweep();}
            }
            if self.enabled {
                let n=self.buf.len();
                let saved=simplify(&mut self.buf,&mut self.dst,self.trade);
                let delta=n as i64-self.buf.len() as i64;
                assert!(if self.trade {2*delta>=-3*(saved as i64)} else {2*delta>=saved as i64});
                self.t+=saved;
                self.ops+=delta;
            }
            if self.r14 {
                let n=self.buf.len();
                let saved=reduce14(&mut self.buf,&mut self.dst,self.trade14,self.r15);
                let delta=n as i64-self.buf.len() as i64;
                assert!(if self.trade14 {2*delta>=-3*(saved as i64)} else {delta>=0});
                self.t14+=saved;
                self.ops14+=delta;
            }
            if self.r17 {
                let n=self.buf.len();
                self.t17+=reduce17(&mut self.buf,&mut self.dst);
                assert!(n>=self.buf.len());
                self.ops17+=n-self.buf.len();
            }
            if self.r18 {
                let n=self.buf.len();
                self.t18+=reduce18(&mut self.buf,&mut self.dst);
                assert!(n>=self.buf.len());
                self.ops18+=n-self.buf.len();
            }
            if self.r19 {
                let n=self.buf.len();
                self.t19+=reduce19(&mut self.buf,&mut self.dst);
                assert!(n>=self.buf.len());
                self.ops19+=n-self.buf.len();
            }
            if self.r20 {
                let n=self.buf.len();
                self.t20+=carry20::run(&mut self.buf,&mut self.dst);
                assert!(n>=self.buf.len());
                self.ops20+=n-self.buf.len();
            }
            if self.r21 {
                let n=self.buf.len();
                self.t21+=dual21::run(&mut self.buf,&mut self.dst);
                assert!(n>=self.buf.len());
                self.ops21+=n-self.buf.len();
            }
            if self.r22 {
                let n=self.buf.len();
                self.t22+=odd22::run(&mut self.buf,&mut self.dst);
                assert!(n>=self.buf.len());
                self.ops22+=n-self.buf.len();
            }
            if self.r23 {
                let n=self.buf.len();
                self.t23+=red23::run(&mut self.buf,&mut self.dst);
                assert!(n>=self.buf.len());
                self.ops23+=n-self.buf.len();
            }
            if self.r24 {
                let n=self.buf.len();
                self.t24+=red24::run(&mut self.buf,&mut self.dst);
                assert!(n>=self.buf.len());
                self.ops24+=n-self.buf.len();
            }
            if self.r25 || self.r26 {
                // Keep a possible partial word across parent buffer
                // boundaries without shifting any upstream pass.
                self.pending25.append(&mut self.buf);
                std::mem::swap(&mut self.buf,&mut self.pending25);
                let n=self.buf.len();
                let (hold,t,more)=red25::run(&mut self.buf,&mut self.dst,false,self.r25,self.r26);
                self.t26+=more;
                self.t25+=t;
                self.ops25+=n-self.buf.len()-more as usize;
                let send=self.buf.len()-hold;
                self.pending25.extend_from_slice(&self.buf[send..]);
                self.buf.truncate(send);
                if send==0 {return;}
            }
            if self.r27 {
                let (t,ops)=red25::run27(&mut self.buf,&mut self.pending27,&mut self.pending28,false);
                self.t27+=t;self.ops27+=ops;
                if self.buf.is_empty(){return;}
            }
            if self.r28 {
                let (t,ops)=red25::run28(&mut self.buf,&mut self.pending28,false);
                self.t28+=t;self.ops28+=ops;
                if self.buf.is_empty(){return;}
            }
            if self.r29 {
                let (t,ops)=red25::run29(&mut self.buf,&mut self.pending29,false);
                self.t29+=t;self.ops29+=ops;
                if self.buf.is_empty(){return;}
            }
            if self.r30 {
                let (t,ops)=red25::run30(&mut self.buf,&mut self.pending30,false);
                self.t30+=t;self.ops30+=ops;
                if self.buf.is_empty(){return;}
            }
            if self.r31 {
                let (t,ops)=red24::run31(&mut self.buf,&mut self.pending31,false);
                self.t31+=t;self.ops31+=ops;
                if self.buf.is_empty(){return;}
            }
            if self.r32 {
                let (t,ops)=red25::run32(&mut self.buf,&mut self.pending32,false);
                self.t32+=t;self.ops32+=ops;
                if self.buf.is_empty(){return;}
            }
            if self.r33 {
                let (t,ops)=red25::run33(&mut self.buf,&mut self.pending33,false);
                self.t33+=t;self.ops33+=ops;
                if self.buf.is_empty(){return;}
            }
            if self.r34 {
                let (t,ops)=red25::run34(&mut self.buf,&mut self.pending34,false);
                self.t34+=t;self.ops34+=ops;
                if self.buf.is_empty(){return;}
            }
            if self.r35 {
                let (t,ops)=red25::run35(&mut self.buf,&mut self.pending35,false);
                self.t35+=t;self.ops35+=ops;
                if self.buf.is_empty(){return;}
            }
            if self.r36 {
                let (t,ops)=red25::run36(&mut self.buf,&mut self.pending36,false);
                self.t36+=t;self.ops36+=ops;
                if self.buf.is_empty(){return;}
            }
            if self.r37 {
                let (t,ops)=red25::run37(&mut self.buf,&mut self.pending37,false);
                self.t37+=t;self.ops37+=ops;
                if self.buf.is_empty(){return;}
            }
            if self.r38 {
                let (t,ops)=red25::run38(&mut self.buf,&mut self.pending38,false);
                self.t38+=t;self.ops38+=ops;
                if self.buf.is_empty(){return;}
            }
            if self.r40 {
                let (t,ops)=red25::run40(&mut self.buf,&mut self.pending40,false);
                self.t40+=t;self.ops40+=ops;
                if self.buf.is_empty(){return;}
            }
            if self.r41 {
                let (t,ops)=red25::run41(&mut self.buf,&mut self.pending41,false);
                self.t41+=t;self.ops41+=ops;
                if self.buf.is_empty(){return;}
            }
            if self.r42 {
                let (t,ops)=red25::run42(&mut self.buf,&mut self.pending42,false);
                self.t42+=t;self.ops42+=ops;
                if self.buf.is_empty(){return;}
            }
            if self.r43 {
                let (t,ops)=red25::run43(&mut self.buf,&mut self.pending43,false);
                self.t43+=t;self.ops43+=ops;
                if self.buf.is_empty(){return;}
            }
            if self.r34 {red25::account34(&mut self.out,&self.buf);}else{for g in &self.buf {CascadeEngine::account(&mut self.out,g);}}
            emit(&self.buf);
            self.buf.clear();
        }
        pub(super) fn extend(&mut self,mut part:&[Rec],emit:&mut impl FnMut(&[Rec])) {
            while !part.is_empty() {
                let n=part.len().min(BLOCK-self.buf.len());
                self.buf.extend_from_slice(&part[..n]);
                part=&part[n..];
                if self.buf.len()==BLOCK {self.drain(emit);}
            }
        }
        pub(super) fn finish(mut self,st:&mut Stats,emit:&mut impl FnMut(&[Rec])) {
            self.drain(emit);
            if !self.pending25.is_empty() {
                let n=self.pending25.len();
                let (_,t,more)=red25::run(&mut self.pending25,&mut self.dst,true,self.r25,self.r26);
                self.t26+=more;
                self.t25+=t;
                self.ops25+=n-self.pending25.len()-more as usize;
            }
            if self.r27 {
                let (t,ops)=red25::run27(&mut self.pending25,&mut self.pending27,&mut self.pending28,true);
                self.t27+=t;self.ops27+=ops;
            }
            if self.r28 {
                let (t,ops)=red25::run28(&mut self.pending25,&mut self.pending28,true);
                self.t28+=t;self.ops28+=ops;
            }
            if self.r29 {
                let (t,ops)=red25::run29(&mut self.pending25,&mut self.pending29,true);
                self.t29+=t;self.ops29+=ops;
            }
            if self.r30 {
                let (t,ops)=red25::run30(&mut self.pending25,&mut self.pending30,true);
                self.t30+=t;self.ops30+=ops;
            }
            if self.r31 {
                let (t,ops)=red24::run31(&mut self.pending25,&mut self.pending31,true);
                self.t31+=t;self.ops31+=ops;
            }
            if self.r32 {
                let (t,ops)=red25::run32(&mut self.pending25,&mut self.pending32,true);
                self.t32+=t;self.ops32+=ops;
            }
            if self.r33 {
                let (t,ops)=red25::run33(&mut self.pending25,&mut self.pending33,true);
                self.t33+=t;self.ops33+=ops;
            }
            if self.r34 {
                let (t,ops)=red25::run34(&mut self.pending25,&mut self.pending34,true);
                self.t34+=t;self.ops34+=ops;
            }
            if self.r35 {
                let (t,ops)=red25::run35(&mut self.pending25,&mut self.pending35,true);
                self.t35+=t;self.ops35+=ops;
            }
            if self.r36 {
                let (t,ops)=red25::run36(&mut self.pending25,&mut self.pending36,true);
                self.t36+=t;self.ops36+=ops;
            }
            if self.r37 {
                let (t,ops)=red25::run37(&mut self.pending25,&mut self.pending37,true);
                self.t37+=t;self.ops37+=ops;
            }
            if self.r38 {
                let (t,ops)=red25::run38(&mut self.pending25,&mut self.pending38,true);
                self.t38+=t;self.ops38+=ops;
            }
            if self.r40 {
                let (t,ops)=red25::run40(&mut self.pending25,&mut self.pending40,true);
                self.t40+=t;self.ops40+=ops;
            }
            if self.r41 {
                let (t,ops)=red25::run41(&mut self.pending25,&mut self.pending41,true);
                self.t41+=t;self.ops41+=ops;
            }
            if self.r42 {
                let (t,ops)=red25::run42(&mut self.pending25,&mut self.pending42,true);
                self.t42+=t;self.ops42+=ops;
            }
            if self.r43 {
                let (t,ops)=red25::run43(&mut self.pending25,&mut self.pending43,true);
                self.t43+=t;self.ops43+=ops;
            }
            if !self.pending25.is_empty() {
                if self.r34 {red25::account34(&mut self.out,&self.pending25);}else{for g in &self.pending25 {CascadeEngine::account(&mut self.out,g);}}
                emit(&self.pending25);
            }
            let f=self.out;
            assert_eq!((st.depth,st.out_hmr,st.out_ccz),(f.depth,f.out_hmr,f.out_ccz));
            assert_eq!(st.out_ccx,f.out_ccx+self.saved.t+self.t+self.t14+self.t17+self.t18+self.t19+self.t20+self.t21+self.t22+self.t23+self.t24+self.t25+self.t26+self.t27+self.t28+self.t29+self.t30+self.t31+self.t32+self.t33+self.t34+self.t35+self.t36+self.t37+self.t38+self.t40+self.t41+self.t42+self.t43);
            assert_eq!(st.out_ops as i64,(f.out_ops+self.saved.t) as i64+self.ops+self.ops14+(self.ops17+self.ops18+self.ops19+self.ops20+self.ops21+self.ops22+self.ops23+self.ops24+self.ops25+self.t26 as usize+self.ops27+self.ops28+self.ops29+self.ops30+self.ops31+self.ops32+self.ops33) as i64-self.ops34 as i64-self.ops35-self.ops36-self.ops37-self.ops38-self.ops40-self.ops41-self.ops42-self.ops43);
            if self.r43 {eprintln!("cx_r43 saved_t={} added_ops={}",self.t43,self.ops43);}
            if self.r42 {eprintln!("cx_r42 saved_t={} added_ops={}",self.t42,self.ops42);}
            if self.r41 {eprintln!("cx_r41 saved_t={} added_ops={}",self.t41,self.ops41);}
            if self.r40 {eprintln!("cx_r40 saved_t={} added_ops={}",self.t40,self.ops40);}
            if self.r38 {eprintln!("cx_r38 saved_t={} added_ops={}",self.t38,self.ops38);}
            if self.r37 {eprintln!("cx_r37 saved_t={} added_ops={}",self.t37,self.ops37);}
            if self.r36 {eprintln!("cx_r36 saved_t={} added_ops={}",self.t36,self.ops36);}
            if self.r35 {eprintln!("cx_r35 saved_t={} added_ops={}",self.t35,self.ops35);}
            if self.r34 {eprintln!("cx_r34 saved_t={} added_ops={}",self.t34,self.ops34);}
            if self.r33 {eprintln!("cx_r33 saved_t={} saved_ops={}",self.t33,self.ops33);}
            if self.r32 {eprintln!("cx_r32 saved_t={} saved_ops={}",self.t32,self.ops32);}
            if self.r31 {eprintln!("cx_r31 saved_t={} saved_ops={}",self.t31,self.ops31);}
            if self.r30 {eprintln!("cx_r30 saved_t={} saved_ops={}",self.t30,self.ops30);}
            if self.r29 {eprintln!("cx_r29 saved_t={} saved_ops={}",self.t29,self.ops29);}
            if self.r28 {eprintln!("cx_r28 saved_t={} saved_ops={}",self.t28,self.ops28);}
            if self.r27 {eprintln!("cx_r27 saved_t={} saved_ops={}",self.t27,self.ops27);}
            if self.r26 {eprintln!("cx_r26 saved_t={} saved_ops={}",self.t26,self.t26);}
            if self.r25 {eprintln!("cx_r25 saved_t={} saved_ops={}",self.t25,self.ops25);}
            if self.r24 {eprintln!("cx_r24 saved_t={} saved_ops={}",self.t24,self.ops24);}
            if self.r23 {eprintln!("cx_r23 saved_t={} saved_ops={}",self.t23,self.ops23);}
            if self.r22 {eprintln!("cx_r22 saved_t={} saved_ops={}",self.t22,self.ops22);}
            if self.r21 {eprintln!("cx_r21 saved_t={} saved_ops={}",self.t21,self.ops21);}
            if self.r20 {eprintln!("cx_r20 saved_t={} saved_ops={}",self.t20,self.ops20);}
            if self.r19 {eprintln!("cx_r19 saved_t={} saved_ops={}",self.t19,self.ops19);}
            if self.r18 {eprintln!("cx_r18 saved_t={} saved_ops={}",self.t18,self.ops18);}
            if self.r17 {eprintln!("cx_r17 saved_t={} saved_ops={}",self.t17,self.ops17);}
            assert!(f.max_q<=st.max_q);
            st.out_ops=f.out_ops;st.out_ccx=f.out_ccx;
            st.max_q=f.max_q;st.max_bit=f.max_bit;
            if self.r14 {eprintln!("cx_r14_late saved_t={} saved_ops={}",self.t14,self.ops14);}
            if self.enabled {eprintln!("cx_r13 saved_t={} saved_ops={}",self.t,self.ops);}
            eprintln!("cx_r12_late {:?}",self.saved);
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
            6 => g.a < 628,
            8 => g.a < 628 && g.b < 628 && g.a != g.b,
            13 => (g.a < 628) & (g.b < 628) & (g.c < 628)
                & (g.a != g.b) & (g.a != g.c) & (g.b != g.c),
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
            if d>=628 || [self.a,self.u,self.v,self.w].contains(&d) || g[p[0].end]!=add {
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
            6 => g.a < 628,
            8 => g.a < 628 && g.b < 628 && g.a != g.b,
            13 => (g.a < 628) & (g.b < 628) & (g.c < 628)
                & (g.a != g.b) & (g.a != g.c) & (g.b != g.c),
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
        let mut used=[false;628];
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
        controls:Mask,
        tap:usize,
    }
    fn parse(w:&[Rec]) -> Option<Ladder> {
        if w.len()<4 || w[0].kind!=13 || w[1].kind==8 {return None;}
        if w[1].kind==13 && other(w[1],w[0].c).is_some()==other(w[0],w[1].c).is_some() {
            return None;
        }
        let mut read=Mask::default();
        let mut r=[EMPTY;4*MAX];
        let mut l=Ladder{m:0,end:0,ctrl:[NONE;MAX+1],work:[NONE;MAX],flips:[EMPTY;MAX],nx:0,controls:Mask::default(),tap:0};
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
                for &q in &l.ctrl[..=m] {l.controls.mark(q);}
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
            if !written.has(q) && b.controls.has(q) {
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
                    || other.controls.has(q) || q==other.work[other.m-1]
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
        let mut raw=Vec::new();
        // Reverse CCX ordinal. A turn at original j+2 is now
        // represented by rev, plus two relative to the link endpoint.
        const RING:usize=512;
        let mut pos=[0u16;RING];
        let mut rev=0usize;
        let mut next=Rec::x(0,NONE);
        let (mut first,mut second,mut prev)=(0usize,0usize,false);
        for (i,&g) in buf.iter().enumerate().rev() {
            if g.kind!=13 {continue;}
            let r=rev;
            rev+=1;
            pos[r&(RING-1)]=i as u16;
            let up=other(next,g.c).is_some();
            next=g;
            if r>=2 && up!=prev {second=first;first=r;}
            prev=up;
            let h=2*(first-second);
            if second==0 || h>2*(MAX-1) || 2*h>rev || r+2>=second+2*h {continue;}
            if buf[pos[(r-h)&(RING-1)] as usize]!=g {continue;}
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
    fn restored(w:&[Rec],changes:&mut Vec<Change>,list:&[(usize,Ladder)],stat:&mut Saved,emit:&mut impl FnMut(Rec))->Option<usize>{
        let (at,a)=list.first()?;
        if a.end>w.len() || a.m<5 {return None;}
        let mut cursor=1;
        while cursor<list.len() && list[cursor].0<at+a.end {cursor+=1;}
        if cursor==list.len() || list[cursor].0-at+12>w.len() {return None;}
        let mut touched=Mask::default();
        let mut written=Mask::default();
        let mut top=[0u16;628];
        changes.clear();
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
            if need>a.m.min(b.m) || a.ctrl[..=a.m].iter().filter(|&&q|b.controls.has(q)).take(need).count()<need {continue;}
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
        slot:[u8;628],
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
        fn synth(&self,m:&[u16;128],omit:usize,shift:usize,reduce:bool,max_t:usize)->Option<Vec<Rec>> {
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
                    for j in 0..i {
                        let count=1usize<<j;
                        let (done,rest)=sums.split_at_mut(count);
                        for (dst,&x) in rest.iter_mut().zip(done.iter()) {*dst=x^masks[j];}
                    }
                    if let Some(set)=sums[..1<<i].iter().position(|&v|v==masks[i]) {
                        for j in 0..i {if set>>j&1!=0 {mix[j]|=1<<(i-3);}}
                        masks[i]=0;
                    }
                }
            }
            // Invertible row changes preserve nonzero masks.
            if 4+masks[..7].iter().filter(|&&m|m!=0).count()>max_t {return None;}
            // w contains the first corner translation during the v hits.
            for r in &mut mix[..3] {
                if *r&2!=0 {*r^=(path[0] as u8)<<2;}
            }
            let mix_into=|i:usize,q:u16,out:&mut Vec<Rec>|{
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
            // Store both directed gains for each unordered pair. The
            // Hamming distance is symmetric. Max with inverse index
            // breaks ties by earliest destination, then earliest source.
            let mut scores=[[0u16;16];16];
            let mut wt=row.map(u32::count_ones);
            let score=|i,j,w:u32,d:u32| -> u16 {
                ((w.saturating_sub(d) as u16)<<8) | (255-(16*i+j) as u16)
            };
            for i in 0..size {
                for j in 0..i {
                    let d=(row[i]^row[j]).count_ones();
                    scores[i][j]=score(i,j,wt[i],d);
                    scores[j][i]=score(j,i,wt[j],d);
                }
            }
            loop {
                let mut lane=[0u16;16];
                for s in &scores[..size] {
                    for k in 0..16 {lane[k]=lane[k].max(s[k]);}
                }
                let best=lane.into_iter().max().unwrap();
                if best<768 {break;}
                let i=15-(best as usize>>4&15);
                let j=15-(best as usize&15);
                row[i]^=row[j];
                wt[i]=row[i].count_ones();
                for k in 0..size {
                    let d=(row[i]^row[k]).count_ones();
                    scores[i][k]=score(i,k,wt[i],d);
                    scores[k][i]=score(k,i,wt[k],d);
                }
                scores[i][i]=0;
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
                mix_into(i+3,ctrl,&mut ops);
                self.inject(a,ctrl,masks[i+3],&mut ops);
                mix_into(i+3,ctrl,&mut ops);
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
                mix_into(i,v,&mut ops);
                self.inject(a,v,masks[i],&mut ops);
                mix_into(i,v,&mut ops);
            }
            adjust(path[0]^path[2],&mut ops);
            ops.push(Rec::ccx(b,w,v));
            adjust(path[2]^shift,&mut ops);
            ops.push(Rec::x(d,NONE));
            for i in (0..n).rev() {ops.push(ops[i]);}
            Some(ops)
        }
    }

    fn table(w:&[Rec],mid:usize,enabled:bool,stat:&mut Saved,emit:&mut impl FnMut(Rec))->Option<usize>{
        if mid<3 || mid>128 || w[mid].kind!=6 || w[mid+1].kind!=8 {return None;}
        let d=w[mid].a;
        let e=w[mid+1].a;
        let z=w[mid+1].b;
        if d<3 || d>=628 || e!=d-1 || z>=628 || z==d || z==e {return None;}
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
        let mut t=Table{slot:[255;628],labels:[NONE;23],n:0};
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
        for reduce in [false,true] {
            if reduce && !enabled {break;}
            for omit in 0..4 {
            let Some(candidate)=t.synth(&m,omit,shift,reduce,bound.0.min(cost.saturating_sub(1))) else {continue};
            let key=(price(&candidate),candidate.len());
            if key<bound && key.0<cost && key.1<g.len() && (!reduce || key.1<=bound.1+3*(bound.0-key.0)/2) {
                bound=key;
                best=Some(candidate);
            }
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
        enhanced:bool,
        saved:[Saved;3],
        out:Stats,
    }
    impl Pass {
        pub(super) fn new() -> Self {
            Self::with_enhanced(std::env::var("Q624_CX_R12_TABLE").as_deref()==Ok("1"))
        }
        pub(super) fn with_enhanced(enhanced:bool) -> Self {
            Self {interior:false,removed:0,added:0,buf:Vec::with_capacity(BLOCK),previous:EMPTY,enhanced,saved:Default::default(),out:Stats::default()}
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
            let mut changes=Vec::new();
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
                                restored(w,&mut changes,&list[cursor..],&mut self.saved[1],&mut put)
                            });
                        if let Some(n)=n {break 'matched n;}
                    }
                    if anchor<=i {
                        anchor=i+1;
                        while anchor+1<self.buf.len() && self.buf[anchor].kind!=6 {anchor+=1;}
                    }
                    if anchor+1<self.buf.len() && anchor-i<=128 && self.buf[anchor+1].kind==8
                        && (w[0].kind==13 || w[0]==self.buf[anchor+1]) {
                        if let Some(n)=table(w,anchor-i,self.enhanced,&mut self.saved[2],&mut put) {break 'matched n;}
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
            6 => g.a < 628,
            8 => g.a < 628 && g.b < 628 && g.a != g.b,
            13 => g.a < 628 && g.b < 628 && g.c < 628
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
        fn basis13(&self,o:&mut Vec<Rec>) {
            // Low wires visit a basis for the even-weight functions
            // vanishing at zero. Reverse the same path on visit two.
            const STEPS:[(usize,usize,usize);10]=[
                (0,1,3),(2,3,0),(0,1,3),(2,3,0),(1,2,0),
                (0,3,2),(1,3,0),(0,2,1),(1,2,0),(0,3,2)];
            // Index l-1 gives coordinates of low ANF monomial l.
            const COORD:[u16;14]=[1,2,24,4,5708,384,201,8,516,1352,7554,232,9984,129];
            let mut masks=[[0u16;8];14];
            for (l,&bits) in COORD.iter().enumerate() {
                for j in 0..14 {
                    if bits>>j&1!=0 {
                        for h in 0..8 {masks[j][h]^=self.mask[8*(l+1)+h];}
                    }
                }
            }
            let low=&self.x[3..];
            let cross=|m:&[u16],v:u16,first:bool,o:&mut Vec<Rec>| {
                // The second high basis is a+bc, b+ac+bc, c+ab+ac.
                let z=m[3];
                let y=m[5]^z;
                let x=m[6]^y;
                let mut coeff=[x,y,z];
                if first {
                    self.inject(v,NONE,m[0],o);
                    for i in 0..3 {coeff[i]^=m[1<<i];}
                }
                for i in 0..3 {self.inject(self.x[i],v,coeff[i],o);}
                self.inject(self.work[0],v,m[7],o);
            };
            let step=|i:usize|Rec::ccx(self.x[(i+1)%3],self.x[(i+2)%3],self.x[i]);
            let quartic=self.work[1];
            for stage in 0..2 {
                let first=stage==0;
                if !first {
                    for (j,&(a,b,c)) in STEPS.iter().enumerate().rev() {
                        cross(&masks[4+j],low[c],false,o);
                        o.push(Rec::ccx(low[a],low[b],low[c]));
                    }
                }
                cross(&self.mask[..8],NONE,first,o);
                for i in 0..4 {cross(&masks[i],low[i],first,o);}
                // Visit both values of the dirty quartic coordinate
                // with the same high basis. The two visits cancel its offset.
                cross(&self.mask[120..],quartic,first,o);
                self.power(120,quartic,&self.work[2..],o);
                cross(&self.mask[120..],quartic,first,o);
                if first {
                    for (j,&(a,b,c)) in STEPS.iter().enumerate() {
                        o.push(Rec::ccx(low[a],low[b],low[c]));
                        cross(&masks[4+j],low[c],true,o);
                    }
                    self.power(7,self.work[0],low,o);
                    for i in 0..3 {o.push(step(i));}
                } else {
                    for i in (0..3).rev() {o.push(step(i));}
                    self.power(7,self.work[0],low,o);
                }
            }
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
    fn rom(w:&[Rec],trade:bool,r13:bool,s:&mut Saved,emit:&mut impl FnMut(Rec))->Option<usize>{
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
        let mut index=[255u8;628];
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
        if r13 {
            let mut alt=Vec::new();
            let mut prev=Vec::new();
            rom.basis13(&mut alt);
            rom.translate(&mut prev);
            let count=|v:&[Rec]|v.iter().filter(|r|r.kind==13).count();
            if alt.len()<prev.len() && count(&alt)<count(&prev) {
                o.extend(alt);
            } else {o.extend(prev);}
        } else {rom.translate(&mut o);}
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


    // Rotate the output coordinate of one internal multiplication
    // through terminal siblings that share its first factor.
    fn rotate14(a:u16,init:&mut Vec<Rec>,leaf:&[(u16,u16)],basis:&mut Vec<(u16,u16,u16)>,
                mask:impl Fn(u16)->u16)->Option<(u16,u16)> {
        if init.len()<2 || init.len()>5 {return None;}
        let mut choice=None;
        let mut cost=usize::MAX;
        for (idx,&(_,x,y)) in basis.iter().enumerate() {
            let mut piv=[0u16;11];
            let mut k=0;
            for &(_,_,q) in basis.iter() {
                if q==y {continue;}
                let mut v=mask(q);
                for &u in &piv[..k] {v=v.min(v^u);}
                piv[k]=v;k+=1;
            }
            let reduce=|mut v:u16|{for &u in &piv[..k] {v=v.min(v^u);}v};
            let terminal=|r:Rec|!init.iter().any(|&g|other(g,r.c).is_some());
            let effect=|r:Rec| {
                let mut v=mask(r.c);
                for &(q,t) in leaf {if q==r.c {v^=mask(t);}}
                v
            };
            for (i,&r) in init.iter().enumerate() {
                let Some(b)=other(r,x) else {continue};
                if b==a || !terminal(r) {continue;}
                for set in 1usize..1<<init.len() {
                    if set>>i&1!=0 || set.count_ones() as usize>=cost {continue;}
                    let mut v=mask(y)^effect(r);
                    let mut ok=true;
                    for (j,&g) in init.iter().enumerate() {
                        if set>>j&1==0 {continue;}
                        if !terminal(g) || !other(g,b).is_some_and(|z|z!=x && z!=a) {ok=false;break;}
                        v^=effect(g);
                    }
                    if ok && reduce(v)==0 {choice=Some((idx,i,set,b,x,v));cost=set.count_ones() as usize;}
                }
            }
        }
        let (idx,i,set,b,x,v)=choice?;
        let (_,_,y)=basis.remove(idx);
        let mut ops=vec![];
        for (j,&g) in init.iter().enumerate() {
            if j!=i && set>>j&1==0 {ops.push(g);}
        }
        let p=init[i];
        for (j,g) in init.iter().enumerate() {
            if set>>j&1!=0 {ops.push(Rec::cx(p.c,g.c,NONE));}
        }
        let flip=Rec::cx(a,b,NONE);
        ops.extend([flip,p,flip]);
        for (j,&g) in init.iter().enumerate() {
            if set>>j&1==0 {continue;}
            ops.push(Rec::cx(p.c,g.c,NONE));
            let mix=Rec::cx(x,other(g,b)?,NONE);
            ops.extend([mix,g,mix]);
        }
        *init=ops;
        Some((y,v))
    }
    // Three private terminal products share b. Shear both factors
    // independently, then implement the corrected leaf masks using
    // a basis drawn from the original fanout masks.
    // Try alternate tie orders in the linear fanout. A row update
    // m_i ^= m_j is paid for by q_j ^= q_i before the fan and its
    // inverse after the payload. Unmodified masks remain a fallback.
    fn fan17(m:[u16;16],pool:&[u16],dest:&[u16],cap:usize)->Option<(Vec<Rec>,Vec<Rec>)> {
        let mut best=cap;
        let mut found=None;
        for source in [true,false] {
            let mut row=m;
            let mut ops=Vec::new();
            let n=pool.len();
            let mut wt=row.map(u16::count_ones);
            loop {
                let mut top=(1,0);
                let mut pair=(0,0);
                for i in 0..n {
                    if wt[i]<2 {continue;}
                    for j in 0..n {
                        if i==j || wt[j]<2 {continue;}
                        let w=(row[i]^row[j]).count_ones();
                        let gain=wt[i].saturating_sub(w);
                        if gain<2 || gain<top.0 {continue;}
                        let tie=if source {wt[j]} else {wt[i]};
                        if (gain,tie)>top {top=(gain,tie);pair=(i,j);}
                    }
                }
                if top.0<2 {break;}
                let (i,j)=pair;
                row[i]^=row[j];
                wt[i]=row[i].count_ones();
                ops.push(Rec::cx(pool[i],pool[j],NONE));
            }
            let cost=ops.len()+wt.iter().sum::<u32>() as usize;
            if cost>=best {continue;}
            let mut lines=Vec::new();
            for i in 0..n {
                while row[i]!=0 {
                    lines.push(Rec::cx(pool[i],dest[row[i].trailing_zeros() as usize],NONE));
                    row[i]&=row[i]-1;
                }
            }
            best=cost;
            found=Some((ops,lines));
        }
        found
    }

    fn joint17(w:&[Rec],mask:impl Fn(u16)->u16,limit:usize)->Option<(usize,Vec<Rec>)> {
        let a=w[0].a;
        let b=w[0].b;
        let c=other(w[1],a)?;
        let d=other(w[4],a)?;
        let z=w[7].c;
        let x=[b,c,d,z,w[2].c,w[5].c,w[9].c];
        let y=[0,1,4,8,3,6,10].map(|i|w[i].c);
        let mut used=Mask::default();
        for q in [a].into_iter().chain(x).chain(y) {if !used.fresh(q) {return None;}}
        for i in 0..7 {
            if w[[0,1,4,8,3,6,10][i]]!=Rec::ccx(a,x[i],y[i]) {return None;}
        }
        if w[7]!=Rec::ccx(c,d,z) {return None;}
        for i in 0..3 {if w[[2,5,9][i]]!=Rec::ccx(b,x[1+i],x[4+i]) {return None;}}
        let base=y.map(&mask);
        let effect=[0,1,2].map(|i|mask(x[i+4])^base[i+4]);
        let mut best=(limit,usize::MAX);
        let mut answer=None;
        for flags in 1usize..64 {
            let mut f=base;
            for i in 0..3 {
                if flags>>i&1!=0 {f[0]^=effect[i];}
                if flags>>(i+3)&1!=0 {f[1+i]^=effect[i];}
            }
            let mut span=[0u16;7];
            let mut r=0;
            for mut v in f {
                for &p in &span[..r] {v=v.min(v^p);}
                if v!=0 {span[r]=v;r+=1;}
            }
            if r>=limit || r>best.0 {continue;}
            let mut piv=[(0u16,0u8);7];
            let mut n=0;
            for (i,&m) in base.iter().enumerate() {
                if span[..r].iter().fold(m,|v,&p|v.min(v^p))!=0 {continue;}
                let (mut v,mut h)=(m,1u8<<i);
                for &(p,k) in &piv[..n] {if v^p<v {v^=p;h^=k;}}
                if v!=0 {piv[n]=(v,h);n+=1;}
            }
            if n!=r {continue;}
            let mut mix=[0u8;7];
            for (i,&m) in f.iter().enumerate() {
                let (mut v,mut h)=(m,0u8);
                for &(p,k) in &piv[..n] {if v^p<v {v^=p;h^=k;}}
                if v!=0 {return None;}
                for j in 0..7 {mix[j]|=((h>>j)&1)<<i;}
            }
            let mut ops=Vec::with_capacity(40);
            ops.push(w[7]);
            for i in 0..3 {
                let l=flags>>i&1!=0;
                let k=flags>>(3+i)&1!=0;
                let u=Rec::cx(a,x[1+i],NONE);
                let v=Rec::cx(a,b,NONE);
                if l {ops.push(u);}
                if k {ops.push(v);}
                ops.push(w[[2,5,9][i]]);
                if k {ops.push(v);}
                if l {ops.push(u);}
                if l && k {ops.push(Rec::cx(a,x[i+4],NONE));}
            }
            for (i,&set) in mix.iter().enumerate() {
                if set==0 {continue;}
                let j=set.trailing_zeros() as usize;
                let start=ops.len();
                for k in j+1..7 {if set>>k&1!=0 {ops.push(Rec::cx(x[k],x[j],NONE));}}
                let end=ops.len();
                ops.push(Rec::ccx(a,x[j],y[i]));
                for k in (start..end).rev() {ops.push(ops[k]);}
            }
            if (r,ops.len())<best {best=(r,ops.len());answer=Some((r,ops));}
        }
        answer
    }

    // Reversible table load, intervening payload, identical unload.
    // Group leaves that share a control and reduce their fanout masks
    // to a basis. Input and work labels are private across the payload.
    fn rank_table(w:&[Rec],trade:bool,r14:bool,r17:bool,s:&mut Saved,emit:&mut impl FnMut(Rec))->Option<usize>{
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
        let rotate=basis.len()==leaf.len() && r14;
        let trade=trade && !rotate;
        let correction=if rotate {
            rotate14(a,&mut init,&leaf,&mut basis,|q|masks[pool[..m].iter().position(|&v|v==q).unwrap()])
        } else {correction};
        let joint=r17;
        if !joint && basis.len()==leaf.len() {return None;}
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
        let prefix=init.len();
        let masks_before=masks;
        let size=m;
        // Store both directed gains for each unordered pair. The
        // Hamming distance is symmetric. Max with inverse index
        // breaks ties by earliest destination, then earliest source.
        let mut scores=[[0u16;16];16];
        let mut wt=masks.map(u16::count_ones);
        let score=|i,j,w:u32,d:u32| -> u16 {
            ((w.saturating_sub(d) as u16)<<8) | (255-(16*i+j) as u16)
        };
        for i in 0..size {
            for j in 0..i {
                let d=(masks[i]^masks[j]).count_ones();
                scores[i][j]=score(i,j,wt[i],d);
                scores[j][i]=score(j,i,wt[j],d);
            }
        }
        loop {
            let mut lane=[0u16;16];
            for s in &scores[..size] {
                for k in 0..16 {lane[k]=lane[k].max(s[k]);}
            }
            let best=lane.into_iter().max().unwrap();
            if best<512 {break;}
            let i=15-(best as usize>>4&15);
            let j=15-(best as usize&15);
            masks[i]^=masks[j];
            wt[i]=masks[i].count_ones();
            for k in 0..size {
                let d=(masks[i]^masks[k]).count_ones();
                scores[i][k]=score(i,k,wt[i],d);
                scores[k][i]=score(k,i,wt[k],d);
            }
            scores[i][i]=0;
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
        let mut saved=2*(leaf.len()-basis.len());
        // Restrict the costlier joint search to prefixes already
        // paying at least six linear gates in the rank solution.
        if joint && leaf.len()==7 && prefix+saved/2>=17 {
            let old=init.len()+lines.len();
            if let Some((r,mut word))=joint17(w,|q|masks_before[pool[..m].iter().position(|&v|v==q).unwrap()],basis.len()) {
                // Reprice the fan only for a lower-rank proposal.
                // Favor heavier source or destination masks at a tie.
                if let Some((ops,new))=fan17(masks_before,&pool[..m],&dest[..n],old-prefix) {
                    init.truncate(prefix);
                    init.extend(ops);
                    lines=new;
                }
                let new=init.len()-prefix+word.len()+lines.len();
                if new<j && (saved==0 || new<=old) {
                    word.extend_from_slice(&init[prefix..]);
                    init=word;
                    saved=2*(7-r);
                }
            }
        }
        if saved==0 {return None;}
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
        slot:[u8;628],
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
        // Change either input of each product along the path by a.
        // A change on v affects the suffix of both v and a*v masks.
        fn rotate15(m:&mut [u16;16],path:[usize;3])->Option<(usize,usize)> {
            let mut gains=[0u16;8];
            let mut suffix=0;
            for i in (0..3).rev() {
                suffix^=m[i]^m[13+i];
                gains[1<<i]=suffix;
            }
            for i in [3usize,5,6,7] {gains[i]=gains[i&(i-1)]^gains[1<<i.trailing_zeros()];}
            let mut best=None;
            let mut score=(8,99u32);
            for left in 0usize..8 {
                let mut ctr=[m[4],m[5],m[6]];
                if left&1!=0 {
                    ctr[0]^=gains[1];
                    if path[0]&1!=0 {ctr[1]^=gains[1];}
                    if path[0]&2!=0 {ctr[2]^=gains[1];}
                }
                for i in 1..3 {
                    if left>>i&1!=0 {ctr[path[i]^path[i-1]]^=gains[1<<i];}
                }
                let mut piv=[0;6];
                let mut n=0;
                for mut q in [m[0],m[1],m[2]].into_iter().chain(ctr) {
                    for &h in &piv[..n] {q=q.min(q^h);}
                    if q!=0 {piv[n]=q;n+=1;}
                }
                for right in 0usize..8 {
                    let mut q=m[3]^gains[right];
                    for &h in &piv[..n] {q=q.min(q^h);}
                    let key=(n+usize::from(q!=0),left.count_ones()+right.count_ones());
                    if key<score {
                        score=key;
                        best=Some((left,right,ctr));
                    }
                }
            }
            let (l,r,c)=best?;
            if l|r==0 {return None;}
            m[4..7].copy_from_slice(&c);
            m[3]^=gains[r];
            m[7]^=gains[l&r];
            Some((l,r))
        }
        fn synth(&self,m:&[u16;128],omit:usize,reduce:bool,rotate:bool,max_t:usize)->Option<Vec<Rec>> {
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
            let (left,right)=if rotate {
                Self::rotate15(&mut masks,path)?
            } else {(0,0)};
            // Absorb dependent masks into linear changes of the
            // second factor of earlier products with the same a.
            let mut mix=[0u8;7];
            if reduce {
                for i in 3..7 {
                    if masks[i]==0 {continue;}
                    // Visit subsets in the same numerical order.
                    let mut sums=[0u16;64];
                    for j in 0..i {
                        let count=1usize<<j;
                        let (done,rest)=sums.split_at_mut(count);
                        for (dst,&x) in rest.iter_mut().zip(done.iter()) {*dst=x^masks[j];}
                    }
                    if let Some(set)=sums[..1<<i].iter().position(|&v|v==masks[i]) {
                        for j in 0..i {if set>>j&1!=0 {mix[j]|=1<<(i-3);}}
                        masks[i]=0;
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
            if reduce && !rotate && mix==[0;7] {return None;}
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
            // Store both directed gains for each unordered pair. The
            // Hamming distance is symmetric. Max with inverse index
            // breaks ties by earliest destination, then earliest source.
            let mut scores=[[0u16;16];16];
            let mut wt=row.map(u32::count_ones);
            let score=|i,j,w:u32,d:u32| -> u16 {
                ((w.saturating_sub(d) as u16)<<8) | (255-(16*i+j) as u16)
            };
            for i in 0..size {
                for j in 0..i {
                    let d=(row[i]^row[j]).count_ones();
                    scores[i][j]=score(i,j,wt[i],d);
                    scores[j][i]=score(j,i,wt[j],d);
                }
            }
            loop {
                let mut lane=[0u16;16];
                for s in &scores[..size] {
                    for k in 0..16 {lane[k]=lane[k].max(s[k]);}
                }
                let best=lane.into_iter().max().unwrap();
                if best<768 {break;}
                let i=15-(best as usize>>4&15);
                let j=15-(best as usize&15);
                row[i]^=row[j];
                wt[i]=row[i].count_ones();
                for k in 0..size {
                    let d=(row[i]^row[k]).count_ones();
                    scores[i][k]=score(i,k,wt[i],d);
                    scores[k][i]=score(k,i,wt[k],d);
                }
                scores[i][i]=0;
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
            let edge=|i:usize,x:u16,ops:&mut Vec<Rec>| {
                let l=left>>i&1!=0;
                let r=right>>i&1!=0;
                let f=Rec::cx(a,b,NONE);
                let g=Rec::cx(a,x,NONE);
                if l {ops.push(f);}
                if r {ops.push(g);}
                ops.push(Rec::ccx(b,x,v));
                if r {ops.push(g);}
                if l {ops.push(f);}
            };
            adjust(path[0],&mut ops);
            edge(0,w,&mut ops);
            adjust(path[0],&mut ops);
            for i in 0..3 {
                if i>0 {
                    let ctrl=if path[i]^path[i-1]==1 {d} else {e};
                    edge(i,ctrl,&mut ops);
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
    fn corner(w:&[Rec],trade:bool,allow:bool,s:&mut Saved,emit:&mut impl FnMut(Rec))->Option<usize>{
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
        let mut t=Table{slot:[255;628],labels:[NONE;23],n:0};
        for q in core {if q>=628 {return None;} t.index(q)?;}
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
        for pass in 0..12 {
            let rotate=pass>=8;
            let omit=if rotate {pass-8} else {pass/2};
            let reduce=rotate || pass%2==1;
            if rotate && !allow {break;}
            let Some(candidate)=t.synth(&m,omit,reduce,rotate,cost.saturating_sub(1).min(bound.0)/2) else {continue};
            let key=(2*price(&candidate),2*candidate.len()+2);
            if key>=bound || key.0>=cost {continue;}
            if rotate && bound.0<cost && key.1>bound.1 {continue;}
            if key.1>=both.len() && (!trade || 2*(key.1-both.len())>3*(cost-key.0)) {continue;}
            let check=t.signature(&candidate)?;
            if check[7..]!=sig[7..] || check[..7].iter().any(|r|r.linear!=0) {continue;}
            bound=key;
            best=Some(candidate);
        }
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

    fn select(w:&[Rec],trade:bool,r14:bool,r15:bool,r17:bool,possible:bool,s:&mut [Saved;7],emit:&mut impl FnMut(Rec))->Option<usize>{
        if w.len()<2 {return None;}
        if w[1].kind==6 {
            if let Some(n)=fold_carry(w,&mut s[3],emit){return Some(n);}
        }
        if w[1].kind==8 && w[0].b==w[0].a+1 {
            if let Some(n)=corner(w,trade,r15,&mut s[6],emit) {return Some(n);}
        }
        if w[1].kind==13 {
            if other(w[1],w[0].a).is_some() {
                if let Some(n)=rank_table(w,trade,r14,r17,&mut s[4],emit) {return Some(n);}
            }
            if trade && w.len()>=23 && w[0]==w[2] {
                if let Some(n)=ripple(w,&mut s[0],emit){return Some(n);}
            }
            if w[0].a==w[1].a && w[0].b==w[1].b {
                if let Some(n)=fan(w,trade,&mut s[1],emit){return Some(n);}
            }
        }
        if possible {pair(w,trade,&mut s[2],emit)} else {None}
    }

    pub(super) struct Pass {
        pub(super) interior:bool,
        removed:u64, added:u64,
        buf:Vec<Rec>,
        trade:bool,
        r13:bool,
        r14:bool,
        r15:bool,
        r17:bool,
        saved:[Saved;7],
        out:Stats,
    }
    impl Pass {
        pub(super) fn new() -> Self {
            Self {
                interior:false,removed:0,added:0,buf:Vec::with_capacity(BLOCK),
                trade:std::env::var("Q624_CX_R9_TRADE").as_deref()==Ok("1"),
                r13:std::env::var("Q624_CX_R13").as_deref()==Ok("1"),
                r14:std::env::var("Q624_CX_R14").as_deref()==Ok("1"),
                r15:std::env::var("Q624_CX_R15").as_deref()==Ok("1"),
                r17:std::env::var("Q624_CX_R17").as_deref()==Ok("1"),
                saved:Default::default(),out:Stats::default(),
            }
        }
        pub(super) fn new_q624_prod() -> Self {
            Self {
                interior:false,removed:0,added:0,buf:Vec::with_capacity(BLOCK),
                trade:true,r13:true,r14:true,r15:true,r17:true,
                saved:Default::default(),out:Stats::default(),
            }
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
            // The 64-row trade search needs a later control pair
            // or target/control pair. A toggle at 63 can end at 72.
            let mut possible=[true;BLOCK];
            if self.trade {
                let mut next=[u16::MAX;4096];
                let hash=|x:u16,y:u16| (x as usize*137^y as usize)&4095;
                for (j,g) in self.buf.iter().enumerate().rev() {
                    if g.kind!=13 {continue;}
                    let (a,b,c)=(hash(g.a,g.b),hash(g.c,g.a),hash(g.c,g.b));
                    possible[j]=next[a].min(next[b]).min(next[c])<=j as u16+72;
                    next[a]=j as u16;next[b]=j as u16;next[c]=j as u16;
                }
            }
            let mut i=0;
            while i<stop {
                let mut put=|g:Rec|scratch.push(g);
                let w=&self.buf[i..self.buf.len().min(i+SPAN)];
                let take='matched: {
                    if w[0].kind==13 && valid(w[0]) {
                        if let Some(n)=select(w,self.trade,self.r14,self.r15,self.r17,possible[i],&mut self.saved,&mut put) {break 'matched n;}
                    }
                    if matches!(w[0].kind,6|8) && w.len()>=960 && matches!(w[1].kind,6|8) && matches!(w[2].kind,6|8) {
                        if let Some(n)=rom(w,self.trade,self.r13,&mut self.saved[5],&mut put) {break 'matched n;}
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
            6 => g.a < 628,
            8 => g.a < 628 && g.b < 628 && g.a != g.b,
            13 => g.a < 628 && g.b < 628 && g.c < 628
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
        let mut used=[false;628];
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
        pub(super) interior:bool,
        removed:u64, added:u64,
        buf:Vec<Rec>,
        trade:bool,
        saved:[Saved;2],
        out:Stats,
    }
    impl Pass {
        pub(super) fn new() -> Self {
            Self::with_trade(std::env::var("Q624_CX_R10_TRADE").as_deref()==Ok("1"))
        }
        pub(super) fn with_trade(trade:bool) -> Self {
            Self {interior:false,removed:0,added:0,buf:Vec::with_capacity(BLOCK),trade,saved:Default::default(),out:Stats::default()}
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
            if self.interior {f.out_ccx=st.out_ccx-self.removed+self.added;}
            else {assert_eq!((st.depth,st.out_hmr,st.out_ccz),(f.depth,f.out_hmr,f.out_ccz));}
            assert_eq!(st.out_ops as i64,f.out_ops as i64+ops);
            assert_eq!(st.out_ccx,f.out_ccx+t);
            eprintln!("cx_r10 [bridge, outer] {:?}",self.saved);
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

// Optional R11 pair reduction. Every gate in the matched word
// is an involution, so a reverse sweep uses the same matcher.
mod cx_pairs {
    use super::{Rec,Stats,CascadeEngine,NONE};
    const BLOCK:usize=8192;
    const LIMIT:usize=1024;
    fn valid(g:Rec)->bool {
        g.cond==NONE && g.a<628 && match g.kind {
            6=>true,
            8=>g.b<628 && g.a!=g.b,
            13=>g.b<628 && g.c<628 && g.a<g.b && g.a!=g.c && g.b!=g.c,
            _=>false
        }
    }
    // At the current cut, the transported pulse is either:
    //   (x + u)*y on t, u absent, 1 or one unchanged bit, or
    //   a*b on t and a small symmetric difference of CX targets.
    fn oriented<const REV:bool>(w:&[Rec],trade:bool,out:&mut Vec<Rec>)->Option<(usize,u64,u64)> {
        let at=|i:usize| w[if REV {w.len()-1-i} else {i}];
        let p=at(0);
        let gap=|out:&mut Vec<Rec>,j:usize| {
            if REV {out.extend(w[w.len()-j..w.len()-1].iter().rev().copied());}
            else {out.extend_from_slice(&w[1..j]);}
        };
        let (a,b,t)=(p.a,p.b,p.c);
        let mut fan=[NONE;16];
        let mut n=0;
        let mut add=None;
        for j in 1..w.len().min(LIMIT) {
            let g=at(j);
            if !valid(g) {break;}
            let (x,y,z)=(g.a,g.b,g.c);
            if g.kind==13 {
                if g==p && n<=1 {
                    gap(out,j);
                    if let Some((v,u))=add {
                        let h=if u==NONE || u==v {Rec::cx(v,t,NONE)} else {Rec::ccx(u,v,t)};
                        out.push(h);
                        return Some((j+1,if h.kind==13 {1} else {2},u64::from(h.kind==8)));
                    }
                    if n==0 {return Some((j+1,2,0));}
                    out.push(Rec::ccx(a,b,fan[0]));
                    return Some((j+1,1,0));
                } else if add.is_none() && n==0 && trade {
                    let bridge=if x==a && y==b {Some(Rec::cx(t,z,NONE))}
                        else if t==z && x==a {Some(Rec::cx(y,b,NONE))}
                        else if t==z && y==a {Some(Rec::cx(x,b,NONE))}
                        else if t==z && x==b {Some(Rec::cx(y,a,NONE))}
                        else if t==z && y==b {Some(Rec::cx(x,a,NONE))}
                        else {None};
                    if let Some(h)=bridge {
                        gap(out,j);
                        out.extend([h,p,h]);
                        return Some((j+1,1,2));
                    }
                }
                if z==a || z==b || x==t || y==t || add.is_some_and(|(_,q)|z==q)
                    || fan[..n].contains(&x) || fan[..n].contains(&y) {break;}
            } else {
                let dest=if g.kind==6 {x} else {y};
                if dest==a || dest==b {
                    if n!=0 || g.kind==8 && x==t {break;}
                    let change=(if dest==a {b} else {a},if g.kind==6 {NONE} else {x});
                    if add==Some(change) {add=None;}
                    else if add.is_none() {add=Some(change);}
                    else {break;}
                } else if add.is_some_and(|(_,q)|dest==q) {break;}
                else if g.kind==8 && (x==t || fan[..n].contains(&x)) {
                    if add.is_some() || y==t {break;}
                    if let Some(i)=fan[..n].iter().position(|&q|q==y) {
                        n-=1;fan[i]=fan[n];
                    } else {
                        if n==fan.len() {break;}
                        fan[n]=y;n+=1;
                    }
                }
            }
        }
        None
    }
    #[derive(Default)]
    pub(super) struct Pass {
        pub(super) interior:bool, buf:Vec<Rec>, work:Vec<Rec>, trade:bool, out:Stats, t:u64, linear:u64,
    }
    impl Pass {
        pub(super) fn new()->Self {
            Self::with_trade(std::env::var("Q624_CX_R11_PAIRS_TRADE").as_deref()==Ok("1"))
        }
        pub(super) fn with_trade(trade:bool)->Self {
            Self {trade,
                  buf:Vec::with_capacity(BLOCK),work:Vec::with_capacity(BLOCK),..Self::default()}
        }
        fn sweep<const REV:bool>(&mut self) {
            // The scan and the oriented matcher both see the unmodified
            // input. All indices below are distances in the scan direction.
            let len=self.buf.len();
            let mut same=[u16::MAX;8192];
            let mut bridge=[u16::MAX;4096];
            let mut write=[u16::MAX;628];
            let mut read=[u16::MAX;628];
            let mut linear=[u16::MAX;628];
            let mut cutoff=[u16::MAX;628];
            let mut barrier=u16::MAX;
            let mut positions=Vec::new();
            let hash=|a:usize,b:usize| (a*137^b)&4095;
            for j in (0..len).rev() {
                let i=j as u16;
                let g=self.buf[if REV {len-1-j} else {j}];
                if !valid(g) {barrier=i;continue;}
                if g.kind!=13 {
                    if self.trade {
                        let q=if g.kind==6 {g.a} else {g.b} as usize;
                        // A bridge requires the pending add to be cleared.
                        // Only the identical next write on q can clear it.
                        let k=linear[q] as usize;
                        if k>=len || self.buf[if REV {len-1-k} else {k}]!=g {cutoff[q]=i;} else {cutoff[q]=u16::MAX;}
                        linear[q]=i;
                    }
                    continue;
                }
                let (a,b,t)=(g.a as usize,g.b as usize,g.c as usize);
                let stop=write[a].min(write[b]).min(read[t]).min(barrier).min(i+LIMIT as u16);
                let h=(a*263^b*37^t)&8191;
                let mut possible=same[h]<stop;
                same[h]=i;
                if self.trade {
                    let (x,y,z)=(hash(a,b),hash(t,a),hash(t,b));
                    possible|=bridge[x].min(bridge[y]).min(bridge[z])<stop.min(cutoff[a]).min(cutoff[b]);
                    bridge[x]=i;bridge[y]=i;bridge[z]=i;
                }
                if possible {positions.push(j);}
                write[t]=i;
                read[a]=i;read[b]=i;
            }
            self.work.clear();
            let mut start=0;
            let mut temp=Vec::new();
            for i in positions.into_iter().rev() {
                if i<start {continue;}
                let slice=if REV {&self.buf[..len-i]} else {&self.buf[i..]};
                if let Some((take,t,linear))=oriented::<REV>(slice,self.trade,&mut temp) {
                    if REV {
                        self.work.extend(self.buf[len-i..len-start].iter().rev().copied());
                    } else {
                        self.work.extend_from_slice(&self.buf[start..i]);
                    }
                    self.work.extend_from_slice(&temp);
                    temp.clear();
                    start=i+take;
                    self.t+=t;self.linear+=linear;
                }
            }
            if start!=0 {
                if REV {
                    self.work.extend(self.buf[..len-start].iter().rev().copied());
                    self.work.reverse();
                } else {self.work.extend_from_slice(&self.buf[start..]);}
                std::mem::swap(&mut self.work,&mut self.buf);
            }
        }
        fn drain(&mut self,emit:&mut impl FnMut(&[Rec])) {
            if self.buf.is_empty() {return;}
            self.sweep::<true>();
            self.sweep::<false>();
            if self.interior {self.out.out_ops+=self.buf.len() as u64;}
            else {for r in &self.buf {CascadeEngine::account(&mut self.out,r);}}
            emit(&self.buf);
            self.buf.clear();
        }
        pub(super) fn extend(&mut self,mut part:&[Rec],emit:&mut impl FnMut(&[Rec])) {
            while !part.is_empty() {
                let n=part.len().min(BLOCK-self.buf.len());
                self.buf.extend_from_slice(&part[..n]);
                part=&part[n..];
                if self.buf.len()==BLOCK {self.drain(emit);}
            }
        }
        pub(super) fn finish(mut self,st:&mut Stats,emit:&mut impl FnMut(&[Rec])) {
            self.drain(emit);
            let mut f=self.out;
            if self.interior {
                f.out_ccx=st.out_ccx-self.t;
                f.depth=st.depth;f.out_hmr=st.out_hmr;f.out_ccz=st.out_ccz;
            }
            assert_eq!((st.depth,st.out_hmr,st.out_ccz),(f.depth,f.out_hmr,f.out_ccz));
            assert_eq!(st.out_ccx,f.out_ccx+self.t);
            assert_eq!(st.out_ops+self.linear,f.out_ops+self.t);
            assert!(self.linear<=2*self.t && (self.trade || self.t==0 || self.linear<self.t));
            st.out_ops=f.out_ops;st.out_ccx=f.out_ccx;
            if !self.interior {st.max_q=f.max_q;st.max_bit=f.max_bit;}
            eprintln!("cx_pairs saved_t={} added_linear={}",self.t,self.linear);
        }
    }
}

// Optional one- or two-worker pipeline. Only owned records and pass state
// cross the thread boundary. The user callback stays on the caller.
mod cx_pipeline {
    use super::*;
    use std::sync::{mpsc,Mutex};
    const BATCH:usize=8192;
    const DEPTH:usize=4;
    pub(super) struct Tail {
        pub(super) r5: Option<cx_r5::Pass>,
        pub(super) r6: Option<cx_r6::Pass>,
        pub(super) r7: Option<cx_r7::Pass>,
        pub(super) r8: Option<cx_r8::Pass>,
        pub(super) r9: Option<cx_r9::Pass>,
        pub(super) r10: Option<cx_r10::Pass>,
        pub(super) pairs:Option<cx_pairs::Pass>,
        pub(super) late:Option<cx_r6::Late>,
    }
    impl Tail {
        // Each incoming batch produces one reply, including an empty
        // batch. The caller bounds outstanding work across both stages.
        fn run(mut self,rx:mpsc::Receiver<Message>,tx:mpsc::Sender<Vec<Rec>>,split:bool)
            ->Option<(Stats,Vec<Rec>)> {
            if !split {return self.drive(rx,|v|tx.send(v).is_ok());}
            let back=Tail {
                    r5:None,
                    r6:None,
                    r7:None,
                    r8:None,
                    r9:self.r9.take(),
                    r10:self.r10.take(),
                    pairs:self.pairs.take(),
                    late:self.late.take(),
            };
            std::thread::scope(|scope| {
                let (send,recv)=mpsc::channel();
                let h=std::thread::Builder::new().name("cx-tail".into())
                    .spawn_scoped(scope,move ||back.drive(recv,|v|tx.send(v).is_ok()))
                    .expect("cx-tail worker");
                let head=self.drive(rx,|v|send.send(Message::Rows(v)).is_ok());
                if let Some((stats,last))=head {
                    let _=send.send(Message::End(stats,last));
                }
                drop(send);
                h.join().expect("cx-tail worker failed")
            })
        }
        fn drive(mut self,rx:mpsc::Receiver<Message>,mut reply:impl FnMut(Vec<Rec>)->bool)
            ->Option<(Stats,Vec<Rec>)> {
            let mut output_rows=Vec::new();
            let mut st=loop {
                let (rows,end)=match rx.recv().ok()? {
                    Message::Rows(rows)=>(rows,None),
                    Message::End(stats,rows)=>(rows,Some(stats)),
                };
                {
                    let r5 = &mut self.r5;
                    let r6 = &mut self.r6;
                    let r7 = &mut self.r7;
                    let r8 = &mut self.r8;
                    let r9 = &mut self.r9;
                    let r10 = &mut self.r10;
                    let pairs=&mut self.pairs;
                    let late=&mut self.late;
                    let mut last=|rows:&[Rec]| {output_rows.extend_from_slice(rows);};
                    let mut output=|r:&[Rec]| match late {
                        Some(pass)=>pass.extend(r,&mut last),
                        None=>last(r),
                    };
                    let mut final_r10=|r:&[Rec]| match pairs {
                        Some(pass)=>pass.extend(r,&mut output),
                        None=>output(r),
                    };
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
                    final_r4(&rows);
                }
                if let Some(st)=end {break st;}
                if !reply(std::mem::take(&mut output_rows)) {return None;}
            };
            {
                let r6 = &mut self.r6;
                let r7 = &mut self.r7;
                let r8 = &mut self.r8;
                let r9 = &mut self.r9;
                let r10 = &mut self.r10;
                let pairs=&mut self.pairs;
                let late=&mut self.late;
                let mut last=|rows:&[Rec]| {output_rows.extend_from_slice(rows);};
                let mut output=|r:&[Rec]| match late {
                    Some(pass)=>pass.extend(r,&mut last),
                    None=>last(r),
                };
                let mut final_r10=|r:&[Rec]| match pairs {
                    Some(pass)=>pass.extend(r,&mut output),
                    None=>output(r),
                };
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
                if let Some(pass)=self.pairs {pass.finish(&mut st,&mut output);}
                if let Some(pass)=self.late {pass.finish(&mut st,&mut last);}
            }
            Some((st,output_rows))
        }
    }
    enum Message {Rows(Vec<Rec>),End(Stats,Vec<Rec>)}
    pub(super) struct Pipe {
        tx:Option<mpsc::Sender<Message>>,
        rx:Mutex<mpsc::Receiver<Vec<Rec>>>,
        handle:Option<std::thread::JoinHandle<Option<(Stats,Vec<Rec>)>>>,
        pending:usize,limit:usize,
        buf:Vec<Rec>,
    }
    impl Pipe {
        pub(super) fn new(tail:Tail,split:bool)->Self {
            let (tx,input)=mpsc::channel();
            let (output,rx)=mpsc::channel();
            let handle=std::thread::Builder::new().name("cx-fold".into())
                .spawn(move || tail.run(input,output,split)).expect("cx-fold worker");
            Self{tx:Some(tx),rx:Mutex::new(rx),handle:Some(handle),
                 pending:0,limit:if split {12}else{DEPTH},buf:Vec::with_capacity(BATCH)}
        }
        fn collect(&mut self,emit:&mut impl FnMut(&[Rec])) {
            let rows=self.rx.get_mut().unwrap().recv().expect("cx-fold disconnected");
            self.pending-=1;
            emit(&rows);
            if self.buf.is_empty() && rows.capacity()>=BATCH {
                self.buf=rows;
                self.buf.clear();
            }
        }
        fn submit(&mut self,emit:&mut impl FnMut(&[Rec])) {
            let rows=std::mem::take(&mut self.buf);
            self.tx.as_ref().unwrap().send(Message::Rows(rows)).expect("cx-fold disconnected");
            self.pending+=1;
            if self.pending==self.limit {self.collect(emit);}
            self.buf.reserve(BATCH);
        }
        pub(super) fn extend(&mut self,mut part:&[Rec],emit:&mut impl FnMut(&[Rec])) {
            while !part.is_empty() {
                let n=(BATCH-self.buf.len()).min(part.len());
                self.buf.extend_from_slice(&part[..n]);
                part=&part[n..];
                if self.buf.len()==BATCH {self.submit(emit);}
            }
        }
        pub(super) fn finish(mut self,st:Stats,emit:&mut impl FnMut(&[Rec]))->Stats {
            if !self.buf.is_empty() {self.submit(emit);}
            self.tx.take().unwrap().send(Message::End(st,Vec::new())).expect("cx-fold disconnected");
            while self.pending!=0 {self.collect(emit);}
            let (st,end)=self.handle.take().unwrap().join().expect("cx-fold worker failed").unwrap();
            emit(&end);
            st
        }
    }
    impl Drop for Pipe {
        fn drop(&mut self) {
            self.tx.take();
            if let Some(handle)=self.handle.take() {let _=handle.join();}
        }
    }
}

pub struct OpFoldSink<F: FnMut(&Op)> {
    const_val: [u8; NQ],
    val_stack: Vec<[u8; NQ]>,
    stage_a_killed: u64,
    cold_depth: Option<usize>,
    eng: CascadeEngine,
    r3: Option<cx_r3::Pass>,
    r4: Option<cx_r4::Pass>,
    r5: Option<cx_r5::Pass>,
    r6: Option<cx_r6::Pass>,
    r7: Option<cx_r7::Pass>,
    r8: Option<cx_r8::Pass>,
    r9: Option<cx_r9::Pass>,
    r10: Option<cx_r10::Pass>,
    pairs:Option<cx_pairs::Pass>,
    late:Option<cx_r6::Late>,
    pipe:Option<cx_pipeline::Pipe>,
    sink: F,
}

impl<F: FnMut(&Op)> OpFoldSink<F> {
    pub fn new(sink: F) -> Self {
        let mut fold=Self {
            const_val: [0; NQ],
            val_stack: Vec::new(),
            stage_a_killed: 0,
            cold_depth: Some(0),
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
            pairs:(std::env::var("Q624_CX_R11_PAIRS").as_deref()==Ok("1")).then(cx_pairs::Pass::new),
            late:cx_r6::Late::selected(),
            pipe:None,
            sink,
        };
        // R4..R10 change only X/CX/CCX records. Inner stages can
        // propagate count deltas instead of rescanning unchanged spans.
        // The last enabled stage always recounts and checks the output.
        let mut later=fold.late.is_some();
        if let Some(p)=&mut fold.pairs {p.interior=later;later=true;}
        if let Some(p)=&mut fold.r10 {p.interior=later;later=true;}
        if let Some(p)=&mut fold.r9 {p.interior=later;later=true;}
        if let Some(p)=&mut fold.r8 {p.interior=later;later=true;}
        if let Some(p)=&mut fold.r7 {p.interior=later;later=true;}
        if let Some(p)=&mut fold.r6 {p.interior=later;later=true;}
        if let Some(p)=&mut fold.r5 {p.interior=later;later=true;}
        if let Some(p)=&mut fold.r4 {p.interior=later;later=true;}
        if let Some(p)=&mut fold.r3 {p.interior=p.focused && later;}
        let split=std::env::var("Q624_CX_R16_PIPE").as_deref()==Ok("1");
        if split || std::env::var("Q624_CX_R12_PIPE").as_deref()==Ok("1") {
            fold.pipe=Some(cx_pipeline::Pipe::new(cx_pipeline::Tail {
                r5:fold.r5.take(),
                r6:fold.r6.take(),
                r7:fold.r7.take(),
                r8:fold.r8.take(),
                r9:fold.r9.take(),
                r10:fold.r10.take(),
                pairs:fold.pairs.take(),
                late:fold.late.take(),
            },split));
        }
        fold
    }

    /// Zero-env production Q=624 lean pipelined fold sink: skips 20 dead 0-hit passes
    /// (`r3_focused`, `r7`, `r17..r33`, `r36`, `r37`) and pipelines `r5..late` across two threads
    /// with zero environment reads (leaves `OpFoldSink::new` / Q=625 untouched).
    pub fn new_q624_prod(sink: F) -> Self {
        Self::new_q624_custom(sink, true, true, true, true)
    }

    /// Configurable zero-env Q=624 fold sink for clean ablation and pipelined execution.
    pub fn new_q624_custom(
        sink: F,
        allow_ccz: bool,
        r3_focused: bool,
        skip_dead: bool,
        use_pipe: bool,
    ) -> Self {
        let mut fold = Self {
            const_val: [0; NQ],
            val_stack: Vec::new(),
            stage_a_killed: 0,
            cold_depth: Some(0),
            eng: CascadeEngine::new(DEFAULT_CAP, DEFAULT_KK, allow_ccz),
            r3: if skip_dead && r3_focused { None } else { Some(cx_r3::Pass::with_mode(r3_focused)) },
            r4: Some(cx_r4::Pass::new()),
            r5: Some(cx_r5::Pass::new()),
            r6: Some(cx_r6::Pass::new()),
            r7: if skip_dead { None } else { Some(cx_r7::Pass::new()) },
            r8: Some(cx_r8::Pass::with_enhanced(true)),
            r9: Some(cx_r9::Pass::new_q624_prod()),
            r10: Some(cx_r10::Pass::with_trade(true)),
            pairs: Some(cx_pairs::Pass::with_trade(true)),
            late: Some(if skip_dead { cx_r6::Late::new_q624_lean() } else { cx_r6::Late::new_q624_prod() }),
            pipe: None,
            sink,
        };
        let mut later = fold.late.is_some();
        if let Some(p) = &mut fold.pairs { p.interior = later; later = true; }
        if let Some(p) = &mut fold.r10 { p.interior = later; later = true; }
        if let Some(p) = &mut fold.r9 { p.interior = later; later = true; }
        if let Some(p) = &mut fold.r8 { p.interior = later; later = true; }
        if let Some(p) = &mut fold.r7 { p.interior = later; later = true; }
        if let Some(p) = &mut fold.r6 { p.interior = later; later = true; }
        if let Some(p) = &mut fold.r5 { p.interior = later; later = true; }
        if let Some(p) = &mut fold.r4 { p.interior = later; later = true; }
        if let Some(p) = &mut fold.r3 { p.interior = p.focused && later; }
        if use_pipe {
            fold.pipe = Some(cx_pipeline::Pipe::new(cx_pipeline::Tail {
                r5: fold.r5.take(),
                r6: fold.r6.take(),
                r7: fold.r7.take(),
                r8: fold.r8.take(),
                r9: fold.r9.take(),
                r10: fold.r10.take(),
                pairs: fold.pairs.take(),
                late: fold.late.take(),
            }, true));
        }
        fold
    }

    /// Ops-first `Q = 622` fold sink: retains strictly ops-reducing passes (`r4`, `r5`, `r6`, `r8`,
    /// `r10(no-trade)`, `late(ladder + r13)`).
    pub fn new_q622_ops_first(sink: F) -> Self {
        Self::new_q622_ops_first_ex(sink, true)
    }

    pub fn new_q622_ops_first_ex(sink: F, allow_ccz: bool) -> Self {
        let mut fold = Self {
            const_val: [0; NQ],
            val_stack: Vec::new(),
            stage_a_killed: 0,
            cold_depth: Some(0),
            eng: CascadeEngine::new(DEFAULT_CAP, DEFAULT_KK, allow_ccz),
            r3: None,
            r4: Some(cx_r4::Pass::new()),
            r5: Some(cx_r5::Pass::new()),
            r6: Some(cx_r6::Pass::new()),
            r7: None,
            r8: Some(cx_r8::Pass::with_enhanced(true)),
            r9: None,
            r10: Some(cx_r10::Pass::with_trade(false)),
            pairs: None,
            late: Some(cx_r6::Late::new_q622_ops_first()),
            pipe: None,
            sink,
        };
        let mut later = fold.late.is_some();
        if let Some(p) = &mut fold.r10 { p.interior = later; later = true; }
        if let Some(p) = &mut fold.r8 { p.interior = later; later = true; }
        if let Some(p) = &mut fold.r6 { p.interior = later; later = true; }
        if let Some(p) = &mut fold.r5 { p.interior = later; later = true; }
        if let Some(p) = &mut fold.r4 { p.interior = later; }
        fold
    }

    /// ROI-filtered Q=622 Fortress fold sink (keeps r4..r10 + pairs + high-ROI late, drops dead r3/r7 & low-ROI r34/r41/r35).
    pub fn new_q622_fortress(sink: F, allow_ccz: bool) -> Self {
        let mut fold = Self {
            const_val: [0; NQ],
            val_stack: Vec::new(),
            stage_a_killed: 0,
            cold_depth: Some(0),
            eng: CascadeEngine::new(DEFAULT_CAP, DEFAULT_KK, allow_ccz),
            r3: None,
            r4: Some(cx_r4::Pass::new()),
            r5: Some(cx_r5::Pass::new()),
            r6: Some(cx_r6::Pass::new()),
            r7: None,
            r8: Some(cx_r8::Pass::with_enhanced(true)),
            r9: Some(cx_r9::Pass::new_q624_prod()),
            r10: Some(cx_r10::Pass::with_trade(true)),
            pairs: Some(cx_pairs::Pass::with_trade(true)),
            late: Some(cx_r6::Late::new_q622_fortress()),
            pipe: None,
            sink,
        };
        let mut later = fold.late.is_some();
        if let Some(p) = &mut fold.pairs { p.interior = later; later = true; }
        if let Some(p) = &mut fold.r10 { p.interior = later; later = true; }
        if let Some(p) = &mut fold.r9 { p.interior = later; later = true; }
        if let Some(p) = &mut fold.r8 { p.interior = later; later = true; }
        if let Some(p) = &mut fold.r6 { p.interior = later; later = true; }
        if let Some(p) = &mut fold.r5 { p.interior = later; later = true; }
        if let Some(p) = &mut fold.r4 { p.interior = later; }
        fold.pipe = Some(cx_pipeline::Pipe::new(cx_pipeline::Tail {
            r5: fold.r5.take(),
            r6: fold.r6.take(),
            r7: fold.r7.take(),
            r8: fold.r8.take(),
            r9: fold.r9.take(),
            r10: fold.r10.take(),
            pairs: fold.pairs.take(),
            late: fold.late.take(),
        }, true));
        fold
    }

    /// Lightweight Stage-A + CascadeEngine-only fold sink (for final CCZ/Z/CZ folding after post-fold MBU).
    pub fn new_cascade_only(sink: F, allow_ccz: bool) -> Self {
        Self {
            const_val: [0; NQ],
            val_stack: Vec::new(),
            stage_a_killed: 0,
            cold_depth: Some(0),
            eng: CascadeEngine::new(DEFAULT_CAP, DEFAULT_KK, allow_ccz),
            r3: None,
            r4: None,
            r5: None,
            r6: None,
            r7: None,
            r8: None,
            r9: None,
            r10: None,
            pairs: None,
            late: None,
            pipe: None,
            sink,
        }
    }

    #[inline]
    fn push_rec_iter<I: Iterator<Item = Rec>>(&mut self, iter: I) {
        let sink = &mut self.sink;
        let r3 = &mut self.r3;
        let r4 = &mut self.r4;
        let r5 = &mut self.r5;
        let r6 = &mut self.r6;
        let r7 = &mut self.r7;
        let r8 = &mut self.r8;
        let r9 = &mut self.r9;
        let r10 = &mut self.r10;
        let pairs=&mut self.pairs;
        let late=&mut self.late;
        let mut last=|rows:&[Rec]| {for r in rows {sink(&r.to_op());}};
        let mut output=|r:&[Rec]| match late {
            Some(pass)=>pass.extend(r,&mut last),
            None=>last(r),
        };
        let mut final_r10=|r:&[Rec]| match pairs {
            Some(pass)=>pass.extend(r,&mut output),
            None=>output(r),
        };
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
        let pipe=&mut self.pipe;
        let mut final_r4 = |r:&[Rec]| {
            if let Some(p)=pipe {p.extend(r,&mut final_r5);return;}
            match r5 {
            Some(pass) => pass.extend(r, &mut final_r5),
            None => final_r5(r),
            }
        };
        let mut final_r3 = |r: &[Rec]| match r4 {
            Some(pass) => pass.extend(r, &mut final_r4),
            None => final_r4(r),
        };
        let mut emit = |r: Rec| match r3 {
            Some(pass) => pass.single(r, &mut final_r3),
            None => final_r3(std::slice::from_ref(&r)),
        };
        for rec in iter {
            // Before the first reset every value is Unknown. Save
            // only the nesting count until the first possible constant.
            if let Some(depth)=&mut self.cold_depth {
                if rec.kind!=12 && !(rec.kind==1 && rec.a>=0xF000) {
                    if rec.kind==15 {*depth+=1;}
                    if rec.kind==16 {*depth=depth.checked_sub(1).expect("negative depth");}
                    self.eng.push(rec,&mut emit);
                    continue;
                }
                self.val_stack.resize(*depth,[0;NQ]);
                self.cold_depth=None;
            }
            match stage_a_step(&mut self.const_val, &mut self.val_stack, rec) {
                Some(r) => self.eng.push(r, &mut emit),
                None => self.stage_a_killed += 1,
            }
        }
    }

    pub fn push_rows(&mut self, rows: &[Row]) {
        self.push_rec_iter(rows.iter().map(|&row| Rec::from_row(row)));
    }

    /// Push native `Op`s directly into `OpFoldSink` (losslessly preserving `CCZ` and
    /// classical conditions/registers for multi-pass folding).
    pub fn push_ops(&mut self, ops: &[Op]) {
        self.push_rec_iter(ops.iter().map(|op| {
            Rec::from_op(op).unwrap_or_else(|| {
                panic!("almond_post::OpFoldSink::push_ops: unsupported Op kind {:?}", op.kind)
            })
        }));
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
        let pairs=&mut self.pairs;
        let late=&mut self.late;
        let mut last=|rows:&[Rec]| {for r in rows {sink(&r.to_op());}};
        let mut output=|r:&[Rec]| match late {
            Some(pass)=>pass.extend(r,&mut last),
            None=>last(r),
        };
        let mut final_r10=|r:&[Rec]| match pairs {
            Some(pass)=>pass.extend(r,&mut output),
            None=>output(r),
        };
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
        let pipe=&mut self.pipe;
        let mut final_r4 = |r:&[Rec]| {
            if let Some(p)=pipe {p.extend(r,&mut final_r5);return;}
            match r5 {
            Some(pass) => pass.extend(r, &mut final_r5),
            None => final_r5(r),
            }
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
        if self.eng.compact {self.eng.flat_emit19(self.eng.live,&mut emit);}
        let mut id=self.eng.gh;
        while id!=NIL {
            let rec=self.eng.slots[id as usize].rec;
            self.eng.record_out_stats(&rec);
            emit(rec);
            id=self.eng.slots[id as usize].gn;
        }
        self.eng.retire_storage();
        let mut st = self.eng.stats;
        if let Some(pass) = self.r3 {
            pass.finish_batch(&mut st, &mut final_r3);
        }
        if let Some(pass) = self.r4 {
            pass.finish_batch(&mut st, &mut final_r4);
        }
        if let Some(pipe)=self.pipe {
            st=pipe.finish(st,&mut final_r5);
            st.stage_a_killed=self.stage_a_killed;
            return st;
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
        if let Some(pass)=self.pairs {pass.finish(&mut st,&mut output);}
        if let Some(pass)=self.late {pass.finish(&mut st,&mut last);}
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
