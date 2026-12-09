//! dec3 certified packing, done in process.
//!
//! This is a line-for-line Rust port of `dec3/pack/cert-pack.cpp` (with `algebra.hpp`). The earlier build compiled
//! that helper with `c++` at run time, wrote temporary files beside the build and read `full.edits` from the source
//! tree. The official sandbox for the untrusted build stage allows none of that. The edits table is now embedded with
//! `include_bytes!`, and the packer runs on the in-memory op list. The output is byte-identical to the helper's.
use crate::circuit::{BitId, Op, QubitId, RegisterId};
use std::collections::HashMap;

type U = u32;
type L = u64;
const UU: U = u32::MAX;
const LL: L = u64::MAX;
const NQ: usize = 1260;
const PEAK_CAP: U = 1225;

static EDITS: &[u8] = include_bytes!("dec3/full.edits");

#[derive(Clone, Copy)]
struct Gate {
    k: L,
    b: L,
    a: L,
    t: L,
    bt: L,
    cond: L,
    reg: L,
}

fn to_gate(op: &Op) -> Gate {
    Gate {
        k: op.kind as u32 as L,
        b: op.q_control2.0,
        a: op.q_control1.0,
        t: op.q_target.0,
        bt: op.c_target.0,
        cond: op.c_condition.0,
        reg: op.r_target.0,
    }
}

fn to_op(g: &Gate) -> Op {
    Op {
        kind: crate::ops_io::op_kind_from_u32(g.k as u32).expect("dec3 operation kind"),
        q_control2: QubitId(g.b),
        q_control1: QubitId(g.a),
        q_target: QubitId(g.t),
        c_target: BitId(g.bt),
        c_condition: BitId(g.cond),
        r_target: RegisterId(g.reg),
    }
}

fn rd64(x: &[u8]) -> u64 {
    u64::from_le_bytes(x.try_into().unwrap())
}

struct Edit {
    start: U,
    end: U,
    out: Vec<Gate>,
}

fn read_edits(data: &[u8]) -> Vec<Edit> {
    let mut edits: Vec<Edit> = Vec::new();
    let mut p = 0usize;
    while p + 12 <= data.len() {
        let h0 = U::from_le_bytes(data[p..p + 4].try_into().unwrap());
        let h1 = U::from_le_bytes(data[p + 4..p + 8].try_into().unwrap());
        let h2 = U::from_le_bytes(data[p + 8..p + 12].try_into().unwrap());
        p += 12;
        let mut out = Vec::with_capacity(h2 as usize);
        for _ in 0..h2 {
            let r = &data[p..p + 56];
            out.push(Gate {
                k: rd64(&r[0..8]),
                b: rd64(&r[8..16]),
                a: rd64(&r[16..24]),
                t: rd64(&r[24..32]),
                bt: rd64(&r[32..40]),
                cond: rd64(&r[40..48]),
                reg: rd64(&r[48..56]),
            });
            p += 56;
        }
        assert!(edits.last().map_or(true, |e| e.end <= h0));
        edits.push(Edit { start: h0, end: h1, out });
    }
    edits
}

#[derive(Clone, Copy)]
struct Expr {
    op: u8,
    a: U,
    b: U,
}

struct Algebra {
    e: Vec<Expr>,
    xc: HashMap<u64, U>,
    ac: HashMap<u64, U>,
}

impl Algebra {
    fn new() -> Self {
        Algebra { e: vec![Expr { op: b'c', a: 0, b: 0 }], xc: HashMap::new(), ac: HashMap::new() }
    }
    fn variable(&mut self) -> U {
        self.e.push(Expr { op: b'v', a: 0, b: 0 });
        (self.e.len() as U - 1) * 2
    }
    fn node(&mut self, op: u8, mut a: U, mut b: U) -> U {
        if a > b {
            std::mem::swap(&mut a, &mut b);
        }
        let k = ((a as u64) << 32) | b as u64;
        let found = if op == b'^' { self.xc.get(&k) } else { self.ac.get(&k) };
        if let Some(&id) = found {
            return id;
        }
        let cache = if op == b'^' { &mut self.xc } else { &mut self.ac };
        if cache.len() > 200000 {
            cache.clear();
        }
        self.e.push(Expr { op, a, b });
        let id = (self.e.len() as U - 1) * 2;
        let cache = if op == b'^' { &mut self.xc } else { &mut self.ac };
        cache.insert(k, id);
        id
    }
    fn xor_child(&self, y: U, x: U) -> Option<U> {
        let n = self.e[(y / 2) as usize];
        if n.op == b'^' && (n.a == x || n.b == x) {
            Some(n.a ^ n.b ^ x)
        } else {
            None
        }
    }
    fn xx(&mut self, mut a: U, mut b: U) -> U {
        let par = (a ^ b) & 1;
        a &= !1u32;
        b &= !1u32;
        if a == 0 || a == b {
            return (a ^ b) ^ par;
        }
        if b == 0 {
            return a ^ par;
        }
        if let Some(z) = self.xor_child(a, b) {
            return z ^ par;
        }
        if let Some(z) = self.xor_child(b, a) {
            return z ^ par;
        }
        self.node(b'^', a, b) ^ par
    }
    fn aa(&mut self, a: U, b: U) -> U {
        if a == 0 || b == 0 || a == (b ^ 1) {
            return 0;
        }
        if a == 1 || a == b {
            return b;
        }
        if b == 1 {
            return a;
        }
        self.node(b'&', a, b)
    }
    fn mux(&mut self, guard: U, old: U, val: U) -> U {
        if guard == 0 || old == val {
            return old;
        }
        if guard == 1 {
            return val;
        }
        let x = self.xx(old, val);
        let y = self.aa(guard, x);
        self.xx(old, y)
    }
}

struct Frame {
    before: Box<[U; NQ]>,
    condition: U,
    enclosing: U,
}

pub fn apply(ops: Vec<Op>, div_shift: i64, mul_shift: i64) -> Vec<Op> {
    let cap = PEAK_CAP;
    assert!((512..=1260).contains(&cap));
    let mut edits = read_edits(EDITS);
    if div_shift != 0 || mul_shift != 0 {
        eprintln!("[dec3_pack] shifting edits: div={:+} mul={:+}", div_shift, mul_shift);
        for e in &mut edits {
            let d = if e.start < 6_000_000 { div_shift } else { mul_shift };
            e.start = (e.start as i64 + d) as U;
            e.end = (e.end as i64 + d) as U;
        }
    }
    let n = ops.len();
    let mut prog: Vec<Gate> = Vec::with_capacity(n + 100000);
    let mut j = 0usize;
    let mut i = 0usize;
    while i < n {
        if j < edits.len() && i as U == edits[j].start {
            let e = &edits[j];
            j += 1;
            prog.extend_from_slice(&e.out);
            i = e.end as usize;
        } else {
            prog.push(to_gate(&ops[i]));
            i += 1;
        }
    }
    drop(ops);
    assert_eq!(j, edits.len());
    let mut next: Vec<[U; 3]> = vec![[0; 3]; prog.len()];
    let mut touch: [U; NQ] = [UU; NQ];
    for i in (0..prog.len()).rev() {
        let g = prog[i];
        for (k, q) in [g.b, g.a, g.t].into_iter().enumerate() {
            if q != LL {
                assert!(q < NQ as L);
                next[i][k] = touch[q as usize];
                touch[q as usize] = i as U;
            }
        }
    }
    let mut q: Box<[U; NQ]> = Box::new([0; NQ]);
    let mut phys: [U; NQ] = [UU; NQ];
    let mut logical: [U; NQ] = [UU; NQ];
    for k in 0..cap as usize {
        phys[k] = k as U;
        logical[k] = k as U;
    }
    let mut al = Algebra::new();
    for k in 0..512 {
        q[k] = al.variable();
    }
    let mut bits: Vec<U> = Vec::with_capacity(60000);
    for _ in 0..60000 {
        bits.push(al.variable());
    }
    let mut stack: Vec<Frame> = Vec::new();
    let mut guard: U = 1;
    let mut out: Vec<Op> = Vec::with_capacity(prog.len() + 4096);
    let mut migrations: u64 = 0;
    let mut swaps: u64 = 0;

    fn clean(q: &[U; NQ], stack: &[Frame], k: usize) -> bool {
        if q[k] != 0 {
            return false;
        }
        stack.iter().all(|f| f.before[k] == 0)
    }

    let plen = prog.len();
    for i in 0..plen {
        let g = prog[i];
        // require(w): give logical wire w a physical slot, taken from a proved-clean donor.
        let require = |w: L,
                           phys: &mut [U; NQ],
                           logical: &mut [U; NQ],
                           q: &[U; NQ],
                           stack: &[Frame],
                           touch: &[U; NQ],
                           migrations: &mut u64| {
            let w = w as usize;
            if phys[w] != UU {
                return;
            }
            assert!(clean(q, stack, w));
            let mut best: U = UU;
            for v in 0..NQ as U {
                let vl = v as L;
                if phys[v as usize] == UU || vl == g.t || vl == g.a || vl == g.b || !clean(q, stack, v as usize) {
                    continue;
                }
                if best == UU || touch[best as usize] < touch[v as usize] {
                    best = v;
                }
            }
            if best == UU {
                panic!(
                    "NO_FREE modified_op={} gate={} request={} guard_depth={} cap={} migrations={}",
                    i, g.k, w, stack.len(), cap, migrations
                );
            }
            let id = phys[best as usize];
            logical[id as usize] = w as U;
            phys[best as usize] = UU;
            phys[w] = id;
            *migrations += 1;
        };
        if i == plen - 96 {
            assert!(stack.is_empty());
            for v in 0..512u64 {
                require(v, &mut phys, &mut logical, &q, &stack, &touch, &mut migrations);
            }
            for v in 0..512usize {
                let pa = v as U;
                let pb = phys[v];
                if pa == pb {
                    continue;
                }
                assert!(pa < cap && pb < cap);
                out.push(to_op(&Gate { k: 10, b: LL, a: pa as L, t: pb as L, bt: LL, cond: LL, reg: LL }));
                swaps += 1;
                logical.swap(pa as usize, pb as usize);
                phys[logical[pa as usize] as usize] = pa;
                phys[logical[pb as usize] as usize] = pb;
            }
        }
        let mut physical = g;
        if physical.b != LL {
            require(g.b, &mut phys, &mut logical, &q, &stack, &touch, &mut migrations);
            physical.b = phys[g.b as usize] as L;
        }
        if physical.a != LL {
            require(g.a, &mut phys, &mut logical, &q, &stack, &touch, &mut migrations);
            physical.a = phys[g.a as usize] as L;
        }
        if physical.t != LL {
            require(g.t, &mut phys, &mut logical, &q, &stack, &touch, &mut migrations);
            physical.t = phys[g.t as usize] as L;
        }
        if g.k == 2 && g.t != LL {
            assert_eq!(g.t, physical.t);
        }
        out.push(to_op(&physical));
        for (k, z) in [g.b, g.a, g.t].into_iter().enumerate() {
            if z != LL {
                touch[z as usize] = next[i][k];
            }
        }
        let local = if g.cond == LL { 1 } else { bits[g.cond as usize] };
        let act = al.aa(guard, local);
        match g.k {
            3 => {
                let b = bits[g.bt as usize];
                bits[g.bt as usize] = al.xx(b, act);
            }
            4 | 5 => {
                let b = bits[g.bt as usize];
                bits[g.bt as usize] = al.mux(act, b, (g.k == 5) as U);
            }
            6 => {
                let t = g.t as usize;
                q[t] = al.xx(q[t], local);
            }
            8 => {
                let (t, a) = (g.t as usize, g.a as usize);
                let y = al.aa(local, q[a]);
                q[t] = al.xx(q[t], y);
            }
            10 => {
                let (t, a) = (g.t as usize, g.a as usize);
                let x = al.xx(q[a], q[t]);
                let z = al.aa(local, x);
                q[a] = al.xx(q[a], z);
                q[t] = al.xx(q[t], z);
            }
            11 | 12 => {
                if g.k == 12 {
                    let b = bits[g.bt as usize];
                    let v = al.variable();
                    bits[g.bt as usize] = al.mux(act, b, v);
                }
                let t = g.t as usize;
                q[t] = al.mux(local, q[t], 0);
            }
            13 => {
                let (t, a, b) = (g.t as usize, g.a as usize, g.b as usize);
                let y = al.aa(q[a], q[b]);
                let y = al.aa(local, y);
                q[t] = al.xx(q[t], y);
            }
            15 => {
                stack.push(Frame { before: q.clone(), condition: local, enclosing: guard });
                guard = act;
            }
            16 => {
                let f = stack.pop().expect("dec3 frame");
                guard = f.enclosing;
                for v in 0..NQ {
                    if f.before[v] != q[v] {
                        q[v] = al.mux(f.condition, f.before[v], q[v]);
                    }
                }
            }
            _ => {}
        }
    }
    assert!(stack.is_empty());
    for w in 0..512 {
        assert_eq!(phys[w], w as U);
    }
    println!(
        "peak_cap={} windows={} migrations={} final_swaps={} ops={}",
        cap,
        edits.len(),
        migrations,
        swaps,
        out.len()
    );
    out
}
