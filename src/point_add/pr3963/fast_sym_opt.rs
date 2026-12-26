//! Fast, zero-heap-per-op exact symbolic simplifier (`fast_sym_opt` v2):
//!
//! Combines a 128-bit XOR-homomorphic hash model (unlimited depth, zero atom cap)
//! with an inline-storage 6-atom bit-parallel truth-table model (`tzmodel.rs` style)
//! and intrusive doubly-linked-list live wire indices (zero `Vec` alloc/free per op!).
//!
//! For each `CCX(a, b -> t)`:
//!   1. Constant / equal / complement controls -> Drop / X / CX (-1 T)
//!   2. **Generalized exact `CCX -> F; Hmr(t -> m); CZ(a, b) if m; F` uncomputation**
//!      (depth-0 unconditional): fires whenever `val[t] ^ (a & b)` equals `0`, `1`,
//!      ANY live wire `w != t`, `!w`, `a ^ b`, or `!(a ^ b)` (in either 128-bit hash
//!      or 6-atom truth model!). Saves -1 T at +0 Q with exact phase +1!
//!   3. 4-polarity live-wire product witness reuse (`{a,!a} x {b,!b}` and `{H,!H}`)
//!      in BOTH the 128-bit hash model AND the 6-atom truth model (-1 T, +0 Q).
//!
//! Streams directly over `Chunks` + `Pool` (~1x stream RAM!).

use super::lane_a_post::counts::Lite as Counts;
use super::lane_a_post::{is_tail, ChunkOut, Chunks, Drain, FxMap as HashMap, Pool};
use crate::circuit::{analyze_ops, BitId, Op, OperationType, QubitId, QubitOrBit, NO_BIT};
use std::hash::Hash;
use std::time::Instant;

const ONE: u128 = 0x9e37_79b9_7f4a_7c15_f39c_c060_5ced_c834;
const NO_WIRE: u16 = u16::MAX;

#[inline]
fn mix(mut z: u128) -> u128 {
    z = (z ^ (z >> 67)).wrapping_mul(0xbf58_476d_1ce4_e5b9_94d0_49bb_1331_11eb);
    z = (z ^ (z >> 61)).wrapping_mul(0x94d0_49bb_1331_11eb_bf58_476d_1ce4_e5b9);
    z ^ (z >> 59)
}

#[inline]
fn canon_h(x: u128) -> (u128, bool) {
    let nx = x ^ ONE;
    if x <= nx {
        (x, false)
    } else {
        (nx, true)
    }
}

/// Polarity-complete XOR-homomorphic AND hash:
/// satisfies `and_hash(a, b) ^ and_hash(a ^ ONE, b) == b` and
/// `and_hash(a, b) ^ and_hash(a ^ ONE, b ^ ONE) == a ^ b ^ ONE` identically at unlimited depth!
#[inline]
fn and_hash(x: u128, y: u128) -> u128 {
    if x == 0 || y == 0 || x ^ y == ONE {
        return 0;
    }
    if x == y || y == ONE {
        return x;
    }
    if x == ONE {
        return y;
    }
    let (xc, xn) = canon_h(x);
    let (yc, yn) = canon_h(y);
    let (a, b) = if xc < yc { (xc, yc) } else { (yc, xc) };
    let mut base = mix(
        mix(a ^ 0x5851_f42d_4c95_7f2d_1405_7b7e_f767_814f).wrapping_add(b.rotate_left(17))
            ^ 0x2545_f491_4f6c_dd1d,
    );
    if base == 0 || base == ONE {
        base = 1;
    }
    let mut res = base;
    if xn {
        res ^= yc;
    }
    if yn {
        res ^= xc;
    }
    if xn && yn {
        res ^= ONE;
    }
    res
}

/// Zero-heap-per-op intrusive doubly-linked-list bucket map for `nq` live wires.
struct LiveMap<K: Copy + Eq + Hash> {
    head: HashMap<K, u16>,
    prev: Vec<u16>,
    next: Vec<u16>,
    key: Vec<K>,
    present: Vec<bool>,
}
impl<K: Copy + Eq + Hash> LiveMap<K> {
    fn new(nq: usize, zero_key: K) -> Self {
        Self {
            head: HashMap::default(),
            prev: vec![NO_WIRE; nq],
            next: vec![NO_WIRE; nq],
            key: vec![zero_key; nq],
            present: vec![false; nq],
        }
    }
    #[inline]
    fn remove(&mut self, q: usize) {
        if !self.present[q] {
            return;
        }
        let k = self.key[q];
        let p = self.prev[q];
        let nx = self.next[q];
        if p == NO_WIRE {
            if nx == NO_WIRE {
                self.head.remove(&k);
            } else {
                self.head.insert(k, nx);
                self.prev[nx as usize] = NO_WIRE;
            }
        } else {
            self.next[p as usize] = nx;
            if nx != NO_WIRE {
                self.prev[nx as usize] = p;
            }
        }
        self.prev[q] = NO_WIRE;
        self.next[q] = NO_WIRE;
        self.present[q] = false;
    }
    #[inline]
    fn insert(&mut self, q: usize, k: K) {
        debug_assert!(!self.present[q]);
        let old = self.head.insert(k, q as u16).unwrap_or(NO_WIRE);
        self.prev[q] = NO_WIRE;
        self.next[q] = old;
        if old != NO_WIRE {
            self.prev[old as usize] = q as u16;
        }
        self.key[q] = k;
        self.present[q] = true;
    }
    #[inline]
    fn find(&self, k: &K, exclude: usize, eligible: &[bool]) -> Option<usize> {
        let mut cur = *self.head.get(k)?;
        while cur != NO_WIRE {
            let w = cur as usize;
            if w != exclude && eligible[w] {
                return Some(w);
            }
            cur = self.next[w];
        }
        None
    }
}

// ---- Inline-storage 6-atom bit-parallel truth table ----
const CAP: usize = 6;
const COF: [u64; CAP] = [
    0x5555_5555_5555_5555,
    0x3333_3333_3333_3333,
    0x0f0f_0f0f_0f0f_0f0f,
    0x00ff_00ff_00ff_00ff,
    0x0000_ffff_0000_ffff,
    0x0000_0000_ffff_ffff,
];

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct T {
    n: u8,
    a: [u64; CAP],
    table: u64,
}

#[inline]
fn row_mask(count: usize) -> u64 {
    if count == CAP {
        u64::MAX
    } else {
        (1u64 << (1usize << count)) - 1
    }
}

#[inline]
fn compact(t: u64, p: usize) -> u64 {
    let mut x = t & COF[p];
    for q in p..CAP - 1 {
        x = (x | (x >> (1u32 << q))) & COF[q + 1];
    }
    x
}

#[inline]
fn insert_var(t: u64, p: usize) -> u64 {
    let s = 1u32 << p;
    let mut x = t;
    let mut q = CAP - 2;
    loop {
        let sh = 1u32 << q;
        if sh < s {
            break;
        }
        x = (x | (x << sh)) & COF[q];
        if q == 0 {
            break;
        }
        q -= 1;
    }
    x | (x << s)
}

#[inline]
fn expand(v: &T, pos: &[usize; CAP], k: usize) -> u64 {
    let mut t = v.table & row_mask(v.n as usize);
    let mut j = 0;
    for p in 0..k {
        if j < v.n as usize && pos[j] == p {
            j += 1;
        } else {
            t = insert_var(t, p);
        }
    }
    t
}

impl T {
    #[inline]
    fn constant(v: bool) -> T {
        T { n: 0, a: [0; CAP], table: v as u64 }
    }
    #[inline]
    fn is_zero(&self) -> bool {
        self.n == 0 && self.table == 0
    }
    #[inline]
    fn is_one(&self) -> bool {
        self.n == 0 && self.table == 1
    }
    #[inline]
    fn complement(&self) -> T {
        T { n: self.n, a: self.a, table: self.table ^ row_mask(self.n as usize) }
    }
    #[inline]
    fn complements(&self, o: &T) -> bool {
        self.n == o.n && self.a == o.a && self.table ^ o.table == row_mask(self.n as usize)
    }
    fn canonical(mut n: usize, mut a: [u64; CAP], mut table: u64) -> T {
        table &= row_mask(n);
        let mut p = 0;
        while p < n {
            let bit = 1usize << p;
            let essential = (table ^ (table >> bit)) & COF[p] & row_mask(n) != 0;
            if essential {
                p += 1;
                continue;
            }
            table = compact(table, p);
            for k in p..n - 1 {
                a[k] = a[k + 1];
            }
            a[n - 1] = 0;
            n -= 1;
        }
        T { n: n as u8, a, table }
    }
}

fn try_combine(x: &T, y: &T, is_and: bool) -> Option<T> {
    let (xn, yn) = (x.n as usize, y.n as usize);
    let mut u = [0u64; 2 * CAP];
    let (mut i, mut j, mut k) = (0, 0, 0);
    while i < xn || j < yn {
        let v = if j >= yn || (i < xn && x.a[i] < y.a[j]) {
            i += 1;
            x.a[i - 1]
        } else if i >= xn || y.a[j] < x.a[i] {
            j += 1;
            y.a[j - 1]
        } else {
            i += 1;
            j += 1;
            x.a[i - 1]
        };
        u[k] = v;
        k += 1;
    }
    if k > CAP {
        return None;
    }
    let mut a = [0u64; CAP];
    a[..k].copy_from_slice(&u[..k]);
    let pos = |v: &T| {
        let mut p = [0usize; CAP];
        for t in 0..v.n as usize {
            p[t] = a[..k].binary_search(&v.a[t]).unwrap();
        }
        p
    };
    let (xp, yp) = (pos(x), pos(y));
    let (ex, ey) = (expand(x, &xp, k), expand(y, &yp, k));
    let table = (if is_and { ex & ey } else { ex ^ ey }) & row_mask(k);
    Some(T::canonical(k, a, table))
}

#[inline]
fn exact_and_t(x: &T, y: &T) -> Option<T> {
    if x.is_zero() || y.is_zero() || x.complements(y) {
        return Some(T::constant(false));
    }
    if x.is_one() {
        return Some(*y);
    }
    if y.is_one() || x == y {
        return Some(*x);
    }
    try_combine(x, y, true)
}

#[inline]
fn exact_xor_t(x: &T, y: &T) -> Option<T> {
    if x.is_zero() {
        return Some(*y);
    }
    if y.is_zero() {
        return Some(*x);
    }
    if x.is_one() {
        return Some(y.complement());
    }
    if y.is_one() {
        return Some(x.complement());
    }
    if x == y {
        return Some(T::constant(false));
    }
    if x.complements(y) {
        return Some(T::constant(true));
    }
    try_combine(x, y, false)
}

#[inline]
fn mk_op(kind: OperationType, t: usize, c1: usize, c2: usize) -> Op {
    let mut o = Op::empty();
    o.kind = kind;
    o.q_target = QubitId(t as u64);
    if c1 != usize::MAX {
        o.q_control1 = QubitId(c1 as u64);
    }
    if c2 != usize::MAX {
        o.q_control2 = QubitId(c2 as u64);
    }
    o
}

#[derive(Clone, Copy, Debug)]
pub struct SymOptCfg {
    pub enable_uncompute_hmr: bool,
    pub enable_relative_uncompute: bool,
    pub enable_witness_reuse: bool,
    pub enable_truth_model: bool,
}

impl Default for SymOptCfg {
    fn default() -> Self {
        Self {
            enable_uncompute_hmr: true,
            enable_relative_uncompute: true,
            enable_witness_reuse: true,
            enable_truth_model: true,
        }
    }
}

/// Fast single-pass exact symbolic simplifier streaming directly over `Chunks` + `Pool` (~1x RAM!).
pub fn run_chunks(chunks: Chunks, pool: &Pool, cfg: SymOptCfg) -> (Chunks, String) {
    let t0 = Instant::now();
    if chunks.n < 2 {
        return (chunks, "FAST_SYM skipped".to_string());
    }

    let (nq_u64, nb_u64, _, regs) = analyze_ops(chunks.v.iter().flat_map(|c| c.iter()));
    let nq = nq_u64 as usize;
    let nb = nb_u64 as usize;
    // wire ids are stored as u16 with NO_WIRE = u16::MAX (Carbon review 5 C3-2)
    assert!(nq < NO_WIRE as usize, "fast_sym_opt: qubit ids must fit below u16::MAX");
    let mbit = BitId(nb_u64);

    let mut qin = vec![false; nq];
    let mut bin = vec![false; nb.max(1)];
    for r in regs {
        for slot in r {
            match slot {
                QubitOrBit::Qubit(q) => qin[q.0 as usize] = true,
                QubitOrBit::Bit(b) => bin[b.0 as usize] = true,
            }
        }
    }

    let mut fresh_h_ctr: u128 = 1;
    let mut fresh_h = || {
        fresh_h_ctr += 1;
        let h = mix(fresh_h_ctr ^ 0x6a09_e667_f3bc_c908_bb67_ae85_84ca_a73b);
        if h == 0 || h == ONE { 2 } else { h }
    };
    let mut next_atom: u64 = 0;
    let mut fresh_t = || {
        let id = next_atom;
        next_atom += 1;
        let mut a = [0u64; CAP];
        a[0] = id;
        T { n: 1, a, table: 2 }
    };

    let mut val = vec![0u128; nq];
    let mut bval = vec![0u128; nb + 1];
    let mut tq = vec![T::constant(false); nq];
    let mut tb = vec![T::constant(false); nb + 1];
    let mut eligible = vec![false; nq];
    // Last 4 CX control wires written into each qubit t (O(1) candidates for 2-wire relative uncompute)
    let mut last_cx_src = vec![[NO_WIRE; 4]; nq];

    let mut h_holders = LiveMap::new(nq, 0u128);
    let mut t_holders = LiveMap::new(nq, T::constant(false));

    for q in 0..nq {
        if qin[q] {
            val[q] = fresh_h();
            tq[q] = fresh_t();
            eligible[q] = true;
            h_holders.insert(q, val[q]);
            if cfg.enable_truth_model {
                t_holders.insert(q, tq[q]);
            }
        }
    }
    for b in 0..nb {
        if bin[b] {
            bval[b] = fresh_h();
            tb[b] = fresh_t();
        }
    }

    struct FrameSnap {
        c_hash: u128,
        c_truth: T,
        is_dead: bool,
        saved_q: Vec<(u16, u128, T)>,
        saved_b: Vec<(u32, u128, T)>,
    }
    let mut frames: Vec<FrameSnap> = Vec::new();
    let mut frame_ids: Vec<u32> = Vec::new();
    let mut q_stamp: Vec<Vec<u32>> = Vec::new();
    let mut b_stamp: Vec<Vec<u32>> = Vec::new();
    let mut next_frame_id = 0u32;
    let mut dead_depth = 0usize;

    let (mut cin, mut cout) = (Counts::default(), Counts::default());
    let mut n_const = 0u64;
    let mut n_unc_hmr = 0u64;
    let mut n_unc_rel = 0u64;
    let mut n_wit_h = 0u64;
    let mut n_wit_h_pol = 0u64;
    let mut n_wit_t = 0u64;

    let mut out = ChunkOut::new(pool.clone());

    for op in Drain::new(chunks, pool.clone()) {
        cin.add(&op);
        use OperationType::*;
        match op.kind {
            PushCondition => {
                let c = op.c_condition.0 as usize;
                let c_hash = bval[c];
                let c_truth = if cfg.enable_truth_model { tb[c] } else { T::constant(true) };
                let is_dead = c_hash == 0 || (cfg.enable_truth_model && c_truth.is_zero());
                if is_dead {
                    dead_depth += 1;
                }
                let d = frames.len();
                if d >= q_stamp.len() {
                    q_stamp.push(vec![0u32; nq]);
                    b_stamp.push(vec![0u32; nb]);
                }
                next_frame_id = next_frame_id.wrapping_add(1);
                if next_frame_id == 0 {
                    for v in &mut q_stamp {
                        v.fill(0);
                    }
                    for v in &mut b_stamp {
                        v.fill(0);
                    }
                    next_frame_id = 1;
                }
                frame_ids.push(next_frame_id);
                frames.push(FrameSnap {
                    c_hash,
                    c_truth,
                    is_dead,
                    saved_q: Vec::new(),
                    saved_b: Vec::new(),
                });
                cout.add(&op);
                out.push(op);
                continue;
            }
            PopCondition => {
                let _fid = frame_ids.pop().unwrap();
                let fr = frames.pop().unwrap();
                if fr.is_dead {
                    dead_depth -= 1;
                }
                let c_always = fr.c_hash == ONE || (cfg.enable_truth_model && fr.c_truth.is_one());
                for (qu, old_h, old_t) in fr.saved_q {
                    let q = qu as usize;
                    let cur_h = val[q];
                    let cur_t = tq[q];
                    let mut nh = if fr.is_dead {
                        old_h
                    } else if c_always || cur_h == old_h {
                        cur_h
                    } else {
                        old_h ^ and_hash(fr.c_hash, old_h ^ cur_h)
                    };
                    let nt = if cfg.enable_truth_model {
                        if fr.is_dead {
                            old_t
                        } else if c_always || cur_t == old_t {
                            cur_t
                        } else {
                            let diff = exact_xor_t(&old_t, &cur_t).unwrap_or_else(&mut fresh_t);
                            let tog = exact_and_t(&fr.c_truth, &diff).unwrap_or_else(&mut fresh_t);
                            exact_xor_t(&old_t, &tog).unwrap_or_else(&mut fresh_t)
                        }
                    } else {
                        T::constant(false)
                    };
                    if cfg.enable_truth_model {
                        if nt.is_zero() {
                            nh = 0;
                        } else if nt.is_one() {
                            nh = ONE;
                        }
                    }
                    if val[q] != nh {
                        h_holders.remove(q);
                        val[q] = nh;
                        if eligible[q] && nh != 0 && nh != ONE {
                            h_holders.insert(q, nh);
                        }
                    }
                    if cfg.enable_truth_model && tq[q] != nt {
                        t_holders.remove(q);
                        tq[q] = nt;
                        if eligible[q] && !nt.is_zero() && !nt.is_one() {
                            t_holders.insert(q, nt);
                        }
                    }
                }
                for (bu, old_bh, old_bt) in fr.saved_b {
                    let b = bu as usize;
                    let cur_bh = bval[b];
                    let cur_bt = tb[b];
                    let nh = if fr.is_dead {
                        old_bh
                    } else if c_always || cur_bh == old_bh {
                        cur_bh
                    } else {
                        old_bh ^ and_hash(fr.c_hash, old_bh ^ cur_bh)
                    };
                    let nt = if cfg.enable_truth_model {
                        if fr.is_dead {
                            old_bt
                        } else if c_always || cur_bt == old_bt {
                            cur_bt
                        } else {
                            let diff = exact_xor_t(&old_bt, &cur_bt).unwrap_or_else(&mut fresh_t);
                            let tog = exact_and_t(&fr.c_truth, &diff).unwrap_or_else(&mut fresh_t);
                            exact_xor_t(&old_bt, &tog).unwrap_or_else(&mut fresh_t)
                        }
                    } else {
                        T::constant(false)
                    };
                    bval[b] = nh;
                    if cfg.enable_truth_model {
                        tb[b] = nt;
                    }
                }
                cout.add(&op);
                out.push(op);
                continue;
            }
            _ => {}
        }

        // Inside any PushCondition frame, we evaluate under the active-frame branch (enclosing
        // conditions == 1) and merge back with the pre-frame state at PopCondition.
        let has_cc = op.c_condition != NO_BIT;
        let uncond = !has_cc;
        let kh = if has_cc {
            bval[op.c_condition.0 as usize]
        } else {
            ONE
        };
        let kt = if cfg.enable_truth_model {
            if has_cc {
                tb[op.c_condition.0 as usize]
            } else {
                T::constant(true)
            }
        } else {
            T::constant(true)
        };

        // Mark touched qubits eligible
        match op.kind {
            X | Z | R | Hmr => eligible[op.q_target.0 as usize] = true,
            CX | CZ | Swap => {
                eligible[op.q_control1.0 as usize] = true;
                eligible[op.q_target.0 as usize] = true;
            }
            CCX | CCZ => {
                eligible[op.q_control1.0 as usize] = true;
                eligible[op.q_control2.0 as usize] = true;
                eligible[op.q_target.0 as usize] = true;
            }
            _ => {}
        }

        let mut handled = false;
        if op.kind == CCX {
            let a = op.q_control1.0 as usize;
            let b = op.q_control2.0 as usize;
            let t = op.q_target.0 as usize;
            let (va, vb, vt) = (val[a], val[b], val[t]);
            let (ta, tb_q, tt) = (tq[a], tq[b], tq[t]);

            // 1. Constant / equal / complement control simplification
            let zero_cond = dead_depth > 0 || kh == 0 || (cfg.enable_truth_model && kt.is_zero());
            let prod_zero = zero_cond
                || va == 0
                || vb == 0
                || va == vb ^ ONE
                || (cfg.enable_truth_model && (ta.is_zero() || tb_q.is_zero() || ta.complements(&tb_q)));
            let a_one = va == ONE || (cfg.enable_truth_model && ta.is_one());
            let b_one = vb == ONE || (cfg.enable_truth_model && tb_q.is_one());
            let ab_eq = va == vb || (cfg.enable_truth_model && ta == tb_q);

            if prod_zero {
                n_const += 1;
                handled = true;
            } else if a_one && b_one {
                let mut rep = mk_op(X, t, usize::MAX, usize::MAX);
                rep.c_condition = op.c_condition;
                cout.add(&rep);
                out.push(rep);
                n_const += 1;
                handled = true;
            } else if a_one {
                let mut rep = mk_op(CX, t, b, usize::MAX);
                rep.c_condition = op.c_condition;
                cout.add(&rep);
                out.push(rep);
                n_const += 1;
                handled = true;
            } else if b_one || ab_eq {
                let mut rep = mk_op(CX, t, a, usize::MAX);
                rep.c_condition = op.c_condition;
                cout.add(&rep);
                out.push(rep);
                n_const += 1;
                handled = true;
            }

            // 2. Generalized Exact Uncomputation (both unconditional and conditioned!):
            //    CCX(a,b->t | c) -> F|c; [BitStore0(m);] Hmr(t->m | c); CZ(a,b | m); F|c (-1 T, +0 Q!)
            //    Valid whenever on every shot where the CCX fires (kh == 1), t_before ^ (a & b) == F.
            //    Both `after_eff = vt ^ (kh & a & b)` AND `after_raw = vt ^ (a & b)` imply this on kh == 1!
            if !handled && cfg.enable_uncompute_hmr {
                let prod_h = and_hash(va, vb);
                let after_eff_h = if uncond { vt ^ prod_h } else { vt ^ and_hash(kh, prod_h) };
                let after_raw_h = vt ^ prod_h;
                let prod_t_opt = if cfg.enable_truth_model { exact_and_t(&ta, &tb_q) } else { None };
                let after_eff_t_opt = prod_t_opt.and_then(|pt| {
                    let ept = if uncond { Some(pt) } else { exact_and_t(&kt, &pt) }?;
                    exact_xor_t(&tt, &ept)
                });
                let after_raw_t_opt = if uncond {
                    after_eff_t_opt
                } else {
                    prod_t_opt.and_then(|pt| exact_xor_t(&tt, &pt))
                };

                let mut emit_conj_hmr3 =
                    |w1: Option<usize>, w2: Option<usize>, w3: Option<usize>, neg: bool| {
                        let mut push = |mut o: Op, with_cc: bool| {
                            if with_cc {
                                o.c_condition = op.c_condition;
                            }
                            cout.add(&o);
                            out.push(o);
                        };
                        if let Some(u) = w1 {
                            push(mk_op(CX, t, u, usize::MAX), true);
                        }
                        if let Some(v) = w2 {
                            push(mk_op(CX, t, v, usize::MAX), true);
                        }
                        if let Some(z) = w3 {
                            push(mk_op(CX, t, z, usize::MAX), true);
                        }
                        if neg {
                            push(mk_op(X, t, usize::MAX, usize::MAX), true);
                        }
                        if has_cc {
                            let mut clr = Op::empty();
                            clr.kind = BitStore0;
                            clr.c_target = mbit;
                            push(clr, false);
                        }
                        let mut hm = Op::empty();
                        hm.kind = Hmr;
                        hm.q_target = QubitId(t as u64);
                        hm.c_target = mbit;
                        push(hm, true);
                        let mut cz = mk_op(CZ, b, a, usize::MAX);
                        cz.c_condition = mbit;
                        push(cz, false);
                        if neg {
                            push(mk_op(X, t, usize::MAX, usize::MAX), true);
                        }
                        if let Some(z) = w3 {
                            push(mk_op(CX, t, z, usize::MAX), true);
                        }
                        if let Some(v) = w2 {
                            push(mk_op(CX, t, v, usize::MAX), true);
                        }
                        if let Some(u) = w1 {
                            push(mk_op(CX, t, u, usize::MAX), true);
                        }
                    };

                // 2a. Standard uncompute to 0 or 1 (check both after_eff and after_raw)
                let to_zero = after_eff_h == 0
                    || after_raw_h == 0
                    || after_eff_t_opt.is_some_and(|at| at.is_zero())
                    || after_raw_t_opt.is_some_and(|at| at.is_zero());
                let to_one = !to_zero
                    && (after_eff_h == ONE
                        || after_raw_h == ONE
                        || after_eff_t_opt.is_some_and(|at| at.is_one())
                        || after_raw_t_opt.is_some_and(|at| at.is_one()));
                if to_zero {
                    emit_conj_hmr3(None, None, None, false);
                    n_unc_hmr += 1;
                    handled = true;
                } else if to_one {
                    emit_conj_hmr3(None, None, None, true);
                    n_unc_hmr += 1;
                    handled = true;
                } else if cfg.enable_relative_uncompute {
                    // Check relative uncompute on after_eff_h (and if conditioned, also after_raw_h)
                    let after_cands = if uncond {
                        [after_eff_h, after_eff_h]
                    } else {
                        [after_eff_h, after_raw_h]
                    };
                    let n_cands = if uncond { 1 } else { 2 };
                    for &after_h in &after_cands[..n_cands] {
                        if handled {
                            break;
                        }
                        // 2b. 1-wire relative uncompute: after == w or !w (any live wire w != t)
                        if let Some(w) = h_holders.find(&after_h, t, &eligible) {
                            emit_conj_hmr3(Some(w), None, None, false);
                            n_unc_rel += 1;
                            handled = true;
                        } else if let Some(w) = h_holders.find(&(after_h ^ ONE), t, &eligible) {
                            emit_conj_hmr3(Some(w), None, None, true);
                            n_unc_rel += 1;
                            handled = true;
                        } else if after_h == (va ^ vb) {
                            emit_conj_hmr3(Some(a), Some(b), None, false);
                            n_unc_rel += 1;
                            handled = true;
                        } else if after_h == (va ^ vb ^ ONE) {
                            emit_conj_hmr3(Some(a), Some(b), None, true);
                            n_unc_rel += 1;
                            handled = true;
                        } else {
                            // 2c. O(1) 2-wire & 3-wire relative uncompute:
                            // Check u in {a, b, last_cx_src[t][0..4]} for after == u ^ w (or !),
                            // plus 3-wire after == a ^ b ^ w (or !).
                            let mut cands_u = [NO_WIRE; 6];
                            cands_u[0] = a as u16;
                            cands_u[1] = b as u16;
                            cands_u[2] = last_cx_src[t][0];
                            cands_u[3] = last_cx_src[t][1];
                            cands_u[4] = last_cx_src[t][2];
                            cands_u[5] = last_cx_src[t][3];
                            for &uu in &cands_u {
                                if uu == NO_WIRE {
                                    continue;
                                }
                                let u = uu as usize;
                                if u == t || !eligible[u] {
                                    continue;
                                }
                                let rem = after_h ^ val[u];
                                if rem == 0 || rem == ONE {
                                    continue;
                                }
                                if let Some(w) = h_holders.find(&rem, t, &eligible) {
                                    if w != u {
                                        emit_conj_hmr3(Some(u), Some(w), None, false);
                                        n_unc_rel += 1;
                                        handled = true;
                                        break;
                                    }
                                } else if let Some(w) = h_holders.find(&(rem ^ ONE), t, &eligible) {
                                    if w != u {
                                        emit_conj_hmr3(Some(u), Some(w), None, true);
                                        n_unc_rel += 1;
                                        handled = true;
                                        break;
                                    }
                                }
                            }
                            if !handled {
                                let rem3 = after_h ^ va ^ vb;
                                if rem3 != 0 && rem3 != ONE {
                                    if let Some(w) = h_holders.find(&rem3, t, &eligible) {
                                        if w != a && w != b {
                                            emit_conj_hmr3(Some(a), Some(b), Some(w), false);
                                            n_unc_rel += 1;
                                            handled = true;
                                        }
                                    } else if let Some(w) = h_holders.find(&(rem3 ^ ONE), t, &eligible) {
                                        if w != a && w != b {
                                            emit_conj_hmr3(Some(a), Some(b), Some(w), true);
                                            n_unc_rel += 1;
                                            handled = true;
                                        }
                                    }
                                }
                            }
                        }
                    }
                    // 2d. Truth-table relative uncompute fallback
                    if !handled {
                        let t_cands = if uncond {
                            [after_eff_t_opt, None]
                        } else {
                            [after_eff_t_opt, after_raw_t_opt]
                        };
                        for at_opt in t_cands {
                            if handled {
                                break;
                            }
                            if let Some(at) = at_opt {
                                if let Some(w) = t_holders.find(&at, t, &eligible) {
                                    emit_conj_hmr3(Some(w), None, None, false);
                                    n_unc_rel += 1;
                                    handled = true;
                                } else if let Some(w) = t_holders.find(&at.complement(), t, &eligible) {
                                    emit_conj_hmr3(Some(w), None, None, true);
                                    n_unc_rel += 1;
                                    handled = true;
                                } else if let Some(axb) = exact_xor_t(&ta, &tb_q) {
                                    if at == axb {
                                        emit_conj_hmr3(Some(a), Some(b), None, false);
                                        n_unc_rel += 1;
                                        handled = true;
                                    } else if at.complements(&axb) {
                                        emit_conj_hmr3(Some(a), Some(b), None, true);
                                        n_unc_rel += 1;
                                        handled = true;
                                    }
                                }
                            }
                        }
                    }
                }
            }

            // 3. Live-wire product witness reuse (4 polarities + complement in BOTH hash & truth models)
            if !handled && cfg.enable_witness_reuse {
                let k00 = and_hash(va, vb);
                let mut emit_wit = |h: usize, dfa: bool, dfb: bool, neg_h: bool| {
                    let mut push_c = |mut o: Op| {
                        o.c_condition = op.c_condition;
                        cout.add(&o);
                        out.push(o);
                    };
                    push_c(mk_op(CX, t, h, usize::MAX));
                    if dfa {
                        push_c(mk_op(CX, t, b, usize::MAX));
                    }
                    if dfb {
                        push_c(mk_op(CX, t, a, usize::MAX));
                    }
                    if (dfa && dfb) ^ neg_h {
                        push_c(mk_op(X, t, usize::MAX, usize::MAX));
                    }
                };
                if let Some(h) = h_holders.find(&k00, t, &eligible) {
                    emit_wit(h, false, false, false);
                    n_wit_h += 1;
                    handled = true;
                } else if let Some(h) = h_holders.find(&(k00 ^ ONE), t, &eligible) {
                    emit_wit(h, false, false, true);
                    n_wit_h += 1;
                    handled = true;
                } else {
                    let variants = [
                        (and_hash(va ^ ONE, vb), true, false),
                        (and_hash(va, vb ^ ONE), false, true),
                        (and_hash(va ^ ONE, vb ^ ONE), true, true),
                    ];
                    for (kv, dfa, dfb) in variants {
                        if kv == 0 || kv == ONE {
                            continue;
                        }
                        if let Some(h) = h_holders.find(&kv, t, &eligible) {
                            emit_wit(h, dfa, dfb, false);
                            n_wit_h_pol += 1;
                            handled = true;
                            break;
                        }
                        if let Some(h) = h_holders.find(&(kv ^ ONE), t, &eligible) {
                            emit_wit(h, dfa, dfb, true);
                            n_wit_h_pol += 1;
                            handled = true;
                            break;
                        }
                    }
                }

                // 4. Inline 6-atom truth-table witness reuse (all 4 polarities + complement!)
                if !handled && cfg.enable_truth_model {
                    let t_vars = [
                        (ta, tb_q, false, false),
                        (ta.complement(), tb_q, true, false),
                        (ta, tb_q.complement(), false, true),
                        (ta.complement(), tb_q.complement(), true, true),
                    ];
                    for (xa, xb, dfa, dfb) in t_vars {
                        if let Some(pt) = exact_and_t(&xa, &xb) {
                            if pt.is_zero() {
                                // (a^dfa)&(b^dfb) == 0 => a&b == dfa*b ^ dfb*a ^ (dfa&dfb)
                                let mut push_c = |mut o: Op| {
                                    o.c_condition = op.c_condition;
                                    cout.add(&o);
                                    out.push(o);
                                };
                                if dfa {
                                    push_c(mk_op(CX, t, b, usize::MAX));
                                }
                                if dfb {
                                    push_c(mk_op(CX, t, a, usize::MAX));
                                }
                                if dfa && dfb {
                                    push_c(mk_op(X, t, usize::MAX, usize::MAX));
                                }
                                n_wit_t += 1;
                                handled = true;
                                break;
                            }
                            if let Some(h) = t_holders.find(&pt, t, &eligible) {
                                emit_wit(h, dfa, dfb, false);
                                n_wit_t += 1;
                                handled = true;
                                break;
                            }
                            if let Some(h) = t_holders.find(&pt.complement(), t, &eligible) {
                                emit_wit(h, dfa, dfb, true);
                                n_wit_t += 1;
                                handled = true;
                                break;
                            }
                        }
                    }
                }
            }
        }

        if !handled {
            cout.add(&op);
            out.push(op);
        }

        // ---- Advance symbolic state according to ORIGINAL op semantics ----
        macro_rules! touch_q {
            ($q:expr) => {{
                let qq = $q;
                for d in 0..frames.len() {
                    let fid = frame_ids[d];
                    if q_stamp[d][qq] != fid {
                        q_stamp[d][qq] = fid;
                        frames[d].saved_q.push((qq as u16, val[qq], tq[qq]));
                    }
                }
            }};
        }
        macro_rules! touch_b {
            ($b:expr) => {{
                let bb = $b;
                for d in 0..frames.len() {
                    let fid = frame_ids[d];
                    if b_stamp[d][bb] != fid {
                        b_stamp[d][bb] = fid;
                        frames[d].saved_b.push((bb as u32, bval[bb], tb[bb]));
                    }
                }
            }};
        }
        macro_rules! update_q {
            ($q:expr, $nv_h:expr, $nv_t:expr) => {{
                let q = $q;
                touch_q!(q);
                let mut nh = $nv_h;
                let nt = $nv_t;
                if cfg.enable_truth_model {
                    if nt.is_zero() {
                        nh = 0;
                    } else if nt.is_one() {
                        nh = ONE;
                    }
                }
                if val[q] != nh {
                    h_holders.remove(q);
                    val[q] = nh;
                    if eligible[q] && nh != 0 && nh != ONE {
                        h_holders.insert(q, nh);
                    }
                }
                if cfg.enable_truth_model {
                    if tq[q] != nt {
                        t_holders.remove(q);
                        tq[q] = nt;
                        if eligible[q] && !nt.is_zero() && !nt.is_one() {
                            t_holders.insert(q, nt);
                        }
                    }
                }
            }};
        }

        match op.kind {
            X => {
                let t = op.q_target.0 as usize;
                let nh = val[t] ^ kh;
                let nt = if cfg.enable_truth_model {
                    exact_xor_t(&tq[t], &kt).unwrap_or_else(&mut fresh_t)
                } else {
                    T::constant(false)
                };
                update_q!(t, nh, nt);
            }
            CX => {
                let c = op.q_control1.0 as usize;
                let t = op.q_target.0 as usize;
                if uncond {
                    let s = &mut last_cx_src[t];
                    if s[0] != c as u16 {
                        s[3] = s[2];
                        s[2] = s[1];
                        s[1] = s[0];
                        s[0] = c as u16;
                    }
                }
                let nh = val[t] ^ and_hash(kh, val[c]);
                let nt = if cfg.enable_truth_model {
                    let tog = exact_and_t(&kt, &tq[c]).unwrap_or_else(&mut fresh_t);
                    exact_xor_t(&tq[t], &tog).unwrap_or_else(&mut fresh_t)
                } else {
                    T::constant(false)
                };
                update_q!(t, nh, nt);
            }
            CCX => {
                let a = op.q_control1.0 as usize;
                let b = op.q_control2.0 as usize;
                let t = op.q_target.0 as usize;
                let ph = and_hash(val[a], val[b]);
                let nh = val[t] ^ and_hash(kh, ph);
                let nt = if cfg.enable_truth_model {
                    let pt = exact_and_t(&tq[a], &tq[b]).unwrap_or_else(&mut fresh_t);
                    let tog = exact_and_t(&kt, &pt).unwrap_or_else(&mut fresh_t);
                    exact_xor_t(&tq[t], &tog).unwrap_or_else(&mut fresh_t)
                } else {
                    T::constant(false)
                };
                update_q!(t, nh, nt);
            }
            Swap => {
                let a = op.q_control1.0 as usize;
                let b = op.q_target.0 as usize;
                let (nh_a, nh_b) = if uncond {
                    (val[b], val[a])
                } else {
                    let m = and_hash(kh, val[a] ^ val[b]);
                    (val[a] ^ m, val[b] ^ m)
                };
                let (nt_a, nt_b) = if cfg.enable_truth_model {
                    if uncond {
                        (tq[b], tq[a])
                    } else {
                        let diff = exact_xor_t(&tq[a], &tq[b]).unwrap_or_else(&mut fresh_t);
                        let tog = exact_and_t(&kt, &diff).unwrap_or_else(&mut fresh_t);
                        let na = exact_xor_t(&tq[a], &tog).unwrap_or_else(&mut fresh_t);
                        let nb_t = exact_xor_t(&tq[b], &tog).unwrap_or_else(&mut fresh_t);
                        (na, nb_t)
                    }
                } else {
                    (T::constant(false), T::constant(false))
                };
                update_q!(a, nh_a, nt_a);
                update_q!(b, nh_b, nt_b);
            }
            Hmr => {
                let t = op.q_target.0 as usize;
                let bit = op.c_target.0 as usize;
                touch_b!(bit);
                let nh = if uncond { 0 } else { and_hash(kh ^ ONE, val[t]) };
                let nt = if cfg.enable_truth_model {
                    if uncond {
                        T::constant(false)
                    } else {
                        exact_and_t(&tq[t], &kt.complement()).unwrap_or_else(&mut fresh_t)
                    }
                } else {
                    T::constant(false)
                };
                let bh_out = fresh_h();
                bval[bit] = if uncond {
                    bh_out
                } else {
                    bval[bit] ^ and_hash(kh, bval[bit] ^ bh_out)
                };
                if cfg.enable_truth_model {
                    let bt_out = fresh_t();
                    tb[bit] = if uncond {
                        bt_out
                    } else {
                        let diff = exact_xor_t(&tb[bit], &bt_out).unwrap_or_else(&mut fresh_t);
                        let tog = exact_and_t(&kt, &diff).unwrap_or_else(&mut fresh_t);
                        exact_xor_t(&tb[bit], &tog).unwrap_or_else(&mut fresh_t)
                    };
                }
                update_q!(t, nh, nt);
            }
            R => {
                let t = op.q_target.0 as usize;
                touch_q!(t);
                let nh = if uncond { 0 } else { and_hash(kh ^ ONE, val[t]) };
                let nt = if cfg.enable_truth_model {
                    if uncond {
                        T::constant(false)
                    } else {
                        exact_and_t(&tq[t], &kt.complement()).unwrap_or_else(&mut fresh_t)
                    }
                } else {
                    T::constant(false)
                };
                h_holders.remove(t);
                if cfg.enable_truth_model {
                    t_holders.remove(t);
                }
                eligible[t] = false;
                val[t] = nh;
                tq[t] = nt;
            }
            BitInvert => {
                let b = op.c_target.0 as usize;
                touch_b!(b);
                bval[b] ^= kh;
                if cfg.enable_truth_model {
                    tb[b] = exact_xor_t(&tb[b], &kt).unwrap_or_else(&mut fresh_t);
                }
            }
            BitStore0 => {
                let b = op.c_target.0 as usize;
                touch_b!(b);
                bval[b] = if kh == ONE { 0 } else { and_hash(kh ^ ONE, bval[b]) };
                if cfg.enable_truth_model {
                    tb[b] = exact_and_t(&tb[b], &kt.complement()).unwrap_or_else(&mut fresh_t);
                }
            }
            BitStore1 => {
                let b = op.c_target.0 as usize;
                touch_b!(b);
                bval[b] = if kh == ONE { ONE } else { and_hash(kh ^ ONE, bval[b]) ^ kh };
                if cfg.enable_truth_model {
                    let comp = tb[b].complement();
                    tb[b] = exact_and_t(&comp, &kt.complement())
                        .unwrap_or_else(&mut fresh_t)
                        .complement();
                }
            }
            _ => {}
        }
    }

    let out_c = out.finish();
    let line = format!(
        "FAST_SYM before=({}, {}, {:.1}) after=({}, {}, {:.1}) const={} unc_hmr={} unc_rel={} wit_h={} wit_pol={} wit_t={} wall_s={:.1}",
        cin.ops,
        cin.native,
        cin.expected(),
        cout.ops,
        cout.native,
        cout.expected(),
        n_const,
        n_unc_hmr,
        n_unc_rel,
        n_wit_h,
        n_wit_h_pol,
        n_wit_t,
        t0.elapsed().as_secs_f64()
    );
    (out_c, line)
}

/// Vec<Op> wrapper preserving any trailing nonce X X pair.
pub fn run(mut ops: Vec<Op>, nonce: usize, cfg: SymOptCfg) -> (Vec<Op>, String) {
    if ops.len() < 4 {
        return (ops, "FAST_SYM skipped".to_string());
    }
    let k_len = ops.len();
    let tail = if is_tail(&ops[k_len - 2], &ops[k_len - 1], nonce) {
        ops.split_off(k_len - 2)
    } else {
        vec![]
    };
    let pool: Pool = Default::default();
    let (out_c, line) = run_chunks(Chunks::from_vec(ops), &pool, cfg);
    pool.borrow_mut().clear();
    let mut out = out_c.into_vec(tail.len());
    out.extend_from_slice(&tail);
    (out, line)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::sim::Simulator;
    use sha3::digest::{ExtendableOutput, Update};

    fn sim_64_inputs(ops: &[Op], nq: usize, nb: usize, input_qubits: usize) -> (Vec<u64>, u64) {
        let mut h = sha3::Shake256::default();
        h.update(b"fast-sym-unit");
        let mut xof = h.finalize_xof();
        let mut sim = Simulator::new(nq, nb.max(8), &mut xof);
        for k in 0..64usize {
            for q in 0..input_qubits {
                if (k >> q) & 1 != 0 {
                    sim.qubits[q] |= 1u64 << k;
                }
            }
        }
        sim.apply_iter(ops.iter());
        (sim.qubits.clone(), sim.phase)
    }

    #[test]
    fn fast_sym_exact_randomized_6q() {
        let nq = 8usize;
        let mut seed = 0xdead_beef_cafe_1234u64;
        let mut rng = || {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            seed
        };
        for trial in 0..60 {
            let mut ops = Vec::new();
            let mut reg = Op::empty();
            reg.kind = OperationType::Register;
            reg.r_target = crate::circuit::RegisterId(0);
            ops.push(reg);
            for q in 0..4u64 {
                let mut app = Op::empty();
                app.kind = OperationType::AppendToRegister;
                app.r_target = crate::circuit::RegisterId(0);
                app.q_target = QubitId(q);
                ops.push(app);
            }
            for _ in 0..35 {
                let a = (rng() as usize) % 4;
                let mut b = (rng() as usize) % 4;
                while b == a { b = (rng() as usize) % 4; }
                let anc = 4 + ((rng() as usize) % 4);
                let flip_a = (rng() & 1) != 0;
                let flip_b = (rng() & 2) != 0;
                // Sometimes pre-load anc with another wire or X before CCX (triggers relative uncompute!)
                if (rng() & 8) != 0 {
                    ops.push(mk_op(OperationType::CX, anc, a, usize::MAX));
                }
                if flip_a { ops.push(mk_op(OperationType::X, a, usize::MAX, usize::MAX)); }
                if flip_b { ops.push(mk_op(OperationType::X, b, usize::MAX, usize::MAX)); }
                ops.push(mk_op(OperationType::CCX, anc, a, b));
                let dst = 4 + ((anc - 4 + 1) % 4);
                if (rng() & 4) != 0 {
                    ops.push(mk_op(OperationType::X, a, usize::MAX, usize::MAX));
                    ops.push(mk_op(OperationType::CCX, dst, a, b));
                    ops.push(mk_op(OperationType::X, a, usize::MAX, usize::MAX));
                }
                ops.push(mk_op(OperationType::CCX, anc, a, b));
                if flip_b { ops.push(mk_op(OperationType::X, b, usize::MAX, usize::MAX)); }
                if flip_a { ops.push(mk_op(OperationType::X, a, usize::MAX, usize::MAX)); }
            }
            let ref_state = sim_64_inputs(&ops, nq, 16, 4);
            let (opt, _) = run(ops, 999, SymOptCfg::default());
            let opt_state = sim_64_inputs(&opt, nq, 16, 4);
            assert_eq!(opt_state, ref_state, "fast_sym mismatch trial {trial}");
        }
        // Also test conditioned PushCondition + op-level c_condition generalized uncomputes!
        for trial in 0..60 {
            let mut ops = Vec::new();
            let mut reg = Op::empty();
            reg.kind = OperationType::Register;
            reg.r_target = crate::circuit::RegisterId(0);
            ops.push(reg);
            for q in 0..4u64 {
                let mut app = Op::empty();
                app.kind = OperationType::AppendToRegister;
                app.r_target = crate::circuit::RegisterId(0);
                app.q_target = QubitId(q);
                ops.push(app);
            }
            let mut creg = Op::empty();
            creg.kind = OperationType::Register;
            creg.r_target = crate::circuit::RegisterId(1);
            ops.push(creg);
            for b in 0..2u64 {
                let mut app = Op::empty();
                app.kind = OperationType::AppendToRegister;
                app.r_target = crate::circuit::RegisterId(1);
                app.c_target = BitId(b);
                ops.push(app);
            }
            for _ in 0..25 {
                let a = (rng() as usize) % 4;
                let mut b = (rng() as usize) % 4;
                while b == a { b = (rng() as usize) % 4; }
                let anc = 4 + ((rng() as usize) % 4);
                let mode = rng() % 3;
                let cbit = BitId(rng() % 2);
                let preload = (rng() & 1) != 0;
                if preload {
                    ops.push(mk_op(OperationType::CX, anc, a, usize::MAX));
                }
                if mode == 0 {
                    // PushCondition frame compute + uncompute
                    let mut push = Op::empty();
                    push.kind = OperationType::PushCondition;
                    push.c_condition = cbit;
                    ops.push(push);
                    ops.push(mk_op(OperationType::CCX, anc, a, b));
                    ops.push(mk_op(OperationType::CCX, anc, a, b));
                    let mut pop = Op::empty();
                    pop.kind = OperationType::PopCondition;
                    ops.push(pop);
                } else if mode == 1 {
                    // Op-level c_condition compute + uncompute
                    let mut c1 = mk_op(OperationType::CCX, anc, a, b);
                    c1.c_condition = cbit;
                    ops.push(c1);
                    ops.push(c1);
                } else {
                    // Unconditional compute, conditioned uncompute (after_raw_h!)
                    ops.push(mk_op(OperationType::CCX, anc, a, b));
                    let mut c2 = mk_op(OperationType::CCX, anc, a, b);
                    c2.c_condition = cbit;
                    ops.push(c2);
                }
            }
            // Test all 4 classical bit combinations (b0, b1) x all 16 qubit states = 64 shots!
            let sim_cond = |stream: &[Op]| -> (Vec<u64>, u64) {
                let mut h = sha3::Shake256::default();
                h.update(b"fast-sym-cond-unit");
                let mut xof = h.finalize_xof();
                let mut sim = Simulator::new(nq, 16, &mut xof);
                for k in 0..64usize {
                    for q in 0..4 {
                        if (k >> q) & 1 != 0 { sim.qubits[q] |= 1u64 << k; }
                    }
                    for b in 0..2 {
                        if (k >> (4 + b)) & 1 != 0 { sim.bits[b] |= 1u64 << k; }
                    }
                }
                sim.apply_iter(stream.iter());
                (sim.qubits.clone(), sim.phase)
            };
            let ref_state = sim_cond(&ops);
            let (opt, _) = run(ops, 999, SymOptCfg::default());
            let opt_state = sim_cond(&opt);
            assert_eq!(opt_state, ref_state, "fast_sym cond mismatch trial {trial}");
        }
    }
}
