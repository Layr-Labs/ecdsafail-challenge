//! Exact `0-Q` long-range forward-to-reverse AND-signature parking optimizer (`lane3_sigcut`).
//!
//! Pairs unconditional `Hmr(t, m)`, pre-overwrite wire copies, and unconditional `CCX` products
//! with downstream `CCX(c1, c2, t')` gates across idle-wire corridors (`occ < cap`), proving
//! every equivalence via canonical hash-consed `ExactXag` or tiered MUX-frame 1-UIP CDCL (`UNSAT`),
//! and disposing via zero-target `Swap(vp, t')` or `depth == 0` `Hmr(vp, mf) + CZ(c1, c2, mf)`.

use alloy_primitives::U256;
use sha3::digest::{ExtendableOutput, Update, XofReader};
use sha3::Shake256;
use std::cmp::Reverse;
use std::collections::{BTreeMap, BinaryHeap, HashMap, HashSet};
use std::rc::Rc;
use std::time::Instant;

use crate::circuit::{
    analyze_ops, BitId, Op, OperationType as K, QubitId, QubitOrBit, NO_BIT, NO_QUBIT,
};
use crate::weierstrass_elliptic_curve::WeierstrassEllipticCurve;

#[inline(always)]
fn mix64(mut x: u64) -> u64 {
    x = x.wrapping_add(0x9E37_79B9_7F4A_7C15);
    x = (x ^ (x >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    x = (x ^ (x >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    x ^ (x >> 31)
}

#[inline(always)]
fn mix128(seed: u64, words: &[u64]) -> u128 {
    let mut a = mix64(seed ^ 0x1234_5678_9ABC_DEF0);
    let mut b = mix64(seed ^ 0xFEDC_BA98_7654_3210);
    for &w in words {
        a = mix64(a ^ w);
        b = mix64(b.rotate_left(17) ^ w ^ a);
    }
    ((a as u128) << 64) | (b as u128) | 1
}

#[inline]
fn mk(kind: K, cc: BitId) -> Op {
    let mut o = Op::empty();
    o.kind = kind;
    o.c_condition = cc;
    o
}
#[inline]
fn mk_cx(c1: usize, t: usize, cc: BitId) -> Op {
    let mut o = mk(K::CX, cc);
    o.q_control1 = QubitId(c1 as u64);
    o.q_target = QubitId(t as u64);
    o
}
#[inline]
fn mk_ccx(c1: usize, c2: usize, t: usize, cc: BitId) -> Op {
    let mut o = mk(K::CCX, cc);
    o.q_control1 = QubitId(c1 as u64);
    o.q_control2 = QubitId(c2 as u64);
    o.q_target = QubitId(t as u64);
    o
}
#[inline]
fn mk_x(t: usize, cc: BitId) -> Op {
    let mut o = mk(K::X, cc);
    o.q_target = QubitId(t as u64);
    o
}
#[inline]
fn mk_swap(a: usize, b: usize) -> Op {
    let mut o = mk(K::Swap, NO_BIT);
    o.q_control1 = QubitId(a as u64);
    o.q_target = QubitId(b as u64);
    o
}
#[inline]
fn mk_b0(b: BitId) -> Op {
    let mut o = mk(K::BitStore0, NO_BIT);
    o.c_target = b;
    o
}
#[inline]
fn mk_hmr(t: usize, cb: BitId) -> Op {
    let mut o = mk(K::Hmr, NO_BIT);
    o.q_target = QubitId(t as u64);
    o.c_target = cb;
    o
}
#[inline]
fn mk_cz(c1: usize, t: usize, cc: BitId) -> Op {
    let mut o = mk(K::CZ, cc);
    o.q_control1 = QubitId(c1 as u64);
    o.q_target = QubitId(t as u64);
    o
}

// ============================================================================
// Prover 1: Fast Bounded Canonical Hash-Consed XOR-AND Graph (`ExactXag`)
// ============================================================================

#[derive(Clone)]
struct XagVal {
    c: bool,
    h: u64,
    atoms: Rc<Vec<u32>>,
}
impl XagVal {
    #[inline]
    fn is_zero(&self) -> bool {
        !self.c && self.atoms.is_empty()
    }
    #[inline]
    fn is_one(&self) -> bool {
        self.c && self.atoms.is_empty()
    }
}

#[inline(always)]
fn atom_hash(id: u32) -> u64 {
    mix64((id as u64) ^ 0x517C_C1B7_2722_0A95) | 1
}

struct ExactXag {
    empty: Rc<Vec<u32>>,
    q: Vec<XagVal>,
    next_atom: u32,
    and_intern: HashMap<(u32, u32), u32>,
    xor_intern: HashMap<(u64, Vec<u32>), u32>,
}

impl ExactXag {
    fn new(nq: usize, q_abi: &[bool]) -> Self {
        let empty = Rc::new(Vec::new());
        let zero = XagVal {
            c: false,
            h: 0,
            atoms: empty.clone(),
        };
        let mut xag = Self {
            empty,
            q: vec![zero; nq],
            next_atom: 1,
            and_intern: HashMap::with_capacity(1 << 16),
            xor_intern: HashMap::with_capacity(1 << 15),
        };
        for w in 0..nq {
            if q_abi[w] {
                xag.q[w] = xag.fresh();
            }
        }
        xag
    }
    #[inline]
    fn zero(&self) -> XagVal {
        XagVal {
            c: false,
            h: 0,
            atoms: self.empty.clone(),
        }
    }
    #[inline]
    fn fresh(&mut self) -> XagVal {
        let id = self.next_atom;
        self.next_atom += 1;
        XagVal {
            c: false,
            h: atom_hash(id),
            atoms: Rc::new(vec![id]),
        }
    }
    #[inline]
    fn not(&self, v: &XagVal) -> XagVal {
        XagVal {
            c: !v.c,
            h: v.h,
            atoms: v.atoms.clone(),
        }
    }
    fn xor_slices(&self, a: &[u32], b: &[u32]) -> (u64, Rc<Vec<u32>>) {
        let mut out = Vec::with_capacity(a.len() + b.len());
        let mut h = 0u64;
        let (mut i, mut j) = (0usize, 0usize);
        while i < a.len() && j < b.len() {
            if a[i] < b[j] {
                h ^= atom_hash(a[i]);
                out.push(a[i]);
                i += 1;
            } else if b[j] < a[i] {
                h ^= atom_hash(b[j]);
                out.push(b[j]);
                j += 1;
            } else {
                i += 1;
                j += 1;
            }
        }
        while i < a.len() {
            h ^= atom_hash(a[i]);
            out.push(a[i]);
            i += 1;
        }
        while j < b.len() {
            h ^= atom_hash(b[j]);
            out.push(b[j]);
            j += 1;
        }
        if out.is_empty() {
            (0, self.empty.clone())
        } else {
            (h, Rc::new(out))
        }
    }
    fn xor(&mut self, a: &XagVal, b: &XagVal) -> XagVal {
        let c = a.c ^ b.c;
        if a.atoms.is_empty() {
            return XagVal {
                c,
                h: b.h,
                atoms: b.atoms.clone(),
            };
        }
        if b.atoms.is_empty() {
            return XagVal {
                c,
                h: a.h,
                atoms: a.atoms.clone(),
            };
        }
        if Rc::ptr_eq(&a.atoms, &b.atoms) {
            return XagVal {
                c,
                h: 0,
                atoms: self.empty.clone(),
            };
        }
        let (h, merged) = self.xor_slices(&a.atoms, &b.atoms);
        if merged.len() > 256 {
            self.fresh()
        } else {
            XagVal {
                c,
                h,
                atoms: merged,
            }
        }
    }
    #[inline]
    fn intern_and_pair(&mut self, a: u32, b: u32) -> u32 {
        if a == b {
            return a;
        }
        let key = if a < b { (a, b) } else { (b, a) };
        if let Some(&id) = self.and_intern.get(&key) {
            return id;
        }
        let id = self.next_atom;
        self.next_atom += 1;
        self.and_intern.insert(key, id);
        id
    }
    #[inline]
    fn collapse_xor_to_atom(&mut self, h: u64, atoms: &[u32]) -> u32 {
        if atoms.len() == 1 {
            return atoms[0];
        }
        let key = (h, atoms.to_vec());
        if let Some(&id) = self.xor_intern.get(&key) {
            return id;
        }
        let id = self.next_atom;
        self.next_atom += 1;
        self.xor_intern.insert(key, id);
        id
    }
    fn and(&mut self, a: &XagVal, b: &XagVal) -> XagVal {
        if a.is_zero() || b.is_zero() {
            return self.zero();
        }
        if a.is_one() {
            return b.clone();
        }
        if b.is_one() {
            return a.clone();
        }
        if a.h == b.h && a.atoms.as_slice() == b.atoms.as_slice() {
            return if a.c == b.c { a.clone() } else { self.zero() };
        }
        let (core_h, core_atoms): (u64, Rc<Vec<u32>>) = if a.atoms.len() * b.atoms.len() <= 16 {
            let mut prods = Vec::with_capacity(a.atoms.len() * b.atoms.len());
            for &ua in a.atoms.iter() {
                for &ub in b.atoms.iter() {
                    prods.push(self.intern_and_pair(ua, ub));
                }
            }
            prods.sort_unstable();
            let mut out = Vec::with_capacity(prods.len());
            let mut h = 0u64;
            let mut i = 0usize;
            while i < prods.len() {
                if i + 1 < prods.len() && prods[i] == prods[i + 1] {
                    i += 2;
                } else {
                    h ^= atom_hash(prods[i]);
                    out.push(prods[i]);
                    i += 1;
                }
            }
            if out.is_empty() {
                (0, self.empty.clone())
            } else {
                (h, Rc::new(out))
            }
        } else {
            let ua = self.collapse_xor_to_atom(a.h, &a.atoms);
            let ub = self.collapse_xor_to_atom(b.h, &b.atoms);
            let id = self.intern_and_pair(ua, ub);
            (atom_hash(id), Rc::new(vec![id]))
        };
        let mut res = XagVal {
            c: a.c & b.c,
            h: core_h,
            atoms: core_atoms,
        };
        if a.c {
            let b0 = XagVal {
                c: false,
                h: b.h,
                atoms: b.atoms.clone(),
            };
            res = self.xor(&res, &b0);
        }
        if b.c {
            let a0 = XagVal {
                c: false,
                h: a.h,
                atoms: a.atoms.clone(),
            };
            res = self.xor(&res, &a0);
        }
        res
    }
    fn step(&mut self, o: &Op, conditioned: bool) {
        match o.kind {
            K::Swap => {
                let (a, b) = (o.q_control1.0 as usize, o.q_target.0 as usize);
                if conditioned {
                    self.q[a] = self.fresh();
                    self.q[b] = self.fresh();
                } else {
                    self.q.swap(a, b);
                }
            }
            K::R | K::Hmr => {
                let t = o.q_target.0 as usize;
                self.q[t] = if conditioned {
                    self.fresh()
                } else {
                    self.zero()
                };
            }
            K::X => {
                let t = o.q_target.0 as usize;
                self.q[t] = if conditioned {
                    self.fresh()
                } else {
                    self.not(&self.q[t])
                };
            }
            K::CX => {
                let (c1, t) = (o.q_control1.0 as usize, o.q_target.0 as usize);
                self.q[t] = if conditioned {
                    self.fresh()
                } else {
                    let vt = self.q[t].clone();
                    let vc = self.q[c1].clone();
                    self.xor(&vt, &vc)
                };
            }
            K::CCX => {
                let (c1, c2, t) = (
                    o.q_control1.0 as usize,
                    o.q_control2.0 as usize,
                    o.q_target.0 as usize,
                );
                if conditioned {
                    self.q[t] = self.fresh();
                } else {
                    let v1 = self.q[c1].clone();
                    let v2 = self.q[c2].clone();
                    let p = self.and(&v1, &v2);
                    if p.atoms.len() > 256 {
                        self.q[t] = self.fresh();
                    } else {
                        let vt = self.q[t].clone();
                        self.q[t] = self.xor(&vt, &p);
                    }
                }
            }
            _ => {}
        }
    }
}

// ============================================================================
// PolarHom & Exact Occupancy / Compaction (`ctx_holds` identical semantics)
// ============================================================================

#[derive(Clone, Copy, PartialEq, Eq, Hash, Default, Debug)]
struct Aff128 {
    h: u128,
    c: u8,
}
impl Aff128 {
    const ZERO: Self = Self { h: 0, c: 0 };
    const ONE: Self = Self { h: 0, c: 1 };
    #[inline(always)]
    fn is_zero(self) -> bool {
        self.h == 0 && self.c == 0
    }
    #[inline(always)]
    fn is_one(self) -> bool {
        self.h == 0 && self.c == 1
    }
    #[inline(always)]
    fn xor(self, o: Self) -> Self {
        Self {
            h: self.h ^ o.h,
            c: self.c ^ o.c,
        }
    }
    #[inline(always)]
    fn not(self) -> Self {
        Self {
            h: self.h,
            c: self.c ^ 1,
        }
    }
}

struct PolarHom {
    atoms: u64,
    pfac: HashMap<u128, Vec<u128>>,
}
impl PolarHom {
    fn new() -> Self {
        Self {
            atoms: 0,
            pfac: HashMap::with_capacity(1 << 19),
        }
    }
    #[inline]
    fn fresh(&mut self) -> Aff128 {
        self.atoms += 1;
        Aff128 {
            h: mix128(0xA70, &[self.atoms]),
            c: 0,
        }
    }
    fn core_and(&mut self, ha: u128, hb: u128) -> u128 {
        if ha == hb {
            return ha;
        }
        let mut fs: Vec<u128> = Vec::with_capacity(6);
        for h in [ha, hb] {
            if let Some(sub) = self.pfac.get(&h) {
                fs.extend_from_slice(sub);
            } else {
                fs.push(h);
            }
        }
        fs.sort_unstable();
        fs.dedup();
        if fs.len() == 1 {
            return fs[0];
        }
        let mut words = Vec::with_capacity(fs.len() * 2);
        for &f in &fs {
            words.push(f as u64);
            words.push((f >> 64) as u64);
        }
        let ph = mix128(0xB0D, &words);
        if fs.len() <= 16 {
            self.pfac.entry(ph).or_insert(fs);
        }
        ph
    }
    #[inline]
    fn and(&mut self, a: Aff128, b: Aff128) -> Aff128 {
        if a.is_zero() || b.is_zero() {
            return Aff128::ZERO;
        }
        if a.is_one() {
            return b;
        }
        if b.is_one() {
            return a;
        }
        if a.h == b.h {
            return if a.c == b.c { a } else { Aff128::ZERO };
        }
        let core = self.core_and(a.h, b.h);
        let mut h = core;
        if a.c != 0 {
            h ^= b.h;
        }
        if b.c != 0 {
            h ^= a.h;
        }
        Aff128 { h, c: a.c & b.c }
    }
}

struct LiveSeg {
    start: u32,
    end: u32,
    phys_id: u32,
    next_for_orig: u32,
}

fn find_abi(ops: &[Op]) -> (usize, usize, Vec<bool>, Vec<bool>) {
    let (nq, nb, _, regs) = analyze_ops(ops.iter());
    let (nq, nb) = (nq as usize, nb as usize);
    let mut q_abi = vec![false; nq];
    let mut b_abi = vec![false; nb];
    for r in &regs {
        for slot in r {
            match slot {
                QubitOrBit::Qubit(q) => q_abi[q.0 as usize] = true,
                QubitOrBit::Bit(b) => b_abi[b.0 as usize] = true,
            }
        }
    }
    (nq, nb, q_abi, b_abi)
}

fn compute_occ_and_compact(
    ops: &mut [Op],
    cap_limit: usize,
    do_remap: bool,
) -> (Vec<i32>, i32, Vec<u8>, Vec<u32>, Vec<LiveSeg>) {
    let n = ops.len();
    let (nq, nb, q_abi, b_abi) = find_abi(ops);
    let mut ph = PolarHom::new();
    let mut qv = vec![Aff128::ZERO; nq];
    let mut bv = vec![Aff128::ZERO; nb];
    let mut bver = vec![0u32; nb];
    for q in 0..nq {
        if q_abi[q] {
            qv[q] = ph.fresh();
        }
    }
    for b in 0..nb {
        if b_abi[b] {
            bv[b] = ph.fresh();
        }
    }
    let mut q_head = vec![u32::MAX; nq];
    let mut q_tail = vec![u32::MAX; nq];
    let mut q_cur = vec![u32::MAX; nq];
    let mut q_min_d = vec![0u32; nq];
    let mut q_min_f = vec![0u32; nq];
    let mut q_common_cc: Vec<Option<(u64, u32)>> = vec![None; nq];
    let mut qsegs: Vec<LiveSeg> = Vec::with_capacity(1 << 18);

    let (mut b_head, mut b_tail, mut b_cur) =
        (vec![u32::MAX; nb], vec![u32::MAX; nb], vec![u32::MAX; nb]);
    let mut bsegs: Vec<LiveSeg> = if do_remap {
        Vec::with_capacity(65536)
    } else {
        Vec::new()
    };

    let mut fstack: Vec<(u32, Aff128)> = Vec::with_capacity(32);
    let mut base_cond = Aff128::ONE;
    let mut next_fid = 1u32;
    let mut op_flags = if !do_remap { vec![0u8; n] } else { Vec::new() };

    for (i, o) in ops.iter().enumerate() {
        let iu = i as u32;
        if matches!(o.kind, K::Register | K::AppendToRegister | K::DebugPrint) {
            continue;
        }
        if do_remap && o.c_condition != NO_BIT {
            let bi = o.c_condition.0 as usize;
            if bi < nb && !b_abi[bi] {
                if b_cur[bi] == u32::MAX {
                    let s = bsegs.len() as u32;
                    bsegs.push(LiveSeg {
                        start: 0,
                        end: iu,
                        phys_id: u32::MAX,
                        next_for_orig: u32::MAX,
                    });
                    if b_head[bi] == u32::MAX {
                        b_head[bi] = s;
                    } else {
                        bsegs[b_tail[bi] as usize].next_for_orig = s;
                    }
                    b_tail[bi] = s;
                    b_cur[bi] = s;
                } else {
                    bsegs[b_cur[bi] as usize].end = iu;
                }
            }
        }
        match o.kind {
            K::PushCondition => {
                let b = o.c_condition.0 as usize;
                fstack.push((next_fid, base_cond));
                next_fid += 1;
                base_cond = ph.and(base_cond, bv[b]);
                continue;
            }
            K::PopCondition => {
                if let Some((_, prev)) = fstack.pop() {
                    base_cond = prev;
                }
                continue;
            }
            _ => {}
        }
        let sp = fstack.len() as u32;
        let cur_fid = fstack.last().map(|x| x.0).unwrap_or(0);
        if !do_remap {
            let d_eff = (sp + u32::from(o.c_condition != NO_BIT)).min(7) as u8;
            let mut fl = d_eff << 2;
            if sp == 0 && o.c_condition == NO_BIT {
                fl |= 1;
            }
            if o.q_target != NO_QUBIT && qv[o.q_target.0 as usize].is_zero() {
                fl |= 2;
            }
            op_flags[i] = fl;
        }

        if do_remap && o.c_target != NO_BIT {
            let bi = o.c_target.0 as usize;
            if bi < nb && !b_abi[bi] {
                let is_uncond_def = sp == 0
                    && o.c_condition == NO_BIT
                    && matches!(o.kind, K::Hmr | K::BitStore0 | K::BitStore1);
                if is_uncond_def || b_cur[bi] == u32::MAX {
                    let s = bsegs.len() as u32;
                    bsegs.push(LiveSeg {
                        start: if is_uncond_def { iu } else { 0 },
                        end: iu,
                        phys_id: u32::MAX,
                        next_for_orig: u32::MAX,
                    });
                    if b_head[bi] == u32::MAX {
                        b_head[bi] = s;
                    } else {
                        bsegs[b_tail[bi] as usize].next_for_orig = s;
                    }
                    b_tail[bi] = s;
                    b_cur[bi] = s;
                } else {
                    bsegs[b_cur[bi] as usize].end = iu;
                }
            }
        }
        let op_cc_tag = if o.c_condition != NO_BIT {
            Some((o.c_condition.0, bver[o.c_condition.0 as usize]))
        } else {
            None
        };

        let touched = [o.q_control2, o.q_control1, o.q_target];
        for qid in touched {
            if qid == NO_QUBIT {
                continue;
            }
            let q = qid.0 as usize;
            if q >= nq || q_abi[q] {
                continue;
            }
            let writes = (matches!(o.kind, K::X | K::CX | K::CCX | K::Hmr | K::R)
                && o.q_target.0 as usize == q)
                || (o.kind == K::Swap
                    && (o.q_target.0 as usize == q || o.q_control1.0 as usize == q));
            if q_cur[q] == u32::MAX {
                let s = qsegs.len() as u32;
                qsegs.push(LiveSeg {
                    start: iu,
                    end: iu,
                    phys_id: u32::MAX,
                    next_for_orig: u32::MAX,
                });
                if q_head[q] == u32::MAX {
                    q_head[q] = s;
                } else {
                    qsegs[q_tail[q] as usize].next_for_orig = s;
                }
                q_tail[q] = s;
                q_cur[q] = s;
                q_min_d[q] = sp;
                q_min_f[q] = cur_fid;
                q_common_cc[q] = if writes { op_cc_tag } else { None };
            } else {
                qsegs[q_cur[q] as usize].end = iu;
                while q_min_d[q] > 0
                    && (sp < q_min_d[q] || fstack[q_min_d[q] as usize - 1].0 != q_min_f[q])
                {
                    q_min_d[q] -= 1;
                    q_min_f[q] = if q_min_d[q] > 0 {
                        fstack[q_min_d[q] as usize - 1].0
                    } else {
                        0
                    };
                }
                if writes
                    && q_common_cc[q] != op_cc_tag
                    && (!matches!(o.kind, K::Hmr | K::R) || o.q_target.0 as usize != q)
                {
                    q_common_cc[q] = None;
                }
            }
            if o.kind == K::Swap {
                q_min_d[q] = 0;
                q_min_f[q] = 0;
                q_common_cc[q] = None;
            }
        }

        let eff = if o.c_condition != NO_BIT {
            ph.and(base_cond, bv[o.c_condition.0 as usize])
        } else {
            base_cond
        };
        match o.kind {
            K::X => qv[o.q_target.0 as usize] = qv[o.q_target.0 as usize].xor(eff),
            K::CX => {
                let d = ph.and(eff, qv[o.q_control1.0 as usize]);
                qv[o.q_target.0 as usize] = qv[o.q_target.0 as usize].xor(d);
            }
            K::CCX => {
                let p = ph.and(qv[o.q_control1.0 as usize], qv[o.q_control2.0 as usize]);
                let d = ph.and(eff, p);
                qv[o.q_target.0 as usize] = qv[o.q_target.0 as usize].xor(d);
            }
            K::Swap => {
                let (a, b) = (o.q_control1.0 as usize, o.q_target.0 as usize);
                let d = ph.and(eff, qv[a].xor(qv[b]));
                qv[a] = qv[a].xor(d);
                qv[b] = qv[b].xor(d);
            }
            K::Hmr | K::R => {
                if o.kind == K::Hmr {
                    let b = o.c_target.0 as usize;
                    let m = ph.fresh();
                    bv[b] = bv[b].xor(ph.and(eff, bv[b].xor(m)));
                    bver[b] += 1;
                }
                let t = o.q_target.0 as usize;
                qv[t] = ph.and(qv[t], eff.not());
            }
            K::BitInvert => {
                bv[o.c_target.0 as usize] = bv[o.c_target.0 as usize].xor(eff);
                bver[o.c_target.0 as usize] += 1;
            }
            K::BitStore0 => {
                bv[o.c_target.0 as usize] = ph.and(bv[o.c_target.0 as usize], eff.not());
                bver[o.c_target.0 as usize] += 1;
            }
            K::BitStore1 => {
                bv[o.c_target.0 as usize] =
                    ph.and(bv[o.c_target.0 as usize].not(), eff.not()).not();
                bver[o.c_target.0 as usize] += 1;
            }
            _ => {}
        }

        for qid in touched {
            if qid == NO_QUBIT {
                continue;
            }
            let q = qid.0 as usize;
            if q >= nq || q_abi[q] || q_cur[q] == u32::MAX {
                continue;
            }
            let sym_z = qv[q].is_zero();
            let frame_ok = sp == q_min_d[q] && (sp == 0 || cur_fid == q_min_f[q]);
            let cc_ok =
                o.c_condition == NO_BIT || (op_cc_tag.is_some() && q_common_cc[q] == op_cc_tag);
            let c_rst =
                matches!(o.kind, K::Hmr | K::R) && o.q_target.0 as usize == q && frame_ok && cc_ok;
            if matches!(o.kind, K::Hmr | K::R)
                && o.q_target.0 as usize == q
                && !c_rst
                && q_common_cc[q] != op_cc_tag
            {
                q_common_cc[q] = None;
            }
            if sym_z || c_rst {
                qsegs[q_cur[q] as usize].end = iu;
                q_cur[q] = u32::MAX;
                qv[q] = Aff128::ZERO;
                q_common_cc[q] = None;
            }
        }
    }

    let mut diff = vec![0i32; n + 2];
    for q in 0..nq {
        if q_abi[q] {
            diff[0] += 1;
            diff[n] -= 1;
        }
    }
    for seg in &qsegs {
        diff[seg.start as usize] += 1;
        diff[seg.end as usize + 1] -= 1;
    }
    let mut occ = vec![0i32; n];
    let (mut cur, mut peak) = (0i32, 0i32);
    for i in 0..n {
        cur += diff[i];
        occ[i] = cur;
        if cur > peak {
            peak = cur;
        }
    }

    if do_remap {
        let color_greedy =
            |segs: &mut [LiveSeg], order: Option<&[usize]>, locked: &[bool]| -> u32 {
                let mut active: BinaryHeap<Reverse<(u32, u32)>> = BinaryHeap::new();
                let mut free_ids: BinaryHeap<Reverse<u32>> = BinaryHeap::new();
                let mut next_id = 0u32;
                let mut max_used = locked
                    .iter()
                    .enumerate()
                    .filter(|x| *x.1)
                    .map(|x| x.0 as u32 + 1)
                    .max()
                    .unwrap_or(0);
                let cnt = order.map_or(segs.len(), |o| o.len());
                for idx in 0..cnt {
                    let si = order.map_or(idx, |o| o[idx]);
                    let st = segs[si].start;
                    while let Some(&Reverse((end, pid))) = active.peek() {
                        if end < st {
                            active.pop();
                            free_ids.push(Reverse(pid));
                        } else {
                            break;
                        }
                    }
                    let pid = if let Some(Reverse(f)) = free_ids.pop() {
                        f
                    } else {
                        while (next_id as usize) < locked.len() && locked[next_id as usize] {
                            next_id += 1;
                        }
                        let p = next_id;
                        next_id += 1;
                        p
                    };
                    segs[si].phys_id = pid;
                    max_used = max_used.max(pid + 1);
                    active.push(Reverse((segs[si].end, pid)));
                }
                max_used
            };

        let max_q = color_greedy(&mut qsegs, None, &q_abi);
        assert!(
            max_q as usize <= cap_limit,
            "remapped Q={} > {}",
            max_q,
            cap_limit
        );

        if !bsegs.is_empty() {
            let mut b_order = Vec::with_capacity(bsegs.len());
            for (s, seg) in bsegs.iter().enumerate() {
                if seg.start == 0 {
                    b_order.push(s);
                }
            }
            for (s, seg) in bsegs.iter().enumerate() {
                if seg.start > 0 {
                    b_order.push(s);
                }
            }
            let _ = color_greedy(&mut bsegs, Some(&b_order), &b_abi);
        }

        let has_bsegs = !bsegs.is_empty();
        let mut cur_qseg = q_head.clone();
        let mut cur_bseg = b_head;
        for (i, o) in ops.iter_mut().enumerate() {
            if matches!(o.kind, K::Register | K::AppendToRegister | K::DebugPrint) {
                continue;
            }
            let iu = i as u32;
            if has_bsegs && o.c_condition != NO_BIT {
                let bi = o.c_condition.0 as usize;
                if bi < nb && !b_abi[bi] {
                    let mut s = cur_bseg[bi];
                    while s != u32::MAX && bsegs[s as usize].end < iu {
                        s = bsegs[s as usize].next_for_orig;
                    }
                    cur_bseg[bi] = s;
                    if s != u32::MAX {
                        o.c_condition = BitId(bsegs[s as usize].phys_id as u64);
                    }
                }
            }
            if matches!(o.kind, K::PushCondition | K::PopCondition) {
                continue;
            }
            if has_bsegs && o.c_target != NO_BIT {
                let bi = o.c_target.0 as usize;
                if bi < nb && !b_abi[bi] {
                    let mut s = cur_bseg[bi];
                    while s != u32::MAX && bsegs[s as usize].end < iu {
                        s = bsegs[s as usize].next_for_orig;
                    }
                    if s != u32::MAX
                        && bsegs[s as usize].next_for_orig != u32::MAX
                        && bsegs[bsegs[s as usize].next_for_orig as usize].start == iu
                    {
                        s = bsegs[s as usize].next_for_orig;
                    }
                    cur_bseg[bi] = s;
                    if s != u32::MAX {
                        o.c_target = BitId(bsegs[s as usize].phys_id as u64);
                    }
                }
            }
            for qref in [&mut o.q_control2, &mut o.q_control1, &mut o.q_target] {
                if *qref == NO_QUBIT {
                    continue;
                }
                let orig = qref.0 as usize;
                if orig >= nq || q_abi[orig] {
                    continue;
                }
                let mut s = cur_qseg[orig];
                while s != u32::MAX && qsegs[s as usize].end < iu {
                    s = qsegs[s as usize].next_for_orig;
                }
                cur_qseg[orig] = s;
                assert!(s != u32::MAX, "missing segment for q={} at i={}", orig, i);
                *qref = QubitId(qsegs[s as usize].phys_id as u64);
            }
        }
    }

    (occ, peak, op_flags, q_head, qsegs)
}

fn pass_cond_fast(ops: Vec<Op>) -> Vec<Op> {
    #[derive(Clone, Copy, PartialEq, Eq)]
    enum Val {
        Zero,
        One,
        Unk,
    }
    let tri_and = |a: Val, b: Val| match (a, b) {
        (Val::Zero, _) | (_, Val::Zero) => Val::Zero,
        (Val::One, Val::One) => Val::One,
        _ => Val::Unk,
    };
    let flip_val = |v: Val, eff: Val| {
        if eff != Val::One {
            Val::Unk
        } else {
            match v {
                Val::Zero => Val::One,
                Val::One => Val::Zero,
                Val::Unk => Val::Unk,
            }
        }
    };
    let supports_cond = |k: K| {
        !matches!(
            k,
            K::DebugPrint | K::Register | K::AppendToRegister | K::PushCondition | K::PopCondition
        )
    };
    let writes_bit = |k: K| matches!(k, K::Hmr | K::BitStore0 | K::BitStore1 | K::BitInvert);

    let (_, _, _, b_abi) = find_abi(&ops);
    let mut cbit: Vec<Val> = b_abi
        .iter()
        .map(|&inp| if inp { Val::Unk } else { Val::Zero })
        .collect();
    let (mut tmp, mut stack, mut base) =
        (Vec::with_capacity(ops.len()), Vec::with_capacity(16), Val::One);

    for mut op in ops {
        match op.kind {
            K::PushCondition => {
                let bv = cbit[op.c_condition.0 as usize];
                stack.push((base, bv == Val::One));
                if bv != Val::One {
                    base = tri_and(base, bv);
                    tmp.push(op);
                }
            }
            K::PopCondition => {
                if let Some((prev, elided)) = stack.pop() {
                    base = prev;
                    if elided {
                        continue;
                    }
                }
                tmp.push(op);
            }
            k if !supports_cond(k) => tmp.push(op),
            _ => {
                let op_c = if op.c_condition == NO_BIT {
                    Val::One
                } else {
                    cbit[op.c_condition.0 as usize]
                };
                let eff = tri_and(base, op_c);
                if eff == Val::Zero {
                    continue;
                }
                if op.c_condition != NO_BIT && op_c == Val::One {
                    op.c_condition = NO_BIT;
                }
                if op.c_target != NO_BIT {
                    let bi = op.c_target.0 as usize;
                    let cur = cbit[bi];
                    cbit[bi] = match op.kind {
                        K::Hmr => Val::Unk,
                        K::BitStore0 => {
                            if eff == Val::One || cur == Val::Zero {
                                Val::Zero
                            } else {
                                Val::Unk
                            }
                        }
                        K::BitStore1 => {
                            if eff == Val::One || cur == Val::One {
                                Val::One
                            } else {
                                Val::Unk
                            }
                        }
                        K::BitInvert => flip_val(cur, eff),
                        _ => cur,
                    };
                }
                tmp.push(op);
            }
        }
    }
    let mut out = Vec::with_capacity(tmp.len());
    let (mut i, n) = (0usize, tmp.len());
    while i < n {
        if tmp[i].kind == K::PushCondition {
            if i + 1 < n && tmp[i + 1].kind == K::PopCondition {
                i += 2;
                continue;
            }
            let mut end = None;
            for j in (i + 1)..n.min(i + 66) {
                if tmp[j].kind == K::PushCondition {
                    break;
                }
                if tmp[j].kind == K::PopCondition {
                    end = Some(j);
                    break;
                }
            }
            if let Some(j) = end {
                let b = tmp[i].c_condition;
                let can = (i + 1..j).all(|k| {
                    supports_cond(tmp[k].kind)
                        && tmp[k].c_condition == NO_BIT
                        && !(writes_bit(tmp[k].kind) && tmp[k].c_target == b)
                });
                if can {
                    for k in (i + 1)..j {
                        let mut o = tmp[k];
                        o.c_condition = b;
                        out.push(o);
                    }
                    i = j + 1;
                    continue;
                }
            }
        }
        out.push(tmp[i]);
        i += 1;
    }
    out
}

// ============================================================================
// Prover 2: Tiered `gates_after_loan` MUX-Frame 1-UIP CDCL SAT
// Supports Affine, Const, UncompAff, LoanHold (Hmr/Copy), and ProdHold (CCX)!
// ============================================================================

const LIT_C0: u32 = 0;
const LIT_C1: u32 = 1;
const NONE_LIT: u32 = u32::MAX;
#[inline]
fn lit_neg(l: u32) -> u32 {
    l ^ 1
}
#[inline]
fn lit_var(l: u32) -> usize {
    (l >> 1) as usize
}
#[inline]
fn lit_pol(l: u32) -> i8 {
    if (l & 1) != 0 { -1 } else { 1 }
}

struct CdclSat {
    n_vars: usize,
    max_vars: usize,
    max_conflicts: u32,
    conflicts: u32,
    unsat: bool,
    clauses: Vec<Vec<u32>>,
    watches: Vec<Vec<usize>>,
    vals: Vec<i8>,
    level: Vec<u32>,
    reason: Vec<usize>,
    trail: Vec<usize>,
    trail_lim: Vec<usize>,
    qhead: usize,
    seen: Vec<u32>,
    seen_tok: u32,
    activity: Vec<f64>,
    var_inc: f64,
    phase: Vec<i8>,
    heap: Vec<usize>,
    heap_pos: Vec<usize>,
    cse: HashMap<(u8, u32, u32), u32>,
}

impl CdclSat {
    fn new(max_vars: usize, max_conflicts: u32) -> Self {
        let mut s = Self {
            n_vars: 1,
            max_vars,
            max_conflicts,
            conflicts: 0,
            unsat: false,
            clauses: Vec::with_capacity(4096),
            watches: Vec::with_capacity(2048),
            vals: Vec::with_capacity(2048),
            level: Vec::with_capacity(2048),
            reason: Vec::with_capacity(2048),
            trail: Vec::with_capacity(2048),
            trail_lim: Vec::with_capacity(64),
            qhead: 0,
            seen: Vec::with_capacity(2048),
            seen_tok: 1,
            activity: Vec::with_capacity(2048),
            var_inc: 1.0,
            phase: Vec::with_capacity(2048),
            heap: Vec::with_capacity(2048),
            heap_pos: Vec::with_capacity(2048),
            cse: HashMap::with_capacity(2048),
        };
        s.init_c0();
        s
    }
    fn init_c0(&mut self) {
        self.vals.push(-1);
        self.level.push(0);
        self.reason.push(usize::MAX);
        self.watches.push(Vec::new());
        self.watches.push(Vec::new());
        self.seen.push(0);
        self.activity.push(0.0);
        self.phase.push(-1);
        self.heap_pos.push(usize::MAX);
        self.trail.push(0);
        self.qhead = 1;
    }
    fn reset(&mut self, max_vars: usize, max_conflicts: u32) {
        self.n_vars = 1;
        self.max_vars = max_vars;
        self.max_conflicts = max_conflicts;
        self.conflicts = 0;
        self.unsat = false;
        self.clauses.clear();
        self.watches.clear();
        self.vals.clear();
        self.level.clear();
        self.reason.clear();
        self.trail.clear();
        self.trail_lim.clear();
        self.seen.clear();
        self.seen_tok = 1;
        self.activity.clear();
        self.var_inc = 1.0;
        self.phase.clear();
        self.heap.clear();
        self.heap_pos.clear();
        self.cse.clear();
        self.init_c0();
    }
    #[inline]
    fn heap_up(&mut self, mut i: usize) {
        let v = self.heap[i];
        let av = self.activity[v];
        while i > 0 {
            let p = (i - 1) >> 1;
            let pv = self.heap[p];
            if av <= self.activity[pv] {
                break;
            }
            self.heap[i] = pv;
            self.heap_pos[pv] = i;
            i = p;
        }
        self.heap[i] = v;
        self.heap_pos[v] = i;
    }
    #[inline]
    fn heap_down(&mut self, mut i: usize) {
        let n = self.heap.len();
        let v = self.heap[i];
        let av = self.activity[v];
        loop {
            let l = (i << 1) + 1;
            if l >= n {
                break;
            }
            let r = l + 1;
            let c = if r < n && self.activity[self.heap[r]] > self.activity[self.heap[l]] {
                r
            } else {
                l
            };
            let cv = self.heap[c];
            if av >= self.activity[cv] {
                break;
            }
            self.heap[i] = cv;
            self.heap_pos[cv] = i;
            i = c;
        }
        self.heap[i] = v;
        self.heap_pos[v] = i;
    }
    #[inline]
    fn heap_insert(&mut self, v: usize) {
        if self.heap_pos[v] != usize::MAX {
            return;
        }
        let i = self.heap.len();
        self.heap.push(v);
        self.heap_pos[v] = i;
        self.heap_up(i);
    }
    #[inline]
    fn heap_pop(&mut self) -> Option<usize> {
        let top = *self.heap.first()?;
        self.heap_pos[top] = usize::MAX;
        let last = self.heap.pop().unwrap();
        if !self.heap.is_empty() {
            self.heap[0] = last;
            self.heap_pos[last] = 0;
            self.heap_down(0);
        }
        Some(top)
    }
    fn new_var(&mut self) -> Option<u32> {
        if self.n_vars >= self.max_vars {
            return None;
        }
        let v = self.n_vars;
        self.n_vars += 1;
        self.vals.push(0);
        self.level.push(0);
        self.reason.push(usize::MAX);
        self.watches.push(Vec::new());
        self.watches.push(Vec::new());
        self.seen.push(0);
        self.activity.push(0.0);
        self.phase.push(-1);
        self.heap_pos.push(usize::MAX);
        self.heap_insert(v);
        Some((v as u32) << 1)
    }
    #[inline]
    fn lit_val(&self, l: u32) -> i8 {
        self.vals[lit_var(l)] * lit_pol(l)
    }
    #[inline]
    fn enqueue(&mut self, l: u32, r: usize) -> bool {
        let lv = self.lit_val(l);
        if lv != 0 {
            return lv > 0;
        }
        let v = lit_var(l);
        self.vals[v] = lit_pol(l);
        self.level[v] = self.trail_lim.len() as u32;
        self.reason[v] = r;
        self.trail.push(v);
        true
    }
    fn add_clause(&mut self, mut cl: Vec<u32>) -> bool {
        if self.unsat {
            return false;
        }
        let mut j = 0;
        for i in 0..cl.len() {
            let l = cl[i];
            let lv = self.lit_val(l);
            if lv > 0 {
                return true;
            }
            if lv < 0 {
                continue;
            }
            let mut dup = false;
            for k in 0..j {
                if cl[k] == l {
                    dup = true;
                    break;
                }
                if cl[k] == lit_neg(l) {
                    return true;
                }
            }
            if !dup {
                cl[j] = l;
                j += 1;
            }
        }
        cl.truncate(j);
        if cl.is_empty() {
            self.unsat = true;
            return false;
        }
        if cl.len() == 1 {
            if !self.enqueue(cl[0], usize::MAX) {
                self.unsat = true;
                return false;
            }
            return self.propagate().is_none();
        }
        let cid = self.clauses.len();
        self.watches[lit_neg(cl[0]) as usize].push(cid);
        self.watches[lit_neg(cl[1]) as usize].push(cid);
        self.clauses.push(cl);
        true
    }
    fn add_eq(&mut self, a: u32, b: u32) -> bool {
        if a == b {
            return true;
        }
        if a == lit_neg(b) {
            self.unsat = true;
            return false;
        }
        if a == LIT_C0 {
            return self.add_clause(vec![lit_neg(b)]);
        }
        if a == LIT_C1 {
            return self.add_clause(vec![b]);
        }
        if b == LIT_C0 {
            return self.add_clause(vec![lit_neg(a)]);
        }
        if b == LIT_C1 {
            return self.add_clause(vec![a]);
        }
        self.add_clause(vec![lit_neg(a), b]) && self.add_clause(vec![a, lit_neg(b)])
    }
    fn add_xor(&mut self, a: u32, b: u32, y: u32) -> bool {
        if a == LIT_C0 {
            return self.add_eq(y, b);
        }
        if a == LIT_C1 {
            return self.add_eq(y, lit_neg(b));
        }
        if b == LIT_C0 {
            return self.add_eq(y, a);
        }
        if b == LIT_C1 {
            return self.add_eq(y, lit_neg(a));
        }
        if a == b {
            return self.add_eq(y, LIT_C0);
        }
        if a == lit_neg(b) {
            return self.add_eq(y, LIT_C1);
        }
        self.add_clause(vec![lit_neg(a), lit_neg(b), lit_neg(y)])
            && self.add_clause(vec![lit_neg(a), b, y])
            && self.add_clause(vec![a, lit_neg(b), y])
            && self.add_clause(vec![a, b, lit_neg(y)])
    }
    fn add_and(&mut self, a: u32, b: u32, y: u32) -> bool {
        if a == LIT_C0 || b == LIT_C0 || a == lit_neg(b) {
            return self.add_eq(y, LIT_C0);
        }
        if a == LIT_C1 {
            return self.add_eq(y, b);
        }
        if b == LIT_C1 || a == b {
            return self.add_eq(y, a);
        }
        self.add_clause(vec![lit_neg(y), a])
            && self.add_clause(vec![lit_neg(y), b])
            && self.add_clause(vec![y, lit_neg(a), lit_neg(b)])
    }
    fn mk_and(&mut self, mut a: u32, mut b: u32) -> Option<u32> {
        if a == LIT_C0 || b == LIT_C0 || a == lit_neg(b) {
            return Some(LIT_C0);
        }
        if a == LIT_C1 {
            return Some(b);
        }
        if b == LIT_C1 || a == b {
            return Some(a);
        }
        if a > b {
            std::mem::swap(&mut a, &mut b);
        }
        if let Some(&y) = self.cse.get(&(0, a, b)) {
            return Some(y);
        }
        let y = self.new_var()?;
        if !self.add_and(a, b, y) {
            return Some(y);
        }
        self.cse.insert((0, a, b), y);
        Some(y)
    }
    fn mk_xor(&mut self, mut a: u32, mut b: u32) -> Option<u32> {
        if a == LIT_C0 {
            return Some(b);
        }
        if a == LIT_C1 {
            return Some(lit_neg(b));
        }
        if b == LIT_C0 {
            return Some(a);
        }
        if b == LIT_C1 {
            return Some(lit_neg(a));
        }
        if a == b {
            return Some(LIT_C0);
        }
        if a == lit_neg(b) {
            return Some(LIT_C1);
        }
        let flip = (a ^ b) & 1;
        a &= !1;
        b &= !1;
        if a > b {
            std::mem::swap(&mut a, &mut b);
        }
        if let Some(&y) = self.cse.get(&(1, a, b)) {
            return Some(y ^ flip);
        }
        let y = self.new_var()?;
        if !self.add_xor(a, b, y) {
            return Some(y ^ flip);
        }
        self.cse.insert((1, a, b), y);
        Some(y ^ flip)
    }
    fn propagate(&mut self) -> Option<usize> {
        while self.qhead < self.trail.len() {
            let v = self.trail[self.qhead];
            self.qhead += 1;
            let true_lit = ((v as u32) << 1) | u32::from(self.vals[v] < 0);
            let mut ws = std::mem::take(&mut self.watches[true_lit as usize]);
            let (mut i, mut confl) = (0, None);
            while i < ws.len() {
                let cid = ws[i];
                let cl = &mut self.clauses[cid];
                let fl = lit_neg(true_lit);
                if cl[0] == fl {
                    cl.swap(0, 1);
                }
                let first = cl[0];
                if self.vals[lit_var(first)] * lit_pol(first) > 0 {
                    i += 1;
                    continue;
                }
                let mut found = false;
                for k in 2..cl.len() {
                    let lk = cl[k];
                    if self.vals[lit_var(lk)] * lit_pol(lk) >= 0 {
                        cl.swap(1, k);
                        self.watches[lit_neg(cl[1]) as usize].push(cid);
                        ws.swap_remove(i);
                        found = true;
                        break;
                    }
                }
                if found {
                    continue;
                }
                if self.vals[lit_var(first)] * lit_pol(first) < 0 {
                    confl = Some(cid);
                    break;
                }
                self.enqueue(first, cid);
                i += 1;
            }
            if !self.watches[true_lit as usize].is_empty() {
                let extra = std::mem::take(&mut self.watches[true_lit as usize]);
                ws.extend(extra);
            }
            self.watches[true_lit as usize] = ws;
            if confl.is_some() {
                self.qhead = self.trail.len();
                return confl;
            }
        }
        None
    }
    fn bump(&mut self, v: usize) {
        self.activity[v] += self.var_inc;
        if self.activity[v] > 1e100 {
            for a in &mut self.activity {
                *a *= 1e-100;
            }
            self.var_inc *= 1e-100;
        }
        let hp = self.heap_pos[v];
        if hp != usize::MAX {
            self.heap_up(hp);
        }
    }
    fn backtrack(&mut self, lvl: u32) {
        let lim = self.trail_lim[lvl as usize];
        while self.trail.len() > lim {
            let v = self.trail.pop().unwrap();
            self.phase[v] = self.vals[v];
            self.vals[v] = 0;
            self.reason[v] = usize::MAX;
            self.heap_insert(v);
        }
        self.trail_lim.truncate(lvl as usize);
        self.qhead = self.trail.len();
    }
    fn analyze(&mut self, mut confl: usize) -> (Vec<u32>, u32) {
        self.seen_tok = self.seen_tok.wrapping_add(1);
        if self.seen_tok == 0 {
            self.seen.fill(0);
            self.seen_tok = 1;
        }
        let (tok, dl) = (self.seen_tok, self.trail_lim.len() as u32);
        let mut learnt = vec![0u32];
        let (mut path_c, mut idx, mut p) = (0u32, self.trail.len(), NONE_LIT);
        loop {
            let start = if p == NONE_LIT { 0 } else { 1 };
            let cl_len = self.clauses[confl].len();
            for k in start..cl_len {
                let q = self.clauses[confl][k];
                let v = lit_var(q);
                if self.seen[v] != tok && self.level[v] > 0 {
                    self.seen[v] = tok;
                    self.bump(v);
                    if self.level[v] >= dl {
                        path_c += 1;
                    } else {
                        learnt.push(q);
                    }
                }
            }
            loop {
                idx -= 1;
                let v = self.trail[idx];
                if self.seen[v] == tok {
                    p = ((v as u32) << 1) | u32::from(self.vals[v] < 0);
                    break;
                }
            }
            confl = self.reason[lit_var(p)];
            self.seen[lit_var(p)] = 0;
            path_c -= 1;
            if path_c == 0 {
                break;
            }
        }
        learnt[0] = lit_neg(p);
        let mut bt = 0u32;
        if learnt.len() > 1 {
            let mut best = 1;
            for i in 2..learnt.len() {
                if self.level[lit_var(learnt[i])] > self.level[lit_var(learnt[best])] {
                    best = i;
                }
            }
            learnt.swap(1, best);
            bt = self.level[lit_var(learnt[1])];
        }
        self.var_inc *= 1.05;
        (learnt, bt)
    }
    fn solve(&mut self) -> i32 {
        if self.unsat {
            return 1;
        }
        loop {
            if let Some(confl) = self.propagate() {
                self.conflicts += 1;
                if self.trail_lim.is_empty() {
                    return 1;
                }
                if self.conflicts > self.max_conflicts {
                    return -1;
                }
                let (learnt, bt) = self.analyze(confl);
                self.backtrack(bt);
                if learnt.len() == 1 {
                    if !self.enqueue(learnt[0], usize::MAX) {
                        return 1;
                    }
                } else {
                    let cid = self.clauses.len();
                    let l0 = learnt[0];
                    self.watches[lit_neg(l0) as usize].push(cid);
                    self.watches[lit_neg(learnt[1]) as usize].push(cid);
                    self.clauses.push(learnt);
                    self.enqueue(l0, cid);
                }
            } else {
                let mut best_v = 0usize;
                while let Some(v) = self.heap_pop() {
                    if self.vals[v] == 0 {
                        best_v = v;
                        break;
                    }
                }
                if best_v == 0 {
                    return 0;
                }
                self.trail_lim.push(self.trail.len());
                self.enqueue(
                    ((best_v as u32) << 1) | u32::from(self.phase[best_v] < 0),
                    usize::MAX,
                );
            }
        }
    }
}

struct ConeCtx {
    sat: CdclSat,
    q_lit: Vec<u32>,
    b_lit: Vec<u32>,
    dirty_q: Vec<usize>,
    dirty_b: Vec<usize>,
}
impl ConeCtx {
    fn new(nq: usize, nb: usize) -> Self {
        Self {
            sat: CdclSat::new(131072, 3000),
            q_lit: vec![NONE_LIT; nq],
            b_lit: vec![NONE_LIT; nb],
            dirty_q: Vec::with_capacity(512),
            dirty_b: Vec::with_capacity(256),
        }
    }
    fn reset(&mut self, max_vars: usize, max_conflicts: u32) {
        self.sat.reset(max_vars, max_conflicts);
        for &q in &self.dirty_q {
            self.q_lit[q] = NONE_LIT;
        }
        for &b in &self.dirty_b {
            self.b_lit[b] = NONE_LIT;
        }
        self.dirty_q.clear();
        self.dirty_b.clear();
    }
    #[inline]
    fn set_q(&mut self, q: usize, l: u32) {
        if self.q_lit[q] == NONE_LIT && l != NONE_LIT {
            self.dirty_q.push(q);
        }
        self.q_lit[q] = l;
    }
    #[inline]
    fn set_b(&mut self, b: usize, l: u32) {
        if self.b_lit[b] == NONE_LIT && l != NONE_LIT {
            self.dirty_b.push(b);
        }
        self.b_lit[b] = l;
    }
    fn get_q(&mut self, q: usize) -> Option<u32> {
        if self.q_lit[q] == NONE_LIT {
            let l = self.sat.new_var()?;
            self.set_q(q, l);
        }
        Some(self.q_lit[q])
    }
    fn get_b(&mut self, b: usize) -> Option<u32> {
        if self.b_lit[b] == NONE_LIT {
            let l = self.sat.new_var()?;
            self.set_b(b, l);
        }
        Some(self.b_lit[b])
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum MuxQuery {
    LocalAffine,
    LocalConst(u8),
    LoanHold,
    ProdHold(usize),  // second control `prod_q2`
}

#[allow(clippy::too_many_arguments)]
fn prove_exact_mux(
    ctx: &mut ConeCtx,
    ops: &[Op],
    q_in: &[bool],
    b_in: &[bool],
    match_push: &[usize],
    qkind: MuxQuery,
    site: usize,
    c1: usize,
    c2: usize,
    c0: u8,
    aw: &[usize],
    loan_pos: usize,
    loan_q: usize,
    max_gates_to_loan: usize,
    max_gates_after_loan: usize,
    max_conflicts: u32,
    max_back_after_loan: usize,
    sever_cond_swap: bool,
) -> i8 {
    let is_hold = matches!(qkind, MuxQuery::LoanHold | MuxQuery::ProdHold(_));
    let mut loan_reached = !is_hold;
    let mut exact_refuted = false;
    let mut saw_sever = false;
    let proved = (|| -> bool {
    let max_total_gates = max_gates_to_loan + max_gates_after_loan;
    ctx.reset((max_total_gates * 4 + 512).min(131072), max_conflicts);
    let (mut act_q, mut act_b, mut loan_lit) = (0usize, 0usize, NONE_LIT);
    let need_cond_end = if is_hold { loan_pos } else { site };

    macro_rules! mkq {
        ($q:expr) => {{
            let h = ctx.q_lit[$q] != NONE_LIT;
            match ctx.get_q($q) {
                Some(l) => {
                    if !h {
                        act_q += 1;
                    }
                    l
                }
                None => return false,
            }
        }};
    }
    macro_rules! mkb {
        ($b:expr) => {{
            let h = ctx.b_lit[$b] != NONE_LIT;
            match ctx.get_b($b) {
                Some(l) => {
                    if !h {
                        act_b += 1;
                    }
                    l
                }
                None => return false,
            }
        }};
    }

    if !is_hold && ops[site].c_condition != NO_BIT {
        let lb = mkb!(ops[site].c_condition.0 as usize);
        if !ctx.sat.add_eq(lb, LIT_C1) {
            return true;
        }
    }

    let (l1, l2) = (mkq!(c1), mkq!(c2));
    let Some(lp) = ctx.sat.mk_and(l1, l2) else {
        return false;
    };
    match qkind {
        MuxQuery::LocalConst(cv) => {
            let target = if cv != 0 { LIT_C0 } else { LIT_C1 };
            if !ctx.sat.add_eq(lp, target) {
                return true;
            }
        }
        MuxQuery::LocalAffine | MuxQuery::LoanHold | MuxQuery::ProdHold(_) => {
            let mut acc = if is_hold {
                let Some(ll) = ctx.sat.new_var() else {
                    return false;
                };
                loan_lit = ll;
                if c0 != 0 { lit_neg(ll) } else { ll }
            } else if c0 != 0 {
                LIT_C1
            } else {
                LIT_C0
            };
            for &w in aw {
                let lw = mkq!(w);
                let Some(nx) = ctx.sat.mk_xor(acc, lw) else {
                    return false;
                };
                acc = nx;
            }
            if !ctx.sat.add_eq(lp, lit_neg(acc)) {
                return true;
            }
        }
    }

    let lo = if is_hold {
        loan_pos.saturating_sub(max_back_after_loan)
    } else {
        site.saturating_sub(max_back_after_loan)
    };
    let (mut gates_to_loan, mut gates_after, mut cap_hit, mut loan_attached, mut j) =
        (0usize, 0usize, false, !is_hold, site);
    let mut active_frame_bits: Vec<usize> = Vec::with_capacity(8);

    while j > lo && !cap_hit {
        if !loan_attached && gates_to_loan >= max_gates_to_loan {
            break;
        }
        if loan_attached && gates_after >= max_gates_after_loan {
            break;
        }
        if act_q == 0 && act_b == 0 && loan_attached && j <= need_cond_end {
            break;
        }
        j -= 1;
        let o = &ops[j];
        if o.kind == K::PopCondition {
            let p = match_push[j];
            if p != usize::MAX && p >= lo {
                let mut touched = !loan_attached && loan_pos >= p && loan_pos <= j;
                if !touched {
                    for k in (p + 1)..j {
                        let ok = &ops[k];
                        match ok.kind {
                            K::X | K::CX | K::CCX | K::R | K::Hmr => {
                                if ok.q_target != NO_QUBIT
                                    && ctx.q_lit[ok.q_target.0 as usize] != NONE_LIT
                                {
                                    touched = true;
                                    break;
                                }
                                if ok.kind == K::Hmr
                                    && ok.c_target != NO_BIT
                                    && ctx.b_lit[ok.c_target.0 as usize] != NONE_LIT
                                {
                                    touched = true;
                                    break;
                                }
                            }
                            K::Swap => {
                                if ctx.q_lit[ok.q_control1.0 as usize] != NONE_LIT
                                    || ctx.q_lit[ok.q_target.0 as usize] != NONE_LIT
                                {
                                    touched = true;
                                    break;
                                }
                            }
                            K::BitStore0 | K::BitStore1 | K::BitInvert => {
                                if ok.c_target != NO_BIT
                                    && ctx.b_lit[ok.c_target.0 as usize] != NONE_LIT
                                {
                                    touched = true;
                                    break;
                                }
                            }
                            _ => {}
                        }
                    }
                }
                if !touched {
                    j = p;
                    continue;
                }
                active_frame_bits.push(ops[p].c_condition.0 as usize);
                continue;
            }
            active_frame_bits.push(usize::MAX);
            saw_sever = true;
            continue;
        }
        if o.kind == K::PushCondition {
            if !active_frame_bits.is_empty() {
                active_frame_bits.pop();
            } else if j < site && o.c_condition != NO_BIT && !is_hold {
                let lb = mkb!(o.c_condition.0 as usize);
                if !ctx.sat.add_eq(lb, LIT_C1) {
                    return true;
                }
            }
            continue;
        }

        let mut inc_gate = || {
            if loan_attached {
                gates_after += 1;
            } else {
                gates_to_loan += 1;
            }
        };

        if active_frame_bits.contains(&usize::MAX) {
            match o.kind {
                K::X | K::CX | K::CCX | K::R | K::Hmr => {
                    if o.q_target != NO_QUBIT && ctx.q_lit[o.q_target.0 as usize] != NONE_LIT {
                        ctx.q_lit[o.q_target.0 as usize] = NONE_LIT;
                        act_q -= 1;
                    }
                    if o.kind == K::Hmr
                        && o.c_target != NO_BIT
                        && ctx.b_lit[o.c_target.0 as usize] != NONE_LIT
                    {
                        ctx.b_lit[o.c_target.0 as usize] = NONE_LIT;
                        act_b -= 1;
                    }
                }
                K::Swap => {
                    for w in [o.q_control1.0 as usize, o.q_target.0 as usize] {
                        if ctx.q_lit[w] != NONE_LIT {
                            ctx.q_lit[w] = NONE_LIT;
                            act_q -= 1;
                        }
                    }
                }
                K::BitStore0 | K::BitStore1 | K::BitInvert => {
                    if o.c_target != NO_BIT && ctx.b_lit[o.c_target.0 as usize] != NONE_LIT {
                        ctx.b_lit[o.c_target.0 as usize] = NONE_LIT;
                        act_b -= 1;
                    }
                }
                _ => {}
            }
        } else {
            let build_eff = |ctx: &mut ConeCtx,
                             act_b: &mut usize,
                             frames: &[usize],
                             cc: BitId|
             -> Option<u32> {
                let mut e = LIT_C1;
                for &fb in frames {
                    let h = ctx.b_lit[fb] != NONE_LIT;
                    let lb = ctx.get_b(fb)?;
                    if !h {
                        *act_b += 1;
                    }
                    e = ctx.sat.mk_and(e, lb)?;
                }
                if cc != NO_BIT {
                    let cb = cc.0 as usize;
                    let h = ctx.b_lit[cb] != NONE_LIT;
                    let lb = ctx.get_b(cb)?;
                    if !h {
                        *act_b += 1;
                    }
                    e = ctx.sat.mk_and(e, lb)?;
                }
                Some(e)
            };

            match o.kind {
                K::X => {
                    let wt = o.q_target.0 as usize;
                    let lt = ctx.q_lit[wt];
                    if lt != NONE_LIT {
                        let Some(eff) =
                            build_eff(ctx, &mut act_b, &active_frame_bits, o.c_condition)
                        else {
                            cap_hit = true;
                            break;
                        };
                        if eff == LIT_C1 {
                            ctx.q_lit[wt] = lit_neg(lt);
                        } else if eff != LIT_C0 {
                            let Some(pre) = ctx.sat.new_var() else {
                                cap_hit = true;
                                break;
                            };
                            if !ctx.sat.add_xor(pre, eff, lt) {
                                return true;
                            }
                            ctx.q_lit[wt] = pre;
                        }
                        inc_gate();
                    }
                }
                K::CX => {
                    let (wc, wt) = (o.q_control1.0 as usize, o.q_target.0 as usize);
                    let lt = ctx.q_lit[wt];
                    if lt != NONE_LIT && wc != wt {
                        let Some(eff) =
                            build_eff(ctx, &mut act_b, &active_frame_bits, o.c_condition)
                        else {
                            cap_hit = true;
                            break;
                        };
                        if eff != LIT_C0 {
                            let Some(pre) = ctx.sat.new_var() else {
                                cap_hit = true;
                                break;
                            };
                            let lc = mkq!(wc);
                            let Some(delta) = ctx.sat.mk_and(eff, lc) else {
                                cap_hit = true;
                                break;
                            };
                            if !ctx.sat.add_xor(pre, delta, lt) {
                                return true;
                            }
                            ctx.q_lit[wt] = pre;
                        }
                        inc_gate();
                    }
                }
                K::CCX => {
                    let (w1, w2, wt) = (
                        o.q_control1.0 as usize,
                        o.q_control2.0 as usize,
                        o.q_target.0 as usize,
                    );
                    let lt = ctx.q_lit[wt];
                    if lt != NONE_LIT && w1 != wt && w2 != wt {
                        let Some(eff) =
                            build_eff(ctx, &mut act_b, &active_frame_bits, o.c_condition)
                        else {
                            cap_hit = true;
                            break;
                        };
                        if eff != LIT_C0 {
                            let Some(pre) = ctx.sat.new_var() else {
                                cap_hit = true;
                                break;
                            };
                            let (l1, l2) = (mkq!(w1), mkq!(w2));
                            let Some(p12) = ctx.sat.mk_and(l1, l2) else {
                                cap_hit = true;
                                break;
                            };
                            let Some(delta) = ctx.sat.mk_and(eff, p12) else {
                                cap_hit = true;
                                break;
                            };
                            if !ctx.sat.add_xor(pre, delta, lt) {
                                return true;
                            }
                            ctx.q_lit[wt] = pre;
                        }
                        inc_gate();
                    }
                }
                K::Swap => {
                    let (wa, wb) = (o.q_control1.0 as usize, o.q_target.0 as usize);
                    if wa != wb && (ctx.q_lit[wa] != NONE_LIT || ctx.q_lit[wb] != NONE_LIT) {
                        let Some(eff) =
                            build_eff(ctx, &mut act_b, &active_frame_bits, o.c_condition)
                        else {
                            cap_hit = true;
                            break;
                        };
                        if eff == LIT_C1 {
                            let (ta, tb) = (ctx.q_lit[wa], ctx.q_lit[wb]);
                            ctx.set_q(wa, tb);
                            ctx.set_q(wb, ta);
                        } else if eff != LIT_C0 {
                            if sever_cond_swap {
                                saw_sever = true;
                                if ctx.q_lit[wa] != NONE_LIT {
                                    ctx.q_lit[wa] = NONE_LIT;
                                    act_q -= 1;
                                }
                                if ctx.q_lit[wb] != NONE_LIT {
                                    ctx.q_lit[wb] = NONE_LIT;
                                    act_q -= 1;
                                }
                            } else {
                                let post_a = ctx.q_lit[wa];
                                let post_b = ctx.q_lit[wb];
                                let Some(pre_a) = ctx.sat.new_var() else {
                                    cap_hit = true;
                                    break;
                                };
                                let Some(pre_b) = ctx.sat.new_var() else {
                                    cap_hit = true;
                                    break;
                                };
                                let Some(ab_xor) = ctx.sat.mk_xor(pre_a, pre_b) else {
                                    cap_hit = true;
                                    break;
                                };
                                let Some(d) = ctx.sat.mk_and(eff, ab_xor) else {
                                    cap_hit = true;
                                    break;
                                };
                                if post_a != NONE_LIT && !ctx.sat.add_xor(pre_a, d, post_a) {
                                    return true;
                                }
                                if post_b != NONE_LIT && !ctx.sat.add_xor(pre_b, d, post_b) {
                                    return true;
                                }
                                if post_a == NONE_LIT {
                                    act_q += 1;
                                }
                                if post_b == NONE_LIT {
                                    act_q += 1;
                                }
                                ctx.set_q(wa, pre_a);
                                ctx.set_q(wb, pre_b);
                            }
                        }
                        inc_gate();
                    }
                }
                K::R | K::Hmr => {
                    let wt = o.q_target.0 as usize;
                    let lt = ctx.q_lit[wt];
                    let Some(eff) = build_eff(ctx, &mut act_b, &active_frame_bits, o.c_condition)
                    else {
                        cap_hit = true;
                        break;
                    };
                    if lt != NONE_LIT {
                        if eff == LIT_C1 {
                            if !ctx.sat.add_eq(lt, LIT_C0) {
                                return true;
                            }
                            ctx.q_lit[wt] = NONE_LIT;
                            act_q -= 1;
                        } else if eff != LIT_C0 {
                            let Some(pre) = ctx.sat.new_var() else {
                                cap_hit = true;
                                break;
                            };
                            let Some(p) = ctx.sat.mk_and(pre, lit_neg(eff)) else {
                                cap_hit = true;
                                break;
                            };
                            if !ctx.sat.add_eq(lt, p) {
                                return true;
                            }
                            ctx.q_lit[wt] = pre;
                        }
                        inc_gate();
                    }
                    if o.kind == K::Hmr && o.c_target != NO_BIT {
                        let wb = o.c_target.0 as usize;
                        if ctx.b_lit[wb] != NONE_LIT {
                            ctx.b_lit[wb] = NONE_LIT;
                            act_b -= 1;
                        }
                    }
                }
                K::BitStore0 | K::BitStore1 | K::BitInvert => {
                    if o.c_target != NO_BIT {
                        let wb = o.c_target.0 as usize;
                        let lb = ctx.b_lit[wb];
                        if lb != NONE_LIT {
                            let Some(eff) =
                                build_eff(ctx, &mut act_b, &active_frame_bits, o.c_condition)
                            else {
                                cap_hit = true;
                                break;
                            };
                            if eff == LIT_C1 {
                                match o.kind {
                                    K::BitStore0 => {
                                        if !ctx.sat.add_eq(lb, LIT_C0) {
                                            return true;
                                        }
                                        ctx.b_lit[wb] = NONE_LIT;
                                        act_b -= 1;
                                    }
                                    K::BitStore1 => {
                                        if !ctx.sat.add_eq(lb, LIT_C1) {
                                            return true;
                                        }
                                        ctx.b_lit[wb] = NONE_LIT;
                                        act_b -= 1;
                                    }
                                    K::BitInvert => {
                                        ctx.b_lit[wb] = lit_neg(lb);
                                    }
                                    _ => {}
                                }
                            } else if eff != LIT_C0 {
                                let Some(pre) = ctx.sat.new_var() else {
                                    cap_hit = true;
                                    break;
                                };
                                match o.kind {
                                    K::BitInvert => {
                                        if !ctx.sat.add_xor(pre, eff, lb) {
                                            return true;
                                        }
                                    }
                                    K::BitStore0 => {
                                        let Some(p) = ctx.sat.mk_and(pre, lit_neg(eff)) else {
                                            cap_hit = true;
                                            break;
                                        };
                                        if !ctx.sat.add_eq(lb, p) {
                                            return true;
                                        }
                                    }
                                    K::BitStore1 => {
                                        let Some(p) = ctx.sat.mk_and(lit_neg(pre), lit_neg(eff))
                                        else {
                                            cap_hit = true;
                                            break;
                                        };
                                        if !ctx.sat.add_eq(lb, lit_neg(p)) {
                                            return true;
                                        }
                                    }
                                    _ => {}
                                }
                                ctx.b_lit[wb] = pre;
                            }
                            inc_gate();
                        }
                    }
                }
                _ => {}
            }
        }

        if !loan_attached && j == loan_pos {
            match qkind {
                MuxQuery::LoanHold => {
                    let cur_w = ctx.q_lit[loan_q];
                    if cur_w == NONE_LIT {
                        ctx.set_q(loan_q, loan_lit);
                        act_q += 1;
                    } else if !ctx.sat.add_eq(cur_w, loan_lit) {
                        return true;
                    }
                }
                MuxQuery::ProdHold(pq2) => {
                    let (la1, lb1) = (mkq!(loan_q), mkq!(pq2));
                    let Some(lp1) = ctx.sat.mk_and(la1, lb1) else {
                        cap_hit = true;
                        break;
                    };
                    if !ctx.sat.add_eq(loan_lit, lp1) {
                        return true;
                    }
                }
                _ => {}
            }
            loan_attached = true;
            loan_reached = true;
        }
    }

    if !loan_attached {
        return false;
    }
    if j == 0 && !cap_hit {
        for &q in &ctx.dirty_q {
            if !q_in[q] && ctx.q_lit[q] != NONE_LIT && !ctx.sat.add_eq(ctx.q_lit[q], LIT_C0) {
                return true;
            }
        }
        for &b in &ctx.dirty_b {
            if !b_in[b] && ctx.b_lit[b] != NONE_LIT && !ctx.sat.add_eq(ctx.b_lit[b], LIT_C0) {
                return true;
            }
        }
    }
    let closed_cone = !cap_hit
        && !saw_sever
        && (j == 0 || (act_q == 0 && act_b == 0 && j <= need_cond_end));
    let sres = ctx.sat.solve();
    if sres == 0 && closed_cone {
        exact_refuted = true;
    }
    sres == 1
    })();
    if proved {
        1
    } else if !loan_reached {
        -1
    } else if exact_refuted {
        -2
    } else {
        0
    }
}

struct LazySegMax {
    n: usize,
    mx: Vec<i16>,
    lz: Vec<i16>,
}
impl LazySegMax {
    fn build(occ: &[i32]) -> Self {
        let mut n = 1usize;
        while n < occ.len() {
            n <<= 1;
        }
        let mut mx = vec![0i16; 2 * n];
        for (i, &v) in occ.iter().enumerate() {
            mx[n + i] = v as i16;
        }
        for i in (1..n).rev() {
            mx[i] = mx[2 * i].max(mx[2 * i + 1]);
        }
        Self {
            n,
            mx,
            lz: vec![0i16; 2 * n],
        }
    }
    fn query(&self, l: usize, r: usize) -> i16 {
        self.q_rec(1, 0, self.n - 1, l, r, 0)
    }
    fn q_rec(&self, node: usize, nl: usize, nr: usize, l: usize, r: usize, add: i16) -> i16 {
        if r < nl || nr < l {
            return i16::MIN;
        }
        if l <= nl && nr <= r {
            return self.mx[node] + add;
        }
        let mid = (nl + nr) >> 1;
        let a = add + self.lz[node];
        self.q_rec(node * 2, nl, mid, l, r, a)
            .max(self.q_rec(node * 2 + 1, mid + 1, nr, l, r, a))
    }
    fn add_range(&mut self, l: usize, r: usize, val: i16) {
        self.add_rec(1, 0, self.n - 1, l, r, val);
    }
    fn add_rec(&mut self, node: usize, nl: usize, nr: usize, l: usize, r: usize, val: i16) {
        if r < nl || nr < l {
            return;
        }
        if l <= nl && nr <= r {
            self.mx[node] += val;
            self.lz[node] += val;
            return;
        }
        let mid = (nl + nr) >> 1;
        self.add_rec(node * 2, nl, mid, l, r, val);
        self.add_rec(node * 2 + 1, mid + 1, nr, l, r, val);
        self.mx[node] = self.mx[node * 2].max(self.mx[node * 2 + 1]) + self.lz[node];
    }
}

fn secp256k1() -> WeierstrassEllipticCurve {
    let h = |s: &str| U256::from_str_radix(s, 16).unwrap();
    WeierstrassEllipticCurve {
        modulus: h("FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F"),
        a: U256::from(0),
        b: U256::from(7),
        gx: h("79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798"),
        gy: h("483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8"),
        order: h("FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141"),
    }
}

fn gen_cases(
    curve: &WeierstrassEllipticCurve,
    seed: &[u8],
    count: usize,
) -> Vec<((U256, U256), (U256, U256))> {
    let mut h = Shake256::default();
    h.update(seed);
    let mut xof = h.finalize_xof();
    let mut ks = Vec::with_capacity(count + 32);
    while ks.len() < count + 32 {
        let mut b1 = [0u8; 32];
        let mut b2 = [0u8; 32];
        xof.read(&mut b1);
        xof.read(&mut b2);
        let k1 = U256::from_le_bytes(b1) % curve.order;
        let k2 = U256::from_le_bytes(b2) % curve.order;
        if !k1.is_zero() && !k2.is_zero() && k1 != k2 {
            ks.push((k1, k2));
        }
    }
    let threads = 8usize;
    let mut out = vec![None; ks.len()];
    std::thread::scope(|s| {
        let per = (ks.len() + threads - 1) / threads;
        for (ci, chunk) in out.chunks_mut(per).enumerate() {
            let ks = &ks;
            s.spawn(move || {
                for (j, slot) in chunk.iter_mut().enumerate() {
                    let (k1, k2) = ks[ci * per + j];
                    let p1 = curve.mul(curve.gx, curve.gy, k1);
                    let p2 = curve.mul(curve.gx, curve.gy, k2);
                    if p1.0 != p2.0 {
                        *slot = Some((p1, p2));
                    }
                }
            });
        }
    });
    out.into_iter().flatten().take(count).collect()
}

const W: usize = 32;

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct Sig([u64; W]);
impl Sig {
    const ALL_ONES: Self = Self([u64::MAX; W]);
    const ZERO: Self = Self([0u64; W]);
    #[inline(always)]
    fn and(self, o: Self) -> Self {
        let mut r = [0u64; W];
        for k in 0..W {
            r[k] = self.0[k] & o.0[k];
        }
        Self(r)
    }
    #[inline(always)]
    fn xor(self, o: Self) -> Self {
        let mut r = [0u64; W];
        for k in 0..W {
            r[k] = self.0[k] ^ o.0[k];
        }
        Self(r)
    }
    #[inline(always)]
    fn not_masked(self, mask: Self) -> Self {
        let mut r = [0u64; W];
        for k in 0..W {
            r[k] = (!self.0[k]) & mask.0[k];
        }
        Self(r)
    }
    #[inline(always)]
    fn popcnt(self) -> u32 {
        let mut s = 0u32;
        for k in 0..W {
            s += self.0[k].count_ones();
        }
        s
    }
    #[inline(always)]
    fn canon_all(self) -> (Self, bool, u32) {
        let cm = self.not_masked(Self::ALL_ONES);
        let min_p = self.popcnt().min(cm.popcnt());
        for k in 0..W {
            if cm.0[k] != self.0[k] {
                return if cm.0[k] < self.0[k] {
                    (cm, true, min_p)
                } else {
                    (self, false, min_p)
                };
            }
        }
        (self, false, min_p)
    }
}

fn step_op(
    o: &Op,
    q: &mut [Sig],
    bits: &mut [Sig],
    base: &mut Sig,
    cstack: &mut Vec<Sig>,
    rng_ctr: &mut u64,
) {
    match o.kind {
        K::PushCondition => {
            cstack.push(*base);
            *base = base.and(bits[o.c_condition.0 as usize]);
            return;
        }
        K::PopCondition => {
            if let Some(v) = cstack.pop() {
                *base = v;
            }
            return;
        }
        K::Register | K::AppendToRegister | K::DebugPrint | K::Neg | K::Z | K::CZ | K::CCZ => {
            return;
        }
        _ => {}
    }
    let cond = if o.c_condition != NO_BIT {
        base.and(bits[o.c_condition.0 as usize])
    } else {
        *base
    };
    match o.kind {
        K::CCX => {
            let v = cond
                .and(q[o.q_control1.0 as usize])
                .and(q[o.q_control2.0 as usize]);
            q[o.q_target.0 as usize] = q[o.q_target.0 as usize].xor(v);
        }
        K::CX => {
            let v = cond.and(q[o.q_control1.0 as usize]);
            q[o.q_target.0 as usize] = q[o.q_target.0 as usize].xor(v);
        }
        K::X => q[o.q_target.0 as usize] = q[o.q_target.0 as usize].xor(cond),
        K::Swap => {
            let a = o.q_control1.0 as usize;
            let b = o.q_target.0 as usize;
            let diff = q[a].xor(q[b]).and(cond);
            q[a] = q[a].xor(diff);
            q[b] = q[b].xor(diff);
        }
        K::Hmr => {
            let mut r = [0u64; W];
            for k in 0..W {
                r[k] = mix64(*rng_ctr);
                *rng_ctr += 1;
            }
            let b = o.c_target.0 as usize;
            let not_c = cond.not_masked(Sig::ALL_ONES);
            bits[b] = bits[b].and(not_c).xor(Sig(r).and(cond));
            q[o.q_target.0 as usize] = q[o.q_target.0 as usize].and(not_c);
        }
        K::R => {
            *rng_ctr += W as u64;
            let not_c = cond.not_masked(Sig::ALL_ONES);
            q[o.q_target.0 as usize] = q[o.q_target.0 as usize].and(not_c);
        }
        K::BitInvert => bits[o.c_target.0 as usize] = bits[o.c_target.0 as usize].xor(cond),
        K::BitStore0 => {
            bits[o.c_target.0 as usize] =
                bits[o.c_target.0 as usize].and(cond.not_masked(Sig::ALL_ONES))
        }
        K::BitStore1 => {
            bits[o.c_target.0 as usize] = bits[o.c_target.0 as usize]
                .and(cond.not_masked(Sig::ALL_ONES))
                .xor(cond)
        }
        _ => {}
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum SrcKind {
    Hmr,
    CopyBeforeOverwrite,
    ProdCcx,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
struct ParkSource {
    pos: u32,
    q: u32,
    q2: u32,
    inv: bool,
    kind: SrcKind,
}

#[derive(Clone, Copy, Debug)]
struct ParkPair {
    src: ParkSource,
    dst_pos: u32,
    dis_pos: u32,
    inv_match: bool,
    pol_mask: u8,
    is_unpark: bool,
    can_hmr_dispose: bool,
    d_eff: u8,
}

#[derive(Clone, Copy, Debug)]
enum LocalCut {
    Const {
        pos: u32,
        val: u8,
        d_eff: u8,
    },
    SingleWire {
        pos: u32,
        hw: u32,
        pol_mask: u8,
        inv: bool,
        d_eff: u8,
    },
}
impl LocalCut {
    fn pos(self) -> u32 {
        match self {
            Self::Const { pos, .. } | Self::SingleWire { pos, .. } => pos,
        }
    }
}

fn pol_aw(c1: usize, c2: usize, pol_mask: u8) -> Vec<usize> {
    let mut v = Vec::with_capacity(2);
    if (pol_mask & 1) != 0 {
        v.push(c1);
    }
    if (pol_mask & 2) != 0 && c2 != c1 {
        v.push(c2);
    }
    v
}

pub(super) fn apply(mut body_ops: Vec<Op>, cap: usize) -> Vec<Op> {
    let t0 = Instant::now();
    let n = body_ops.len();
    assert!(cap >= 2, "cap must be >= 2");
    let cap_i16 = cap as i16;
    let cap_m1_i16 = (cap - 1) as i16;
    let cap_m1_i32 = (cap - 1) as i32;
    let init_t = body_ops
        .iter()
        .filter(|o| matches!(o.kind, K::CCX | K::CCZ))
        .count();

    let (nq, nb, q_abi, b_abi) = find_abi(&body_ops);
    let (_, _, _, regs) = analyze_ops(body_ops.iter());
    let (occ, peak, op_flags, q_head, qsegs) =
        compute_occ_and_compact(&mut body_ops, cap, false);
    assert!(
        peak as usize <= cap,
        "lane3_sigcut input peak_occ={} > cap={}",
        peak,
        cap
    );
    let seg_check = LazySegMax::build(&occ);

    // Precompute `match_push`, `next_d0`, and `outer_push_at` for safe `Hmr+CZ` disposal!
    let mut match_push = vec![usize::MAX; n];
    let mut next_d0 = vec![n; n];
    let mut outer_push_at = vec![usize::MAX; n];
    {
        let mut st: Vec<usize> = Vec::with_capacity(32);
        let mut d_aft = vec![0usize; n];
        for (i, o) in body_ops.iter().enumerate() {
            outer_push_at[i] = st.first().copied().unwrap_or(usize::MAX);
            if o.kind == K::PushCondition {
                st.push(i);
            } else if o.kind == K::PopCondition {
                if let Some(p) = st.pop() {
                    match_push[i] = p;
                }
            }
            d_aft[i] = st.len();
        }
        let mut cur = n;
        for i in (0..n).rev() {
            if d_aft[i] == 0 {
                cur = i;
            }
            next_d0[i] = cur;
        }
    }

    let wires_unmodified = |lo_idx: usize, hi_idx: usize, c1: usize, c2: usize| -> bool {
        if lo_idx > hi_idx {
            return true;
        }
        for ok in &body_ops[lo_idx..=hi_idx] {
            match ok.kind {
                K::X | K::CX | K::CCX | K::Hmr | K::R => {
                    if ok.q_target != NO_QUBIT {
                        let qt = ok.q_target.0 as usize;
                        if qt == c1 || qt == c2 {
                            return false;
                        }
                    }
                }
                K::Swap => {
                    let (a, b) = (ok.q_control1.0 as usize, ok.q_target.0 as usize);
                    if a == c1 || a == c2 || b == c1 || b == c2 {
                        return false;
                    }
                }
                _ => {}
            }
        }
        true
    };

    // ========================================================================
    // 1. Prover 1: Fast Bounded `ExactXag` (~8s across 10.18M ops!)
    // ========================================================================
    let mut xag = ExactXag::new(nq, &q_abi);
    let mut xag_hmr_map: HashMap<u64, Vec<(Rc<Vec<u32>>, ParkSource)>> =
        HashMap::with_capacity(4096);
    let mut xag_copy_map: HashMap<u64, Vec<(Rc<Vec<u32>>, ParkSource)>> =
        HashMap::with_capacity(8192);
    let mut xag_live_map: HashMap<u64, Vec<(u32, bool)>> = HashMap::with_capacity(nq * 2);
    let mut xag_wire_key: Vec<u64> = vec![0; nq];
    let mut next_xag_reset = 200_000usize;
    let upd_xag_live = |w: usize,
                        val: &XagVal,
                        wkey: &mut [u64],
                        lmap: &mut HashMap<u64, Vec<(u32, bool)>>| {
        let old = wkey[w];
        if old != 0 {
            wkey[w] = 0;
            if let Some(v) = lmap.get_mut(&old) {
                if let Some(p) = v.iter().position(|x| x.0 as usize == w) {
                    v.swap_remove(p);
                }
                if v.is_empty() {
                    lmap.remove(&old);
                }
            }
        }
        if !val.atoms.is_empty() {
            lmap.entry(val.h).or_default().push((w as u32, val.c));
            wkey[w] = val.h;
        }
    };
    for w in 0..nq {
        upd_xag_live(w, &xag.q[w], &mut xag_wire_key, &mut xag_live_map);
    }

    let mut cur_qseg = q_head.clone();
    let mut xag_depth = 0usize;
    let mut wire_ready_xag = q_abi.clone();
    let mut xag_locals: BTreeMap<u32, LocalCut> = BTreeMap::new();
    let mut xag_parks: Vec<ParkPair> = Vec::new();
    let mut last_write = vec![0usize; nq];

    for (i, o) in body_ops.iter().enumerate() {
        let iu = i as u32;
        if o.kind == K::PushCondition {
            xag_depth += 1;
            continue;
        }
        if o.kind == K::PopCondition {
            xag_depth = xag_depth.saturating_sub(1);
            continue;
        }
        if matches!(o.kind, K::Register | K::AppendToRegister | K::DebugPrint) {
            continue;
        }
        for qid in [o.q_control2, o.q_control1, o.q_target] {
            if qid != NO_QUBIT {
                let w = qid.0 as usize;
                if w < nq && !q_abi[w] {
                    let mut s = cur_qseg[w];
                    while s != u32::MAX && qsegs[s as usize].end < iu {
                        s = qsegs[s as usize].next_for_orig;
                    }
                    cur_qseg[w] = s;
                }
            }
        }
        let cond_flag = xag_depth > 0 || o.c_condition != NO_BIT;
        let is_uncond = !cond_flag;
        let tgt_zero = (op_flags[i] & 2) != 0;
        let d_eff = op_flags[i] >> 2;
        let dis_i = next_d0[i];

        if is_uncond
            && (i == 4_730_000
                || i == 4_940_000
                || (i >= next_xag_reset && !(4_940_000..=5_020_000).contains(&i)))
        {
            xag.and_intern.clear();
            xag.xor_intern.clear();
            xag_hmr_map.clear();
            xag_copy_map.clear();
            xag_live_map.clear();
            xag_wire_key.fill(0);
            for w in 0..nq {
                let is_z = if q_abi[w] {
                    false
                } else {
                    let s = cur_qseg[w];
                    s == u32::MAX || qsegs[s as usize].start >= iu
                };
                xag.q[w] = if is_z { xag.zero() } else { xag.fresh() };
                upd_xag_live(w, &xag.q[w], &mut xag_wire_key, &mut xag_live_map);
            }
            next_xag_reset = i + 250_000;
        }

        if o.kind == K::CCX {
            let (c1, c2, tq) = (
                o.q_control1.0 as usize,
                o.q_control2.0 as usize,
                o.q_target.0 as usize,
            );
            let can_hmr_dis = dis_i < n
                && (dis_i - i) <= 32768
                && (outer_push_at[i] == usize::MAX
                    || (last_write[c1] < outer_push_at[i] && last_write[c2] < outer_push_at[i]))
                && wires_unmodified(i + 1, dis_i, c1, c2);

            let v1 = xag.q[c1].clone();
            let v2 = xag.q[c2].clone();
            let prod = xag.and(&v1, &v2);
            if prod.atoms.len() <= 256 {
                if prod.is_zero() {
                    xag_locals
                        .entry(iu)
                        .or_insert(LocalCut::Const { pos: iu, val: 0, d_eff });
                } else if prod.is_one() {
                    xag_locals
                        .entry(iu)
                        .or_insert(LocalCut::Const { pos: iu, val: 1, d_eff });
                } else {
                    for pol_mask in 0..4u8 {
                        let mut term = prod.clone();
                        if (pol_mask & 1) != 0 {
                            term = xag.xor(&term, &v1);
                        }
                        if (pol_mask & 2) != 0 && c2 != c1 {
                            term = xag.xor(&term, &v2);
                        }
                        if term.atoms.is_empty() {
                            continue;
                        }
                        let phash = term.h;
                        let pkey = term.atoms.as_slice();
                        let pinv = term.c;
                        if !xag_locals.contains_key(&iu) {
                            if let Some(holders) = xag_live_map.get(&phash) {
                                for &(hw, hinv) in holders {
                                    let hwu = hw as usize;
                                    if hwu == tq
                                        || (pol_mask & 1 != 0 && hwu == c1)
                                        || (pol_mask & 2 != 0 && hwu == c2)
                                        || xag.q[hwu].atoms.as_slice() != pkey
                                    {
                                        continue;
                                    }
                                    let seg_ok = if q_abi[hwu] {
                                        true
                                    } else {
                                        let s = cur_qseg[hwu];
                                        s != u32::MAX
                                            && qsegs[s as usize].start <= iu
                                            && iu <= qsegs[s as usize].end
                                    };
                                    if seg_ok {
                                        xag_locals.insert(
                                            iu,
                                            LocalCut::SingleWire {
                                                pos: iu,
                                                hw,
                                                pol_mask,
                                                inv: hinv ^ pinv,
                                                d_eff,
                                            },
                                        );
                                        break;
                                    }
                                }
                            }
                        }
                        let is_up = is_uncond && tgt_zero;
                        let end_chk = if is_up { i } else { dis_i.min(n - 1) };
                        if is_up || can_hmr_dis {
                            if let Some(srcs) = xag_hmr_map.get(&phash) {
                                let mut added = 0usize;
                                for (satoms, ps) in srcs.iter().rev() {
                                    if ps.pos >= iu || satoms.as_slice() != pkey {
                                        continue;
                                    }
                                    if seg_check.query(ps.pos as usize, end_chk) <= cap_m1_i16 {
                                        xag_parks.push(ParkPair {
                                            src: *ps,
                                            dst_pos: iu,
                                            dis_pos: if is_up { iu } else { dis_i as u32 },
                                            inv_match: ps.inv ^ pinv,
                                            pol_mask,
                                            is_unpark: is_up,
                                            can_hmr_dispose: can_hmr_dis,
                                            d_eff,
                                        });
                                        added += 1;
                                        if added >= 4 {
                                            break;
                                        }
                                    }
                                }
                            }
                            if let Some(srcs) = xag_copy_map.get(&phash) {
                                let mut added = 0usize;
                                for (satoms, ps) in srcs.iter().rev() {
                                    if ps.pos >= iu || satoms.as_slice() != pkey {
                                        continue;
                                    }
                                    if seg_check.query(ps.pos as usize, end_chk) <= cap_m1_i16 {
                                        xag_parks.push(ParkPair {
                                            src: *ps,
                                            dst_pos: iu,
                                            dis_pos: if is_up { iu } else { dis_i as u32 },
                                            inv_match: ps.inv ^ pinv,
                                            pol_mask,
                                            is_unpark: is_up,
                                            can_hmr_dispose: can_hmr_dis,
                                            d_eff,
                                        });
                                        added += 1;
                                        if added >= 3 {
                                            break;
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }

        if is_uncond && occ[i] <= cap_m1_i32 {
            match o.kind {
                K::Hmr => {
                    let tq = o.q_target.0 as usize;
                    if !xag.q[tq].atoms.is_empty() {
                        xag_hmr_map.entry(xag.q[tq].h).or_default().push((
                            xag.q[tq].atoms.clone(),
                            ParkSource {
                                pos: iu,
                                q: tq as u32,
                                q2: 0,
                                inv: xag.q[tq].c,
                                kind: SrcKind::Hmr,
                            },
                        ));
                    }
                }
                K::X | K::CX | K::CCX => {
                    let tq = o.q_target.0 as usize;
                    if wire_ready_xag[tq] && !xag.q[tq].atoms.is_empty() {
                        let ent = xag_copy_map.entry(xag.q[tq].h).or_default();
                        if ent.len() >= 8 {
                            ent.remove(0);
                        }
                        ent.push((
                            xag.q[tq].atoms.clone(),
                            ParkSource {
                                pos: iu,
                                q: tq as u32,
                                q2: 0,
                                inv: xag.q[tq].c,
                                kind: SrcKind::CopyBeforeOverwrite,
                            },
                        ));
                    }
                }
                _ => {}
            }
        }

        let prev_c1 = if o.kind == K::Swap {
            Some(o.q_control1.0 as usize)
        } else {
            None
        };
        let prev_t = if o.q_target != NO_QUBIT
            && matches!(o.kind, K::CCX | K::CX | K::X | K::Swap | K::Hmr | K::R)
        {
            Some(o.q_target.0 as usize)
        } else {
            None
        };
        xag.step(o, cond_flag);
        if let Some(tq) = prev_t {
            upd_xag_live(tq, &xag.q[tq], &mut xag_wire_key, &mut xag_live_map);
            wire_ready_xag[tq] = is_uncond && !matches!(o.kind, K::Hmr | K::R);
            last_write[tq] = i;
        }
        if let Some(aq) = prev_c1 {
            upd_xag_live(aq, &xag.q[aq], &mut xag_wire_key, &mut xag_live_map);
            wire_ready_xag[aq] = is_uncond;
            last_write[aq] = i;
        }
    }
    drop(xag);
    drop(xag_hmr_map);
    drop(xag_copy_map);
    drop(xag_live_map);

    // ========================================================================
    // 2. Two-Pass 2048-Shot Mixed Screen (`W = 32`, `min_p >= 1` on HMR, `mid_cx` + `UncompAff`)
    // ========================================================================
    let curve = secp256k1();
    let build_mixed_batch = |seed_tag: &[u8], adv_seed: u64| -> (Vec<Sig>, Vec<Sig>) {
        let mut cases = gen_cases(&curve, seed_tag, 1018);
        let h256 = |s: &str| U256::from_str_radix(s, 16).unwrap();
        cases.extend_from_slice(&[
            (
                (
                    h256("79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81799"),
                    h256("1be4f039b74aa3052fc6f3eb6c381b267a1eecf4f9248fc6e45959bea63062ed"),
                ),
                (
                    h256("79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798"),
                    h256("483ada7726a3c4655da4fbfc0e1108a8fd17b448a68554199c47d08ffb10d4b8"),
                ),
            ),
            (
                (
                    h256("79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81799"),
                    h256("e41b0fc648b55cfad0390c1493c7e4d985e1130b06db70391ba6a64059cf9942"),
                ),
                (
                    h256("79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798"),
                    h256("483ada7726a3c4655da4fbfc0e1108a8fd17b448a68554199c47d08ffb10d4b8"),
                ),
            ),
            (
                (
                    h256("79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f8179b"),
                    h256("f927fe1f23517ca16593b715b81ce28a22e027a3e773f4a4c94297a62fa5eb9f"),
                ),
                (
                    h256("79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798"),
                    h256("483ada7726a3c4655da4fbfc0e1108a8fd17b448a68554199c47d08ffb10d4b8"),
                ),
            ),
            (
                (
                    h256("79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f8179b"),
                    h256("06d801e0dcae835e9a6c48ea47e31d75dd1fd85c188c0b5b36bd6858d05a1090"),
                ),
                (
                    h256("79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798"),
                    h256("483ada7726a3c4655da4fbfc0e1108a8fd17b448a68554199c47d08ffb10d4b8"),
                ),
            ),
            (
                (
                    h256("79308a019258c31049344f85f89d5229b531c845836f99b08601f114bce03aca"),
                    h256("a0a1aedf77ceb1eeacdfde0ed77ec8d167f014e4e5ac9f74ea7aa9e803115c3d"),
                ),
                (
                    h256("f9308a019258c31049344f85f89d5229b531c845836f99b08601f113bce036f9"),
                    h256("388f7b0f632de8140fe337e62a37f3566500a99934c2231b6cb9fd7584b8e672"),
                ),
            ),
            (
                (
                    h256("79308a019258c31049344f85f89d5229b531c845836f99b08601f114bce03aca"),
                    h256("5f5e512088314e11532021f12881372e980feb1b1a53608b15855616fcee9ff2"),
                ),
                (
                    h256("f9308a019258c31049344f85f89d5229b531c845836f99b08601f113bce036f9"),
                    h256("388f7b0f632de8140fe337e62a37f3566500a99934c2231b6cb9fd7584b8e672"),
                ),
            ),
        ]);
        let mut q = vec![Sig::ZERO; nq];
        let mut bits = vec![Sig::ZERO; nb];
        for (sh, (t, o)) in cases.iter().enumerate() {
            let (w, b) = (sh / 64, sh % 64);
            for (ri, val) in [(0, t.0), (1, t.1), (2, o.0), (3, o.1)] {
                for (idx, it) in regs[ri].iter().enumerate() {
                    if val.bit(idx) {
                        match it {
                            QubitOrBit::Qubit(id) => q[id.0 as usize].0[w] |= 1u64 << b,
                            QubitOrBit::Bit(id) => bits[id.0 as usize].0[w] |= 1u64 << b,
                        }
                    }
                }
            }
        }
        let mut s = adv_seed;
        let next_u256 = |seed: &mut u64| -> U256 {
            let mut limbs = [0u64; 4];
            for l in &mut limbs {
                *seed = mix64(*seed);
                *l = *seed;
            }
            U256::from_limbs(limbs)
        };
        for k in 0..1024usize {
            let sh = 1024 + k;
            let (w, b) = (sh / 64, sh % 64);
            let base = next_u256(&mut s);
            let vals = match k / 256 {
                0 => {
                    let bit = (k * 2) % 256;
                    let mask = if bit == 0 { U256::MAX } else { U256::MAX << bit };
                    [
                        base | mask,
                        !base,
                        (base & !mask) | (U256::from(1) << bit),
                        base.wrapping_add(U256::from(1)),
                    ]
                }
                1 => {
                    let off = (k * 3) % 192;
                    let win = U256::from(0xFFFF_FFFF_FFFF_FFFFu64) << off;
                    [
                        base & !win,
                        base | win,
                        (base & !win).wrapping_add(U256::from(1) << off),
                        !(base & !win),
                    ]
                }
                2 => {
                    let b1 = (k * 5) % 256;
                    let b2 = (k * 37 + 11) % 256;
                    [
                        (U256::from(1) << b1) | (U256::from(1) << b2),
                        if k & 1 == 0 { U256::ZERO } else { U256::MAX },
                        U256::MAX ^ (U256::from(1) << b1),
                        next_u256(&mut s),
                    ]
                }
                _ => {
                    let p = curve.modulus;
                    let r = base % p;
                    let delta = U256::from((k as u64 % 16) + 1) << ((k * 7) % 240);
                    [
                        r,
                        p - U256::from((k as u64) + 1),
                        (r + delta) % p,
                        U256::from((k as u64 * 3) + 2),
                    ]
                }
            };
            for (ri, val) in vals.into_iter().enumerate() {
                for (idx, it) in regs[ri].iter().enumerate() {
                    if val.bit(idx) {
                        match it {
                            QubitOrBit::Qubit(id) => q[id.0 as usize].0[w] |= 1u64 << b,
                            QubitOrBit::Bit(id) => bits[id.0 as usize].0[w] |= 1u64 << b,
                        }
                    }
                }
            }
        }
        (q, bits)
    };

    let (mut q, mut bits) = build_mixed_batch(b"c7-v6-batchA-506", 0xCAFE_BABE_9876_5432);
    let (mut base, mut cstack, mut rng_ctr) = (Sig::ALL_ONES, Vec::with_capacity(32), 1u64);
    let mut cur_qseg = q_head.clone();
    let mut live_map: HashMap<Sig, Vec<(u32, bool)>> = HashMap::with_capacity(nq * 2);
    let mut wire_key: Vec<Option<Sig>> = vec![None; nq];
    let upd_live = |w: usize,
                    val: Sig,
                    wire_key: &mut [Option<Sig>],
                    live_map: &mut HashMap<Sig, Vec<(u32, bool)>>| {
        if let Some(old_k) = wire_key[w].take() {
            if let Some(v) = live_map.get_mut(&old_k) {
                if let Some(p) = v.iter().position(|x| x.0 as usize == w) {
                    v.swap_remove(p);
                }
                if v.is_empty() {
                    live_map.remove(&old_k);
                }
            }
        }
        let (k, inv, min_p) = val.canon_all();
        if min_p >= 6 {
            live_map.entry(k).or_default().push((w as u32, inv));
            wire_key[w] = Some(k);
        }
    };
    for w in 0..nq {
        upd_live(w, q[w], &mut wire_key, &mut live_map);
    }

    let mut hmr_sources: HashMap<Sig, Vec<ParkSource>> = HashMap::with_capacity(1 << 17);
    let mut copy_sources: HashMap<Sig, Vec<ParkSource>> = HashMap::with_capacity(1 << 17);
    let mut prod_sources: HashMap<Sig, Vec<ParkSource>> = HashMap::with_capacity(1 << 17);
    let mut wire_ready_d0 = q_abi.clone();
    let mut lw_s = vec![0usize; nq];
    let mut local_cands: Vec<LocalCut> = Vec::new();
    let mut park_cands: Vec<ParkPair> = Vec::with_capacity(16384);

    for (i, o) in body_ops.iter().enumerate() {
        let iu = i as u32;
        for qid in [o.q_control2, o.q_control1, o.q_target] {
            if qid != NO_QUBIT {
                let w = qid.0 as usize;
                if w < nq && !q_abi[w] {
                    let mut s = cur_qseg[w];
                    while s != u32::MAX && qsegs[s as usize].end < iu {
                        s = qsegs[s as usize].next_for_orig;
                    }
                    cur_qseg[w] = s;
                }
            }
        }
        let is_uncond = (op_flags[i] & 1) != 0;
        let tgt_zero = (op_flags[i] & 2) != 0;
        let d_eff = op_flags[i] >> 2;
        let dis_i = next_d0[i];

        if o.kind == K::CCX {
            let (c1, c2, tq) = (
                o.q_control1.0 as usize,
                o.q_control2.0 as usize,
                o.q_target.0 as usize,
            );
            let eff_cond = if o.c_condition != NO_BIT {
                base.and(bits[o.c_condition.0 as usize])
            } else {
                base
            };
            let raw_prod = q[c1].and(q[c2]);
            let mut got_local = xag_locals.contains_key(&iu);

            if !got_local && eff_cond.popcnt() >= 48 {
                let prod_on_cond = raw_prod.and(eff_cond);
                if !is_uncond {
                    if prod_on_cond == q[c1].and(eff_cond) {
                        local_cands.push(LocalCut::SingleWire {
                            pos: iu,
                            hw: c1 as u32,
                            pol_mask: 0,
                            inv: false,
                            d_eff,
                        });
                        got_local = true;
                    } else if prod_on_cond == q[c2].and(eff_cond) {
                        local_cands.push(LocalCut::SingleWire {
                            pos: iu,
                            hw: c2 as u32,
                            pol_mask: 0,
                            inv: false,
                            d_eff,
                        });
                        got_local = true;
                    } else if prod_on_cond == q[c1].not_masked(eff_cond) {
                        local_cands.push(LocalCut::SingleWire {
                            pos: iu,
                            hw: c1 as u32,
                            pol_mask: 0,
                            inv: true,
                            d_eff,
                        });
                        got_local = true;
                    } else if prod_on_cond == q[c2].not_masked(eff_cond) {
                        local_cands.push(LocalCut::SingleWire {
                            pos: iu,
                            hw: c2 as u32,
                            pol_mask: 0,
                            inv: true,
                            d_eff,
                        });
                        got_local = true;
                    }
                }
            }

            let is_up = is_uncond && tgt_zero;
            let can_hmr_dis = dis_i < n
                && (dis_i - i) <= 32768
                && (outer_push_at[i] == usize::MAX
                    || (lw_s[c1] < outer_push_at[i] && lw_s[c2] < outer_push_at[i]))
                && wires_unmodified(i + 1, dis_i, c1, c2);
            let end_chk = if is_up {
                i
            } else if can_hmr_dis {
                dis_i.min(n - 1)
            } else {
                i
            };

            for pol_mask in 0..4u8 {
                let mut term = raw_prod;
                if (pol_mask & 1) != 0 {
                    term = term.xor(q[c1]);
                }
                if (pol_mask & 2) != 0 && c2 != c1 {
                    term = term.xor(q[c2]);
                }
                let (pkey, pinv, min_p) = term.canon_all();
                if min_p >= 1 {
                    if let Some(srcs) = hmr_sources.get(&pkey) {
                        let mut added = 0usize;
                        for &ps in srcs.iter().rev() {
                            if ps.pos >= iu || (iu - ps.pos) > 480_000 {
                                continue;
                            }
                            if seg_check.query(ps.pos as usize, end_chk) <= cap_m1_i16 {
                                park_cands.push(ParkPair {
                                    src: ps,
                                    dst_pos: iu,
                                    dis_pos: if is_up { iu } else { dis_i.min(n - 1) as u32 },
                                    inv_match: ps.inv ^ pinv,
                                    pol_mask,
                                    is_unpark: is_up,
                                    can_hmr_dispose: can_hmr_dis,
                                    d_eff,
                                });
                                added += 1;
                                if added >= 3 {
                                    break;
                                }
                            }
                        }
                    }
                }
                if min_p >= 16 {
                    if !got_local && pol_mask == 0 && (is_up || can_hmr_dis) {
                        if let Some(holders) = live_map.get(&pkey) {
                            for &(hw, hinv) in holders {
                                let hwu = hw as usize;
                                if hwu == tq || hwu == c1 || hwu == c2 {
                                    continue;
                                }
                                let seg_ok = if q_abi[hwu] {
                                    true
                                } else {
                                    let s = cur_qseg[hwu];
                                    s != u32::MAX
                                        && qsegs[s as usize].start <= iu
                                        && iu <= qsegs[s as usize].end
                                };
                                if seg_ok {
                                    local_cands.push(LocalCut::SingleWire {
                                        pos: iu,
                                        hw,
                                        pol_mask: 0,
                                        inv: hinv ^ pinv,
                                        d_eff,
                                    });
                                    got_local = true;
                                    break;
                                }
                            }
                        }
                    }
                    if let Some(srcs) = copy_sources.get(&pkey) {
                        let mut added = 0usize;
                        for &ps in srcs.iter().rev() {
                            if ps.pos >= iu || (iu - ps.pos) > 220_000 {
                                continue;
                            }
                            if seg_check.query(ps.pos as usize, end_chk) <= cap_m1_i16 {
                                park_cands.push(ParkPair {
                                    src: ps,
                                    dst_pos: iu,
                                    dis_pos: if is_up { iu } else { dis_i.min(n - 1) as u32 },
                                    inv_match: ps.inv ^ pinv,
                                    pol_mask,
                                    is_unpark: is_up,
                                    can_hmr_dispose: can_hmr_dis,
                                    d_eff,
                                });
                                added += 1;
                                if added >= 2 {
                                    break;
                                }
                            }
                        }
                    }
                    if let Some(srcs) = prod_sources.get(&pkey) {
                        let mut added = 0usize;
                        for &ps in srcs.iter().rev() {
                            if ps.pos >= iu || (iu - ps.pos) > 220_000 {
                                continue;
                            }
                            if seg_check.query(ps.pos as usize, end_chk) <= cap_m1_i16 {
                                park_cands.push(ParkPair {
                                    src: ps,
                                    dst_pos: iu,
                                    dis_pos: if is_up { iu } else { dis_i.min(n - 1) as u32 },
                                    inv_match: ps.inv ^ pinv,
                                    pol_mask,
                                    is_unpark: is_up,
                                    can_hmr_dispose: can_hmr_dis,
                                    d_eff,
                                });
                                added += 1;
                                if added >= 2 {
                                    break;
                                }
                            }
                        }
                    }
                }
            }
            if is_uncond && occ[i] <= cap_m1_i32 {
                let (pk, pinv, min_p) = raw_prod.canon_all();
                if min_p >= 16 {
                    let ent = prod_sources.entry(pk).or_default();
                    if ent.len() >= 6 {
                        ent.remove(0);
                    }
                    ent.push(ParkSource {
                        pos: iu,
                        q: c1 as u32,
                        q2: c2 as u32,
                        inv: pinv,
                        kind: SrcKind::ProdCcx,
                    });
                }
            }
        }

        if is_uncond && occ[i] <= cap_m1_i32 {
            match o.kind {
                K::Hmr => {
                    let tq = o.q_target.0 as usize;
                    let (k, inv, min_p) = q[tq].canon_all();
                    if min_p >= 1 {
                        let ent = hmr_sources.entry(k).or_default();
                        if ent.len() >= 8 {
                            ent.remove(0);
                        }
                        ent.push(ParkSource {
                            pos: iu,
                            q: tq as u32,
                            q2: 0,
                            inv,
                            kind: SrcKind::Hmr,
                        });
                    }
                }
                K::X | K::CX | K::CCX => {
                    let tq = o.q_target.0 as usize;
                    if wire_ready_d0[tq] {
                        let (k, inv, min_p) = q[tq].canon_all();
                        if min_p >= 16 {
                            let ent = copy_sources.entry(k).or_default();
                            if ent.len() >= 6 {
                                ent.remove(0);
                            }
                            ent.push(ParkSource {
                                pos: iu,
                                q: tq as u32,
                                q2: 0,
                                inv,
                                kind: SrcKind::CopyBeforeOverwrite,
                            });
                        }
                    }
                }
                _ => {}
            }
        }

        let prev_c1 = if o.kind == K::Swap {
            Some(o.q_control1.0 as usize)
        } else {
            None
        };
        let prev_t = if o.q_target != NO_QUBIT
            && matches!(o.kind, K::CCX | K::CX | K::X | K::Swap | K::Hmr | K::R)
        {
            Some(o.q_target.0 as usize)
        } else {
            None
        };
        step_op(o, &mut q, &mut bits, &mut base, &mut cstack, &mut rng_ctr);
        if let Some(tq) = prev_t {
            upd_live(tq, q[tq], &mut wire_key, &mut live_map);
            wire_ready_d0[tq] = is_uncond && !matches!(o.kind, K::Hmr | K::R);
            lw_s[tq] = i;
        }
        if let Some(aq) = prev_c1 {
            upd_live(aq, q[aq], &mut wire_key, &mut live_map);
            wire_ready_d0[aq] = is_uncond;
            lw_s[aq] = i;
        }
    }
    drop(hmr_sources);
    drop(copy_sources);
    drop(prod_sources);
    drop(live_map);

    // Deduplicate `park_cands` & remove any already proved by `ExactXag`!
    let xag_park_set: HashSet<(SrcKind, u32, u32)> = xag_parks
        .iter()
        .map(|p| (p.src.kind, p.src.pos, p.dst_pos))
        .collect();
    park_cands.sort_by_key(|p| (p.src.pos, p.dst_pos, p.src.kind, p.pol_mask));
    park_cands.dedup_by(|a, b| {
        a.src.pos == b.src.pos && a.dst_pos == b.dst_pos && a.src.kind == b.src.kind
    });
    park_cands.retain(|p| !xag_park_set.contains(&(p.src.kind, p.src.pos, p.dst_pos)));


    // Run Pass B & Pass C (two independent 2048-shot batches!) to filter out carry noise before CDCL!
    for &(btag, aseed, rseed) in &[
        (&b"c7-v6-batchB-diff-999"[..], 0x1357_9BDF_2468_ACE0u64, 7777u64),
        (&b"c7-v7-batchC-diff-333"[..], 0x9E37_79B9_DEAD_BEEFu64, 19937u64),
    ] {
        let (mut qb, mut bb) = build_mixed_batch(btag, aseed);
        let (mut base_b, mut cstack_b, mut rng_b) = (Sig::ALL_ONES, Vec::with_capacity(32), rseed);
        // Index needed source positions & destination checks!
        let mut src_idx_by_pos: HashMap<u32, Vec<usize>> = HashMap::new();
        let mut dst_idx_by_pos: HashMap<u32, Vec<usize>> = HashMap::new();
        for (pi, pp) in park_cands.iter().enumerate() {
            src_idx_by_pos.entry(pp.src.pos).or_default().push(pi);
            dst_idx_by_pos.entry(pp.dst_pos).or_default().push(pi);
        }
        let mut loc_idx_by_pos: HashMap<u32, Vec<usize>> = HashMap::new();
        for (li, lc) in local_cands.iter().enumerate() {
            loc_idx_by_pos.entry(lc.pos()).or_default().push(li);
        }
        let mut src_vals: Vec<Sig> = vec![Sig::ZERO; park_cands.len()];
        let mut park_ok_b = vec![false; park_cands.len()];
        let mut loc_ok_b = vec![false; local_cands.len()];

        for (i, o) in body_ops.iter().enumerate() {
            let iu = i as u32;
            if let Some(pis) = src_idx_by_pos.get(&iu) {
                for &pi in pis {
                    let ps = park_cands[pi].src;
                    src_vals[pi] = match ps.kind {
                        SrcKind::Hmr | SrcKind::CopyBeforeOverwrite => qb[ps.q as usize],
                        SrcKind::ProdCcx => qb[ps.q as usize].and(qb[ps.q2 as usize]),
                    };
                }
            }
            if o.kind == K::CCX {
                let (c1, c2) = (o.q_control1.0 as usize, o.q_control2.0 as usize);
                let eff_b = if o.c_condition != NO_BIT {
                    base_b.and(bb[o.c_condition.0 as usize])
                } else {
                    base_b
                };
                let prod_b = qb[c1].and(qb[c2]);
                if let Some(pis) = dst_idx_by_pos.get(&iu) {
                    for &pi in pis {
                        let pp = &park_cands[pi];
                        let mut term = prod_b;
                        if (pp.pol_mask & 1) != 0 {
                            term = term.xor(qb[c1]);
                        }
                        if (pp.pol_mask & 2) != 0 && c2 != c1 {
                            term = term.xor(qb[c2]);
                        }
                        let expected = if pp.inv_match {
                            src_vals[pi].not_masked(Sig::ALL_ONES)
                        } else {
                            src_vals[pi]
                        };
                        let min_b = expected.canon_all().2;
                        park_ok_b[pi] = term == expected
                            && match pp.src.kind {
                                SrcKind::Hmr => min_b >= 1 || (pp.dst_pos - pp.src.pos) <= 260_000,
                                SrcKind::CopyBeforeOverwrite | SrcKind::ProdCcx => min_b >= 16,
                            };
                    }
                }
                if let Some(lis) = loc_idx_by_pos.get(&iu) {
                    let prod_on_c = prod_b.and(eff_b);
                    for &li in lis {
                        loc_ok_b[li] = match local_cands[li] {
                            LocalCut::Const { val, .. } => {
                                if val == 0 {
                                    prod_on_c == Sig::ZERO
                                } else {
                                    prod_on_c == eff_b
                                }
                            }
                            LocalCut::SingleWire {
                                hw, pol_mask, inv, ..
                            } => {
                                let mut term = prod_b;
                                if (pol_mask & 1) != 0 {
                                    term = term.xor(qb[c1]);
                                }
                                if (pol_mask & 2) != 0 && c2 != c1 {
                                    term = term.xor(qb[c2]);
                                }
                                let rhs = if inv {
                                    qb[hw as usize].not_masked(eff_b)
                                } else {
                                    qb[hw as usize].and(eff_b)
                                };
                                term.and(eff_b) == rhs
                            }

                        };
                    }
                }
            }
            step_op(o, &mut qb, &mut bb, &mut base_b, &mut cstack_b, &mut rng_b);
        }
        local_cands = local_cands
            .into_iter()
            .zip(loc_ok_b)
            .filter(|x| x.1)
            .map(|x| x.0)
            .collect();
        park_cands = park_cands
            .into_iter()
            .zip(park_ok_b)
            .filter(|x| x.1)
            .map(|x| x.0)
            .collect();
        // Prune intermediate (`!is_unpark && !can_hmr_dispose`) candidates whose source has no later terminal consumer!
        let mut max_term_by_src: HashMap<(u32, SrcKind), u32> = HashMap::new();
        for pp in &xag_parks {
            if pp.is_unpark || pp.can_hmr_dispose {
                let e = max_term_by_src.entry((pp.src.pos, pp.src.kind)).or_insert(0);
                *e = (*e).max(pp.dst_pos);
            }
        }
        for pp in &park_cands {
            if pp.is_unpark || pp.can_hmr_dispose {
                let e = max_term_by_src.entry((pp.src.pos, pp.src.kind)).or_insert(0);
                *e = (*e).max(pp.dst_pos);
            }
        }
        park_cands.retain(|pp| {
            pp.is_unpark
                || pp.can_hmr_dispose
                || max_term_by_src
                    .get(&(pp.src.pos, pp.src.kind))
                    .copied()
                    .unwrap_or(0)
                    > pp.dst_pos
        });
    }
    local_cands.sort_by_key(|c| c.pos());
    local_cands.dedup_by_key(|c| c.pos());
    park_cands.sort_by_key(|p| (p.src.pos, p.dst_pos, p.src.kind, p.pol_mask));

    // ========================================================================
    // 4. Prover 2: Tiered `prove_exact_mux` 1-UIP CDCL (`UNSAT` required!)
    // ========================================================================
    let t_sat = Instant::now();
    let mut local_proved = vec![false; local_cands.len()];
    let mut park_proved = vec![false; park_cands.len()];

    let n_workers = std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(8)
        .clamp(1, 12);
    std::thread::scope(|s| {
        let per_l = (local_cands.len() + n_workers - 1) / n_workers;
        for (chunk_c, chunk_p) in local_cands
            .chunks(per_l.max(1))
            .zip(local_proved.chunks_mut(per_l.max(1)))
        {
            let body_ops = &body_ops;
            let q_abi = &q_abi;
            let b_abi = &b_abi;
            let match_push = &match_push;
            s.spawn(move || {
                let mut ctx = ConeCtx::new(nq, nb);
                for (c, out_ok) in chunk_c.iter().zip(chunk_p.iter_mut()) {
                    let site = c.pos() as usize;
                    let o = &body_ops[site];
                    let (c1, c2) = (o.q_control1.0 as usize, o.q_control2.0 as usize);
                    let (qkind, c0, aw) = match *c {
                        LocalCut::Const { val, .. } => (MuxQuery::LocalConst(val), 0, Vec::new()),
                        LocalCut::SingleWire {
                            hw, pol_mask, inv, ..
                        } => {
                            let mut v = pol_aw(c1, c2, pol_mask);
                            v.push(hw as usize);
                            (MuxQuery::LocalAffine, u8::from(inv), v)
                        }
                    };
                    *out_ok = prove_exact_mux(
                        &mut ctx,
                        body_ops,
                        q_abi,
                        b_abi,
                        match_push,
                        qkind,
                        site,
                        c1,
                        c2,
                        c0,
                        &aw,
                        0,
                        0,
                        0,
                        1500,
                        600,
                        24_000,
                        false,
                    ) == 1 || prove_exact_mux(
                        &mut ctx,
                        body_ops,
                        q_abi,
                        b_abi,
                        match_push,
                        qkind,
                        site,
                        c1,
                        c2,
                        c0,
                        &aw,
                        0,
                        0,
                        0,
                        6000,
                        1200,
                        48_000,
                        false,
                    ) == 1;
                }
            });
        }
    });

    std::thread::scope(|s| {
        let per_p = (park_cands.len() + n_workers - 1) / n_workers;
        for (chunk_c, chunk_p) in park_cands
            .chunks(per_p.max(1))
            .zip(park_proved.chunks_mut(per_p.max(1)))
        {
            let body_ops = &body_ops;
            let q_abi = &q_abi;
            let b_abi = &b_abi;
            let match_push = &match_push;
            s.spawn(move || {
                let mut ctx = ConeCtx::new(nq, nb);
                for (pp, out_ok) in chunk_c.iter().zip(chunk_p.iter_mut()) {
                    let site = pp.dst_pos as usize;
                    let o = &body_ops[site];
                    let (c1, c2) = (o.q_control1.0 as usize, o.q_control2.0 as usize);
                    let aw = pol_aw(c1, c2, pp.pol_mask);
                    let qkind = match pp.src.kind {
                        SrcKind::Hmr | SrcKind::CopyBeforeOverwrite => MuxQuery::LoanHold,
                        SrcKind::ProdCcx => MuxQuery::ProdHold(pp.src.q2 as usize),
                    };
                    let mut ok = false;
                    let mut min_g_to_nosev = 0usize;
                    let mut min_g_to_sev = 0usize;
                    let tiers: &[(usize, usize, u32, usize, bool)] = if pp.src.kind == SrcKind::Hmr {
                        &[
                            (24_000, 512, 800, 16_384, true),
                            (24_000, 512, 800, 16_384, false),
                            (24_000, 3_000, 1_500, 50_000, false),
                            (36_000, 8_500, 2_000, 65_536, false),
                            (48_000, 6_000, 1_500, 65_536, true),
                            (80_000, 1_500, 1_200, 32_768, true),
                        ]
                    } else {
                        &[
                            (24_000, 512, 800, 16_384, true),
                            (24_000, 512, 800, 16_384, false),
                            (24_000, 3_000, 1_500, 50_000, false),
                            (36_000, 8_500, 1_600, 65_536, false),
                            (48_000, 6_000, 1_200, 65_536, true),
                        ]
                    };
                    for &(g_to, g_after, conf, back_after, sev) in tiers {
                        if sev && g_to <= min_g_to_sev {
                            continue;
                        }
                        if !sev && g_to <= min_g_to_nosev {
                            continue;
                        }
                        let r = prove_exact_mux(
                            &mut ctx,
                            body_ops,
                            q_abi,
                            b_abi,
                            match_push,
                            qkind,
                            site,
                            c1,
                            c2,
                            u8::from(pp.inv_match),
                            &aw,
                            pp.src.pos as usize,
                            pp.src.q as usize,
                            g_to,
                            g_after,
                            conf,
                            back_after,
                            sev,
                        );
                        if r == 1 {
                            ok = true;
                            break;
                        }
                        if r == -2 {
                            break;
                        }
                        if r == -1 {
                            if sev {
                                min_g_to_sev = min_g_to_sev.max(g_to);
                            } else {
                                min_g_to_nosev = min_g_to_nosev.max(g_to);
                            }
                        }
                    }
                    *out_ok = ok;
                }
            });
        }
    });

    let cdcl_locals: Vec<LocalCut> = local_cands
        .into_iter()
        .zip(local_proved)
        .filter(|x| x.1)
        .map(|x| x.0)
        .collect();
    let cdcl_parks: Vec<ParkPair> = park_cands
        .into_iter()
        .zip(park_proved)
        .filter(|x| x.1)
        .map(|x| x.0)
        .collect();
    let _ = t_sat;

    // ========================================================================
    // 5. Union & Deterministic Scheduling (Swap Unpark + Hmr+CZ Disposal + UncompAff!)
    // ========================================================================
    let mut local_map = xag_locals;
    for lc in cdcl_locals {
        local_map.entry(lc.pos()).or_insert(lc);
    }
    let mut all_parks = xag_parks;
    all_parks.extend(cdcl_parks);

    let mut by_src: BTreeMap<(u32, SrcKind), (ParkSource, Vec<ParkPair>)> = BTreeMap::new();
    for pp in all_parks {
        if local_map.contains_key(&pp.dst_pos) {
            continue;
        }
        by_src
            .entry((pp.src.pos, pp.src.kind))
            .or_insert_with(|| (pp.src, Vec::new()))
            .1
            .push(pp);
    }

    struct GroupCand {
        src: ParkSource,
        end_dst_pos: u32,
        end_dis_pos: u32,
        end_is_unpark: bool,
        vp_inv: bool,
        end_pol: u8,
        end_d_eff: u8,
        mids: Vec<(u32, bool, u8, u8)>,
        exp_t: f64,
    }
    let mut groups: Vec<GroupCand> = Vec::new();
    for (_, (src, mut list)) in by_src {
        list.sort_by_key(|x| (x.dst_pos, !x.is_unpark, x.pol_mask));
        list.dedup_by_key(|x| x.dst_pos);
        // Generate candidate groups ending at ANY valid terminal consumer `ui` (`is_unpark` OR `can_hmr_dispose`)!
        for ui in 0..list.len() {
            let up = list[ui];
            if !up.is_unpark && !up.can_hmr_dispose {
                continue;
            }
            let mut mids = Vec::new();
            let mut exp_t = if up.is_unpark {
                1.0
            } else {
                0.5f64.powi(up.d_eff as i32)
            };
            for k in 0..ui {
                let mp = list[k];
                mids.push((
                    mp.dst_pos,
                    mp.inv_match ^ up.inv_match,
                    mp.pol_mask,
                    mp.d_eff,
                ));
                exp_t += 0.5f64.powi(mp.d_eff as i32);
            }
            groups.push(GroupCand {
                src,
                end_dst_pos: up.dst_pos,
                end_dis_pos: if up.is_unpark { up.dst_pos } else { up.dis_pos },
                end_is_unpark: up.is_unpark,
                vp_inv: up.inv_match,
                end_pol: up.pol_mask,
                end_d_eff: up.d_eff,
                mids,
                exp_t,
            });
        }
    }

    groups.sort_by(|a, b| {
        let bonus_a = 0.08 * f64::from(a.src.kind == SrcKind::Hmr)
            + 0.04 * f64::from(a.end_is_unpark);
        let bonus_b = 0.08 * f64::from(b.src.kind == SrcKind::Hmr)
            + 0.04 * f64::from(b.end_is_unpark);
        let span_a = (a.end_dis_pos - a.src.pos).max(1) as f64;
        let span_b = (b.end_dis_pos - b.src.pos).max(1) as f64;
        let da = ((a.exp_t + bonus_a) / span_a.sqrt() * 1e12) as i64;
        let db = ((b.exp_t + bonus_b) / span_b.sqrt() * 1e12) as i64;
        db.cmp(&da)
            .then_with(|| a.src.pos.cmp(&b.src.pos))
            .then_with(|| a.end_dst_pos.cmp(&b.end_dst_pos))
            .then_with(|| a.end_dis_pos.cmp(&b.end_dis_pos))
            .then_with(|| a.src.kind.cmp(&b.src.kind))
    });

    let mut seg_tree = LazySegMax::build(&occ);
    let mut used_src_op: HashSet<u32> = HashSet::new();
    let mut used_dst: HashSet<u32> = HashSet::new();
    for &pos in local_map.keys() {
        used_dst.insert(pos);
        // If a CCX is replaced by LocalCut, it cannot also be a ProdCcx source!
        used_src_op.insert(pos);
    }

    // Track read-hazard ranges `[end_dst_pos + 1 ..= end_dis_pos]` on `(c1, c2)` when `end_is_unpark == false`,
    // so no other rewrite inserts a write to `c1` or `c2` before `after_ops[end_dis_pos]`!
    let mut next_vq = nq;
    let mut next_bit = nb as u64;
    let mut before_ops: BTreeMap<usize, Vec<Op>> = BTreeMap::new();
    let mut replace_ops: BTreeMap<usize, Vec<Op>> = BTreeMap::new();
    let mut after_ops: BTreeMap<usize, Vec<Op>> = BTreeMap::new();
    let (mut n_hmr, mut n_copy, mut n_prod, mut n_mid, mut n_swap_end, mut n_hmr_end, mut n_occ_blocked) =
        (0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize);
    let mut total_exp_t = 0.0f64;

    for g in &groups {
        // Check source/destination conflicts:
        if used_src_op.contains(&g.src.pos)
            || used_dst.contains(&g.src.pos)
            || used_dst.contains(&g.end_dst_pos)
            || used_src_op.contains(&g.end_dst_pos)
            || replace_ops.contains_key(&(g.src.pos as usize))
            || replace_ops.contains_key(&(g.end_dst_pos as usize))
        {
            continue;
        }
        let (l, r_dst, r_dis) = (
            g.src.pos as usize,
            g.end_dst_pos as usize,
            g.end_dis_pos as usize,
        );
        if seg_tree.query(l, r_dis) >= cap_i16 {
            n_occ_blocked += 1;
            continue;
        }
        // If `!end_is_unpark` and `r_dis > r_dst`, verify no already-scheduled replacement in `(r_dst..=r_dis]` touches `c1, c2`!
        let orig_u = &body_ops[r_dst];
        let (uc1, uc2, ut) = (
            orig_u.q_control1.0 as usize,
            orig_u.q_control2.0 as usize,
            orig_u.q_target.0 as usize,
        );
        if !g.end_is_unpark && r_dis > r_dst {
            let mut clash = false;
            for k in (r_dst + 1)..=r_dis {
                if replace_ops.contains_key(&k) {
                    let ok = &body_ops[k];
                    if ok.q_target.0 as usize == uc1
                        || ok.q_target.0 as usize == uc2
                        || ok.q_control1.0 as usize == uc1
                        || ok.q_control1.0 as usize == uc2
                    {
                        clash = true;
                        break;
                    }
                }
            }
            if clash {
                continue;
            }
        }

        seg_tree.add_range(l, r_dis, 1);
        used_src_op.insert(g.src.pos);
        used_dst.insert(g.end_dst_pos);

        let vp = next_vq;
        next_vq += 1;
        match g.src.kind {
            SrcKind::Hmr => {
                let orig = &body_ops[l];
                let mut rep = Vec::with_capacity(3);
                rep.push(mk_swap(orig.q_target.0 as usize, vp));
                if g.vp_inv {
                    rep.push(mk_x(vp, NO_BIT));
                }
                rep.push(mk_b0(orig.c_target));
                replace_ops.insert(l, rep);
                n_hmr += 1;
            }
            SrcKind::CopyBeforeOverwrite => {
                let ent = before_ops.entry(l).or_default();
                ent.push(mk_cx(g.src.q as usize, vp, NO_BIT));
                if g.vp_inv {
                    ent.push(mk_x(vp, NO_BIT));
                }
                n_copy += 1;
            }
            SrcKind::ProdCcx => {
                let orig = &body_ops[l];
                let mut rep = Vec::with_capacity(3);
                rep.push(mk_ccx(
                    orig.q_control1.0 as usize,
                    orig.q_control2.0 as usize,
                    vp,
                    NO_BIT,
                ));
                rep.push(mk_cx(vp, orig.q_target.0 as usize, NO_BIT));
                if g.vp_inv {
                    rep.push(mk_x(vp, NO_BIT));
                }
                replace_ops.insert(l, rep);
                n_prod += 1;
            }
        }

        for &(mpos, minv, mpol, md) in &g.mids {
            if used_dst.contains(&mpos)
                || used_src_op.contains(&mpos)
                || replace_ops.contains_key(&(mpos as usize))
            {
                continue;
            }
            used_dst.insert(mpos);
            let orig_m = &body_ops[mpos as usize];
            let (mc1, mc2, mt) = (
                orig_m.q_control1.0 as usize,
                orig_m.q_control2.0 as usize,
                orig_m.q_target.0 as usize,
            );
            let mut rep = Vec::with_capacity(4);
            rep.push(mk_cx(vp, mt, orig_m.c_condition));
            for w in pol_aw(mc1, mc2, mpol) {
                rep.push(mk_cx(w, mt, orig_m.c_condition));
            }
            if minv {
                rep.push(mk_x(mt, orig_m.c_condition));
            }
            replace_ops.insert(mpos as usize, rep);
            n_mid += 1;
            total_exp_t += 0.5f64.powi(md as i32);
        }

        if g.end_is_unpark {
            let mut urep = Vec::with_capacity(4);
            urep.push(mk_swap(vp, ut));
            for w in pol_aw(uc1, uc2, g.end_pol) {
                urep.push(mk_cx(w, ut, NO_BIT));
            }
            replace_ops.insert(r_dst, urep);
            n_swap_end += 1;
            total_exp_t += 1.0;
        } else {
            // `vp` holds `(uc1 & uc2) ^ pol_xor(uc1, uc2, end_pol)` (because `vp_inv == up.inv_match`!)
            let mut urep = Vec::with_capacity(3);
            urep.push(mk_cx(vp, ut, orig_u.c_condition));
            for w in pol_aw(uc1, uc2, g.end_pol) {
                urep.push(mk_cx(w, ut, orig_u.c_condition));
            }
            replace_ops.insert(r_dst, urep);

            // Dispose `vp` cleanly at `after_ops[r_dis]` (at `depth == 0`!):
            let mf = BitId(next_bit);
            next_bit += 1;
            let ent = after_ops.entry(r_dis).or_default();
            for w in pol_aw(uc1, uc2, g.end_pol) {
                ent.push(mk_cx(w, vp, NO_BIT));
            }
            ent.push(mk_hmr(vp, mf));
            ent.push(mk_cz(uc1, uc2, mf));
            n_hmr_end += 1;
            total_exp_t += 0.5f64.powi(g.end_d_eff as i32);
        }
    }

    let mut n_loc_aff = 0usize;
    for (&pos, lc) in &local_map {
        let idx = pos as usize;
        if replace_ops.contains_key(&idx) {
            continue;
        }
        let orig = &body_ops[idx];
        let (c1, c2, tq) = (
            orig.q_control1.0 as usize,
            orig.q_control2.0 as usize,
            orig.q_target.0 as usize,
        );
        match *lc {
            LocalCut::Const { val, d_eff, .. } => {
                if val == 0 {
                    replace_ops.insert(idx, Vec::new());
                } else {
                    replace_ops.insert(idx, vec![mk_x(tq, orig.c_condition)]);
                }
                total_exp_t += 0.5f64.powi(d_eff as i32);
                n_loc_aff += 1;
            }
            LocalCut::SingleWire {
                hw,
                pol_mask,
                inv,
                d_eff,
                ..
            } => {
                let mut rep = Vec::with_capacity(4);
                rep.push(mk_cx(hw as usize, tq, orig.c_condition));
                for w in pol_aw(c1, c2, pol_mask) {
                    rep.push(mk_cx(w, tq, orig.c_condition));
                }
                if inv {
                    rep.push(mk_x(tq, orig.c_condition));
                }
                replace_ops.insert(idx, rep);
                total_exp_t += 0.5f64.powi(d_eff as i32);
                n_loc_aff += 1;
            }

        }
    }

    let mut out = Vec::with_capacity(body_ops.len() + 4096);
    for (i, o) in body_ops.iter().enumerate() {
        if let Some(b) = before_ops.remove(&i) {
            out.extend(b);
        }
        if let Some(r) = replace_ops.remove(&i) {
            out.extend(r);
        } else {
            out.push(*o);
        }
        if let Some(a) = after_ops.remove(&i) {
            out.extend(a);
        }
    }
    let pre_t = out
        .iter()
        .filter(|o| matches!(o.kind, K::CCX | K::CCZ))
        .count();
    let mut out = pass_cond_fast(out);
    let post_t = out
        .iter()
        .filter(|o| matches!(o.kind, K::CCX | K::CCZ))
        .count();
    let (_, peak_after, _, _, _) = compute_occ_and_compact(&mut out, cap, true);
    assert!(
        peak_after as usize <= cap,
        "lane3_sigcut output peak_occ={} > cap={}",
        peak_after,
        cap
    );
    eprintln!(
        "[lane3_sigcut] peak={}/{} static_T {} -> {} ({:+}, cond_dead={:+}) loc_aff={} hmr_src={} copy_src={} prod_src={} mid_cx={} swap_end={} hmr_end={} occ_blocked={} proxy_dT=-{:.2} in {:.2}s",
        peak_after,
        cap,
        init_t,
        post_t,
        post_t as isize - init_t as isize,
        post_t as isize - pre_t as isize,
        n_loc_aff,
        n_hmr,
        n_copy,
        n_prod,
        n_mid,
        n_swap_end,
        n_hmr_end,
        n_occ_blocked,
        total_exp_t + 0.5 * (pre_t.saturating_sub(post_t)) as f64,
        t0.elapsed().as_secs_f64()
    );
    out
}
