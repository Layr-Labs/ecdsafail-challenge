// Clean-Room 0-tst 2n+4 SIGNED Graded-Relay Euclidean Inverter (Rev 1.1: ALL-GCD g >= 1 + normalize_pos!)
// Author: t11c (neon-w3-decode825) | Independent audit & Gate Check (3a) cross-verification: t11j (Rev 1.2)
// Provenance: 100% clean-room derived from cleared 633L walkgen.rs/walkplan.rs (7d7501b9) +
//   published Barenco et al. 1995 (PRA 52:3457) Lemma 7.2 dirty-ancilla MCX & 4-step dirty-qubit involution +
//   Takahashi-Tani-Kunihiro 2009 (arXiv:0910.2530) 0-clean adder/comparator.
// Zero blocked commits/trees/notes, zero gate seeds, zero external solver names.
//
// MODES (ALL inside EXACT 2n + 4 Q: l[0..=n], r[0..=n], fire, sign):
//   - `all_gcd = false` (coprime Walk #2 / ITEM 2,10 Walk #1..3, g=1):
//       n=129: 262 Q, 38.13M ops (38.14M w/ normalize_pos), 20.04M CCX, min dirty = n + 2 = 131
//       n=127: 258 Q, 36.51M ops (36.52M w/ normalize_pos), 19.20M CCX, min dirty = n + 2 = 129
//   - `all_gcd = true` (generalized Euclid Walk #1/#3 on ITEM 4/12, ALL g = gcd(w, s) >= 1 AND s = 0!):
//       3-spot [r != 0] 0-tst dirty guard (0 extra Q!, +2.3% ops):
//       n=129: 262 Q, 39.02M ops, 20.63M CCX, min dirty = n + 3 = 132
//       n=127: 258 Q, 37.38M ops, 19.77M CCX, min dirty = n + 3 = 130 (closes 370 + 258 = 628 Q EXACT!)

use std::rc::Rc;

// Row 627-A Big-4 exact relay levers (gated strictly on alt_dirty = 627-only so 628Q is byte-identical).
pub(crate) const B4_07_RELAY_SKIP_SELECT: bool = true;
pub(crate) const B4_13_RELAY_SPARE_EN_CACHE: bool = true;

type V = Vec<i32>;
type Wr = Rc<V>;

pub struct SignedRelayCfg {
    pub n: usize,
    pub l: V,                // len n + 1: l[0..=n]
    pub r: V,                // len n + 1: r[0..=n]
    pub loan: V,             // dirty-borrowed wires (>= n + 2 for coprime, >= n + 3 for all_gcd)
    pub fire: i32,           // 1 clean |0> -> |0>
    pub sign: Option<i32>,   // Some(q) => FULL prelude + exact dual-duty sign (2n + 4 Q)
    pub back: bool,          // false = forward, true = exact unitary adjoint
    pub all_gcd: bool,       // true => handles ALL g = gcd(w, s) >= 1 and s = 0 (3-spot [r != 0] guard)
    pub normalize_pos: bool, // true (requires sign.is_some() && !all_gcd) => exact +s^-1 mod w output (0 extra Q!)
}

struct W {
    spare: bool,
    alt_dirty: bool,
    min_ops: bool,
    l: V,
    r: V,
    y: V,
    tag: V,
    sign: Option<i32>,
    fire: i32,
    g: Vec<u32>,
    mark: Vec<u32>,
    stamp: u32,
}

type F = Box<dyn Fn(&mut W)>;
struct Block {
    f: F,
    rev: bool,
    top: Option<i32>,
    ports: Vec<Option<i32>>,
    tag: Option<V>,
}

fn cat(a: &[i32], b: &[i32]) -> V { let mut v = Vec::with_capacity(a.len() + b.len()); v.extend_from_slice(a); v.extend_from_slice(b); v }
fn cat1(a: &[i32], x: i32) -> V { let mut v = Vec::with_capacity(a.len() + 1); v.extend_from_slice(a); v.push(x); v }
fn gcd(a: usize, b: usize) -> usize { if b == 0 { a } else { gcd(b, a % b) } }
fn gcd_u64(mut a: u64, mut b: u64) -> u64 { while b != 0 { let t = a % b; a = b; b = t; } a }
fn co(a: &[i32], n: usize, t: usize) -> V { (0..t).map(|i| a[n - i]).collect() }
fn rc(a: &[i32]) -> Wr { Rc::new(a.to_vec()) }

impl W {
    fn new(n: usize, has_sign: bool) -> (W, usize, i32) {
        let l: V = (0..=n as i32).collect();
        let r: V = (0..=n as i32).map(|i| i + (n as i32 + 1)).collect();
        let y_len = (2 * n).max(20);
        let y_base = 2 * (n as i32 + 1);
        let y: V = (0..y_len as i32).map(|i| y_base + i).collect();
        let base = y_base + y_len as i32;
        let bits = if n <= 4 { 2 } else { (n - 1).next_power_of_two().trailing_zeros().max(2) as usize };
        let fire = base;
        let sign = if has_sign { Some(fire + 1) } else { None };
        let top = fire + 2;
        assert!(top < 900);
        let mut tag: V = (0..(bits - 1) as i32).map(|i| 900 + i).collect();
        tag.push(top);
        (W { spare: false, alt_dirty: false, min_ops: false, l, r, y, tag, sign, fire, g: Vec::new(), mark: vec![0; 1024], stamp: 0 }, bits, top)
    }

    #[inline]
    fn raw(&mut self, a: i32, b: i32, z: i32) {
        self.g.push((((if a < 0 { 1023 } else { a }) as u32) << 20) | (((if b < 0 { 1023 } else { b }) as u32) << 10) | (z as u32));
    }
    fn x(&mut self, z: i32) { self.raw(-1, -1, z); }
    fn xs(&mut self, a: &[i32]) { for &z in a { self.raw(-1, -1, z); } }

    fn op(&mut self, c: &[i32], z: i32) {
        if c.len() <= 2 {
            self.raw(if c.is_empty() { -1 } else { c[0] }, if c.len() == 2 { c[1] } else { -1 }, z);
            return;
        }
        let n = c.len();
        let need = n - 2;
        let mut b: Vec<i32> = Vec::with_capacity(need);
        self.stamp += 1;
        let st = self.stamp;
        for &q in c { self.mark[q as usize] = st; }
        for &q in &self.y {
            if q != z && self.mark[q as usize] != st {
                b.push(q);
                if b.len() == need { break; }
            }
        }
        assert!(b.len() >= need, "op borrow short: need={} have={}", need, b.len());
        for s in 0..2 {
            if s == 0 { self.raw(c[0], c[1], b[0]); }
            for i in 1..n - 2 { self.raw(c[i + 1], b[i - 1], b[i]); }
            self.raw(c[n - 1], b[n - 3], z);
            for i in (1..=n - 3).rev() { self.raw(c[i + 1], b[i - 1], b[i]); }
            if s == 0 { self.raw(c[0], c[1], b[0]); }
        }
    }

    fn swap(&mut self, c: &[i32], a: i32, b: i32) {
        if a == b { return; }
        self.raw(a, -1, b);
        self.op(&cat1(c, b), a);
        self.raw(a, -1, b);
    }

    fn rot_old(&mut self, c: &[i32], a: &[i32], s: i64) {
        let n = a.len() as i64;
        let s = ((s % n) + n) % n;
        if s == 0 { return; }
        let mut seen = vec![false; n as usize];
        for k in 0..n {
            if seen[k as usize] { continue; }
            seen[k as usize] = true;
            let mut j = (k + s) % n;
            while j != k {
                self.swap(c, a[k as usize], a[j as usize]);
                seen[j as usize] = true;
                j = (j + s) % n;
            }
        }
    }

    fn swap_pairs_refl_2(&mut self, c: &[i32], pairs: &[(i32, i32)]) {
        if pairs.is_empty() { return; }
        if !self.min_ops || c.len() != 2 || pairs.len() < 2 {
            for &(u, v) in pairs { self.swap(c, u, v); }
            return;
        }
        // Single-stage dirty reflection over disjoint pairs: 4*k + 1 ops (2k+1 CCX + 2k CX) vs 6*k ops!
        self.stamp += 1;
        let st = self.stamp;
        for &q in c { self.mark[q as usize] = st; }
        for &(u, v) in pairs {
            self.mark[u as usize] = st;
            self.mark[v as usize] = st;
        }
        let d = *self.y.iter().find(|&&q| self.mark[q as usize] != st).expect("swap_pairs_refl2 loan");
        for &(p, q) in pairs { if p != q { self.raw(p, -1, q); } }
        for &(p, q) in pairs { if p != q { self.raw(d, q, p); } }
        self.raw(c[0], c[1], d);
        for &(p, q) in pairs { if p != q { self.raw(d, q, p); } }
        for &(p, q) in pairs { if p != q { self.raw(p, -1, q); } }
        self.raw(c[0], c[1], d);
    }

    fn rot(&mut self, c: &[i32], a: &[i32], s: i64) {
        // Lease the extra qubit only over an unchanged pair of controls.
        if self.spare && c.len() == 2 {
            self.op(c,899);
            self.rot_old(&[899],a,s);
            self.op(c,899);
            return;
        }
        let n = a.len() as i64;
        if n <= 1 { return; }
        let s = ((s % n) + n) % n;
        if s == 0 { return; }
        let refl = |a0: i64| -> Vec<(i32, i32)> {
            let mut q = Vec::new();
            for i in 0..n {
                let j = (((a0 - i) % n) + n) % n;
                if i < j { q.push((a[i as usize], a[j as usize])); }
            }
            q
        };
        let v1 = refl(0);
        let v2 = refl(s);
        let pairs = (v1.len() + v2.len()) as i64;
        let use_refl = if c.len() == 2 {
            4 * pairs + 2 < 6 * (n - gcd(n as usize, s as usize) as i64)
        } else if self.alt_dirty && c.len() == 3 {
            4 * pairs + 8 < 10 * (n - gcd(n as usize, s as usize) as i64)
        } else {
            false
        };
        if !use_refl {
            return self.rot_old(c, a, s);
        }
        let d = *self.y.iter().find(|q| !c.contains(q) && !a.contains(q)).expect("rot loan");
        for v in [&v1, &v2] {
            for &(p, q) in v.iter() { self.raw(p, -1, q); }
            for &(p, q) in v.iter() { self.raw(d, q, p); }
            self.op(c, d);
            for &(p, q) in v.iter() { self.raw(d, q, p); }
            for &(p, q) in v.iter() { self.raw(p, -1, q); }
        }
    }

    fn zer(&mut self, c: &[i32], arr: &[i32], z: i32) { self.xs(arr); self.op(&cat(c, arr), z); self.xs(arr); }

    fn zero_pair(&mut self, c: &[i32], small: &[i32], large: &[i32], z: i32) {
        let mut cs = cat(c, small);
        for &q in large { if !small.contains(&q) { cs.push(q); } }
        let k = c.len() + small.len();
        let n = cs.len();
        if k < 3 || k >= n { self.zer(c, small, z); self.zer(c, large, z); return; }
        let loan: V = self.y.iter().cloned().filter(|&q| q != z && !cs.contains(&q)).collect();
        assert!(loan.len() >= n - 2, "pair loan");
        self.xs(large);
        for _ in 0..2 {
            self.raw(cs[0], cs[1], loan[0]);
            if k == 3 { self.raw(cs[2], loan[0], z); }
            for j in 2..=n - 2 {
                self.raw(cs[j], loan[j - 2], loan[j - 1]);
                if j + 2 == k { self.raw(cs[k - 1], loan[k - 3], z); }
            }
            self.raw(cs[n - 1], loan[n - 3], z);
            for j in (2..=n - 2).rev() { self.raw(cs[j], loan[j - 2], loan[j - 1]); }
        }
        self.xs(large);
    }

    fn reverse<G: FnOnce(&mut W)>(&mut self, f: G) { let p = self.g.len(); f(self); self.g[p..].reverse(); }

    fn add(&mut self, c: &[i32], a: &[i32], b: &[i32], h: Option<i32>) {
        let n = a.len();
        let k = n - 1;
        if n == 1 {
            if let Some(h) = h { self.op(&cat(c, &[a[0], b[0]]), h); }
            self.op(&cat1(c, a[0]), b[0]);
            return;
        }
        for i in 1..n { self.raw(a[i], -1, b[i]); }
        if let Some(h) = h { self.op(&cat1(c, a[k]), h); }
        for i in (1..=n - 2).rev() { self.raw(a[i], -1, a[i + 1]); }
        for i in 0..n - 1 { self.raw(b[i], a[i], a[i + 1]); }
        if let Some(h) = h { self.op(&cat(c, &[b[k], a[k]]), h); }
        if self.min_ops && c.len() == 2 {
            self.stamp += 1;
            let st = self.stamp;
            for &q in c { self.mark[q as usize] = st; }
            for &q in a { self.mark[q as usize] = st; }
            for &q in b { self.mark[q as usize] = st; }
            let d = *self.y.iter().find(|&&q| self.mark[q as usize] != st).expect("add_alt2 loan");
            let (c0, c1) = (c[0], c[1]);
            let mut df = false;
            self.raw(d, a[k], b[k]);
            self.raw(c0, c1, d);
            df = !df;
            self.raw(d, a[k], b[k]);
            for i in (0..=n - 2).rev() {
                self.raw(b[i], a[i], a[i + 1]);
                self.raw(d, a[i], b[i]);
                self.raw(c0, c1, d);
                df = !df;
                self.raw(d, a[i], b[i]);
            }
            if df { self.raw(c0, c1, d); }
        } else {
            self.op(&cat1(c, a[k]), b[k]);
            for i in (0..=n - 2).rev() { self.raw(b[i], a[i], a[i + 1]); self.op(&cat1(c, a[i]), b[i]); }
        }
        for i in 1..n - 1 { self.raw(a[i], -1, a[i + 1]); }
        for i in 1..n { self.raw(a[i], -1, b[i]); }
    }

    fn lt(&mut self, c: &[i32], a: &[i32], b: &[i32], h: i32) {
        let n = a.len();
        let k = n - 1;
        self.xs(b);
        if n == 1 { self.op(&cat(c, &[a[0], b[0]]), h); self.raw(-1, -1, b[0]); return; }
        for i in 1..n { self.raw(a[i], -1, b[i]); }
        self.op(&cat1(c, a[k]), h);
        for i in (1..=n - 2).rev() { self.raw(a[i], -1, a[i + 1]); }
        for i in 0..n - 1 { self.raw(b[i], a[i], a[i + 1]); }
        self.op(&cat(c, &[b[k], a[k]]), h);
        for i in (0..=n - 2).rev() { self.raw(b[i], a[i], a[i + 1]); }
        for i in 1..n - 1 { self.raw(a[i], -1, a[i + 1]); }
        for i in 1..n { self.raw(a[i], -1, b[i]); }
        self.xs(b);
    }

    fn dirty_digit_top1(&mut self, en: &[i32], a_lo: &[i32], b: &[i32], h: i32) {
        self.dirty_digit_top1_ex(en, a_lo, b, h, false);
    }

    fn dirty_digit_top1_ex(&mut self, en: &[i32], a_lo: &[i32], b: &[i32], h: i32, b_lo_precomp: bool) {
        let m = b.len();
        assert_eq!(a_lo.len() + 1, m);
        let b_hi = b[m - 1];
        if m == 1 { self.op(&cat1(en, b_hi), h); self.op(&cat1(en, h), b_hi); return; }
        let n = m - 1;
        let k = n - 1;
        let b_lo = &b[..n];
        let ctl_h = cat1(en, b_hi);
        let ctl_sub = cat1(en, h);
        if !b_lo_precomp { self.xs(b_lo); }
        if n == 1 {
            self.op(&ctl_h, h);
            self.op(&cat(&ctl_h, &[a_lo[0], b_lo[0]]), h);
            self.op(&cat(&ctl_sub, &[a_lo[0], b_lo[0]]), b_hi);
            self.op(&cat1(&ctl_sub, a_lo[0]), b_lo[0]);
            self.op(&ctl_sub, b_hi);
            if !b_lo_precomp { self.xs(b_lo); }
            return;
        }
        for i in 1..n { self.raw(a_lo[i], -1, b_lo[i]); }
        self.op(&ctl_h, h);
        self.op(&cat1(&ctl_h, a_lo[k]), h);
        for i in (1..=n - 2).rev() { self.raw(a_lo[i], -1, a_lo[i + 1]); }
        for i in 0..n - 1 { self.raw(b_lo[i], a_lo[i], a_lo[i + 1]); }
        self.op(&cat(&ctl_h, &[b_lo[k], a_lo[k]]), h);
        // h has just been finalized. en and h are controls until the end.
        if self.spare {
            self.op(&ctl_sub, 899);
            let single = [899];
            let sub = &single[..];
            self.op(&cat(sub, &[b_lo[k], a_lo[k]]), b_hi);
            self.op(&cat1(sub, a_lo[k]), b_lo[k]);
            for i in (0..=n - 2).rev() { self.raw(b_lo[i], a_lo[i], a_lo[i + 1]); self.op(&cat1(sub, a_lo[i]), b_lo[i]); }
            for i in 1..n - 1 { self.raw(a_lo[i], -1, a_lo[i + 1]); }
            self.op(&cat1(sub, a_lo[k]), b_hi);
            self.op(sub, b_hi);
            self.op(&ctl_sub, 899);
        } else if self.alt_dirty && ctl_sub.len() == 2 {
            // Alternating dirty wire `d` (0 clean qubits): cuts 4n -> 3n CCX!
            self.stamp += 1;
            let st = self.stamp;
            for &q in &ctl_sub { self.mark[q as usize] = st; }
            for &q in a_lo { self.mark[q as usize] = st; }
            for &q in b_lo { self.mark[q as usize] = st; }
            self.mark[b_hi as usize] = st;
            let d = *self.y.iter().find(|&&q| self.mark[q as usize] != st).expect("ddt1 d2");
            let (c0, c1) = (ctl_sub[0], ctl_sub[1]);
            self.op(&cat(&ctl_sub, &[b_lo[k], a_lo[k]]), b_hi);
            let mut df = false;
            self.raw(d, a_lo[k], b_lo[k]); self.raw(c0, c1, d); df = !df; self.raw(d, a_lo[k], b_lo[k]);
            for i in (0..=n - 2).rev() {
                self.raw(b_lo[i], a_lo[i], a_lo[i + 1]);
                self.raw(d, a_lo[i], b_lo[i]); self.raw(c0, c1, d); df = !df; self.raw(d, a_lo[i], b_lo[i]);
            }
            for i in 1..n - 1 { self.raw(a_lo[i], -1, a_lo[i + 1]); }
            self.raw(d, a_lo[k], b_hi); self.raw(c0, c1, d); df = !df; self.raw(d, a_lo[k], b_hi);
            if df { self.raw(c0, c1, d); }
            self.op(&ctl_sub, b_hi);
        } else if self.alt_dirty && ctl_sub.len() == 3 {
            // Two-wire alternating dirty `(d1, d2)` (0 clean qubits): cuts 8n -> 5n CCX!
            self.stamp += 1;
            let st = self.stamp;
            for &q in &ctl_sub { self.mark[q as usize] = st; }
            for &q in a_lo { self.mark[q as usize] = st; }
            for &q in b_lo { self.mark[q as usize] = st; }
            self.mark[b_hi as usize] = st;
            let mut ds = self.y.iter().copied().filter(|&q| self.mark[q as usize] != st);
            let d1 = ds.next().expect("ddt1 d1");
            let d2 = ds.next().expect("ddt1 d2");
            let (e0, e1, hq) = (ctl_sub[0], ctl_sub[1], ctl_sub[2]);
            self.op(&cat(&ctl_sub, &[b_lo[k], a_lo[k]]), b_hi);
            let mut d2f = false;
            let mut xor3 = |g: &mut W, abit: i32, tgt: i32| {
                g.raw(d2, abit, tgt);
                g.raw(d1, hq, d2);
                g.raw(e0, e1, d1);
                g.raw(d1, hq, d2);
                d2f = !d2f;
                g.raw(d2, abit, tgt);
            };
            xor3(self, a_lo[k], b_lo[k]);
            for i in (0..=n - 2).rev() {
                self.raw(b_lo[i], a_lo[i], a_lo[i + 1]);
                xor3(self, a_lo[i], b_lo[i]);
            }
            for i in 1..n - 1 { self.raw(a_lo[i], -1, a_lo[i + 1]); }
            xor3(self, a_lo[k], b_hi);
            if d2f {
                self.raw(d1, hq, d2);
                self.raw(e0, e1, d1);
                self.raw(d1, hq, d2);
            }
            self.op(&ctl_sub, b_hi);
        } else if self.alt_dirty && ctl_sub.len() == 4 {
            // Three-wire alternating dirty `(d1, d2, d3)` (0 clean qubits): cuts 12n -> 7n CCX!
            self.stamp += 1;
            let st = self.stamp;
            for &q in &ctl_sub { self.mark[q as usize] = st; }
            for &q in a_lo { self.mark[q as usize] = st; }
            for &q in b_lo { self.mark[q as usize] = st; }
            self.mark[b_hi as usize] = st;
            let mut ds = self.y.iter().copied().filter(|&q| self.mark[q as usize] != st);
            let d1 = ds.next().expect("ddt1 d1");
            let d2 = ds.next().expect("ddt1 d2");
            let d3 = ds.next().expect("ddt1 d3");
            let (e0, e1, e2, hq) = (ctl_sub[0], ctl_sub[1], ctl_sub[2], ctl_sub[3]);
            self.op(&cat(&ctl_sub, &[b_lo[k], a_lo[k]]), b_hi);
            let mut d3f = false;
            let mut xor4 = |g: &mut W, abit: i32, tgt: i32| {
                g.raw(d3, abit, tgt);
                g.raw(d2, hq, d3);
                g.raw(d1, e2, d2);
                g.raw(e0, e1, d1);
                g.raw(d1, e2, d2);
                g.raw(d2, hq, d3);
                d3f = !d3f;
                g.raw(d3, abit, tgt);
            };
            xor4(self, a_lo[k], b_lo[k]);
            for i in (0..=n - 2).rev() {
                self.raw(b_lo[i], a_lo[i], a_lo[i + 1]);
                xor4(self, a_lo[i], b_lo[i]);
            }
            for i in 1..n - 1 { self.raw(a_lo[i], -1, a_lo[i + 1]); }
            xor4(self, a_lo[k], b_hi);
            if d3f {
                self.raw(d2, hq, d3);
                self.raw(d1, e2, d2);
                self.raw(e0, e1, d1);
                self.raw(d1, e2, d2);
                self.raw(d2, hq, d3);
            }
            self.op(&ctl_sub, b_hi);
        } else {
            let sub = &ctl_sub[..];
            self.op(&cat(sub, &[b_lo[k], a_lo[k]]), b_hi);
            self.op(&cat1(sub, a_lo[k]), b_lo[k]);
            for i in (0..=n - 2).rev() { self.raw(b_lo[i], a_lo[i], a_lo[i + 1]); self.op(&cat1(sub, a_lo[i]), b_lo[i]); }
            for i in 1..n - 1 { self.raw(a_lo[i], -1, a_lo[i + 1]); }
            self.op(&cat1(sub, a_lo[k]), b_hi);
            self.op(sub, b_hi);
        }
        for i in 1..n { self.raw(a_lo[i], -1, b_lo[i]); }
        if !b_lo_precomp { self.xs(b_lo); }
    }

    // B4-13: dirty_digit_top1 when `self.spare` AND `899` already holds `en[0] & en[1]` on entry
    // and must remain `en[0] & en[1]` on exit (exact unitary; en.len() == 2).
    fn dirty_digit_top1_en899(&mut self, en: &[i32], a_lo: &[i32], b: &[i32], h: i32) {
        assert!(self.spare && en.len() == 2);
        let m = b.len();
        assert_eq!(a_lo.len() + 1, m);
        let b_hi = b[m - 1];
        if m == 1 {
            self.op(&[899, b_hi], h);
            self.op(&[899, h], b_hi);
            return;
        }
        let n = m - 1;
        let k = n - 1;
        let b_lo = &b[..n];
        let ctl_h = [899, b_hi];
        self.xs(b_lo);
        if n == 1 {
            self.op(&ctl_h, h);
            self.op(&[899, b_hi, a_lo[0], b_lo[0]], h);
            self.op(&[899, h, a_lo[0], b_lo[0]], b_hi);
            self.op(&[899, h, a_lo[0]], b_lo[0]);
            self.op(&[899, h], b_hi);
            self.xs(b_lo);
            return;
        }
        for i in 1..n { self.raw(a_lo[i], -1, b_lo[i]); }
        self.op(&ctl_h, h);
        self.op(&[899, b_hi, a_lo[k]], h);
        for i in (1..=n - 2).rev() { self.raw(a_lo[i], -1, a_lo[i + 1]); }
        for i in 0..n - 1 { self.raw(b_lo[i], a_lo[i], a_lo[i + 1]); }
        self.op(&[899, b_hi, b_lo[k], a_lo[k]], h);
        // Convert 899 from e = en[0]&en[1] into e&h = e ^ (e & !h), run 1-ctrl sub, then restore 899 -> e.
        self.x(h);
        self.op(&[en[0], en[1], h], 899);
        self.x(h);
        let single = [899];
        let sub = &single[..];
        self.op(&cat(sub, &[b_lo[k], a_lo[k]]), b_hi);
        self.op(&cat1(sub, a_lo[k]), b_lo[k]);
        for i in (0..=n - 2).rev() { self.raw(b_lo[i], a_lo[i], a_lo[i + 1]); self.op(&cat1(sub, a_lo[i]), b_lo[i]); }
        for i in 1..n - 1 { self.raw(a_lo[i], -1, a_lo[i + 1]); }
        self.op(&cat1(sub, a_lo[k]), b_hi);
        self.op(sub, b_hi);
        self.x(h);
        self.op(&[en[0], en[1], h], 899);
        self.x(h);
        for i in 1..n { self.raw(a_lo[i], -1, b_lo[i]); }
        self.xs(b_lo);
    }

    fn multag(&mut self, c: &[i32], q: usize, hi: &[i32], z: i32) {
        let mut neg: V = Vec::new();
        for j in 0..self.tag.len() { if q & (1 << j) == 0 { neg.push(self.tag[j]); } }
        neg.extend_from_slice(hi);
        self.xs(&neg);
        let t = self.tag.clone();
        let mut cc = cat(c, &t);
        cc.extend_from_slice(hi);
        self.op(&cc, z);
        self.xs(&neg);
    }
}

struct Pl { blocks: Vec<Block>, top: Option<i32>, ports: Vec<Option<i32>>, tagv: V }
impl Pl {
    fn new() -> Pl { Pl { blocks: Vec::new(), top: None, ports: Vec::new(), tagv: Vec::new() } }
    fn one(&mut self, f: F) { self.blocks.push(Block { f, rev: false, top: self.top, ports: self.ports.clone(), tag: Some(self.tagv.clone()) }); }
}
fn set_port(ports: &mut Vec<Option<i32>>, i: usize, v: i32) { while ports.len() <= i { ports.push(None); } ports[i] = Some(v); }
fn cat_inv(p: &mut Pl, other: Vec<Block>) { for b in other.into_iter().rev() { p.blocks.push(Block { rev: !b.rev, ..b }); } }
fn norm_relay_notst(p: &mut Pl, tg: &[i32], w: &Wr, controls: &Wr, base: usize, kind: usize) {
    if base > 0 { let (w, c) = (w.clone(), controls.clone()); p.one(Box::new(move |g| g.rot(&c, &w, base as i64))); }
    for j in 1..=kind { set_port(&mut p.ports, j - 1, w[j]); }
    let dual = kind >= 1;
    for j in (0..tg.len()).rev() {
        let s = 1usize << j;
        if s >= w.len() { continue; }
        let (w, c, t) = (w.clone(), controls.clone(), tg[j]);
        p.one(Box::new(move |g| { g.zer(&c, &w[w.len() - s..], t); if dual { g.rot(&cat1(&c, t), &w[base..], s as i64); } else { g.rot(&cat1(&c, t), &w, s as i64); } }));
    }
}
fn rot_blocks(p: &mut Pl, tg: &[i32], w: &Wr, controls: &Wr, dir: i64, base: usize) {
    if base > 0 { let (w, c) = (w.clone(), controls.clone()); p.one(Box::new(move |g| g.rot(&c, &w, dir * base as i64))); }
    for j in 0..tg.len() {
        let s = 1usize << j;
        if s >= w.len() { break; }
        let (w, c, t) = (w.clone(), controls.clone(), tg[j]);
        p.one(Box::new(move |g| g.rot(&cat1(&c, t), &w, dir * s as i64)));
    }
}
fn select_notst(g: &mut W, a: &[i32], r: &[i32], z: i32, guard: &[i32], all_gcd: bool) {
    let d = g.y.pop().expect("select dirty wire");
    let ctl = cat(&[d], guard);
    let word: &[i32] = if all_gcd { r } else { &a[1..] };
    g.lt(&ctl, a, r, z);
    g.zer(&[], word, d);
    g.x(d);
    g.lt(&ctl, a, r, z);
    g.x(d);
    g.zer(&[], word, d);
    g.y.push(d);
}
fn eq_tag_tgt(g: &mut W, c: &[i32], i: usize, base: usize, hi: usize, tgt: i32) {
    if i >= base && i <= hi { g.multag(c, i - base, &[], tgt); }
}

fn plan_relay_notst(w: &W, n: usize, all_gcd: bool, normalize_pos: bool) -> Vec<Block> {
    let use_spare = w.spare;
    let full = w.tag.clone();
    let (l, r_all) = (w.l.clone(), w.r.clone());
    let (fire, sign) = (w.fire, w.sign);
    let c: Wr = Rc::new(vec![fire]);
    let roles: V = full[0..full.len() - 1].iter().rev().cloned().collect();
    let mut p = Pl::new();
    p.tagv = full.clone();

    if let Some(sg) = sign {
        let (ww, ss) = (rc(&l[..n]), rc(&r_all[..n]));
        {
            let (ww, ss) = (ww.clone(), ss.clone());
            p.one(Box::new(move |g| {
                let high = ss[n - 1];
                g.op(&[high], sg);
                g.x(high);
                g.lt(&[high], &ss[..n - 1], &ww[1..], sg);
                g.x(high);
            }));
        }
        {
            let (ww, ss) = (ww.clone(), ss.clone());
            p.one(Box::new(move |g| {
                let cc = [sg];
                g.xs(&ww);
                g.add(&cc, &ww, &ss, None);
                g.xs(&ww);
                for &z in ss.iter() { g.op(&cc, z); }
            }));
        }
        let rn = r_all[n];
        p.one(Box::new(move |g| g.x(rn)));
    }

    for k in 0..n {
        let (t, m) = (k + 1, n - k);
        let a: Wr = rc(&l[..m]);
        let r: Wr = rc(&r_all[..m]);
        let u: Wr = Rc::new(co(&l, n, t));
        let v: Wr = Rc::new(co(&r_all, n, t));
        p.top = Some(r_all[m]);
        p.ports = Vec::new();
        p.tagv = full.clone();

        if k > 0 && k < n - 1 {
            {
                let (a, r, u, v) = (a.clone(), r.clone(), u.clone(), v.clone());
                p.one(Box::new(move |g| {
                    let d1 = g.y.pop().expect("q1 d1");
                    let d2 = g.y.pop().expect("q1 d2");
                    let p_gt = |g: &mut W| { g.lt(&[], &a, &r, d1); };
                    let p_q1 = |g: &mut W| {
                        g.op(&[r[m - 1]], d2);
                        g.x(r[m - 1]);
                        g.lt(&[r[m - 1]], &r[..m - 1], &a[1..], d2);
                        g.x(r[m - 1]);
                    };
                    let leaf = |g: &mut W| {
                        g.op(&[d1, d2], fire);
                        g.xs(&u);
                        g.lt(&[d1, d2], &v, &u, fire);
                        g.xs(&u);
                    };
                    let inner = |g: &mut W| { leaf(g); p_q1(g); leaf(g); g.reverse(|g| p_q1(g)); };
                    inner(g); p_gt(g); inner(g); g.reverse(|g| p_gt(g));
                    g.y.push(d2); g.y.push(d1);
                }));
            }
            {
                let (a, r, u, v, c) = (a.clone(), r.clone(), u.clone(), v.clone(), c.clone());
                p.one(Box::new(move |g| {
                    g.reverse(|g| g.add(&c, &r, &a, None));
                    for j in 0..m { g.swap(&c, a[j], r[j]); }
                    g.add(&c, &v, &u, None);
                    for j in 0..t { g.swap(&c, u[j], v[j]); }
                    if let Some(sg) = sign { g.op(&c, sg); }
                }));
            }
            let lnk = l[n - k];
            let r_chk: Wr = rc(&r_all[..=m]);
            p.one(Box::new(move |g| {
                if all_gcd {
                    // Spot 2 of 3-spot [r != 0] guard: guard lnk with [r_all[0..=m] != 0] via 0-tst dirty involution!
                    let d = g.y.pop().expect("q1 uncomp d");
                    g.op(&[d, lnk], fire);
                    g.zer(&[], &r_chk, d); g.x(d);
                    g.op(&[d, lnk], fire);
                    g.x(d); g.zer(&[], &r_chk, d);
                    g.y.push(d);
                } else {
                    g.op(&[lnk], fire);
                }
            }));
        }

        let depth = roles.len();
        let low = 2usize;
        let wide = 1usize << full.len();
        let mut sectors: Vec<(usize, usize, usize)> = vec![(0, low, 0)];
        for j in 1..depth { let base = 1usize << j; if base < m { sectors.push((base, base, j)); } }
        if depth > 0 { let mut base = 1usize << depth; while base < m { sectors.push((base, wide, depth)); base += wide; } }
        sectors.reverse();

        for (base, width, kind) in sectors {
            let hi = (m - 1).min(base + width - 1);
            let relay = kind > 0;
            let tagv: V = if kind == 0 {
                vec![*full.last().unwrap()]
            } else if kind < depth {
                full[full.len() - 1 - kind .. full.len() - 1].to_vec()
            } else {
                full.clone()
            };
            p.tagv = tagv.clone();
            p.ports = Vec::new();
            let tg0 = tagv[0];
            if let Some(j) = roles.iter().position(|&q| q == tg0) { set_port(&mut p.ports, j, r_all[m]); }
            let matchf = move |g: &mut W, ct: &[i32], wd: &[i32], z: i32| {
                if base + width < m { g.zero_pair(ct, &wd[m - base..], &wd[m - base - width..], z); }
                else { g.zer(ct, &wd[m - base..], z); }
            };
            let whole = base == 0 && hi == m - 1;
            // A nonterminal sector has r != 0. Whenever a > r, a >= 2
            // follows. Thus either old select guard is redundant on this sector.
            // Store its match once on a clean wire and restore it after the compare.
            if use_spare && !whole {
                let (a,r)=(a.clone(),r.clone());
                p.one(Box::new(move |g| {
                    let d=899;
                    if base + width < m {
                        matchf(g, &[], &r, d);
                        g.lt(&[d], &a, &r, fire);
                        matchf(g, &[], &r, d);
                    } else if all_gcd {
                        // Last sector also covers zero. Exclude exactly r == 0.
                        g.zero_pair(&[], &r[m-base..], &r, d);
                        g.lt(&[d], &a, &r, fire);
                        g.zero_pair(&[], &r[m-base..], &r, d);
                    } else {
                        matchf(g, &[], &r, d);
                        select_notst(g, &a, &r, fire, &[d], false);
                        matchf(g, &[], &r, d);
                    }
                }));
            } else if whole {
                let (a, r) = (a.clone(), r.clone());
                p.one(Box::new(move |g| select_notst(g, &a, &r, fire, &[], all_gcd)));
            } else {
                let (a, r) = (a.clone(), r.clone());
                p.one(Box::new(move |g| {
                    if g.alt_dirty && B4_07_RELAY_SKIP_SELECT && base + width < m {
                        // B4-07 (exact): nonterminal sector guarantees r != 0 (and a > r => a >= 2), skip select_notst.
                        g.lt(&[tg0], &a, &r, fire);
                        matchf(g, &[], &r, tg0);
                        g.lt(&[tg0], &a, &r, fire);
                        matchf(g, &[], &r, tg0);
                    } else if g.alt_dirty && B4_07_RELAY_SKIP_SELECT && all_gcd {
                        g.lt(&[tg0], &a, &r, fire);
                        g.zero_pair(&[], &r[m - base..], &r, tg0);
                        g.lt(&[tg0], &a, &r, fire);
                        g.zero_pair(&[], &r[m - base..], &r, tg0);
                    } else {
                        select_notst(g, &a, &r, fire, &[tg0], all_gcd);
                        matchf(g, &[], &r, tg0);
                        select_notst(g, &a, &r, fire, &[tg0], all_gcd);
                        matchf(g, &[], &r, tg0);
                    }
                }));
            }

            p.ports = Vec::new();
            let rm = r_all[m];
            { let c = c.clone(); p.one(Box::new(move |g| g.op(&c, rm))); }
            norm_relay_notst(&mut p, &tagv, &r, &c, base, kind);

            {
                let (a, r, c) = (a.clone(), r.clone(), c.clone());
                p.one(Box::new(move |g| {
                    g.op(&c, r[m - 1]);
                    let lo = if relay { base } else { 0 };
                    g.dirty_digit_top1(&c, &r[lo..m - 1], &a[lo..], r[m - 1]);
                }));
            }

            for i in 0..hi {
                if i >= 1 && i <= kind {
                    let (ri, rim, c) = (r[i], r[i - 1], c.clone());
                    p.one(Box::new(move |g| g.swap(&c, ri, rim)));
                    set_port(&mut p.ports, i - 1, rim);
                }
                if relay && i == base {
                    let (rk, c) = (r[kind], c.clone());
                    p.one(Box::new(move |g| g.op(&c, rk)));
                }
                let (a, r, c) = (a.clone(), r.clone(), c.clone());
                let rk_opt = if relay { Some(r[kind]) } else { None };
                p.one(Box::new(move |g| {
                    let en: V = if !relay { vec![fire, rm] }
                    else if i < base { vec![fire] }
                    else { let rk = rk_opt.unwrap(); eq_tag_tgt(g, &c, i, base, hi, rk); vec![fire, rk] };
                    let rh = &r[i + 1..];
                    let ah = &a[i + 1..];
                    let carry = r[i];
                    let lo = if relay { (base as i64 - i as i64 - 1).max(0) as usize } else { 0 };
                    let head: &[i32] = if lo < rh.len() { &rh[lo..rh.len() - 1] } else { &[] };
                    if g.spare && g.alt_dirty && B4_13_RELAY_SPARE_EN_CACHE && en.len() == 2 {
                        g.op(&en, 899);
                        if a.len() - i >= 2 {
                            let arr = cat(&[carry], &a[i..]);
                            g.rot_old(&[899], &arr, 1);
                        } else {
                            for &z in &a[i..] { g.swap(&[899], carry, z); }
                        }
                        g.dirty_digit_top1_en899(&en, head, &ah[lo.min(ah.len())..], carry);
                        g.op(&[899, carry], a[i]);
                        g.op(&[899, a[i]], carry);
                        g.op(&en, 899);
                    } else {
                        if en.len() == 2 && a.len() - i >= 2 {
                            let arr = cat(&[carry], &a[i..]);
                            g.rot(&en, &arr, 1);
                        } else {
                            for &z in &a[i..] { g.swap(&en, carry, z); }
                        }
                        g.dirty_digit_top1(&en, head, &ah[lo.min(ah.len())..], carry);
                        g.op(&cat1(&en, carry), a[i]);
                        g.op(&cat1(&en, a[i]), carry);
                    }
                }));
            }

            if relay && hi > base {
                let (rk, c) = (r[kind], c.clone());
                p.one(Box::new(move |g| eq_tag_tgt(g, &c, hi, base, hi, rk)));
            }

            for i in (0..hi).rev() {
                let (a, u, v, c2) = (a.clone(), u.clone(), v.clone(), c.clone());
                let rk_opt = if relay { Some(r[kind]) } else { None };
                p.one(Box::new(move |g| {
                    let en: V = if !relay { vec![fire, rm] }
                    else if i < base { vec![fire] }
                    else { let rk = rk_opt.unwrap(); eq_tag_tgt(g, &c2, i + 1, base, hi, rk); vec![fire, rk] };
                    if g.spare && g.alt_dirty && B4_13_RELAY_SPARE_EN_CACHE && en.len() == 2 {
                        g.op(&en, 899);
                        g.reverse(|g| g.dirty_digit_top1_en899(&en, &v[..t - 1], &u, a[i]));
                        if t >= 2 {
                            let mut arr = Vec::with_capacity(t + 1);
                            arr.push(a[i]);
                            for j in (0..t).rev() { arr.push(u[j]); }
                            g.rot_old(&[899], &arr, 1);
                        } else {
                            for j in (0..t).rev() { g.swap(&[899], a[i], u[j]); }
                        }
                        g.op(&en, 899);
                    } else {
                        g.reverse(|g| g.dirty_digit_top1(&en, &v[..t - 1], &u, a[i]));
                        if en.len() == 2 && t >= 2 {
                            let mut arr = Vec::with_capacity(t + 1);
                            arr.push(a[i]);
                            for j in (0..t).rev() { arr.push(u[j]); }
                            g.rot(&en, &arr, 1);
                        } else {
                            for j in (0..t).rev() { g.swap(&en, a[i], u[j]); }
                        }
                    }
                }));
                if relay && i == base {
                    let (rk, c) = (r[kind], c.clone());
                    p.one(Box::new(move |g| { eq_tag_tgt(g, &c, base, base, hi, rk); g.op(&c, rk); }));
                }
            }

            {
                let (r, u, v, c) = (r.clone(), u.clone(), v.clone(), c.clone());
                let lm = l[m];
                p.one(Box::new(move |g| {
                    let carry = r[m - 1];
                    g.reverse(|g| g.dirty_digit_top1(&c, &v[..t - 1], &u, carry));
                    for j in (0..t).rev() { g.swap(&c, carry, u[j]); }
                    g.swap(&c, carry, lm);
                    g.op(&c, carry);
                }));
            }

            for j in (1..=kind).rev() {
                let (rjm, rj, c) = (r[j - 1], r[j], c.clone());
                p.one(Box::new(move |g| g.swap(&c, rjm, rj)));
                set_port(&mut p.ports, j - 1, rj);
            }
            { let (c, lw) = (c.clone(), rc(&l[m..=n])); p.one(Box::new(move |g| g.rot(&c, &lw, -1))); }
            rot_blocks(&mut p, &tagv, &rc(&l[..=n]), &c, -1, base);
            let saved = std::mem::take(&mut p.blocks);
            norm_relay_notst(&mut p, &tagv, &r, &c, base, kind);
            let un = std::mem::replace(&mut p.blocks, saved);
            cat_inv(&mut p, un);
            p.ports = Vec::new();
            {
                let c = c.clone();
                let (lw, lnk) = (rc(&l[..m]), l[n - k]);
                let l2 = l.clone();
                let r_chk: Wr = rc(&r_all[..=m]);
                p.one(Box::new(move |g| {
                    g.op(&c, rm);
                    for j in 0..=n { g.swap(&c, l2[j], g.r[j]); }
                    if let Some(sg) = sign { g.op(&c, sg); }
                    if all_gcd {
                        // Spot 3 of 3-spot [r != 0] guard: guard [lnk] with [r_all[0..=m] != 0] via 0-tst dirty involution!
                        let d = g.y.pop().expect("sec uncomp d");
                        let guard = [d, lnk];
                        let apply = |g: &mut W| {
                            if whole { g.op(&guard, fire); } else { matchf(g, &guard, &lw, fire); }
                        };
                        apply(g);
                        g.zer(&[], &r_chk, d); g.x(d);
                        apply(g);
                        g.x(d); g.zer(&[], &r_chk, d);
                        g.y.push(d);
                    } else {
                        let guard = [lnk];
                        if whole { g.op(&guard, fire); } else { matchf(g, &guard, &lw, fire); }
                    }
                }));
            }
        }
    }
    if let Some(sg) = sign {
        p.top = None;
        p.ports = Vec::new();
        p.one(Box::new(move |g| g.x(sg)));
        if normalize_pos && !all_gcd {
            // Optional exact +s^-1 mod w normalization (0 extra Q!, coprime mode):
            let u_lsb: V = (1..=n).rev().map(|j| l[j]).collect();
            let w_lsb: V = (1..=n).rev().map(|j| r_all[j]).collect();
            p.one(Box::new(move |g| {
                g.op(&[sg], fire);
                g.zer(&[sg], &w_lsb[1..], fire);
                let cc = [fire];
                g.xs(&w_lsb);
                g.add(&cc, &w_lsb, &u_lsb, None);
                g.xs(&w_lsb);
                for &z in u_lsb.iter() { g.op(&cc, z); }
                g.zer(&[sg], &w_lsb[1..], fire);
                g.op(&[sg], fire);
            }));
        }
    }
    p.blocks
}

pub fn emit_stream<S: FnMut(u8, u16, u16, u16)>(cfg: &SignedRelayCfg, spare: bool, sink: S) -> Result<(usize, usize), String> {
    emit_stream_opt(cfg, spare, false, sink)
}
pub fn emit_stream_opt<S: FnMut(u8, u16, u16, u16)>(cfg: &SignedRelayCfg, spare: bool, alt_dirty: bool, sink: S) -> Result<(usize, usize), String> {
    emit_stream_opt_spare(cfg, if spare { Some(627) } else { None }, alt_dirty, sink)
}
pub fn emit_stream_opt_spare<S: FnMut(u8, u16, u16, u16)>(cfg: &SignedRelayCfg, spare_wire: Option<i32>, alt_dirty: bool, mut sink: S) -> Result<(usize, usize), String> {
    let n = cfg.n;
    assert_eq!(cfg.l.len(), n + 1);
    assert_eq!(cfg.r.len(), n + 1);
    let (mut w, _bits, top) = W::new(n, cfg.sign.is_some());
    w.spare = spare_wire.is_some();
    w.alt_dirty = alt_dirty;
    let mut blocks = plan_relay_notst(&w, n, cfg.all_gcd, cfg.normalize_pos);
    let full = w.tag.clone();
    let roles: V = full[0..full.len() - 1].iter().rev().cloned().collect();
    if cfg.back { blocks.reverse(); }
    let mut ports: Vec<Option<i32>> = vec![None; 1024];
    for i in 0..=n { ports[w.l[i] as usize] = Some(cfg.l[i]); ports[w.r[i] as usize] = Some(cfg.r[i]); }
    for i in 0..w.y.len().min(cfg.loan.len()) { ports[w.y[i] as usize] = Some(cfg.loan[i]); }
    if let (Some(vs), Some(ps)) = (w.sign, cfg.sign) { ports[vs as usize] = Some(ps); }
    if let Some(sp) = spare_wire {
        if sp == 627 {
            assert!(n == 127 && cfg.fire < 627 && cfg.sign.unwrap_or(0) < 627);
            assert!(cfg.l.iter().chain(&cfg.r).chain(&cfg.loan).all(|&q| q < 627));
        } else {
            assert!(cfg.fire != sp && cfg.sign != Some(sp));
            assert!(cfg.l.iter().chain(&cfg.r).chain(&cfg.loan).all(|&q| q != sp));
        }
        ports[899] = Some(sp);
    }
    ports[w.fire as usize] = Some(cfg.fire);
    w.y.truncate(w.y.len().min(cfg.loan.len()));
    let physical = |blk_top: Option<i32>, x: u32| -> Result<u32, String> {
        if x == 1023 { return Ok(x); }
        let mut q = x as i32;
        if q == top { q = blk_top.ok_or_else(|| "top outside row".to_string())?; }
        match ports.get(q as usize).copied().flatten() {
            Some(v) if v >= 0 => Ok(v as u32),
            _ => Err(format!("unbound port {}", q)),
        }
    };
    let mut total = 0usize;
    let mut max_work = 0usize;
    let loan_min = *cfg.loan.iter().min().unwrap_or(&i32::MAX) as usize;
    for (bi, blk) in blocks.iter().enumerate() {
        w.g.clear();
        let old_y = w.y.clone();
        if let Some(tg) = &blk.tag { w.tag = tg.clone(); }
        (blk.f)(&mut w);
        w.y = old_y.clone();
        for j in 0..w.g.len() {
            let x = w.g[j];
            let mp = |q: u32| -> Result<u32, String> {
                if q == 1023 { return Ok(q); }
                if let Some(jj) = roles.iter().position(|&z| z == q as i32) {
                    return match blk.ports.get(jj).copied().flatten() {
                        Some(v) => Ok(v as u32),
                        None => Err(format!("blk {} unhosted role {}", bi, jj)),
                    };
                }
                Ok(q)
            };
            let (a, b, z) = (mp(x >> 20 & 1023)?, mp(x >> 10 & 1023)?, mp(x & 1023)?);
            if a == z || b == z || (a == b && a != 1023) { return Err(format!("blk {} dual alias", bi)); }
            w.g[j] = (a << 20) | (b << 10) | z;
        }
        if blk.rev != cfg.back { w.g.reverse(); }
        for &x in &w.g {
            let a = physical(blk.top, x >> 20 & 1023)?;
            let b = physical(blk.top, x >> 10 & 1023)?;
            let t = physical(blk.top, x & 1023)?;
            if a == t || b == t || (a != 1023 && a == b) { return Err(format!("blk {} phys alias", bi)); }
            for &q in &[a, b, t] {
                if q != 1023 && (q as usize) < loan_min { max_work = max_work.max(q as usize + 1); }
            }
            total += 1;
            if a == 1023 && b == 1023 { sink(0, 0, 0, t as u16); }
            else if b == 1023 { sink(1, 0, a as u16, t as u16); }
            else { sink(2, a as u16, b as u16, t as u16); }
        }
    }
    Ok((total, max_work))
}

// =========================================================================
// 2n + 2 SECTORED GRADED-RELAY EUCLIDEAN INVERTER (Q = 625 Wall 1 Core)
// =========================================================================
// Width:
//   - sign == None: l[0..n] (n) + r[0..=n] (n+1) + fire (1) = EXACT 2n + 2 wires (258w at n = 128!)
//   - sign == Some: + sign (1)                              = EXACT 2n + 3 wires (259w at n = 128!)
// Zero Hmr, 100% unitary, exact adjoint (back = true), supports both all_gcd = false and all_gcd = true.
// At every level k in 0..n-1 (m = n - k >= 2, m1 = m - 1):
//   1. Level-k select into outer clean `fire`.
//   2. Free r[m] (`v[k] = 1 -> 0` on active states).
//   3. q = 1 pre-step (0 < k < n-1) into r[m], leaving r[m1] === 0 for 100% of active states.
//   4. Increasing-base log-sectors on r[0..m1] (`0(w1), 1(w1), 2(w2), 4(w4), ...`) using
//      `c0 = r[m1]` as sector enable, exact `dirty_digit_top1` div + MAC, Step S2 (`nz = r[lo..m1] != 0`)
//      to release `c0 -> v_new[k+1]` and set `l[m1] -> 1`, and Step S3 to clear `fire`.

pub struct Relay2n2Cfg {
    pub n: usize,
    pub l: V,                // len n: l[0..n]
    pub r: V,                // len n + 1: r[0..=n]
    pub loan: V,             // dirty-borrowed wires (>= n + 4)
    pub fire: i32,           // 1 clean |0> -> |0>
    pub sign: Option<i32>,   // Some(q) => exact step-parity (+ prelude if !no_prelude), 2n + 3 wires
    pub back: bool,          // false = forward, true = exact unitary adjoint
    pub all_gcd: bool,       // true => handles ALL g = gcd(w, s) >= 1 and s = 0
    pub no_prelude: bool,    // true => skips s > w/2 prelude & r[n]=1 init (assumes s <= w/2, r[n]=1)
}

#[derive(Clone, Copy)]
struct Relay2n2Opts {
    single_fire: bool,
    min_ops_prims: bool,
    super_sectors: bool,
    hoist_x: bool,
}

impl Relay2n2Opts {
    const PROD: Self = Self {
        single_fire: true,
        min_ops_prims: true,
        super_sectors: true,
        hoist_x: true,
    };
}

fn width_to_kind(w: usize) -> usize {
    if w <= 1 { 0 } else { (w - 1).ilog2() as usize + 1 }
}

fn build_sectors_2n2(m1: usize, super_sectors: bool) -> Vec<(usize, usize, usize)> {
    if !super_sectors {
        let mut sectors: Vec<(usize, usize, usize)> = vec![(0, 1, 0)];
        if m1 >= 2 {
            sectors.push((1, 1, 0));
        }
        let mut j = 1usize;
        while (1usize << j) < m1 {
            let br = 1usize << j;
            let w_s = br.min(m1 - br);
            sectors.push((br, w_s, width_to_kind(w_s)));
            j += 1;
        }
        return sectors;
    }
    let sectors: Vec<(usize, usize, usize)> = match m1 {
        0 => Vec::new(),
        1 => vec![(0, 1, 0)],
        2 => vec![(0, 1, 0), (1, 1, 0)],
        3 => vec![(0, 1, 0), (1, 1, 0), (2, 1, 0)],
        4 => vec![(0, 1, 0), (1, 1, 0), (2, 2, 1)],
        5..=7 => vec![(0, 1, 0), (1, 1, 0), (2, 1, 0), (3, m1 - 3, width_to_kind(m1 - 3))],
        8..=12 => vec![(0, 1, 0), (1, 1, 0), (2, 2, 1), (4, m1 - 4, width_to_kind(m1 - 4))],
        13..=71 => {
            let b_last = if m1 <= 21 { 5 } else if m1 <= 38 { 6 } else { 7 };
            let w3 = b_last - 3;
            let wl = m1 - b_last;
            vec![
                (0, 1, 0),
                (1, 1, 0),
                (2, 1, 0),
                (3, w3, width_to_kind(w3)),
                (b_last, wl, width_to_kind(wl)),
            ]
        }
        72..=135 => {
            let wl = m1 - 8;
            vec![(0, 1, 0), (1, 1, 0), (2, 2, 1), (4, 4, 2), (8, wl, width_to_kind(wl))]
        }
        _ => {
            let mut v = vec![(0, 1, 0), (1, 1, 0), (2, 2, 1)];
            let mut br = 4usize;
            while br < m1 {
                let max_w = 1usize << (br - 1).min(20);
                let w_s = max_w.min(m1 - br);
                v.push((br, w_s, width_to_kind(w_s)));
                br += w_s;
            }
            v
        }
    };
    debug_assert_eq!(sectors.iter().map(|&(_, w, _)| w).sum::<usize>(), m1);
    for &(br, _w, ks) in &sectors {
        debug_assert!(ks == 0 || ks < br, "sector tag overflow br={} ks={}", br, ks);
    }
    sectors
}

fn match_band_2n2(g: &mut W, c: &[i32], band: &[i32], hi_off: usize, z: i32) {
    debug_assert!(hi_off <= band.len() && !band.is_empty());
    if g.min_ops && hi_off == 1 {
        g.xs(&band[1..]);
        g.op(&cat(c, band), z);
        g.xs(&band[1..]);
        return;
    }
    if hi_off == band.len() {
        if band.len() == 1 {
            g.op(&cat1(c, band[0]), z);
        } else {
            g.op(c, z);
            g.zer(c, band, z);
        }
    } else {
        g.zero_pair(c, &band[hi_off..], band, z);
    }
}

fn emit_norm_r_2n2(g: &mut W, c: &[i32], r_sub: &[i32], base_r: usize, kind: usize, rev: bool) {
    let m1 = r_sub.len();
    let mut steps: Vec<(usize, usize)> = Vec::with_capacity(kind);
    for b in (0..kind).rev() {
        let sh = 1usize << b;
        if base_r + sh < m1 {
            steps.push((b, sh));
        }
    }
    if !rev {
        for &(b, sh) in &steps {
            let tg = r_sub[1 + b];
            g.zer(c, &r_sub[m1 - sh..m1], tg);
            g.rot(&cat1(c, tg), &r_sub[base_r..m1], sh as i64);
        }
    } else {
        for &(b, sh) in steps.iter().rev() {
            let tg = r_sub[1 + b];
            g.rot(&cat1(c, tg), &r_sub[base_r..m1], -(sh as i64));
            g.zer(c, &r_sub[m1 - sh..m1], tg);
        }
    }
}

fn eq_tag_2n2(g: &mut W, c: &[i32], r_sub: &[i32], tg_pos: &[usize], val: usize, tgt_idx: usize) {
    let kind = tg_pos.len();
    let mut neg: V = Vec::with_capacity(kind);
    let mut cc: V = Vec::with_capacity(c.len() + kind);
    cc.extend_from_slice(c);
    for b in 0..kind {
        let q = r_sub[tg_pos[b]];
        cc.push(q);
        if (val >> b) & 1 == 0 {
            neg.push(q);
        }
    }
    g.xs(&neg);
    g.op(&cc, r_sub[tgt_idx]);
    g.xs(&neg);
}

fn plan_relay_2n2(
    l: &[i32],
    r_all: &[i32],
    fire: i32,
    sign: Option<i32>,
    n: usize,
    all_gcd: bool,
    no_prelude: bool,
    opts: Relay2n2Opts,
) -> Vec<Box<dyn Fn(&mut W)>> {
    let mut blocks: Vec<Box<dyn Fn(&mut W)>> = Vec::new();
    let l_v: V = l.to_vec();
    let r_v: V = r_all.to_vec();
    let single_fire = opts.single_fire;
    let min_ops_prims = opts.min_ops_prims;
    let hoist_x = opts.hoist_x;

    if let Some(sg) = sign {
        if !no_prelude {
            let (ww, ss) = (l_v.clone(), r_v[..n].to_vec());
            blocks.push(Box::new(move |g| {
                let high = ss[n - 1];
                g.op(&[high], sg);
                g.x(high);
                g.lt(&[high], &ss[..n - 1], &ww[1..], sg);
                g.x(high);
            }));
            let (ww, ss) = (l_v.clone(), r_v[..n].to_vec());
            blocks.push(Box::new(move |g| {
                let cc = [sg];
                g.xs(&ww);
                g.add(&cc, &ww, &ss, None);
                g.xs(&ww);
                for &z in &ss { g.op(&cc, z); }
            }));
            let rn = r_v[n];
            blocks.push(Box::new(move |g| g.x(rn)));
        }
    }

    for k in 0..n - 1 {
        let m = n - k;
        let m1 = m - 1;
        let a: V = l_v[..m].to_vec();
        let r_full: V = r_v[..m].to_vec();
        let r_sub: V = r_v[..m1].to_vec();
        let c0 = r_v[m1];
        let rm = r_v[m];
        let u_lo: V = (0..k).map(|i| l_v[n - 1 - i]).collect();
        let v_lo: V = (0..k).map(|i| r_v[n - i]).collect();
        let mut u_ext: V = Vec::with_capacity(k + 1);
        u_ext.extend_from_slice(&u_lo);
        u_ext.push(rm);

        // 1. Level-k select into `fire` + 2. Free `rm` (1 -> 0 when fire == 1)
        {
            let (a, r_full) = (a.clone(), r_full.clone());
            blocks.push(Box::new(move |g| {
                select_notst(g, &a, &r_full, fire, &[], all_gcd);
                g.op(&[fire], rm);
            }));
        }

        // 3. q = 1 pre-step (0 < k < n - 1) into `rm`
        if k > 0 && k < n - 1 {
            let (a, r_full, u_lo, v_lo) = (a.clone(), r_full.clone(), u_lo.clone(), v_lo.clone());
            blocks.push(Box::new(move |g| {
                let d1 = g.y.pop().expect("2n2 q1 d1");
                let p_q1 = |g: &mut W| {
                    g.op(&[r_full[m - 1]], d1);
                    g.x(r_full[m - 1]);
                    g.lt(&[r_full[m - 1]], &r_full[..m - 1], &a[1..], d1);
                    g.x(r_full[m - 1]);
                };
                let leaf = |g: &mut W| {
                    g.op(&[fire, d1], rm);
                    g.xs(&u_lo);
                    g.lt(&[fire, d1], &v_lo, &u_lo, rm);
                    g.xs(&u_lo);
                };
                leaf(g);
                p_q1(g);
                leaf(g);
                g.reverse(|g| p_q1(g));
                g.y.push(d1);

                let c2 = [fire, rm];
                g.reverse(|g| g.add(&c2, &r_full, &a, None));
                if min_ops_prims {
                    let mut pairs_all: Vec<(i32, i32)> = Vec::with_capacity(m + k);
                    for j in 0..m { pairs_all.push((a[j], r_full[j])); }
                    g.swap_pairs_refl_2(&c2, &pairs_all);
                } else {
                    for j in 0..m { g.swap(&c2, a[j], r_full[j]); }
                }
                g.add(&c2, &v_lo, &u_lo, None);
                if min_ops_prims {
                    let pairs_uv: Vec<(i32, i32)> = (0..k).map(|j| (u_lo[j], v_lo[j])).collect();
                    g.swap_pairs_refl_2(&c2, &pairs_uv);
                } else {
                    for j in 0..k { g.swap(&c2, u_lo[j], v_lo[j]); }
                }
                if let Some(sg) = sign { g.op(&c2, sg); }
            }));
        }

        // 3b. In single-fire mode, clear `fire` (1 -> 0) before the multi-sector loop
        //     so each sector drives `fire` alone (`c = [fire]`, saving 1 control everywhere!).
        //     When m1 == 1 there is only 1 sector `(0, 1, 0)` so `fire` is already the sector enable.
        if single_fire && m1 >= 2 {
            let (a, r_full) = (a.clone(), r_full.clone());
            blocks.push(Box::new(move |g| {
                select_notst(g, &a, &r_full, fire, &[], all_gcd);
            }));
        }

        // 4. Increasing-base sectors on r_sub (len m1)
        let sectors = build_sectors_2n2(m1, opts.super_sectors);

        for (base_r, width, kind) in sectors {
            let hi_idx = m1 - base_r;
            let lo_idx = hi_idx - width;
            let hi = (m1 - 1).min(base_r + width - 1);
            let (a, r_full_s, r_sub, v_lo, u_ext, l_k, r_k) = (
                a.clone(), r_full.clone(), r_sub.clone(), v_lo.clone(), u_ext.clone(), l_v.clone(), r_v.clone(),
            );

            let div_hoist = hoist_x && hi > 0 && m1 >= 2;
            let mac_hoist = hoist_x && k > 0;

            // Sector entry + normalize + top digits
            {
                let (a, r_full_s, r_sub) = (a.clone(), r_full_s.clone(), r_sub.clone());
                blocks.push(Box::new(move |g| {
                    let c_vec: V = if single_fire {
                        if m1 >= 2 {
                            // P_entry(S) = (c0 == 0 && r_sub in S) && (a > r_full).
                            // Since r_sub in S => r_full >= 1 and a > r_full => a >= 2, no select_notst needed!
                            let d = g.y.pop().expect("2n2 entry d");
                            g.lt(&[d], &a, &r_full_s, fire);
                            match_band_2n2(g, &[], &r_full_s[lo_idx..m], hi_idx - lo_idx, d);
                            g.lt(&[d], &a, &r_full_s, fire);
                            match_band_2n2(g, &[], &r_full_s[lo_idx..m], hi_idx - lo_idx, d);
                            g.y.push(d);
                        }
                        vec![fire]
                    } else {
                        match_band_2n2(g, &[fire], &r_sub[lo_idx..m1], hi_idx - lo_idx, c0);
                        vec![fire, c0]
                    };
                    let c = &c_vec[..];
                    if base_r > 0 { g.rot(c, &r_sub, base_r as i64); }
                    emit_norm_r_2n2(g, c, &r_sub, base_r, kind, false);
                    g.op(c, r_sub[m1 - 1]);
                    g.dirty_digit_top1(c, &r_sub[base_r..m1 - 1], &a[1 + base_r..m], r_sub[m1 - 1]);
                    if div_hoist {
                        g.xs(&a[0..m1 - 1]);
                        g.dirty_digit_top1_ex(c, &r_sub[base_r..m1 - 1], &a[base_r..m1], a[m - 1], true);
                    } else {
                        g.dirty_digit_top1(c, &r_sub[base_r..m1 - 1], &a[base_r..m1], a[m - 1]);
                    }
                }));
            }

            // Division loop i_rel = 0..hi
            let mut tg_pos: Vec<usize> = (0..kind).map(|b| 1 + b).collect();
            for i_rel in 0..hi {
                let do_swap = i_rel >= 1 && i_rel <= kind;
                if do_swap { tg_pos[i_rel - 1] = i_rel - 1; }
                let tg_snap = tg_pos.clone();
                let (a, r_sub) = (a.clone(), r_sub.clone());
                blocks.push(Box::new(move |g| {
                    let c_vec: V = if single_fire { vec![fire] } else { vec![fire, c0] };
                    let c = &c_vec[..];
                    if do_swap { g.swap(c, r_sub[i_rel], r_sub[i_rel - 1]); }
                    if kind >= 1 && i_rel == base_r { g.op(c, r_sub[kind]); }
                    if kind >= 1 && i_rel >= base_r {
                        eq_tag_2n2(g, c, &r_sub, &tg_snap, i_rel - base_r, kind);
                    }
                    let en: V = if kind == 0 || i_rel < base_r {
                        c_vec.clone()
                    } else {
                        cat1(c, r_sub[kind])
                    };
                    let carry = r_sub[i_rel];
                    let arr = cat(&[carry], &a[i_rel..m1]);
                    if div_hoist {
                        g.x(carry);
                        g.x(a[m1 - 1]);
                        g.rot(&en, &arr, 1);
                        g.x(carry);
                        g.x(a[m1 - 1]);
                    } else {
                        g.rot(&en, &arr, 1);
                    }
                    let start_r = base_r.max(i_rel + 1);
                    g.dirty_digit_top1_ex(&en, &r_sub[start_r..m1 - 1], &a[start_r..m1], carry, div_hoist);
                    if div_hoist {
                        g.x(a[i_rel]);
                    }
                    if min_ops_prims && en.len() == 2 {
                        // On en == 1, a[i_rel] === 0 (rotated from clean carry), so swap moves carry -> a[i_rel] & clears carry!
                        g.swap(&en, carry, a[i_rel]);
                    } else {
                        g.op(&cat1(&en, carry), a[i_rel]);
                        g.op(&cat1(&en, a[i_rel]), carry);
                    }
                }));
            }

            if div_hoist && hi < m1 - 1 {
                let a = a.clone();
                blocks.push(Box::new(move |g| {
                    g.xs(&a[hi..m1 - 1]);
                }));
            }

            if !min_ops_prims && kind >= 1 && hi > base_r {
                let (r_sub, tg_snap) = (r_sub.clone(), tg_pos.clone());
                blocks.push(Box::new(move |g| {
                    let c_vec: V = if single_fire { vec![fire] } else { vec![fire, c0] };
                    eq_tag_2n2(g, &c_vec, &r_sub, &tg_snap, hi - base_r, kind);
                }));
            }

            if mac_hoist {
                let u_lo_h = u_lo.clone();
                blocks.push(Box::new(move |g| {
                    g.xs(&u_lo_h);
                }));
            }

            // MAC loop i_rel = (0..hi).rev()
            for i_rel in (0..hi).rev() {
                let (a, r_sub, v_lo, u_ext, tg_snap) = (
                    a.clone(), r_sub.clone(), v_lo.clone(), u_ext.clone(), tg_pos.clone(),
                );
                blocks.push(Box::new(move |g| {
                    let c_vec: V = if single_fire { vec![fire] } else { vec![fire, c0] };
                    let c = &c_vec[..];
                    if kind >= 1 && i_rel >= base_r && (!min_ops_prims || i_rel + 1 < hi) {
                        eq_tag_2n2(g, c, &r_sub, &tg_snap, i_rel + 1 - base_r, kind);
                    }
                    let en: V = if kind == 0 || i_rel < base_r {
                        c_vec.clone()
                    } else {
                        cat1(c, r_sub[kind])
                    };
                    g.reverse(|g| g.dirty_digit_top1_ex(&en, &v_lo, &u_ext, a[i_rel], mac_hoist));
                    let mut arr = Vec::with_capacity(u_ext.len() + 1);
                    arr.push(a[i_rel]);
                    for &q in u_ext.iter().rev() { arr.push(q); }
                    if mac_hoist {
                        g.x(a[i_rel]);
                        g.x(rm);
                        g.rot(&en, &arr, 1);
                        g.x(a[i_rel]);
                        g.x(rm);
                    } else {
                        g.rot(&en, &arr, 1);
                    }
                    if kind >= 1 && i_rel == base_r {
                        eq_tag_2n2(g, c, &r_sub, &tg_snap, 0, kind);
                        g.op(c, r_sub[kind]);
                    }
                }));
            }

            // Final 2 MAC digits + restore r_sub[m1-1] + undo tg swaps + W_cyc rotate + un-norm + S1 + S2 + S3
            {
                let tg_undo_max = if hi > 0 { kind.min(hi - 1) } else { 0 };
                let u_lo_h = u_lo.clone();
                blocks.push(Box::new(move |g| {
                    let c_vec: V = if single_fire { vec![fire] } else { vec![fire, c0] };
                    let c = &c_vec[..];
                    // Consume a[m - 1] (q_s)
                    g.reverse(|g| g.dirty_digit_top1_ex(c, &v_lo, &u_ext, a[m - 1], mac_hoist));
                    let mut arr = Vec::with_capacity(u_ext.len() + 1);
                    arr.push(a[m - 1]);
                    for &q in u_ext.iter().rev() { arr.push(q); }
                    if mac_hoist {
                        g.x(a[m - 1]);
                        g.x(rm);
                        g.rot(c, &arr, 1);
                        g.x(a[m - 1]);
                        g.x(rm);
                    } else {
                        g.rot(c, &arr, 1);
                    }

                    // Consume r_sub[m1 - 1] (q_{s+1}), carry === 0, restore r_sub[m1 - 1] -> 1
                    g.reverse(|g| g.dirty_digit_top1_ex(c, &v_lo, &u_ext, r_sub[m1 - 1], mac_hoist));
                    if mac_hoist {
                        g.xs(&u_lo_h);
                    }
                    g.op(c, r_sub[m1 - 1]);

                    // Undo tg_pos swaps (restores tg[b] back to r_sub[1 + b])
                    for i_rel in (1..=tg_undo_max).rev() {
                        g.swap(c, r_sub[i_rel - 1], r_sub[i_rel]);
                    }

                    // Rotate W_cyc (len n + 1) by -s into exact canonical reversed packing
                    let mut w_cyc = Vec::with_capacity(n + 1);
                    w_cyc.extend_from_slice(&a[..m1]);
                    w_cyc.push(rm);
                    w_cyc.extend_from_slice(&l_k[m..n]);
                    w_cyc.push(a[m - 1]);
                    if base_r > 0 { g.rot(c, &w_cyc, -(base_r as i64)); }
                    for b in 0..kind {
                        let sh = 1usize << b;
                        if base_r + sh < m1 {
                            g.rot(&cat1(c, r_sub[1 + b]), &w_cyc, -(sh as i64));
                        }
                    }

                    // Un-normalize r_sub
                    emit_norm_r_2n2(g, c, &r_sub, base_r, kind, true);
                    if base_r > 0 { g.rot(c, &r_sub, -(base_r as i64)); }

                    // Step S1: swap into (l, r_all) leaving c0 = r_all[m1] (= 0 in single_fire, 1 in legacy) and l[m1] = v_new[k+1]
                    for j_s in 0..m1 { g.swap(c, l_k[j_s], r_k[j_s]); }
                    g.swap(c, l_k[m1], rm);
                    for j_s in 0..k { g.swap(c, l_k[m + j_s], r_k[m + 1 + j_s]); }
                    g.rot(c, &r_k[m..=n], -1);
                    if let Some(sg) = sign { g.op(c, sg); }

                    // Step S2: place v_new[k+1] into c0 = r_k[m1], set l_k[m1] -> 1
                    if single_fire {
                        if base_r == 0 && width == 1 {
                            // Here v_new[k+1] === 1 (already in l_k[m1]) and c0 === 0 -> single CX!
                            g.op(&[fire], c0);
                        } else {
                            // c0 === 0, l_k[m1] = v_new[k+1] -> swap moves v_new[k+1] to c0 and 0 to l_k[m1], then set l_k[m1] = 1!
                            g.swap(&[fire], l_k[m1], c0);
                            g.op(&[fire], l_k[m1]);
                        }
                    } else if !(base_r == 0 && width == 1) {
                        let r_nz = &r_k[lo_idx..m1];
                        g.x(l_k[m1]);
                        match_band_2n2(g, &[fire, l_k[m1]], r_nz, r_nz.len(), c0);
                        g.x(l_k[m1]);
                        g.x(c0);
                        match_band_2n2(g, &[fire, c0], r_nz, r_nz.len(), l_k[m1]);
                        g.x(c0);
                    }

                    // Step S3: uncompute fire (1 -> 0) for this sector
                    if single_fire && base_r == 0 && width == 1 {
                        g.op(&[l_k[m1], l_k[m1 - 1], c0], fire);
                    } else {
                        let r_nz_lo = if single_fire { lo_idx + 1 } else { lo_idx };
                        let d = g.y.pop().expect("2n2 s3 d");
                        let apply_s3 = |g: &mut W| {
                            match_band_2n2(g, &[d, l_k[m1]], &l_k[lo_idx..m1], hi_idx - lo_idx, fire);
                        };
                        apply_s3(g);
                        g.zer(&[], &r_k[r_nz_lo..m], d);
                        g.x(d);
                        apply_s3(g);
                        g.x(d);
                        g.zer(&[], &r_k[r_nz_lo..m], d);
                        g.y.push(d);
                    }
                }));
            }
        }
    }

    if let Some(sg) = sign {
        blocks.push(Box::new(move |g| g.x(sg)));
    }
    blocks
}

pub fn emit_2n2_stream<S: FnMut(u8, u16, u16, u16)>(
    cfg: &Relay2n2Cfg,
    sink: S,
) -> Result<(usize, usize), String> {
    emit_2n2_stream_with_opts(cfg, Relay2n2Opts::PROD, sink)
}

fn emit_2n2_stream_with_opts<S: FnMut(u8, u16, u16, u16)>(
    cfg: &Relay2n2Cfg,
    opts: Relay2n2Opts,
    mut sink: S,
) -> Result<(usize, usize), String> {
    let n = cfg.n;
    assert_eq!(cfg.l.len(), n);
    assert_eq!(cfg.r.len(), n + 1);
    assert!(n >= 2);
    let l_virt: V = (0..n as i32).collect();
    let r_virt: V = (0..=n as i32).map(|i| i + n as i32).collect();
    let y_len = cfg.loan.len().max(2 * n).min(400);
    let y_base = (2 * n + 1) as i32;
    let y_virt: V = (0..y_len as i32).map(|i| y_base + i).collect();
    let fire_virt = y_base + y_len as i32;
    let sign_virt = if cfg.sign.is_some() { Some(fire_virt + 1) } else { None };
    assert!(fire_virt + 2 < 900);

    let mut w = W {
        spare: false,
        alt_dirty: true,
        min_ops: opts.min_ops_prims,
        l: l_virt.clone(),
        r: r_virt.clone(),
        y: y_virt[..cfg.loan.len().min(y_len)].to_vec(),
        tag: Vec::new(),
        sign: sign_virt,
        fire: fire_virt,
        g: Vec::new(),
        mark: vec![0; 1024],
        stamp: 0,
    };

    let mut blocks = plan_relay_2n2(
        &l_virt,
        &r_virt,
        fire_virt,
        sign_virt,
        n,
        cfg.all_gcd,
        cfg.no_prelude,
        opts,
    );
    if cfg.back {
        blocks.reverse();
    }

    let mut ports: Vec<Option<i32>> = vec![None; 1024];
    for i in 0..n { ports[l_virt[i] as usize] = Some(cfg.l[i]); }
    for i in 0..=n { ports[r_virt[i] as usize] = Some(cfg.r[i]); }
    for i in 0..w.y.len() { ports[w.y[i] as usize] = Some(cfg.loan[i]); }
    ports[fire_virt as usize] = Some(cfg.fire);
    if let (Some(vs), Some(ps)) = (sign_virt, cfg.sign) {
        ports[vs as usize] = Some(ps);
    }

    let physical = |x: u32| -> Result<u32, String> {
        if x == 1023 { return Ok(x); }
        match ports.get(x as usize).copied().flatten() {
            Some(v) if v >= 0 => Ok(v as u32),
            _ => Err(format!("2n2 unbound port {}", x)),
        }
    };

    let mut total = 0usize;
    let mut max_work = 0usize;
    let loan_min = *cfg.loan.iter().min().unwrap_or(&i32::MAX) as usize;
    for (bi, blk) in blocks.iter().enumerate() {
        w.g.clear();
        let old_y = w.y.clone();
        blk(&mut w);
        w.y = old_y;
        if cfg.back {
            w.g.reverse();
        }
        for &x in &w.g {
            let a = physical((x >> 20) & 1023)?;
            let b = physical((x >> 10) & 1023)?;
            let t = physical(x & 1023)?;
            if a == t || b == t || (a != 1023 && a == b) {
                return Err(format!("2n2 blk {} phys alias ({},{},{})", bi, a, b, t));
            }
            for &q in &[a, b, t] {
                if q != 1023 && (q as usize) < loan_min {
                    max_work = max_work.max(q as usize + 1);
                }
            }
            total += 1;
            if a == 1023 && b == 1023 { sink(0, 0, 0, t as u16); }
            else if b == 1023 { sink(1, 0, a as u16, t as u16); }
            else { sink(2, a as u16, b as u16, t as u16); }
        }
    }
    Ok((total, max_work))
}

#[cfg(test)]
mod relay_2n2_tests {
    use super::*;
    use crate::point_add::{row_to_op, NONE as N};
    use crate::sim::{SimExecState, Simulator};
    use ruint::aliases::U256;
    use sha3::{
        digest::{ExtendableOutput, Update, XofReader},
        Shake256,
    };

    fn sim_apply_2n2(sim: &mut Simulator<impl XofReader>, cfg: &Relay2n2Cfg) -> (usize, usize, usize) {
        let mut state = SimExecState::new();
        let mut buf = Vec::with_capacity(8192);
        let mut ccx = 0usize;
        let (total, max_w) = emit_2n2_stream(cfg, |kind, a, b, t| {
            let row = match kind {
                0 => [6u16, t, N, N],
                1 => [8u16, b, t, N],
                2 => { ccx += 1; [13u16, a, b, t] }
                _ => unreachable!(),
            };
            buf.push(row_to_op(row));
            if buf.len() == 8192 {
                sim.apply_chunk(&mut state, buf.iter());
                buf.clear();
            }
        })
        .expect("emit_2n2_stream");
        if !buf.is_empty() {
            sim.apply_chunk(&mut state, buf.iter());
        }
        (total, ccx, max_w)
    }

    #[test]
    fn test_relay_2n2_exhaustive_small_n() {
        for &all_gcd in &[false, true] {
            for &n in &[4usize, 5, 6, 7, 8] {
                let width = 2 * n + 3 + (n + 8);
                let l: V = (0..n as i32).collect();
                let r: V = (n as i32..(2 * n + 1) as i32).collect();
                let fire = (2 * n + 1) as i32;
                let sign = (2 * n + 2) as i32;
                let loan: V = ((2 * n + 3) as i32..width as i32).collect();

                // Collect all (w, s) pairs
                let mut pairs: Vec<(u64, u64)> = Vec::new();
                for w in 1u64..(1u64 << n) {
                    let s_lo = if all_gcd { 0 } else if w == 1 { 0 } else { 1 };
                    let s_hi = if w == 1 { 0 } else { w - 1 };
                    for s in s_lo..=s_hi {
                        if !all_gcd && w > 1 && gcd_u64(w, s) != 1 { continue; }
                        pairs.push((w, s));
                    }
                }

                let cfg_fwd = Relay2n2Cfg {
                    n, l: l.clone(), r: r.clone(), loan: loan.clone(),
                    fire, sign: Some(sign), back: false, all_gcd, no_prelude: false,
                };
                let cfg_back = Relay2n2Cfg { back: true, ..Relay2n2Cfg {
                    n, l: l.clone(), r: r.clone(), loan: loan.clone(),
                    fire, sign: Some(sign), back: true, all_gcd, no_prelude: false,
                }};

                // Test in batches of 64 with dirty loans toggled across both 0 and 1!
                let mut h = Shake256::default();
                h.update(format!("relay2n2-small-{n}-{all_gcd}").as_bytes());
                let mut xof = h.finalize_xof();
                let mut hs = Shake256::default();
                hs.update(format!("relay2n2-small-sim-{n}-{all_gcd}").as_bytes());
                let mut sim_xof = hs.finalize_xof();

                let mut ops_tot = 0usize;
                for chunk in pairs.chunks(64) {
                    let mut sim = Simulator::new(width, 64, &mut sim_xof);
                    let mut loan_init = vec![0u64; loan.len()];
                    for (li, &q) in loan.iter().enumerate() {
                        let mut b8 = [0u8; 8];
                        xof.read(&mut b8);
                        let v = u64::from_le_bytes(b8);
                        sim.qubits[q as usize] = v;
                        loan_init[li] = v;
                    }
                    for (lane, &(w, s)) in chunk.iter().enumerate() {
                        for i in 0..n {
                            if (w >> i) & 1 == 1 { sim.qubits[l[i] as usize] |= 1u64 << lane; }
                            if (s >> i) & 1 == 1 { sim.qubits[r[i] as usize] |= 1u64 << lane; }
                        }
                    }
                    let (t, _ccx, max_w) = sim_apply_2n2(&mut sim, &cfg_fwd);
                    ops_tot = t;
                    assert_eq!(max_w, 2 * n + 3);
                    assert_eq!(sim.phase, 0);
                    assert_eq!(sim.qubits[fire as usize], 0, "fire dirty n={n} ag={all_gcd}");
                    for (li, &q) in loan.iter().enumerate() {
                        assert_eq!(sim.qubits[q as usize], loan_init[li], "loan dirty");
                    }
                    for (lane, &(w, s)) in chunk.iter().enumerate() {
                        let g = gcd_u64(w, s);
                        let wp = w / g;
                        let k_fin = 63 - wp.leading_zeros() as usize;
                        let m_fin = n - k_fin;
                        let mut r_lo_v = 0u64;
                        for i in 0..m_fin {
                            if (sim.qubits[r[i] as usize] >> lane) & 1 == 1 { r_lo_v |= 1 << i; }
                        }
                        assert_eq!(r_lo_v, 0, "r_lo!=0 w={w} s={s}");
                        let mut v_fin = 0u64;
                        for i in 0..=k_fin {
                            if (sim.qubits[r[n - i] as usize] >> lane) & 1 == 1 { v_fin |= 1 << i; }
                        }
                        assert_eq!(v_fin, wp, "v_fin!=wp w={w} s={s}");
                        let mut g_fin = 0u64;
                        for i in 0..m_fin {
                            if (sim.qubits[l[i] as usize] >> lane) & 1 == 1 { g_fin |= 1 << i; }
                        }
                        assert_eq!(g_fin, g, "g_fin!=g w={w} s={s}");
                        let mut u_fin = 0u64;
                        for i in 0..k_fin {
                            if (sim.qubits[l[n - 1 - i] as usize] >> lane) & 1 == 1 { u_fin |= 1 << i; }
                        }
                        let sg = (sim.qubits[sign as usize] >> lane) & 1;
                        if s > 0 && wp > 1 {
                            let sp = s / g;
                            let rhs = if sg == 0 { 1 } else { wp - 1 };
                            assert_eq!((u_fin * sp) % wp, rhs, "inv fail w={w} s={s} u={u_fin} sg={sg} wp={wp}");
                        }
                    }
                    // Adjoint back = true must restore exact inputs!
                    sim_apply_2n2(&mut sim, &cfg_back);
                    assert_eq!(sim.phase, 0);
                    assert_eq!(sim.qubits[fire as usize], 0);
                    assert_eq!(sim.qubits[sign as usize], 0);
                    assert_eq!(sim.qubits[r[n] as usize], 0);
                    for (li, &q) in loan.iter().enumerate() {
                        assert_eq!(sim.qubits[q as usize], loan_init[li]);
                    }
                    for (lane, &(w, s)) in chunk.iter().enumerate() {
                        let mut w_out = 0u64;
                        let mut s_out = 0u64;
                        for i in 0..n {
                            if (sim.qubits[l[i] as usize] >> lane) & 1 == 1 { w_out |= 1 << i; }
                            if (sim.qubits[r[i] as usize] >> lane) & 1 == 1 { s_out |= 1 << i; }
                        }
                        assert_eq!((w_out, s_out), (w, s), "adjoint mismatch");
                    }
                }
                eprintln!(
                    "RELAY_2N2_SMALL n={} all_gcd={} pairs={} ops={} width_work={}",
                    n, all_gcd, pairs.len(), ops_tot, 2 * n + 3
                );
            }
        }
    }

    #[test]
    fn test_relay_2n2_n128_q625_cert() {
        // Test BOTH exact Q=625 modes at n = 128:
        //   (1) I2/I10 mode: sign = None, all_gcd = false, no_prelude = true -> EXACT 258 work wires (max_q <= 624)!
        //   (2) I4/I12 S4_Walk2 mode: sign = Some, all_gcd = true, no_prelude = false + back = true -> EXACT 259 work wires (max_q <= 624)!
        let n = 128usize;
        let width = 625usize;
        let mut h = Shake256::default();
        h.update(b"relay2n2-n128-q625-cert");
        let mut xof = h.finalize_xof();
        let mut hs = Shake256::default();
        hs.update(b"relay2n2-n128-q625-sim");
        let mut sim_xof = hs.finalize_xof();

        // Mode 1: 258 work wires (l=0..128, r=128..257, fire=257, loan=258..625 -> max_q = 624!)
        {
            let l: V = (0..128).collect();
            let r: V = (128..257).collect();
            let fire = 257i32;
            let loan: V = (258..625).collect();
            let cfg = Relay2n2Cfg {
                n, l: l.clone(), r: r.clone(), loan: loan.clone(),
                fire, sign: None, back: false, all_gcd: false, no_prelude: true,
            };
            let mut sim = Simulator::new(width, 64, &mut sim_xof);
            let mut loan_init = vec![0u64; loan.len()];
            for (li, &q) in loan.iter().enumerate() {
                let mut b8 = [0u8; 8];
                xof.read(&mut b8);
                let v = u64::from_le_bytes(b8);
                sim.qubits[q as usize] = v;
                loan_init[li] = v;
            }
            let p_secp = U256::MAX - U256::from(0x1000003d0u64);
            let mut ws: Vec<(U256, U256)> = Vec::with_capacity(64);
            for lane in 0..64 {
                let w = match lane {
                    0 => U256::from(1u64),
                    1 => U256::from(2u64),
                    2 => U256::from(3u64),
                    3 => (U256::ONE << 127) - U256::ONE,
                    4 => U256::ONE << 127,
                    5 => (U256::ONE << 128) - U256::ONE,
                    _ => {
                        let mut b = [0u8; 32];
                        xof.read(&mut b);
                        let x = U256::from_le_bytes(b) >> 128;
                        if x == U256::ZERO { U256::from(7u64) } else { x }
                    }
                };
                let pm = if w == U256::ONE { U256::ZERO } else { p_secp % w };
                let s = if pm + pm > w { w - pm } else { pm };
                ws.push((w, s));
                for i in 0..n {
                    if w.bit(i) { sim.qubits[l[i] as usize] |= 1u64 << lane; }
                    if s.bit(i) { sim.qubits[r[i] as usize] |= 1u64 << lane; }
                }
                sim.qubits[r[n] as usize] |= 1u64 << lane; // v_0 = 1
            }
            let (ops, ccx, max_w) = sim_apply_2n2(&mut sim, &cfg);
            assert_eq!(max_w, 258, "I2/I10 mode must use EXACT 258 work wires");
            assert_eq!(sim.phase, 0);
            assert_eq!(sim.qubits[fire as usize], 0);
            for (li, &q) in loan.iter().enumerate() {
                assert_eq!(sim.qubits[q as usize], loan_init[li]);
            }
            for (lane, &(w, s)) in ws.iter().enumerate() {
                let mut w_out = U256::ZERO;
                for i in 0..n {
                    w_out.set_bit(i, ((sim.qubits[r[n - i] as usize] >> lane) & 1) == 1);
                }
                assert_eq!(w_out, w, "lane {lane} w mismatch");
                assert_eq!((sim.qubits[r[0] as usize] >> lane) & 1, 0);
                assert_eq!((sim.qubits[l[0] as usize] >> lane) & 1, 1);
                let mut u_out = U256::ZERO;
                for i in 0..(n - 1) {
                    u_out.set_bit(i, ((sim.qubits[l[n - 1 - i] as usize] >> lane) & 1) == 1);
                }
                if w > U256::ONE {
                    let prod = u_out.mul_mod(s, w);
                    assert!(prod == U256::ONE || prod == w - U256::ONE, "lane {lane} inv fail");
                } else {
                    assert_eq!(u_out, U256::ZERO);
                }
            }
            eprintln!("RELAY_2N2_N128_I2_MODE (258w, Q=625): PASS 64/64 ops={} ccx={} max_work={}", ops, ccx, max_w);
        }

        // Mode 2: 259 work wires (I4/I12 all_gcd=true + sign + back=true adjoint!)
        {
            let l: V = (0..128).collect();
            let r: V = (128..257).collect();
            let fire = 257i32;
            let sign = 258i32;
            let loan: V = (259..625).collect();
            let cfg_fwd = Relay2n2Cfg {
                n, l: l.clone(), r: r.clone(), loan: loan.clone(),
                fire, sign: Some(sign), back: false, all_gcd: true, no_prelude: false,
            };
            let cfg_back = Relay2n2Cfg {
                n, l: l.clone(), r: r.clone(), loan: loan.clone(),
                fire, sign: Some(sign), back: true, all_gcd: true, no_prelude: false,
            };
            let mut sim = Simulator::new(width, 64, &mut sim_xof);
            let mut loan_init = vec![0u64; loan.len()];
            for (li, &q) in loan.iter().enumerate() {
                let mut b8 = [0u8; 8];
                xof.read(&mut b8);
                let v = u64::from_le_bytes(b8);
                sim.qubits[q as usize] = v;
                loan_init[li] = v;
            }
            let mut ws: Vec<(U256, U256)> = Vec::with_capacity(64);
            for lane in 0..64 {
                let mut b1 = [0u8; 32];
                let mut b2 = [0u8; 32];
                xof.read(&mut b1);
                xof.read(&mut b2);
                let mut w = U256::from_le_bytes(b1) >> 128;
                if w < U256::from(2u64) { w = U256::from(12u64); }
                let mut s = U256::from_le_bytes(b2) % w;
                if lane == 0 { s = U256::ZERO; }
                if lane == 1 { w = (U256::ONE << 127) + U256::from(6u64); s = U256::from(6u64); }
                if lane == 2 { w = U256::from(18u64); s = U256::from(6u64); }
                if lane == 3 { w = (U256::ONE << 128) - U256::from(2u64); s = w >> 1; }
                ws.push((w, s));
                for i in 0..n {
                    if w.bit(i) { sim.qubits[l[i] as usize] |= 1u64 << lane; }
                    if s.bit(i) { sim.qubits[r[i] as usize] |= 1u64 << lane; }
                }
            }
            let (ops, ccx, max_w) = sim_apply_2n2(&mut sim, &cfg_fwd);
            assert_eq!(max_w, 259, "I4/I12 mode must use EXACT 259 work wires");
            assert_eq!(sim.phase, 0);
            assert_eq!(sim.qubits[fire as usize], 0);
            for (li, &q) in loan.iter().enumerate() {
                assert_eq!(sim.qubits[q as usize], loan_init[li]);
            }
            for (lane, &(w, s)) in ws.iter().enumerate() {
                let mut a = w;
                let mut b = s;
                while b != U256::ZERO { let t = a % b; a = b; b = t; }
                let g = a;
                let wp = w / g;
                let k_fin = wp.bit_len() - 1;
                let m_fin = n - k_fin;
                let mut v_fin = U256::ZERO;
                for i in 0..=k_fin {
                    v_fin.set_bit(i, ((sim.qubits[r[n - i] as usize] >> lane) & 1) == 1);
                }
                assert_eq!(v_fin, wp, "lane {lane} wp mismatch");
                let mut g_fin = U256::ZERO;
                for i in 0..m_fin {
                    g_fin.set_bit(i, ((sim.qubits[l[i] as usize] >> lane) & 1) == 1);
                }
                assert_eq!(g_fin, g, "lane {lane} gcd mismatch");
                let mut u_fin = U256::ZERO;
                for i in 0..k_fin {
                    u_fin.set_bit(i, ((sim.qubits[l[n - 1 - i] as usize] >> lane) & 1) == 1);
                }
                let sg = (sim.qubits[sign as usize] >> lane) & 1;
                if s > U256::ZERO && wp > U256::ONE {
                    let sp = s / g;
                    let rhs = if sg == 0 { U256::ONE } else { wp - U256::ONE };
                    assert_eq!(u_fin.mul_mod(sp, wp), rhs, "lane {lane} signed inv fail");
                }
            }
            // Exact adjoint verification
            sim_apply_2n2(&mut sim, &cfg_back);
            assert_eq!(sim.phase, 0);
            assert_eq!(sim.qubits[fire as usize], 0);
            assert_eq!(sim.qubits[sign as usize], 0);
            assert_eq!(sim.qubits[r[n] as usize], 0);
            for (li, &q) in loan.iter().enumerate() {
                assert_eq!(sim.qubits[q as usize], loan_init[li]);
            }
            for (lane, &(w, s)) in ws.iter().enumerate() {
                let mut w_out = U256::ZERO;
                let mut s_out = U256::ZERO;
                for i in 0..n {
                    w_out.set_bit(i, ((sim.qubits[l[i] as usize] >> lane) & 1) == 1);
                    s_out.set_bit(i, ((sim.qubits[r[i] as usize] >> lane) & 1) == 1);
                }
                assert_eq!((w_out, s_out), (w, s), "lane {lane} back mismatch");
            }
            eprintln!("RELAY_2N2_N128_I4_MODE (259w, Q=625, all_gcd+sign+back): PASS 64/64 ops={} ccx={} max_work={}", ops, ccx, max_w);
        }
    }

    #[test]
    fn bench_relay_2n2_ablation_q625() {
        use crate::circuit::OperationType;
        use crate::point_add::cuts_628_wire::AlgebraSink;
        use crate::point_add::post_pass::{
            set_pp_ops_clean, StreamPostConfig, StreamPostPass, TailSchnSwpSink,
        };
        use crate::point_add::row_a_post::{almond_post::OpFoldSink, RowAChainSink};
        use crate::point_add::Row;

        set_pp_ops_clean(true);
        let n = 128usize;
        let l: V = (0..128).collect();
        let r: V = (128..257).collect();
        let fire = 257i32;
        let sign = 258i32;
        let loan: V = (259..625).collect();
        let cfg = Relay2n2Cfg {
            n, l: l.clone(), r: r.clone(), loan: loan.clone(),
            fire, sign: Some(sign), back: false, all_gcd: true, no_prelude: false,
        };
        // Synthetic 512-qubit input declaration prefix so RowAChainSink initializes cleanly.
        let mut prefix: Vec<Row> = Vec::with_capacity(512);
        for i in 0..256u16 {
            prefix.push([2, 0, i, N]);
        }
        for i in 0..256u16 {
            prefix.push([2, 1, 256 + i, N]);
        }
        let configs: &[(&str, Relay2n2Opts)] = &[
            ("BASE_7102ab76", Relay2n2Opts { single_fire: false, min_ops_prims: false, super_sectors: false, hoist_x: false }),
            ("+B1+B3_NO_B2", Relay2n2Opts { single_fire: true, min_ops_prims: false, super_sectors: true, hoist_x: false }),
            ("+B1+B3+B2_REFL", Relay2n2Opts { single_fire: true, min_ops_prims: true, super_sectors: true, hoist_x: false }),
            ("+B1+B3+B2+B4_HOISTX", Relay2n2Opts::PROD),
        ];
        let mut base_raw = 0usize;
        let mut base_post = 0usize;
        for &(label, opts) in configs {
            let mut raw_rows: Vec<Row> = Vec::with_capacity(40_000_000);
            let mut raw_ccx = 0usize;
            emit_2n2_stream_with_opts(&cfg, opts, |kind, a, b, t| {
                let row = match kind {
                    0 => [6u16, t, N, N],
                    1 => [8u16, b, t, N],
                    2 => { raw_ccx += 1; [13u16, a, b, t] }
                    _ => unreachable!(),
                };
                raw_rows.push(row);
            }).unwrap();
            let raw = raw_rows.len();
            let mut final_ops = 0usize;
            let mut final_ccx = 0usize;
            let mut max_q = 0u16;
            let mut post_ops_prod: Vec<crate::circuit::Op> = Vec::new();
            let capture_prod = label == "+B1+B3+B2+B4_HOISTX";
            {
                let mut fold = OpFoldSink::new(|op: &crate::circuit::Op| {
                    final_ops += 1;
                    if matches!(op.kind, OperationType::CCX | OperationType::CCZ) {
                        final_ccx += 1;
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
                        if capture_prod {
                            post_ops_prod.push(*op);
                        }
                    }
                });
                let mut tail = TailSchnSwpSink::new_default(|rows: &[Row]| {
                    fold.push_rows(rows);
                });
                let mut rowa = RowAChainSink::new(625, |rows: &[Row]| {
                    tail.push_slice(rows);
                });
                let mut alg = AlgebraSink::new(625, |rows: &[Row]| {
                    rowa.push_slice(rows);
                });
                let mut sp_cfg = StreamPostConfig::default();
                sp_cfg.max_width = 625;
                sp_cfg.log = false;
                let mut pp = StreamPostPass::new(sp_cfg, |rows: &[Row]| {
                    alg.push_slice(rows);
                });
                pp.push_slice(&prefix);
                pp.push_row([15, 768, N, N]);
                pp.enter_body_scope();
                pp.push_slice(&raw_rows);
                pp.enter_finish_scope();
                pp.push_row([16, 768, N, N]);
                pp.finish();
                alg.finish();
                rowa.finish();
                tail.finish();
                fold.finish();
            }
            let final_body = final_ops.saturating_sub(514);
            if base_raw == 0 { base_raw = raw; base_post = final_body; }
            let d_raw = raw as isize - base_raw as isize;
            let d_post = final_body as isize - base_post as isize;
            eprintln!(
                "RELAY2N2_ABL {:22} raw={:10} ({:+10}, 10x={:+11}) raw_ccx={:10} | POST625={:10} ({:+10}, 10x={:+11}) post_ccx={:10} max_q={}",
                label, raw, d_raw, d_raw * 10, raw_ccx, final_body, d_post, d_post * 10, final_ccx, max_q
            );
            if capture_prod {
                // Exact 64/64 real-Simulator parity: POST625 output vs RAW on identical inputs & dirty loans + mutant catch!
                let mut hx = Shake256::default();
                hx.update(b"relay2n2-post625-parity-in");
                let mut xof = hx.finalize_xof();
                let mut init_q = vec![0u64; 625];
                for q in 0..512 {
                    let mut b8 = [0u8; 8];
                    xof.read(&mut b8);
                    init_q[q] = u64::from_le_bytes(b8);
                }
                init_q[fire as usize] = 0;
                init_q[sign as usize] = 0;
                init_q[r[n] as usize] = 0;
                // Ensure valid w > s >= 0 on every lane
                for lane in 0..64 {
                    let mut w = U256::ZERO;
                    let mut s = U256::ZERO;
                    for i in 0..n {
                        if (init_q[l[i] as usize] >> lane) & 1 == 1 { w.set_bit(i, true); }
                        if (init_q[r[i] as usize] >> lane) & 1 == 1 { s.set_bit(i, true); }
                    }
                    if w < U256::from(2u64) { w = U256::from(17u64); }
                    s %= w;
                    for i in 0..n {
                        if w.bit(i) { init_q[l[i] as usize] |= 1u64 << lane; } else { init_q[l[i] as usize] &= !(1u64 << lane); }
                        if s.bit(i) { init_q[r[i] as usize] |= 1u64 << lane; } else { init_q[r[i] as usize] &= !(1u64 << lane); }
                    }
                }
                let run_sim = |ops: &[crate::circuit::Op]| -> (Vec<u64>, u64) {
                    let mut hs = Shake256::default();
                    hs.update(b"relay2n2-post625-parity-sim");
                    let mut sx = hs.finalize_xof();
                    let mut sim = Simulator::new(625, 65_535, &mut sx);
                    sim.qubits.copy_from_slice(&init_q);
                    let mut st = SimExecState::new();
                    sim.apply_chunk(&mut st, ops.iter());
                    (sim.qubits, sim.phase)
                };
                let raw_ops_vec: Vec<crate::circuit::Op> = raw_rows.iter().map(|&r| row_to_op(r)).collect();
                let res_raw = run_sim(&raw_ops_vec);
                let res_post = run_sim(&post_ops_prod);
                assert_eq!(res_raw, res_post, "RELAY2N2 POST625 parity mismatch vs RAW!");
                // Deliberate mutant check: drop 1 middle op -> MUST be caught!
                let mut mut_ops = post_ops_prod.clone();
                let mid = mut_ops.len() / 2;
                mut_ops.remove(mid);
                let res_mut = run_sim(&mut_ops);
                assert_ne!(res_raw, res_mut, "RELAY2N2 mutant was NOT caught!");
                eprintln!("RELAY2N2_POST625_PARITY_64x64: PASS (0/64 diff, phase=0x{:x}, mutant_caught=1/1)", res_post.1);
            }
        }
    }
}
