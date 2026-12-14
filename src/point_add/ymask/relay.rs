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
        (W { spare: false, alt_dirty: false, l, r, y, tag, sign, fire, g: Vec::new(), mark: vec![0; 1024], stamp: 0 }, bits, top)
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
        if c.len() != 2 || 4 * pairs + 2 >= 6 * (n - gcd(n as usize, s as usize) as i64) {
            return self.rot_old(c, a, s);
        }
        let d = *self.y.iter().find(|q| !c.contains(q) && !a.contains(q)).expect("rot loan");
        for v in [&v1, &v2] {
            for &(p, q) in v.iter() { self.raw(p, -1, q); }
            for &(p, q) in v.iter() { self.raw(d, q, p); }
            self.raw(c[0], c[1], d);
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
        self.op(&cat1(c, a[k]), b[k]);
        for i in (0..=n - 2).rev() { self.raw(b[i], a[i], a[i + 1]); self.op(&cat1(c, a[i]), b[i]); }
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
        let m = b.len();
        assert_eq!(a_lo.len() + 1, m);
        let b_hi = b[m - 1];
        if m == 1 { self.op(&cat1(en, b_hi), h); self.op(&cat1(en, h), b_hi); return; }
        let n = m - 1;
        let k = n - 1;
        let b_lo = &b[..n];
        let ctl_h = cat1(en, b_hi);
        let ctl_sub = cat1(en, h);
        self.xs(b_lo);
        if n == 1 {
            self.op(&ctl_h, h);
            self.op(&cat(&ctl_h, &[a_lo[0], b_lo[0]]), h);
            self.op(&cat(&ctl_sub, &[a_lo[0], b_lo[0]]), b_hi);
            self.op(&cat1(&ctl_sub, a_lo[0]), b_lo[0]);
            self.op(&ctl_sub, b_hi);
            self.xs(b_lo);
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
        self.xs(b_lo);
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
