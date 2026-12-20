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

// Self-dual MBU span markers packed into unused top 2 bits (30..31) of W::g u32 rows.
// Bits 10..29 are 0 so lease's `899 -> z` rewrite (shifts 0, 10, 20) rewrites `MARK_*(899) -> MARK_*(z)` automatically.
const MARK_MASK: u32 = 3 << 30;
const MARK_RESTORE: u32 = 2 << 30;
const MARK_CLEAN_FLIP: u32 = 3 << 30;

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
    cache: usize,
    layout: Option<RelayRoute>,
    spare: bool,
    alt_dirty: bool,
    min_ops: bool,
    batched_ddt1: u8, // 0=legacy, 1=batched L=4 + X-fold, 2=batched L=3,4 + X-fold
    mbu: bool,
    back_dir: bool,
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
        (W { layout: None, cache: 0, spare: false, alt_dirty: false, min_ops: false, batched_ddt1: 0, mbu: false, back_dir: false, l, r, y, tag, sign, fire, g: Vec::new(), mark: vec![0; 1024], stamp: 0 }, bits, top)
    }

    #[inline]
    fn map_wire(&self, x: i32) -> i32 {
        match &self.layout {
            Some(r) if x >= 0 && (x as usize) < r.src.len() => r.at(x),
            _ => x,
        }
    }

    #[inline]
    fn mark_clean_flip(&mut self, q: i32) {
        if self.mbu {
            let q = self.map_wire(q);
            self.g.push(MARK_CLEAN_FLIP | (q as u32));
        }
    }

    #[inline]
    fn mark_restore<G: FnOnce(&mut W)>(&mut self, c: i32, f: G) {
        if !self.mbu {
            f(self);
            return;
        }
        let cm = self.map_wire(c);
        self.g.push(MARK_RESTORE | (cm as u32));
        f(self);
        let cm2 = self.map_wire(c);
        debug_assert_eq!(cm, cm2, "layout changed clean wire inside mark_restore");
        self.g.push(MARK_RESTORE | (cm2 as u32));
    }

    #[inline]
    fn raw(&mut self, a: i32, b: i32, z: i32) {
        let (a,b,z) = (self.map_wire(a),self.map_wire(b),self.map_wire(z));
        self.g.push((((if a < 0 { 1023 } else { a }) as u32) << 20) | (((if b < 0 { 1023 } else { b }) as u32) << 10) | (z as u32));
    }
    fn x(&mut self, z: i32) { self.raw(-1, -1, z); }
    fn xs(&mut self, a: &[i32]) { for &z in a { self.raw(-1, -1, z); } }

    // One clear root. Each asserted pair supplies two conditional
    // ones for the next level. Keep every intermediate conjunction
    // until the final tap, then undo all preparations unconditionally.
    fn rooted(&mut self, c:&[i32], z:i32, root:i32) {
        self.guarded_root_ex(c,z,root,&[],false);
    }

    fn rooted_clean(&mut self, c:&[i32], z:i32, root:i32) {
        self.guarded_root_ex(c,z,root,&[],true);
    }

    // The root need only be clear on the guarded branch. Everything
    // around the middle tap is an unconditional compute and inverse.
    fn guarded_root(&mut self,c:&[i32],z:i32,root:i32,guard:&[i32]) {
        self.guarded_root_ex(c,z,root,guard,false);
    }

    fn guarded_root_ex(&mut self,c:&[i32],z:i32,root:i32,guard:&[i32],_global_clean_root:bool) {
        let start=self.g.len();
        self.raw(c[0],c[1],root);
        let mut layers=Vec::new();
        let mut i=2;
        while i+1<c.len() {
            let (a,b)=(c[i-2],c[i-1]);
            self.x(a);
            if i+2==c.len() {
                self.raw(c[i],c[i+1],a);
                i+=2;
                break;
            }
            self.x(b);
            self.raw(c[i],c[i+1],b);
            layers.push((b,a));
            i+=2;
        }
        let mut tail=if i==c.len(){c[i-4]}else{c[i]};
        for (u,t) in layers.into_iter().rev() {
            self.raw(u,tail,t);
            tail=t;
        }
        let end=self.g.len();
        self.op(&cat(guard,&[root,tail]),z);
        for j in (start..end).rev(){self.g.push(self.g[j]);}
    }

    fn op(&mut self, c: &[i32], z: i32) {
        if c.len() <= 2 {
            self.raw(if c.is_empty() { -1 } else { c[0] }, if c.len() == 2 { c[1] } else { -1 }, z);
            return;
        }
        if self.cache>0 && z!=899 && !c.contains(&899) {
            self.rooted_clean(c,z,899);
            return;
        }
        if self.cache==2 && z!=898 && !c.contains(&898) {
            self.rooted_clean(c,z,898);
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
        if self.cache > 0 && c.len() >= 2 && pairs.len() > 1 {
            if c.len() >= 3 { self.mark_restore(899, |g| g.op(c, 899)); } else { self.op(c, 899); }
            for &(u, v) in pairs { self.swap(&[899], u, v); }
            if c.len() >= 3 { self.mark_restore(899, |g| g.op(c, 899)); } else { self.op(c, 899); }
            return;
        }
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
        if (self.spare && c.len() == 2) || (self.cache > 0 && c.len() >= 2) {
            if c.len() >= 3 { self.mark_restore(899, |g| g.op(c, 899)); } else { self.op(c, 899); }
            self.rot_old(&[899],a,s);
            if c.len() >= 3 { self.mark_restore(899, |g| g.op(c, 899)); } else { self.op(c, 899); }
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

    fn reverse<G: FnOnce(&mut W)>(&mut self, f: G) {
        let p = self.g.len();
        self.back_dir = !self.back_dir;
        f(self);
        self.back_dir = !self.back_dir;
        self.g[p..].reverse();
    }

    fn add(&mut self, c: &[i32], a: &[i32], b: &[i32], h: Option<i32>) {
        if self.cache > 0 && c.len() >= 2 {
            if c.len() >= 3 { self.mark_restore(899, |g| g.op(c, 899)); } else { self.op(c, 899); }
            self.add(&[899], a, b, h);
            if c.len() >= 3 { self.mark_restore(899, |g| g.op(c, 899)); } else { self.op(c, 899); }
            return;
        }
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
            // The first sweep changes b[i] only when a[i] is clear.
            // Carry products survive. The second sweep uses d XOR c0*c1.
            for i in 0..n { self.raw(d, a[i], b[i]); self.raw(d, -1, b[i]); }
            self.raw(c0, c1, d);
            self.raw(d, a[k], b[k]);
            for i in (0..k).rev() {
                self.raw(b[i], a[i], a[i+1]);
                self.raw(d, a[i], b[i]);
            }
            self.raw(c0, c1, d);
            for i in 0..n { self.raw(d, -1, b[i]); }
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
        self.paired_digit(en,a_lo,b,h,b_lo_precomp,false);
    }

    // In a matched forward and reverse pair the last dirty
    // toggle may remain outstanding. The controls agree at both
    // visits. Use deposits outside the running prefix chain.
    fn paired_digit(&mut self,en:&[i32],a_lo:&[i32],b:&[i32],h:i32,b_lo_precomp:bool,paired:bool) {
        let m = b.len();
        assert_eq!(a_lo.len() + 1, m);
        let b_hi = b[m - 1];
        if m == 1 {
            self.op(&cat1(en, b_hi), h); self.op(&cat1(en, h), b_hi);
            return;
        }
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
        if self.cache > 0 {
            // 899 first holds enable AND old top, then enable AND new h.
            // The two predicate taps use the same majority sweep. With
            // two zeros, keep the shared enable on 898 across both taps.
            let paired = paired && !self.mbu;
            let shared = self.cache == 2 && en.len() >= 2;
            assert!((1..=3).contains(&en.len()));
            let mut loans = self.y.iter().skip(if paired {10}else{0}).copied().filter(|q|
                !en.contains(q) && !a_lo.contains(q) && !b.contains(q) && *q != h);
            let d1 = loans.next().expect("digit first loan");
            let d2 = loans.next().expect("digit second loan");
            let dp = loans.next().expect("digit predicate loan");
            // This involution toggles d by the enable. The lower
            // loan may change, but a second application restores it.
            let d = if en.len() == 2 { d1 } else { d2 };
            let step = |g: &mut W| {
                if en.len()==1 {return;}
                if en.len() == 3 { g.raw(d1, en[2], d2); }
                g.raw(en[0], en[1], d1);
                if en.len() == 3 { g.raw(d1, en[2], d2); }
            };
            let switch = |g: &mut W, q| {
                if en.len()==1 {g.raw(en[0],q,899);} else if shared { g.raw(898, q, 899); }
                else {
                    g.raw(d, q, 899);
                    step(g);
                    g.raw(d, q, 899);
                }
            };
            if shared {
                if en.len() >= 3 { self.mark_restore(898, |g| g.op(en, 898)); } else { self.op(en, 898); }
            }
            if self.mbu && !shared && en.len() >= 2 && self.back_dir {
                self.mark_restore(899, |g| { step(g); switch(g, b_hi); });
                self.mark_clean_flip(899);
            } else {
                switch(self, b_hi);
            }
            // Deposit the entire lower comparison in the loan.
            // Its difference is !A_top XOR the final carry product.
            self.raw(899, dp, h);
            self.raw(a_lo[k], -1, dp);
            self.x(dp);
            for i in (1..k).rev() { self.raw(a_lo[i], -1, a_lo[i + 1]); }
            for i in 0..k { self.raw(b_lo[i], a_lo[i], a_lo[i + 1]); }
            self.raw(b_lo[k], a_lo[k], dp);
            self.raw(899, dp, h);
            {
                // Transition directly from E*B to E*H with one
                // evaluation on B XOR H. The new H is already final.
                self.raw(h, -1, b_hi);
                switch(self, b_hi);
                self.raw(h, -1, b_hi);
            }
            self.raw(899, dp, b_hi);
            self.raw(b_lo[k], a_lo[k], dp);
            self.raw(899, a_lo[k], b_lo[k]);
            for i in (0..k).rev() {
                self.raw(b_lo[i], a_lo[i], a_lo[i + 1]);
                self.raw(899, a_lo[i], b_lo[i]);
            }
            for i in 1..k { self.raw(a_lo[i], -1, a_lo[i + 1]); }
            self.x(dp);
            self.raw(a_lo[k], -1, dp);
            self.raw(899, dp, b_hi);
            if self.mbu && !shared && en.len() >= 2 {
                if !self.back_dir {
                    self.mark_clean_flip(899);
                    self.mark_restore(899, |g| { switch(g, h); step(g); });
                } else {
                    switch(self, h);
                }
            } else {
                switch(self, h);
                if !shared && !paired { step(self); }
            }
            if shared {
                if en.len() >= 3 { self.mark_restore(898, |g| g.op(en, 898)); } else { self.op(en, 898); }
            }
            for i in 1..n { self.raw(a_lo[i], -1, b_lo[i]); }
            if !b_lo_precomp { self.xs(b_lo); }
            return;
        }
        if !self.spare && self.alt_dirty && ((self.batched_ddt1 >= 2 && (2..=3).contains(&ctl_sub.len())) || (self.batched_ddt1 >= 1 && ctl_sub.len() == 4)) {
            // Cache P = !original_a[k] XOR (b_mid[k] AND carry[k])
            // on a dirty wire. Echo both controls against the two P states.
            let mut ds = self.y.iter().copied().filter(|q|
                !ctl_sub.contains(q) && !a_lo.contains(q) && !b.contains(q));
            let d1 = ds.next().expect("ddt1 d1");
            let d2 = ds.next().expect("ddt1 d2");
            let dt = if en.len() == 3 { ds.next().expect("ddt1 d3") } else { d2 };
            let dp = ds.next().expect("ddt1 predicate");
            let toggle = |g: &mut W, q| {
                if en.len()==1 {g.raw(en[0],q,dt);return;}
                if en.len() == 3 {
                    g.raw(d2, q, dt);
                    g.raw(d1, en[2], d2);
                } else {
                    g.raw(d1, q, dt);
                }
                g.raw(en[0], en[1], d1);
                if en.len() == 3 {
                    g.raw(d1, en[2], d2);
                    g.raw(d2, q, dt);
                } else {
                    g.raw(d1, q, dt);
                }
            };
            let tap = |g: &mut W, q, z| {
                g.raw(dt, dp, z);
                toggle(g, q);
                g.raw(dt, dp, z);
            };
            tap(self, b_hi, h);
            self.raw(a_lo[k], -1, dp);
            self.x(dp);
            for i in (1..=n - 2).rev() { self.raw(a_lo[i], -1, a_lo[i + 1]); }
            for i in 0..n - 1 { self.raw(b_lo[i], a_lo[i], a_lo[i + 1]); }
            self.raw(b_lo[k], a_lo[k], dp);
            tap(self, b_hi, h);
            // The second tap restored dt. Start the low-word dirty echo.
            for i in 0..n { self.raw(dt, a_lo[i], b_lo[i]); }
            for i in 0..n { self.raw(dt, -1, b_lo[i]); }
            tap(self, h, b_hi);
            // The previous writes preserve b_mid[i] AND carry[i].
            self.raw(b_lo[k], a_lo[k], dp);
            self.raw(dt, a_lo[k], b_lo[k]);
            for i in (0..=n - 2).rev() {
                self.raw(b_lo[i], a_lo[i], a_lo[i + 1]);
                self.raw(dt, a_lo[i], b_lo[i]);
            }
            for i in 1..n - 1 { self.raw(a_lo[i], -1, a_lo[i + 1]); }
            self.x(dp);
            self.raw(a_lo[k], -1, dp);
            tap(self, h, b_hi);
            for i in 0..n { self.raw(dt, -1, b_lo[i]); }
            for i in 1..n { self.raw(a_lo[i], -1, b_lo[i]); }
            if !b_lo_precomp { self.xs(b_lo); }
            return;
        }
        if self.batched_ddt1 >= 1 && ctl_h.len() >= 3 {
            self.x(a_lo[k]);
            self.op(&cat1(&ctl_h, a_lo[k]), h);
            self.x(a_lo[k]);
        } else {
            self.op(&ctl_h, h);
            self.op(&cat1(&ctl_h, a_lo[k]), h);
        }
        for i in (1..=n - 2).rev() { self.raw(a_lo[i], -1, a_lo[i + 1]); }
        for i in 0..n - 1 { self.raw(b_lo[i], a_lo[i], a_lo[i + 1]); }
        self.op(&cat(&ctl_h, &[b_lo[k], a_lo[k]]), h);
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

            let d=*self.y.iter().find(|q| !ctl_sub.contains(q) && !a_lo.contains(q) && !b.contains(q)).unwrap();
            self.op(&cat(&ctl_sub,&[b_lo[k],a_lo[k]]),b_hi);
            for i in 0..n {self.raw(d,a_lo[i],b_lo[i]);self.raw(d,-1,b_lo[i]);}
            self.op(&ctl_sub,d);
            self.raw(d,a_lo[k],b_lo[k]);
            for i in (0..k).rev() {
                self.raw(b_lo[i],a_lo[i],a_lo[i+1]);
                self.raw(d,a_lo[i],b_lo[i]);
            }
            self.op(&ctl_sub,d);
            for i in 0..n {self.raw(d,-1,b_lo[i]);}
            for i in 1..k {self.raw(a_lo[i],-1,a_lo[i+1]);}
            self.op(&cat1(&ctl_sub,a_lo[k]),b_hi);
            self.op(&ctl_sub,b_hi);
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
            if self.batched_ddt1 >= 1 {
                self.x(a_lo[k]);
                xor3(self, a_lo[k], b_hi);
                self.x(a_lo[k]);
                if d2f {
                    self.raw(d1, hq, d2);
                    self.raw(e0, e1, d1);
                    self.raw(d1, hq, d2);
                }
            } else {
                xor3(self, a_lo[k], b_hi);
                if d2f {
                    self.raw(d1, hq, d2);
                    self.raw(e0, e1, d1);
                    self.raw(d1, hq, d2);
                }
                self.op(&ctl_sub, b_hi);
            }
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

    // Exact dirty_digit_top1_ex specialized for a_lo[0] === 1 (constant 1), taking a_lo_hi = a_lo[1..].
    fn dirty_digit_top1_lsb1_ex(&mut self, en: &[i32], a_lo_hi: &[i32], b: &[i32], h: i32, b_lo_precomp: bool) {
        let m = b.len();
        assert_eq!(a_lo_hi.len() + 2, m);
        let b_hi = b[m - 1];
        let n = m - 1;
        let k = n - 1;
        let b_lo = &b[..n];
        let ctl_h = cat1(en, b_hi);
        let ctl_sub = cat1(en, h);
        if !b_lo_precomp { self.xs(b_lo); }
        if n == 1 {
            self.op(&ctl_h, h);
            self.op(&cat1(&ctl_h, b_lo[0]), h);
            self.op(&cat1(&ctl_sub, b_lo[0]), b_hi);
            self.op(&ctl_sub, b_lo[0]);
            self.op(&ctl_sub, b_hi);
            if !b_lo_precomp { self.xs(b_lo); }
            return;
        }
        for i in 1..n { self.raw(a_lo_hi[i - 1], -1, b_lo[i]); }
        if self.batched_ddt1 >= 1 && ctl_h.len() >= 3 {
            self.x(a_lo_hi[k - 1]);
            self.op(&cat1(&ctl_h, a_lo_hi[k - 1]), h);
            self.x(a_lo_hi[k - 1]);
        } else {
            self.op(&ctl_h, h);
            self.op(&cat1(&ctl_h, a_lo_hi[k - 1]), h);
        }
        for i in (1..=n - 2).rev() { self.raw(a_lo_hi[i - 1], -1, a_lo_hi[i]); }
        self.raw(b_lo[0], -1, a_lo_hi[0]);
        for i in 1..n - 1 { self.raw(b_lo[i], a_lo_hi[i - 1], a_lo_hi[i]); }
        self.op(&cat(&ctl_h, &[b_lo[k], a_lo_hi[k - 1]]), h);
        if self.alt_dirty && ((self.batched_ddt1 >= 2 && ctl_sub.len() == 3) || (self.batched_ddt1 >= 1 && ctl_sub.len() == 4)) {
            self.stamp += 1;
            let st = self.stamp;
            for &q in &ctl_sub { self.mark[q as usize] = st; }
            for &q in a_lo_hi { self.mark[q as usize] = st; }
            for &q in b_lo { self.mark[q as usize] = st; }
            self.mark[b_hi as usize] = st;
            let mut ds = self.y.iter().copied().filter(|&q| self.mark[q as usize] != st);
            let d1 = ds.next().expect("ddt1_lsb1_b d1");
            let d2 = ds.next().expect("ddt1_lsb1_b d2");
            let dt = if ctl_sub.len() == 4 { ds.next().expect("ddt1_lsb1_b d3") } else { d2 };
            let toggle_m = |g: &mut W| {
                if ctl_sub.len() == 3 {
                    let (e0, e1, hq) = (ctl_sub[0], ctl_sub[1], ctl_sub[2]);
                    g.raw(d1, hq, d2);
                    g.raw(e0, e1, d1);
                    g.raw(d1, hq, d2);
                } else {
                    let (e0, e1, e2, hq) = (ctl_sub[0], ctl_sub[1], ctl_sub[2], ctl_sub[3]);
                    g.raw(d2, hq, dt);
                    g.raw(d1, e2, d2);
                    g.raw(e0, e1, d1);
                    g.raw(d1, e2, d2);
                    g.raw(d2, hq, dt);
                }
            };
            self.op(&[dt, b_lo[k], a_lo_hi[k - 1]], b_hi);
            for i in 1..n { self.raw(dt, a_lo_hi[i - 1], b_lo[i]); }
            for i in 1..n { self.raw(dt, -1, b_lo[i]); }
            toggle_m(self);
            self.op(&[dt, b_lo[k], a_lo_hi[k - 1]], b_hi);
            self.raw(dt, a_lo_hi[k - 1], b_lo[k]);
            for i in (1..=n - 2).rev() {
                self.raw(b_lo[i], a_lo_hi[i - 1], a_lo_hi[i]);
                self.raw(dt, a_lo_hi[i - 1], b_lo[i]);
            }
            self.raw(b_lo[0], -1, a_lo_hi[0]);
            self.raw(dt, -1, b_lo[0]);
            for i in 1..n - 1 { self.raw(a_lo_hi[i - 1], -1, a_lo_hi[i]); }
            self.x(a_lo_hi[k - 1]);
            self.raw(dt, a_lo_hi[k - 1], b_hi);
            self.x(a_lo_hi[k - 1]);
            toggle_m(self);
            self.x(a_lo_hi[k - 1]);
            self.raw(dt, a_lo_hi[k - 1], b_hi);
            self.x(a_lo_hi[k - 1]);
            for i in 0..n { self.raw(dt, -1, b_lo[i]); }
        } else if self.alt_dirty && ctl_sub.len() == 3 {
            self.stamp += 1;
            let st = self.stamp;
            for &q in &ctl_sub { self.mark[q as usize] = st; }
            for &q in a_lo_hi { self.mark[q as usize] = st; }
            for &q in b_lo { self.mark[q as usize] = st; }
            self.mark[b_hi as usize] = st;
            let mut ds = self.y.iter().copied().filter(|&q| self.mark[q as usize] != st);
            let d1 = ds.next().expect("ddt1_lsb1 d1");
            let d2 = ds.next().expect("ddt1_lsb1 d2");
            let (e0, e1, hq) = (ctl_sub[0], ctl_sub[1], ctl_sub[2]);
            self.op(&cat(&ctl_sub, &[b_lo[k], a_lo_hi[k - 1]]), b_hi);
            let mut d2f = false;
            let mut xor3 = |g: &mut W, abit: i32, tgt: i32| {
                g.raw(d2, abit, tgt);
                g.raw(d1, hq, d2);
                g.raw(e0, e1, d1);
                g.raw(d1, hq, d2);
                d2f = !d2f;
                g.raw(d2, abit, tgt);
            };
            xor3(self, a_lo_hi[k - 1], b_lo[k]);
            for i in (1..=n - 2).rev() {
                self.raw(b_lo[i], a_lo_hi[i - 1], a_lo_hi[i]);
                xor3(self, a_lo_hi[i - 1], b_lo[i]);
            }
            self.raw(b_lo[0], -1, a_lo_hi[0]);
            for i in 1..n - 1 { self.raw(a_lo_hi[i - 1], -1, a_lo_hi[i]); }
            if self.batched_ddt1 >= 1 {
                self.x(a_lo_hi[k - 1]);
                xor3(self, a_lo_hi[k - 1], b_hi);
                self.x(a_lo_hi[k - 1]);
                if d2f {
                    self.raw(d1, hq, d2);
                    self.raw(e0, e1, d1);
                    self.raw(d1, hq, d2);
                }
                self.op(&ctl_sub, b_lo[0]);
            } else {
                xor3(self, a_lo_hi[k - 1], b_hi);
                if d2f {
                    self.raw(d1, hq, d2);
                    self.raw(e0, e1, d1);
                    self.raw(d1, hq, d2);
                }
                self.op(&ctl_sub, b_lo[0]);
                self.op(&ctl_sub, b_hi);
            }
        } else if self.alt_dirty && ctl_sub.len() == 4 {
            self.stamp += 1;
            let st = self.stamp;
            for &q in &ctl_sub { self.mark[q as usize] = st; }
            for &q in a_lo_hi { self.mark[q as usize] = st; }
            for &q in b_lo { self.mark[q as usize] = st; }
            self.mark[b_hi as usize] = st;
            let mut ds = self.y.iter().copied().filter(|&q| self.mark[q as usize] != st);
            let d1 = ds.next().expect("ddt1_lsb1 d1");
            let d2 = ds.next().expect("ddt1_lsb1 d2");
            let d3 = ds.next().expect("ddt1_lsb1 d3");
            let (e0, e1, e2, hq) = (ctl_sub[0], ctl_sub[1], ctl_sub[2], ctl_sub[3]);
            self.op(&cat(&ctl_sub, &[b_lo[k], a_lo_hi[k - 1]]), b_hi);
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
            xor4(self, a_lo_hi[k - 1], b_lo[k]);
            for i in (1..=n - 2).rev() {
                self.raw(b_lo[i], a_lo_hi[i - 1], a_lo_hi[i]);
                xor4(self, a_lo_hi[i - 1], b_lo[i]);
            }
            self.raw(b_lo[0], -1, a_lo_hi[0]);
            for i in 1..n - 1 { self.raw(a_lo_hi[i - 1], -1, a_lo_hi[i]); }
            xor4(self, a_lo_hi[k - 1], b_hi);
            if d3f {
                self.raw(d2, hq, d3);
                self.raw(d1, e2, d2);
                self.raw(e0, e1, d1);
                self.raw(d1, e2, d2);
                self.raw(d2, hq, d3);
            }
            self.op(&ctl_sub, b_lo[0]);
            self.op(&ctl_sub, b_hi);
        } else {
            let sub = &ctl_sub[..];
            self.op(&cat(sub, &[b_lo[k], a_lo_hi[k - 1]]), b_hi);
            self.op(&cat1(sub, a_lo_hi[k - 1]), b_lo[k]);
            for i in (1..=n - 2).rev() {
                self.raw(b_lo[i], a_lo_hi[i - 1], a_lo_hi[i]);
                self.op(&cat1(sub, a_lo_hi[i - 1]), b_lo[i]);
            }
            self.raw(b_lo[0], -1, a_lo_hi[0]);
            self.op(sub, b_lo[0]);
            for i in 1..n - 1 { self.raw(a_lo_hi[i - 1], -1, a_lo_hi[i]); }
            self.op(&cat1(sub, a_lo_hi[k - 1]), b_hi);
            self.op(sub, b_hi);
        }
        for i in 1..n { self.raw(a_lo_hi[i - 1], -1, b_lo[i]); }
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
            g.rot(&if g.layout.is_some() { vec![tg] } else { cat1(c,tg) }, &r_sub[base_r..m1], sh as i64);
        }
    } else {
        for &(b, sh) in steps.iter().rev() {
            let tg = r_sub[1 + b];
            g.rot(&if g.layout.is_some() { vec![tg] } else { cat1(c,tg) }, &r_sub[base_r..m1], -(sh as i64));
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
        layout: None,
        cache: 0, spare: false,
        alt_dirty: true,
        min_ops: opts.min_ops_prims,
        batched_ddt1: 0,
        mbu: false,
        back_dir: false,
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

// =========================================================================
// 2n + 1 ZERO-CLEAN-FIRE SECTORED GRADED-RELAY EUCLIDEAN INVERTER
// =========================================================================
// Width:
//   - sign == None: l[0..n] (n) + r[0..=n] (n+1) = EXACT 2n + 1 wires (257w at n = 128)
//   - sign == Some: + sign (1)                   = EXACT 2n + 2 wires (258w at n = 128)
// Zero external clean fire, zero Hmr, 100% unitary, exact adjoint (back = true),
// supports both all_gcd = false and all_gcd = true (including s = 0 and w = 1).
//
// Core invariant:
//   - At level k = 0: r[n] === 1 on unfinished states and l[n-1] === 1 on finished states.
//   - At levels k >= 1: gcd(u, v) === 1 everywhere => (u[0], v[0]) = (l[n-1], r[n]) != (0, 0).
//   Therefore (l[n-1] == 0 && r[n] == 0) is globally empty across every level k and both all_gcd modes!
//   - For all main sectors base_r >= 2 (with base_r >= kind + 2): c0 = r[m1] holds u[0] and
//     sp = r_sub[m1-1] (rotated to r_sub[base_r-1]) holds v[0], running all 3 parity classes in
//     ONE single pass controlled on c = [!l[n-1], !r[n]].
//   - For the two tiny sectors base_r = 0 (hi = 0) and base_r = 1 (hi = 1): split into Group A
//     ((u0,v0)=(1,0) -> output (0,1)) and Group B (v0=1, u0 in c0 -> output (1, v_new[0])).
//   - For the tiny q = 1 pre-step (0 < k < n - 1): 3-cycle on parity classes (1,0)->(0,1)->(1,1)->(1,0).

pub struct Relay2n1Cfg {
    pub n: usize,
    pub l: V,                // len n: l[0..n]
    pub r: V,                // len n + 1: r[0..=n]
    pub loan: V,             // dirty-borrowed wires (>= n + 4)
    pub sign: Option<i32>,   // Some(q) => exact step-parity (+ prelude if !no_prelude), 2n + 2 wires
    pub back: bool,          // false = forward, true = exact unitary adjoint
    pub all_gcd: bool,       // true => handles ALL g = gcd(w, s) >= 1 and s = 0
    pub no_prelude: bool,    // true => skips s > w/2 prelude & r[n]=1 init (assumes s <= w/2, r[n]=1)
}

#[derive(Clone, Copy)]
struct Relay2n1Opts {
    min_ops_prims: bool,
    hoist_x: bool,
    batched_ddt1: u8,
}

impl Relay2n1Opts {
    const PROD: Self = Self {
        min_ops_prims: true,
        hoist_x: true,
        batched_ddt1: 2,
    };
}

fn build_sectors_2n1(m1: usize) -> Vec<(usize, usize, usize)> {
    let sectors: Vec<(usize, usize, usize)> = match m1 {
        0 => Vec::new(),
        1 => vec![(0, 1, 0)],
        2 => vec![(0, 1, 0), (1, 1, 0)],
        3 => vec![(0, 1, 0), (1, 1, 0), (2, 1, 0)],
        4 => vec![(0, 1, 0), (1, 1, 0), (2, 1, 0), (3, 1, 0)],
        5 => vec![(0, 1, 0), (1, 1, 0), (2, 1, 0), (3, 2, 1)],
        6..=13 => {
            let wl = m1 - 5;
            vec![
                (0, 1, 0),
                (1, 1, 0),
                (2, 1, 0),
                (3, 2, 1),
                (5, wl, width_to_kind(wl)),
            ]
        }
        14..=72 => {
            let b_last = if m1 <= 21 { 6 } else if m1 <= 38 { 7 } else { 8 };
            let w4 = b_last - 4;
            let wl = m1 - b_last;
            vec![
                (0, 1, 0),
                (1, 1, 0),
                (2, 1, 0),
                (3, 1, 0),
                (4, w4, width_to_kind(w4)),
                (b_last, wl, width_to_kind(wl)),
            ]
        }
        73..=136 => {
            let wl = m1 - 9;
            vec![
                (0, 1, 0),
                (1, 1, 0),
                (2, 1, 0),
                (3, 2, 1),
                (5, 4, 2),
                (9, wl, width_to_kind(wl)),
            ]
        }
        _ => {
            let mut v = vec![(0, 1, 0), (1, 1, 0), (2, 1, 0), (3, 2, 1), (5, 4, 2)];
            let mut br = 9usize;
            while br < m1 {
                let max_w = 1usize << (br - 2).min(20);
                let w_s = max_w.min(m1 - br);
                v.push((br, w_s, width_to_kind(w_s)));
                br += w_s;
            }
            v
        }
    };
    debug_assert_eq!(sectors.iter().map(|&(_, w, _)| w).sum::<usize>(), m1);
    for &(br, _w, ks) in &sectors {
        debug_assert!(br <= 1 || ks + 2 <= br, "2n1 sector spare overflow br={} ks={}", br, ks);
    }
    sectors
}

// Two dirty scans. The node difference just after the word is its
// nonzero indicator. Extend through the high zeros, then XOR a bypass
// around the low zeros. The last node now differs exactly on exit.
// The tap may temporarily borrow the chain but must return it intact.
fn exit_scan(g:&mut W,word:&[i32],band:&[i32],width:usize,d:i32,tap:&dyn Fn(&mut W,i32,i32)) {
    let wires=cat(word,&cat(&band[width..],&band[..width]));
    let n=wires.len();
    let mid=n-width;
    assert!(word.len()>=2 && width>=1);
    let mut loan=g.y[..n-2].to_vec();
    loan.push(d);
    g.xs(&wires);
    for root in [false,true] {
        let prep=|g:&mut W| {
            if root {g.raw(wires[0],wires[1],loan[0]);}
            for i in 2..n {
                if root && i==word.len() {g.x(loan[i-2]);}
                g.raw(loan[i-2],wires[i],loan[i-1]);
            }
            g.raw(loan[mid-2],-1,d);
        };
        prep(g);
        tap(g,d,d);
        g.reverse(prep);
    }
    g.xs(&wires);
}

// A pair exchange for zero vs nonzero. The supplied closure reads
// predicates disjoint from the two pairs. Conjugate once per sector.
fn cf_zero_by_2n1<F: FnOnce(&mut W,&dyn Fn(&mut W,i32,i32))>(
    g: &mut W, p: i32, q: i32, x: i32, y: i32, pred: F,
) {
    // X,Y = difference. The shears take this direction to (X|Y,0).
    g.raw(p,-1,x); g.raw(q,-1,y);
    g.x(x); g.raw(x,q,p); g.x(x);
    g.raw(y,p,q); g.xs(&[q,x,y]);
    // Entry and exit predicates are disjoint from x, y and q.
    // Share the line test across all corners of the Gray cycle.
    if g.cache>0 {
        let flag=900-g.cache as i32;
        g.cache-=1;
        let mark=|g:&mut W| {
            g.raw(q,-1,flag);
            g.op(&[q,x,y],flag);
        };
        g.mark_restore(flag, mark);
        pred(g,&|g,u,v|if u==v {g.raw(u,flag,p);}else{g.op(&[u,v,flag],p);});
        g.mark_restore(flag, |g| g.reverse(mark));
        g.cache+=1;
    } else {
        // Flip p only on the line through zero with nonzero difference.
        pred(g, &|g,u,v| {
            let a = g.y[0];
            let b = g.y[1];
            let c = g.y[2];
            let read = |g: &mut W| {
                g.raw(b,-1,p);
                g.raw(b,x,c);
                g.raw(c,y,p);
                g.raw(b,x,c);
            };
            let toggle = |g: &mut W| {
                if u==v {g.raw(u,q,b);return;}
                g.raw(a,q,b);
                g.raw(u,v,a);
                g.raw(a,q,b);
            };
            read(g);
            toggle(g);
            read(g);
            toggle(g);
        });
    }
    g.xs(&[q,x,y]); g.raw(y,p,q);
    g.x(x); g.raw(x,q,p); g.x(x);
    g.raw(p,-1,x); g.raw(q,-1,y);
}

// Entry has the same marked line. The upper R bits in the
// zero test need not take part in the low comparator. For the
// last band the low comparison and the nonzero test read the
// same word, so store the comparison outside it before the tap.
fn entry_words(g:&mut W,p:i32,q:i32,flag:i32,a:&[i32],r:&[i32],width:usize) {
    let (low,top)=r.split_at(width);
    let (u,v)=(top[0],top[1]);
    let prior=g.cache;
    // Keep prior cache (when count==2, flag==898 and 899 is still clean |0>!).
    if prior > 0 && flag == 899 { g.cache = 0; }
    let open=|g:&mut W| {
        g.x(q);g.x(u);g.x(v);g.raw(u,v,q);g.x(v);g.x(u);
        g.x(top[2]);g.x(top[3]);
        g.raw(top[2],top[3],u);
        g.raw(q,u,v);
        g.raw(top[2],top[3],u);
        g.x(top[3]);g.x(top[2]);
        // [A>R] = 1 XOR ([high A=0] AND [low A<=low R]).
        g.lt(&[],&a[..width],low,u);
        g.x(u);
        g.xs(&a[width..]);
        g.xs(&top[4..]);
        g.xs(low);
    };
    open(g);
    let guard=cat(&[flag,q,v],&top[4..]);
    // top[3] receives the strict comparison on the selected branch.
    g.op(&cat1(&a[width..],u),top[3]);
    g.x(top[3]);
    let watch=cat1(&guard,top[3]);
    g.op(&watch,p);
    g.guarded_root(low,p,top[2],&watch);
    g.x(top[3]);
    g.op(&cat1(&a[width..],u),top[3]);
    g.reverse(open);
    g.cache=prior;
}

// Within the marked line q is one. Cache the first two high
// zero tests in !q, then use their inputs as conditional zeros.
fn exit_words(g:&mut W,p:i32,q:i32,flag:i32,band:&[i32],width:usize,word:&[i32]) {
    let (low,top)=band.split_at(width);
    let (u,v)=(top[0],top[1]);
    let prior=g.cache;
    if prior > 0 && flag == 899 { g.cache = 0; }
    let open=|g:&mut W| {
        g.x(q);g.x(u);g.x(v);g.raw(u,v,q);g.x(v);g.x(u);
        g.xs(low);
        g.rooted(low,u,v);
        g.x(u);
        g.xs(&top[2..]);
        g.xs(word);
    };
    open(g);
    let guard=cat(&[flag,q,u],&top[2..]);
    g.op(&guard,p);
    g.guarded_root(word,p,v,&guard);
    g.reverse(open);
    g.cache=prior;
}

// Controlled on `ctl`: exact 2-cycle involution on (p0, p1, c0):
//   (0,1,0) <-> (0,0,0), (1,1,0) <-> (0,0,1), all other 4 states fixed.
fn cf_grpb_entry_2n1(g: &mut W, ctl: &[i32], p0: i32, p1: i32, c0: i32) {
    // Invariant s = p0 XOR c0. The two selected lines satisfy p0 = s AND p1.
    g.raw(p0,-1,c0);
    g.raw(c0,p1,p0);
    g.x(p0);
    g.op(&cat1(ctl,p0),p1);
    g.x(p0);
    g.raw(c0,p1,p0);
    g.raw(p0,-1,c0);
}

// Controlled on `ctl`: exact 2-cycle involution on (p0, p1, y):
//   (0,0,1) <-> (1,1,1), (0,0,0) <-> (1,0,1), all other 4 states fixed.
fn cf_grpb_exit_2n1(g: &mut W, ctl: &[i32], p0: i32, p1: i32, y: i32) {
    // Invariant s = p0 XOR p1 XOR y. The selected lines satisfy p1 = s AND p0.
    g.raw(p0,-1,y);
    g.raw(p1,-1,y);
    g.raw(y,p0,p1);
    g.x(p1);
    g.op(&cat1(ctl,p1),p0);
    g.x(p1);
    g.raw(y,p0,p1);
    g.raw(p1,-1,y);
    g.raw(p0,-1,y);
}

// Toggles z ^= (AND(ctl) && [a > r_full]) assuming r_full[m-1]==0 and r_full[m-2]==0.
// Reads ONLY a[0..m] and r_sub[0..m-2] (disjoint from r_full[m-1] and r_full[m-2]).
fn a_entry_gt_top2_2n1(g: &mut W, ctl: &[i32], a: &[i32], r_sub: &[i32], z: i32) {
    let m = a.len();
    g.op(ctl, z);
    g.xs(&[a[m - 1], a[m - 2]]);
    let c2 = cat(ctl, &[a[m - 1], a[m - 2]]);
    g.op(&c2, z);
    if m >= 3 {
        g.lt(&c2, &a[..m - 2], &r_sub[..m - 2], z);
    }
    g.xs(&[a[m - 1], a[m - 2]]);
}

// Toggles z ^= (AND(ctl) && [a > r_full]) assuming r_full[m-1]==0 and r_full[m-2]==1 (base_r == 0).
// Disjoint from r_full[m-1] and r_full[m-2]!
fn a_entry_gt_b0_2n1(g: &mut W, ctl: &[i32], a: &[i32], r_sub: &[i32], z: i32) {
    let m = a.len();
    g.op(&cat1(ctl, a[m - 1]), z);
    if m >= 3 {
        g.x(a[m - 1]);
        g.lt(&cat(ctl, &[a[m - 1], a[m - 2]]), &a[..m - 2], &r_sub[..m - 2], z);
        g.x(a[m - 1]);
    }
}

// Toggles z ^= (AND(ctl) && [a > r_full]) assuming r_full[m-1]==0, r_full[m-2]==0, r_full[m-3]==1 (base_r == 1).
// Disjoint from r_full[m-1], r_full[m-2], and r_full[m-3]!
fn a_entry_gt_b1_2n1(g: &mut W, ctl: &[i32], a: &[i32], r_sub: &[i32], z: i32) {
    let m = a.len();
    g.op(ctl, z);
    g.xs(&[a[m - 1], a[m - 2]]);
    g.op(&cat(ctl, &[a[m - 1], a[m - 2]]), z);
    if m >= 4 {
        g.lt(&cat(ctl, &[a[m - 1], a[m - 2], a[m - 3]]), &a[..m - 3], &r_sub[..m - 3], z);
    }
    g.xs(&[a[m - 1], a[m - 2]]);
}

fn p_exit_b0_2n1(g: &mut W, l_k: &[i32], r_k: &[i32], m1: usize, z: i32, guard: &[i32]) {
    let ctl = cat(guard, &[l_k[m1], l_k[m1 - 1], r_k[m1]]);
    g.op(&ctl, z);
}

// Compile a signed permutation (source label at each destination).
// Only the planner owns this state. No circuit storage is allocated.
struct RelayRoute {
    src: V,
    flip: Vec<bool>,
}
impl RelayRoute {
    fn new(n: usize) -> Self {
        Self { src: (0..=2*n as i32).collect(), flip: vec![false; 2*n+1] }
    }
    fn at(&self, q: i32) -> i32 { self.src[q as usize] }
    fn x(&mut self, q: i32) { self.flip[q as usize] ^= true; }
    fn rotate(&mut self, wires: &[i32]) {
        for &q in &wires[1..] {
            self.src.swap(wires[0] as usize, q as usize);
            self.flip.swap(wires[0] as usize, q as usize);
        }
    }
    // None selects C = c0 & c1. Some(t) selects t & !C, for the
    // compensation when a tag-only shift ran outside its sector.
    fn emit(&self, g: &mut W, c: &[i32; 2], tag: Option<i32>) {
        let mut seen = vec![false; self.src.len()];
        let mut layers = [Vec::new(), Vec::new()];
        for start in 0..seen.len() {
            if seen[start] { continue; }
            let mut cycle = Vec::new();
            let mut j = start;
            while !seen[j] {
                seen[j] = true;
                cycle.push(j as i32);
                j = self.src[j] as usize;
            }
            assert_eq!(j, start);
            let len = cycle.len();
            for (s, layer) in layers.iter_mut().enumerate() {
                for i in 0..len {
                    let j = (len - s - i) % len;
                    if i < j { layer.push((cycle[i], cycle[j])); }
                }
            }
        }
        let d = if g.cache > 0 { 899 } else { g.y[0] }; // disjoint from every virtual l/r wire
        let toggle = |g: &mut W| {
            if let Some(t) = tag {
                g.raw(t, -1, d);
                if c[0]==c[1]{g.raw(c[0],t,d);}else{g.op(&[c[0], c[1], t], d);}
            } else { g.op(c, d); }
        };
        if g.cache > 0 {
            let hi_roi = tag.is_some();
            if hi_roi { g.mark_restore(d, toggle); } else { toggle(g); }
            for layer in &layers {
                for &(u, v) in layer { g.swap(&[d], u, v); }
            }
            for (q, &x) in self.flip.iter().enumerate() {
                if x { g.raw(d, -1, q as i32); }
            }
            if hi_roi { g.mark_restore(d, toggle); } else { toggle(g); }
            return;
        }
        for (s, layer) in layers.iter().enumerate() {
            let signs = s == 1 && self.flip.iter().any(|&x| x);
            if layer.is_empty() && !signs { continue; }
            for &(u,v) in layer { g.raw(u, -1, v); }
            for _ in 0..2 {
                for &(u,v) in layer { g.raw(d, v, u); }
                toggle(g);
            }
            for &(u,v) in layer { g.raw(u, -1, v); }
            if signs {
                for _ in 0..2 {
                    for (q,&x) in self.flip.iter().enumerate() {
                        if x { g.raw(d, -1, q as i32); }
                    }
                    toggle(g);
                }
            }
        }
    }
}

// Planner-only. A sector holds the same two controls until exit.
// Accumulate the active branch's fixed permutations on wire labels.
// Unconditional X masks straddling a label change need an off-sector
// correction on exactly the symmetric difference of their supports.
impl W {
    fn route_perm(&mut self, c: &[i32;2], p: &RelayRoute, mask: &[i32]) {
        if self.layout.is_none() { p.emit(self, c, None); return; }
        debug_assert!(!p.flip.iter().any(|x| *x));
        let mut change = vec![false; p.src.len()];
        for &q in mask {
            change[q as usize] ^= true;
            change[p.at(q) as usize] ^= true;
        }
        for (q,&flip) in change.iter().enumerate() {
            if flip { self.x(q as i32); self.op(if c[0]==c[1]{&c[..1]}else{c},q as i32); }
        }
        let r=self.layout.as_mut().unwrap();
        r.src=p.src.iter().map(|&q| r.at(q)).collect();
    }
    fn route_shift(&mut self, c: &[i32;2], a: &[i32], s: i64) {
        if let Some(r) = self.layout.as_mut() {
            let n=a.len();
            if n>1 {
                let shift=s.rem_euclid(n as i64) as usize;
                let w:V=a.iter().map(|&q| r.at(q)).collect();
                for i in 0..n { r.src[a[(i+shift)%n] as usize]=w[i]; }
            }
        } else { self.rot(c,a,s); }
    }
    fn route_swaps(&mut self,c: &[i32;2], pairs: &[(i32,i32)]) {
        if let Some(r) = self.layout.as_mut() {
            for &(a,b) in pairs {r.src.swap(a as usize,b as usize);}
        } else {self.swap_pairs_refl_2(c,pairs);}
    }
}

// Equality queries through a dirty carry chain. Prefix controls are
// c0, c1 and tag bits from high to low. Between queries restore only
// the suffix whose polarity will change. The last bit is a direct tap.
// A normalized displacement t>=2 leaves the first two retired
// columns zero. The second one can hold the high equality. For
// displacement 0 or 1 and the exceptional code last it can be
// arbitrary, so require one linear test that excludes those codes.

// Decode a page into retired divisor columns. A linear key excludes
// every short displacement and the aliased endpoint before any leaf
// can affect an active digit. The XOR of all leaves is the original
// root even for dirty columns, allowing one idle correction per page.
fn retired_tree(g:&mut W,c:&[i32],r:&[i32],bits:usize,idx:usize,last:usize,
                slots:&[i32],mirror:bool) {
    let rev=idx>=last;
    let j=if rev {2*last-1-idx}else{idx};
    let depth=if j<16 || j/8==last/8 {2}else{3};
    let size=1<<depth;
    let start=j/size*size;
    let page=start/(2*size);
    let top=last/(2*size);
    if page==0 || page==top || start+size>last {
        page_query(g,c,r,bits,idx,last,slots[0],mirror);
        return;
    }
    let diff=page & !top;
    let i=depth+1+if diff==0 {page}else{diff}.trailing_zeros() as usize;
    let key=r[i];
    let extra=if diff==0 {Some(r[depth+1+(top & !page).trailing_zeros() as usize])}else{None};
    let basis=|g:&mut W| {if let Some(v)=extra {g.raw(v,-1,key);}};
    let root=|g:&mut W| {
        let mut high=V::new();
        let mut neg=V::new();
        for b in depth..bits {
            if b==i {continue;}
            high.push(r[b]);
            if (j>>b)&1==0 {neg.push(r[b]);}
        }
        g.xs(&neg);g.op(&high,slots[0]);g.xs(&neg);
    };
    let tree=|g:&mut W| {
        for b in 0..depth {
            let gap=1<<b;
            for a in 0..gap {
                g.raw(r[b],slots[a],slots[a+gap]);
                g.raw(slots[a+gap],-1,slots[a]);
            }
        }
    };
    if j-start==if rev {size-1}else{0} {root(g);tree(g);}
    basis(g);
    let tag=r[bits];
    let leaf=slots[j-start];
    if mirror {g.raw(key,leaf,tag);} else {g.op(&cat(c,&[key,leaf]),tag);}
    basis(g);
    if j-start==if rev {0}else{size-1} {
        g.reverse(tree);
        if mirror {
            basis(g);
            g.raw(key,slots[0],tag);
            g.op(&cat(c,&[key,slots[0]]),tag);
            basis(g);
        }
        root(g);
    }
}

fn retired_tag(g:&mut W,c:&[i32],r:&[i32],bits:usize,idx:usize,last:usize,slot:i32) {
    page_query(g,c,r,bits,idx,last,slot,false)
}

fn page_query(g:&mut W,c:&[i32],r:&[i32],bits:usize,idx:usize,last:usize,slot:i32,mirror:bool) {
    let rev=idx>=last;
    let j=if rev {2*last-1-idx}else{idx};
    let top=last>>2;
    let page=j>>2;
    if bits<5 || page==0 || page==top {
        let neg:V=(0..bits).filter(|&i|j>>i&1==0).map(|i|r[i]).collect(); g.xs(&neg);g.op(&cat(c,&r[..bits]),r[bits]);g.xs(&neg);
        return;
    }
    // Test a coordinate on which page is one and top is zero.
    // If page is a subset of top, use a difference coordinate.
    let bit=if page & !top!=0 {page & !top}else{page};
    let i=bit.trailing_zeros() as usize+2;
    let extra=if (last>>i)&1!=0 {Some(r[(top & !page).trailing_zeros() as usize+2])}else{None};
    let key=r[i];
    let update=|g:&mut W| {
        let neg:V=(2..bits).filter(|&b|b!=i && (j>>b)&1==0).map(|b|r[b]).collect();
        let word:V=(2..bits).filter(|&b|b!=i).map(|b|r[b]).collect();
        g.xs(&neg);g.op(&word,slot);g.xs(&neg);
    };
    if j%4==if rev {3}else{0} {update(g);}
    if let Some(q)=extra {g.raw(q,-1,key);}
    for b in 0..2 {if (j>>b)&1==0 {g.x(r[b]);}}
    if mirror {
        mirror_read(g,c,&[key,slot],&r[..2],if rev {j^3}else{j},r[bits]);
    } else {
        g.op(&cat(c,&[key,slot,r[0],r[1]]),r[bits]);
    }
    for b in 0..2 {if (j>>b)&1==0 {g.x(r[b]);}}
    if let Some(q)=extra {g.raw(q,-1,key);}

    // Close the page before changing the difference basis.
    if j%4==if rev {0}else{3} {update(g);}
}

// A mirror has no tag-dependent swaps in the division sweep.
// At a complete group, the XOR of its low minterms is one.
// Keep all digit guards but defer the idle correction to the boundary.
fn mirror_read(g:&mut W,c:&[i32],upper:&[i32],lo:&[i32],j:usize,tag:i32) {
    let test=cat(upper,lo);
    g.op(&test,tag);
    if (j+1)%(1<<lo.len())==0 {
        g.op(upper,tag);
        g.op(&cat(c,upper),tag);
    }
}

fn scan_tag(g: &mut W,c:&[i32;2],r:&[i32],bits:usize,idx:usize,last:usize) {
    let dr=g.y[..bits].to_vec();
    let hi=if idx<last {idx} else {2*last-1-idx};
    if g.cache>0 {
        // A leased zero replaces the two dirty polarity ladders.
        let neg:V=(0..bits).filter(|&i|hi>>i&1==0).map(|i|r[i]).collect();
        g.xs(&neg);
        g.op(&cat(c,&r[..bits]),r[bits]);
        g.xs(&neg);
        return;
    }
    let step=|g:&mut W,i:usize| {
        let q=r[bits-i];
        if hi & (1<<(bits-i))==0 {g.x(q);}
        g.raw(q,dr[i-1],dr[i]);
        if hi & (1<<(bits-i))==0 {g.x(q);}
    };
    let suffix=|x:usize| (usize::BITS - (x^(x+1)).leading_zeros() - 1) as usize;
    let changes=if idx==0 { bits-1 } else if idx==last {0} else { suffix(if idx<last {hi-1} else {hi}) };
    // At the highest changed bit, opposite polarities sum to
    // the prefix itself. Only rebuild the levels below it.
    let change = bits-changes;
    if idx != 0 && changes != 0 { g.raw(dr[change-1],-1,dr[change]); }
    for i in change + usize::from(idx!=0)..bits { step(g,i); }
    let tap=|g:&mut W| {
        if hi&1==0 {g.x(r[0]);}
        g.raw(r[0],dr[bits-1],r[bits]);
        if hi&1==0 {g.x(r[0]);}
    };
    tap(g);
    for i in (1..bits).rev() { step(g,i); }
    g.raw(c[0],c[1],dr[0]);
    for i in 1..bits { step(g,i); }
    tap(g);
    let end=idx==2*last-1;
    let changes=if end {bits-1} else if idx+1==last {0} else {suffix(if idx<last-1 {hi} else {hi-1})};
    for i in (bits-changes+usize::from(!end)..bits).rev() {step(g,i);}

}

// A dirty chain can expose two values whose XOR is the predicate.
// Each read may borrow the chain as long as it restores every loan.
// The read may not change the queried word or the borrowed target.
fn band_read_2n1<F: FnMut(&mut W)>(
    g: &mut W, band: &[i32], width: usize, d: i32, mut read: F,
) {
    let n=band.len();
    assert!(width>0 && width<=n);
    if n<5 || width==1 {
        for _ in 0..2 { read(g); match_band_2n2(g,&[],band,width,d); }
        return;
    }
    // Product over the leading high bits XOR product over the whole band.
    // Empty leading word contributes the constant 1.
    let hi=n-width;
    let wires=cat(&band[width..],&band[..width]);
    let loan=g.y[..n-2].to_vec();
    for root in [false,true] {
        let build=|g:&mut W| {
            if root {
                match hi {
                    0 => g.x(d),
                    1 => { g.x(d); g.raw(wires[0],-1,d); }
                    _ => {}
                }
                g.xs(&wires[..2]);
                g.raw(wires[0],wires[1],loan[0]);
                g.xs(&wires[..2]);
            }
            if hi==2 { g.raw(loan[0],-1,d); }
            for i in 2..n {
                let z=if i+1==n { d } else { loan[i-1] };
                g.raw(loan[i-2],-1,z);
                g.raw(loan[i-2],wires[i],z);
                if i+1==hi { g.raw(z,-1,d); }
            }
        };
        build(g);
        read(g);
        g.reverse(build);
    }
}

fn select_read_2n1(g:&mut W,a:&[i32],r:&[i32],z:i32,guard:&[i32],all_gcd:bool) {
    let d=g.y.pop().expect("select loan");
    let ctl=cat(&[d],guard);
    let word=if all_gcd {r} else {&a[1..]};
    band_read_2n1(g,word,word.len(),d,|g| g.lt(&ctl,a,r,z));
    g.y.push(d);
}

// Two versions of a borrowed target whose XOR is [a>b].
// Between visits neither the operands nor d may be changed.
// Leave a carry chain in place while reading its high carry.
// At index zero neither input parity changes in the sum basis.
fn carry_front(g:&mut W,a:&[i32],b:&[i32],t:i32,gate:&[i32]) {
    let k=a.len()-1;
    assert!(k>=1 && a.len()==b.len());
    for i in 1..=k {g.raw(a[i],-1,b[i]);}
    g.op(&cat1(gate,a[k]),t);
    for i in (1..k).rev() {g.raw(a[i],-1,a[i+1]);}
    for i in 0..k {g.raw(b[i],a[i],a[i+1]);}
    g.op(&cat(gate,&[b[k],a[k]]),t);
}

// Compare 2R with A on the high limb. Keep the two disjoint
// carry chains open through their four product reads. In the
// uncached walk subtract the A>=R threshold at both end points.
fn quotient_corner(g:&mut W,a:&[i32],r:&[i32],u:&[i32],v:&[i32],
                   d:i32,e:i32,full:bool,read:impl Fn(&mut W)) {
    let twice=|g:&mut W| {
        let c=r[r.len()-1];
        g.raw(c,-1,d);
        g.x(c);
        g.xs(&a[1..]);
        carry_front(g,&r[..r.len()-1],&a[1..],d,&[c]);
    };
    let once=|g:&mut W| {
        if full {g.xs(a);carry_front(g,r,a,d,&[]);}
    };
    let coeff=|g:&mut W| {g.x(e);carry_front(g,v,u,e,&[]);};
    if full && u.len()+2<a.len() {
        // For long remainders keep each threshold open through
        // both visits and pay one extra, shorter coefficient chain.
        once(g);read(g);coeff(g);read(g);g.reverse(once);
        twice(g);read(g);g.reverse(coeff);read(g);g.reverse(twice);
        return;
    }
    once(g);read(g);g.reverse(once);
    twice(g);read(g);coeff(g);read(g);g.reverse(twice);
    once(g);read(g);g.reverse(once);
    g.reverse(coeff);
}

fn compare_read_2n1<F: FnMut(&mut W)>(g: &mut W, a: &[i32], b: &[i32], d: i32, mut visit: F) {
    let k = a.len()-1;
    assert!(k > 0 && a.len() == b.len());
    let prepare = |g: &mut W| {
        g.xs(b);
        for i in 1..=k { g.raw(a[i],-1,b[i]); }
        g.raw(a[k],-1,d);
        for i in (1..k).rev() { g.raw(a[i],-1,a[i+1]); }
        for i in 0..k { g.raw(b[i],a[i],a[i+1]); }
        g.raw(b[k],a[k],d);
    };
    visit(g);
    prepare(g);
    visit(g);
    g.reverse(prepare);
}

// Two identical comparisons separated by reads of the high band.
// A borrowed carry changes from D to D xor [a_low > r_low].
// A carry into a + !r affects the result iff the high words
// agree. Cancel D on exactly this condition. Keep the low
// comparison in its forward basis until the second visit.
fn entry_pair_2n1<F: FnOnce(&mut W, &mut dyn FnMut(&mut W))>(
    g: &mut W, a: &[i32], r: &[i32], lo: usize, d: i32, run: F,
) {
    let k = a.len()-3;
    if lo < 4*(k+1-lo)+8 {
        run(g,&mut |g| a_entry_gt_top2_2n1(g,&[],a,r,d));
        return;
    }
    let e = g.y.pop().expect("entry carry");
    let seed = |g: &mut W| {
        g.xs(&r[..lo]);
        for i in 1..lo { g.raw(a[i],-1,r[i]); }
        g.raw(a[lo-1],-1,e);
        for i in (1..lo-1).rev() { g.raw(a[i],-1,a[i+1]); }
        for i in 0..lo-1 { g.raw(r[i],a[i],a[i+1]); }
        g.raw(r[lo-1],a[lo-1],e);
    };
    let c = &[a[k+1],a[k+2]];
    let basis = |g: &mut W| {
        g.xs(c);
        g.xs(&r[lo..=k]);
        for i in lo..=k { g.raw(a[i],-1,r[i]); }
    };
    let cancel = |g: &mut W| {
        g.x(d);
        g.op(c,d);
        g.op(&cat1(&cat(c,&r[lo..=k]),e),d);
    };
    let mut first = true;
    run(g,&mut |g| {
        basis(g);
        if first { cancel(g); seed(g); }
        g.op(&cat1(c,a[k]),d);
        let high = |g: &mut W| {
            for i in (lo..k).rev() { g.raw(a[i],-1,a[i+1]); }
            g.raw(e,-1,a[lo]);
            for i in lo..k { g.raw(r[i],a[i],a[i+1]); }
        };
        high(g);
        g.op(&cat(c,&[a[k],r[k]]),d);
        g.reverse(high);
        if !first { g.reverse(seed); cancel(g); }
        first = !first;
        g.reverse(basis);
    });
    assert!(first);
    g.y.push(e);
}

// A and R own one carry chain, U and V a disjoint one.
// Visit the four corners in the order 00,10,11,01. Retain the
// second chain across the outer predicate and unwind in reverse.
// This reads all eight dirty products with one U,V preparation.
fn joint_read_2n1<F: Fn(&mut W), G: Fn(&mut W)>(
    g: &mut W, a: &[i32], r: &[i32], u: &[i32], v: &[i32],
    d: i32, e: i32, invert: bool, leaf: F, outer: G,
) {
    let prep = |g: &mut W, a: &[i32], b: &[i32], t| {
        let k = a.len()-1;
        g.xs(b);
        if k==0 { g.raw(a[0],b[0],t); return; }
        for i in 1..=k { g.raw(a[i],-1,b[i]); }
        g.raw(a[k],-1,t);
        for i in (1..k).rev() { g.raw(a[i],-1,a[i+1]); }
        for i in 0..k { g.raw(b[i],a[i],a[i+1]); }
        g.raw(b[k],a[k],t);
    };
    let half = |g: &mut W| {
        leaf(g);
        prep(g,a,r,d);
        leaf(g);
        if invert { g.x(e); }
        prep(g,u,v,e);
        leaf(g);
        g.reverse(|g| prep(g,a,r,d));
        leaf(g);
    };
    half(g);
    outer(g);
    g.reverse(half);
    outer(g);
}

// In the short bands the top address bit doubles as the running
// digit predicate. Addresses are 0..=1 or 0..=4. Only the maximum
// has its high bit set. The lower field is zero at both endpoints.
fn short_tag(g:&mut W,c:&[i32],r:&[i32],bits:usize,j:usize) {
    if bits==1 {return;}
    let hi=r[bits-1];
    let lo=&r[..bits-1];
    if j==0 {g.op(c,hi);}
    for (b,&q) in lo.iter().enumerate() {if (j>>b)&1==0 {g.x(q);}}
    g.op(&cat(c,lo),hi);
    for (b,&q) in lo.iter().enumerate() {if (j>>b)&1==0 {g.x(q);}}
}

fn band_norm(g:&mut W,c:&[i32],r:&[i32],start:usize,addr:&[i32]) {
    for b in (0..addr.len()).rev() {
        let step=1usize<<b;
        g.zer(c,&r[r.len()-step..],addr[b]);
        g.rot(&[addr[b]],&r[start..],step as i64);
    }
}

// Transpose two words when the sector is inactive, using a
// difference basis. All other local words are fixed.
fn inactive_exchange(g:&mut W,c:&[i32;2],word:&[i32],x:usize,y:usize) {
    let j=(x^y).trailing_zeros() as usize;
    let target=word[j];
    let mut controls=Vec::new();
    let basis=|g:&mut W| {
        for (i,&q) in word.iter().enumerate() {
            if i==j {continue;}
            let diff=((x^y)>>i)&1;
            if diff!=0 {g.raw(target,-1,q);}
            if (((x>>i)^(diff*(x>>j)))&1)==0 {g.x(q);}
        }
    };
    for (i,&q) in word.iter().enumerate() {if i!=j {controls.push(q);}}
    basis(g);
    // Fold !C into the first rung of a single dirty ladder.
    let word=cat(c,&controls);
    let n=word.len();
    let b=g.y[..n-2].to_vec();
    for root in [true,false] {
        if root {g.x(b[0]);g.raw(c[0],c[1],b[0]);}
        for i in 1..n-2 {g.raw(word[i+1],b[i-1],b[i]);}
        g.raw(word[n-1],b[n-3],target);
        for i in (1..n-2).rev() {g.raw(word[i+1],b[i-1],b[i]);}
        if root {g.raw(c[0],c[1],b[0]);g.x(b[0]);}
    }
    g.reverse(basis);
}

// The S4 spectator has even parity on the common-even branch.
// The coefficient bound A*V <= w excludes high products >=2^n.
fn scaled_pack(g:&mut W,c:&[i32;2],a:&[i32],r:&[i32],rm:i32,next:i32,z:i32) {
    let m=a.len();
    let h=a[m-2];
    let t=r[m-1];
    let q=[r[m-3],r[m-2]];
    let l=[a[m-4],a[m-3]];
    let b=[next,rm];
    let parity=g.y.pop().unwrap();
    let d=[a[0],r[0],parity];
    g.x(parity);
    let swap=|g:&mut W,ctl:&[i32],u:i32,v:i32| {
        g.swap(ctl,u,v);
        g.swap(&cat(c,ctl),u,v);
    };
    // If the top R window is zero, a nonempty A window
    // identifies a terminal state with all low R bits zero.
    let top=[q[0],q[1],t];
    g.xs(&top);
    g.x(r[1]);
    swap(g,&cat1(&top,l[0]),h,r[1]);
    g.x(l[0]);
    swap(g,&cat(&top,&l),h,r[1]);
    g.x(l[0]);
    g.x(r[1]);
    // All nonempty terminal words now have H set. Six
    // exchanges share one borrowed control.
    let flag=g.y.pop().unwrap();
    let targets=[l[0],l[1],b[0],b[1],d[0],d[2]];
    for _ in 0..2 {
        for (i,&x) in targets.iter().enumerate() {g.swap(&[flag],x,r[2+i]);}
        g.op(&cat1(&top,h),flag);
        g.op(&cat1(&cat(c,&top),h),flag);
    }
    g.y.push(flag);
    g.xs(&top);
    let page=[h,t,q[0],q[1],d[0],d[1],d[2]];
    inactive_exchange(g,c,&page,1,0);
    for i in 0..2 {swap(g,&[h],q[i],b[i]);}
    // With H set we have L+Q <= 3 after the swap.
    let band=[h,t,q[0],q[1],l[0],l[1]];
    for ((x,y),(u,v)) in [((1,1),(0,1)),((1,2),(0,2)),((2,0),(0,3)),
                            ((2,1),(1,2)),((3,0),(1,3))] {
        inactive_exchange(g,c,&band,3+4*x+16*y,4*u+16*v);
    }
    // When T=0, Q in 2..3 and B=3, L=3 is unavailable.
    // Q=1,L=0,B in 2..3 occupies the last two holes.
    let high=cat(&band,&b);
    for i in 0..2 {inactive_exchange(g,c,&high,7+64*(2+i),4*(2+i)+48+192);}
    // Q=0 leaves all four L,B bits free. Each low page
    // contributes sixteen entries, then two single entries.
    // Pack the common sixteen by exchanging their page number
    // with the fixed (1,0,0) top field. The last two use L,Bhi.
    for (i,&v) in [l[0],l[1],b[1]].iter().enumerate() {
        swap(g,&[h,q[0]],v,d[i]);
    }
    // Move the extra pair to the low page, leaving slot zero
    // (terminal) and slot one unused by that pair.
    inactive_exchange(g,c,&page,7,0);
    inactive_exchange(g,c,&cat(&page,&[l[0],l[1],b[1]]),7,0);
    g.raw(h,-1,t); g.op(&[h,c[0],c[1]],t);
    for (i,&v) in [t,q[0],q[1]].iter().enumerate() {
        swap(g,&[h],v,d[i]);
    }
    // Clear H on the low page for every nonzero address.
    inactive_exchange(g,c,&[h,d[0],d[1],d[2]],0,1);
    inactive_exchange(g,c,&page,0,1);
    swap(g,&[],z,h);
    g.x(parity);
    g.y.push(parity);
}

// Folded coprime paths only. On idle words the high projection
// (U[k], V[k], R[m-4..m], A[m-5..m-1]) has 435 possible codes.
// Each tuple is (mask, value, XOR direction) on the endpoint
// with its pivot set. The translated image has high nibble < 7.
// This leaves one missing prefix on every idle parity page.
fn dense_pack(g:&mut W,pair:&[i32;2],a:&[i32],r:&[i32],rm:i32,z:i32) {
    let m=a.len();
    let [p,q]=*pair;
    let bits=[a[m-1],rm,r[m-4],r[m-3],r[m-2],r[m-1],a[m-5],a[m-4],a[m-3],a[m-2]];
    let encode=|g:&mut W,free:bool| {
        for (mask,val,delta) in [
            (48, 32, 545),
            (304, 32, 853),
            (8, 8, 257),
            (34, 0, 274),
            (24, 0, 81),
            (298, 32, 888),
            (362, 352, 630),
            (56, 0, 266),
            (444, 48, 604),
            (435, 177, 890),
            (58, 2, 414),
        ] {
            let j=(delta as usize).ilog2() as usize;
            let d=bits[j];
            let mut controls=V::new();
            let mut neg=V::new();
            let mut fan=V::new();
            for (i,&b) in bits.iter().enumerate() {
                if i==j {continue;}
                if mask>>i&1!=0 {controls.push(b);if (val^delta)>>i&1==0 {neg.push(b);}}
                if delta>>i&1!=0 {fan.push(b);}
            }
            for &v in &fan {g.raw(d,-1,v);}
            g.xs(&neg);if free && controls.len()>2 {g.rooted_clean(&controls,d,q);}else{g.op(&controls,d);}g.xs(&neg);
            for &v in &fan {g.raw(d,-1,v);}
        }
        // Each remaining affine subspace has an origin and
        // independent generators. Translate along generator zero.
        // Row operations put the generators on distinct axes.
        for (origin,span) in [
            (812,&[618, 335, 746, 459][..]),
            (488,&[143, 1, 990, 913, 644, 646][..]),
            (697,&[608, 347, 1][..]),
            (569,&[948, 129, 207][..]),
            (455,&[136, 42, 740, 550, 869][..]),
            (873,&[934, 194, 694][..]),
        ] {
            let mut v=span.to_vec();
            let mut x=origin;
            let mut used=0usize;
            let first=g.g.len();
            let mut pivot=0;
            for i in 0..v.len() {
                let p=(v[i] & !used).trailing_zeros() as usize;
                if i==0 {pivot=p;}
                used|=1<<p;
                for j in 0..10 {
                    if j!=p && v[i]>>j&1!=0 {
                        g.raw(bits[p],-1,bits[j]);
                        for b in &mut v {*b^=((*b>>p)&1)<<j;}
                        x^=((x>>p)&1)<<j;
                    }
                }
            }
            let mut ctrl=V::new();
            for j in 0..10 {
                if used>>j&1==0 {
                    ctrl.push(bits[j]);
                    if x>>j&1==0 {g.x(bits[j]);}
                }
            }
            let last=g.g.len();
            if free && ctrl.len()>2 {g.rooted_clean(&ctrl,bits[pivot],q);}else{g.op(&ctrl,bits[pivot]);}
            for j in (first..last).rev(){g.g.push(g.g[j]);}
        }
    };
    encode(g,false);
    // Nine idle parity combinations fit in eight pages.
    let lo=[p,q,a[0],r[0]];
    exchange_word(g,&lo,5,0);
    exchange_word(g,&lo,9,2);
    let prefix=[a[m-5],a[m-4],a[m-3]];
    let exchange=|g:&mut W| {
        for i in 0..3 {g.swap(&[p],lo[i+1],prefix[i]);}
        g.raw(p,-1,prefix[0]);
    };
    exchange(g);
    g.op(&prefix,p);
    g.reverse(exchange);
    g.raw(p,-1,q);
    // Pull the zero out before reversing the high permutation.
    g.x(p);g.swap(&[p],q,a[m-2]);g.x(p);
    // q was cleared on active states and now contains the
    // extracted zero on idle states. Use it as a clean root.
    g.mark_clean_flip(q);
    g.reverse(|g|encode(g,true));
    g.mark_clean_flip(q);
    g.x(p);g.swap(&[p],q,z);g.x(p);
}

// For inactive coprime paths the two low bits are not both zero.
// If top=0 then hi=0, and A[m-3] implies R[m-2]. When hi=1,
// A[m-3] and rm cannot both be set by the product bound.
fn idle_pack(g:&mut W,c:&[i32;2],a:&[i32],r:&[i32],rm:i32,z:i32) {
    let m=a.len();
    let hi=a[m-2];
    let top=r[m-1];
    let word=[a[0],r[0],top,hi,a[m-3],rm];
    // Send three quarters of page 15 to holes of pages 1..3.
    // The destination uses R[m-2] in place of rm.
    // Switch the free bit before and after each exchange.
    for (i,v) in [0,1,2].into_iter().enumerate() {
        g.swap(&[hi],rm,r[m-2]);
        let mut w=word;
        w[5]=r[m-2];
        inactive_exchange(g,c,&w,15+16*v,1+i+16);
        g.swap(&[hi],rm,r[m-2]);
    }
    for (x,y) in [(13,0),(14,4)] {inactive_exchange(g,c,&word[..4],x,y);}
    g.swap(&[],z,hi);
    g.swap(c,z,hi);
}

// After the prefix, bit three is zero for positive addresses.
// Move a zero address with a set bit three to the unused code seven.
fn sixth(g:&mut W,c:&[i32],r:&[i32],tag:i32,j:usize,undo:bool) {
    let move_zero=|g:&mut W| {
        g.raw(tag,-1,r[1]); g.raw(tag,-1,r[2]);
        g.raw(tag,-1,r[0]);
        g.op(&cat(c,&r[..3]),tag);
        g.raw(tag,-1,r[0]);
        g.raw(tag,-1,r[2]); g.raw(tag,-1,r[1]);
    };
    if j==0 && !undo {move_zero(g);}
    let code=if j==0 {7}else{j};
    for i in 0..3 {if (code>>i)&1==0 {g.x(r[i]);}}
    g.op(&cat(c,&r[..3]),tag);
    for i in 0..3 {if (code>>i)&1==0 {g.x(r[i]);}}
    if j==0 {g.op(c,tag);g.zer(c,&r[..3],tag);}
    if j==0 && undo {move_zero(g);}
}

fn exchange_word(g:&mut W,bits:&[i32],x:usize,y:usize) {
    let j=(x^y).trailing_zeros()as usize;
    let d=bits[j];let mut ctl=Vec::new();
    for (i,&q) in bits.iter().enumerate(){
        if i==j{continue;}
        let f=((x^y)>>i)&1;
        if f!=0{g.raw(d,-1,q);}
        if ((x>>i)^(f*(x>>j)))&1==0{g.x(q);}
        ctl.push(q);
    }
    g.op(&ctl,d);
    for (i,&q) in bits.iter().enumerate(){
        if i==j{continue;}
        let f=((x^y)>>i)&1;
        if ((x>>i)^(f*(x>>j)))&1==0{g.x(q);}
        if f!=0{g.raw(d,-1,q);}
    }
}

// A nonzero sector can keep the idle words under p0=0.
// For the idle prefix let a=A[m-4..m-1], v=R[m-4..m].
// Either v=0 or a marker j in v gives (v mod 2^j) <= a < 2^j.
// This leaves 84 possible pairs. See the R20 domain test.
fn band_pack(g:&mut W,a:&[i32],r:&[i32],p:i32,q:i32,unsigned:bool) {
    let m=a.len();
    if unsigned {
        // Move 9 valid parity pairs into 8 pages. The ninth
        // contributes seven prefixes, with a hole on every page.
        let lo=[p,q,a[0],r[0]];
        let prefix=[a[m-2],r[m-2],r[m-1]];
        // p,q = 00,10,01 in numeric order 0,1,2
        // (low pair) = 1,2,3. Move 5 and 9 to 0 and 2.
        exchange_word(g,&lo,5,0);
        exchange_word(g,&lo,9,2);
        // On page 13 the three high page bits read 6.
        // Map 6 to 3. Every active page has q=1 and misses it.
        let exchange=|g:&mut W| {
            for i in 0..3 {g.swap(&[p],lo[i+1],prefix[i]);}
            g.raw(p,-1,prefix[0]);g.raw(p,-1,prefix[2]);
        };
        exchange(g);
        g.x(prefix[2]);g.op(&prefix,p);g.x(prefix[2]);
        g.reverse(exchange);
    }else{
    let bits=[a[m-4],a[m-3],a[m-2],r[m-4],r[m-3],r[m-2],r[m-1],p,q];
    let encode=|g:&mut W| {
        // Translate along d where all listed parities match.
        // Linear elimination leaves the directional pivot free.
        for (d,tests) in [
            (98usize,&[][..]),(36,&[(36,1)][..]),(19,&[(114,1)][..]),
            (127,&[(96,1),(66,0)][..]),(84,&[(76,0),(34,1),(100,1)][..]),
            (30,&[(127,0),(84,0)][..]),
            (81,&[(4,0),(90,0),(99,0),(109,0),(49,1)][..]),
        ] {
            let pivot=d.ilog2() as usize;
            let mut assigned=1usize<<pivot;
            let mut rows:Vec<(usize,usize)>=tests.to_vec();
            let mut ctrl=Vec::new();
            let start=g.g.len();
            for i in 0..7 {if i!=pivot && d>>i&1!=0 {g.raw(bits[pivot],-1,bits[i]);}}
            for j in 0..rows.len() {
                let (m,b)=rows[j];
                let t=(m & !assigned).trailing_zeros() as usize;
                assigned|=1<<t;
                for i in 0..7 {
                    if i==t || i==pivot || m>>i&1==0 {continue;}
                    g.raw(bits[i],-1,bits[t]);
                }
                if b==0 {g.x(bits[t]);}
                ctrl.push(bits[t]);
                for (rest,want) in &mut rows[j+1..] {
                    if *rest>>t&1!=0 {*rest^=m;*want^=b;}
                }
            }
            let stop=g.g.len();
            g.op(&ctrl,bits[pivot]);
            for j in (start..stop).rev() {g.g.push(g.g[j]);}
        }
    };
    encode(g);
    // Pair the two 32-word pages, then the two 8-word pages.
    // On p=1 exchange the low selector with q before the test.
    for i in [5,3] {
        let basis=|g:&mut W| {
            g.swap(&[p],q,bits[i]);
            g.raw(p,-1,bits[i]);g.raw(p,-1,bits[i+1]);
            if i==3 {g.x(bits[5]);}
        };
        basis(g);g.op(&bits[i..7],p);g.reverse(basis);
    }
    for (omit,x,y) in [(3,208,84)] {
        let mut word=Vec::new();
        let (mut u,mut v)=(0,0);
        for (i,&bit) in bits.iter().enumerate() {
            if omit>>i&1==0 {
                u|=((x>>i)&1)<<word.len();
                v|=((y>>i)&1)<<word.len();
                word.push(bit);
            }
        }
        exchange_word(g,&word,u,v);
    }
    g.reverse(encode);
    }
    g.raw(p,-1,q);
}

fn band_route(g:&mut W,route:&RelayRoute,p:i32) {
    let mut seen=vec![false;route.src.len()];
    for i in 0..seen.len(){
        if seen[i]{continue;}
        let mut j=i;
        loop {
            seen[j]=true;
            let k=route.src[j] as usize;
            if k==i {break;}
            g.swap(&[p],j as i32,k as i32);
            j=k;
        }
    }
}

// Only zero offset can have a set first divisor bit after the
// prefix. Share the full-span address and an initially clear
// running tag. No equality query visits the endpoint.
fn tail_alias(g:&mut W,c:&[i32],addr:&[i32],tag:i32,span:usize) {
    let pivot=span.trailing_zeros() as usize;
    let key=addr[pivot];
    let mut test=cat1(c,tag);
    let basis=|g:&mut W| {
        for (j,&q) in addr.iter().enumerate() {
            if j==pivot {continue;}
            if span>>j&1!=0 {g.raw(key,-1,q);}
            g.x(q);
        }
    };
    for &q in addr {if q!=key {test.push(q);}}
    basis(g);g.op(&test,key);g.reverse(basis);
}

// q is clear on active words. Cache equality of the high
// address with the current group of four successive queries.
// Each address is visited twice, once in each direction.
fn group_tag(g:&mut W,p:i32,q:i32,r:&[i32],bits:usize,idx:usize,last:usize) {
    band_query(g,p,q,r,bits,idx,last,false)
}

fn band_query(g:&mut W,p:i32,q:i32,r:&[i32],bits:usize,idx:usize,last:usize,mirror:bool) {
    // q is zero on active entry. Its idle value is immaterial
    // between the opening and closing queries since p gates the tap.
    let size=if g.cache==1 {1usize}else{2usize};
    let rev=idx>=last;
    let j=if rev {2*last-1-idx}else{idx};
    let update=|g:&mut W| {
        if j==0 {g.zer(&[],&r[size..bits],q);return;}
        // XOR of the two equality tests is membership in the
        // affine line through the adjacent group addresses. Their
        // lowest bits differ. Eliminate that bit from every other
        // changing position, then test the remaining coordinates.
        let diff=j^(j-(1<<size));
        let basis=|g:&mut W| {
            for i in size+1..bits {
                let v=(diff>>i)&1;
                if v!=0 {g.raw(r[size],-1,r[i]);}
                if ((j>>i)^(v*(j>>size)))&1==0 {g.x(r[i]);}
            }
        };
        basis(g);
        g.op(&r[size+1..bits],q);
        g.reverse(basis);
    };
    let edge=j%(1<<size)==0;
    if !rev && edge {update(g);}
    for i in 0..size {if (j>>i)&1==0 {g.x(r[i]);}}
    if mirror && (j | ((1<<size)-1)) < last {
        mirror_read(g,&[p],&[q],&r[..size],j,r[bits]);
    } else {
        g.raw(p,q,899);
        g.op(&cat1(&r[..size],899),r[bits]);
        g.raw(p,q,899);
    }
    for i in 0..size {if (j>>i)&1==0 {g.x(r[i]);}}
    if rev && edge {update(g);}
}

// After the fixed shift the cycle is [R,rev(Q),B]. Reverse
// B on the selected path. Reversing the last t+|B| positions
// then gives [R,B,Q], subsuming the address-controlled shift.
fn reflect_cycle(g:&mut W,c:&[i32],a:&[i32],addr:&[i32],len:usize) {
    let n=a.len();
    let base=n-len;
    let half=(len-1)/2;
    let size=1usize<<(addr.len()-1);
    let d=g.y[..size].to_vec();
    // Use the end of B as coordinate 0, indexing backwards.
    let at=|i:usize|a[n-1-(i%n)];
    let shift=|g:&mut W| {
        for (j,&v) in addr[1..].iter().enumerate() {
            g.rot(&[v],a,1i64<<j);
        }
    };
    // Reversing B and its parity-dependent center for t=0 is
    // handled as a static permutation on the selected path.
    if g.cache==0 {
        for i in 0..base/2 {g.swap(c,at(i),at(base-1-i));}
    } else {
        g.mark_restore(899, |g| g.op(c,899));
        for i in 0..base/2 {g.swap(&[899],at(i),at(base-1-i));}
        g.mark_restore(899, |g| g.op(c,899));
    }
    shift(g);
    // In the shifted coordinates the interval is [-s,base+s)
    // for t=2s. For odd t the high endpoint is one position
    // farther out. Slide just the upper half onto its even partner.
    let high:V=((base+1)/2..=base+half).map(at).collect();
    let align=|g:&mut W| g.rot(&[addr[0]],&high,-1);
    align(g);
    if g.cache==0 {
        for i in 0..base/2 {g.swap(c,at(i),at(base-1-i));}
    } else {
        g.mark_restore(899, |g| g.op(c,899));
        for i in 0..base/2 {g.swap(&[899],at(i),at(base-1-i));}
        g.mark_restore(899, |g| g.op(c,899));
    }
    if base%2==1 {g.swap(&cat1(c,addr[0]),at(base/2),high[high.len()-1]);}
    let route=|g:&mut W| {
        for (j,&bit) in addr[1..].iter().enumerate() {
            let gap=1usize<<j;
            for i in 0..gap {g.swap(&[bit],d[i],d[gap+i]);}
        }
        for i in (1..size).rev(){g.raw(d[i],-1,d[i-1]);}
    };
    for _ in 0..2 {
        route(g);
        for j in 0..half {g.swap(&[d[j+1]],at(n-1-j),at(base+j));}
        g.reverse(route);
        g.op(c,d[0]);
    }
    g.reverse(align);
    g.reverse(shift);
}

fn plan_relay_2n1(
    has_cache:bool,
    count:usize,
    scaled:bool,
    canonical: bool,
    l: &[i32],
    r_all: &[i32],
    sign: Option<i32>,
    n: usize,
    all_gcd: bool,
    no_prelude: bool,
    opts: Relay2n1Opts,
) -> Vec<(u8, Box<dyn Fn(&mut W)>)> {
    let mut blocks: Vec<(u8, Box<dyn Fn(&mut W)>)> = Vec::new();
    let l_v: V = l.to_vec();
    let r_v: V = r_all.to_vec();
    let min_ops_prims = opts.min_ops_prims;
    let hoist_x = opts.hoist_x;
    let p0 = l_v[n - 1];
    let p1 = r_v[n];

    if let Some(sg) = sign {
        if !no_prelude {
            let (ww, ss) = (l_v.clone(), r_v[..n].to_vec());
            blocks.push((0, Box::new(move |g| {
                let high = ss[n - 1];
                g.op(&[high], sg);
                g.x(high);
                g.lt(&[high], &ss[..n - 1], &ww[1..], sg);
                g.x(high);
            })));
            let (ww, ss) = (l_v.clone(), r_v[..n].to_vec());
            blocks.push((0, Box::new(move |g| {
                let cc = [sg];
                g.xs(&ww);
                g.add(&cc, &ww, &ss, None);
                g.xs(&ww);
                for &z in &ss { g.op(&cc, z); }
            })));
            let rn = r_v[n];
            blocks.push((0, Box::new(move |g| g.x(rn))));
        }
    }

    // -----------------------------------------------------------------
    // Level k = 0 (m = n, m1 = n - 1, u = 0, v = 1)
    // -----------------------------------------------------------------
    {
        let m = n;
        let m1 = n - 1;
        let r_full: V = r_v[..m].to_vec();
        let r_sub: V = r_v[..m1].to_vec();
        let c0 = r_v[m1];
        let mut a_k0: V = Vec::with_capacity(m);
        a_k0.extend_from_slice(&l_v[..m1]);
        a_k0.push(c0);

        for (base_r, width, kind) in build_sectors_2n1(m1) {
            let hi_idx = m1 - base_r;
            let lo_idx = hi_idx - width;
            let hi = (m1 - 1).min(base_r + width - 1);
            let div_hoist = hoist_x && hi > 0 && m1 >= 2;

            // Entry for level k = 0: move (p0=w[n-1], p1=1, c0=0) -> (0, 0, w[n-1])
            {
                let r_full_e = r_full.clone();
                blocks.push((1, Box::new(move |g| {
                    if base_r == 0 && width == 1 {
                        g.x(p0);
                        match_band_2n2(g, &[p0], &r_full_e[lo_idx..m], hi_idx - lo_idx, p1);
                        g.x(p0);
                        g.xs(&[p0, p1]);
                        g.op(&[p0, p1], c0);
                        g.xs(&[p0, p1]);
                        match_band_2n2(g, &[], &r_full_e[lo_idx..m], hi_idx - lo_idx, p0);
                        match_band_2n2(g, &[], &r_full_e[lo_idx..m], hi_idx - lo_idx, p1);
                        g.xs(&[p0, p1]);
                        g.op(&[p0, p1], c0);
                        g.xs(&[p0, p1]);
                    } else {
                        // base_r >= 1: r_full_e[lo_idx..m1] excludes c0 -> 2x match_band via cf_grpb_entry!
                        let d1 = g.y.pop().expect("2n1 k0 entry d1");
                        cf_grpb_entry_2n1(g, &[d1], p0, p1, c0);
                        match_band_2n2(g, &[], &r_full_e[lo_idx..m1], hi_idx - lo_idx, d1);
                        cf_grpb_entry_2n1(g, &[d1], p0, p1, c0);
                        match_band_2n2(g, &[], &r_full_e[lo_idx..m1], hi_idx - lo_idx, d1);
                        g.y.push(d1);
                    }
                })));
            }

            if base_r == 0 && width == 1 {
                let (l_k, r_k, r_sub_s, a_s) = (l_v.clone(), r_v.clone(), r_sub.clone(), a_k0.clone());
                blocks.push((1, Box::new(move |g| {
                    g.xs(&[p0, p1]);
                    let c = [p0, p1];
                    g.op(&c, r_sub_s[m1 - 1]);
                    g.dirty_digit_top1(&c, &r_sub_s[..m1 - 1], &a_s[1..m], r_sub_s[m1 - 1]);
                    g.dirty_digit_top1(&c, &r_sub_s[..m1 - 1], &a_s[..m1], c0);
                    if min_ops_prims {
                        let pairs: Vec<(i32, i32)> = (0..m1).map(|j| (l_k[j], r_k[j])).collect();
                        g.swap_pairs_refl_2(&c, &pairs);
                    } else {
                        for j in 0..m1 { g.swap(&c, l_k[j], r_k[j]); }
                    }
                    if let Some(sg) = sign { g.op(&c, sg); }
                    g.xs(&[p0, p1]);

                    g.x(p0);
                    g.op(&[p0, c0], p1);
                    g.x(p0);
                    g.op(&[c0, p1], p0);
                    g.xs(&[p0, p1]);
                    g.op(&[p0, p1], c0);
                    g.xs(&[p0, p1]);
                    g.x(p1);
                    g.op(&[c0, p1], p0);
                    g.x(p1);
                })));
            } else if base_r == 1 && width == 1 {
                let (l_k, r_k, r_sub_s, a_s) = (l_v.clone(), r_v.clone(), r_sub.clone(), a_k0.clone());
                blocks.push((1, Box::new(move |g| {
                    g.xs(&[p0, p1]);
                    let c = [p0, p1];
                    g.rot(&c, &r_sub_s, 1);
                    g.op(&c, r_sub_s[m1 - 1]);
                    g.dirty_digit_top1(&c, &r_sub_s[1..m1 - 1], &a_s[2..m], r_sub_s[m1 - 1]);
                    g.dirty_digit_top1(&c, &r_sub_s[1..m1 - 1], &a_s[1..m1], a_s[m - 1]);
                    let carry = r_sub_s[0];
                    let arr = cat(&[carry], &a_s[..m1]);
                    g.rot(&c, &arr, 1);
                    g.dirty_digit_top1(&c, &r_sub_s[1..m1 - 1], &a_s[1..m1], carry);
                    if min_ops_prims {
                        g.swap(&c, carry, a_s[0]);
                    } else {
                        g.op(&cat1(&c, carry), a_s[0]);
                        g.op(&cat1(&c, a_s[0]), carry);
                    }
                    g.swap(&c, r_sub_s[0], r_sub_s[m1 - 1]);
                    g.op(&c, r_sub_s[m1 - 1]);
                    g.rot(&c, &r_sub_s, -1);
                    g.rot(&c, &a_s[..m1], -1);
                    if min_ops_prims {
                        let pairs: Vec<(i32, i32)> = (0..m1 - 1).map(|j| (l_k[j], r_k[j])).collect();
                        g.swap_pairs_refl_2(&c, &pairs);
                    } else {
                        for j in 0..m1 - 1 { g.swap(&c, l_k[j], r_k[j]); }
                    }
                    if let Some(sg) = sign { g.op(&c, sg); }
                    g.xs(&[p0, p1]);

                    let p_exit_b1 = |g: &mut W, tgt: i32, gd: i32| {
                        let d = g.y.pop().expect("2n1 k0 b1 d");
                        g.x(l_k[m1 - 1]);
                        g.op(&[gd, d, l_k[m1 - 1], l_k[m1 - 2]], tgt);
                        g.zer(&[], &[r_k[m1 - 1], c0], d);
                        g.x(d);
                        g.op(&[gd, d, l_k[m1 - 1], l_k[m1 - 2]], tgt);
                        g.x(d);
                        g.zer(&[], &[r_k[m1 - 1], c0], d);
                        g.x(l_k[m1 - 1]);
                        g.y.push(d);
                    };
                    g.x(p1);
                    p_exit_b1(g, p0, p1);
                    g.x(p1);
                    g.xs(&[p0, p1]);
                    g.op(&[p0, p1], l_k[m1 - 1]);
                    g.xs(&[p0, p1]);
                    g.x(p0);
                    p_exit_b1(g, p1, p0);
                    g.x(p0);
                    p_exit_b1(g, p0, p1);
                })));
            } else {
                // k = 0, base_r >= 2 (base_r >= kind + 2): single-pass!
                let fast=canonical && min_ops_prims && hoist_x && n==128;
                let reflect=fast && hi==m1-1 && kind>=4;
                {
                    let (r_sub_s, a_s) = (r_sub.clone(), a_k0.clone());
                    blocks.push((1, Box::new(move |g| {
                        g.xs(&[p0, p1]);
                        let c = [p0, p1];
                        g.rot(&c, &r_sub_s, base_r as i64);
                        if fast {band_norm(g,&c,&r_sub_s,base_r,&r_sub_s[1..1+kind]);}
                        else {emit_norm_r_2n2(g, &c, &r_sub_s, base_r, kind, false);}
                        g.op(&c, r_sub_s[m1 - 1]);
                        g.dirty_digit_top1(&c, &r_sub_s[base_r..m1 - 1], &a_s[1 + base_r..m], r_sub_s[m1 - 1]);
                        if div_hoist {
                            g.xs(&a_s[0..m1 - 1]);
                            g.dirty_digit_top1_ex(&c, &r_sub_s[base_r..m1 - 1], &a_s[base_r..m1], a_s[m - 1], true);
                        } else {
                            g.dirty_digit_top1(&c, &r_sub_s[base_r..m1 - 1], &a_s[base_r..m1], a_s[m - 1]);
                        }
                    })));
                }

                let mut tg_pos: Vec<usize> = (0..kind).map(|b| 1 + b).collect();
                for i_rel in 0..hi {
                    let do_swap = i_rel >= 1 && i_rel <= kind;
                    if do_swap { tg_pos[i_rel - 1] = i_rel - 1; }
                    let tg_snap = tg_pos.clone();
                    let (r_sub_s, a_s) = (r_sub.clone(), a_k0.clone());
                    blocks.push((1, Box::new(move |g| {
                        let c = [p0, p1];
                        if do_swap { g.swap(&c, r_sub_s[i_rel], r_sub_s[i_rel - 1]); }
                        if kind >= 1 && i_rel == base_r { g.op(&c, r_sub_s[kind]); }
                        if kind >= 1 && i_rel >= base_r {
                            eq_tag_2n2(g, &c, &r_sub_s, &tg_snap, i_rel - base_r, kind);
                        }
                        let en: V = if kind == 0 || i_rel < base_r {
                            vec![p0, p1]
                        } else {
                            vec![p0, p1, r_sub_s[kind]]
                        };
                        if fast {
                            // The leading quotient bit goes straight to
                            // the retired position. No separate carry swap.
                            let mut w=a_s.clone();
                            if reflect && i_rel>=base_r {
                                let end=m1-1-(i_rel-base_r);
                                w[i_rel]=a_s[end];
                                w[i_rel+1..m1].copy_from_slice(&a_s[base_r..end]);
                                g.x(w[m1-1]);
                            } else {
                                g.x(a_s[m1-1]);
                                g.rot(&en,&a_s[i_rel..m1],1);
                                g.x(a_s[m1-1]);g.x(a_s[i_rel]);
                            }
                            let start=base_r.max(i_rel+1);
                            g.dirty_digit_top1_ex(&en,&r_sub_s[start..m1-1],&w[start..m1],w[i_rel],true);
                            return;
                        }
                        let carry = if i_rel == base_r - 1 { r_sub_s[kind] } else { r_sub_s[i_rel] };
                        let arr = cat(&[carry], &a_s[i_rel..m1]);
                        if div_hoist {
                            g.x(carry);
                            g.x(a_s[m1 - 1]);
                            g.rot(&en, &arr, 1);
                            g.x(carry);
                            g.x(a_s[m1 - 1]);
                        } else {
                            g.rot(&en, &arr, 1);
                        }
                        let start_r = base_r.max(i_rel + 1);
                        g.dirty_digit_top1_ex(&en, &r_sub_s[start_r..m1 - 1], &a_s[start_r..m1], carry, div_hoist);
                        if div_hoist { g.x(a_s[i_rel]); }
                        if min_ops_prims {
                            g.swap(&en, carry, a_s[i_rel]);
                        } else {
                            g.op(&cat1(&en, carry), a_s[i_rel]);
                            g.op(&cat1(&en, a_s[i_rel]), carry);
                        }
                    })));
                }

                {
                    let tg_snap = tg_pos.clone();
                    let tg_undo_max = if hi > 0 { kind.min(hi - 1) } else { 0 };
                    let (l_k, r_k, r_sub_s, a_s) = (l_v.clone(), r_v.clone(), r_sub.clone(), a_k0.clone());
                    blocks.push((1, Box::new(move |g| {
                        let c = [p0, p1];
                        if div_hoist && hi < m1 - 1 { g.xs(&a_s[hi..m1 - 1]); }
                        if kind >= 1 && hi > base_r {
                            eq_tag_2n2(g, &c, &r_sub_s, &tg_snap, hi - base_r, kind);
                        }
                        let sp_rot = r_sub_s[base_r - 1];
                        g.swap(&c, sp_rot, r_sub_s[m1 - 1]);
                        g.op(&c, r_sub_s[m1 - 1]);
                        for i_rel in (1..=tg_undo_max).rev() {
                            g.swap(&c, r_sub_s[i_rel - 1], r_sub_s[i_rel]);
                        }
                        let mut w_cyc = Vec::with_capacity(m1 + 2);
                        w_cyc.extend_from_slice(&a_s[..m1]);
                        w_cyc.push(sp_rot);
                        w_cyc.push(c0);
                        g.rot(&c, &w_cyc, -(base_r as i64));
                        if reflect {
                            reflect_cycle(g,&c,&w_cyc,&r_sub_s[1..1+kind],m1-base_r);
                        } else {for b in 0..kind {
                            let sh = 1usize << b;
                            if base_r + sh < m1 {
                                g.rot(&cat1(&c, r_sub_s[1 + b]), &w_cyc, -(sh as i64));
                            }
                        }
                        }
                        g.swap(&c, sp_rot, c0);
                        if fast {g.reverse(|g|band_norm(g,&c,&r_sub_s,base_r,&r_sub_s[1..1+kind]));}
                        else {emit_norm_r_2n2(g, &c, &r_sub_s, base_r, kind, true);}
                        g.rot(&c, &r_sub_s, -(base_r as i64));
                        if min_ops_prims {
                            let pairs: Vec<(i32, i32)> = (0..m1).map(|j| (l_k[j], r_k[j])).collect();
                            g.swap_pairs_refl_2(&c, &pairs);
                        } else {
                            for j in 0..m1 { g.swap(&c, l_k[j], r_k[j]); }
                        }
                        if let Some(sg) = sign { g.op(&c, sg); }
                        g.xs(&[p0, p1]);

                        // k = 0 Exit (base_r >= 2): 2x zer + 4x match_band via cf_grpb_entry(p1, p0, l_k[m1 - 1])!
                        let r_nz_lo = lo_idx + 1;
                        let d1 = g.y.pop().expect("2n1 k0 exit d1");
                        let d2 = g.y.pop().expect("2n1 k0 exit d2");
                        let inner = |g: &mut W| {
                            cf_grpb_entry_2n1(g, &[d1, d2], p1, p0, l_k[m1 - 1]);
                            match_band_2n2(g, &[], &l_k[lo_idx..m1 - 1], hi_idx - lo_idx, d2);
                            cf_grpb_entry_2n1(g, &[d1, d2], p1, p0, l_k[m1 - 1]);
                            match_band_2n2(g, &[], &l_k[lo_idx..m1 - 1], hi_idx - lo_idx, d2);
                        };
                        inner(g);
                        g.zer(&[], &r_k[r_nz_lo..m], d1);
                        g.x(d1);
                        inner(g);
                        g.x(d1);
                        g.zer(&[], &r_k[r_nz_lo..m], d1);
                        g.y.push(d2);
                        g.y.push(d1);
                    })));
                }
            }
        }
    }

    // -----------------------------------------------------------------
    // Levels k = 1 .. n - 2 (m = n - k >= 2, m1 = m - 1 >= 1)
    // -----------------------------------------------------------------
    for k in 1..n - 1 {
        let m = n - k;
        let m1 = m - 1;
        let a: V = l_v[..m].to_vec();
        let r_full: V = r_v[..m].to_vec();
        let r_sub: V = r_v[..m1].to_vec();
        let c0 = r_v[m1];
        let rm = r_v[m];
        let u_lo_hi: V = (1..k).map(|i| l_v[n - 1 - i]).collect();
        let v_lo_hi: V = (1..k).map(|i| r_v[n - i]).collect();

        // Step 1+2: Free rm (1 -> 0 on active level-k states) directly.
        {
            let (a, r_full) = (a.clone(), r_full.clone());
            blocks.push((2, Box::new(move |g| {
                if canonical && all_gcd && count>0 && k>=2 && m>=8 {
                    // Deferred until the quotient-one block.
                    return;
                }
                if canonical && !all_gcd && no_prelude && sign.is_none() && m>=8 {
                    // On the coprime walk R=0 implies A=1.
                    // R[0]=0 forces A[0]=1 on the coprime walk.
                    g.lt(&[],&a,&r_full,rm);
                    let both=r_full[1..].to_vec();
                    g.xs(&both);g.x(a[0]);g.x(r_full[0]);
                    g.guarded_root(&both,rm,a[0],&[r_full[0]]);
                    g.xs(&both);g.x(a[0]);g.x(r_full[0]);
                } else {
                    if all_gcd && g.cache==2 && m>=4 {
                        // Earlier terminal grades can have both truncated
                        // words zero. Keep the R-nonzero guard explicit.
                        let mark=|g:&mut W| {g.zer(&[],&r_full,898);g.x(898);};
                        g.mark_restore(898, mark);
                        g.lt(&[898],&a,&r_full,rm);
                        g.mark_restore(898, |g| g.reverse(mark));
                    } else {
                        select_read_2n1(g, &a, &r_full, rm, &[], all_gcd);
                    }
                }
            })));
        }

        if canonical && k>=2 && m>=8 {
            let (a,r,u,v)=(a.clone(),r_full.clone(),cat(&[p0],&u_lo_hi),cat(&[p1],&v_lo_hi));
            blocks.push((3, Box::new(move |g| {
                if all_gcd && count>0 {
                    let live=900-count as i32;
                    g.cache-=1;
                    // A live grade has A>R>0, a skipped grade A<R.
                    // Earlier terminals can have A=R=0. Count equality
                    // before removing all zero-R states, including those.
                    let active=|g:&mut W| {
                        g.x(live);
                        g.lt(&[],&r,&a,live);
                        g.zer(&[],&r,live);
                    };
                    g.mark_restore(live, active);
                    let d=g.y.pop().unwrap();
                    let e=g.y.pop().unwrap();
                    // V[k]=1 on every live word. Clear it precisely
                    // for 2R>A and U+V_low < 2^k.
                    let read=|g:&mut W|g.op(&[live,d,e],rm);
                    quotient_corner(g,&a,&r,&u,&v,d,e,false,read);
                    g.y.push(e);g.y.push(d);
                    g.x(rm);
                    let ctrl=[live,rm];
                    g.reverse(|g|g.add(&ctrl,&r,&a,None));
                    g.add(&ctrl,&v,&u,None);
                    let pairs:Vec<_>=a.iter().chain(&u).copied().zip(r.iter().chain(&v).copied()).collect();
                    g.swap_pairs_refl_2(&ctrl,&pairs);
                    if let Some(q)=sign{g.op(&ctrl,q);}
                    g.x(rm);g.raw(live,-1,rm);
                    // Q=1 with A<2R produces R>A-R>0. Thus the same
                    // live test clears the cache on the output.
                    g.mark_restore(live, active);
                    g.cache+=1;
                    return;
                }
                let h=a[m-1];let l=a[m-2];let b=a[m-3];
                let c=r[m-1];
                let compact=!all_gcd && no_prelude && sign.is_none();
                let pack=|g:&mut W,after:bool| {
                    if compact {
                        // Every marked input has H=0. Map 00 to 11.
                        // The inverse must also fix new quotient-one
                        // outputs, which have C=0 and A>R>0.
                        g.raw(c,-1,h);g.x(h);
                        if after {
                            g.lt(&[rm,h],&r[..m-1],&a[..m-1],c);
                            g.xs(&r[..m-1]);g.x(a[0]);
                            g.guarded_root(&r[1..m-1],c,a[0],&[rm,h,r[0]]);
                            g.xs(&r[..m-1]);g.x(a[0]);
                        } else {g.raw(rm,h,c);}
                        g.x(h);g.raw(c,-1,h);
                    } else {
                    // Terminal words with rm=1 have R=0. Move H,L and
                    // parity to four of those zeros, mark C=H=L=1.
                    {
                        let align=|g:&mut W| {
                            for (q,t) in [(h,r[0]),(l,r[1])] {
                                g.raw(c,-1,q);g.swap(&[c],q,t);
                            }
                        };
                        align(g);
                        g.zer(&[rm],&r[..m-1],c);
                        g.reverse(align);
                    }
                    // C=0 on an advanced word implies H=L=0 and
                    // the remaining R window exceeds A. Send 00 to 11.
                    g.raw(c,-1,h);g.x(h);
                    g.lt(&[rm,h],&r[..m-1],&a[..m-1],c);
                    g.x(h);g.raw(c,-1,h);
                    }
                    // Ordinary C=1 words have L=0, or H=B=0.
                    // Send the three exceptional pages to parity zero.
                    // While marked, exchange the two parity bits
                    // with a pair of fixed columns. Every incoming
                    // coefficient pair has nonzero parity. Each test
                    // thus also covers one unused zero-parity page.
                    let exceptional=|g:&mut W| {
                        g.swap(&[rm],h,p0);g.swap(&[rm],b,p1);
                        g.raw(rm,-1,c);g.raw(rm,-1,l);
                    };
                    exceptional(g);
                    g.zer(&[],&[c,l,p0,p1],rm);
                    g.reverse(exceptional);
                    let ordinary=|g:&mut W| {
                        g.swap(&[rm],c,p0);g.swap(&[rm],l,p1);
                        g.raw(rm,-1,p0);
                    };
                    ordinary(g);
                    // Keep the exceptional output (c=l=0) fixed.
                    g.zer(&[],&[p0,p1],rm);
                    g.zer(&[],&[p0,p1,c,l],rm);
                    g.reverse(ordinary);
                    if compact {return;}
                    // Terminal words occupy the last page.
                    let tmp=g.y.pop().unwrap();
                    for _ in 0..2 {
                        for (i,&x) in [p0,p1,b].iter().enumerate(){g.swap(&[tmp],x,r[2+i]);}
                        g.op(&[rm,c,h,l],tmp);
                    }
                    g.y.push(tmp);
                    exchange_word(g,&[rm,c,h,l,p0,p1,b],15,0);
                };
                pack(g,false);
                let d1=g.y.pop().unwrap();
                let d2=g.y.pop().unwrap();
                let d3=g.y.pop().unwrap();
                // A>R and A<2R is the difference of two
                // thresholds when equality implies zero. The packing keeps
                // the coefficient parity zero on every exception.
                let read=|g:&mut W| {
                    g.xs(&[p0,p1]);
                    g.raw(d1,d2,rm);
                    g.op(&[p0,p1,d1,d2],rm);
                    g.xs(&[p0,p1]);
                };
                quotient_corner(g,&a,&r,&u,&v,d1,d2,true,read);
                g.y.push(d3);g.y.push(d2);g.y.push(d1);
                g.reverse(|g|g.add(&[rm],&r,&a,None));
                g.add(&[rm],&v,&u,None);
                for i in 0..m {g.swap(&[rm],a[i],r[i]);}
                for i in 0..k {g.swap(&[rm],u[i],v[i]);}
                if let Some(q)=sign {g.raw(rm,-1,q);}
                g.reverse(|g|pack(g,true));
            })));
        } else {
        // Step 3A: Combined q = 1 pre-step for (1,0) and (0,1) in ONE pass!
        // Uses rm to store bit (0 for (1,0), 1 for (0,1)) and sorts predicates by bit-width.
        {
            let (a, r_full, u_hi, v_hi) = (a.clone(), r_full.clone(), u_lo_hi.clone(), v_lo_hi.clone());
            blocks.push((3, Box::new(move |g| {
                let p_gt = |g: &mut W, tgt: i32| { g.lt(&[], &a, &r_full, tgt); };
                let p_2r = |g: &mut W, tgt: i32| {
                    g.op(&[r_full[m - 1]], tgt);
                    g.x(r_full[m - 1]);
                    g.lt(&[r_full[m - 1]], &r_full[..m - 1], &a[1..], tgt);
                    g.x(r_full[m - 1]);
                };
                let _p_uv = |g: &mut W, tgt: i32| {
                    g.x(tgt);
                    g.xs(&u_hi);
                    g.lt(&[], &v_hi, &u_hi, tgt);
                    g.xs(&u_hi);
                };
                // The comparison predicates do not read the exchange triple.
                // Retain its quadratic basis throughout the dirty Gray cycle.
                let shear = |g: &mut W| {
                    g.raw(p1, -1, rm);
                    g.raw(p1, -1, p0);
                    g.raw(rm, p0, p1);
                    g.x(p1);
                };
                shear(g);
                if k == 1 {
                    let d1 = g.y.pop().expect("2n1 q1k1 d1");
                    let d2 = g.y.pop().expect("2n1 q1k1 d2");
                    for _ in 0..2 {
                        g.op(&[d1, d2, p1], p0);
                        p_2r(g,d2);
                        g.op(&[d1, d2, p1], p0);
                        p_gt(g,d1);
                    }
                    g.y.push(d2);
                    g.y.push(d1);
                } else {
                    let d1 = g.y.pop().expect("2n1 q101 d1");
                    let d2 = g.y.pop().expect("2n1 q101 d2");
                    let d3 = g.y.pop().expect("2n1 q101 d3");
                    g.xs(&u_hi);
                    joint_read_2n1(g,&a,&r_full,&v_hi,&u_hi,d1,d2,true,
                        |g| g.op(&[d1,d2,d3,p1],p0), |g| p_2r(g,d3));
                    g.xs(&u_hi);
                    g.y.push(d3);
                    g.y.push(d2);
                    g.y.push(d1);
                }

                g.reverse(shear);

                g.xs(&[p0, p1]);
                let c = [p0, p1];
                g.reverse(|g| g.add(&c, &r_full, &a, None));
                if k >= 2 {
                    g.add(&c, &v_hi, &u_hi, None);
                }
                if min_ops_prims {
                    let mut pairs: Vec<(i32, i32)> = Vec::with_capacity(m + k - 1);
                    for j in 0..m { pairs.push((a[j], r_full[j])); }
                    for j in 0..k - 1 { pairs.push((u_hi[j], v_hi[j])); }
                    g.swap_pairs_refl_2(&c, &pairs);
                } else {
                    for j in 0..m { g.swap(&c, a[j], r_full[j]); }
                    for j in 0..k - 1 { g.swap(&c, u_hi[j], v_hi[j]); }
                }
                if let Some(sg) = sign { g.op(&c, sg); }
                g.xs(&[p0, p1]);

                // Exit: (0,0,0) -> (0,1,1) and (0,0,1) -> (1,1,1) via cf_grpb_exit(p1, p0, rm)!
                let d1 = g.y.pop().expect("2n1 q101 exit d1");
                let d2 = g.y.pop().expect("q1 exit second loan");
                band_read_2n1(g,&r_full,r_full.len(),d2,|g| {
                    cf_grpb_exit_2n1(g, &[d1,d2], p1,p0,rm);
                    g.lt(&[],&a,&r_full,d1);
                    cf_grpb_exit_2n1(g, &[d1,d2], p1,p0,rm);
                });
                g.y.push(d2);
                g.y.push(d1);
            })));
        }

        // Step 3B: q = 1 pre-step for (1,1) -> (1,0) (k >= 2, CX(p0,p1) single entry, sorted predicates, ~v_hi rev-add).
        if k >= 2 {
            let (a, r_full, u_hi, v_hi) = (a.clone(), r_full.clone(), u_lo_hi.clone(), v_lo_hi.clone());
            blocks.push((3, Box::new(move |g| {
                g.raw(p0, -1, p1);
                g.x(p1);
                let d1 = g.y.pop().expect("2n1 q111 d1");
                let d2 = g.y.pop().expect("2n1 q111 d2");
                let _p_gt = |g: &mut W, tgt: i32| { g.lt(&[], &a, &r_full, tgt); };
                let p_2r = |g: &mut W, ctl: &[i32], tgt: i32| {
                    g.op(&cat1(ctl, r_full[m - 1]), tgt);
                    g.x(r_full[m - 1]);
                    g.lt(&cat1(ctl, r_full[m - 1]), &r_full[..m - 1], &a[1..], tgt);
                    g.x(r_full[m - 1]);
                };
                let d3 = g.y.pop().expect("q111 outer carry");
                g.xs(&u_hi);
                g.x(rm);
                joint_read_2n1(g,&a,&r_full,&u_hi,&v_hi,d1,d2,false,
                    |g| g.op(&[d1,d2,d3,rm,p1],p0), |g| p_2r(g,&[],d3));
                g.x(rm);
                g.xs(&u_hi);
                g.y.push(d3);
                g.y.push(d2);
                g.y.push(d1);
                g.x(p1);
                g.raw(p0, -1, p1);

                g.xs(&[p0, p1]);
                let c = [p0, p1];
                g.op(&c, rm);
                g.reverse(|g| g.add(&c, &r_full, &a, None));
                // u_hi += v_hi + 1 mod 2^{k-1}  <==>  u_hi -= (~v_hi) mod 2^{k-1} (0 extra CCX!)
                g.xs(&v_hi);
                g.reverse(|g| g.add(&c, &v_hi, &u_hi, None));
                g.xs(&v_hi);
                if min_ops_prims {
                    let mut pairs: Vec<(i32, i32)> = Vec::with_capacity(m + k - 1);
                    for j in 0..m { pairs.push((a[j], r_full[j])); }
                    for j in 0..k - 1 { pairs.push((u_hi[j], v_hi[j])); }
                    g.swap_pairs_refl_2(&c, &pairs);
                } else {
                    for j in 0..m { g.swap(&c, a[j], r_full[j]); }
                    for j in 0..k - 1 { g.swap(&c, u_hi[j], v_hi[j]); }
                }
                if let Some(sg) = sign { g.op(&c, sg); }
                g.xs(&[p0, p1]);

                g.x(p1);
                select_read_2n1(g, &a, &r_full, p0, &[rm, p1], true);
                g.x(p1);
            })));
        }

        }
        // Step 4: Increasing-base sectors on r_sub (len m1)
        // base_r == 0 uses Group A/B; ALL base_r >= 1 use Single-Pass Main Sector (base_r == 1 uses carry = rm)!
        let mut sectors=build_sectors_2n1(m1);
        let pack=canonical && min_ops_prims && hoist_x && m1>=14 && m1<=126;
        // The packed band starts at m1=14. Even there the final
        // sector has room for the leased zero, address and tag.
        // In scaled_pack the terminal slots through r[7] stay
        // below the three high columns of the 15-bit word.
        let compact=pack && ((!all_gcd && no_prelude && sign.is_none()) || (scaled && k>=2));
        if pack {
            sectors.splice(2..4,[(2,2,1)]);
            if m1>72 { sectors[3]=(4,5,3); }
            if compact {
                let b=3+width_to_kind(m1-sectors[4].0);
                sectors[3]=(4,b-4,width_to_kind(b-4));
                sectors[4]=(b,m1-b,width_to_kind(m1-b));
            }
        }
        // A shorter fixed prefix leaves one fewer address slot.
        // Recover the tag at the first unused divisor column.
        let mut overlay=false;
        if compact || (pack && has_cache && !scaled && all_gcd) {
            let b=sectors[4].0-1;
            let bits=width_to_kind(m1-b);
            if b>=6 && b>=bits+1+usize::from(compact) {
                sectors[4]=(b,m1-b,bits);
                overlay=true;
            }
        }
        // The released q carries the high displacement bit.
        let squeeze=compact && !all_gcd && k>=2 && m>=15 && width_to_kind(m1-sectors[4].0+1)<=sectors[4].0-2;
        if squeeze {overlay=true;let b=sectors[4].0-1;sectors[4]=(b,m1-b,width_to_kind(m1-b));}
        // After band_pack the second parity slot is free on
        // live words. Put the high address bit there and use
        // retired-tree queries instead of caching parity groups.
        let narrow=overlay && has_cache && all_gcd && !scaled && k>=2 &&
            width_to_kind(m1-sectors[4].0+1)<sectors[4].0;
        if narrow {
            let b=sectors[4].0-1;
            sectors[4]=(b,m1-b,width_to_kind(m1-b));
        }
        // The last narrow grades need only the short layout.
        // At most seven columns fit its second band.
        let tiny=canonical && min_ops_prims && hoist_x && k>=2 && (6..=9).contains(&m1);
        if tiny {sectors=vec![(0,1,0),(1,2,1),(3,m1-3,if m1==7 {3}else{width_to_kind(m1-3)})];}
        let late=canonical && min_ops_prims && hoist_x && k>=2 && (10..=13).contains(&m1);
        if late {sectors=vec![(0,1,0),(1,2,1),(3,2,1),(5,m1-5,3)];}
        let merge=pack || tiny || late;
        if pack {
            let b=sectors[4].0;
            sectors.splice(1..4,[(1,2,1),(3,b-3,if b==7{3}else{width_to_kind(b-3)})]);
        }
        // With two clean wires the two short signed bands fit in
        // one pass. Use p1 and both cache slots as the address.
        // Below 39 columns the separate bands cost less in aggregate.
        let combine=overlay && count==2 && m1>=39 && all_gcd && !scaled;
        if combine {let b=sectors[3].0;assert!((6..=8).contains(&b));sectors.splice(1..3,[(1,b-1,3)]);}
        for (base_r, width, kind) in sectors {
            let fused=combine && base_r==1;
            let unsigned=!all_gcd && sign.is_none() && no_prelude;
            let joined=merge && (base_r==1 || base_r==3);
            let dense=squeeze && base_r+width==m1;
            let spare_addr=narrow && base_r+width==m1;
            let solo=dense || has_cache && (pack || late) && !scaled && !unsigned && base_r+width==m1 && kind>=3;
            let single=joined || solo;
            let six=fused || joined && width>=6;
            let short=joined;
            let tight=overlay && base_r+width==m1;
            let tag_idx=if tight || six {base_r}else{kind-usize::from(short)};
            // Four positions need two displacement bits. The
            // third slot is solely a running tag, so neither the
            // normalizer nor the output cycle needs a four-shift.
            let shifts=if short && width==4 {2}else{kind};
            let hi_idx = m1 - base_r;
            let lo_idx = hi_idx - width;
            let hi = (m1 - 1).min(base_r + width - 1);
            let lease=compact && lo_idx==0;
            let z=r_sub[m1.saturating_sub(2)]; let next=r_v[m+1];

            if canonical && base_r==0 && m>=5 && k>=2 {
                // Fold the two leading-band parity groups into one.
                // Advanced states have H=0. Reshuffle the exceptional
                // S=1,L=0 words first, then exchange three idle prefixes
                // with the active ones. The result has C=H=1.
                let (a,r_sub,u,v)=(a.clone(),r_sub.clone(),cat(&[p0],&u_lo_hi),cat(&[p1],&v_lo_hi));
                blocks.push((4,Box::new(move |g| {
                    let h=a[m-1];let l=a[m-2];let sp=r_sub[m-2];
                    let exchange=|g:&mut W| {
                        let bits=[c0,sp,h,l,rm,a[m-3],a[m-4],next];
                        exchange_word(g,&bits[..6],3,57);
                        exchange_word(g,&bits[..6],19,59);
                        for n in 0..4 {exchange_word(g,&bits,35+16*(n&1)+128*(n>>1),156+32*n);}
                        // (c0,sp,h) 011 <-> 100
                        g.raw(c0,-1,sp);g.raw(c0,-1,h);
                        g.raw(sp,h,c0);
                        g.raw(c0,-1,h);g.raw(c0,-1,sp);
                        g.x(h);g.op(&[sp,h,l],c0);g.x(h);
                    };
                    exchange(g);
                    // On c0=1 restore H from !sp and clear sp for q1.
                    g.raw(c0,-1,h);g.raw(c0,sp,h);
                    g.raw(c0,h,sp);g.raw(c0,-1,sp);
                    let c=&[c0];
                    g.dirty_digit_top1(c,&r_sub[..m-2],&a[1..],sp);
                    g.dirty_digit_top1(c,&r_sub[..m-2],&a[..m-1],h);
                    let ue=cat1(&u,rm);
                    g.reverse(|g|g.dirty_digit_top1(c,&v,&ue,h));
                    // The shift moves u[0] to the low output and
                    // brings h above rm. The output shift cancels it.
                    let upper=cat1(&ue[1..],h);
                    g.reverse(|g|g.dirty_digit_top1(c,&v,&upper,sp));
                    g.raw(c0,-1,sp);
                    for i in 0..m-1 {g.swap(c,a[i],r_sub[i]);}
                    for i in 0..u.len(){g.swap(c,u[i],v[i]);}
                    if let Some(sg)=sign{g.raw(c0,-1,sg);}
                    g.reverse(exchange);
                })));
                continue;
            }
            if base_r == 0 {
                // Group A (base_r == 0): (u0=1, v0=0) -> output (0, 1)
                {
                    let (a, r_sub, u_hi, v_hi, l_k, r_k) = (
                        a.clone(), r_sub.clone(), u_lo_hi.clone(), v_lo_hi.clone(), l_v.clone(), r_v.clone(),
                    );
                    blocks.push((4, Box::new(move |g| {
                        g.xs(&[p1, c0]);
                        a_entry_gt_b0_2n1(g, &[p1, c0, r_sub[m1 - 1]], &a, &r_sub, p0);
                        g.xs(&[p1, c0]);

                        g.xs(&[p0, p1]);
                        let c = [p0, p1];
                        if min_ops_prims && hoist_x { g.layout=Some(RelayRoute::new(n)); }
                        g.op(&c, r_sub[m1 - 1]);
                        g.dirty_digit_top1(&c, &r_sub[..m1 - 1], &a[1..m], r_sub[m1 - 1]);
                        g.dirty_digit_top1(&c, &r_sub[..m1 - 1], &a[..m1], a[m - 1]);
                        let mut u_ext_hi: V = Vec::with_capacity(k);
                        u_ext_hi.extend_from_slice(&u_hi);
                        u_ext_hi.push(rm);
                        let mac_h = hoist_x && k >= 2;
                        if mac_h { g.xs(&u_hi); }
                        g.reverse(|g| g.dirty_digit_top1_ex(&c, &v_hi, &u_ext_hi, a[m - 1], mac_h));
                        let mut arr = Vec::with_capacity(u_ext_hi.len() + 1);
                        arr.push(a[m - 1]);
                        for &q in u_ext_hi.iter().rev() { arr.push(q); }
                        if mac_h {
                            g.x(a[m - 1]); g.x(rm);
                            g.route_shift(&c, &arr, 1);
                            g.x(a[m - 1]); g.x(rm);
                        } else {
                            g.route_shift(&c, &arr, 1);
                        }
                        g.reverse(|g| g.dirty_digit_top1_ex(&c, &v_hi, &u_ext_hi, r_sub[m1 - 1], mac_h));
                        if mac_h { g.xs(&u_hi); }
                        g.op(&c, r_sub[m1 - 1]);

                        if min_ops_prims {
                            let mut pairs: Vec<(i32, i32)> = Vec::with_capacity(m1 + k);
                            for j in 0..m1 { pairs.push((l_k[j], r_k[j])); }
                            for j in 0..k - 1 { pairs.push((l_k[m + j], r_k[m + 1 + j])); }
                            pairs.push((rm, c0));
                            g.route_swaps(&c, &pairs);
                        } else {
                            for j in 0..m1 { g.swap(&c, l_k[j], r_k[j]); }
                            for j in 0..k - 1 { g.swap(&c, l_k[m + j], r_k[m + 1 + j]); }
                            g.swap(&c, rm, c0);
                        }
                        g.route_swaps(&c, &[(l_k[m1], rm)]);
                        g.route_shift(&c, &r_k[m..n], -1);
                        g.op(&c, l_k[m1]);
                        if let Some(route)=g.layout.take() { route.emit(g,&c,None); }
                        if let Some(sg) = sign { g.op(&c, sg); }
                        g.xs(&[p0, p1]);

                        g.x(p0);
                        p_exit_b0_2n1(g, &l_k, &r_k, m1, p1, &[p0]);
                        g.x(p0);
                    })));
                }

                // Group B (base_r == 0): (0,1)->(0,0,c0=0) and (1,1)->(0,0,c0=1), v0 = 1 constant
                {
                    let (a, r_sub, u_hi, v_hi, l_k, r_k) = (
                        a.clone(), r_sub.clone(), u_lo_hi.clone(), v_lo_hi.clone(), l_v.clone(), r_v.clone(),
                    );
                    blocks.push((5, Box::new(move |g| {
                        // In the entry basis only p1 changes. Send the
                        // comparison to its destination without a dirty copy.
                        let enter = |g: &mut W| {
                            g.raw(p0,-1,c0);
                            g.raw(c0,p1,p0);
                            g.x(p0);
                        };
                        enter(g);
                        a_entry_gt_b0_2n1(g, &[p0, r_sub[m1-1]], &a, &r_sub, p1);
                        g.reverse(enter);
                        g.xs(&[p0, p1]);
                        let c = [p0, p1];
                        if min_ops_prims && hoist_x { g.layout=Some(RelayRoute::new(n)); }

                        g.op(&c, r_sub[m1 - 1]);
                        g.dirty_digit_top1(&c, &r_sub[..m1 - 1], &a[1..m], r_sub[m1 - 1]);
                        g.dirty_digit_top1(&c, &r_sub[..m1 - 1], &a[..m1], a[m - 1]);
                        let mut u_lo_b: V = Vec::with_capacity(k);
                        u_lo_b.push(c0);
                        u_lo_b.extend_from_slice(&u_hi);
                        let mut u_ext_b: V = Vec::with_capacity(k + 1);
                        u_ext_b.extend_from_slice(&u_lo_b);
                        u_ext_b.push(rm);
                        let mac_h = hoist_x;
                        if mac_h { g.xs(&u_lo_b); }
                        g.reverse(|g| g.dirty_digit_top1_lsb1_ex(&c, &v_hi, &u_ext_b, a[m - 1], mac_h));
                        let mut arr = Vec::with_capacity(u_ext_b.len() + 1);
                        arr.push(a[m - 1]);
                        for &q in u_ext_b.iter().rev() { arr.push(q); }
                        if mac_h {
                            g.x(a[m - 1]); g.x(rm);
                            g.route_shift(&c, &arr, 1);
                            g.x(a[m - 1]); g.x(rm);
                        } else {
                            g.route_shift(&c, &arr, 1);
                        }
                        g.reverse(|g| g.dirty_digit_top1_lsb1_ex(&c, &v_hi, &u_ext_b, r_sub[m1 - 1], mac_h));
                        if mac_h { g.xs(&u_lo_b); }
                        g.op(&c, r_sub[m1 - 1]);

                        if min_ops_prims {
                            let mut pairs: Vec<(i32, i32)> = Vec::with_capacity(m1 + k);
                            for j in 0..m1 { pairs.push((l_k[j], r_k[j])); }
                            pairs.push((l_k[m1], rm));
                            for j in 0..k - 1 { pairs.push((l_k[m + j], r_k[m + 1 + j])); }
                            g.route_swaps(&c, &pairs);
                        } else {
                            for j in 0..m1 { g.swap(&c, l_k[j], r_k[j]); }
                            g.route_swaps(&c, &[(l_k[m1], rm)]);
                            for j in 0..k - 1 { g.swap(&c, l_k[m + j], r_k[m + 1 + j]); }
                        }
                        let mut r_rot = Vec::with_capacity(k + 1);
                        r_rot.extend_from_slice(&r_k[m..n]);
                        r_rot.push(c0);
                        g.route_shift(&c, &r_rot, -1);
                        g.route_swaps(&c, &[(l_k[m1], c0)]);
                        if let Some(route)=g.layout.take() { route.emit(g,&c,None); }
                        if let Some(sg) = sign { g.op(&c, sg); }
                        g.xs(&[p0, p1]);

                        g.x(p1);
                        p_exit_b0_2n1(g, &l_k, &r_k, m1, p0, &[p1]);
                        g.x(p1);
                        p_exit_b0_2n1(g, &l_k, &r_k, m1, p1, &[p0]);
                        g.xs(&[p0, p1]);
                        g.op(&[p0, p1], l_k[m1]);
                        g.xs(&[p0, p1]);
                        g.x(p1);
                        p_exit_b0_2n1(g, &l_k, &r_k, m1, p0, &[p1]);
                        g.x(p1);
                    })));
                }
            } else {
                // SINGLE-PASS MAIN SECTORS FOR ALL base_r >= 1 (base_r == 1 uses carry = rm at i_rel = 0)!
                let sp = r_sub[m1 - 1];
                let sp_rot = r_sub[base_r - 1];
                let mut u_lo_s: V = Vec::with_capacity(k);
                u_lo_s.push(c0);
                u_lo_s.extend_from_slice(&u_lo_hi);
                let mut v_lo_s: V = Vec::with_capacity(k);
                v_lo_s.push(sp_rot);
                v_lo_s.extend_from_slice(&v_lo_hi);
                let mut u_ext_s: V = Vec::with_capacity(k + 1);
                u_ext_s.extend_from_slice(&u_lo_s);
                u_ext_s.push(rm);

                let div_hoist = hoist_x && hi > 0 && m1 >= 2;
                let mac_hoist = hoist_x;

                let addr=if dense || spare_addr {cat1(&r_sub[..kind-1],p1)}else if fused {vec![p1,898,899]}else if joined {cat1(&r_sub[..base_r-1],p1)}else{r_sub.clone()};
                let first=blocks.len();
                // Entry + normalize + top digits
                {
                    let (a, r_sub, addr) = (a.clone(), r_sub.clone(), addr.clone());
                    blocks.push((6, Box::new(move |g| {
                        if base_r == 1 && !joined {
                            // base_r == 1: B_entry = r_sub[m1 - 2] (1 wire, 0 match_band!)
                            let d1 = g.y.pop().expect("2n1 b1 entry");
                            cf_zero_by_2n1(g,p0,p1,c0,sp, |g,tap| {
                                if m >= 5 {
                                    let ctl = [a[m-1],a[m-2],a[m-3]];
                                    tap(g,d1,r_sub[m1-2]);
                                    g.xs(&ctl[..2]);
                                    let prep = |g: &mut W| {
                                        g.x(d1);
                                        g.op(&ctl[..2],d1);
                                        let k = m-4;
                                        g.xs(&r_sub[..=k]);
                                        for i in 1..=k { g.raw(a[i],-1,r_sub[i]); }
                                        g.op(&cat1(&ctl,a[k]),d1);
                                        for i in (1..k).rev() { g.raw(a[i],-1,a[i+1]); }
                                        for i in 0..k { g.raw(r_sub[i],a[i],a[i+1]); }
                                        g.op(&cat(&ctl,&[r_sub[k],a[k]]),d1);
                                    };
                                    prep(g);
                                    tap(g,d1,r_sub[m1-2]);
                                    g.reverse(prep);
                                    g.xs(&ctl[..2]);
                                } else {
                                    for _ in 0..2 {
                                        tap(g,d1,r_sub[m1-2]);
                                        a_entry_gt_b1_2n1(g,&[],&a,&r_sub,d1);
                                    }
                                }
                            });
                            g.y.push(d1);
                        } else {
                            // base_r >= 2: shared predicate cycle
                            let d1 = g.y.pop().expect("2n1 main entry d1");
                            let d2 = g.y.pop().expect("2n1 main entry d2");
                            // Gray cycle over both dirty bits. The four products
                            // XOR to A & B; each predicate runs only twice.
                            cf_zero_by_2n1(g,p0,p1,c0,sp, |g,tap| {
                                if count>0 && lo_idx==0 && hi_idx>=40 && m1>=hi_idx+5 {
                                    entry_words(g,p0,p1,900-count as i32,&a,&r_sub[..m1-1],hi_idx);
                                    return;
                                }
                                entry_pair_2n1(g,&a,&r_sub,lo_idx,d1,|g,compare| {
                                    band_read_2n1(g,&r_sub[lo_idx..m1-1],hi_idx-lo_idx,d2,|g| {
                                        tap(g,d1,d2);
                                        compare(g);
                                        tap(g,d1,d2);
                                    });
                                });
                            });
                            g.y.push(d2);
                            g.y.push(d1);
                        }

                        g.xs(&[p0, p1]);
                        let pair=[p0,p1];let c=if single {&pair[..1]}else{&pair[..]};

                        if fused {g.cache=0; g.mark_clean_flip(898); g.mark_clean_flip(899);}
                        if single && !dense {band_pack(g,&a,&cat1(&r_sub,c0),p0,p1,unsigned);}
                        if lease {
                            assert!(base_r>=kind+3-usize::from(tight)-usize::from(dense));
                            if dense {dense_pack(g,&pair,&a,&cat1(&r_sub,c0),rm,z);}else if scaled {scaled_pack(g,&pair,&a,&cat1(&r_sub,c0),rm,next,z);}else{idle_pack(g,&pair,&a,&cat1(&r_sub,c0),rm,z);}
                            g.mark_clean_flip(z);
                            g.cache=1;
                        }
                        if min_ops_prims && hoist_x { g.layout=Some(RelayRoute::new(n)); }
                        g.route_shift(&pair, &r_sub, base_r as i64);
                        if kind >= 1 {
                            if short || tight { band_norm(g,c,&r_sub,base_r,&addr[..shifts]); } else { emit_norm_r_2n2(g, c, &r_sub, base_r, kind, false); }
                        }
                        g.op(c, r_sub[m1 - 1]);
                        g.dirty_digit_top1(c, &r_sub[base_r..m1 - 1], &a[1 + base_r..m], r_sub[m1 - 1]);
                        if div_hoist {
                            g.xs(&a[0..m1 - 1]);
                            g.dirty_digit_top1_ex(c, &r_sub[base_r..m1 - 1], &a[base_r..m1], a[m - 1], true);
                        } else {
                            g.dirty_digit_top1(c, &r_sub[base_r..m1 - 1], &a[base_r..m1], a[m - 1]);
                        }
                    })));
                }

                // Division loop i_rel = 0..hi
                // On the constant-control prefix, route labels and materialize
                // once. On a long tagged suffix, pay just a Fredkin per pair.
                let prefix = base_r.min(hi);
                let fast = min_ops_prims && hoist_x;
                let relax = (!joined || fused || !has_cache && width>=4) && fast && kind > 0 && hi >= base_r + 3;
                // Split the shrinking rotation into blocks. Each
                // complete block ahead of the cursor advances by a
                // virtual right shift. Only its outgoing tail has
                // to participate in the physical rotation.
                // For a block of length B beginning at offset j,
                // j*(B-1) swaps disappear. Charge both endpoint
                // rotations before accepting an aligned block.
                let mirror=relax && hi==m1-1 && hi-prefix>=48 && canonical && (has_cache || lease);
                let striped = relax && hi==m1-1 && hi-prefix>=14 && !mirror;
                let len=m1-prefix;
                let mut choice=vec![1usize;len];
                let mut gain=vec![0usize;len+1];
                if striped {
                    for j in (1..len).rev() {
                        gain[j]=gain[j+1];
                        for bit in 1..=kind.min(5) {
                            let size=1usize<<bit;
                            if j%size!=0 || j+size>len {break;}
                            let cost=if canonical && (has_cache || lease) {
                                2*(size*bit-size+1)+4*bit
                            }else{4*(size*bit-size+1)+8*bit};
                            let value=(j*(size-1)+gain[j+size]).saturating_sub(cost);
                            if value>gain[j] { gain[j]=value; choice[j]=size; }
                        }
                    }
                }
                let mut strips=Vec::new();
                let mut at=0;
                while at<len {
                    let size=choice[at];
                    strips.push((prefix+at,size));
                    at+=size;
                }
                let mut div_route = RelayRoute::new(n);
                let mut div_fix = RelayRoute::new(n);
                if relax {
                    // Desired off-sector action is one X per retired digit.
                    for &q in &a[base_r..hi] { div_fix.x(q); }
                }
                let mut tg_pos: Vec<usize> = (0..kind).map(|b| 1 + b).collect();
                for i_rel in 0..hi {
                    let do_swap = !short && !tight && i_rel >= 1 && i_rel <= kind;
                    if do_swap { tg_pos[i_rel - 1] = i_rel - 1; }
                    let tg_snap = tg_pos.clone();
                    let virtual_shift = fast && i_rel < prefix;
                    if virtual_shift {
                        div_route.rotate(&a[i_rel..m1]);
                    } else if relax {
                        div_fix.rotate(&a[i_rel..m1]);
                        div_fix.x(a[m1 - 1]);
                    }
                    let physical: V = if virtual_shift {
                        a[..m1].iter().map(|&q| div_route.at(q)).collect()
                    } else { Vec::new() };
                    let mut frame = a.clone();
                    let mut ring = Vec::new();
                    if mirror && !virtual_shift {
                        frame[i_rel]=a[m1-1-(i_rel-prefix)];
                        frame[i_rel+1..m1].copy_from_slice(&a[prefix..m1-1-(i_rel-prefix)]);
                    }
                    if striped && !virtual_shift {
                        for &(k,size) in &strips {
                            if k>i_rel {
                                frame[k..k+size].rotate_right((i_rel+1-prefix)%size);
                                ring.push(frame[k]);
                            } else if i_rel<k+size {
                                ring.extend_from_slice(&a[i_rel..k+size]);
                            }
                        }
                    }
                    let stripes = strips.clone();
                    let query=cat1(&addr[..kind],r_sub[tag_idx]);
                    let (a, r_sub, addr) = (a.clone(), r_sub.clone(), addr.clone());
                    blocks.push((7, Box::new(move |g| {
                        let pair=[p0,p1];let c=if single {&pair[..1]}else{&pair[..]};
                        if do_swap { g.route_swaps(&pair, &[(r_sub[i_rel], r_sub[i_rel - 1])]); }
                        if !short && kind >= 1 && i_rel == base_r {
                            if tight {tail_alias(g,c,&addr[..kind],r_sub[tag_idx],hi-base_r);}
                            g.op(c,r_sub[tag_idx]);
                        }
                        if striped && i_rel>=prefix {
                            // The tag changes at most once. The initial
                            // disabled run is prepaid, and the disabled
                            // suffix is settled at each block boundary.
                            // Equal endpoints cancel for any address.
                            let tag=r_sub[tag_idx];
                            if i_rel==prefix {g.x(a[m1-1]);}
                            let settle=|g:&mut W,k:usize,stripe:usize,dir:i64| {
                                g.x(tag);
                                for j in 0..stripe.trailing_zeros() as usize {
                                    g.rot(&[tag,addr[j]],&a[k..k+stripe],dir*(1i64<<j));
                                }
                                g.x(tag);
                            };
                            for &(k,size) in &stripes {
                                if size==1 {continue;}
                                if i_rel==prefix { settle(g,k,size,-1); }
                                if i_rel==k { settle(g,k,size,1); }
                            }
                        }
                        if kind >= 1 && i_rel >= base_r {
                            if six { sixth(g,c,&addr,r_sub[base_r],i_rel-base_r,false); } else if short { short_tag(g,c,&addr,kind,i_rel-base_r); } else if solo && !dense && !spare_addr {band_query(g,p0,p1,&query,kind,i_rel - base_r,hi-base_r,mirror);} else if fast && kind>=2 { if tight && (lease || spare_addr) && hi-base_r>=16 {retired_tree(g,c,&query,kind,i_rel-base_r,hi-base_r,&r_sub[base_r+1..],mirror);} else if tight && (lease || spare_addr) {page_query(g,c,&query,kind,i_rel - base_r,hi-base_r,r_sub[base_r+1],mirror);} else {scan_tag(g,&pair,&query,kind,i_rel - base_r,hi-base_r);} }
                            else { eq_tag_2n2(g, c, &r_sub, &tg_snap, i_rel - base_r, kind); }
                        }
                        let en: V = if kind == 0 || i_rel < base_r {
                            c.to_vec()
                        } else if solo { vec![p0,r_sub[tag_idx]] } else if joined {
                            vec![p0,if six {r_sub[base_r]}else{addr[tag_idx]}]
                        } else {
                            vec![p0, p1, r_sub[tag_idx]]
                        };
                        if fast {
                            // Commute the trailing swap through the digit:
                            // carry is now fixed and the digit acts on a[i].
                            let start = base_r.max(i_rel + 1);
                            let w = if virtual_shift { &physical } else { &frame };
                            if virtual_shift {
                                g.op(c, w[m1 - 1]);
                                g.x(a[i_rel]);
                                g.op(c, a[i_rel]);
                            } else if mirror {
                                g.x(w[m1-1]);
                            } else if striped {
                                g.rot(&en[en.len()-1..],&ring,1);
                                g.x(a[i_rel]);
                                g.x(frame[m1-1]);
                            } else {
                                g.x(a[m1 - 1]);
                                g.rot(if relax { &en[en.len()-1..] } else { &en }, &a[i_rel..m1], 1);
                                g.x(a[m1 - 1]);
                                g.x(a[i_rel]);
                            }
                            g.paired_digit(&en, &r_sub[start..m1 - 1], &w[start..m1], w[i_rel], true, (striped || mirror) && i_rel>=prefix && i_rel+4<=m1 && k>=2 && g.cache==1);
                            if striped && !virtual_shift && i_rel+1<hi {g.x(frame[m1-1]);}
                            return;
                        }
                        let carry = if i_rel == base_r - 1 { rm } else { r_sub[i_rel] };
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
                        if div_hoist { g.x(a[i_rel]); }
                        if min_ops_prims {
                            g.swap(&en, carry, a[i_rel]);
                        } else {
                            g.op(&cat1(&en, carry), a[i_rel]);
                            g.op(&cat1(&en, a[i_rel]), carry);
                        }
                    })));
                    if virtual_shift && i_rel + 1 == prefix {
                        let route = std::mem::replace(&mut div_route, RelayRoute::new(n));
                        let pending = l_v[prefix..m1-1].to_vec();
                        blocks.push((7, Box::new(move |g| g.route_perm(&[p0,if single{p0}else{p1}], &route, &pending))));
                    }
                }
                if relax && !mirror {
                    let tag = if short && !six {addr[tag_idx]}else{r_sub[tag_idx]};
                    blocks.push((7, Box::new(move |g| {
                        g.reverse(|g| div_fix.emit(g, &[p0,if single{p0}else{p1}], Some(tag)));
                    })));
                }

                if div_hoist && hi < m1 - 1 {
                    let a = a.clone();
                    blocks.push((7, Box::new(move |g| { g.xs(&a[hi..m1 - 1]); })));
                }
                if !min_ops_prims && kind >= 1 && hi > base_r {
                    let (r_sub, tg_snap) = (r_sub.clone(), tg_pos.clone());
                    blocks.push((7, Box::new(move |g| {
                        eq_tag_2n2(g, &[p0, p1], &r_sub, &tg_snap, hi - base_r, kind);
                    })));
                }
                if mac_hoist {
                    let u_lo_h = u_lo_s.clone();
                    blocks.push((8, Box::new(move |g| { g.xs(&u_lo_h); })));
                }

                // MAC loop i_rel = (0..hi).rev()
                let mut a=a.clone();
                if mirror {a[prefix..m1].reverse();}
                let mut mac_route = RelayRoute::new(n);
                let mut mac_fix = RelayRoute::new(n);
                let mac_tag = if short && !six {addr[tag_idx]}else{r_sub[tag_idx]};
                // In the tagged MAC suffix, the tag changes at most
                // once. In reverse order its two runs have lengths D-t
                // and t, where t is the address. Give an inactive run
                // its inverse shift at the end adjacent to that run.
                // If t>=D the two tags agree, so excess shifts cancel.
                // The old off-sector permutation is still repaid below.
                let span = hi - prefix;
                // With a zero cache each address rotation is one Fredkin
                // per transposition. Exclude short bands whose address
                // wires live outside r_sub.
                let cheap_ring=canonical && (has_cache || lease) && !short;
                let circular = relax && k>=4 && span > if cheap_ring {kind+2}else{4*kind+4};
                // With the sector guard on the head exchange the
                // disabled ring needs no rotation or tail permutation.
                let guarded=circular && cheap_ring && single && span<120;
                for i_rel in (0..hi).rev() {
                    let virtual_shift = fast && i_rel < prefix;
                    let physical: V = if virtual_shift {
                        u_ext_s.iter().map(|&q| mac_route.at(q)).collect()
                    } else if circular {
                        let mut v = u_ext_s.clone();
                        // Start the logical ring one full run back. The two
                        // opposite endpoint rotations now cancel by relabeling.
                        let bias=if guarded {k+1-span%(k+1)}else{0};
                        v.rotate_left((hi-1-i_rel+bias) % (k+1));
                        v
                    } else { Vec::new() };
                    if virtual_shift || relax {
                        let arr: V = std::iter::once(a[i_rel]).chain(u_ext_s.iter().rev().copied()).collect();
                        if virtual_shift {
                            mac_route.rotate(&arr);
                        } else {
                            mac_fix.x(a[i_rel]); mac_fix.x(rm);
                            mac_fix.rotate(&arr);
                            mac_fix.x(a[i_rel]); mac_fix.x(rm);
                        }
                    }
                    let query=cat1(&addr[..kind],r_sub[tag_idx]);
                    let addr=addr.clone();
                    let (a, r_sub, v_lo_s, u_ext_s, tg_snap) = (
                        a.clone(), r_sub.clone(), v_lo_s.clone(), u_ext_s.clone(), tg_pos.clone(),
                    );
                    blocks.push((8, Box::new(move |g| {
                        let pair=[p0,p1];let c=if single {&pair[..1]}else{&pair[..]};
                        if kind >= 1 && i_rel >= base_r && (!min_ops_prims || i_rel + 1 < hi) {
                            if six { sixth(g,c,&addr,r_sub[base_r],i_rel+1-base_r,true); } else if short { short_tag(g,c,&addr,kind,i_rel+1-base_r); } else if solo && !dense && !spare_addr {group_tag(g,p0,p1,&query,kind,2*(hi-base_r)-1-(i_rel+1-base_r),hi-base_r);} else if fast && kind>=2 { if tight && (lease || spare_addr) && hi-base_r>=16 {retired_tree(g,c,&query,kind,2*(hi-base_r)-1-(i_rel+1-base_r),hi-base_r,&r_sub[base_r+1..],guarded);} else if tight && (lease || spare_addr) {retired_tag(g,c,&query,kind,2*(hi-base_r)-1-(i_rel+1-base_r),hi-base_r,r_sub[base_r+1]);} else {scan_tag(g,&pair,&query,kind,2*(hi-base_r)-1-(i_rel+1-base_r),hi-base_r);} }
                            else { eq_tag_2n2(g, c, &r_sub, &tg_snap, i_rel + 1 - base_r, kind); }
                        }
                        let en: V = if kind == 0 || i_rel < base_r {
                            c.to_vec()
                        } else if solo { vec![p0,r_sub[tag_idx]] } else if joined {
                            vec![p0,if six {r_sub[base_r]}else{addr[tag_idx]}]
                        } else {
                            vec![p0, p1, r_sub[tag_idx]]
                        };
                        if virtual_shift {
                            g.reverse(|g| g.paired_digit(&en, &v_lo_s, &physical, a[i_rel], true, (striped || mirror) && i_rel>=prefix && i_rel+4<=m1 && k>=2 && g.cache==1));
                            // Xs on old a[i] and new rm cancel.
                            g.op(c, physical[0]);
                            g.op(c, physical[k]);
                            return;
                        }
                        if circular {
                            // Conjugate the entire run by X(rm). Each
                            // digit sees the ordinary top value. The
                            // remaining rotation is an exchange with
                            // the head followed by a virtual left shift.
                            if i_rel == hi-1 {
                                g.x(rm);
                                g.x(mac_tag);
                                if canonical && (has_cache || lease) {
                                    // The full-span address already gives zero
                                    // net shift, including when the tag stays set.
                                    let gate=c.to_vec();
                                    for j in 0..kind {
                                        g.rot(&cat1(&gate,addr[j]),&u_ext_s,-(1i64<<j));
                                    }
                                    if !guarded {g.rot(&gate,&u_ext_s,span as i64);}
                                } else {
                                    for j in 0..kind {
                                        g.rot(&[mac_tag,addr[j]],&u_ext_s,-(1i64<<j));
                                    }
                                    g.rot(&[mac_tag],&u_ext_s,span as i64);
                                }
                                g.x(mac_tag);
                            }
                            g.x(physical[k]);
                            g.reverse(|g| g.paired_digit(&en, &v_lo_s, &physical, a[i_rel], true, (striped || mirror) && i_rel>=prefix && i_rel+4<=m1 && k>=2 && g.cache==1));
                            g.x(physical[k]);
                            g.x(a[i_rel]);
                            g.swap(if guarded {&en}else{std::slice::from_ref(&mac_tag)},a[i_rel],physical[0]);
                            g.x(a[i_rel]);
                        } else {
                            g.reverse(|g| g.paired_digit(&en, &v_lo_s, &u_ext_s, a[i_rel], mac_hoist, (striped || mirror) && i_rel>=prefix && i_rel+4<=m1 && k>=2 && g.cache==1));
                            let mut arr = Vec::with_capacity(u_ext_s.len() + 1);
                            arr.push(a[i_rel]);
                            for &q in u_ext_s.iter().rev() { arr.push(q); }
                            if mac_hoist {
                                g.x(a[i_rel]); g.x(rm);
                                g.rot(if relax { &en[en.len()-1..] } else { &en }, &arr, 1);
                                g.x(a[i_rel]); g.x(rm);
                            } else {
                                g.rot(&en, &arr, 1);
                            }
                        }
                        if kind >= 1 && i_rel == base_r {
                            if six { sixth(g,c,&addr,r_sub[base_r],0,true); } else if short { short_tag(g,c,&addr,kind,0); } else if solo && !dense && !spare_addr {group_tag(g,p0,p1,&query,kind,2*(hi-base_r)-1,hi-base_r);} else if fast && kind>=2 { if dense || spare_addr {g.zer(c,&addr[..kind],r_sub[tag_idx]);}else{scan_tag(g,&pair,&query,kind,2*(hi-base_r)-1,hi-base_r);} }
                            else { eq_tag_2n2(g, c, &r_sub, &tg_snap, 0, kind); }
                            if circular {
                                if canonical && (has_cache || lease) {
                                    if !guarded {g.rot(&[mac_tag],&u_ext_s,-(span as i64));}
                                    else if tight {
                                        // Zero displacement with a set low divisor
                                        // bit borrowed the full-span code. Its tag
                                        // stays low throughout. Repay the code here.
                                        g.x(mac_tag);
                                        g.rot(&cat1(c,mac_tag),&u_ext_s,span as i64);
                                        g.x(mac_tag);
                                    }
                                } else {
                                    g.x(mac_tag);
                                    g.rot(&[],&u_ext_s,-(span as i64));
                                    for j in 0..kind {
                                        g.rot(&[mac_tag,addr[j]],&u_ext_s,1i64<<j);
                                    }
                                    g.x(mac_tag);
                                }
                                g.x(rm);
                            }
                            if !short {
                                g.op(c,r_sub[tag_idx]);
                                if tight {tail_alias(g,c,&addr[..kind],r_sub[tag_idx],hi-base_r);}
                            }
                        }
                    })));
                    if relax && !guarded && i_rel == base_r {
                        let fix = std::mem::replace(&mut mac_fix, RelayRoute::new(n));
                        blocks.push((8, Box::new(move |g| {
                            g.reverse(|g| fix.emit(g, &[p0,if single{p0}else{p1}], Some(mac_tag)));
                        })));
                    }
                }
                if fast && prefix > 0 {
                    let pending = u_lo_s.clone();
                    blocks.push((8, Box::new(move |g| g.route_perm(&[p0,if single{p0}else{p1}], &mac_route, &pending))));
                }

                if mirror {
                    a[prefix..m1].reverse();
                }
                // Final 2 MAC digits + undo tg swaps + W_cyc rotate + un-norm + S1 + S2 + S3
                {
                    let tg_undo_max = if !short && !tight && hi > 0 { kind.min(hi - 1) } else { 0 };
                    let (a, r_sub, v_lo_s, u_ext_s, u_lo_h, l_k, r_k) = (
                        a.clone(), r_sub.clone(), v_lo_s.clone(), u_ext_s.clone(), u_lo_s.clone(), l_v.clone(), r_v.clone(),
                    );
                    blocks.push((9, Box::new(move |g| {
                        let pair=[p0,p1];let c=if single {&pair[..1]}else{&pair[..]};
                        g.reverse(|g| g.dirty_digit_top1_ex(c, &v_lo_s, &u_ext_s, a[m - 1], mac_hoist));
                        let mut arr = Vec::with_capacity(u_ext_s.len() + 1);
                        arr.push(a[m - 1]);
                        for &q in u_ext_s.iter().rev() { arr.push(q); }
                        if mac_hoist {
                            g.x(a[m - 1]); g.x(rm);
                            g.route_shift(&pair, &arr, 1);
                            g.x(a[m - 1]); g.x(rm);
                        } else {
                            g.route_shift(&pair, &arr, 1);
                        }
                        g.reverse(|g| g.dirty_digit_top1_ex(c, &v_lo_s, &u_ext_s, r_sub[m1 - 1], mac_hoist));
                        if mac_hoist { g.xs(&u_lo_h); }
                        g.op(c, r_sub[m1 - 1]);

                        for i_rel in (1..=tg_undo_max).rev() {
                            g.route_swaps(&pair, &[(r_sub[i_rel - 1], r_sub[i_rel])]);
                        }

                        let mut w_cyc = Vec::with_capacity(n + 1);
                        w_cyc.extend_from_slice(&a[..m1]);
                        w_cyc.push(rm);
                        w_cyc.extend_from_slice(&l_k[m..n - 1]);
                        w_cyc.push(c0);
                        w_cyc.push(a[m - 1]);
                        g.route_shift(&pair, &w_cyc, -(base_r as i64));
                        if mirror {
                            reflect_cycle(g,c,&w_cyc,if tight {&addr[..kind]}else{&r_sub[1..1+kind]},m1-prefix);
                        } else {
                            // One dirty predicate drives all the shifts. On its
                            // set branch conjugate the complementary sum by
                            // reflections at the full displacement and zero.
                            if g.cache==0 && shifts>=2 && m1>base_r+(1<<(shifts-1)) {
                                let d=g.y.pop().unwrap();
                                let n=w_cyc.len();
                                let reflect=|g:&mut W,p:usize| {
                                    for i in 0..n {
                                        let j=(p+n-i)%n;
                                        if i<j {g.swap(&[d],w_cyc[i],w_cyc[j]);}
                                    }
                                };
                                reflect(g,(1<<shifts)-1);
                                for b in 0..shifts {
                                    let controls=cat1(c,addr[usize::from(!short && !tight)+b]);
                                    g.op(&controls,d);
                                    g.rot_old(&[d],&w_cyc,-(1i64<<b));
                                    g.op(&controls,d);
                                }
                                reflect(g,0);
                                g.y.push(d);
                            } else {
                                for b in 0..shifts {
                                    let sh = 1usize << b;
                                    if base_r + sh < m1 {
                                        g.rot(&cat1(c, addr[usize::from(!short && !tight) + b]), &w_cyc, -(sh as i64));
                                    }
                                }

                            }
                        }
                        if kind >= 1 {
                            if short || tight { g.reverse(|g| band_norm(g,c,&r_sub,base_r,&addr[..shifts])); } else { emit_norm_r_2n2(g, c, &r_sub, base_r, kind, true); }
                        }
                        g.route_shift(&pair, &r_sub, -(base_r as i64));

                        if min_ops_prims {
                            let mut pairs: Vec<(i32, i32)> = Vec::with_capacity(m1 + k);
                            for j in 0..m1 { pairs.push((l_k[j], r_k[j])); }
                            pairs.push((l_k[m1], rm));
                            for j in 0..k - 1 { pairs.push((l_k[m + j], r_k[m + 1 + j])); }
                            g.route_swaps(&pair, &pairs);
                        } else {
                            for j in 0..m1 { g.swap(c, l_k[j], r_k[j]); }
                            g.swap(c, l_k[m1], rm);
                            for j in 0..k - 1 { g.swap(c, l_k[m + j], r_k[m + 1 + j]); }
                        }
                        let mut r_rot = Vec::with_capacity(k + 1);
                        r_rot.extend_from_slice(&r_k[m..n]);
                        r_rot.push(c0);
                        g.route_shift(&pair, &r_rot, -1);
                        g.route_swaps(&pair, &[(l_k[m1], c0)]);
                        if let Some(mut route)=g.layout.take() {
                            assert_eq!((route.at(p0),route.at(p1)),(p0,p1));
                            if lease {
                                // Remove the physical zero from its cycle.
                                // All other edges can still use it as control.
                                let i=z as usize;
                                let j=route.src.iter().position(|&x|x==z).unwrap();
                                assert!(!route.flip.iter().any(|&x|x));
                                route.src.swap(i,j);
                                if dense {band_route(g,&route,p0);}else{route.emit(g,&pair,None);}
                                g.cache=0;
                                g.mark_clean_flip(z);
                                if i!=j {g.swap(c,z,j as i32);}
                            } else if single {band_route(g,&route,p0);}else{route.emit(g,&pair,None);}
                        } else if lease {g.cache=0; g.mark_clean_flip(z);}
                        if lease {
                            let aa=&l_k[..m];
                            g.reverse(|g|if dense {dense_pack(g,&pair,aa,&r_k[..m],rm,z);}else if scaled {scaled_pack(g,&pair,aa,&r_k[..m],rm,next,z);}else{idle_pack(g,&pair,aa,&r_k[..m],rm,z);});
                        }
                        if single && !dense {g.reverse(|g|band_pack(g,&l_k[..m],&r_k[..m],p0,p1,unsigned));}
                        if fused {g.mark_clean_flip(899); g.mark_clean_flip(898); g.cache=2;}
                        if let Some(sg) = sign { g.op(&pair, sg); }
                        g.xs(&[p0, p1]);

                        // Step S3: 4x Exit via G; F(p0, p1, x_w, y_w); G!
                        let x_w = l_k[m1 - 1];
                        let y_w = l_k[m1];
                        let apply_g = |g: &mut W| {
                            g.x(x_w);
                            g.op(&[x_w], y_w);
                            g.xs(&[p0, p1]);
                            g.op(&[x_w, p0, p1], y_w);
                            g.xs(&[p0, p1]);
                            g.x(x_w);
                        };
                        apply_g(g);
                        let r_nz_lo = lo_idx + 1;
                        if base_r == 1 && !joined {
                            let d1 = g.y.pop().expect("2n1 b1 exit");
                            cf_zero_by_2n1(g,p0,p1,x_w,y_w, |g,tap| {
                                for _ in 0..2 {
                                    tap(g,d1,l_k[m1 - 2]);
                                    g.zer(&[], &r_k[r_nz_lo..m], d1); g.x(d1);
                                }
                            });
                            g.y.push(d1);
                        } else {
                            let d1 = g.y.pop().expect("2n1 main exit d1");
                            let d2 = g.y.pop().expect("2n1 main exit d2");
                            // Gray cycle over both dirty bits. The four products
                            // XOR to A & B; each predicate runs only twice.
                            cf_zero_by_2n1(g,p0,p1,x_w,y_w, |g,tap| {
                                let word = &r_k[r_nz_lo..m];
                                let band = &l_k[lo_idx..m1-1];
                                let width = hi_idx-lo_idx;
                                if count>0 && width>=24 && band.len()>=width+2 && word.len()>=4 {
                                    exit_words(g,p0,p1,900-count as i32,band,width,word);
                                } else if word.len()>=2 && g.y.len()+2>=word.len()+band.len() {
                                    exit_scan(g,word,band,width,d1,tap);
                                } else if width >= 5 && g.y.len() >= word.len()+band.len()-4 {
                                    let ordered = cat(&band[width..], &band[..width]);
                                    let joint = g.y[..word.len()+band.len()-4].to_vec();
                                    let (u,v) = joint.split_at(word.len()-2);
                                    let build = |g: &mut W, w: &[i32], loan: &[i32], t: i32, root: bool, hi: usize| {
                                        if root {
                                            if hi <= 1 { g.x(t); }
                                            if hi == 1 { g.raw(w[0],-1,t); }
                                            g.xs(&w[..2]);
                                            g.raw(w[0],w[1],loan[0]);
                                            g.xs(&w[..2]);
                                        }
                                        if hi == 2 { g.raw(loan[0],-1,t); }
                                        for i in 2..w.len() {
                                            let z = if i+1 == w.len() {t} else {loan[i-1]};
                                            g.raw(loan[i-2],-1,z);
                                            g.raw(loan[i-2],w[i],z);
                                            if hi == i+1 { g.raw(z,-1,t); }
                                        }
                                    };
                                    let left = |g: &mut W, root| build(g,word,u,d1,root,0);
                                    let right = |g: &mut W, root| build(g,&ordered,v,d2,root,band.len()-width);
                                    // Starting and ending in the borrowed basis needs
                                    // three preparations of the shorter ladder.
                                    left(g,false);
                                    right(g,false);
                                    tap(g,d1,d2);
                                    g.reverse(|g| right(g,false));
                                    right(g,true);
                                    tap(g,d1,d2);
                                    g.reverse(|g| left(g,false));
                                    left(g,true);
                                    tap(g,d1,d2);
                                    g.reverse(|g| right(g,true));
                                    right(g,false);
                                    tap(g,d1,d2);
                                    g.reverse(|g| right(g,false));
                                    g.reverse(|g| left(g,true));
                                } else {
                                    band_read_2n1(g,word,word.len(),d1,|g| {
                                        tap(g,d1,d2);
                                        match_band_2n2(g,&[],band,width,d2);
                                        tap(g,d1,d2);
                                    });
                                }
                            });
                            g.y.push(d2);
                            g.y.push(d1);
                        }
                        apply_g(g);
                    })));
                }
                // Reverse the finished sector, never the planning steps.
                if fast {
                    let pieces=blocks.split_off(first);
                    blocks.push((9, Box::new(move |g| {
                        let start=g.g.len();
                        for (_, f) in &pieces { f(g); }
                        if lease {
                            for row in &mut g.g[start..] {
                                for sh in [0,10,20] {
                                    if ((*row>>sh)&1023)==899 { *row^=(899 ^ z as u32)<<sh; }
                                }
                            }
                        }
                        assert!(g.layout.is_none());
                    })));
                }
            }
        }
    }

    if let Some(sg) = sign {
        blocks.push((0, Box::new(move |g| g.x(sg))));
    }
    blocks
}

pub fn emit_2n1_stream<S: FnMut(u8, u16, u16, u16)>(
    cfg: &Relay2n1Cfg,
    sink: S,
) -> Result<(usize, usize), String> {
    emit_2n1_stream_with_opts(cfg, Relay2n1Opts::PROD, sink)
}

fn emit_2n1_stream_with_opts<S: FnMut(u8, u16, u16, u16)>(
    cfg: &Relay2n1Cfg,
    opts: Relay2n1Opts,
    sink: S,
) -> Result<(usize, usize), String> {
    emit_2n1_stream_profiled(cfg, opts, None, sink)
}

// Factor repeated Boolean products within a reversible arithmetic block.
// An earlier XOR into u may move to the cursor if u has never been
// read since, and its controls have seen only X gates. The old product
// differs from the current one by an affine correction in those controls.
fn factor_products(g:&mut Vec<u32>) {
    if g.len()<3 {return;}
    const N:usize=1023;
    const DEAD:u32=u32::MAX;
    let row=|a:usize,b:usize,t:usize| ((a<<20)|(b<<10)|t) as u32;
    let cx=|a,t|row(a,N,t);
    let split=|v:u32| ((v>>20) as usize,((v>>10)&1023) as usize,(v&1023) as usize);
    let mut out=Vec::with_capacity(g.len());
    let mut pair=vec![0usize;4096];
    let mut same=[0usize;1024];
    let mut read=[0usize;1024];
    let mut write=[0usize;1024];
    let mut neg=[false;1024];
    let mut polarity=Vec::with_capacity(g.len());
    for (i,&gate) in g.iter().enumerate() {
        let (a,b,t)=split(gate);
        let stamp=i+1;
        if a==N {neg[t]=!neg[t];out.push(gate);continue;}
        if b==N {read[a]=stamp;write[t]=stamp;out.push(gate);continue;}
        let key=(a.min(b)*131+a.max(b))&4095;
        let mut matched=false;
        for slot in [pair[key],same[t]] {
            if slot==0 {continue;}
            let (pos,when,nx,ny)=polarity[slot-1];
            if out[pos]==DEAD {continue;}
            let (x,y,u)=split(out[pos]);
            if read[u]>when || write[x]>when || write[y]>when {continue;}
            let equal=(x==a && y==b)||(x==b && y==a);
            if !equal && (u!=t || (x!=a && x!=b && y!=a && y!=b)) {continue;}
            out[pos]=DEAD;
            let dx=neg[x]!=nx;
            let dy=neg[y]!=ny;
            if dx {out.push(cx(y,u));}
            if dy {out.push(cx(x,u));}
            if dx && dy {out.push(row(N,N,u));}
            if equal {
                // Duplicate the toggle on two outputs via one CNOT pair.
                if t!=u {out.extend([cx(t,u),gate,cx(t,u)]);}
            } else {
                // On one output use xy XOR xz = x(y XOR z).
                let (v,w)=if x==a {(y,b)}else if x==b {(y,a)}
                    else if y==a {(x,b)}else{(x,a)};
                out.extend([cx(v,w),gate,cx(v,w)]);
            }
            // Subsequent rewrites see this entire bundle as one tap.
            read[x]=stamp;read[y]=stamp;write[u]=stamp;
            matched=true;break;
        }
        if !matched {
            polarity.push((out.len(),stamp,neg[a],neg[b]));
            same[t]=polarity.len();pair[key]=polarity.len();
            out.push(gate);
        }
        read[a]=stamp;read[b]=stamp;write[t]=stamp;
    }
    out.retain(|&r|r!=DEAD);
    *g=out;
}

// Slide the older product through a short linear change of basis.
// Either its destination splits into a few destinations, or one
// input becomes an affine form on a common destination.
fn factor_linear(g:&mut Vec<u32>) {
    const D:u32=u32::MAX;
    const N:u32=1023;
    let row=|a:u32,b:u32,t:u32| (a<<20)|(b<<10)|t;
    let cx=|a,t|row(a,N,t);
    let parts=|v:u32|(v>>20,(v>>10)&N,v&N);
    let mut last=[0usize;1024];
    let mut pair=[0usize;4096];
    let mut out=Vec::with_capacity(g.len());
    let mut mask=Vec::with_capacity(8);
    let toggle=|w:&mut Vec<u32>,q| {
        if let Some(i)=w.iter().position(|&u|u==q){w.swap_remove(i);}else{w.push(q);}
    };
    'gate: for &gate in g.iter(){
        let (a,b,t)=parts(gate);
        if b==N {out.push(gate);continue;}
        let key=((a.min(b)*131+a.max(b))&4095) as usize;
        'candidate: for (fan,slot) in [(true,pair[key]),(false,last[t as usize])] {
            if slot==0 || out.len()-slot>64 || out[slot-1]==D {continue;}
            let (mut x,mut y,u)=parts(out[slot-1]);
            let mut nx=false;
            let mut ny=false;
            mask.clear();
            if fan {
                if !((x==a && y==b)||(x==b && y==a)) {continue;}
                mask.push(u);
                for &item in &out[slot..] {
                    if item==D {continue;}
                    let (h,k,z)=parts(item);
                    if h==N {nx^=z==x;ny^=z==y;continue;}
                    if z==x || z==y {continue 'candidate;}
                    let left=mask.contains(&h);
                    if k==N {
                        if left {toggle(&mut mask,z);}
                    } else {
                        let right=mask.contains(&k);
                        if left && right {continue 'candidate;}
                        if left || right {
                            let other=if left {k}else{h};
                            if other!=x && other!=y {continue 'candidate;}
                            // The other input is constant on the
                            // support of the moving product.
                            if !(if other==x {nx}else{ny}) {toggle(&mut mask,z);}
                        }
                    }
                    if mask.len()>4 {continue 'candidate;}
                }
                if mask.len()*(2+nx as usize+ny as usize+(nx&&ny) as usize)>12 {continue;}
                out[slot-1]=D;
                for &v in &mask {
                    if nx {out.push(cx(y,v));}
                    if ny {out.push(cx(x,v));}
                    if nx && ny {out.push(row(N,N,v));}
                }
                toggle(&mut mask,t);
                if let Some((&p,tail))=mask.split_first(){
                    for &v in tail {out.push(cx(p,v));}
                    out.push(row(a,b,p));
                    for &v in tail {out.push(cx(p,v));}
                }
            } else {
                if x!=a && x!=b {std::mem::swap(&mut x,&mut y);}
                if x!=a && x!=b {continue;}
                mask.push(y);
                for &item in &out[slot..] {
                    if item==D {continue;}
                    let (h,k,z)=parts(item);
                    if h==t || k==t {continue 'candidate;}
                    if z==x {
                        if h!=N {continue 'candidate;}
                        nx=!nx;
                    }
                    if mask.contains(&z) {
                        if k!=N {continue 'candidate;}
                        if h==N {ny=!ny;} else {toggle(&mut mask,h);}
                        if mask.len()>4 {continue 'candidate;}
                    }
                }
                out[slot-1]=D;
                if nx {
                    for &v in &mask {out.push(cx(v,t));}
                    if ny {out.push(row(N,N,t));}
                }
                toggle(&mut mask,if a==x {b}else{a});
                if mask.contains(&x) {toggle(&mut mask,x);ny=!ny;}
                if ny {out.push(cx(x,t));}
                if let Some((&p,tail))=mask.split_first(){
                    for &v in tail {out.push(cx(v,p));}
                    out.push(row(x,p,t));
                    for &v in tail {out.push(cx(v,p));}
                }
            }
            continue 'gate;
        }
        out.push(gate);
        pair[key]=out.len();
        last[t as usize]=out.len();
    }
    out.retain(|&v| v!=D);
    *g=out;
}

fn factor_block(g:&mut Vec<u32>) {
    if g.len()<12 {return;}
    factor_products(g);
    factor_linear(g);
    g.reverse();
    factor_products(g);
    factor_linear(g);
    g.reverse();
}

// Only the new arithmetic suffix is mutable. Phase and measurement
// rows are hard boundaries, including when their qubits are disjoint.
pub(crate) fn factor_limb(rows:&mut Vec<[u16;4]>,start:usize) {
    let mut block=Vec::new();
    let mut at=start;
    let mut saved=Vec::new();
    while at<rows.len() {
        block.clear();
        while at<rows.len() && block.len()<65536 {
            let [op,a,b,t]=rows[at].map(u32::from);
            let z=match op {
                6 => (1023<<20)|(1023<<10)|a,
                8 => (a<<20)|(1023<<10)|b,
                13 => (a<<20)|(b<<10)|t,
                _ => break,
            };
            block.push(z);
            at+=1;
        }
        factor_block(&mut block);
        for &row in &block {
            let (a,b,t)=((row>>20) as u16,((row>>10)&1023) as u16,(row&1023) as u16);
            let n=u16::MAX;
            saved.push(if a==1023 {[6,t,n,n]}else if b==1023 {[8,a,t,n]}else{[13,a,b,t]});
        }
        if at<rows.len() {saved.push(rows[at]);at+=1;}
    }
    rows.truncate(start);
    rows.extend_from_slice(&saved);
}

// A gate can commute back to the last write on its target if nobody
// has since read that target or written either control. Keep indices
// in the output stack so a deleted pair can expose the preceding pair.
fn fold_2n1(rows: &mut Vec<u32>) {
    let none = usize::MAX;
    let mut touched = [none; 1024];
    let mut written = [none; 1024];
    let mut links = Vec::with_capacity(rows.len());
    for i in 0..rows.len() {
        let gate = rows[i];
        let (a,b,t) = ((gate >> 20) as usize, ((gate >> 10) & 1023) as usize, (gate & 1023) as usize);
        let j = touched[t];
        if j != none && rows[j] == gate &&
            (written[a] == none || written[a] < j) &&
            (written[b] == none || written[b] < j) {
            let (pa,pb,pt,pw) = links[j];
            if touched[a] == j { touched[a] = pa; }
            if touched[b] == j { touched[b] = pb; }
            touched[t] = pt;
            written[t] = pw;
            rows[j] = u32::MAX;
            rows[i] = u32::MAX;
            links.push((none,none,none,none));
        } else {
            links.push((touched[a],touched[b],touched[t],written[t]));
            touched[a] = i;
            touched[b] = i;
            touched[t] = i;
            written[t] = i;
        }
    }
    rows.retain(|&x| x != u32::MAX);
}

fn fold_2n1_marked(rows: &mut Vec<u32>) {
    let mut out = Vec::with_capacity(rows.len());
    let mut seg = Vec::new();
    for &x in rows.iter() {
        if (x & MARK_MASK) != 0 {
            if !seg.is_empty() {
                fold_2n1(&mut seg);
                out.extend_from_slice(&seg);
                seg.clear();
            }
            out.push(x);
        } else {
            seg.push(x);
        }
    }
    if !seg.is_empty() {
        fold_2n1(&mut seg);
        out.extend_from_slice(&seg);
    }
    *rows = out;
}

fn factor_block_marked(rows: &mut Vec<u32>) {
    let mut out = Vec::with_capacity(rows.len());
    let mut seg = Vec::new();
    for &x in rows.iter() {
        if (x & MARK_MASK) != 0 {
            if !seg.is_empty() {
                factor_block(&mut seg);
                out.extend_from_slice(&seg);
                seg.clear();
            }
            out.push(x);
        } else {
            seg.push(x);
        }
    }
    if !seg.is_empty() {
        factor_block(&mut seg);
        out.extend_from_slice(&seg);
    }
    *rows = out;
}

// Match a pure-NCT multi-controlled X(ctrls -> target) prefix in physical coordinates:
// returns (consumed_len, ctrls, dirty_helper_option).
fn detect_mcx_prefix(gates: &[(u16, u16, u16)], target: u16) -> Option<(usize, Vec<u16>, Option<u16>)> {
    const N10: u16 = 1023;
    let is_ccx = |g: (u16, u16, u16)| g.0 != N10 && g.1 != N10;
    let eq_ccx = |g1: (u16, u16, u16), g2: (u16, u16, u16)| {
        g1.2 == g2.2 && ((g1.0 == g2.0 && g1.1 == g2.1) || (g1.0 == g2.1 && g1.1 == g2.0))
    };

    // 1. 4-gate dirty MCX(3) or switch(en.len()==2)+step (exact for ANY dirty d!):
    //    (a) CCX(c0,c1,d); CCX(d,c2,target); CCX(c0,c1,d); CCX(d,c2,target)
    //    (b) CCX(d,c2,target); CCX(c0,c1,d); CCX(d,c2,target); CCX(c0,c1,d)
    if gates.len() >= 4
        && is_ccx(gates[0]) && is_ccx(gates[1]) && is_ccx(gates[2]) && is_ccx(gates[3])
        && eq_ccx(gates[0], gates[2]) && eq_ccx(gates[1], gates[3])
    {
        let (step_g, tap_g) = if gates[1].2 == target && gates[0].2 != target {
            (gates[0], gates[1])
        } else if gates[0].2 == target && gates[1].2 != target {
            (gates[1], gates[0])
        } else {
            ((N10, N10, N10), (N10, N10, N10))
        };
        if step_g.0 != N10 {
            let d = step_g.2;
            if tap_g.0 == d || tap_g.1 == d {
                let c2 = if tap_g.0 == d { tap_g.1 } else { tap_g.0 };
                let (c0, c1) = (step_g.0, step_g.1);
                if c0 != c2 && c1 != c2 && c0 != target && c1 != target && c2 != target && d != target {
                    return Some((4, vec![c0, c1, c2], Some(d)));
                }
            }
        }
    }

    // NOTE: Do NOT match 3-gate `CCX(a,b,r); CCX(r,c,target); CCX(a,b,r)` here!
    // In `lt`, `r` is dirty carry-in (not |0>), so dropping CZ(r,c) leaks phase!
    // For genuine 3-gate rooted(3), direct phase replacement `CCX; CZ; CCX` is
    // automatically folded by OpFoldSink P15b into `CZ + CCZ` with 0 assumptions!

    // 3. 8-gate switch(en.len()==3)+step (both orientations):
    //    Fwd: tap(d2,q->t), mid(d1,e2->d2), root(e0,e1->d1), mid, tap, mid, root, mid
    //    Rev: mid, root, mid, tap, mid, root, mid, tap
    if gates.len() >= 8 && gates[..8].iter().all(|&g| is_ccx(g)) {
        let check_sw3 = |tap: (u16,u16,u16), mid: (u16,u16,u16), root: (u16,u16,u16)| -> Option<(Vec<u16>, u16)> {
            if tap.2 != target { return None; }
            let d2 = mid.2;
            let d1 = root.2;
            if d1 == d2 || d1 == target || d2 == target { return None; }
            if tap.0 != d2 && tap.1 != d2 { return None; }
            let q = if tap.0 == d2 { tap.1 } else { tap.0 };
            if mid.0 != d1 && mid.1 != d1 { return None; }
            let e2 = if mid.0 == d1 { mid.1 } else { mid.0 };
            let (e0, e1) = (root.0, root.1);
            let all = [e0, e1, e2, q, d1, d2, target];
            for i in 0..all.len() {
                for j in i + 1..all.len() {
                    if all[i] == all[j] { return None; }
                }
            }
            Some((vec![e0, e1, e2, q], d1))
        };
        if eq_ccx(gates[0], gates[4])
            && eq_ccx(gates[1], gates[3]) && eq_ccx(gates[1], gates[5]) && eq_ccx(gates[1], gates[7])
            && eq_ccx(gates[2], gates[6])
        {
            if let Some((cs, d1)) = check_sw3(gates[0], gates[1], gates[2]) {
                return Some((8, cs, Some(d1)));
            }
        }
        if eq_ccx(gates[3], gates[7])
            && eq_ccx(gates[0], gates[2]) && eq_ccx(gates[0], gates[4]) && eq_ccx(gates[0], gates[6])
            && eq_ccx(gates[1], gates[5])
        {
            if let Some((cs, d1)) = check_sw3(gates[3], gates[0], gates[1]) {
                return Some((8, cs, Some(d1)));
            }
        }
    }

    // 4. General 4*m dirty op_dirty (m = k - 2 >= 2, both forward and reversed orientations)
    let first_hit = gates.iter().position(|g| g.2 == target)?;
    let try_dirty_m = |m: usize, rev: bool| -> Option<(usize, Vec<u16>, Option<u16>)> {
        let len = 4 * m;
        if m < 2 || gates.len() < len { return None; }
        let at = |idx: usize| if rev { gates[len - 1 - idx] } else { gates[idx] };
        for i in 0..len { if !is_ccx(at(i)) { return None; } }
        let g0 = at(0);
        if !eq_ccx(at(2 * m), g0) { return None; }
        let g_tap = at(m);
        if g_tap.2 != target || !eq_ccx(at(3 * m), g_tap) { return None; }
        for i in 1..m {
            let gi = at(i);
            if !eq_ccx(at(2 * m - i), gi)
                || !eq_ccx(at(2 * m + i), gi)
                || !eq_ccx(at(4 * m - i), gi)
            {
                return None;
            }
        }
        let mut ctrls = Vec::with_capacity(m + 2);
        let mut loans = Vec::with_capacity(m);
        ctrls.push(g0.0);
        ctrls.push(g0.1);
        loans.push(g0.2);
        for i in 1..m {
            let gi = at(i);
            let prev = loans[i - 1];
            if gi.0 != prev && gi.1 != prev { return None; }
            let ci = if gi.0 == prev { gi.1 } else { gi.0 };
            ctrls.push(ci);
            loans.push(gi.2);
        }
        let last_b = loans[m - 1];
        if g_tap.0 != last_b && g_tap.1 != last_b { return None; }
        let c_last = if g_tap.0 == last_b { g_tap.1 } else { g_tap.0 };
        ctrls.push(c_last);
        // Check pairwise distinctness of ctrls, loans, and target
        for (i, &q) in ctrls.iter().enumerate() {
            if q == target || ctrls[..i].contains(&q) || loans.contains(&q) { return None; }
        }
        for (i, &q) in loans.iter().enumerate() {
            if q == target || loans[..i].contains(&q) { return None; }
        }
        Some((len, ctrls, Some(loans[0])))
    };
    if first_hit >= 2 {
        if let Some(res) = try_dirty_m(first_hit, false) { return Some(res); }
    }
    if first_hit >= 1 {
        if let Some(res) = try_dirty_m(first_hit + 1, true) { return Some(res); }
    }
    None
}

// Emit MCZ(ctrls) using clean_root (|0> right after Hmr) and one dirty wire disjoint from ctrls & clean_root.
// If sc_cond is Some(bit), emits conditioned CZ (no Push/Pop; only valid for ctrls.len() <= 3).
// If sc_cond is None, assumes caller is already inside PushCondition(sc).
pub(crate) fn emit_rooted_mcz(
    ctrls: &[u16],
    clean_root: u16,
    dirty: u16,
    sc_cond: Option<u16>,
    out: &mut (impl FnMut(crate::point_add::Row) + ?Sized),
) {
    let n_none = crate::point_add::NONE;
    let cond = sc_cond.unwrap_or(n_none);
    match ctrls.len() {
        0 => {
            out([7, dirty, cond, n_none]);
            out([6, dirty, n_none, n_none]);
            out([7, dirty, cond, n_none]);
            out([6, dirty, n_none, n_none]);
        }
        1 => out([7, ctrls[0], cond, n_none]),
        2 => out([9, ctrls[0], ctrls[1], cond]),
        3 => {
            // OpFoldSink P15b folds CZ(d,c2); CCX(c0,c1,d); CZ(d,c2); CCX(c0,c1,d) -> single CCZ(c0,c1,c2; cond)!
            out([9, dirty, ctrls[2], cond]);
            out([13, ctrls[0], ctrls[1], dirty]);
            out([9, dirty, ctrls[2], cond]);
            out([13, ctrls[0], ctrls[1], dirty]);
        }
        k => {
            assert!(sc_cond.is_none(), "rooted_mcz k>=4 requires PushCondition scope");
            let c = &ctrls[..k - 1];
            let last = ctrls[k - 1];
            let mut fwd: Vec<crate::point_add::Row> = Vec::with_capacity(2 * c.len());
            fwd.push([13, c[0], c[1], clean_root]);
            let mut layers: Vec<(u16, u16)> = Vec::new();
            let mut i = 2usize;
            while i + 1 < c.len() {
                let (a, b) = (c[i - 2], c[i - 1]);
                fwd.push([6, a, n_none, n_none]);
                if i + 2 == c.len() {
                    fwd.push([13, c[i], c[i + 1], a]);
                    i += 2;
                    break;
                }
                fwd.push([6, b, n_none, n_none]);
                fwd.push([13, c[i], c[i + 1], b]);
                layers.push((b, a));
                i += 2;
            }
            let mut tail = if i == c.len() { c[i - 4] } else { c[i] };
            for (u, t) in layers.into_iter().rev() {
                fwd.push([13, u, tail, t]);
                tail = t;
            }
            for &r in &fwd { out(r); }
            out([9, dirty, last, n_none]);
            out([13, clean_root, tail, dirty]);
            out([9, dirty, last, n_none]);
            out([13, clean_root, tail, dirty]);
            for &r in fwd.iter().rev() { out(r); }
        }
    }
}

/// Phase-uncompute a pure-NCT (`{X, CX, CCX}`) block `body_rows` that maps
fn emit_phase_uncompute_body(
    c_phys: u16,
    sc_bit: u16,
    dirty_pool: &[u16],
    body: &[(u16, u16, u16)],
    emit_row: &mut dyn FnMut(crate::point_add::Row),
) {
    const N10: u16 = 1023;
    let n_none = crate::point_add::NONE;
    let pick_dirty = |forbid: &[u16]| -> u16 {
        for &q in dirty_pool {
            if q != c_phys && !forbid.contains(&q) { return q; }
        }
        for q in 0..624u16 {
            if q != c_phys && !forbid.contains(&q) { return q; }
        }
        unreachable!("no dirty wire available")
    };
    let emit_nct = |a: u16, b: u16, t: u16, emit_row: &mut dyn FnMut(crate::point_add::Row)| {
        if a == N10 && b == N10 { emit_row([6, t, n_none, n_none]); }
        else if b == N10 { emit_row([8, a, t, n_none]); }
        else { emit_row([13, a, b, t]); }
    };
    emit_row([12, c_phys, sc_bit, n_none]);
    let any_q = if c_phys == 0 { 1 } else { 0 };
    if body.len() == 1 && body[0].2 == c_phys {
        let (a, b, _) = body[0];
        if b == N10 { emit_row([7, a, sc_bit, n_none]); }
        else { emit_row([9, a, b, sc_bit]); }
        return;
    }
    if let Some((_, ctrls, d_opt)) = detect_mcx_prefix(body, c_phys)
        .filter(|(len, ctrls, _)| *len == body.len() && ctrls.len() == 3)
    {
        let dirty = d_opt.unwrap_or_else(|| pick_dirty(&ctrls));
        emit_rooted_mcz(&ctrls, c_phys, dirty, Some(sc_bit), emit_row);
        return;
    }
    if body.len() == 3
        && body[0].0 != N10 && body[0].1 != N10
        && body[1].0 != N10 && body[1].1 != N10 && body[1].2 == c_phys
        && body[2].0 != N10 && body[2].1 != N10
        && body[0].2 == body[2].2
        && ((body[0].0 == body[2].0 && body[0].1 == body[2].1)
            || (body[0].0 == body[2].1 && body[0].1 == body[2].0))
    {
        emit_nct(body[0].0, body[0].1, body[0].2, emit_row);
        emit_row([9, body[1].0, body[1].1, sc_bit]);
        emit_nct(body[2].0, body[2].1, body[2].2, emit_row);
        return;
    }
    if body.len() >= 4
        && body[0].1 == N10 && body[0].0 != N10 && body[0].2 == c_phys
        && detect_mcx_prefix(&body[1..], c_phys)
            .map_or(false, |(len, ref cs, _)| len + 1 == body.len() && cs.len() == 3)
    {
        emit_row([7, body[0].0, sc_bit, n_none]);
        let (_, ctrls, d_opt) = detect_mcx_prefix(&body[1..], c_phys).unwrap();
        let dirty = d_opt.unwrap_or_else(|| pick_dirty(&ctrls));
        emit_rooted_mcz(&ctrls, c_phys, dirty, Some(sc_bit), emit_row);
        return;
    }
    if body.len() >= 4
        && body[body.len() - 1].1 == N10 && body[body.len() - 1].0 != N10 && body[body.len() - 1].2 == c_phys
        && detect_mcx_prefix(&body[..body.len() - 1], c_phys)
            .map_or(false, |(len, ref cs, _)| len + 1 == body.len() && cs.len() == 3)
    {
        let (_, ctrls, d_opt) = detect_mcx_prefix(&body[..body.len() - 1], c_phys).unwrap();
        let dirty = d_opt.unwrap_or_else(|| pick_dirty(&ctrls));
        emit_rooted_mcz(&ctrls, c_phys, dirty, Some(sc_bit), emit_row);
        emit_row([7, body[body.len() - 1].0, sc_bit, n_none]);
        return;
    }
    emit_row([15, sc_bit, n_none, n_none]);
    let mut p = 0usize;
    while p < body.len() {
        if let Some((len, ctrls, d_opt)) = detect_mcx_prefix(&body[p..], c_phys) {
            let dirty = d_opt.unwrap_or_else(|| pick_dirty(&ctrls));
            emit_rooted_mcz(&ctrls, c_phys, dirty, None, emit_row);
            p += len;
            continue;
        }
        let (a, b, t) = body[p];
        if t == c_phys {
            if a == N10 && b == N10 {
                emit_row([7, any_q, n_none, n_none]);
                emit_row([6, any_q, n_none, n_none]);
                emit_row([7, any_q, n_none, n_none]);
                emit_row([6, any_q, n_none, n_none]);
            } else if b == N10 {
                emit_row([7, a, n_none, n_none]);
            } else {
                emit_row([9, a, b, n_none]);
            }
        } else {
            emit_nct(a, b, t, emit_row);
        }
        p += 1;
    }
    emit_row([16, n_none, n_none, n_none]);
}

/// Phase-uncompute a pure-NCT (`{X, CX, CCX}`) block restoring `clean_q -> |0>`.
pub(crate) fn phase_uncompute_nct_rows(
    clean_q: u16,
    sc_bit: u16,
    dirty_pool: &[u16],
    min_ccx: usize,
    body_rows: &[crate::point_add::Row],
    out: &mut Vec<crate::point_add::Row>,
) {
    const N10: u16 = 1023;
    debug_assert!((65032..=65199).contains(&sc_bit));
    let mut body: Vec<(u16, u16, u16)> = Vec::with_capacity(body_rows.len());
    let mut ccx_cnt = 0usize;
    for &r in body_rows {
        match r[0] {
            6 => body.push((N10, N10, r[1])),
            8 => {
                if r[1] == clean_q { out.extend_from_slice(body_rows); return; }
                body.push((r[1], N10, r[2]));
            }
            13 => {
                if r[1] == clean_q || r[2] == clean_q { out.extend_from_slice(body_rows); return; }
                ccx_cnt += 1;
                let (lo, hi) = if r[1] < r[2] { (r[1], r[2]) } else { (r[2], r[1]) };
                body.push((lo, hi, r[3]));
            }
            _ => { out.extend_from_slice(body_rows); return; }
        }
    }
    if ccx_cnt < min_ccx { out.extend_from_slice(body_rows); return; }
    emit_phase_uncompute_body(clean_q, sc_bit, dirty_pool, &body, &mut |r| out.push(r));
}

fn lower_mbu_block(
    rows: &[u32],
    ports: &[Option<i32>],
    clean_count: usize,
    loan_phys: &[u16],
    sc_bit: u16,
    bi: usize,
    loan_min: usize,
    max_work: &mut usize,
    out: &mut impl FnMut(crate::point_add::Row),
) -> Result<usize, String> {
    const N10: u16 = 1023;
    let n_none = crate::point_add::NONE;
    let physical = |x: u32| -> Result<u16, String> {
        if x == 1023 { return Ok(N10); }
        match ports.get(x as usize).copied().flatten() {
            Some(v) if v >= 0 => Ok(v as u16),
            _ => Err(format!("2n1 mbu blk {} unbound port {}", bi, x)),
        }
    };
    let mut total = 0usize;
    let mut emit_row = |r: crate::point_add::Row| {
        match r[0] {
            6 | 7 | 12 => { if (r[1] as usize) < loan_min { *max_work = (*max_work).max(r[1] as usize + 1); } }
            8 | 9 => { for &q in &[r[1], r[2]] { if (q as usize) < loan_min { *max_work = (*max_work).max(q as usize + 1); } } }
            13 => { for &q in &[r[1], r[2], r[3]] { if (q as usize) < loan_min { *max_work = (*max_work).max(q as usize + 1); } } }
            _ => {}
        }
        total += 1;
        out(r);
    };
    let emit_nct = |a: u16, b: u16, t: u16, emit_row: &mut dyn FnMut(crate::point_add::Row)| -> Result<(), String> {
        if a == t || b == t || (a != N10 && a == b) {
            return Err(format!("2n1 mbu blk {} phys alias ({},{},{})", bi, a, b, t));
        }
        if a == N10 && b == N10 { emit_row([6, t, n_none, n_none]); }
        else if b == N10 { emit_row([8, a, t, n_none]); }
        else { emit_row([13, a, b, t]); }
        Ok(())
    };

    let mut clean = [false; 1024];
    if clean_count >= 1 { clean[899] = true; }
    if clean_count >= 2 { clean[898] = true; }
    let mut compute_stack: Vec<(u32, usize)> = Vec::new();
    let mut i = 0usize;
    while i < rows.len() {
        let x = rows[i];
        let tag = x & MARK_MASK;
        if tag == 0 {
            let (a, b, t) = (physical((x >> 20) & 1023)?, physical((x >> 10) & 1023)?, physical(x & 1023)?);
            emit_nct(a, b, t, &mut emit_row)?;
            i += 1;
            continue;
        }
        let w_virt = (x & 1023) as usize;
        if tag == MARK_CLEAN_FLIP { clean[w_virt] = !clean[w_virt]; i += 1; continue; }
        if compute_stack.last() == Some(&(tag, w_virt)) {
            compute_stack.pop();
            clean[w_virt] = false;
            i += 1;
            continue;
        }
        if clean[w_virt] { compute_stack.push((tag, w_virt)); i += 1; continue; }
        let c_phys = physical(w_virt as u32)?;
        let mut body: Vec<(u16, u16, u16)> = Vec::new();
        let (mut j, mut found_close, mut has_ccx, mut reads_c_as_ctrl) = (i + 1, false, false, false);
        while j < rows.len() {
            let y = rows[j];
            let ytag = y & MARK_MASK;
            if ytag != 0 {
                if ytag == tag && (y & 1023) as usize == w_virt { found_close = true; break; }
                j += 1;
                continue;
            }
            let (a, b, t) = (physical((y >> 20) & 1023)?, physical((y >> 10) & 1023)?, physical(y & 1023)?);
            if a == t || b == t || (a != N10 && a == b) {
                return Err(format!("2n1 mbu blk {} uncomp alias ({},{},{})", bi, a, b, t));
            }
            if a == c_phys || b == c_phys { reads_c_as_ctrl = true; }
            if a != N10 && b != N10 { has_ccx = true; }
            body.push((a, b, t));
            j += 1;
        }
        if !found_close { return Err(format!("2n1 mbu blk {} unclosed span tag={} w={}", bi, tag >> 30, w_virt)); }
        if !has_ccx || reads_c_as_ctrl {
            for &(a, b, t) in &body { emit_nct(a, b, t, &mut emit_row)?; }
        } else {
            emit_phase_uncompute_body(c_phys, sc_bit, loan_phys, &body, &mut emit_row);
        }
        clean[w_virt] = true;
        i = j + 1;
    }
    if !compute_stack.is_empty() { return Err(format!("2n1 mbu blk {} unclosed stack", bi)); }
    for w in 0..1024 {
        let want = (w == 899 && clean_count >= 1) || (w == 898 && clean_count >= 2);
        if clean[w] != want { return Err(format!("2n1 mbu blk {} clean leak w={}", bi, w)); }
    }
    Ok(total)
}

/// MBU-enabled canonical 2n+1 relay walk (emits full `Row` stream including Hmr/CZ/PushCond + BitStore0(sc_bit)).
pub(crate) fn emit_2n1_canonical_mbu<S: FnMut(crate::point_add::Row)>(
    cfg: &Relay2n1Cfg,
    clean: &[i32],
    sc_bit: u16,
    sink: S,
) -> Result<(usize, usize), String> {
    if clean.len() > 2 { return Err("at most two walk cache wires".into()); }
    for (i, &q) in clean.iter().enumerate() {
        if !(0..1023).contains(&q) || clean[..i].contains(&q) || cfg.l.contains(&q)
            || cfg.r.contains(&q) || cfg.sign == Some(q) || cfg.loan.contains(&q) {
            return Err("invalid or aliased walk cache".into());
        }
    }
    stream_scaled_mbu(cfg, Relay2n1Opts::PROD, clean, true, false, sc_bit, sink)
}

/// MBU-enabled folded all-gcd scaled relay walk (emits full `Row` stream + BitStore0(sc_bit)).
pub(crate) fn emit_scaled_mbu<S: FnMut(crate::point_add::Row)>(
    cfg: &Relay2n1Cfg,
    sc_bit: u16,
    sink: S,
) -> Result<(usize, usize), String> {
    assert!(cfg.sign.is_some() && cfg.no_prelude && cfg.all_gcd && cfg.loan.len() <= 400);
    stream_scaled_mbu(cfg, Relay2n1Opts::PROD, &[], true, true, sc_bit, sink)
}

fn stream_scaled_mbu<S: FnMut(crate::point_add::Row)>(
    cfg: &Relay2n1Cfg,
    opts: Relay2n1Opts,
    clean: &[i32],
    canonical: bool,
    scaled: bool,
    sc_bit: u16,
    mut sink: S,
) -> Result<(usize, usize), String> {
    assert!((65032..=65199).contains(&sc_bit), "relay mbu scratch bit {} outside 65032..=65199", sc_bit);
    let n = cfg.n;
    assert_eq!(cfg.l.len(), n);
    assert_eq!(cfg.r.len(), n + 1);
    assert!(n >= 2);
    let l_virt: V = (0..n as i32).collect();
    let r_virt: V = (0..=n as i32).map(|i| i + n as i32).collect();
    let y_len = cfg.loan.len().max(2 * n).min(400);
    let y_base = (2 * n + 1) as i32;
    let y_virt: V = (0..y_len as i32).map(|i| y_base + i).collect();
    let sign_virt = if cfg.sign.is_some() { Some(y_base + y_len as i32) } else { None };
    assert!(y_base + y_len as i32 + 2 < 900);

    let mut w = W {
        layout: None,
        cache: clean.len(),
        spare: false,
        alt_dirty: true,
        min_ops: opts.min_ops_prims,
        batched_ddt1: opts.batched_ddt1,
        mbu: true,
        back_dir: cfg.back,
        l: l_virt.clone(),
        r: r_virt.clone(),
        y: y_virt[..cfg.loan.len().min(y_len)].to_vec(),
        tag: Vec::new(),
        sign: sign_virt,
        fire: -1,
        g: Vec::new(),
        mark: vec![0; 1024],
        stamp: 0,
    };

    let mut blocks = plan_relay_2n1(
        !clean.is_empty(), clean.len(),
        scaled, canonical,
        &l_virt, &r_virt, sign_virt, n,
        cfg.all_gcd, cfg.no_prelude, opts,
    );
    if cfg.back {
        blocks.reverse();
    }

    let mut ports: Vec<Option<i32>> = vec![None; 1024];
    for (i, &q) in clean.iter().enumerate() { ports[899 - i] = Some(q); }
    for i in 0..n { ports[l_virt[i] as usize] = Some(cfg.l[i]); }
    for i in 0..=n { ports[r_virt[i] as usize] = Some(cfg.r[i]); }
    for i in 0..w.y.len() { ports[w.y[i] as usize] = Some(cfg.loan[i]); }
    if let (Some(vs), Some(ps)) = (sign_virt, cfg.sign) {
        ports[vs as usize] = Some(ps);
    }
    let loan_phys: Vec<u16> = cfg.loan.iter().map(|&q| q as u16).collect();

    let mut total = 0usize;
    let mut max_work = 0usize;
    let loan_min = *cfg.loan.iter().min().unwrap_or(&i32::MAX) as usize;
    for (bi, (_sec, blk)) in blocks.iter().enumerate() {
        w.g.clear();
        let old_y = w.y.clone();
        w.back_dir = cfg.back;
        blk(&mut w);
        w.y = old_y;
        fold_2n1_marked(&mut w.g);
        if canonical && n == 128 {
            factor_block_marked(&mut w.g);
            fold_2n1_marked(&mut w.g);
        }
        if cfg.back {
            w.g.reverse();
        }
        total += lower_mbu_block(
            &w.g, &ports, clean.len(), &loan_phys, sc_bit, bi, loan_min, &mut max_work, &mut sink,
        )?;
    }
    // Always clear scratch bit before exit (safe under both active and disabled outer scopes!).
    sink([4, sc_bit, crate::point_add::NONE, crate::point_add::NONE]);
    total += 1;
    Ok((total, max_work))
}

fn emit_2n1_stream_profiled<S: FnMut(u8, u16, u16, u16)>(
    cfg: &Relay2n1Cfg,
    opts: Relay2n1Opts,
    sec_counts: Option<&mut [(usize, usize); 10]>,
    sink: S,
) -> Result<(usize, usize), String> {
    stream_with_clean(cfg, opts, sec_counts, &[], false, sink)
}

/// Caller lends one or two distinct zero wires for the entire walk.
/// These are outside the dirty pool and are returned zero after each primitive.
pub(crate) fn emit_2n1_cached<S: FnMut(u8, u16, u16, u16)>(
    cfg: &Relay2n1Cfg, clean: &[i32], sink: S,
) -> Result<(usize, usize), String> {
    if cfg.n != 128 || !(1..=2).contains(&clean.len()) {
        return Err("cached walk requires n=128 and one or two zeros".into());
    }
    for (i, &q) in clean.iter().enumerate() {
        if !(0..1023).contains(&q) || clean[..i].contains(&q) || cfg.l.contains(&q)
            || cfg.r.contains(&q) || cfg.sign == Some(q) || cfg.loan.contains(&q) {
            return Err("invalid or aliased walk cache".into());
        }
    }
    stream_with_clean(cfg, Relay2n1Opts::PROD, None, clean, false, sink)
}

/// For folded Euclidean inputs or the corresponding inverse image.
/// With no prelude the top marker is set and the second operand
/// is at most half the first. Cached wires enter and return zero.
pub(crate) fn emit_2n1_canonical<S: FnMut(u8,u16,u16,u16)>(
    cfg:&Relay2n1Cfg, clean:&[i32], sink:S,
) -> Result<(usize,usize),String> {
    if clean.len()>2 { return Err("at most two walk cache wires".into()); }
    for (i,&q) in clean.iter().enumerate() {
        if !(0..1023).contains(&q) || clean[..i].contains(&q) || cfg.l.contains(&q)
            || cfg.r.contains(&q) || cfg.sign==Some(q) || cfg.loan.contains(&q) {
            return Err("invalid or aliased walk cache".into());
        }
    }
    stream_with_clean(cfg, Relay2n1Opts::PROD,None,clean,true,sink)
}

/// Folded all-gcd relay. The final loan must be zero on
/// common-even inputs, in both forward and adjoint coordinates.
pub(crate) fn emit_scaled<S:FnMut(u8,u16,u16,u16)>(cfg:&Relay2n1Cfg,sink:S)->Result<(usize,usize),String> {
    assert!(cfg.sign.is_some() && cfg.no_prelude && cfg.all_gcd && cfg.loan.len()<=400);
    stream_scaled(cfg,Relay2n1Opts::PROD,None,&[],true,true,sink)
}

fn stream_with_clean<S:FnMut(u8,u16,u16,u16)>(cfg:&Relay2n1Cfg,opts:Relay2n1Opts,
    sc:Option<&mut [(usize,usize);10]>,clean:&[i32],canonical:bool,sink:S)->Result<(usize,usize),String> {
    stream_scaled(cfg,opts,sc,clean,canonical,false,sink)
}

fn stream_scaled<S: FnMut(u8, u16, u16, u16)>(
    cfg: &Relay2n1Cfg,
    opts: Relay2n1Opts,
    mut sec_counts: Option<&mut [(usize, usize); 10]>,
    clean: &[i32],
    canonical: bool,
    scaled:bool,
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
    let sign_virt = if cfg.sign.is_some() { Some(y_base + y_len as i32) } else { None };
    assert!(y_base + y_len as i32 + 2 < 900);

    let mut w = W {
        layout: None,
        cache: clean.len(),
        spare: false,
        alt_dirty: true,
        min_ops: opts.min_ops_prims,
        batched_ddt1: opts.batched_ddt1,
        mbu: false,
        back_dir: false,
        l: l_virt.clone(),
        r: r_virt.clone(),
        y: y_virt[..cfg.loan.len().min(y_len)].to_vec(),
        tag: Vec::new(),
        sign: sign_virt,
        fire: -1,
        g: Vec::new(),
        mark: vec![0; 1024],
        stamp: 0,
    };

    let mut blocks = plan_relay_2n1(
        !clean.is_empty(),clean.len(),
        scaled,canonical,
        &l_virt,
        &r_virt,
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
    for (i, &q) in clean.iter().enumerate() { ports[899 - i] = Some(q); }
    for i in 0..n { ports[l_virt[i] as usize] = Some(cfg.l[i]); }
    for i in 0..=n { ports[r_virt[i] as usize] = Some(cfg.r[i]); }
    for i in 0..w.y.len() { ports[w.y[i] as usize] = Some(cfg.loan[i]); }
    if let (Some(vs), Some(ps)) = (sign_virt, cfg.sign) {
        ports[vs as usize] = Some(ps);
    }

    let physical = |x: u32| -> Result<u32, String> {
        if x == 1023 { return Ok(x); }
        match ports.get(x as usize).copied().flatten() {
            Some(v) if v >= 0 => Ok(v as u32),
            _ => Err(format!("2n1 unbound port {}", x)),
        }
    };

    let mut total = 0usize;
    let mut max_work = 0usize;
    let loan_min = *cfg.loan.iter().min().unwrap_or(&i32::MAX) as usize;
    for (bi, (sec, blk)) in blocks.iter().enumerate() {
        w.g.clear();
        let old_y = w.y.clone();
        blk(&mut w);
        w.y = old_y;
        fold_2n1(&mut w.g);
        if canonical && n==128 {
            factor_block(&mut w.g);
            fold_2n1(&mut w.g);
        }
        if cfg.back {
            w.g.reverse();
        }
        let mut blk_ccx = 0usize;
        for &x in &w.g {
            let a = physical((x >> 20) & 1023)?;
            let b = physical((x >> 10) & 1023)?;
            let t = physical(x & 1023)?;
            if a == t || b == t || (a != 1023 && a == b) {
                return Err(format!("2n1 blk {} phys alias ({},{},{})", bi, a, b, t));
            }
            for &q in &[a, b, t] {
                if q != 1023 && (q as usize) < loan_min {
                    max_work = max_work.max(q as usize + 1);
                }
            }
            total += 1;
            if a == 1023 && b == 1023 { sink(0, 0, 0, t as u16); }
            else if b == 1023 { sink(1, 0, a as u16, t as u16); }
            else { blk_ccx += 1; sink(2, a as u16, b as u16, t as u16); }
        }
        if let Some(ref mut sc) = sec_counts {
            let s = (*sec as usize).min(9);
            sc[s].0 += w.g.len();
            sc[s].1 += blk_ccx;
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

#[cfg(test)]
pub(crate) mod relay_2n1_tests {
    use super::*;
    use crate::point_add::{row_to_op, NONE as N};
    use crate::sim::{SimExecState, Simulator};
    use ruint::aliases::U256;
    use sha3::{
        digest::{ExtendableOutput, Update, XofReader},
        Shake256,
    };

    fn sim_apply_2n1(sim: &mut Simulator<impl XofReader>, cfg: &Relay2n1Cfg) -> (usize, usize, usize) {
        let mut state = SimExecState::new();
        let mut buf = Vec::with_capacity(8192);
        let mut ccx = 0usize;
        let (total, max_w) = emit_2n1_stream(cfg, |kind, a, b, t| {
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
        .expect("emit_2n1_stream");
        if !buf.is_empty() {
            sim.apply_chunk(&mut state, buf.iter());
        }
        (total, ccx, max_w)
    }

    #[test]
    fn test_relay_2n1_exhaustive_small_n() {
        for &all_gcd in &[false, true] {
            for &n in &[4usize, 5, 6, 7, 8] {
                let width = 2 * n + 2 + (n + 8);
                let l: V = (0..n as i32).collect();
                let r: V = (n as i32..(2 * n + 1) as i32).collect();
                let sign = (2 * n + 1) as i32;
                let loan: V = ((2 * n + 2) as i32..width as i32).collect();

                let mut pairs: Vec<(u64, u64)> = Vec::new();
                for w in 1u64..(1u64 << n) {
                    let s_lo = if all_gcd { 0 } else if w == 1 { 0 } else { 1 };
                    let s_hi = if w == 1 { 0 } else { w - 1 };
                    for s in s_lo..=s_hi {
                        if !all_gcd && w > 1 && gcd_u64(w, s) != 1 { continue; }
                        pairs.push((w, s));
                    }
                }

                let cfg_fwd = Relay2n1Cfg {
                    n, l: l.clone(), r: r.clone(), loan: loan.clone(),
                    sign: Some(sign), back: false, all_gcd, no_prelude: false,
                };
                let cfg_back = Relay2n1Cfg {
                    n, l: l.clone(), r: r.clone(), loan: loan.clone(),
                    sign: Some(sign), back: true, all_gcd, no_prelude: false,
                };

                let mut h = Shake256::default();
                h.update(format!("relay2n1-small-{n}-{all_gcd}").as_bytes());
                let mut xof = h.finalize_xof();
                let mut hs = Shake256::default();
                hs.update(format!("relay2n1-small-sim-{n}-{all_gcd}").as_bytes());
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
                    let (t, _ccx, max_w) = sim_apply_2n1(&mut sim, &cfg_fwd);
                    ops_tot = t;
                    assert_eq!(max_w, 2 * n + 2);
                    assert_eq!(sim.phase, 0);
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
                        assert_eq!(r_lo_v, 0, "r_lo!=0 n={n} ag={all_gcd} w={w} s={s}");
                        let mut v_fin = 0u64;
                        for i in 0..=k_fin {
                            if (sim.qubits[r[n - i] as usize] >> lane) & 1 == 1 { v_fin |= 1 << i; }
                        }
                        assert_eq!(v_fin, wp, "v_fin!=wp n={n} ag={all_gcd} w={w} s={s}");
                        let mut g_fin = 0u64;
                        for i in 0..m_fin {
                            if (sim.qubits[l[i] as usize] >> lane) & 1 == 1 { g_fin |= 1 << i; }
                        }
                        assert_eq!(g_fin, g, "g_fin!=g n={n} ag={all_gcd} w={w} s={s}");
                        let mut u_fin = 0u64;
                        for i in 0..k_fin {
                            if (sim.qubits[l[n - 1 - i] as usize] >> lane) & 1 == 1 { u_fin |= 1 << i; }
                        }
                        let sg = (sim.qubits[sign as usize] >> lane) & 1;
                        if s > 0 && wp > 1 {
                            let sp = s / g;
                            let rhs = if sg == 0 { 1 } else { wp - 1 };
                            assert_eq!((u_fin * sp) % wp, rhs, "inv fail n={n} ag={all_gcd} w={w} s={s} u={u_fin} sg={sg} wp={wp}");
                        }
                    }
                    sim_apply_2n1(&mut sim, &cfg_back);
                    assert_eq!(sim.phase, 0);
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
                    "RELAY_2N1_SMALL n={} all_gcd={} pairs={} ops={} width_work={}",
                    n, all_gcd, pairs.len(), ops_tot, 2 * n + 2
                );
            }
        }
    }

    #[test]
    fn test_relay_2n1_n128_q624_cert() {
        // Verify ALL THREE exact Q=624 n=128 modes (max_q <= 623, 0 clean fire, 0 Hmr):
        //   (1) I2/I10 mode: 257w unsigned (sign=None, all_gcd=false, no_prelude=true)
        //   (2) I4/I12 S4 mode: 258w signed (sign=Some, all_gcd=true, no_prelude=false, fwd+back)
        //   (3) W2/W4 t_final_2h mode: 258w signed (sign=Some, all_gcd=false, no_prelude=false, fwd+back)
        let n = 128usize;
        let width = 624usize;
        let mut h = Shake256::default();
        h.update(b"relay2n1-n128-q624-cert");
        let mut xof = h.finalize_xof();
        let mut hs = Shake256::default();
        hs.update(b"relay2n1-n128-q624-sim");
        let mut sim_xof = hs.finalize_xof();

        // Mode 1: 257 work wires (l=0..128, r=128..257, loan=257..624 -> max_q = 623!)
        {
            let l: V = (0..128).collect();
            let r: V = (128..257).collect();
            let loan: V = (257..624).collect();
            let cfg_fwd = Relay2n1Cfg {
                n, l: l.clone(), r: r.clone(), loan: loan.clone(),
                sign: None, back: false, all_gcd: false, no_prelude: true,
            };
            let cfg_back = Relay2n1Cfg {
                n, l: l.clone(), r: r.clone(), loan: loan.clone(),
                sign: None, back: true, all_gcd: false, no_prelude: true,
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
                sim.qubits[r[n] as usize] |= 1u64 << lane;
            }
            let (ops, ccx, max_w) = sim_apply_2n1(&mut sim, &cfg_fwd);
            assert_eq!(max_w, 257);
            assert_eq!(sim.phase, 0);
            for (li, &q) in loan.iter().enumerate() {
                assert_eq!(sim.qubits[q as usize], loan_init[li], "mode1 loan dirty");
            }
            for (lane, &(w, s)) in ws.iter().enumerate() {
                let k_fin = 255 - w.leading_zeros();
                let m_fin = n - k_fin;
                let mut r_lo_v = U256::ZERO;
                for i in 0..m_fin {
                    if (sim.qubits[r[i] as usize] >> lane) & 1 == 1 { r_lo_v.set_bit(i, true); }
                }
                assert_eq!(r_lo_v, U256::ZERO, "mode1 r_lo!=0 lane={lane}");
                let mut v_fin = U256::ZERO;
                for i in 0..=k_fin {
                    if (sim.qubits[r[n - i] as usize] >> lane) & 1 == 1 { v_fin.set_bit(i, true); }
                }
                assert_eq!(v_fin, w, "mode1 v_fin!=w lane={lane}");
                let mut g_fin = U256::ZERO;
                for i in 0..m_fin {
                    if (sim.qubits[l[i] as usize] >> lane) & 1 == 1 { g_fin.set_bit(i, true); }
                }
                assert_eq!(g_fin, U256::ONE, "mode1 g!=1 lane={lane}");
                let mut u_fin = U256::ZERO;
                for i in 0..k_fin {
                    if (sim.qubits[l[n - 1 - i] as usize] >> lane) & 1 == 1 { u_fin.set_bit(i, true); }
                }
                if w > U256::ONE {
                    let prod = (u_fin * s) % w;
                    assert!(prod == U256::ONE || prod == w - U256::ONE, "mode1 inv fail lane={lane}");
                }
            }
            sim_apply_2n1(&mut sim, &cfg_back);
            assert_eq!(sim.phase, 0);
            for (li, &q) in loan.iter().enumerate() {
                assert_eq!(sim.qubits[q as usize], loan_init[li]);
            }
            for (lane, &(w, s)) in ws.iter().enumerate() {
                let mut w_out = U256::ZERO;
                let mut s_out = U256::ZERO;
                for i in 0..n {
                    if (sim.qubits[l[i] as usize] >> lane) & 1 == 1 { w_out.set_bit(i, true); }
                    if (sim.qubits[r[i] as usize] >> lane) & 1 == 1 { s_out.set_bit(i, true); }
                }
                assert_eq!((w_out, s_out), (w, s), "mode1 adjoint fail lane={lane}");
                assert_eq!((sim.qubits[r[n] as usize] >> lane) & 1, 1);
            }
            eprintln!("RELAY_2N1_N128_UNSIGNED_257W: PASS 64/64 fwd+back ops={} ccx={} max_work={}", ops, ccx, max_w);
        }

        // Mode 2, 2b (S4_Walk2 no_prelude=true) & 3 (t_final_2h): 258 work wires (max_q = 623!)
        for &(all_gcd, no_prelude) in &[(true, false), (true, true), (false, false)] {
            let l: V = (0..128).collect();
            let r: V = (128..257).collect();
            let sign = 257i32;
            let loan: V = (258..624).collect();
            let cfg_fwd = Relay2n1Cfg {
                n, l: l.clone(), r: r.clone(), loan: loan.clone(),
                sign: Some(sign), back: false, all_gcd, no_prelude,
            };
            let cfg_back = Relay2n1Cfg {
                n, l: l.clone(), r: r.clone(), loan: loan.clone(),
                sign: Some(sign), back: true, all_gcd, no_prelude,
            };
            let mut sim = Simulator::new(width, 64, &mut sim_xof);
            if no_prelude {
                sim.qubits[r[n] as usize] = !0u64;
            }
            let mut loan_init = vec![0u64; loan.len()];
            for (li, &q) in loan.iter().enumerate() {
                let mut b8 = [0u8; 8];
                xof.read(&mut b8);
                let v = u64::from_le_bytes(b8);
                sim.qubits[q as usize] = v;
                loan_init[li] = v;
            }
            let gcd_u256 = |mut a: U256, mut b: U256| -> U256 {
                while b != U256::ZERO { let t = a % b; a = b; b = t; }
                a
            };
            let mut ws: Vec<(U256, U256)> = Vec::with_capacity(64);
            for lane in 0..64 {
                let (w, mut s) = if all_gcd {
                    match lane {
                        0 => (U256::from(1u64), U256::ZERO),
                        1 => (U256::from(12u64), U256::ZERO),
                        2 => (U256::from(12u64), U256::from(4u64)),
                        3 => ((U256::ONE << 127) + U256::from(12345u64), U256::ZERO),
                        4 => (U256::from(100u64) * U256::from(1000003u64), U256::from(35u64) * U256::from(1000003u64)),
                        5 => ((U256::ONE << 128) - U256::from(2u64), (U256::ONE << 127) - U256::from(2u64)),
                        _ => {
                            let mut b1 = [0u8; 32];
                            let mut b2 = [0u8; 32];
                            xof.read(&mut b1);
                            xof.read(&mut b2);
                            let mut w = U256::from_le_bytes(b1) >> 128;
                            if w == U256::ZERO { w = U256::from(19u64); }
                            let s = if lane % 7 == 0 { U256::ZERO } else { (U256::from_le_bytes(b2) >> 128) % w };
                            (w, s)
                        }
                    }
                } else {
                    let mut b1 = [0u8; 32];
                    let mut b2 = [0u8; 32];
                    xof.read(&mut b1);
                    xof.read(&mut b2);
                    let mut w = U256::from_le_bytes(b1) >> 128;
                    if w < U256::from(2u64) { w = U256::from(19u64); }
                    let mut s = (U256::from_le_bytes(b2) >> 128) % w;
                    if s == U256::ZERO { s = U256::ONE; }
                    while gcd_u256(w, s) != U256::ONE {
                        s = (s + U256::ONE) % w;
                        if s == U256::ZERO { s = U256::ONE; }
                    }
                    (w, s)
                };
                if no_prelude && (s << 1) > w {
                    s = w - s;
                }
                ws.push((w, s));
                for i in 0..n {
                    if w.bit(i) { sim.qubits[l[i] as usize] |= 1u64 << lane; }
                    if s.bit(i) { sim.qubits[r[i] as usize] |= 1u64 << lane; }
                }
            }
            let (ops, ccx, max_w) = sim_apply_2n1(&mut sim, &cfg_fwd);
            assert_eq!(max_w, 258);
            assert_eq!(sim.phase, 0);
            for (li, &q) in loan.iter().enumerate() {
                assert_eq!(sim.qubits[q as usize], loan_init[li]);
            }
            for (lane, &(w, s)) in ws.iter().enumerate() {
                let g = gcd_u256(w, s);
                let wp = w / g;
                let k_fin = 255 - wp.leading_zeros();
                let m_fin = n - k_fin;
                let mut r_lo_v = U256::ZERO;
                for i in 0..m_fin {
                    if (sim.qubits[r[i] as usize] >> lane) & 1 == 1 { r_lo_v.set_bit(i, true); }
                }
                assert_eq!(r_lo_v, U256::ZERO, "signed r_lo!=0 ag={all_gcd} np={no_prelude} lane={lane}");
                let mut v_fin = U256::ZERO;
                for i in 0..=k_fin {
                    if (sim.qubits[r[n - i] as usize] >> lane) & 1 == 1 { v_fin.set_bit(i, true); }
                }
                assert_eq!(v_fin, wp, "signed v_fin!=wp ag={all_gcd} np={no_prelude} lane={lane}");
                let mut g_fin = U256::ZERO;
                for i in 0..m_fin {
                    if (sim.qubits[l[i] as usize] >> lane) & 1 == 1 { g_fin.set_bit(i, true); }
                }
                assert_eq!(g_fin, g, "signed g_fin!=g ag={all_gcd} np={no_prelude} lane={lane}");
                let mut u_fin = U256::ZERO;
                for i in 0..k_fin {
                    if (sim.qubits[l[n - 1 - i] as usize] >> lane) & 1 == 1 { u_fin.set_bit(i, true); }
                }
                let sg = (sim.qubits[sign as usize] >> lane) & 1;
                if s != U256::ZERO && wp > U256::ONE {
                    let sp = s / g;
                    let rhs = if sg == 0 { U256::ONE } else { wp - U256::ONE };
                    assert_eq!((u_fin * sp) % wp, rhs, "signed inv fail ag={all_gcd} np={no_prelude} lane={lane}");
                }
            }
            sim_apply_2n1(&mut sim, &cfg_back);
            assert_eq!(sim.phase, 0);
            assert_eq!(sim.qubits[sign as usize], 0);
            assert_eq!(sim.qubits[r[n] as usize], if no_prelude { !0u64 } else { 0 });
            for (li, &q) in loan.iter().enumerate() {
                assert_eq!(sim.qubits[q as usize], loan_init[li]);
            }
            for (lane, &(w, s)) in ws.iter().enumerate() {
                let mut w_out = U256::ZERO;
                let mut s_out = U256::ZERO;
                for i in 0..n {
                    if (sim.qubits[l[i] as usize] >> lane) & 1 == 1 { w_out.set_bit(i, true); }
                    if (sim.qubits[r[i] as usize] >> lane) & 1 == 1 { s_out.set_bit(i, true); }
                }
                assert_eq!((w_out, s_out), (w, s), "signed adjoint mismatch ag={all_gcd} np={no_prelude} lane={lane}");
            }
            eprintln!("RELAY_2N1_N128_SIGNED_258W_AG={}_NP={}: PASS 64/64 fwd+back ops={} ccx={} max_work={}", all_gcd, no_prelude, ops, ccx, max_w);
        }
    }

    #[inline(never)]
    fn run_post624_pipeline(
        prefix: &[crate::point_add::Row],
        raw_rows: &[crate::point_add::Row],
        capture_parity: bool,
    ) -> (usize, usize, u16, Vec<crate::circuit::Op>) {
        use crate::circuit::OperationType;
        use crate::point_add::cuts_628_wire::AlgebraSink;
        use crate::point_add::post_pass::{StreamPostConfig, StreamPostPass, TailSchnSwpSink};
        use crate::point_add::row_a_post::{almond_post::OpFoldSink, RowAChainSink};
        use crate::point_add::Row;

        let mut final_ops = 0usize;
        let mut final_ccx = 0usize;
        let mut max_q = 0u16;
        let mut post_ops: Vec<crate::circuit::Op> = Vec::new();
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
                    if capture_parity {
                        post_ops.push(*op);
                    }
                }
            });
            let mut tail = TailSchnSwpSink::new_default(|rows: &[Row]| {
                fold.push_rows(rows);
            });
            let mut rowa = RowAChainSink::new(624, |rows: &[Row]| {
                tail.push_slice(rows);
            });
            let mut alg = AlgebraSink::new(624, |rows: &[Row]| {
                rowa.push_slice(rows);
            });
            let mut sp_cfg = StreamPostConfig::default();
            sp_cfg.max_width = 624;
            sp_cfg.log = false;
            let mut pp = StreamPostPass::new(sp_cfg, |rows: &[Row]| {
                alg.push_slice(rows);
            });
            pp.push_slice(prefix);
            pp.push_row([15, 768, N, N]);
            pp.enter_body_scope();
            pp.push_slice(raw_rows);
            pp.enter_finish_scope();
            pp.push_row([16, 768, N, N]);
            pp.finish();
            alg.finish();
            rowa.finish();
            tail.finish();
            fold.finish();
        }
        (final_ops.saturating_sub(514), final_ccx, max_q, post_ops)
    }

    #[test]
    fn test_relay_2n1_post624_cert() {
        std::thread::Builder::new()
            .stack_size(64 * 1024 * 1024)
            .spawn(test_relay_2n1_post624_cert_inner)
            .expect("spawn 64MiB thread")
            .join()
            .expect("test_relay_2n1_post624_cert_inner panicked");
    }

    fn test_relay_2n1_post624_cert_inner() {
        use crate::point_add::post_pass::set_pp_ops_clean;
        use crate::point_add::Row;

        set_pp_ops_clean(true);
        let n = 128usize;
        let l: V = (0..128).collect();
        let r: V = (128..257).collect();
        let sign = 257i32;
        let loan_u: V = (257..624).collect();
        let loan_s: V = (258..624).collect();

        let mut prefix: Vec<Row> = Vec::with_capacity(512);
        for i in 0..256u16 {
            prefix.push([2, 0, i, N]);
        }
        for i in 0..256u16 {
            prefix.push([2, 1, 256 + i, N]);
        }

        let cases: Vec<(&str, Relay2n1Cfg)> = vec![
            (
                "257W_UNSIGNED_I2I10",
                Relay2n1Cfg {
                    n, l: l.clone(), r: r.clone(), loan: loan_u.clone(),
                    sign: None, back: false, all_gcd: false, no_prelude: true,
                },
            ),
            (
                "258W_SIGNED_ALLGCD_S4",
                Relay2n1Cfg {
                    n, l: l.clone(), r: r.clone(), loan: loan_s.clone(),
                    sign: Some(sign), back: false, all_gcd: true, no_prelude: false,
                },
            ),
            (
                "258W_SIGNED_COPRIME_TF",
                Relay2n1Cfg {
                    n, l: l.clone(), r: r.clone(), loan: loan_s.clone(),
                    sign: Some(sign), back: true, all_gcd: false, no_prelude: false,
                },
            ),
        ];

        for (label, cfg) in &cases {
            let mut raw_rows: Vec<Row> = Vec::with_capacity(26_000_000);
            let mut raw_ccx = 0usize;
            let mut sec_counts = [(0usize, 0usize); 10];
            let do_prof = *label == "257W_UNSIGNED_I2I10";
            emit_2n1_stream_profiled(
                cfg,
                Relay2n1Opts::PROD,
                if do_prof { Some(&mut sec_counts) } else { None },
                |kind, a, b, t| {
                    let row = match kind {
                        0 => [6u16, t, N, N],
                        1 => [8u16, b, t, N],
                        2 => { raw_ccx += 1; [13u16, a, b, t] }
                        _ => unreachable!(),
                    };
                    raw_rows.push(row);
                },
            )
            .expect("emit_2n1_stream");
            if do_prof {
                let names = [
                    "0:prelude_post", "1:k0", "2:step12_notst", "3:q1",
                    "4:grpA_b0", "5:grpB_b0", "6:main_entry_top", "7:main_div",
                    "8:main_mac", "9:main_tail_exit",
                ];
                for i in 0..10 {
                    eprintln!("  SEC {:16} raw={:10} ccx={:10}", names[i], sec_counts[i].0, sec_counts[i].1);
                }
            }
            let raw = raw_rows.len();
            let capture_parity = *label == "258W_SIGNED_ALLGCD_S4";
            let (final_body, final_ccx, max_q, post_ops) =
                run_post624_pipeline(&prefix, &raw_rows, capture_parity);
            assert!(max_q <= 623, "max_q overflow: {}", max_q);
            eprintln!(
                "RELAY2N1_POST624 {:22} raw={:10} raw_ccx={:10} | POST624={:10} post_ccx={:10} max_q={}",
                label, raw, raw_ccx, final_body, final_ccx, max_q
            );
            if capture_parity {
                let mut hx = Shake256::default();
                hx.update(b"relay2n1-post624-parity-in");
                let mut xof = hx.finalize_xof();
                let mut init_q = vec![0u64; 624];
                for q in 0..512 {
                    let mut b8 = [0u8; 8];
                    xof.read(&mut b8);
                    init_q[q] = u64::from_le_bytes(b8);
                }
                init_q[sign as usize] = 0;
                init_q[r[n] as usize] = 0;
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
                    hs.update(b"relay2n1-post624-parity-sim");
                    let mut sx = hs.finalize_xof();
                    let mut sim = Simulator::new(624, 65_535, &mut sx);
                    sim.qubits.copy_from_slice(&init_q);
                    let mut st = SimExecState::new();
                    sim.apply_chunk(&mut st, ops.iter());
                    (sim.qubits, sim.phase)
                };
                let raw_ops_vec: Vec<crate::circuit::Op> = raw_rows.iter().map(|&r| row_to_op(r)).collect();
                let res_raw = run_sim(&raw_ops_vec);
                let res_post = run_sim(&post_ops);
                assert_eq!(res_raw, res_post, "RELAY2N1 POST624 parity mismatch vs RAW!");
                let mut mut_ops = post_ops.clone();
                let mid = mut_ops.len() / 2;
                mut_ops.remove(mid);
                let res_mut = run_sim(&mut_ops);
                assert_ne!(res_raw, res_mut, "RELAY2N1 mutant was NOT caught!");
                eprintln!("RELAY2N1_POST624_PARITY_64x64: PASS (0/64 diff, phase=0x{:x}, mutant_caught=1/1)", res_post.1);
            }
        }
        set_pp_ops_clean(false);
    }

    #[inline(never)]
    pub(crate) fn run_prod_post624_rows(
        raw_rows: &[crate::point_add::Row],
        clean_init_wires: &[i32],
    ) -> (usize, usize, usize, usize, u16, u16, Vec<crate::circuit::Op>) {
        use crate::circuit::{BitId, OperationType, NO_BIT, NO_QUBIT};
        use crate::point_add::cuts_628_wire::AlgebraSink;
        use crate::point_add::post_pass::{
            self, StreamPostConfig, StreamPostPass, TailSchnSwpSink, WholeCleanupSink, WHOLE_CLEANUP_SCRATCH,
        };
        use crate::point_add::row_a_post::{self, almond_post::OpFoldSink, cleanup::OPS_NO_JOIN_MERGE};
        use crate::point_add::Row;
        use std::sync::{atomic::Ordering, mpsc};

        row_a_post::ROW_A_MBU_CAP.store(50_000_000, Ordering::Relaxed);
        row_a_post::ROW_A_CLEARS_FIRST.store(true, Ordering::Relaxed);
        row_a_post::ROW_A_LOAN_CAP.store(0, Ordering::Relaxed);
        OPS_NO_JOIN_MERGE.store(false, Ordering::Relaxed);
        post_pass::set_pp_ops_flags(true, true, true, false, true, false, false);
        let cfg = StreamPostConfig {
            max_width: 624, cut_lo: 10_000_000, cut_hi: 12_000_000, threads: 4,
            run_pre_peephole: true, tight_chunk_width: true, log: false, ..StreamPostConfig::default()
        };
        let (tx_a, rx_a) = mpsc::sync_channel::<Vec<Row>>(16);
        let (tx_r, rx_r) = mpsc::sync_channel::<Vec<Row>>(16);
        let (tx_t, rx_t) = mpsc::sync_channel::<Vec<Row>>(4);
        let res = std::thread::scope(|sc| {
            let ha = std::thread::Builder::new().stack_size(16 << 20).spawn_scoped(sc, move || {
                let mut alg = AlgebraSink::new(624, |rows: &[Row]| { if !rows.is_empty() { tx_r.send(rows.to_vec()).unwrap(); } });
                while let Ok(c) = rx_a.recv() { alg.push_slice(&c); }
                alg.finish();
            }).unwrap();
            let hr = std::thread::Builder::new().stack_size(16 << 20).spawn_scoped(sc, move || {
                row_a_post::run_pipelined(rx_r, 624, |rows: &[Row]| { if !rows.is_empty() { tx_t.send(rows.to_vec()).unwrap(); } });
            }).unwrap();
            let ht = std::thread::Builder::new().stack_size(16 << 20).spawn_scoped(sc, move || {
                let (mut out_ops, mut b_ops, mut b_ccx, mut b_ccz, mut b_hmr) = (Vec::new(), 0, 0, 0, 0);
                let (mut max_q, mut max_b, mut in_b, mut dep) = (0u16, 0u16, false, 0i64);
                let mut fold = OpFoldSink::new_q624_prod(|op: &crate::circuit::Op| {
                    if !in_b && op.kind == OperationType::PushCondition && op.c_condition == BitId(768) {
                        in_b = true; dep = 1; out_ops.push(*op); return;
                    }
                    if !in_b { return; }
                    out_ops.push(*op);
                    if op.kind == OperationType::PushCondition { dep += 1; }
                    else if op.kind == OperationType::PopCondition { dep -= 1; if dep == 0 { in_b = false; return; } }
                    b_ops += 1;
                    match op.kind { OperationType::CCX => b_ccx += 1, OperationType::CCZ => b_ccz += 1, OperationType::Hmr => b_hmr += 1, _ => {} }
                    for &q in &[op.q_target, op.q_control1, op.q_control2] { if q != NO_QUBIT { max_q = max_q.max(q.0 as u16); } }
                    for &b in &[op.c_target, op.c_condition] {
                        if b != NO_BIT { let v = b.0 as u16; if v != 768 && v != 63997 && v != 65534 && v < 65400 { max_b = max_b.max(v); } }
                    }
                });
                {
                    let mut wc = WholeCleanupSink::new(624, WHOLE_CLEANUP_SCRATCH, u64::MAX, |r: &[Row]| fold.push_rows(r));
                    let mut tail = TailSchnSwpSink::new_default(|r: &[Row]| wc.push_slice(r));
                    while let Ok(c) = rx_t.recv() { tail.push_slice(&c); }
                    tail.finish(); wc.finish();
                }
                fold.finish();
                (b_ops, b_ccx, b_ccz, b_hmr, max_q, max_b, out_ops)
            }).unwrap();
            let mut sp = StreamPostPass::new(cfg, |c: &[Row]| { if !c.is_empty() { tx_a.send(c.to_vec()).unwrap(); } });
            let mut prefix: Vec<Row> = Vec::with_capacity(800);
            for i in 0..256u16 { prefix.push([2, 0, i, N]); }
            for i in 256..512u16 { prefix.push([2, 1, i, N]); }
            for q in 512..624u16 { prefix.push([6, q, 60_000 + (q - 512), N]); }
            for (idx, &cw) in clean_init_wires.iter().enumerate() { prefix.push([12, cw as u16, 65200 + idx as u16, N]); }
            prefix.push([15, 768, N, N]);
            sp.set_piece_width_cap(624);
            sp.push_slice(&prefix);
            sp.enter_body_scope();
            sp.push_slice(raw_rows);
            sp.enter_finish_scope();
            sp.push_row([16, N, N, N]);
            sp.finish();
            drop(tx_a);
            ha.join().unwrap(); hr.join().unwrap(); ht.join().unwrap()
        });
        row_a_post::ROW_A_MBU_CAP.store(0, Ordering::Relaxed);
        post_pass::set_pp_ops_clean(false);
        assert!(res.4 <= 623 && res.5 <= 65199, "POST624 bounds: maxq={} maxb={}", res.4, res.5);
        res
    }

    #[test]
    fn test_relay_2n1_mbu_full_cert() {
        std::thread::Builder::new().stack_size(64 << 20).spawn(|| {
            use crate::point_add::Row;
            let (n, sign, sc_bit) = (128usize, 257i32, 65032u16);
            let (l, r): (V, V) = ((0..128).collect(), (128..257).collect());
            let sim_rows = |rows: &[Row], start_q: &[u64], seed: &[u8]| -> (Vec<u64>, u64, u64, f64) {
                let mut h = Shake256::default(); h.update(seed); let mut sx = h.finalize_xof();
                let mut sim = Simulator::new(624, 65_535, &mut sx);
                sim.qubits.copy_from_slice(start_q);
                let mut st = SimExecState::new();
                let mut buf = Vec::with_capacity(8192);
                for ch in rows.chunks(8192) { buf.clear(); buf.extend(ch.iter().map(|&x| row_to_op(x))); sim.apply_chunk(&mut st, buf.iter()); }
                (sim.qubits, sim.phase, sim.bits[sc_bit as usize], sim.stats.toffoli_gates as f64 / 64.0)
            };
            let cases: &[(&str, usize, bool, bool, bool, bool, &[i32])] = &[
                ("I2_inv_body", 6, false, true, false, false, &[]),
                ("S2_Walk1", 2, true, false, false, true, &[258, 259]),
                ("S4_Walk2", 2, true, true, true, true, &[]),
                ("S6b_Walk3_c1", 4, true, false, false, true, &[258]),
            ];
            let (mut tot_b, mut tot_s, mut tot_e, mut tot_h) = (0.0f64, 0.0f64, 0.0f64, 0usize);
            for &(name, mult, all_gcd, no_prelude, scaled, has_sign, clean) in cases {
                let mut hx = Shake256::default(); hx.update(name.as_bytes()); let mut xof = hx.finalize_xof();
                let mut init_q = vec![0u64; 624];
                for q in &mut init_q { let mut b8 = [0u8; 8]; xof.read(&mut b8); *q = u64::from_le_bytes(b8); }
                for &cw in clean { init_q[cw as usize] = 0; }
                if has_sign { init_q[sign as usize] = 0; }
                init_q[r[n] as usize] = if no_prelude { u64::MAX } else { 0 };
                for lane in 0..64 {
                    let (mut w, mut s) = (U256::ZERO, U256::ZERO);
                    for i in 0..n {
                        if (init_q[l[i] as usize] >> lane) & 1 == 1 { w.set_bit(i, true); }
                        if (init_q[r[i] as usize] >> lane) & 1 == 1 { s.set_bit(i, true); }
                    }
                    match lane {
                        0 => { w = U256::from(1u64); s = U256::ZERO; }
                        1 => { w = U256::from(2u64); s = U256::from(1u64); }
                        2 if all_gcd => { w = U256::from(12u64); s = U256::ZERO; }
                        3 if all_gcd => { w = U256::from(120u64); s = U256::from(48u64); }
                        _ => {
                            if w < U256::from(3u64) { w = U256::from(3u64 + lane as u64 * 2); }
                            if !all_gcd {
                                w |= U256::from(1u64); s %= w;
                                if no_prelude && s + s > w { s = w - s; }
                                if s.is_zero() { s = U256::from(1u64); }
                                loop {
                                    let (mut x, mut y) = (w, s);
                                    while !y.is_zero() { let t = x % y; x = y; y = t; }
                                    if x == U256::from(1u64) { break; }
                                    s += U256::from(1u64);
                                    if s >= w || (no_prelude && s + s > w) { s = U256::from(1u64); break; }
                                }
                            } else { s %= w; if no_prelude && s + s > w { s = w - s; } }
                        }
                    }
                    if scaled && !w.bit(0) && !s.bit(0) { init_q[623] &= !(1u64 << lane); }
                    for i in 0..n {
                        if w.bit(i) { init_q[l[i] as usize] |= 1 << lane; } else { init_q[l[i] as usize] &= !(1 << lane); }
                        if s.bit(i) { init_q[r[i] as usize] |= 1 << lane; } else { init_q[r[i] as usize] &= !(1 << lane); }
                    }
                }
                let loan: V = (if has_sign { 258 } else { 257 }..624).filter(|q| !clean.contains(q)).collect();
                let mk_cfg = |back| Relay2n1Cfg { n, l: l.clone(), r: r.clone(), loan: loan.clone(), sign: has_sign.then_some(sign), back, all_gcd, no_prelude };
                let (mut base_rows, mut mbu_fwd, mut mbu_back) = (Vec::new(), Vec::new(), Vec::new());
                let mut bsink = |k: u8, a: u16, b: u16, t: u16| base_rows.push(match k { 0 => [6, t, N, N], 1 => [8, b, t, N], 2 => [13, a, b, t], _ => unreachable!() });
                if scaled {
                    emit_scaled(&mk_cfg(false), &mut bsink).unwrap();
                    emit_scaled_mbu(&mk_cfg(false), sc_bit, |r| mbu_fwd.push(r)).unwrap();
                    emit_scaled_mbu(&mk_cfg(true), sc_bit, |r| mbu_back.push(r)).unwrap();
                } else {
                    emit_2n1_canonical(&mk_cfg(false), clean, &mut bsink).unwrap();
                    emit_2n1_canonical_mbu(&mk_cfg(false), clean, sc_bit, |r| mbu_fwd.push(r)).unwrap();
                    emit_2n1_canonical_mbu(&mk_cfg(true), clean, sc_bit, |r| mbu_back.push(r)).unwrap();
                }
                let (qb0, pb0, _, _) = sim_rows(&base_rows, &init_q, b"rb");
                let (qm0, pm0, sm0, _) = sim_rows(&mbu_fwd, &init_q, b"rm");
                let (qr0, pr0, sr0, _) = sim_rows(&mbu_back, &qm0, b"rk");
                assert!(pb0 == 0 && pm0 == 0 && sm0 == 0 && pr0 == 0 && sr0 == 0 && qm0 == qb0 && qr0 == init_q, "{name} RAW fail");
                let mut ci = clean.to_vec();
                if has_sign { ci.push(sign); }
                if !no_prelude { ci.push(r[n]); }
                let (bp_o, _, _, _, _, _, bp_v) = run_prod_post624_rows(&base_rows, &ci);
                let (mp_o, mp_x, mp_z, mp_h, mp_q, mp_b, mp_v) = run_prod_post624_rows(&mbu_fwd, &ci);
                let (_, _, _, _, _, _, mb_v) = run_prod_post624_rows(&mbu_back, clean);
                let (mut bp_e, mut mp_e) = (0.0, 0.0);
                for (tag, m768) in [("A", u64::MAX), ("B", 0u64), ("C", 0xaaaa_aaaa_aaaa_aaaa)] {
                    let run = |ops: &[crate::circuit::Op], sq: &[u64], sd: &[u8]| {
                        let mut h = Shake256::default(); h.update(sd); let mut sx = h.finalize_xof();
                        let mut sim = Simulator::new(624, 65_535, &mut sx);
                        sim.qubits.copy_from_slice(sq); sim.bits[768] = m768;
                        let mut st = SimExecState::new(); sim.apply_chunk(&mut st, ops.iter());
                        let ls = (65032..=65199).fold(0u64, |acc, bi| acc | sim.bits[bi]);
                        (sim.qubits, sim.phase, ls, sim.stats.toffoli_gates as f64 / 64.0)
                    };
                    let (qb, phb, _, tb) = run(&bp_v, &init_q, b"pb");
                    let (qm, phm, lsm, tm) = run(&mp_v, &init_q, b"pm");
                    let (qr, phr, lsr, _) = run(&mb_v, &qm, b"pk");
                    assert!(qm == qb && phm == phb && phm == 0 && lsm == 0 && qr == init_q && phr == 0 && lsr == 0, "{name} POST {tag} fail");
                    if m768 == u64::MAX { bp_e = tb; mp_e = tm; }
                }
                eprintln!("RELAY_MBU {name:<13} (x{mult}) ops {bp_o}->{mp_o} static_T={} exec_T={mp_e:.1} (dT={:+.1}) Hmr={mp_h} maxq={mp_q} maxb={mp_b}", mp_x + mp_z, mp_e - bp_e);
                tot_b += bp_e * mult as f64; tot_s += (mp_x + mp_z) as f64 * mult as f64; tot_e += mp_e * mult as f64; tot_h += mp_h * mult;
            }
            eprintln!("RELAY_MBU_14WALK_TOTAL base={tot_b:.0} static={tot_s:.0} exec={tot_e:.1} dT={:+.1} Hmr={tot_h} T/Hmr={:.2}", tot_e - tot_b, (tot_b - tot_e) / tot_h.max(1) as f64);
        }).unwrap().join().unwrap();
    }
}
