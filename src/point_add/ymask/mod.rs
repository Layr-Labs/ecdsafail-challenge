//! Standalone Y_mask multiply. The item maps are supplied by the platform.
//! The signed relay is the cleared t11c Rev 1.1 with its standalone main omitted.
//! Shared TTK and dirty-control primitives follow that module and the t11j audit.
#![allow(dead_code)]
use super::{Row, NONE as N};
mod relay;
type V = Vec<i32>;
type S = [i32];
type G = Vec<Row>;
struct C {
    g: G,
    width: usize,
}
impl C {
    fn rev(&mut self, f: impl FnOnce(&mut C)) {
        let p = self.g.len();
        f(self);
        self.g[p..].reverse()
    }
    fn raw(&mut self, a: i32, b: i32, z: i32) {
        assert!(z >= 0 && z < self.width as i32 && a != z && b != z && (a != b || a < 0));
        let (a, b, z) = (a as u16, b as u16, z as u16);
        self.g.push(if a == N {
            [6, z, N, N]
        } else if b == N {
            [8, a, z, N]
        } else {
            [13, a, b, z]
        })
    }
    fn x(&mut self, z: i32) {
        self.raw(-1, -1, z)
    }
    fn cx(&mut self, a: i32, z: i32) {
        self.raw(a, -1, z)
    }
    fn xs(&mut self, a: &S) {
        for &z in a {
            self.x(z)
        }
    }
    fn op(&mut self, c: &S, z: i32) {
        if c.len() <= 2 {
            self.raw(*c.first().unwrap_or(&-1), *c.get(1).unwrap_or(&-1), z);
            return;
        }
        let mut mask = [false; 630];
        mask[z as usize] = true;
        for &q in c {
            assert!(!mask[q as usize]);
            mask[q as usize] = true;
        }
        let b: V = (0..self.width as i32)
            .rev()
            .filter(|&q| !mask[q as usize])
            .take(c.len() - 2)
            .collect();
        let n = c.len();
        for s in 0..2 {
            if s == 0 {
                self.raw(c[0], c[1], b[0])
            }
            for i in 1..n - 2 {
                self.raw(c[i + 1], b[i - 1], b[i])
            }
            self.raw(c[n - 1], b[n - 3], z);
            for i in (1..n - 2).rev() {
                self.raw(c[i + 1], b[i - 1], b[i])
            }
            if s == 0 {
                self.raw(c[0], c[1], b[0])
            }
        }
    }
    fn zero(&mut self, a: &S, z: i32) {
        self.xs(a);
        self.op(a, z);
        self.xs(a)
    }
    fn swap(&mut self, c: &S, a: i32, b: i32) {
        if a != b {
            self.cx(a, b);
            self.op(&cat1(c, b), a);
            self.cx(a, b)
        }
    }
    fn rot(&mut self, c: &S, a: &S, s: i64) {
        let n = a.len();
        let s = (-s).rem_euclid(n as i64) as usize;
        for i in 0..n {
            let j = (s + n - i) % n;
            if i < j {
                self.swap(c, a[i], a[j])
            }
        }
        for i in 1..n {
            if i < n - i {
                self.swap(c, a[i], a[n - i])
            }
        }
    }
    // TTK addition and XOR comparison from the cleared signed relay. lt toggles for b < a.
    fn add(&mut self, c: &[i32], a: &[i32], b: &[i32], h: Option<i32>) {
        let n = a.len();
        let k = n - 1;
        if n == 1 {
            if let Some(h) = h {
                self.op(&cat(c, &[a[0], b[0]]), h);
            }
            self.op(&cat1(c, a[0]), b[0]);
            return;
        }
        for i in 1..n {
            self.raw(a[i], -1, b[i]);
        }
        if let Some(h) = h {
            self.op(&cat1(c, a[k]), h);
        }
        for i in (1..=n - 2).rev() {
            self.raw(a[i], -1, a[i + 1]);
        }
        for i in 0..n - 1 {
            self.raw(b[i], a[i], a[i + 1]);
        }
        if let Some(h) = h {
            self.op(&cat(c, &[b[k], a[k]]), h);
        }
        self.op(&cat1(c, a[k]), b[k]);
        for i in (0..=n - 2).rev() {
            self.raw(b[i], a[i], a[i + 1]);
            self.op(&cat1(c, a[i]), b[i]);
        }
        for i in 1..n - 1 {
            self.raw(a[i], -1, a[i + 1]);
        }
        for i in 1..n {
            self.raw(a[i], -1, b[i]);
        }
    }

    fn lt(&mut self, c: &[i32], a: &[i32], b: &[i32], h: i32) {
        let n = a.len();
        let k = n - 1;
        self.xs(b);
        if n == 1 {
            self.op(&cat(c, &[a[0], b[0]]), h);
            self.raw(-1, -1, b[0]);
            return;
        }
        for i in 1..n {
            self.raw(a[i], -1, b[i]);
        }
        self.op(&cat1(c, a[k]), h);
        for i in (1..=n - 2).rev() {
            self.raw(a[i], -1, a[i + 1]);
        }
        for i in 0..n - 1 {
            self.raw(b[i], a[i], a[i + 1]);
        }
        self.op(&cat(c, &[b[k], a[k]]), h);
        for i in (0..=n - 2).rev() {
            self.raw(b[i], a[i], a[i + 1]);
        }
        for i in 1..n - 1 {
            self.raw(a[i], -1, a[i + 1]);
        }
        for i in 1..n {
            self.raw(a[i], -1, b[i]);
        }
        self.xs(b);
    }

    // Dirty prefix fanout. Each tap sees the dirty baseline twice and the prefix once.
    fn prefix(&mut self, a: &S, d: &S, mut tap: impl FnMut(&mut C, usize, i32)) {
        let n = a.len();
        assert!(n > 0 && d.len() >= n - 1);
        tap(self, 0, a[0]);
        for start in [1usize, 2] {
            for i in start..n {
                self.raw(a[i], if i == 1 { a[0] } else { d[i - 2] }, d[i - 1]);
            }
            for i in (1..n).rev() {
                tap(self, i, d[i - 1]);
                if i >= start {
                    self.raw(a[i], if i == 1 { a[0] } else { d[i - 2] }, d[i - 1]);
                }
            }
        }
    }
    // XOR the bit of b at the least set bit of nonzero a, optionally minus a known prefix.
    fn pick(&mut self, a: &S, b: &S, z: i32, d: &S, bit: impl Fn(usize) -> bool) {
        self.cx(b[0], z);
        if bit(0) {
            self.x(z)
        }
        let pre = &a[..a.len() - 1];
        self.xs(pre);
        self.prefix(pre, d, |g, i, h| {
            g.cx(b[i], b[i + 1]);
            if bit(i) != bit(i + 1) {
                g.x(b[i + 1])
            }
            g.raw(h, b[i + 1], z);
            if bit(i) != bit(i + 1) {
                g.x(b[i + 1])
            }
            g.cx(b[i], b[i + 1]);
        });
        self.xs(pre)
    }
    // Compute p mod r by public binary Horner. After subtracting r the bit at ctz(r)
    // differs from the same prefix bit precisely when this step subtracted r.
    fn pmod(&mut self, r: &S, b: &S, hi: i32, f: i32, loan: &S) {
        let mut a = cat1(b, hi);
        let p = |i: usize| i < 256 && (i > 32 || ((0x1000003d1u64 - 1) >> i) & 1 == 0);
        for j in (0..256).rev() {
            a.rotate_right(1);
            if p(j) {
                self.x(a[0]);
            }
            let (h, y) = a.split_last().unwrap();
            self.x(f);
            self.cx(*h, f);
            self.lt(&[], r, y, f);
            self.rev(|g| g.add(&[f], r, y, Some(*h)));
            self.pick(r, y, f, loan, |i| p(j + i));
        }
        self.permute(&a, &cat1(b, hi));
    }
    fn permute(&mut self, from: &S, to: &S) {
        let mut a = from.to_vec();
        for i in 0..a.len() {
            if a[i] != to[i] {
                let j = a.iter().position(|&v| v == to[i]).unwrap();
                self.swap(&[], a[i], a[j]);
                a.swap(i, j);
            }
        }
    }
    // Controlled increment from a dirty word d. x-d-~d=x+1.
    fn inc(&mut self, c: &S, x: &S, d: &S) {
        if x.is_empty() {
            return;
        }
        let d = &d[..x.len()];
        self.rev(|g| g.add(c, d, x, None));
        self.xs(d);
        self.rev(|g| g.add(c, d, x, None));
        self.xs(d);
    }
    fn asymmetric(&mut self, c: &S, a: &S, b: &S, f: i32, d: &S) {
        if b.len() <= a.len() {
            self.add(c, &a[..b.len()], b, None);
            return;
        }
        let (lo, hi) = b.split_at(a.len());
        self.add(c, a, lo, Some(f));
        self.inc(&[f], hi, d);
        self.lt(c, a, lo, f);
    }
    fn fold(&mut self, k: &S, y: &S, f: i32, d: &S) {
        for i in [0, 4, 6, 10, 32] {
            let part = |g: &mut C| g.asymmetric(&[], k, &y[i..], f, d);
            if i == 6 {
                self.rev(part)
            } else {
                part(self)
            }
        }
    }
    // C=2^256-p. Increment a suffix for each set bit.
    fn plus_c(&mut self, en: &S, b: &S, d: &S) {
        for i in [0, 4, 6, 7, 8, 9, 32] {
            self.inc(en, &b[i..], d)
        }
    }
    fn shift(&mut self, control: &S, b: &S, flag: i32, dir: i64) {
        // Rotate by ctz(control). bit j of ctz toggles at every multiple of 2^j.
        for j in 0..8 {
            let test = |g: &mut C| {
                for i in (1 << j..control.len()).step_by(1 << j) {
                    g.zero(&control[..i], flag)
                }
            };
            test(self);
            self.rot(&[flag], b, dir * (1 << j));
            self.rev(test)
        }
    }
    fn mul1(&mut self, r: &S, y: &S, k: &S, h: &S, pass: &S) {
        let (ov, f, en) = (h[0], h[1], h[2]);
        let n = r.len();
        let d = cat(&cat(r, k), pass);
        // Pre-double w modulo p once per trailing zero in r. Adding C to
        // 2w produces the reduction decision in bit 256, erased by output parity.
        let tab = &k[..33];
        for j in [0, 4, 6, 7, 8, 9, 32] {
            self.x(tab[j])
        }
        let pool = cat(&cat(r, &k[33..]), pass);
        for j in 1..n {
            self.zero(&r[..j], en);
            let yy = cat1(y, ov);
            self.rot(&[en], &yy, 1);
            self.asymmetric(&[en], tab, &yy, f, &pool);
            // undo C if active and no overflow. Separate control prevents ov alias.
            self.x(ov);
            self.raw(ov, en, h[3]);
            self.rev(|g| g.asymmetric(&[h[3]], tab, y, f, &pool));
            self.raw(ov, en, h[3]);
            self.x(ov);
            self.raw(en, y[0], ov);
            self.zero(&r[..j], en);
        }
        for j in [0, 4, 6, 7, 8, 9, 32] {
            self.x(tab[j])
        }
        // t11k Phase A, including the high bit of the controlled sum.
        let mut carry = k.to_vec();
        let mut extra = ov;
        let mut result = V::new();
        for &q in y {
            self.add(&[q], r, &carry, Some(extra));
            self.x(q);
            self.cx(extra, q);
            self.lt(&[], r, &carry, q);
            result.push(carry.remove(0));
            carry.push(extra);
            extra = q;
        }
        result.extend(&carry);
        self.permute(&cat1(&result, extra), &cat1(&cat(y, k), ov));
        self.shift(r, &cat(y, k), f, -1);
        // Y = low + C*high (mod p), q = high + reduction.
        let ext = cat1(y, ov);
        let dd = cat(r, pass);
        self.fold(k, &ext, f, &dd);
        let big = cat(&d, &h[2..]);
        self.plus_c(&[], &ext, &big);
        self.x(ov);
        self.rev(|g| g.plus_c(&[ov], y, &big));
        self.x(ov);
        self.inc(&[ov], k, &dd);
        // (Y - C*q) mod 2^256 is the original low word. Its borrow is ov.
        self.rev(|g| g.fold(k, &ext, f, &dd));
        self.fold(k, y, f, &dd);
    }
    // |r,0> -> |r,p^-1 mod r>. The only special pair is (1,0).
    #[cfg(test)]
    fn inv(&mut self, r: &S, u: &S, h: &S, loan: &S) {
        self.inv_inner(r, u, h, loan, false);
    }
    fn inv_inner(&mut self, r: &S, u: &S, h: &S, loan: &S, spare: bool) {
        let n = r.len();
        let l = cat1(r, h[0]);
        let b = cat1(u, h[1]);
        self.pmod(r, u, h[0], h[1], loan);
        let cfg = relay::SignedRelayCfg {
            n,
            l: l.clone(),
            r: b.clone(),
            loan: loan.to_vec(),
            fire: h[2],
            sign: Some(h[3]),
            back: false,
            all_gcd: false,
            normalize_pos: true,
        };
        relay::emit_stream(&cfg, spare, |kind, a, b, t| {
            self.g.push(match kind {
                0 => [6, t, N, N],
                1 => [8, b, t, N],
                2 => [13, a, b, t],
                _ => unreachable!(),
            })
        })
        .unwrap();
        self.x(l[0]);
        let rev = |v: &S| v[1..].iter().rev().copied().collect::<V>();
        self.permute(
            &cat(&cat(&rev(&b), &rev(&l)), &[l[0], b[0]]),
            &cat(&cat(r, u), &h[..2]),
        );
        // sign = [2u>r] XOR [r=1].
        self.lt(&[], &cat(&[h[0]], u), &cat1(r, h[1]), h[3]);
        self.zero(&r[1..], h[3]);
    }
    fn mask(&mut self, r: &S, y: &S, u: &S, f: i32, pass: &S) {
        let hi: V = r.iter().rev().copied().collect();
        self.shift(&hi, u, f, 1);
        for (j, &q) in u.iter().enumerate() {
            let mut d = pass.to_vec();
            d.extend(u.iter().copied().filter(|&z| q != z));
            self.asymmetric(&[q], r, &y[j..], f, &d)
        }
        self.rev(|g| g.shift(&hi, u, f, 1));
    }
}
fn cat(a: &S, b: &S) -> V {
    [a, b].concat()
}
fn cat1(a: &S, b: i32) -> V {
    cat(a, &[b])
}
#[cfg(test)]
mod verify;
impl C {
    // Scale k into multiples of B=2^(clz(r)+ctz(r)), then normalize r.
    // At most one of the following guarded branches fires. Its tag lives
    // below B in the otherwise zero low part of k.
    fn norm(&mut self, r: &S, k: &S, f: i32) {
        let n = r.len();
        let hi: V = r.iter().copied().rev().collect();
        self.shift(r, k, f, 1);
        self.shift(&hi, k, f, 1);
        for j in 1..n {
            let mut key = hi[..=j].to_vec();
            self.xs(&key[..j]);
            self.op(&key, f);
            self.xs(&key[..j]);
            self.rot(&[f], r, j as i64);
            if j <= 8 {
                self.cx(f, k[j - 1]);
                key = vec![r[n - 1], k[j - 1]];
            } else {
                self.cx(f, k[8]);
                key = vec![r[n - 1], k[8]];
                for i in 0..7 {
                    if (j - 9) >> i & 1 != 0 {
                        self.cx(f, k[i])
                    } else {
                        self.x(k[i])
                    }
                    key.push(k[i]);
                }
            }
            self.xs(&r[..j]);
            self.op(&cat(&key, &r[..j]), f);
            self.xs(&r[..j]);
            if j > 8 {
                for i in 0..7 {
                    if (j - 9) >> i & 1 == 0 {
                        self.x(k[i])
                    }
                }
            }
        }
    }
    // Move the tag into the divisor while adding. Its fixed top bit stores
    // Bflag=(s>0). When Bflag holds, bit 0 of k is below the arithmetic
    // boundary and doubles as the selector for the long (s>=9) encoding.
    fn stash(&mut self, r: &S, k: &S) {
        let b = r[r.len() - 1];
        self.x(b);
        self.xs(&r[..9]);
        self.op(&cat1(&r[..9], k[8]), b);
        self.xs(&r[..9]);
        for i in 0..7 {
            self.swap(&[b], k[i], r[i + 1])
        }
        self.cx(b, r[0]);
        self.swap(&[b], k[0], k[8]);
        self.xs(&r[..8]);
        for i in 0..8 {
            self.op(&cat1(&r[..=i], k[i]), b)
        }
        self.xs(&r[..8]);
        for i in 0..8 {
            self.xs(&r[..i]);
            self.swap(&cat1(&r[..i], b), r[i], k[i]);
            self.xs(&r[..i]);
        }
    }
    // Stashed tag table for the predicate i<log2(B). Only eight low
    // positions need decoding. Higher positions use a single dirty ladder.
    fn low_key(&mut self, r: &S, k: &S, i: usize, t: i32) {
        let b = r[r.len() - 1];
        let a = &r[..=i];
        self.xs(a);
        self.op(a, t);
        if i > 0 {
            self.raw(b, k[0], t);
            self.x(k[0]);
            for j in 0..=i {
                self.x(a[j]);
                self.op(&cat(a, &[b, k[0]]), t);
                self.x(a[j]);
            }
            self.x(k[0]);
        }
        self.xs(a)
    }
    fn low_xor(&mut self, r: &S, k: &S, a: &S, c: &S, d: &S) {
        let n = r.len();
        let b = r[n - 1];
        self.x(b);
        self.op(&cat(c, &[b, a[0]]), d[0]);
        self.raw(d[0], r[0], k[0]);
        self.op(&cat(c, &[b, a[0]]), d[0]);
        self.raw(d[0], r[0], k[0]);
        self.x(b);
        // For s=0 bit 0 is low exactly when r[0]=0. Otherwise k[0] is reserved.
        self.x(b);
        self.op(&cat(c, &[b, a[0]]), k[0]);
        self.x(b);
        for i in 1..7 {
            let tap = |g: &mut C| g.op(&cat(c, &[d[0], a[i]]), k[i]);
            self.low_key(r, k, i, d[0]);
            tap(self);
            self.low_key(r, k, i, d[0]);
            tap(self)
        }
        let p = &r[8..n - 1];
        self.xs(p);
        for change in [true, false] {
            if change {
                self.low_key(r, k, 7, d[0])
            }
            for (i, &v) in p.iter().enumerate() {
                self.raw(d[i], v, d[i + 1])
            }
            for j in (0..=p.len()).rev() {
                let i = j + 7;
                self.op(&cat(c, &[d[j], a[i]]), k[i]);
                if j > 0 {
                    self.raw(d[j - 1], p[j - 1], d[j])
                }
            }
            if change {
                self.low_key(r, k, 7, d[0])
            }
        }
        self.xs(p)
    }
    // TTK with optional bit-zero bypass. On comparison the data word is
    // restored. On addition the conditional carry is XORed into f.
    fn limb(&mut self, a: &S, k: &S, b: i32, c: i32, f: i32, cmp: bool) {
        let m = a.len() - 1;
        if cmp {
            self.xs(k)
        }
        for i in 1..=m {
            self.cx(a[i], k[i])
        }
        self.raw(c, a[m], f);
        for i in (1..m).rev() {
            self.cx(a[i], a[i + 1])
        }
        self.x(b);
        self.op(&[b, k[0], a[0]], a[1]);
        for i in 1..m {
            self.raw(k[i], a[i], a[i + 1])
        }
        self.op(&[c, k[m], a[m]], f);
        if !cmp {
            self.raw(c, a[m], k[m])
        }
        for i in (1..m).rev() {
            self.raw(k[i], a[i], a[i + 1]);
            if !cmp {
                self.raw(c, a[i], k[i])
            }
        }
        self.op(&[b, k[0], a[0]], a[1]);
        if !cmp {
            self.op(&[b, c, a[0]], k[0])
        }
        self.x(b);
        for i in 1..m {
            self.cx(a[i], a[i + 1])
        }
        for i in 1..=m {
            self.cx(a[i], k[i])
        }
        if cmp {
            self.xs(k)
        }
    }
    fn mac(&mut self, r: &S, k: &S, a: &S, c: i32, f: i32, d: &S) {
        let b = r[r.len() - 1];
        self.stash(r, k);
        self.limb(a, k, b, c, f, false);
        self.low_xor(r, k, a, &[c], d);
        self.rev(|g| g.stash(r, k));
        self.x(f);
        self.lt(&[], r, k, f);
        self.rev(|g| g.add(&[f], r, k, None));
        self.stash(r, k);
        self.low_xor(r, k, a, &[], d);
        self.limb(a, k, b, c, f, true);
        self.rev(|g| g.low_xor(r, k, a, &[], d));
        self.rev(|g| g.stash(r, k))
    }
    fn double(&mut self, r: &S, k: &S, f: i32, d: &S) {
        let b = r[r.len() - 1];
        self.stash(r, k);
        self.rot(&[], &cat1(&k[1..], f), 1);
        self.x(b);
        self.swap(&[b], k[0], k[1]);
        self.x(b);
        self.rev(|g| g.stash(r, k));
        self.x(f);
        self.lt(&[], r, k, f);
        self.rev(|g| g.add(&[f], r, k, None));
        self.pick(r, k, f, d, |_| false)
    }
}
impl C {
    // Divide one n+q bit word by r, with its initial n high bits < r.
    // For each step Z<2r, so Z[n] XOR [Z_lo>=r] is the quotient digit.
    fn divide(&mut self, r: &S, a: &S) {
        let n = r.len();
        for j in (0..a.len() - n).rev() {
            let lo = &a[j..j + n];
            let h = a[j + n];
            self.x(h);
            self.lt(&[], r, lo, h);
            self.rev(|g| g.add(&[h], r, lo, None))
        }
    }
    // F(x)=2x mod r + [2x>=r] when r is even. After ell=ctz(r)
    // steps the high bits encode x mod (r>>ell) and the low bits are
    // exactly the discarded quotient, retained for the adjoint.
    fn pack(&mut self, r: &S, a: &S, e: i32, h: i32, f: i32) {
        for j in 1..r.len() {
            self.zero(&r[..j], e);
            self.rot(&[e], &cat1(a, h), 1);
            self.cx(e, f);
            self.cx(h, f);
            self.lt(&[e], r, a, f);
            self.rev(|g| g.add(&[f], r, a, Some(h)));
            self.swap(&[e], f, a[0]);
            self.zero(&r[..j], e)
        }
    }
    // Pre-erase or recover the same W on the masked word. Post starts
    // with k=0, leaving the top of k free until the Horner loop begins.
    fn residue(&mut self, r: &S, y: &S, k: &S, h: &S, post: bool) {
        let n = r.len();
        let data = if post { cat(y, &h[..3]) } else { cat1(y, h[0]) };
        let a = &data[..n];
        let qs = &data[n..];
        let f = h[3];
        let tmp = if post { &k[n - 3..] } else { &h[1..] };
        let d = qs;
        assert!(d.len() >= n - 1);
        self.norm(r, k, f);
        let div = |g: &mut C| {
            g.divide(r, &data);
            g.pack(r, a, tmp[0], tmp[1], tmp[2]);
        };
        div(self);
        if !post {
            for _ in qs {
                self.rev(|g| g.double(r, k, f, &d))
            }
        }
        for &c in qs.iter().rev() {
            self.double(r, k, f, &d);
            self.rev(|g| {
                g.mac(
                    r,
                    k,
                    a,
                    c,
                    f,
                    &d.iter().copied().filter(|&z| z != c).collect::<V>(),
                )
            });
        }
        if !post {
            self.rev(div);
        }
        self.rev(|g| g.norm(r, k, f))
    }
}

fn phases(g: &mut G, kind: u16, reg: &S, base: u16) {
    for (i, &q) in reg.iter().enumerate() {
        g.push([kind, q as u16, base + i as u16, N]);
    }
}
/// Physical maps supplied by the integrator. All spectators, including sigma,
/// are returned intact. Reserve 2*n+3 private classical bits from bit0.
pub fn emit(r: &S, y: &S, clean: &S, pass: &S, bit0: u16) -> G {
    emit_impl(r, y, clean, pass, bit0, false)
}
/// With spare=true, q627 is separate, starts zero and returns to zero.
pub(crate) fn emit_impl(r: &S, y: &S, clean: &S, pass: &S, bit0: u16, spare: bool) -> G {
    assert!(!spare || r.len() == 127);
    let n = r.len();
    let width = if n == 129 {
        628
    } else {
        assert_eq!(n, 127);
        627
    };
    assert_eq!(clean.len(), n + 4);
    assert_eq!(y.len(), 256);
    let mut all = [r, y, clean, pass].concat();
    all.sort_unstable();
    assert_eq!(all, (0..width as i32).collect::<V>());
    assert!(bit0 as usize + 2 * n + 2 < 65533);
    let bit1 = bit0 + n as u16;
    let bit2 = bit1 + n as u16;
    assert!(bit2 + 2 < 65533 && (bit2 + 2 < 14400 || bit0 >= 20900));
    let (k, h) = clean.split_at(n);
    let mut b = C {
        g: Vec::with_capacity(150_000_000),
        width,
    };
    b.mul1(r, y, k, h, pass);
    b.residue(r, y, k, h, false);
    phases(&mut b.g, 12, k, bit0);
    let st = b.g.len();
    b.inv_inner(r, k, h, y, spare);
    let len = b.g.len() - st;
    let ext = cat(y, &h[..3]);
    b.mask(r, &ext, k, h[3], pass);
    phases(&mut b.g, 12, k, bit1);
    let w = b.g.len();
    b.residue(r, y, k, h, true);
    let end = b.g.len();
    phases(&mut b.g, 7, k, bit0);
    b.g.extend_from_within(w..end);
    let last = b.g.len();
    b.g[last - (end - w)..].reverse();
    phases(&mut b.g, 12, &h[..3], bit2);
    b.g.extend_from_within(st..st + len);
    phases(&mut b.g, 7, k, bit1);
    b.rev(|g| g.mask(r, y, k, h[3], pass));
    b.mask(r, &ext, k, h[3], pass);
    phases(&mut b.g, 7, &h[..3], bit2);
    b.rev(|g| g.mask(r, &ext, k, h[3], pass));
    b.g.extend_from_within(st..st + len);
    let last = b.g.len();
    b.g[last - len..].reverse();
    b.g
}

/// Optional final lowering for a standalone item after the stock recipe.
/// With a dirty bit d, d XOR (d XOR ab) = ab, so the two conditional
/// Z gates reproduce CZ and the two Toffolis restore d. The only
/// discarded clears are for the private, overwritten pass bit 65534.
/// No use of this bit is permitted after clear until the next Hmr.
pub fn literal_post(rows: &[Row]) -> G {
    let scratch = super::post_pass::NSCRATCH;
    let mut valid = false;
    let mut out = Vec::with_capacity(rows.len() + rows.len() / 400);
    for &[kind, a, b, c] in rows {
        match kind {
            4 => {
                assert_eq!(a, scratch);
                assert!(valid);
                valid = false;
            }
            9 => {
                if c == scratch {
                    assert!(valid)
                }
                let d = (0..3).find(|&q| q != a && q != b).unwrap();
                out.extend([[7, d, c, N], [13, a, b, d], [7, d, c, N], [13, a, b, d]]);
            }
            6 | 7 | 8 | 12 | 13 => {
                if kind == 12 && b == scratch {
                    valid = true;
                }
                if kind == 7 && b == scratch {
                    assert!(valid)
                }
                if kind == 6 {
                    assert_eq!(b, N)
                }
                if kind == 8 {
                    assert_eq!(c, N)
                }
                out.push([kind, a, b, c])
            }
            _ => panic!("unsupported post row"),
        }
    }
    assert!(!valid);
    out
}
