//! Standalone Y_mask multiply. The item maps are supplied by the platform.
//! The signed relay is the cleared relay Rev 1.1 with its standalone main omitted.
//! Shared TTK and dirty-control primitives follow that module and the independent audit.
#![allow(dead_code)]
use super::{Row, NONE as N};
pub(crate) mod relay;

// Row 627-A Big-4 exact ymask levers (gated strictly on alt_dirty = 627-only so 628Q is byte-identical).
pub(crate) const B4_01_I2_H3_SPARE: bool = true;
pub(crate) const B4_10_RESIDUE_OPT: bool = true;
pub(crate) const B4_11_SIGNREC_OPT: bool = true;

type V = Vec<i32>;
type S = [i32];
type G = Vec<Row>;
struct C {
    g: G,
    width: usize,
    clean_spare: Option<i32>,
}
impl C {
    fn rev(&mut self, f: impl FnOnce(&mut C)) {
        let p = self.g.len();
        f(self);
        self.g[p..].reverse()
    }
    fn raw(&mut self, a: i32, b: i32, z: i32) {
        let z_ok = z >= 0 && (z < self.width as i32 || self.clean_spare == Some(z));
        assert!(z_ok && a != z && b != z && (a != b || a < 0));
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
        if let Some(sp) = self.clean_spare {
            if sp != z && !c.contains(&sp) {
                let k = c.len();
                let (ops, rest) = crate::point_add::walkscan_vm::kg_schedule(k);
                let mut ln = Vec::with_capacity(k + 1);
                ln.push(sp);
                ln.extend_from_slice(c);
                for &(t, x, y) in ops.iter() {
                    self.raw(ln[x], ln[y], ln[t]);
                    if t != 0 {
                        self.x(ln[t]);
                    }
                }
                self.raw(ln[rest.0], ln[rest.1], z);
                for &(t, x, y) in ops.iter().rev() {
                    if t != 0 {
                        self.x(ln[t]);
                    }
                    self.raw(ln[x], ln[y], ln[t]);
                }
                return;
            }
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
        if (617..=624).contains(&self.width) && c.len()==1 {
            let (mut h,mut r)=(n,s);
            while r!=0 {(h,r)=(r,h%r);}
            if h>1 {
                for i in 0..h {
                    let mut j=(i+n-s)%n;
                    while j!=i {self.swap(c,a[i],a[j]);j=(j+n-s)%n;}
                }
                return;
            }
        }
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
        if (617..=624).contains(&self.width) && c.len()>=2 && n>=4 {
            // Borrow a dirty mask after both overflow taps. Writes
            // on the complement of a[i] leave the carries unchanged.
            let d=(0..self.width as i32).rev().find(|q|
                !a.contains(q) && !b.contains(q) && !c.contains(q) && Some(*q)!=h
            ).expect("add mask");
            for i in 0..n {self.raw(d,a[i],b[i]);self.cx(d,b[i]);}
            self.op(c,d);
            self.raw(d,a[k],b[k]);
            for i in (0..k).rev() {
                self.raw(b[i],a[i],a[i+1]);
                self.raw(d,a[i],b[i]);
            }
            self.op(c,d);
            for &q in b {self.cx(d,q);}
        } else {
            self.op(&cat1(c, a[k]), b[k]);
            for i in (0..=n - 2).rev() {
                self.raw(b[i], a[i], a[i + 1]);
                self.op(&cat1(c, a[i]), b[i]);
            }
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
    // Alternating-state dirty prefix fanout (0 extra qubits, exact unitary):
    // Keeps d alternating between start=2 (State B) and start=1 (State A) across repeated taps
    // on fixed `a`, cutting prefix transition cost in half (2n-3 vs 4n-6 CCX per tap).
    fn prefix_alt_enter(&mut self, a: &S, d: &S) -> bool {
        let n = a.len();
        assert!(n > 0 && d.len() >= n - 1);
        for i in 2..n {
            self.raw(a[i], d[i - 2], d[i - 1]);
        }
        false
    }
    fn prefix_alt_tap(&mut self, a: &S, d: &S, state_a: &mut bool, mut tap: impl FnMut(&mut C, usize, i32)) {
        let n = a.len();
        assert!(n > 0 && d.len() >= n - 1);
        tap(self, 0, a[0]);
        if n == 1 {
            return;
        }
        for i in (1..n).rev() {
            tap(self, i, d[i - 1]);
        }
        for i in (2..n).rev() {
            self.raw(a[i], d[i - 2], d[i - 1]);
        }
        self.raw(a[0], a[1], d[0]);
        for i in 2..n {
            self.raw(a[i], d[i - 2], d[i - 1]);
        }
        *state_a = !*state_a;
        for i in (1..n).rev() {
            tap(self, i, d[i - 1]);
        }
    }
    fn prefix_alt_exit(&mut self, a: &S, d: &S, state_a: bool) {
        let n = a.len();
        for i in (2..n).rev() {
            self.raw(a[i], d[i - 2], d[i - 1]);
        }
        if state_a && n >= 2 {
            self.raw(a[0], a[1], d[0]);
        }
    }
    // Two-control rotation via clean spare (if set) or 2-reflection dirty-d toggle (2n+2 vs 4n CCX).
    fn rot_2ctrl(&mut self, c0: i32, c1: i32, a: &S, s: i64) {
        let n = a.len();
        if n <= 1 {
            return;
        }
        let s_neg = (-s).rem_euclid(n as i64) as usize;
        if s_neg == 0 {
            return;
        }
        if let Some(sp) = self.clean_spare {
            if sp != c0 && sp != c1 && !a.contains(&sp) {
                self.raw(c0, c1, sp);
                self.rot(&[sp], a, s);
                self.raw(c0, c1, sp);
                return;
            }
        }
        let mut mask = [false; 630];
        mask[c0 as usize] = true;
        mask[c1 as usize] = true;
        for &q in a {
            mask[q as usize] = true;
        }
        let d = (0..self.width as i32)
            .rev()
            .find(|&q| !mask[q as usize])
            .expect("rot_2ctrl dirty wire");
        let mut v1 = Vec::new();
        for i in 0..n {
            let j = (s_neg + n - i) % n;
            if i < j {
                v1.push((a[i], a[j]));
            }
        }
        let mut v2 = Vec::new();
        for i in 1..n {
            if i < n - i {
                v2.push((a[i], a[n - i]));
            }
        }
        for v in [&v1, &v2] {
            for &(p, q) in v.iter() {
                self.cx(p, q);
            }
            for &(p, q) in v.iter() {
                self.raw(d, q, p);
            }
            self.raw(c0, c1, d);
            for &(p, q) in v.iter() {
                self.raw(d, q, p);
            }
            for &(p, q) in v.iter() {
                self.cx(p, q);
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
        let m = pre.len();
        self.xs(pre);
        if self.width <= 627 {
            for i in (0..m).rev() {
                self.cx(b[i], b[i + 1]);
                if bit(i) != bit(i + 1) {
                    self.x(b[i + 1]);
                }
            }
            self.prefix(pre, d, |g, i, h| {
                g.raw(h, b[i + 1], z);
            });
            for i in 0..m {
                if bit(i) != bit(i + 1) {
                    self.x(b[i + 1]);
                }
                self.cx(b[i], b[i + 1]);
            }
        } else {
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
        }
        self.xs(pre)
    }
    fn pick_alt(&mut self, a: &S, b: &S, z: i32, d: &S, state_a: &mut bool, bit: impl Fn(usize) -> bool) {
        self.cx(b[0], z);
        if bit(0) {
            self.x(z);
        }
        let pre = &a[..a.len() - 1];
        let m = pre.len();
        self.xs(pre);
        for i in (0..m).rev() {
            self.cx(b[i], b[i + 1]);
            if bit(i) != bit(i + 1) {
                self.x(b[i + 1]);
            }
        }
        self.prefix_alt_tap(pre, d, state_a, |g, i, h| {
            g.raw(h, b[i + 1], z);
        });
        for i in 0..m {
            if bit(i) != bit(i + 1) {
                self.x(b[i + 1]);
            }
            self.cx(b[i], b[i + 1]);
        }
        self.xs(pre);
    }
    // Compute p mod r by public binary Horner. After subtracting r the bit at ctz(r)
    // differs from the same prefix bit precisely when this step subtracted r.
    fn pmod(&mut self, r: &S, b: &S, hi: i32, f: i32, loan: &S) {
        let mut a = cat1(b, hi);
        let p = |i: usize| i < 256 && (i > 32 || ((0x1000003d1u64 - 1) >> i) & 1 == 0);
        if self.width <= 627 && r.len() >= 2 {
            let pre = &r[..r.len() - 1];
            self.xs(pre);
            let mut st = self.prefix_alt_enter(pre, loan);
            self.xs(pre);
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
                self.pick_alt(r, y, f, loan, &mut st, |i| p(j + i));
            }
            self.xs(pre);
            self.prefix_alt_exit(pre, loan, st);
            self.xs(pre);
            self.permute(&a, &cat1(b, hi));
            return;
        }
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
        if self.width <= 627 && c.len() == 1 && d.len() > x.len() && !d[..x.len() + 1].contains(&c[0]) {
            if x.len() == 1 {
                self.cx(c[0], x[0]);
                return;
            }
            let mut w = Vec::with_capacity(x.len() + 1);
            w.push(c[0]);
            w.extend_from_slice(x);
            let dd = &d[..w.len()];
            self.rev(|g| g.add(&[], dd, &w, None));
            self.xs(dd);
            self.rev(|g| g.add(&[], dd, &w, None));
            self.xs(dd);
            self.x(c[0]);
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
        let m = control.len();
        if self.width <= 627 && m >= 2 {
            let pre = &control[..m - 1];
            let mut mask = [false; 630];
            mask[flag as usize] = true;
            for &q in pre {
                mask[q as usize] = true;
            }
            let d: V = (0..self.width as i32)
                .rev()
                .filter(|&q| !mask[q as usize])
                .take(pre.len().saturating_sub(1))
                .collect();
            let mut max_j = 0usize;
            while max_j + 1 < 8 && (1usize << (max_j + 1)) < m {
                max_j += 1;
            }
            self.xs(pre);
            for j in 0..=max_j {
                let step = 1usize << j;
                if j == 0 {
                    self.prefix(pre, &d, |g, _, hv| {
                        g.cx(hv, flag);
                    });
                } else {
                    let prev_step = 1usize << (j - 1);
                    let k_max = ((m - 1) / prev_step) | 1;
                    let max_i = if k_max * prev_step < m {
                        k_max * prev_step
                    } else {
                        (k_max - 2) * prev_step
                    };
                    self.prefix(&pre[..max_i], &d, |g, idx, hv| {
                        if ((idx + 1) & (step - 1)) == prev_step {
                            g.cx(hv, flag);
                        }
                    });
                }
                self.rot(&[flag], b, dir * (step as i64));
            }
            let last_step = 1usize << max_j;
            self.op(&pre[..last_step], flag);
            self.xs(pre);
            return;
        }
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
        let (ov, f, en) = if h.len() >= 3 { (h[0], h[1], h[2]) } else { (h[0], h[1], k[35]) };
        let n = r.len();
        let d = cat(&cat(r, k), pass);
        // Pre-double w modulo p once per trailing zero in r. Adding C to
        // 2w produces the reduction decision in bit 256, erased by output parity.
        let tab = &k[..33];
        for j in [0, 4, 6, 7, 8, 9, 32] {
            self.x(tab[j])
        }
        let aux = if h.len() >= 4 { h[3] } else { k[33] };
        let sp_idx = if h.len() >= 4 { 33 } else { 34 };
        let use_sp = self.width <= 627 && k.len() > sp_idx && self.clean_spare.is_none();
        let pool_k_start = if h.len() < 3 {
            36
        } else if use_sp {
            sp_idx + 1
        } else if h.len() >= 4 {
            33
        } else {
            34
        };
        let pool = cat(&cat(r, &k[pool_k_start..]), pass);
        let prev_sp = self.clean_spare;
        let ladder_start = if h.len() < 3 { 36 } else { sp_idx };
        if use_sp && k.len() > ladder_start + 2 && n <= 129 {
            // Exact 2-segment clean prefix ladder in clean k[ladder_start..n] (O(n) vs O(n^2) zero checks!).
            let p_wires = &k[ladder_start..];
            let seg1 = p_wires.len().min(n - 1);
            let run_step = |g: &mut C, e_wire: i32, step_pool: &[i32]| {
                let yy = cat1(y, ov);
                g.rot(&[e_wire], &yy, 1);
                g.asymmetric(&[e_wire], tab, &yy, f, step_pool);
                g.x(ov);
                g.raw(ov, e_wire, aux);
                g.rev(|g| g.asymmetric(&[aux], tab, y, f, step_pool));
                g.raw(ov, e_wire, aux);
                g.x(ov);
                g.raw(e_wire, y[0], ov);
            };
            let base_pool = cat(r, pass);
            self.x(r[0]);
            self.cx(r[0], p_wires[0]);
            self.x(r[0]);
            run_step(self, p_wires[0], &base_pool);
            for j in 2..=seg1 {
                self.x(r[j - 1]);
                self.raw(p_wires[j - 2], r[j - 1], p_wires[j - 1]);
                self.x(r[j - 1]);
                run_step(self, p_wires[j - 1], &base_pool);
            }
            if seg1 < n - 1 {
                self.cx(p_wires[seg1 - 1], en);
            }
            self.xs(&r[..seg1]);
            for j in (2..=seg1).rev() {
                self.raw(p_wires[j - 2], r[j - 1], p_wires[j - 1]);
            }
            self.cx(r[0], p_wires[0]);
            self.xs(&r[..seg1]);
            if seg1 < n - 1 {
                let rem = (n - 1) - seg1;
                assert!(rem <= p_wires.len());
                self.x(r[seg1]);
                self.raw(en, r[seg1], p_wires[0]);
                self.x(r[seg1]);
                run_step(self, p_wires[0], &base_pool);
                for t in 1..rem {
                    self.x(r[seg1 + t]);
                    self.raw(p_wires[t - 1], r[seg1 + t], p_wires[t]);
                    self.x(r[seg1 + t]);
                    run_step(self, p_wires[t], &base_pool);
                }
                self.xs(&r[seg1..n - 1]);
                for t in (1..rem).rev() {
                    self.raw(p_wires[t - 1], r[seg1 + t], p_wires[t]);
                }
                self.raw(en, r[seg1], p_wires[0]);
                self.xs(&r[seg1..n - 1]);
                self.xs(&r[..seg1]);
                self.cx(r[0], p_wires[0]);
                for j in 2..=seg1 {
                    self.raw(p_wires[j - 2], r[j - 1], p_wires[j - 1]);
                }
                self.cx(p_wires[seg1 - 1], en);
                for j in (2..=seg1).rev() {
                    self.raw(p_wires[j - 2], r[j - 1], p_wires[j - 1]);
                }
                self.cx(r[0], p_wires[0]);
                self.xs(&r[..seg1]);
            }
        } else {
            if use_sp {
                self.clean_spare = Some(k[sp_idx]);
            }
            for j in 1..n {
                self.zero(&r[..j], en);
                let yy = cat1(y, ov);
                self.rot(&[en], &yy, 1);
                self.asymmetric(&[en], tab, &yy, f, &pool);
                // undo C if active and no overflow. Separate control prevents ov alias.
                self.x(ov);
                self.raw(ov, en, aux);
                self.rev(|g| g.asymmetric(&[aux], tab, y, f, &pool));
                self.raw(ov, en, aux);
                self.x(ov);
                self.raw(en, y[0], ov);
                self.zero(&r[..j], en);
            }
            self.clean_spare = prev_sp;
        }
        for j in [0, 4, 6, 7, 8, 9, 32] {
            self.x(tab[j])
        }
        // Phase A, including the high bit of the controlled sum.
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
        let prev_sp2 = self.clean_spare;
        if self.width <= 627 && h.len() >= 3 && prev_sp2.is_none() {
            self.clean_spare = Some(en);
        }
        self.shift(r, &cat(y, k), f, -1);
        self.clean_spare = prev_sp2;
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
        self.inv_inner(r, u, h, loan, false, false);
    }
    fn inv_inner(&mut self, r: &S, u: &S, h: &S, loan: &S, spare: bool, alt_dirty: bool) {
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
        relay::emit_stream_opt(&cfg, spare, alt_dirty, |kind, a, b, t| {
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
impl C {
    // Scale k into multiples of B=2^(clz(r)+ctz(r)), then normalize r.
    // At most one of the following guarded branches fires. Its tag lives
    // below B in the otherwise zero low part of k.
    fn norm_barrel_body(&mut self, r: &S, k: &S, f: i32, _zero_k: bool) {
        let n = r.len();
        let hi: V = r.iter().copied().rev().collect();
        let low_end = 8.min(n - 1);
        for j in 1..=low_end {
            let mut key = hi[..=j].to_vec();
            self.xs(&key[..j]);
            self.op(&key, f);
            self.xs(&key[..j]);
            self.rot(&[f], r, j as i64);
            self.cx(f, k[j - 1]);
            key = vec![r[n - 1], k[j - 1]];
            self.xs(&r[..j]);
            self.op(&cat(&key, &r[..j]), f);
            self.xs(&r[..j]);
        }
        if n > 9 {
            // s >= 9 iff r[n - 1] == 0 after j = 1..=8 (guarantees k[0..9] == 0^9).
            self.x(r[n - 1]);
            self.cx(r[n - 1], f);
            self.x(r[n - 1]);
            self.cx(f, k[8]);
            self.rot(&[f], r, 9);
            for b in (0..7).rev() {
                let step = 1usize << b;
                if step >= n - 9 {
                    continue;
                }
                self.xs(&r[n - step..n]);
                self.op(&cat(&[f], &r[n - step..n]), k[b]);
                self.xs(&r[n - step..n]);
                self.rot_2ctrl(f, k[b], r, step as i64);
            }
            // Exact uncompute: f == (k[8] & [r[0..9] == 0]) on 100% of all r >= 1!
            self.xs(&r[..9]);
            self.op(&cat(&[k[8]], &r[..9]), f);
            self.xs(&r[..9]);
        }
    }
    fn norm(&mut self, r: &S, k: &S, f: i32) {
        let n = r.len();
        let hi: V = r.iter().copied().rev().collect();
        self.shift(r, k, f, 1);
        self.shift(&hi, k, f, 1);
        if self.width <= 627 && n >= 10 {
            self.norm_barrel_body(r, k, f, false);
            return;
        }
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
    fn stash_marker_624(&mut self, r: &S, k: &S) {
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
        // Nest the eight coefficients in-place along the zero run,
        // tap the constant term and restore the original coefficients.
        for i in (1..8).rev() { self.raw(r[i],k[i],k[i-1]); }
        self.raw(r[0],k[0],b);
        for i in 1..8 { self.raw(r[i],k[i],k[i-1]); }
        self.xs(&r[..8]);
        // A short nonzero tag starts with a single one before the
        // first modulus bit. After the first exchange, r[0] stops
        // both the bit-zero tag and the long tag. Other short tags
        // stop at the first pair with nonzero invariant difference.
        self.swap(&[b],r[0],k[0]);
        self.x(r[0]);
        for i in 1..8 { self.cx(k[i],r[i]); self.x(r[i]); }
        // In the mismatch basis a marked word stops within
        // eight positions. The eighth prefix is therefore zero.
        // Use k[0] as the last target of a triangular prefix add.
        let t=cat1(&k[1..8],k[0]);
        for i in (0..7).rev(){ self.cx(t[i+1],t[i]); }
        for i in (1..8).rev(){ self.raw(t[i-1],r[i],t[i]); }
        self.raw(b,r[0],t[0]);
        for i in 1..8 { self.raw(t[i-1],r[i],t[i]); }
        for i in 0..7 { self.cx(t[i+1],t[i]); }
        for i in 1..8 { self.x(r[i]); self.cx(k[i],r[i]); }
        self.x(r[0]);
    }

    // B4-10 (exact unitary equivalent of stash): replaces 8 individual (i+2)-ctrl MCXs (113 CCX) with 1 dirty prefix ladder (43 CCX).
    fn stash_fast(&mut self, r: &S, k: &S) {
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
        let mut mask = [false; 630];
        mask[b as usize] = true;
        for i in 0..8 {
            mask[r[i] as usize] = true;
            mask[k[i] as usize] = true;
        }
        let d_st: V = (0..self.width as i32)
            .rev()
            .filter(|&q| !mask[q as usize])
            .take(7)
            .collect();
        self.prefix(&r[..8], &d_st, |g, i, h| {
            g.raw(h, k[i], b);
        });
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
    // B4-10 (exact unitary equivalent of low_xor on all basis states):
    // Replaces 14 calls to low_key(1..=7) (1,624 CCX) + 2 calls to low_key(7) (560 CCX) +
    // 3-ctrl ladder in low_xor(&[c]) with a single fused 2-pass affine (z, o, long) dirty ladder (~980 CCX).
    fn low_xor_fast(&mut self, r: &S, k: &S, a: &S, c: &S, d: &S) {
        let n = r.len();
        let b = r[n - 1];
        // i = 0 (unchanged, 10 CCX)
        self.x(b);
        self.op(&cat(c, &[b, a[0]]), d[0]);
        self.raw(d[0], r[0], k[0]);
        self.op(&cat(c, &[b, a[0]]), d[0]);
        self.raw(d[0], r[0], k[0]);
        self.x(b);
        self.x(b);
        self.op(&cat(c, &[b, a[0]]), k[0]);
        self.x(b);

        let p = &r[8..n - 1];
        let d_long = &d[..=p.len()];
        let mut mask = [false; 630];
        for &q in r.iter().chain(k).chain(a).chain(c).chain(d_long) {
            mask[q as usize] = true;
        }
        let d_aux: V = (0..self.width as i32)
            .rev()
            .filter(|&q| !mask[q as usize])
            .take(16)
            .collect();
        assert_eq!(d_aux.len(), 16, "low_xor_fast d_aux short");
        let d_z = &d_aux[0..8];
        let d_o = &d_aux[8..16];

        // Term 1 (i = 1..=6): all(c) & b & k[0] & a[i] -> k[i]
        {
            let ctl1 = cat(c, &[b, k[0]]);
            self.op(&ctl1, d_aux[0]);
            for i in 1..=6 {
                self.raw(d_aux[0], a[i], k[i]);
            }
            self.op(&ctl1, d_aux[0]);
            for i in 1..=6 {
                self.raw(d_aux[0], a[i], k[i]);
            }
        }
        // Term 2 (i = 1..=6): all(c) & !r[0] & ... & !r[i] & a[i] -> k[i]
        {
            self.xs(&r[..7]);
            let pre2 = cat(c, &r[..7]);
            let c_len = c.len();
            self.prefix(&pre2, &d_aux, |g, j, h| {
                if j >= c_len + 1 {
                    let i = j - c_len;
                    g.raw(h, a[i], k[i]);
                }
            });
            self.xs(&r[..7]);
        }
        // Term 3 (i = 1..=6: e0 & o[i] & a[i]) fused with i = 7..n-1 (all(c) & P_low(i) & a[i]).
        let toggle_seeds = |g: &mut C| {
            g.x(k[0]);
            g.x(r[0]);
            g.op(&cat(c, &[b, k[0], r[0]]), d_z[0]);
            g.x(r[0]);
            g.op(&cat(c, &[b, k[0], r[0]]), d_o[0]);
            g.x(k[0]);
            g.xs(&r[..8]);
            g.op(&cat(c, &r[..8]), d_long[0]);
            g.xs(&r[..8]);
            g.op(&cat(c, &[b, k[0]]), d_long[0]);
        };
        self.xs(p);
        for change in [true, false] {
            if change {
                toggle_seeds(self);
            }
            for i in 1..=7 {
                self.raw(d_z[i - 1], r[i], d_o[i]);
                self.x(r[i]);
                self.raw(d_o[i - 1], r[i], d_o[i]);
                self.raw(d_z[i - 1], r[i], d_z[i]);
                self.x(r[i]);
            }
            self.cx(d_o[7], d_long[0]);
            for (j, &v) in p.iter().enumerate() {
                self.raw(d_long[j], v, d_long[j + 1]);
            }
            for i in 1..=6 {
                self.raw(d_o[i], a[i], k[i]);
            }
            for j in (0..=p.len()).rev() {
                let i = j + 7;
                self.raw(d_long[j], a[i], k[i]);
                if j > 0 {
                    self.raw(d_long[j - 1], p[j - 1], d_long[j]);
                }
            }
            self.cx(d_o[7], d_long[0]);
            for i in (1..=7).rev() {
                self.x(r[i]);
                self.raw(d_z[i - 1], r[i], d_z[i]);
                self.raw(d_o[i - 1], r[i], d_o[i]);
                self.x(r[i]);
                self.raw(d_z[i - 1], r[i], d_o[i]);
            }
            if change {
                toggle_seeds(self);
            }
        }
        self.xs(p);
    }
    // Half-ladder `low_xor_fast` (`c = &[]`): leaves `d_z, d_o, d_long` in state `F(d ^ seeds)` across `limb(..., cmp = true)`,
    // undone identically by `self.rev(|g| g.low_xor_fast_half(r, k, a, c_excl, f_excl, d))` (6 ladders vs 8, 2 toggle_seeds vs 4)!
    fn low_xor_fast_half(&mut self, r: &S, k: &S, a: &S, c_excl: i32, f_excl: i32, d: &S) {
        let n = r.len();
        assert!(n >= 9);
        let b = r[n - 1];
        // i = 0: !b & !r[0] & a[0] -> k[0]
        self.x(b);
        self.x(r[0]);
        self.op(&[b, r[0], a[0]], k[0]);
        self.x(r[0]);
        self.x(b);

        let p = &r[8..n - 1];
        let d_long = &d[..=p.len()];
        let mut mask = [false; 630];
        for &q in r.iter().chain(k).chain(a).chain(&[c_excl, f_excl]).chain(d_long) {
            mask[q as usize] = true;
        }
        let d_aux: V = (0..self.width as i32)
            .rev()
            .filter(|&q| !mask[q as usize])
            .take(16)
            .collect();
        assert_eq!(d_aux.len(), 16, "low_xor_fast_half d_aux short");
        let d_z = &d_aux[0..8];
        let d_o = &d_aux[8..16];

        // Term 1 (i = 1..=6): b & k[0] & a[i] -> k[i]
        {
            self.raw(b, k[0], d_aux[0]);
            for i in 1..=6 {
                self.raw(d_aux[0], a[i], k[i]);
            }
            self.raw(b, k[0], d_aux[0]);
            for i in 1..=6 {
                self.raw(d_aux[0], a[i], k[i]);
            }
        }
        // Term 2 (i = 1..=6): !r[0] & ... & !r[i] & a[i] -> k[i]
        {
            self.xs(&r[..7]);
            self.prefix(&r[..7], &d_aux, |g, j, h| {
                if j >= 1 {
                    g.raw(h, a[j], k[j]);
                }
            });
            self.xs(&r[..7]);
        }
        // Term 3: F ; Tap1 ; F^-1 ; toggle_seeds ; F ; Tap2 (leaves F(d ^ seeds) live for rev() after limb!)
        let fwd_ladder = |g: &mut C| {
            for i in 1..=7 {
                g.raw(d_z[i - 1], r[i], d_o[i]);
                g.x(r[i]);
                g.raw(d_o[i - 1], r[i], d_o[i]);
                g.raw(d_z[i - 1], r[i], d_z[i]);
                g.x(r[i]);
            }
            g.cx(d_o[7], d_long[0]);
            for (j, &v) in p.iter().enumerate() {
                g.raw(d_long[j], v, d_long[j + 1]);
            }
        };
        let rev_ladder = |g: &mut C| {
            for j in (1..=p.len()).rev() {
                g.raw(d_long[j - 1], p[j - 1], d_long[j]);
            }
            g.cx(d_o[7], d_long[0]);
            for i in (1..=7).rev() {
                g.x(r[i]);
                g.raw(d_z[i - 1], r[i], d_z[i]);
                g.raw(d_o[i - 1], r[i], d_o[i]);
                g.x(r[i]);
                g.raw(d_z[i - 1], r[i], d_o[i]);
            }
        };
        let tap_all = |g: &mut C| {
            for i in 1..=6 {
                g.raw(d_o[i], a[i], k[i]);
            }
            for j in (0..=p.len()).rev() {
                let i = j + 7;
                g.raw(d_long[j], a[i], k[i]);
            }
        };
        self.xs(p);
        fwd_ladder(self);
        tap_all(self);
        rev_ladder(self);
        self.x(k[0]);
        self.x(r[0]);
        self.op(&[b, k[0], r[0]], d_z[0]);
        self.x(r[0]);
        self.op(&[b, k[0], r[0]], d_o[0]);
        self.x(k[0]);
        self.xs(&r[..8]);
        self.op(&r[..8], d_long[0]);
        self.xs(&r[..8]);
        self.raw(b, k[0], d_long[0]);
        fwd_ladder(self);
        tap_all(self);
        self.xs(p);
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
    fn mac_opt(&mut self, r: &S, k: &S, a: &S, c: i32, f: i32, d: &S, fast: bool) {
        if !fast {
            return self.mac(r, k, a, c, f, d);
        }
        let b = r[r.len() - 1];
        self.stash_fast(r, k);
        self.limb(a, k, b, c, f, false);
        self.low_xor_fast(r, k, a, &[c], d);
        self.rev(|g| g.stash_fast(r, k));
        self.x(f);
        self.lt(&[], r, k, f);
        self.rev(|g| g.add(&[f], r, k, None));
        self.stash_fast(r, k);
        if self.width <= 627 {
            self.low_xor_fast_half(r, k, a, c, f, d);
            self.limb(a, k, b, c, f, true);
            self.rev(|g| g.low_xor_fast_half(r, k, a, c, f, d));
        } else {
            self.low_xor_fast(r, k, a, &[], d);
            self.limb(a, k, b, c, f, true);
            self.rev(|g| g.low_xor_fast(r, k, a, &[], d));
        }
        self.rev(|g| g.stash_fast(r, k))
    }
    fn double_opt(&mut self, r: &S, k: &S, f: i32, d: &S, fast: bool) {
        if !fast {
            return self.double(r, k, f, d);
        }
        let b = r[r.len() - 1];
        self.stash_fast(r, k);
        self.rot(&[], &cat1(&k[1..], f), 1);
        self.x(b);
        self.swap(&[b], k[0], k[1]);
        self.x(b);
        self.rev(|g| g.stash_fast(r, k));
        self.x(f);
        self.lt(&[], r, k, f);
        self.rev(|g| g.add(&[f], r, k, None));
        self.pick(r, k, f, d, |_| false)
    }
    fn double_opt_alt(&mut self, r: &S, k: &S, f: i32, d: &S, st: &mut bool, fast: bool) {
        let b = r[r.len() - 1];
        if fast {
            self.stash_fast(r, k);
        } else {
            self.stash(r, k);
        }
        self.rot(&[], &cat1(&k[1..], f), 1);
        self.x(b);
        self.swap(&[b], k[0], k[1]);
        self.x(b);
        if fast {
            self.rev(|g| g.stash_fast(r, k));
        } else {
            self.rev(|g| g.stash(r, k));
        }
        self.x(f);
        self.lt(&[], r, k, f);
        self.rev(|g| g.add(&[f], r, k, None));
        self.pick_alt(r, k, f, d, st, |_| false)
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
            if n>=2 { self.subtract_ge_624(r,lo,h); }
            else {
                self.x(h);
                self.lt(&[],r,lo,h);
                self.rev(|g| g.add(&[h],r,lo,None));
            }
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
        self.residue_opt(r, y, k, h, post, false);
    }
    fn residue_opt(&mut self, r: &S, y: &S, k: &S, h: &S, post: bool, fast: bool) {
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
                self.rev(|g| g.double_opt(r, k, f, &d, fast))
            }
        }
        for &c in qs.iter().rev() {
            self.double_opt(r, k, f, &d, fast);
            self.rev(|g| {
                g.mac_opt(
                    r,
                    k,
                    a,
                    c,
                    f,
                    &d.iter().copied().filter(|&z| z != c).collect::<V>(),
                    fast,
                )
            });
        }
        if !post {
            self.rev(div);
        }
        self.rev(|g| g.norm(r, k, f))
    }
}


impl C {
    // 2-clean-wire pack using dirty borrow `d` for `e = [r[..j] == 0]`.
    fn pack_2clean(&mut self, r: &S, a: &S, hh: i32, f: i32, d: i32) {
        for j in 1..r.len() {
            if self.width <= 627 {
                let prev = self.clean_spare;
                if prev.is_none() {
                    self.clean_spare = Some(hh);
                }
                self.zero(&r[..j], f);
                self.clean_spare = prev;
                self.rot(&[f], &cat1(a, hh), 1);
                self.cx(hh, f);
                self.lt(&[d], r, a, f);
                self.zero(&r[..j], d);
                self.lt(&[d], r, a, f);
                self.zero(&r[..j], d);
                self.rev(|g| g.add(&[f], r, a, Some(hh)));
                self.zero(&r[..j], hh);
                self.swap(&[hh], f, a[0]);
                self.zero(&r[..j], hh);
            } else {
                self.zero(&r[..j], f);
                self.rot(&[f], &cat1(a, hh), 1);
                self.zero(&r[..j], f);
                // f = P ^ hh ^ (P & [a < r]) = P & [2a >= r]
                self.zero(&r[..j], f);
                self.cx(hh, f);
                self.lt(&[d], r, a, f);
                self.zero(&r[..j], d);
                self.lt(&[d], r, a, f);
                self.zero(&r[..j], d);
                self.rev(|g| g.add(&[f], r, a, Some(hh)));
                self.zero(&r[..j], hh);
                self.swap(&[hh], f, a[0]);
                self.zero(&r[..j], hh);
            }
        }
    }

    // Exact pack with clean prefix ladder in `p_wires` (e.g. k[9..n-3] in residue_post where k enters 0^n):
    // Replaces 254 O(j) zero checks with O(n) clean prefix ladder!
    fn pack_clean_ladder(&mut self, r: &S, a: &S, e: i32, h: i32, f: i32, p_wires: &S) {
        let n = r.len();
        let seg1 = p_wires.len().min(n - 1);
        let run_step = |g: &mut C, ew: i32| {
            g.rot(&[ew], &cat1(a, h), 1);
            g.cx(ew, f);
            g.cx(h, f);
            g.lt(&[ew], r, a, f);
            g.rev(|g| g.add(&[f], r, a, Some(h)));
            g.swap(&[ew], f, a[0]);
        };
        self.x(r[0]);
        self.cx(r[0], p_wires[0]);
        self.x(r[0]);
        run_step(self, p_wires[0]);
        for j in 2..=seg1 {
            self.x(r[j - 1]);
            self.raw(p_wires[j - 2], r[j - 1], p_wires[j - 1]);
            self.x(r[j - 1]);
            run_step(self, p_wires[j - 1]);
        }
        if seg1 < n - 1 {
            self.cx(p_wires[seg1 - 1], e);
        }
        self.xs(&r[..seg1]);
        for j in (2..=seg1).rev() {
            self.raw(p_wires[j - 2], r[j - 1], p_wires[j - 1]);
        }
        self.cx(r[0], p_wires[0]);
        self.xs(&r[..seg1]);
        if seg1 < n - 1 {
            let rem = (n - 1) - seg1;
            assert!(rem <= p_wires.len());
            self.x(r[seg1]);
            self.raw(e, r[seg1], p_wires[0]);
            self.x(r[seg1]);
            run_step(self, p_wires[0]);
            for t in 1..rem {
                self.x(r[seg1 + t]);
                self.raw(p_wires[t - 1], r[seg1 + t], p_wires[t]);
                self.x(r[seg1 + t]);
                run_step(self, p_wires[t]);
            }
            self.xs(&r[seg1..n - 1]);
            for t in (1..rem).rev() {
                self.raw(p_wires[t - 1], r[seg1 + t], p_wires[t]);
            }
            self.raw(e, r[seg1], p_wires[0]);
            self.xs(&r[seg1..n - 1]);
            self.xs(&r[..seg1]);
            self.cx(r[0], p_wires[0]);
            for j in 2..=seg1 {
                self.raw(p_wires[j - 2], r[j - 1], p_wires[j - 1]);
            }
            self.cx(p_wires[seg1 - 1], e);
            for j in (2..=seg1).rev() {
                self.raw(p_wires[j - 2], r[j - 1], p_wires[j - 1]);
            }
            self.cx(r[0], p_wires[0]);
            self.xs(&r[..seg1]);
        }
    }

    // Fast 1-CCX-per-tap controlled pick: XORs en & b[ctz(a)] into z (strict no-op when en == 0).
    fn pick_ctrl(&mut self, en: i32, a: &S, b: &S, z: i32, d: &S) {
        self.raw(en, b[0], z);
        let pre = &a[..a.len() - 1];
        let m = pre.len();
        self.xs(pre);
        let a_ext = cat(&[en], pre);
        if self.width <= 627 {
            for i in (0..m).rev() {
                self.cx(b[i], b[i + 1]);
            }
            self.prefix(&a_ext, d, |g, j, h| {
                if j >= 1 {
                    g.raw(h, b[j], z);
                }
            });
            for i in 0..m {
                self.cx(b[i], b[i + 1]);
            }
        } else {
            self.prefix(&a_ext, d, |g, j, h| {
                if j >= 1 {
                    let i = j - 1;
                    g.cx(b[i], b[i + 1]);
                    g.raw(h, b[i + 1], z);
                    g.cx(b[i], b[i + 1]);
                }
            });
        }
        self.xs(pre);
    }
    fn pick_ctrl_alt(&mut self, en: i32, a: &S, b: &S, z: i32, d: &S, st: &mut bool) {
        self.raw(en, b[0], z);
        let pre = &a[..a.len() - 1];
        let m = pre.len();
        self.xs(pre);
        let a_ext = cat(&[en], pre);
        for i in (0..m).rev() {
            self.cx(b[i], b[i + 1]);
        }
        self.prefix_alt_tap(&a_ext, d, st, |g, j, h| {
            if j >= 1 {
                g.raw(h, b[j], z);
            }
        });
        for i in 0..m {
            self.cx(b[i], b[i + 1]);
        }
        self.xs(pre);
    }

    // Fast exact controlled pick of bit (ctz(a) + 1) of `a` itself: z ^= en & a[ctz(a) + 1].
    fn pick_next_self(&mut self, en: i32, a: &S, z: i32, d: &S) {
        let n = a.len();
        assert!(n >= 3 && d.len() >= n - 2);
        self.raw(en, a[1], z);
        self.xs(a);
        let a_ext = cat(&[en], &a[..n - 2]);
        self.prefix(&a_ext, d, |g, j, h| {
            if j >= 1 {
                let i = j - 1;
                g.cx(a[i + 1], a[i + 2]);
                g.raw(h, a[i + 2], z);
                g.cx(a[i + 1], a[i + 2]);
            }
        });
        self.xs(a);
    }

    // Two-reflection dirty-flag controlled shift (0 clean wires! uses dirty `d` disjoint from control & b).
    fn shift_dirty(&mut self, control: &S, b: &S, d: i32, dir: i64) {
        let n = b.len();
        for j in 0..8 {
            let s = (-(dir * (1i64 << j))).rem_euclid(n as i64) as usize;
            let test = |g: &mut C| {
                for i in (1 << j..control.len()).step_by(1 << j) {
                    g.zero(&control[..i], d);
                }
            };
            let refl1 = |g: &mut C| {
                for i in 0..n {
                    let k = (s + n - i) % n;
                    if i < k {
                        g.swap(&[d], b[i], b[k]);
                    }
                }
            };
            let refl2 = |g: &mut C| {
                for i in 1..n {
                    if i < n - i {
                        g.swap(&[d], b[i], b[n - i]);
                    }
                }
            };
            refl1(self);
            test(self);
            refl1(self);
            self.rev(test);

            refl2(self);
            test(self);
            refl2(self);
            self.rev(test);
        }
    }

    // Two-reflection dirty-flag rotation by +1 on `a` controlled on `toggle_p(g, d)`:
    // Uses 2*n single-controlled swaps (~260 CCX) instead of n multi-controlled swaps (~516 CCX)!
    fn rot1_dirty(&mut self, a: &S, d: i32, toggle_p: impl Fn(&mut C, i32)) {
        let n = a.len();
        let s = n - 1; // (-1) mod n
        let refl1 = |g: &mut C| {
            for i in 0..n {
                let k = (s + n - i) % n;
                if i < k {
                    g.swap(&[d], a[i], a[k]);
                }
            }
        };
        let refl2 = |g: &mut C| {
            for i in 1..n {
                if i < n - i {
                    g.swap(&[d], a[i], a[n - i]);
                }
            }
        };
        refl1(self);
        toggle_p(self, d);
        refl1(self);
        toggle_p(self, d);
        refl2(self);
        toggle_p(self, d);
        refl2(self);
        toggle_p(self, d);
    }

    // 627Q h[3]-free extended mask: ext = [y[256], h[0], h[1], h[2]] (259 bits), 0 extra clean wires!
    fn mask_ext_627(&mut self, r: &S, ext: &S, u: &S, pass: &S) {
        assert_eq!(r.len(), 129);
        assert_eq!(u.len(), 129);
        assert_eq!(ext.len(), 259);
        let hi: V = r.iter().rev().copied().collect();
        self.shift(&hi, u, ext[258], 1);
        for j in 0..128 {
            let q = u[j];
            let mut d = pass.to_vec();
            d.extend(u.iter().copied().filter(|&z| q != z));
            self.asymmetric(&[q], r, &ext[j..258], ext[258], &d);
        }
        {
            let q = u[128];
            let d01 = &pass[..2];
            let r_ext = cat(r, d01);
            self.add(&[q], &r_ext, &ext[128..259], None);
            self.rev(|g| g.add(&[q], d01, &ext[257..259], None));
        }
        self.rev(|g| g.shift_dirty(&hi, u, pass[0], 1));
    }

    // Controlled shift on clean f (no-op when en == 0)
    fn shift_ctrl(&mut self, en: i32, control: &S, b: &S, flag: i32, dir: i64) {
        for j in 0..8 {
            let test = |g: &mut C| {
                for i in (1 << j..control.len()).step_by(1 << j) {
                    g.xs(&control[..i]);
                    g.op(&cat(&[en], &control[..i]), flag);
                    g.xs(&control[..i]);
                }
            };
            test(self);
            self.rot(&[flag], b, dir * (1 << j));
            self.rev(test);
        }
    }

    // Controlled norm for Branch 3 (en == 1 implies 4 nmid r && r >= 3, so ctz(r) in {0, 1} and clz128(r) <= 126!)
    // Replaces 8-stage ctz shift_ctrl with a single 1-bit conditional rot on (!r[0]), and skips j=127!
    fn norm_ctrl_b3(&mut self, en: i32, r: &S, k: &S, f: i32) {
        let n = r.len();
        let hi: V = r.iter().copied().rev().collect();
        // Shift k left by ctz(r) in {0, 1}: compute f = en & !r[0]
        self.x(r[0]);
        self.raw(en, r[0], f);
        self.x(r[0]);
        self.rot(&[f], k, 1);
        self.x(r[0]);
        self.raw(en, r[0], f);
        self.x(r[0]);
        // Shift k left by clz128(r)
        self.shift_ctrl(en, &hi, k, f, 1);
        for j in 1..n - 1 {
            let mut key = hi[..=j].to_vec();
            self.xs(&key[..j]);
            self.op(&cat(&[en], &key), f);
            self.xs(&key[..j]);
            self.rot(&[f], r, j as i64);
            if j <= 8 {
                self.cx(f, k[j - 1]);
                key = vec![en, r[n - 1], k[j - 1]];
            } else {
                self.cx(f, k[8]);
                key = vec![en, r[n - 1], k[8]];
                for i in 0..7 {
                    if (j - 9) >> i & 1 != 0 {
                        self.cx(f, k[i]);
                    } else {
                        self.x(k[i]);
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
                        self.x(k[i]);
                    }
                }
            }
        }
    }

    // norm when k == 0^n on entry: skips the two no-op shifts on k and never touches k[n-1]!
    fn norm_zero_k(&mut self, r: &S, k: &S, f: i32) {
        let n = r.len();
        assert!(n >= 10 && f != k[0] && f != k[8]);
        if self.width <= 627 {
            self.norm_barrel_body(r, k, f, true);
            return;
        }
        let hi: V = r.iter().copied().rev().collect();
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
                        self.cx(f, k[i]);
                    } else {
                        self.x(k[i]);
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
                        self.x(k[i]);
                    }
                }
            }
        }
    }

    // Controlled double on normalized (r, k) with clean f (strict identity when en == 0!)
    fn double_ctrl(&mut self, en: i32, r: &S, k: &S, f: i32, d: &S) {
        let b = r[r.len() - 1];
        self.stash(r, k);
        self.rot(&[en], &cat1(&k[1..], f), 1);
        self.x(b);
        self.swap(&[en, b], k[0], k[1]);
        self.x(b);
        self.rev(|g| g.stash(r, k));
        self.cx(en, f);
        self.lt(&[en], r, k, f);
        self.rev(|g| g.add(&[f], r, k, None));
        self.pick_ctrl(en, r, k, f, d);
    }

    // Controlled add of normalized u_arith (with stashed tag) into d_mod mod r_norm (strict identity when en == 0!)
    fn add_unorm_mod_ctrl(&mut self, en: i32, r: &S, u: &S, d_mod: &S, f: i32) {
        let b = r[r.len() - 1];
        self.stash(r, u);
        self.limb(u, d_mod, b, en, f, false);
        self.rev(|g| g.stash(r, u));
        self.cx(en, f);
        self.lt(&[en], r, d_mod, f);
        self.rev(|g| g.add(&[f], r, d_mod, None));
        self.stash(r, u);
        self.limb(u, d_mod, b, en, f, true);
        self.rev(|g| g.stash(r, u));
    }

    // Unified Branch 1+2 (r[m]==1 && !(r[0]==0 && r[1]==0), where m = r.len() - 1):
    // Handles BOTH n-bit odd r >= 2^m (en1) AND r = 2*m_odd >= 2^m (en2, with u pre-shifted << 1) in ONE loop!
    fn double_b12_ctrl(&mut self, r: &S, u: &S, f: i32, d_rot: i32) {
        let m = r.len() - 1;
        let uf = cat1(u, f);
        self.rot1_dirty(&uf, d_rot, |g, d| {
            g.cx(r[m], d);
            g.x(r[0]);
            g.x(r[1]);
            g.op(&[r[m], r[0], r[1]], d);
            g.x(r[1]);
            g.x(r[0]);
        });
        let c2 = [r[m], u[m]];
        self.op(&c2, f);
        self.lt(&c2, &r[..m], &u[..m], f);
        self.rev(|g| g.add(&[f], r, u, None));
        // Uncompute f: en1 => u[0], en2 => u[1]
        self.op(&[r[m], r[0], u[0]], f);
        self.x(r[0]);
        self.op(&[r[m], r[0], r[1], u[1]], f);
        self.x(r[0]);
    }

    // Unified Branch 1+2 modular add into d_mod mod r (12 calls total; exact for both en1 and en2!)
    fn add_mod_b12_ctrl(&mut self, r: &S, u: &S, d_mod: &S, f: i32) {
        let m = r.len() - 1;
        let en1 = [r[m], r[0]];
        self.add(&en1, u, d_mod, Some(f));
        self.x(r[0]);
        let en2 = [r[m], r[0], r[1]];
        self.add(&en2, u, d_mod, Some(f));
        self.x(r[0]);
        // When 4 | r, d_mod[m] == h[0] == 0 so [r[m], d_mod[m]] never fires when 4 | r!
        let c2 = [r[m], d_mod[m]];
        self.op(&c2, f);
        self.lt(&c2, &r[..m], &d_mod[..m], f);
        self.rev(|g| g.add(&[f], r, d_mod, None));
        self.lt(&en1, u, d_mod, f);
        self.x(r[0]);
        self.lt(&en2, u, d_mod, f);
        self.x(r[0]);
    }

    // B4-11 (exact): 7-stage binary barrel normalizer for odd r_sub (3 <= r_sub < 2^m, 0 < u_sub < r_sub).
    // Zero tag bits stored in u_sub because ctz(r_norm) === clz_m(r_sub) identically!
    fn norm_odd_b3_fast(&mut self, en: i32, r_sub: &S, u_sub: &S, f: i32, d_pick: &S) {
        let m = r_sub.len();
        assert!(m >= 65 && m <= 128 && d_pick.len() >= m - 1);
        for b in (0..7).rev() {
            let step = 1usize << b;
            self.xs(&r_sub[m - step..m]);
            self.op(&cat(&[en], &r_sub[m - step..m]), f);
            self.xs(&r_sub[m - step..m]);
            self.rot(&[f], r_sub, step as i64);
            self.rot(&[f], u_sub, step as i64);
            // Uncompute f = en & [bit b of ctz(r_sub)] via 1 dirty prefix ladder (504 CCX).
            let pre = &r_sub[..m - 1];
            self.xs(pre);
            let a_ext = cat(&[en], pre);
            self.prefix(&a_ext, d_pick, |g, j, hv| {
                if j >= step && j % step == 0 {
                    g.cx(hv, f);
                }
            });
            self.xs(pre);
        }
    }

    // B4-11 (exact): tag-free controlled double on normalized odd-derived (r_sub, u_sub) (zero stash!).
    fn double_ctrl_notag(&mut self, en: i32, r_sub: &S, u_sub: &S, f: i32, d_pick: &S) {
        self.rot(&[en], &cat1(u_sub, f), 1);
        self.cx(en, f);
        self.lt(&[en], r_sub, u_sub, f);
        self.rev(|g| g.add(&[f], r_sub, u_sub, None));
        self.pick_ctrl(en, r_sub, u_sub, f, d_pick);
    }

    // B4-11 (exact): tag-free controlled modular add of u_sub into dirty d_mod mod r_sub (zero stash/limb!).
    fn add_mod_ctrl_notag(&mut self, en: i32, r_sub: &S, u_sub: &S, d_mod: &S, f: i32) {
        self.add(&[en], u_sub, d_mod, Some(f));
        self.cx(en, f);
        self.lt(&[en], r_sub, d_mod, f);
        self.rev(|g| g.add(&[f], r_sub, d_mod, None));
        self.lt(&[en], u_sub, d_mod, f);
    }

    // B4-11 (exact): tag-free forward-only NAF P update for Branch 3.
    fn naf_p_norm_fwd_notag(&mut self, en: i32, r_sub: &S, u_sub: &S, d_mod: &S, f: i32, d_pick: &S) {
        let step_sub = |g: &mut C| g.rev(|g| g.add_mod_ctrl_notag(en, r_sub, u_sub, d_mod, f));
        let step_add = |g: &mut C| g.add_mod_ctrl_notag(en, r_sub, u_sub, d_mod, f);
        step_sub(self); // -1
        for _ in 0..4 { self.double_ctrl_notag(en, r_sub, u_sub, f, d_pick); }
        step_sub(self); // -2^4
        for _ in 0..2 { self.double_ctrl_notag(en, r_sub, u_sub, f, d_pick); }
        step_add(self); // +2^6
        for _ in 0..4 { self.double_ctrl_notag(en, r_sub, u_sub, f, d_pick); }
        step_sub(self); // -2^10
        for _ in 0..22 { self.double_ctrl_notag(en, r_sub, u_sub, f, d_pick); }
        step_sub(self); // -2^32
        for _ in 0..224 { self.double_ctrl_notag(en, r_sub, u_sub, f, d_pick); }
        step_add(self); // +2^256
    }

    // Forward-only NAF P update for Unified Branch 1+2 (256 doubles ONCE)
    fn naf_p_b12_fwd(&mut self, r: &S, u: &S, d_mod: &S, f: i32, d_rot: i32) {
        let step_sub = |g: &mut C| g.rev(|g| g.add_mod_b12_ctrl(r, u, d_mod, f));
        let step_add = |g: &mut C| g.add_mod_b12_ctrl(r, u, d_mod, f);
        step_sub(self); // -1
        for _ in 0..4 { self.double_b12_ctrl(r, u, f, d_rot); }
        step_sub(self); // -2^4
        for _ in 0..2 { self.double_b12_ctrl(r, u, f, d_rot); }
        step_add(self); // +2^6
        for _ in 0..4 { self.double_b12_ctrl(r, u, f, d_rot); }
        step_sub(self); // -2^10
        for _ in 0..22 { self.double_b12_ctrl(r, u, f, d_rot); }
        step_sub(self); // -2^32
        for _ in 0..224 { self.double_b12_ctrl(r, u, f, d_rot); }
        step_add(self); // +2^256
    }

    // Forward-only NAF P update on d_mod mod normalized r_norm (Branch 3, 256 doubles ONCE)
    fn naf_p_norm_fwd(&mut self, en: i32, r: &S, u: &S, d_mod: &S, f: i32, d_pick: &S) {
        let step_sub = |g: &mut C| g.rev(|g| g.add_unorm_mod_ctrl(en, r, u, d_mod, f));
        let step_add = |g: &mut C| g.add_unorm_mod_ctrl(en, r, u, d_mod, f);
        step_sub(self); // -1
        for _ in 0..4 { self.double_ctrl(en, r, u, f, d_pick); }
        step_sub(self); // -2^4
        for _ in 0..2 { self.double_ctrl(en, r, u, f, d_pick); }
        step_add(self); // +2^6
        for _ in 0..4 { self.double_ctrl(en, r, u, f, d_pick); }
        step_sub(self); // -2^10
        for _ in 0..22 { self.double_ctrl(en, r, u, f, d_pick); }
        step_sub(self); // -2^32
        for _ in 0..224 { self.double_ctrl(en, r, u, f, d_pick); }
        step_add(self); // +2^256
    }

    // 627Q prelude (1 single pmod!): maps |r, 0, h=0> -> |r, u_min(r), h=(0,0,sg(r))>
    fn inv_prelude_set_627(&mut self, r: &S, u: &S, h: &S, loan: &S) {
        let n = r.len();
        self.pmod(r, u, h[0], h[1], loan);
        let high = u[n - 1];
        self.cx(high, h[2]);
        self.x(high);
        self.lt(&[high], &u[..n - 1], &r[1..], h[2]);
        self.x(high);
        self.xs(r);
        self.add(&[h[2]], r, u, None);
        self.xs(r);
        for &z in u { self.cx(h[2], z); }
    }

    // 627Q 0-Hmr 100% unitary relay + sign-recovery body:
    // Maps |r, u_min(r), h=0> -> |r, p^-1 mod r, h=0> exact for ALL 1 <= r < 2^n (n in {127, 129})!
    fn inv_body_627(&mut self, r: &S, u: &S, h: &S, spare_wire: Option<i32>, loan: &S, fast_signrec: bool) {
        let n = r.len();
        assert!(matches!(n, 125 | 127 | 128 | 129));
        assert_eq!(h.len(), 3);
        let m = n - 1;
        // Step 2: Run 2n+3 relay (sign: None, normalize_pos: false) with v_0 = 1 in h[1]!
        let l = cat1(r, h[0]);
        let b = cat1(u, h[1]);
        self.x(h[1]);
        let cfg = relay::SignedRelayCfg {
            n,
            l: l.clone(),
            r: b.clone(),
            loan: loan.to_vec(),
            fire: h[2],
            sign: None,
            back: false,
            all_gcd: false,
            normalize_pos: false,
        };
        relay::emit_stream_opt_spare(&cfg, spare_wire, true, |kind, a, b, t| {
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

        // Now u = u_raw in [0, r/2] (u[m] === 0 ALWAYS!), p*u_raw === (-1)^s (mod r), h[0..3] == 0!
        // Step 3: Exact 0-Hmr 1-bit-carry zero-wrap sign recovery into h[2]!

        // Branch 0: 4 | r (!r[0] && !r[1], r >= 4) => p === 3 (mod 4) => s = [u_raw === 1 (mod 4)]
        self.x(r[0]);
        self.x(r[1]);
        self.x(u[1]);
        self.op(&[r[0], r[1], u[0], u[1]], h[2]);
        self.x(u[1]);
        self.x(r[1]);
        self.x(r[0]);

        // Unified Branch 1+2: r[m] == 1 && !(r[0]==0 && r[1]==0)
        {
            let d_mod = cat(&loan[..m], &[h[0]]);
            let d_rot = loan[255];
            let shift_u_en2 = |g: &mut C| {
                g.x(r[0]);
                g.op(&[r[m], r[0], r[1]], h[1]);
                g.x(r[0]);
                g.rot(&[h[1]], u, 1);
                g.x(r[0]);
                g.op(&[r[m], r[0], r[1]], h[1]);
                g.x(r[0]);
            };
            shift_u_en2(self);
            // Pre-carry for en1 (m1=r[1], b0=d_mod[0], b1=d_mod[1])
            self.op(&[r[m], r[0], d_mod[1]], h[2]);
            self.op(&[r[m], r[0], r[1], d_mod[0]], h[2]);
            // Pre-carry for en2 (m1=r[2], b0=d_mod[1], b1=d_mod[2])
            self.x(r[0]);
            self.op(&[r[m], r[0], r[1], d_mod[2]], h[2]);
            self.op(&[r[m], r[0], r[1], r[2], d_mod[1]], h[2]);
            self.x(r[0]);
            // Forward 6-term NAF update (256 doubles ONCE)
            self.naf_p_b12_fwd(r, u, &d_mod, h[1], d_rot);
            // Post-finish for en1
            self.op(&[r[m], r[0], d_mod[1]], h[2]);
            self.x(r[1]);
            self.x(d_mod[0]);
            self.op(&[r[m], r[0], r[1], d_mod[0]], h[2]);
            self.x(d_mod[0]);
            self.x(r[1]);
            // Post-finish for en2
            self.x(r[0]);
            self.op(&[r[m], r[0], r[1], d_mod[2]], h[2]);
            self.x(r[2]);
            self.x(d_mod[1]);
            self.op(&[r[m], r[0], r[1], r[2], d_mod[1]], h[2]);
            self.x(d_mod[1]);
            self.x(r[2]);
            self.x(r[0]);
            // Reverse 6-term NAF update + undo en2 pre-shift
            self.rev(|g| g.naf_p_b12_fwd(r, u, &d_mod, h[1], d_rot));
            self.rev(shift_u_en2);
        }

        // Branch 3: r[m] == 0 && !(r[0]==0 && r[1]==0) && r >= 3 (r < 2^m, 4 nmid r)
        {
            let en_b = u[m];
            let r_sub = &r[..m];
            let u_sub = &u[..m];
            let d_mod = cat(&loan[..m - 1], &[h[0]]);
            let d_pick = &loan[m..2 * m];
            let set_en_b = |g: &mut C| {
                g.x(r[m]);
                g.cx(r[m], en_b);
                g.x(r[0]);
                g.x(r[1]);
                g.op(&[r[m], r[0], r[1]], en_b);
                g.x(r[1]);
                g.x(r[0]);
                g.x(r[m]);
                g.zero(&r[1..n], en_b);
                g.x(r[0]);
                g.xs(&r[2..n]);
                g.op(&cat(&[r[0], r[1]], &r[2..n]), en_b);
                g.xs(&r[2..n]);
                g.x(r[0]);
            };
            set_en_b(self);
            if fast_signrec {
                // B4-11 (exact): record e = !r[0] into r[m] (0 when en_b==1), halve r_sub when e==1 so r_sub is ODD,
                // then run 7-stage binary barrel normalizer + tag-free NAF update (zero stash!).
                let halve_even_r = |g: &mut C| {
                    g.x(r[0]);
                    g.raw(en_b, r[0], h[1]);
                    g.x(r[0]);
                    g.cx(h[1], r[m]);
                    g.rot(&[h[1]], r_sub, -1);
                    g.raw(en_b, r[m], h[1]);
                };
                halve_even_r(self);
                self.norm_odd_b3_fast(en_b, r_sub, u_sub, h[1], d_pick);
                // Pre-carry: h[2] ^= en_b & (b1_old ^ (b0_old & m1))
                self.pick_ctrl(en_b, &r_sub[..m - 1], &d_mod[1..m], h[2], d_pick);
                self.pick_next_self(en_b, r_sub, h[1], d_pick);
                self.pick_ctrl(h[1], r_sub, &d_mod, h[2], d_pick);
                self.pick_next_self(en_b, r_sub, h[1], d_pick);
                // Forward 6-term tag-free NAF update
                self.naf_p_norm_fwd_notag(en_b, r_sub, u_sub, &d_mod, h[1], d_pick);
                // Post-finish: h[2] ^= en_b & (b1_new ^ (!m1 & !b0_new))
                self.pick_ctrl(en_b, &r_sub[..m - 1], &d_mod[1..m], h[2], d_pick);
                self.cx(en_b, h[1]);
                self.pick_next_self(en_b, r_sub, h[1], d_pick);
                self.cx(h[1], h[2]);
                self.pick_ctrl(h[1], r_sub, &d_mod, h[2], d_pick);
                self.pick_next_self(en_b, r_sub, h[1], d_pick);
                self.cx(en_b, h[1]);
                // Reverse NAF + undo normalizer + undo halve_even_r
                self.rev(|g| g.naf_p_norm_fwd_notag(en_b, r_sub, u_sub, &d_mod, h[1], d_pick));
                self.rev(|g| g.norm_odd_b3_fast(en_b, r_sub, u_sub, h[1], d_pick));
                self.rev(halve_even_r);
            } else {
                self.norm_ctrl_b3(en_b, r_sub, u_sub, h[1]);
                self.pick_ctrl(en_b, &r_sub[..m - 1], &d_mod[1..m], h[2], d_pick);
                self.pick_next_self(en_b, r_sub, h[1], d_pick);
                self.pick_ctrl(h[1], r_sub, &d_mod, h[2], d_pick);
                self.pick_next_self(en_b, r_sub, h[1], d_pick);
                self.naf_p_norm_fwd(en_b, r_sub, u_sub, &d_mod, h[1], d_pick);
                self.pick_ctrl(en_b, &r_sub[..m - 1], &d_mod[1..m], h[2], d_pick);
                self.cx(en_b, h[1]);
                self.pick_next_self(en_b, r_sub, h[1], d_pick);
                self.cx(h[1], h[2]);
                self.pick_ctrl(h[1], r_sub, &d_mod, h[2], d_pick);
                self.pick_next_self(en_b, r_sub, h[1], d_pick);
                self.cx(en_b, h[1]);
                self.rev(|g| g.naf_p_norm_fwd(en_b, r_sub, u_sub, &d_mod, h[1], d_pick));
                self.rev(|g| g.norm_ctrl_b3(en_b, r_sub, u_sub, h[1]));
            }
            set_en_b(self);
        }

        // Step 4: Negate u <- r - u controlled on h[2] (= s), then uncompute h[2] = [2*u > r]!
        self.xs(r);
        self.add(&[h[2]], r, u, None);
        self.xs(r);
        for &z in u { self.cx(h[2], z); }
        self.lt(&[], &cat(&[h[0]], u), &cat1(r, h[1]), h[2]);
    }

    // TTK limb with bit-0 bypass and NO carry-out `f` wire (for 0-clean iter0_neg_a_arith)
    fn limb_no_f(&mut self, a: &S, k: &S, b: i32, c: i32) {
        let m = a.len() - 1;
        for i in 1..=m { self.cx(a[i], k[i]); }
        for i in (1..m).rev() { self.cx(a[i], a[i + 1]); }
        self.x(b);
        self.op(&[b, k[0], a[0]], a[1]);
        for i in 1..m { self.raw(k[i], a[i], a[i + 1]); }
        self.raw(c, a[m], k[m]);
        for i in (1..m).rev() {
            self.raw(k[i], a[i], a[i + 1]);
            self.raw(c, a[i], k[i]);
        }
        self.op(&[b, k[0], a[0]], a[1]);
        self.op(&[b, c, a[0]], k[0]);
        self.x(b);
        for i in 1..m { self.cx(a[i], a[i + 1]); }
        for i in 1..=m { self.cx(a[i], k[i]); }
    }

    fn iter0_neg_a_arith(&mut self, r: &S, k: &S, a: &S, c0: i32, d_no_c0: &S, fast: bool) {
        let b = r[r.len() - 1];
        self.add(&[c0], r, k, None);
        if fast {
            self.stash_fast(r, k);
            self.low_xor_fast(r, k, a, &[c0], d_no_c0);
            self.rev(|g| g.limb_no_f(a, k, b, c0));
            self.rev(|g| g.stash_fast(r, k));
        } else {
            self.stash(r, k);
            self.low_xor(r, k, a, &[c0], d_no_c0);
            self.rev(|g| g.limb_no_f(a, k, b, c0));
            self.rev(|g| g.stash(r, k));
        }
    }

    fn toggle_k_arith_nonzero(&mut self, r: &S, k: &S, tgt: i32, fast: bool) {
        if fast { self.stash_fast(r, k); } else { self.stash(r, k); }
        let b = r[r.len() - 1];
        self.x(tgt);
        self.zero(&k[1..], tgt);
        self.x(b);
        self.xs(&k[1..]);
        self.op(&cat(&[b, k[0]], &k[1..]), tgt);
        self.xs(&k[1..]);
        self.x(b);
        if fast { self.rev(|g| g.stash_fast(r, k)); } else { self.rev(|g| g.stash(r, k)); }
    }

    fn residue_pre_627(&mut self, r: &S, y: &S, k: &S, h: &S, fast: bool) {
        let n = r.len();
        let data = cat1(y, h[0]);
        let a = &data[..n];
        let qs = &data[n..];
        let f = h[1];
        let d = qs;
        assert!(d.len() >= n - 1);
        self.norm(r, k, f);
        let div = |g: &mut C| {
            g.divide(r, &data);
            g.pack_2clean(r, a, h[1], h[2], qs[0]);
        };
        div(self);
        for _ in qs {
            self.rev(|g| g.double_opt(r, k, f, d, fast));
        }
        if self.width <= 627 && n >= 2 {
            let mid = qs.len() / 2;
            let pre = &r[..n - 1];
            for half in [&qs[mid..], &qs[..mid]] {
                let mut mask = [false; 630];
                mask[f as usize] = true;
                for &q in r.iter().chain(k).chain(a).chain(half) {
                    mask[q as usize] = true;
                }
                let d_alt: V = (0..self.width as i32)
                    .rev()
                    .filter(|&q| !mask[q as usize])
                    .take(n - 1)
                    .collect();
                assert_eq!(d_alt.len(), n - 1);
                self.xs(pre);
                let mut st = self.prefix_alt_enter(pre, &d_alt);
                self.xs(pre);
                for &c in half.iter().rev() {
                    self.double_opt_alt(r, k, f, &d_alt, &mut st, fast);
                    self.rev(|g| {
                        g.mac_opt(
                            r,
                            k,
                            a,
                            c,
                            f,
                            &d.iter().copied().filter(|&z| z != c).collect::<V>(),
                            fast,
                        )
                    });
                }
                self.xs(pre);
                self.prefix_alt_exit(pre, &d_alt, st);
                self.xs(pre);
            }
        } else {
            for &c in qs.iter().rev() {
                self.double_opt(r, k, f, d, fast);
                self.rev(|g| {
                    g.mac_opt(
                        r,
                        k,
                        a,
                        c,
                        f,
                        &d.iter().copied().filter(|&z| z != c).collect::<V>(),
                        fast,
                    )
                });
            }
        }
        self.rev(div);
        self.rev(|g| g.norm(r, k, f));
    }

    fn residue_post_and_repay_627(
        &mut self,
        r: &S,
        y: &S,
        k: &S,
        h: &S,
        bit0: u16,
        bit_q129: u16,
        omit_q129_phase_mutant: bool,
        fast: bool,
    ) {
        let n = r.len();
        let data = cat(y, &h[..3]);
        let a = &data[..n];
        let qs = &data[n..];
        assert_eq!(qs.len(), n + 1);
        let c0 = qs[n];
        let qs_rem = &qs[..n];
        let d_rem = qs_rem;

        let prefix = |g: &mut C| {
            g.norm_zero_k(r, k, k[n - 1]);
            g.divide(r, &data);
            g.pack(r, a, k[n - 3], k[n - 2], k[n - 1]);
            g.iter0_neg_a_arith(r, k, a, c0, d_rem, fast);
        };
        prefix(self);

        self.g.push([12, c0 as u16, bit_q129, N]);
        let f = c0;

        let horner_129 = |g: &mut C| {
            for &c in qs_rem.iter().rev() {
                g.double_opt(r, k, f, d_rem, fast);
                g.rev(|g| {
                    g.mac_opt(
                        r,
                        k,
                        a,
                        c,
                        f,
                        &d_rem.iter().copied().filter(|&z| z != c).collect::<V>(),
                        fast,
                    )
                });
            }
            g.rev(|g| g.norm(r, k, f));
        };
        let st = self.g.len();
        horner_129(self);
        let end = self.g.len();
        phases(&mut self.g, 7, k, bit0);
        self.g.extend_from_within(st..end);
        let last = self.g.len();
        self.g[last - (end - st)..].reverse();

        self.toggle_k_arith_nonzero(r, k, c0, fast);
        if !omit_q129_phase_mutant {
            self.g.push([7, c0 as u16, bit_q129, N]);
        }
        self.rev(prefix);
    }

    // ---- Q = 625 (C = 130, h.len() == 2) exact helpers ----
    fn pack_1clean(&mut self, r: &S, a: &S, f: i32, d: i32) {
        assert_eq!(r.len(), a.len());
        for j in 1..r.len() {
            self.zero(&r[..j], f);
            self.rot(&[f], a, 1);
            for _ in 0..2 {
                self.raw(d, a[0], f);
                self.lt(&[d], r, a, f);
                self.zero(&r[..j], d);
            }
            self.lt(&[f], &r[1..], &a[1..], a[0]);
            self.rev(|g| g.add(&[f], r, a, None));
            self.cx(f, a[0]);
            self.xs(&r[..j]);
            self.op(&cat1(&r[..j], a[0]), f);
            self.xs(&r[..j]);
        }
    }

    // Gather the least-set-bit digit into x[0] and immediately
    // uncompute the basis change. A missing one selects the top digit.
    fn pick_first_624(&mut self, low: &S, x: &S, f: i32, bit: impl Fn(usize) -> bool) {
        self.pick_first_ctrl_624(low, x, f, bit, None);
    }

    fn pick_first_ctrl_624(&mut self, low: &S, x: &S, f: i32, bit: impl Fn(usize) -> bool, en: Option<i32>) {
        assert_eq!(low.len() + 1, x.len());
        let gather = |g: &mut C| {
            for i in (0..low.len()).rev() {
                g.cx(x[i], x[i + 1]);
                if bit(i) != bit(i + 1) { g.x(x[i + 1]); }
            }
            for i in (0..low.len()).rev() {
                g.cx(x[i + 1], x[i]);
                g.raw(low[i], x[i + 1], x[i]);
            }
        };
        gather(self);
        if let Some(e) = en {
            self.raw(e, x[0], f);
            if bit(0) { self.cx(e, f); }
        } else {
            self.cx(x[0], f);
            if bit(0) { self.x(f); }
        }
        self.rev(gather);
    }

    // Use one carry sweep for f ^= [x >= r] and x -= f*r.
    // With an implicit top one, the high digit participates twice:
    // first it gates the comparison, then it receives the subtraction.
    fn subtract_ge_624(&mut self, a: &S, x: &S, f: i32) {
        let n = a.len();
        assert!(n >= 2 && matches!(x.len() - n, 0 | 1));
        let k = n - 1;
        let top = x.get(n).copied();
        self.xs(&x[..n]);
        for i in 1..n { self.cx(a[i], x[i]); }
        if let Some(t) = top {
            self.cx(t, f);
            self.raw(t, a[k], f);
        } else {
            self.x(f);
            self.cx(a[k], f);
        }
        for i in (1..k).rev() { self.cx(a[i], a[i + 1]); }
        for i in 0..k { self.raw(x[i], a[i], a[i + 1]); }
        if let Some(t) = top {
            self.op(&[t, x[k], a[k]], f);
            self.op(&[f, x[k], a[k]], t);
        } else {
            self.raw(x[k], a[k], f);
        }
        self.raw(f, a[k], x[k]);
        for i in (0..k).rev() {
            self.raw(x[i], a[i], a[i + 1]);
            self.raw(f, a[i], x[i]);
        }
        for i in 1..k { self.cx(a[i], a[i + 1]); }
        if let Some(t) = top {
            self.raw(f, a[k], t);
            self.cx(f, t);
        }
        for i in 1..n { self.cx(a[i], x[i]); }
        self.xs(&x[..n]);
    }

    // Prepare P mod r from a clean accumulator. The inverse is
    // also used as a zero test on the image of that one input.
    fn pmod_short_624(&mut self, r:&S, b:&S, f:i32, loan:&S) {
        let n = r.len();
        assert!(matches!(n, 120 | 123 | 124 | 125 | 126 | 127 | 128) && b.len()==n && loan.len()>=n-2);
        let p = |i:usize| i>32 || ((0x1000003d0u64>>i)&1)==0;
        // Top n bits of P are all ones. Until the prefix fills
        // the word, cache [r < 2^j] in the unused high columns.
        let flag = |g:&mut C,j:usize| {
            g.x(r[j]);
            if j==n-1 { g.cx(r[j],b[j]); }
            else { g.raw(r[j],b[j+1],b[j]); }
            g.x(r[j]);
        };
        for j in (2..n).rev() { flag(self,j); }
        let mut x = vec![b[0]];
        for j in 1..=n {
            let m = j.max(2);
            if j>1 { x.insert(0,b[j-1]); }
            self.x(x[0]);
            if j==1 { x.push(b[1]); }
            if j<n {
                // The implicit top ones on both operands cancel
                // exactly when the high-zero flag is set.
                self.subtract_ge_624(&r[..m],&cat1(&x,b[m]),f);
                self.cx(f,b[m]);
            } else { self.subtract_ge_624(r,&x,f); }
            if j==1 {self.cx(x[0],f);self.x(f);} else {self.pick_first_624(&r[..m-1],&x,f,|_|true);}
            if j==1 { x.pop(); }
            else if j<n { flag(self,j); }
        }
        self.permute(&x,b);

        // With t trailing zeros, the low t bits are all ones.
        // Strip them and record max(t-9,0) below the arithmetic field.
        let enter = |g:&mut C| {
            g.xs(&r[..n-1]);
            g.prefix(&r[..n-1],loan,|g,i,h| {
                if i>=9 {
                    for j in 0..7 {
                        if ((i-8)^(i-9)) & (1<<j)!=0 {g.cx(h,b[j+1]);}
                    }
                }
            });
            g.xs(&r[..n-1]);
            g.zero(&r[..9],b[0]);
            g.zero(&r[..9],f);
            // Both words share the same dirty rotation predicate.
            let d=loan[0];
            let rem_len = n - 9;
            let reflect=|g:&mut C,p:usize| {
                for i in 0..rem_len {
                    let j=(p+rem_len-i)%rem_len;
                    if i<j {
                        g.swap(&[d],r[9+i],r[9+j]);
                        g.swap(&[d],b[9+i],b[9+j]);
                    }
                }
            };
            reflect(g,127%rem_len);
            for j in 0..7 {
                g.raw(f,b[j+1],d);
                g.rot(&[d],&r[9..],-(1<<j));
                g.rot(&[d],&b[9..],-(1<<j));
                g.raw(f,b[j+1],d);
            }
            reflect(g,0);
            g.zero(&r[..9],f);
        };
        let lows = |g:&mut C, end:bool| {
            g.xs(&r[..n-1]);
            g.prefix(&r[..n-1],loan,|g,i,h| {
                if !end || p(i) { g.cx(h,b[i]); }
            });
            g.xs(&r[..n-1]);
        };
        lows(self,false);
        enter(self);
        // With the sentinel one position higher, the half
        // unit just below the odd component starts clear.
        let mark=|g:&mut C,unit:bool| {
            let lo=usize::from(!unit);
            let basis=|g:&mut C|{
                for i in (0..9-lo).rev(){g.cx(b[i+1],b[i]);}
                for i in (0..9-lo).rev(){
                    g.cx(b[i],b[i+1]);g.raw(r[i+lo],b[i],b[i+1]);
                }
            };
            basis(g);
            if unit {g.x(b[0]);}else{g.x(b[0]);g.cx(r[0],b[0]);}
            g.rev(basis);
        };
        // X -> X-A for the run of (223 - n) one digits, M=2A+1.
        let center=|g:&mut C| {
            mark(g,false);
            g.xs(&b[..n-1]);g.add(&[],&r[1..],&b[..n-1],Some(b[n-1]));g.xs(&b[..n-1]);
        };
        center(self);
        for _ in 0..(223 - n) {
            self.swap(&[r[0]],f,b[0]);
            self.x(b[0]);
            for &q in &b[1..9] {self.swap(&[b[0]],f,q);}
            self.x(b[0]);
            self.rot(&[],&cat1(&b[9..],f),1);
            mark(self,true);
            self.x(f);
            for &q in b {self.cx(f,q);}
            self.add(&[],r,&cat(&[f],&b[..n-1]),Some(b[n-1]));
            self.cx(r[0],f);
            for &q in b {self.cx(f,q);}
            self.x(f);
            mark(self,false);
            for i in 0..10 {self.cx(r[i+1],b[i]);}
            self.pick_first_624(&r[..9],&b[..10],f,|_|false);
            for i in 0..10 {self.cx(r[i+1],b[i]);}
        }
        self.rev(center);
        for j in (0..33).rev() {
            self.swap(&[r[0]],f,b[0]);
            self.x(b[0]);
            for &q in &b[1..9] { self.swap(&[b[0]],f,q); }
            self.x(b[0]);
            self.rot(&[],&cat1(&b[9..],f),1);
            // Inject p[j+t] at the scaled odd unit.
            let route = |g:&mut C| {
                for i in (0..9).rev() {
                    g.x(r[i]); g.swap(&[r[i]],b[i],b[i+1]); g.x(r[i]);
                }
            };
            route(self); self.x(b[0]); self.rev(route);
            let correct = |g:&mut C, target:Option<i32>| {
                if j>32 {return;}
                for i in 0..=32-j {
                    if p(j+i) { continue; }
                    if i<9 {
                        g.xs(&r[..i]);
                        g.op(&r[..=i],target.unwrap_or(b[i]));
                        g.xs(&r[..i]);
                    } else {
                        // The stored shift is live precisely for even
                        // moduli with the low marker set. Odd words
                        // can have arbitrary b[0] during the stream.
                        g.x(r[0]);
                        for z in 0..7 { if (i-9)&(1<<z)==0 {g.x(b[z+1]);} }
                        g.op(&cat(&[r[0],b[0]],&b[1..8]),target.unwrap_or(b[9]));
                        for z in 0..7 { if (i-9)&(1<<z)==0 {g.x(b[z+1]);} }
                        g.x(r[0]);
                    }
                }
            };
            correct(self,None);
            self.subtract_ge_624(r,b,f);
            self.pick_first_624(&r[..9],&b[..10],f,|_|true);
            correct(self,Some(f));
        }
        self.rev(enter);
        lows(self,true);
    }

    fn pmod_1clean(&mut self, r: &S, b: &S, hi: i32, loan: &S) {
        let mut a = cat1(b, hi);
        let p = |i: usize| i < 256 && (i > 32 || ((0x1000003d1u64 - 1) >> i) & 1 == 0);
        if self.width <= 627 && r.len() >= 2 {
            for j in (0..256).rev() {
                a.rotate_right(1);
                if p(j) { self.x(a[0]); }
                let (h, y) = a.split_last().unwrap();
                self.subtract_ge_624(r, y, *h);
                self.pick_first_624(&r[..r.len() - 1], y, *h, |i| p(j + i));
            }
            self.permute(&a, &cat1(b, hi));
            return;
        }
        for j in (0..256).rev() {
            a.rotate_right(1);
            if p(j) { self.x(a[0]); }
            let (h, y) = a.split_last().unwrap();
            self.x(*h);
            self.lt(&[], r, y, *h);
            self.rev(|g| g.add(&[*h], r, y, None));
            self.pick(r, y, *h, loan, |i| p(j + i));
        }
        self.permute(&a, &cat1(b, hi));
    }

    fn residue_pre_625(&mut self, r: &S, y: &S, k: &S, h: &S, fast: bool) {
        let n = r.len();
        let data = cat1(y, h[0]);
        let a = &data[..n];
        let qs = &data[n..];
        let f = h[1];
        let d = qs;
        assert!(d.len() >= n - 1);
        self.norm(r, k, f);
        let div = |g: &mut C| {
            g.divide(r, &data);
            g.pack_1clean(r, a, h[1], qs[0]);
        };
        div(self);
        if self.width <= 627 && n >= 2 {
            self.rev(|g| {
                let pre = &r[..n - 1];
                g.xs(pre);
                let mut st = g.prefix_alt_enter(pre, d);
                g.xs(pre);
                for _ in qs {
                    g.double_opt_alt(r, k, f, d, &mut st, fast);
                }
                g.xs(pre);
                g.prefix_alt_exit(pre, d, st);
                g.xs(pre);
            });
        } else {
            for _ in qs {
                self.rev(|g| g.double_opt(r, k, f, d, fast));
            }
        }
        if self.width <= 627 && n >= 2 {
            let mid = qs.len() / 2;
            let pre = &r[..n - 1];
            for half in [&qs[mid..], &qs[..mid]] {
                let mut mask = [false; 630];
                mask[f as usize] = true;
                for &q in r.iter().chain(k).chain(a).chain(half) {
                    mask[q as usize] = true;
                }
                let d_alt: V = (0..self.width as i32)
                    .rev()
                    .filter(|&q| !mask[q as usize])
                    .take(n - 1)
                    .collect();
                assert_eq!(d_alt.len(), n - 1);
                self.xs(pre);
                let mut st = self.prefix_alt_enter(pre, &d_alt);
                self.xs(pre);
                for &c in half.iter().rev() {
                    self.double_opt_alt(r, k, f, &d_alt, &mut st, fast);
                    self.rev(|g| {
                        g.mac_opt(
                            r,
                            k,
                            a,
                            c,
                            f,
                            &d.iter().copied().filter(|&z| z != c).collect::<V>(),
                            fast,
                        )
                    });
                }
                self.xs(pre);
                self.prefix_alt_exit(pre, &d_alt, st);
                self.xs(pre);
            }
        } else {
            for &c in qs.iter().rev() {
                self.double_opt(r, k, f, d, fast);
                self.rev(|g| {
                    g.mac_opt(
                        r,
                        k,
                        a,
                        c,
                        f,
                        &d.iter().copied().filter(|&z| z != c).collect::<V>(),
                        fast,
                    )
                });
            }
        }
        self.rev(div);
        self.rev(|g| g.norm(r, k, f));
    }

    fn transfer_overflow_625(&mut self, r: &S, k: &S, a: &S, f: i32) {
        self.x(f);
        self.lt(&[], r, k, f);
        self.rev(|g| g.add(&[f], r, k, None));
        self.add(&[f], r, a, None);
        self.x(f);
        self.lt(&[], r, a, f);
    }

    fn residue_post_625(&mut self, r: &S, y: &S, k: &S, h: &S, bit0: u16, fast: bool) {
        let begin = self.g.len();
        let n = r.len();
        let data = cat(y, &h[..2]);
        let a = &data[..n];
        let qs = &data[n..];
        assert_eq!(qs.len(), n + 2);
        let c0 = qs[n + 1];
        let qs_rem = &qs[..n + 1];
        let d_rem = qs_rem;

        let prefix = |g: &mut C| {
            let prev_sp = g.clean_spare;
            if g.width <= 627 && prev_sp.is_none() {
                g.clean_spare = Some(k[n - 2]);
            }
            g.norm_zero_k(r, k, k[n - 1]);
            g.clean_spare = prev_sp;
            g.divide(r, &data);
            if g.width <= 627 {
                g.pack_clean_ladder(r, a, k[n - 3], k[n - 2], k[n - 1], &k[9..n - 3]);
            } else {
                g.pack(r, a, k[n - 3], k[n - 2], k[n - 1]);
            }
            g.iter0_neg_a_arith(r, k, a, c0, d_rem, fast);
        };
        prefix(self);

        self.toggle_k_arith_nonzero(r, k, c0, fast);
        self.transfer_overflow_625(r, k, a, c0);
        let f = c0;

        if self.width <= 627 && n >= 2 {
            let mid = qs_rem.len() / 2;
            let pre = &r[..n - 1];
            for half in [&qs_rem[mid..], &qs_rem[..mid]] {
                let mut mask = [false; 630];
                mask[f as usize] = true;
                for &q in r.iter().chain(k).chain(a).chain(half) {
                    mask[q as usize] = true;
                }
                let d_alt: V = (0..self.width as i32)
                    .rev()
                    .filter(|&q| !mask[q as usize])
                    .take(n - 1)
                    .collect();
                assert_eq!(d_alt.len(), n - 1);
                self.xs(pre);
                let mut st = self.prefix_alt_enter(pre, &d_alt);
                self.xs(pre);
                for &c in half.iter().rev() {
                    self.double_opt_alt(r, k, f, &d_alt, &mut st, fast);
                    self.rev(|g| {
                        g.mac_opt(
                            r,
                            k,
                            a,
                            c,
                            f,
                            &d_rem.iter().copied().filter(|&z| z != c).collect::<V>(),
                            fast,
                        )
                    });
                }
                self.xs(pre);
                self.prefix_alt_exit(pre, &d_alt, st);
                self.xs(pre);
            }
        } else {
            for &c in qs_rem.iter().rev() {
                self.double_opt(r, k, f, d_rem, fast);
                self.rev(|g| {
                    g.mac_opt(
                        r,
                        k,
                        a,
                        c,
                        f,
                        &d_rem.iter().copied().filter(|&z| z != c).collect::<V>(),
                        fast,
                    )
                });
            }
        }
        self.rev(|g| g.norm(r, k, f));

        let end = self.g.len();
        phases(&mut self.g, 7, k, bit0);
        self.g.extend_from_within(begin..end);
        self.g[end + k.len()..].reverse();
    }

    fn double_b12_625(&mut self, r: &S, u: &S, f: i32, d_rot: i32) {
        let m = r.len() - 1;
        let uf = cat1(u, f);
        self.rot1_dirty(&uf, d_rot, |g, d| {
            g.x(d);
            g.x(r[0]);
            g.x(r[1]);
            g.op(&[r[0], r[1]], d);
            g.x(r[1]);
            g.x(r[0]);
        });
        let c2 = [u[m]];
        self.op(&c2, f);
        self.lt(&c2, &r[..m], &u[..m], f);
        self.rev(|g| g.add(&[f], &r[..m], &u[..m], Some(u[m])));
        self.cx(f, u[m]);
        self.op(&[r[0], u[0]], f);
        self.x(r[0]);
        self.op(&[r[0], r[1], u[1]], f);
        self.x(r[0]);
    }

    fn add_mod_b12_625(&mut self, r: &S, u: &S, d_mod: &S, f: i32) {
        let m = r.len() - 1;
        let en1 = [r[0]];
        self.add(&en1, u, d_mod, Some(f));
        self.x(r[0]);
        let en2 = [r[0], r[1]];
        self.add(&en2, u, d_mod, Some(f));
        self.x(r[0]);
        let c2 = [d_mod[m]];
        self.op(&c2, f);
        self.lt(&c2, &r[..m], &d_mod[..m], f);
        self.rev(|g| g.add(&[f], &r[..m], &d_mod[..m], Some(d_mod[m])));
        self.cx(f, d_mod[m]);
        self.lt(&en1, u, d_mod, f);
        self.x(r[0]);
        self.lt(&en2, u, d_mod, f);
        self.x(r[0]);
    }

    fn naf_b12_625(&mut self, r: &S, u: &S, d_mod: &S, f: i32, d_rot: i32) {
        let step_sub = |g: &mut C| g.rev(|g| g.add_mod_b12_625(r, u, d_mod, f));
        let step_add = |g: &mut C| g.add_mod_b12_625(r, u, d_mod, f);
        step_sub(self);
        for _ in 0..4 { self.double_b12_625(r, u, f, d_rot); }
        step_sub(self);
        for _ in 0..2 { self.double_b12_625(r, u, f, d_rot); }
        step_add(self);
        for _ in 0..4 { self.double_b12_625(r, u, f, d_rot); }
        step_sub(self);
        for _ in 0..22 { self.double_b12_625(r, u, f, d_rot); }
        step_sub(self);
        for _ in 0..224 { self.double_b12_625(r, u, f, d_rot); }
        step_add(self);
    }

    fn next_625(&mut self, a: &S, z: i32, d: &S) {
        self.cx(a[1], z);
        self.xs(a);
        self.prefix(&a[..a.len() - 2], d, |g, i, h| {
            if i + 2 == a.len() - 1 {
                g.raw(h, a[i + 1], z);
            } else {
                g.cx(a[i + 1], a[i + 2]);
                g.raw(h, a[i + 2], z);
                g.cx(a[i + 1], a[i + 2]);
            }
        });
        self.xs(a);
    }

    fn norm_625(&mut self, r_sub: &S, u_sub: &S, f: i32, d_pick: &S) {
        let m = r_sub.len();
        assert!(m >= 65 && m <= 128 && d_pick.len() >= m - 1);
        for b in (0..7).rev() {
            let step = 1usize << b;
            self.xs(&r_sub[m - step..m]);
            self.op(&r_sub[m - step..m], f);
            self.xs(&r_sub[m - step..m]);
            self.rot(&[f], r_sub, step as i64);
            self.rot(&[f], u_sub, step as i64);
            let pre = &r_sub[..m - 1];
            self.xs(pre);
            let a_ext = pre.to_vec();
            self.prefix(&a_ext, d_pick, |g, j, hv| {
                if (j + 1) % step == 0 {
                    g.cx(hv, f);
                }
            });
            self.xs(pre);
        }
    }

    fn sub_if_625(&mut self, r: &S, x: &S, f: i32) {
        let m = x.len() - 1;
        self.subtract_ge_624(&r[..m], x, f);
    }

    fn dbl_625(&mut self, r_sub: &S, u_sub: &S, f: i32, _d_pick: &S) {
        self.rot(&[], &cat1(u_sub, f), 1);
        self.sub_if_625(r_sub, u_sub, f);
        self.pick_first_624(&r_sub[..r_sub.len() - 1], u_sub, f, |_| false);
    }

    fn madd_625(&mut self, r_sub: &S, u_sub: &S, d_mod: &S, f: i32) {
        self.add(&[], u_sub, d_mod, Some(f));
        self.sub_if_625(r_sub, d_mod, f);
        self.lt(&[], u_sub, d_mod, f);
    }

    fn naf_b3_625(&mut self, r_sub: &S, u_sub: &S, d_mod: &S, f: i32, d_pick: &S) {
        let step_sub = |g: &mut C| g.rev(|g| g.madd_625(r_sub, u_sub, d_mod, f));
        let step_add = |g: &mut C| g.madd_625(r_sub, u_sub, d_mod, f);
        step_sub(self);
        for _ in 0..4 { self.dbl_625(r_sub, u_sub, f, d_pick); }
        step_sub(self);
        for _ in 0..2 { self.dbl_625(r_sub, u_sub, f, d_pick); }
        step_add(self);
        for _ in 0..4 { self.dbl_625(r_sub, u_sub, f, d_pick); }
        step_sub(self);
        for _ in 0..22 { self.dbl_625(r_sub, u_sub, f, d_pick); }
        step_sub(self);
        for _ in 0..224 { self.dbl_625(r_sub, u_sub, f, d_pick); }
        step_add(self);
    }

    fn signrec_625(&mut self, r: &S, u: &S, h: &S, loan: &S) {
        let n = r.len();
        let m = n - 1;
        assert!(n == 128 && h.len() == 2 && loan.len() >= 256);
        let d = loan[254];
        let sg = h[1];
        self.x(r[0]); self.x(r[1]); self.x(u[1]);
        self.op(&[r[0], r[1], u[0], u[1]], sg);
        self.x(u[1]); self.x(r[1]); self.x(r[0]);
        let b12 = |this: &mut C| {
            this.x(r[m]);
            let d_mod = cat1(&loan[..m], r[m]);
            let d_rot = loan[255];
            let shift_u_en2 = |g: &mut C| {
                g.x(r[0]);
                g.op(&[r[0], r[1]], h[0]);
                g.x(r[0]);
                g.rot(&[h[0]], u, 1);
                g.x(r[0]);
                g.op(&[r[0], r[1]], h[0]);
                g.x(r[0]);
            };
            shift_u_en2(this);
            this.op(&[r[0], d_mod[1]], d);
            this.op(&[r[0], r[1], d_mod[0]], d);
            this.x(r[0]);
            this.op(&[r[0], r[1], d_mod[2]], d);
            this.op(&[r[0], r[1], r[2], d_mod[1]], d);
            this.x(r[0]);
            this.naf_b12_625(r, u, &d_mod, h[0], d_rot);
            this.op(&[r[0], d_mod[1]], d);
            this.x(r[1]);
            this.x(d_mod[0]);
            this.op(&[r[0], r[1], d_mod[0]], d);
            this.x(d_mod[0]);
            this.x(r[1]);
            this.x(r[0]);
            this.op(&[r[0], r[1], d_mod[2]], d);
            this.x(r[2]);
            this.x(d_mod[1]);
            this.op(&[r[0], r[1], r[2], d_mod[1]], d);
            this.x(d_mod[1]);
            this.x(r[2]);
            this.x(r[0]);
            this.rev(|g| g.naf_b12_625(r, u, &d_mod, h[0], d_rot));
            this.rev(shift_u_en2);
            this.x(r[m]);
        };
        for _ in 0..2 { b12(self); self.raw(r[m], d, sg); }
        let en_b = u[m];
        let set_en_b = |g: &mut C| {
            g.x(r[m]);
            g.cx(r[m], en_b);
            g.x(r[0]);
            g.x(r[1]);
            g.op(&[r[m], r[0], r[1]], en_b);
            g.x(r[1]);
            g.x(r[0]);
            g.x(r[m]);
            g.zero(&r[1..n], en_b);
            g.x(r[0]);
            g.xs(&r[2..n]);
            g.op(&cat(&[r[0], r[1]], &r[2..n]), en_b);
            g.xs(&r[2..n]);
            g.x(r[0]);
        };
        let low = |g: &mut C| {
            let rr = &r[..m];
            let uu = &u[..m];
            let dm = cat1(&loan[..m - 1], r[m - 1]);
            let dp = &loan[m..2 * m];
            let f = h[0];
            let prep = |a: &mut C| {
                a.x(r[m]); a.cx(r[0], r[m]);
                a.rot(&[r[m]], rr, -1);
                a.norm_625(rr, uu, f, dp);
            };
            prep(g);
            g.x(rr[m - 1]);
            let tap = |t: &mut C, post: bool| {
                t.pick(&rr[..m - 1], &dm[1..], d, dp, |_| false);
                if post { t.x(f); }
                t.next_625(rr, f, dp);
                if post { t.cx(f, d); }
                t.pick_ctrl(f, rr, &dm, d, dp);
                t.next_625(rr, f, dp);
                if post { t.x(f); }
            };
            for _ in 0..2 { tap(g, false); g.raw(en_b, d, sg); }
            g.naf_b3_625(rr, uu, &dm, f, dp);
            for _ in 0..2 { tap(g, true); g.raw(en_b, d, sg); }
            g.rev(|a| a.naf_b3_625(rr, uu, &dm, f, dp));
            g.x(rr[m - 1]);
            g.rev(prep);
        };
        set_en_b(self);
        low(self);
        set_en_b(self);
        self.xs(r);
        self.add(&[sg], r, u, None);
        self.xs(r);
        for &z in u { self.cx(sg, z); }
        self.cx(u[m], sg);
        self.x(u[m]);
        self.lt(&[u[m]], &u[..m], &r[1..], sg);
        self.x(u[m]);
    }

    fn inv_prelude_set_625(&mut self, r: &S, u: &S, h: &S, loan: &S) {
        let n = r.len();
        assert_eq!(h.len(), 2);
        self.pmod_1clean(r, u, h[0], loan);
        let high = u[n - 1];
        self.cx(high, h[1]);
        self.x(high);
        self.lt(&[high], &u[..n - 1], &r[1..], h[1]);
        self.x(high);
        self.xs(r);
        self.add(&[h[1]], r, u, None);
        self.xs(r);
        for &z in u { self.cx(h[1], z); }
    }

    fn inv_body_625(&mut self, r: &S, u: &S, h: &S, loan: &S) {
        let n = r.len();
        assert!(n == 128 && h.len() == 2);
        let l = r.to_vec();
        let b = cat1(u, h[0]);
        self.x(h[0]);
        let cfg = relay::Relay2n2Cfg {
            n,
            l: l.clone(),
            r: b.clone(),
            loan: loan.to_vec(),
            fire: h[1],
            sign: None,
            back: false,
            all_gcd: false,
            no_prelude: true,
        };
        relay::emit_2n2_stream(&cfg, |kind, a, b, t| {
            self.g.push(match kind {
                0 => [6, t, N, N],
                1 => [8, b, t, N],
                2 => [13, a, b, t],
                _ => unreachable!(),
            })
        })
        .unwrap();
        self.x(l[0]);
        let rev_b: V = b[1..].iter().rev().copied().collect();
        let mut u_src: V = l[1..].iter().rev().copied().collect();
        u_src.push(l[0]);
        self.permute(
            &cat1(&cat(&rev_b, &u_src), b[0]),
            &cat1(&cat(r, u), h[0]),
        );
        self.signrec_625(r, u, h, loan);
    }

    // =========================================================================
    // Q = 624 (n = 128, C = n + 1 = 129, h = [h0] ONLY, max_q <= 623) exact primitives
    // =========================================================================

    // Zero-clean-wire asymmetric add: b += all(c) * a (mod 2^|b|), using dirty d[..|b|-|a|].
    fn asymmetric_dirty(&mut self, c: &S, a: &S, b: &S, d: &S) {
        if b.len() <= a.len() {
            self.add(c, &a[..b.len()], b, None);
            return;
        }
        let w = b.len() - a.len();
        assert!(d.len() >= w, "asymmetric_dirty d short: {} < {}", d.len(), w);
        let dd = &d[..w];
        let hi = &b[a.len()..];
        let a_ext = cat(a, dd);
        self.add(c, &a_ext, b, None);
        self.rev(|g| g.add(c, dd, hi, None));
    }

    fn fold_dirty(&mut self, k: &S, y: &S, d: &S) {
        for i in [0, 4, 6, 10, 32] {
            let part = |g: &mut C| g.asymmetric_dirty(&[], k, &y[i..], d);
            if i == 6 {
                self.rev(part);
            } else {
                part(self);
            }
        }
    }

    // Multiply by C = 2^32 + 977 modulo the word width. Each
    // source lies below its destination. Use decreasing destinations
    // and cancel the borrowed high extension of each short add.
    fn scale_c_624(&mut self, x:&S, loan:&S) {
        assert_eq!(x.len(),127);
        let dst=x;
        let b=self;
        let pad=loan;
        let d=pad[0];
        let add=|b:&mut C,a:&S,x:&S,_:Option<i32>| {
            if !x.is_empty() {b.add(&[],a,x,None);}
        };
        let sub=|b:&mut C,a:&S,x:&S,h| b.rev(|b|add(b,a,x,h));
        // Use the same descending word plan as the divider. For
        // the local 977 spill, the pad difference gives the carry.
        let mut stop=127usize;
        for width in [2usize,2,3,2,32,14,14,18,18,22] {
            let start=stop-width;
            let a=&dst[start..];
            if a.len()>32 {
                let hi=&a[32..];
                let w=hi.len().min(width);
                let ext=&pad[..hi.len()-w];
                add(b,&[&a[..w],ext].concat(),hi,None);
                sub(b,ext,&hi[w..],None);
            }
            let low=&a[..a.len().min(width+10)];
            let high=&a[low.len()..];
            let mul=|b:&mut C,x:&[i32]| {
                let mut pieces=vec![(4,2,4,0)];
                for i in (6..width+4).step_by(4) {pieces.push((i,(width+4-i).min(4),4,6));}
                pieces.push((width+4,2,0,6));
                for i in (10..width+10).step_by(10){pieces.push((i,(width+10-i).min(10),10,0));}
                pieces.sort_unstable();
                for (i,w,plus,minus) in pieces.into_iter().rev() {
                    if i>=x.len(){continue;}
                    let w=w.min(x.len()-i);
                    let ext=&pad[1..1+x.len()-i-w];
                    let piece=|b:&mut C,h:usize| {
                        if h==0 {add(b,ext,&x[i+w..],None);}
                        else {add(b,&[&x[i-h..i-h+w],ext].concat(),&x[i..],None);}
                    };
                    piece(b,plus);
                    b.rev(|b|piece(b,minus));
                }
            };
            if !high.is_empty() {
                let tmp=[low,&[d]].concat();
                for &q in high {b.cx(d,q);}
                sub(b,&pad[..high.len()],high,None);
                mul(b,&tmp);
                add(b,&pad[..high.len()],high,None);
                b.rev(|b|mul(b,&tmp));
                for &q in high {b.cx(d,q);}
            }
            mul(b,low);
            stop=start;
        }
        assert_eq!(stop,0);
    }

    // For canonical y and t=ctz(r), form y*2^t as a 384-bit word.
    // Fold the high limb and increment it on the one extra reduction.
    // Its final value q is below 2^t. Since output = C*q mod 2^t,
    // inverse multiplication on the low word recovers q exactly.
    fn prescale_624(&mut self,r:&S,y:&S,k:&S,ov:i32,pass:&S) {
        let dd=cat(r,pass);
        let big=cat(&dd,k);
        let ext=cat1(y,ov);
        self.shift(r,&cat(y,k),ov,1);
        self.fold_dirty(k,&ext,&dd);
        self.plus_c(&[],&ext,&big);
        self.x(ov);
        self.rev(|g| g.plus_c(&[ov],y,&big));
        self.x(ov);
        self.inc(&[ov],k,&dd);
        // y + P*q = 0 mod 2^t. Recover the extra reduction bit as
        // the carry of y + P*q at bit 256 by reversing the fold on
        // the adjusted quotient, then adding it back on y alone.
        self.rev(|g| g.fold_dirty(k,&ext,&dd));
        self.fold_dirty(k,y,&dd);
        let low=&y[..127];
        self.rev(|g| g.scale_c_624(low,r));
        self.xs(&r[..127]);
        self.prefix(&r[..127],&y[127..],|g,j,h| g.raw(h,low[j],k[j]));
        self.xs(&r[..127]);
        self.scale_c_624(low,r);
    }

    fn mul1_624(&mut self, r: &S, y: &S, k: &S, h0: i32, pass: &S) {
        assert_eq!(r.len(),128);
        assert_eq!(k.len(),128);
        let ov=h0;
        self.prescale_624(r,y,k,ov,pass);
        // Reverse reduction on a carry below r. The output flag
        // is exactly the overflow, so the digit becomes the new MSB.
        let mut carry=k.to_vec();
        let mut result=V::new();
        for &q in y {
            self.rev(|g| g.subtract_ge_624(r,&carry,q));
            result.push(carry.remove(0));
            carry.push(q);
        }
        result.extend(&carry);
        self.permute(&result,&cat(y,k));
        // ov = h0 is clean |0> here -> use directly as shift flag!
        self.shift(r, &cat(y, k), ov, -1);
        let ext = cat1(y, ov);
        let dd = cat(r, pass);
        let big = cat(&cat(r, k), pass);
        self.fold_dirty(k, &ext, &dd);
        self.plus_c(&[], &ext, &big);
        self.x(ov);
        self.rev(|g| g.plus_c(&[ov], y, &big));
        self.x(ov);
        self.inc(&[ov], k, &dd);
        self.rev(|g| g.fold_dirty(k, &ext, &dd));
        self.fold_dirty(k, y, &dd);
    }

    // Fast O(n) dirty-flag controlled shift (0 clean wires; uses prefix ladder + 2-reflection rot).
    fn shift_dirty_fast(&mut self, control: &S, b: &S, d: i32, dir: i64) {
        let m = control.len();
        let nb = b.len();
        assert!(m >= 2 && nb >= 2);
        let pre = &control[..m - 1];
        let mut mask = [false; 630];
        mask[d as usize] = true;
        for &q in pre.iter().chain(b.iter()) {
            mask[q as usize] = true;
        }
        let d_pre: V = (0..self.width as i32)
            .rev()
            .filter(|&q| !mask[q as usize])
            .take(pre.len().saturating_sub(1))
            .collect();
        let mut max_j = 0usize;
        while max_j + 1 < 8 && (1usize << (max_j + 1)) < m {
            max_j += 1;
        }
        // The reflections read d but leave the whole prefix alone.
        // Hold a dirty chain between reads. Changing the root toggles
        // each node exactly on a zero prefix of the corresponding length.
        if m==128 && nb==128 && (617..=624).contains(&self.width) {
            let w:V=(0..self.width as i32).rev().filter(|&q|!mask[q as usize]).take(m).collect();
            let build=|g:&mut C| {
                for i in 1..m {g.raw(w[i-1],pre[i-1],w[i]);}
            };
            self.xs(pre);
            build(self);
            // For initial d=1, the complemented rotation address
            // gives S-t instead of t. Reflect about -S on entry
            // and zero on exit to restore exactly the same rotation.
            let reflect=|g:&mut C,p:usize| {
                for i in 0..nb {
                    let j=(p+nb-i)%nb;
                    if i<j {g.swap(&[d],b[i],b[j]);}
                }
            };
            reflect(self,(-dir*127).rem_euclid(128) as usize);
            for j in 0..=max_j+1 {
                let mask=((1usize<<j)^((1usize<<j)>>1))&127;
                let read=|g:&mut C| {
                    for i in 1usize..128 {
                        if ((i^(i-1))&mask).count_ones()&1!=0 {g.cx(w[i],d);}
                    }
                };
                read(self);
                self.rev(build);
                self.x(w[0]);
                build(self);
                read(self);
                if j<=max_j {self.rot(&[d],b,dir*(1<<j));}
            }
            reflect(self,0);
            self.rev(build);
            self.xs(pre);
            return;
        }
        for j in 0..=max_j {
            let step = 1usize << j;
            let max_i = ((m - 1) / step) * step;
            let s_neg = (-(dir * (step as i64))).rem_euclid(nb as i64) as usize;
            if s_neg == 0 || max_i == 0 {
                continue;
            }
            let toggle_bit_j = |g: &mut C| {
                g.xs(&pre[..max_i]);
                g.prefix(&pre[..max_i], &d_pre, |g, idx, hv| {
                    if (idx + 1) % step == 0 {
                        g.cx(hv, d);
                    }
                });
                g.xs(&pre[..max_i]);
            };
            let refl1 = |g: &mut C| {
                for i in 0..nb {
                    let k = (s_neg + nb - i) % nb;
                    if i < k {
                        g.swap(&[d], b[i], b[k]);
                    }
                }
            };
            let refl2 = |g: &mut C| {
                for i in 1..nb {
                    if i < nb - i {
                        g.swap(&[d], b[i], b[nb - i]);
                    }
                }
            };
            refl1(self);
            toggle_bit_j(self);
            refl1(self);
            toggle_bit_j(self);
            refl2(self);
            toggle_bit_j(self);
            refl2(self);
            toggle_bit_j(self);
        }
    }

    // General multi-control 2-reflection dirty-d rotation for any ctrls disjoint from a.
    fn rot_nctrl(&mut self, ctrls: &S, a: &S, s: i64) {
        let n = a.len();
        if n <= 1 {
            return;
        }
        let s_neg = (-s).rem_euclid(n as i64) as usize;
        if s_neg == 0 {
            return;
        }
        let mut mask = [false; 630];
        for &q in ctrls {
            mask[q as usize] = true;
        }
        for &q in a {
            mask[q as usize] = true;
        }
        let d = (0..self.width as i32)
            .rev()
            .find(|&q| !mask[q as usize])
            .expect("rot_nctrl dirty wire");
        let mut v1 = Vec::new();
        for i in 0..n {
            let j = (s_neg + n - i) % n;
            if i < j {
                v1.push((a[i], a[j]));
            }
        }
        let mut v2 = Vec::new();
        for i in 1..n {
            if i < n - i {
                v2.push((a[i], a[n - i]));
            }
        }
        for v in [&v1, &v2] {
            for &(p, q) in v.iter() {
                self.cx(p, q);
            }
            for &(p, q) in v.iter() {
                self.raw(d, q, p);
            }
            self.op(ctrls, d);
            for &(p, q) in v.iter() {
                self.raw(d, q, p);
            }
            for &(p, q) in v.iter() {
                self.cx(p, q);
            }
        }
    }

    // ---- r[m] === 1 logically (physical wire r[m] NOT touched!) primitives ----

    // tgt ^= all(c) & [b < (2^m + r_lo)], where m = r_lo.len(), b.len() = m + 1.
    fn lt_rtop1(&mut self, c: &S, r_lo: &S, b: &S, tgt: i32) {
        let m = r_lo.len();
        assert_eq!(b.len(), m + 1);
        self.x(b[m]);
        self.op(&cat1(c, b[m]), tgt);
        self.x(b[m]);
        self.lt(&cat1(c, b[m]), r_lo, &b[..m], tgt);
    }

    // b += all(c) * (2^m + r_lo) mod 2^{m+1}, where m = r_lo.len(), b.len() = m + 1.
    fn add_rtop1(&mut self, c: &S, r_lo: &S, b: &S) {
        let m = r_lo.len();
        assert_eq!(b.len(), m + 1);
        self.add(c, r_lo, &b[..m], Some(b[m]));
        self.op(c, b[m]);
    }

    // b += all(c) * (2^m + r_lo) mod 2^{m+1}, and h ^= all(c) & carry_out!
    fn add_rtop1_cout(&mut self, c: &S, r_lo: &S, b: &S, h: i32) {
        let m = r_lo.len();
        assert!(m >= 2 && b.len() == m + 1);
        let k = m - 1;
        // h ^= c & (b_old[m] | c_m) = c & (b_old[m] ^ (!b_old[m] & (term1 ^ term2)))
        self.op(&cat1(c, b[m]), h);
        for i in 1..m {
            self.raw(r_lo[i], -1, b[i]);
        }
        self.x(b[m]);
        self.op(&cat(c, &[b[m], r_lo[k]]), h);
        self.x(b[m]);
        for i in (1..=m - 2).rev() {
            self.raw(r_lo[i], -1, r_lo[i + 1]);
        }
        for i in 0..m - 1 {
            self.raw(b[i], r_lo[i], r_lo[i + 1]);
        }
        self.x(b[m]);
        self.op(&cat(c, &[b[m], b[k], r_lo[k]]), h);
        self.x(b[m]);
        self.op(&cat(c, &[b[k], r_lo[k]]), b[m]);
        self.op(&cat1(c, r_lo[k]), b[k]);
        for i in (0..=m - 2).rev() {
            self.raw(b[i], r_lo[i], r_lo[i + 1]);
            self.op(&cat1(c, r_lo[i]), b[i]);
        }
        for i in 1..m - 1 {
            self.raw(r_lo[i], -1, r_lo[i + 1]);
        }
        // r_lo[k] is now restored to term1; finish b[m] ^= c & (term1 ^ 1)
        self.op(&cat1(c, r_lo[k]), b[m]);
        self.op(c, b[m]);
        for i in 1..m {
            self.raw(r_lo[i], -1, b[i]);
        }
    }

    fn divide_rtop1(&mut self, r_lo: &S, a: &S) {
        let n = r_lo.len() + 1;
        for j in (0..a.len() - n).rev() {
            let lo = &a[j..j + n];
            let h = a[j + n];
            if n>=3 { self.subtract_ge_624(r_lo,lo,h); }
            else {
                self.x(h);
                self.lt_rtop1(&[],r_lo,lo,h);
                self.rev(|g| g.add_rtop1(&[h],r_lo,lo));
            }
        }
    }

    // Fused enabled quotient digit. The dirty mask only changes
    // columns with a zero carry, preserving every carry product.
    fn pack_digit_624(&mut self,en:&S,a:&S,x:&S,f:i32,d:i32,clean:bool) {
        let n=a.len();
        let e=en[0];
        let t=x[n];
        if n==1 {
            self.op(en,f);
            self.lt_rtop1(en,a,x,f);
            self.rev(|g|g.add_rtop1(&cat1(en,f),a,x));
            return;
        }
        let k=n-1;
        self.xs(&x[..n]);
        for i in 1..n { self.cx(a[i],x[i]); }
        if clean {
            self.raw(e,t,d);
            self.cx(d,f);
            self.raw(d,a[k],f);
        } else {
            self.x(a[k]);self.op(&cat(en,&[t,a[k]]),f);self.x(a[k]);
        }
        for i in (1..k).rev() { self.cx(a[i],a[i+1]); }
        for i in 0..k { self.raw(x[i],a[i],a[i+1]); }
        if clean {
            self.op(&[d,x[k],a[k]],f);
            self.cx(f,t);self.raw(e,t,d);self.cx(f,t);
            self.op(&[d,x[k],a[k]],t);
        } else {
            self.op(&cat(en,&[t,x[k],a[k]]),f);
            self.op(&cat(en,&[f,x[k],a[k]]),t);
            for i in 0..n { self.raw(d,a[i],x[i]);self.cx(d,x[i]); }
            self.op(&cat1(en,f),d);
        }
        self.raw(d,a[k],x[k]);
        for i in (0..k).rev() {
            self.raw(x[i],a[i],a[i+1]);
            self.raw(d,a[i],x[i]);
        }
        for i in 1..k { self.cx(a[i],a[i+1]); }
        if clean {
            self.raw(d,a[k],t);self.cx(d,t);
            self.op(&cat1(en,f),d);
        } else {
            self.op(&cat1(en,f),d);
            for &q in &x[..n] { self.cx(d,q); }
            self.x(a[k]);self.op(&cat(en,&[f,a[k]]),t);self.x(a[k]);
        }
        for i in 1..n { self.cx(a[i],x[i]); }
        self.xs(&x[..n]);
    }

    // Exactly the first t = ctz(r) digits are enabled. Advance
    // the wire frame on every iteration. After the first disabled
    // step no further digit modifies the word, so only the final
    // rotation by t has to be materialized.
    fn pack_turn_624(&mut self,r:&S,a:&S,f:i32) {
        let n = a.len();
        assert!(matches!(n, 120 | 123 | 124 | 125 | 126 | 127 | 128) && r.len() == n - 1);
        let w:V=(0..self.width as i32).filter(|&q|q!=f && !a.contains(&q) && !r.contains(&q)).take(n).collect();
        let build=|g:&mut C| {
            for i in 1..n {g.raw(w[i-1],r[i-1],w[i]);}
        };
        self.xs(r);
        build(self);
        // Each change of root toggles node i by [t >= i].
        // XOR the transitions of two successive binary digits.
        for j in 0..=7 {
            let mask=((1usize<<j)^((1usize<<j)>>1))&127;
            let tap=|g:&mut C| {
                for i in 1usize..n {
                    if ((i^(i-1))&mask).count_ones()&1!=0 {g.cx(w[i],f);}
                }
            };
            tap(self);
            self.rev(build);
            self.x(w[0]);
            build(self);
            tap(self);
            if j<7 {self.rot(&[f],a,1<<j);}
        }
        self.rev(build);
        self.xs(r);
    }

    // Pack floor(2^ell*a/r) into the low ell bits. On each
    // enabled step the first j modulus bits vanish, so comparing
    // and subtracting the upper words suffices. Low bit zero of
    // the rotated word initially holds the old overflow.
    fn pack_1clean_rtop1(&mut self, r_lo:&S, a:&S, f:i32, _d:i32) {
        let digit=|g:&mut C,j:usize,en:&S| {
            let frame:V=a.iter().cycle().skip(a.len()-j).take(a.len()).copied().collect();
            let start=j.min(a.len()-2);
            g.pack_digit_624(en,&r_lo[start..],&frame[start..],frame[0],_d,false);
        };
        // On a block whose entire prefix vanishes, that prefix
        // supplies the next block's AND ladder. Both controls are
        // needed since the ladder can be arbitrary off this arm.
        let mut start=8;
        self.x(f);
        for j in 1..=start {
            self.xs(&r_lo[..j-1]);
            self.op(&r_lo[..j],f);
            self.xs(&r_lo[..j-1]);
            digit(self,j,&[f]);
        }
        self.zero(&r_lo[..start],f);
        while start<r_lo.len() {
            let end=(2*start+1).min(r_lo.len());
            self.zero(&r_lo[..start],f);
            let node=|i:usize|if i==start {r_lo[i]}else{r_lo[i-start-1]};
            let step=|g:&mut C,i:usize|g.raw(node(i-1),r_lo[i],node(i));
            for i in start..end {
                self.x(r_lo[i]);
                if i>start {step(self,i);}
                if i+1==r_lo.len() {self.x(r_lo[i]);}
                digit(self,i+1,&[f,node(i)]);
                if i+1==r_lo.len() {self.x(r_lo[i]);}
            }
            for i in (start+1..end).rev() {step(self,i);}
            self.xs(&r_lo[start..end]);
            self.zero(&r_lo[..start],f);
            start=end;
        }
        self.pack_turn_624(r_lo,a,f);
    }

    fn pack_clean_ladder_rtop1(&mut self, r_lo:&S, a:&S, e:i32, h:i32, f:i32, p:&S) {
        let step = |g:&mut C,j:usize,enable:i32| {
            let frame:V=a.iter().cycle().skip(a.len()-j).take(a.len()).copied().collect();
            let a=&frame;
            let start=j.min(a.len()-2);
            let r=&r_lo[start..];
            g.xs(r);
            let hi=&a[start..];
            g.pack_digit_624(&[enable],r,hi,a[0],h,true);
            g.xs(r);
        };
        self.xs(r_lo);
        step(self,1,r_lo[0]);
        let n=p.len()+1;
        let build=|g:&mut C,i:usize| g.raw(if i==1 {r_lo[0]}else{p[i-2]},r_lo[i],p[i-1]);
        for i in 1..n {
            build(self,i);
            step(self,i+1,p[i-1]);
        }
        self.cx(p[n-2],e);
        for i in (1..n).rev() {build(self,i);}
        for i in n..r_lo.len() {
            self.op(&cat1(&r_lo[n..=i],e),f);
            step(self,i+1,f);
            self.op(&cat1(&r_lo[n..=i],e),f);
        }
        for i in 1..n {build(self,i);}
        self.cx(p[n-2],e);
        for i in (1..n).rev() {build(self,i);}
        self.xs(r_lo);
        self.pack_turn_624(r_lo,a,f);
    }

    // Exact 0-stash shift-left-by-1 of normalized arithmetic k into [k, f] (preserving tag in k[0..9]).
    fn shift1_unstashed(&mut self, r_lo: &S, k: &S, f: i32) {
        self.rot(&[], &cat1(&k[9..], f), 1);
        for j in (0..=8).rev() {
            self.cx(k[j], k[j + 1]);
            self.xs(&r_lo[..=j]);
            self.op(&cat1(&r_lo[..=j], k[j]), k[j + 1]);
            self.cx(k[j + 1], k[j]);
            self.op(&cat1(&r_lo[..=j], k[j + 1]), k[j]);
            self.xs(&r_lo[..=j]);
        }
    }

    // Exact pick_alt taking pre = r_lo directly (never touches r[n-1]).
    fn pick_alt_pre(&mut self, pre: &S, b: &S, z: i32, d: &S, state_a: &mut bool) {
        self.cx(b[0], z);
        let m = pre.len();
        self.xs(pre);
        for i in (0..m).rev() {
            self.cx(b[i], b[i + 1]);
        }
        self.prefix_alt_tap(pre, d, state_a, |g, i, h| {
            g.raw(h, b[i + 1], z);
        });
        for i in 0..m {
            self.cx(b[i], b[i + 1]);
        }
        self.xs(pre);
    }

    // Exact 1-clean-wire double using f = r[n-1] (flipped from 1 -> 0 on entry, 0 on exit).
    fn double_rtop1_alt(&mut self, r_lo: &S, k: &S, f: i32, d: &S, st: &mut bool) {
        self.shift1_unstashed(r_lo, k, f);
        self.subtract_ge_624(r_lo, k, f);
        self.pick_alt_pre(r_lo, k, f, d, st);
    }

    // Two dirty suffix scans, with and without the root. Their XOR
    // at i is Q_i = [w[i..n] == 0]. Apply the linear first-set-bit
    // read to each scan to obtain Q_ctz(r), restoring all loans.
    fn toggle_zero_hi_unstashed(&mut self, r_lo: &S, w: &S, d0: i32, pool: &S) {
        let n = w.len();
        assert!(matches!(n, 120 | 123 | 124 | 125 | 126 | 127 | 128) && r_lo.len() == n - 1 && pool.len() >= n);
        let q = &pool[..n];
        self.xs(w);
        for root in [true, false] {
            let scan = |g: &mut C| {
                for i in (0..n-1).rev() {
                    g.raw(w[i], q[i+1], q[i]);
                }
            };
            if root { self.cx(w[n-1], q[n-1]); }
            scan(self);
            self.pick_first_624(r_lo, q, d0, |_| false);
            self.rev(scan);
            if root { self.cx(w[n-1], q[n-1]); }
        }
        self.xs(w);
    }

    fn toggle_eq_hi_unstashed(&mut self, r_lo: &S, a: &S, k: &S, d0: i32, pool: &S) {
        let n = k.len();
        for i in 0..n {
            self.cx(a[i], k[i]);
        }
        self.toggle_zero_hi_unstashed(r_lo, k, d0, pool);
        for i in 0..n {
            self.cx(a[i], k[i]);
        }
    }

    // Exact 0-extra-clean-wire mac using r[127] (starts 1, ends 1).
    // When reuse_eq == true (residue_pre, where a_arith < r_norm ALWAYS), E_sum === E_new so only 2 eq_hi calls!
    // When reuse_eq == false (residue_post, where transfer_overflow can set a_arith == r_norm), 4 eq_hi calls!
    fn mac_rtop1(&mut self, r: &S, k: &S, a: &S, c: i32, d: &S, reuse_eq: bool) {
        let n = r.len();
        assert_eq!(n, 128);
        let r_lo = &r[..n - 1];
        let f = r[n - 1];
        // Phase 1: k_sum = (k_old + c * a_arith) mod 2^128 using stash_fast + limb_no_f + low_xor_fast!
        self.stash_fast(r, k);
        self.limb_no_f(a, k, f, c);
        self.low_xor_fast(r, k, a, &[c], d);
        self.rev(|g| g.stash_fast(r, k));

        // Gather dirty d0 + 190-wire pool disjoint from r, k, a, c (238 available in Q=624!).
        let mut mask = [false; 630];
        mask[c as usize] = true;
        for &q in r.iter().chain(k).chain(a) {
            mask[q as usize] = true;
        }
        let dirty: V = (0..self.width as i32)
            .rev()
            .filter(|&q| !mask[q as usize])
            .take(191)
            .collect();
        assert_eq!(dirty.len(), 191);
        let d0 = dirty[0];
        let pool = &dirty[1..];

        // Phase 2: flip f = r[127] from 1 -> 0 (CLEAN!), compute sub, reduce, uncompute f, restore f -> 1!
        self.x(f);
        if reuse_eq {
            // Preserve the original d0 toggle even on arbitrary input.
            // The majority chain exposes equality in k. Its dirty
            // carry-in can affect the comparison only if all bits
            // agree, when the two comparison taps cancel exactly.
            let compare = |g: &mut C| {
                let seed = pool[n];
                let majority = |g: &mut C| {
                    for i in 0..n {
                        let prev = if i == 0 { seed } else { a[i-1] };
                        g.x(k[i]);
                        g.cx(a[i],k[i]);
                        g.cx(a[i],prev);
                        g.raw(prev,k[i],a[i]);
                    }
                };
                majority(g);
                g.op(&[c,d0,a[n-1]],f);
                g.xs(k);
                g.toggle_zero_hi_unstashed(r_lo,k,d0,&pool[..n]);
                g.xs(k);
                g.x(d0);
                g.op(&[c,d0,a[n-1]],f);
                g.rev(majority);
            };
            compare(self);
            self.subtract_ge_624(r_lo,k,f);
            self.rev(compare);
        } else {
            // A majority sweep leaves equality flags in k and the
            // carry of a + !k + d0 in a[n-1]. The incoming dirty bit
            // can affect the carry only at full equality. That case
            // is excluded by the high equality test on every input.
            let compare = |g: &mut C| {
                let q = &pool[..n];
                let majority = |g: &mut C| {
                    for i in 0..n {
                        let prev = if i == 0 { d0 } else { a[i-1] };
                        g.x(k[i]);
                        g.cx(a[i],k[i]);
                        g.cx(a[i],prev);
                        g.raw(prev,k[i],a[i]);
                    }
                };
                majority(g);
                // Difference of scans reads equality at the first
                // marker. Complement one tap to select inequality.
                for root in [true,false] {
                    let prepare = |g: &mut C| {
                        if root { g.cx(k[n-1],q[n-1]); }
                        for i in (0..n-1).rev() { g.raw(k[i],q[i+1],q[i]); }
                        for i in (0..n-1).rev() { g.cx(q[i],q[i+1]); }
                        for i in (0..n-1).rev() {
                            g.cx(q[i+1],q[i]);
                            g.raw(r_lo[i],q[i+1],q[i]);
                        }
                        if root { g.x(q[0]); }
                    };
                    prepare(g);
                    g.op(&[c,q[0],a[n-1]],f);
                    g.rev(prepare);
                }
                g.rev(majority);
            };
            compare(self);
            self.subtract_ge_624(r_lo, k, f);
            compare(self);
        }
        self.x(f);
    }

    // The packed remainder and accumulator have the same arithmetic
    // boundary ell=ctz(r). Exchange their low fields for this loop.
    // The addend then holds only the short normalization tag below
    // ell. The accumulator may carry arbitrary low payload.
    fn residue_loop_624(&mut self, r: &S, k: &S, a: &S, qs: &S) {
        let n = r.len();
        let f = r[n-1];
        let lo = &r[..n-1];
        let exchange = |g: &mut C| {
            g.xs(lo);
            g.prefix(lo, qs, |g, i, h| g.swap(&[h], a[i], k[i]));
            g.xs(lo);
        };
        exchange(self);
        for &c in qs.iter().rev() {
            self.x(f);
            // Rotate the payload in its own low field. Route the
            // first marked position to bit zero, then undo the route.
            self.rot(&[], &cat1(k,f), 1);
            let select = |g: &mut C| {
                for i in (1..n-1).rev() {
                    let (u,v) = (k[i],k[i+1]);
                    g.cx(u,v);
                    g.cx(v,u);
                    g.raw(r[i],v,u);
                    g.cx(u,v);
                }
            };
            select(self);
            self.x(r[0]);
            self.swap(&[r[0]], k[0], k[1]);
            self.x(r[0]);
            self.rev(select);
            self.subtract_ge_624(lo, k, f);
            self.pick_first_624(lo, k, f, |_| false);
            self.x(f);

            let d: V = qs.iter().copied().filter(|&q| q != c).take(12).collect();
            let mac = |g: &mut C| {
                g.stash_marker_624(r, a);
                // Add the tagged low word first. Its outgoing carry
                // equals the strict comparison of the addend with
                // the updated low word when the digit is set.
                g.limb_no_f(&a[..9], &k[..9], f, c);
                g.rev(|g| g.stash_marker_624(r, a));
                g.x(f);
                let sweep = |g: &mut C, compare:bool| {
                    // Only bits 0..9 can contain tag data. Start the
                    // high comparator with the strict low comparison,
                    // excluding equality above the selected boundary.
                    let seed = d[10];
                    let maj = |g: &mut C| {
                        for i in 0..9 {
                            let prev = if i==0 {seed} else {a[i-1]};
                            g.x(k[i]);
                            g.cx(a[i], k[i]);
                            g.cx(a[i], prev);
                            g.raw(prev, k[i], a[i]);
                        }
                    };
                    let low = |g: &mut C| {
                        // Conjugate a root toggle by the suffix scan.
                        // Its outgoing difference at i is AND(k[i..9]).
                        // The initial dirty baseline can be arbitrary.
                        let scan=|g:&mut C| {
                            for i in (0..9).rev() {g.raw(k[i],d[i+1],d[i]);}
                        };
                        g.pick_first_ctrl_624(&r[..9],&d[..10],a[9],|_|false,Some(a[8]));
                        g.rev(scan);
                        g.x(d[9]);
                        scan(g);
                        // Keep the last gather outstanding. The upper
                        // sweep restores every loan before rev(low).
                        for i in (0..9).rev() {g.cx(d[i],d[i+1]);}
                        for i in (0..9).rev() {
                            g.cx(d[i+1],d[i]);
                            g.raw(r[i],d[i+1],d[i]);
                        }
                        g.x(d[0]);
                        g.raw(a[8],d[0],a[9]);
                    };
                    if compare { g.xs(&k[9..]); }
                    for i in 9..n { g.cx(a[i], k[i]); }
                    g.raw(c, a[n-1], f);
                    for i in (9..n-1).rev() { g.cx(a[i], a[i+1]); }
                    maj(g);
                    low(g);
                    for i in 9..n-1 { g.raw(k[i], a[i], a[i+1]); }
                    g.op(&[c, k[n-1], a[n-1]], f);
                    if !compare { g.raw(c,a[n-1],k[n-1]); }
                    for i in (9..n-1).rev() {
                        g.raw(k[i], a[i], a[i+1]);
                        if !compare { g.raw(c,a[i],k[i]); }
                    }
                    g.rev(low);
                    g.rev(maj);
                    for i in 9..n-1 { g.cx(a[i], a[i+1]); }
                    for i in 9..n { g.cx(a[i], k[i]); }
                    if compare { g.xs(&k[9..]); }
                };
                sweep(g,false);
                g.subtract_ge_624(lo, k, f);
                sweep(g,true);
                g.x(f);
            };
            self.rev(mac);
        }
        // Each step advanced the low field by one place.
        self.x(f);
        // Inside a block with ell >= start >= 11, a[9] is
        // zero below the arithmetic and beyond the tag. The outer
        // test protects it on all other inputs.
        for start in (0..n).step_by(11) {
            if start>0 { self.zero(&r[..start],f); }
            for i in start..(start+11).min(n) {
                if i<2 || qs.len()%i==0 {continue;}
                let mut test = r[start..i].to_vec();
                if i<n-1 { test.push(r[i]); }
                let flag = if start==0 {f} else {a[9]};
                self.xs(&r[start..i]);
                self.op(&test,flag);
                if start==0 {
                    self.rot(&[f],&k[..i],-(qs.len() as i64));
                } else {
                    self.rot_2ctrl(f,flag,&k[..i],-(qs.len() as i64));
                }
                self.op(&test,flag);
                self.xs(&r[start..i]);
            }
            if start>0 { self.zero(&r[..start],f); }
        }
        self.x(f);
        self.rev(exchange);
    }

    fn residue_pre_624_outer(&mut self, r: &S, y: &S, k: &S, h0: i32) {
        let n = r.len();
        assert!(matches!(n, 120 | 123 | 124 | 125 | 126 | 127 | 128));
        let r_lo = &r[..n - 1];
        let r_top = r[n - 1];
        let data = cat1(y, h0);
        let a = &data[..n];
        let qs = &data[n..];
        self.norm(r, k, h0);
        self.divide(r, &data);
        self.x(r_top);
        self.pack_1clean_rtop1(r_lo, a, r_top, qs[0]);
        self.x(r_top);
    }

    fn residue_pre_624_mid(&mut self, r: &S, y: &S, k: &S, h0: i32) {
        let n = r.len();
        assert!(matches!(n, 120 | 123 | 124 | 125 | 126 | 127 | 128));
        let r_lo = &r[..n - 1];
        let r_top = r[n - 1];
        let data = cat1(y, h0);
        let a = &data[..n];
        let qs = &data[n..];
        self.x(r_top);
        self.rev(|g| {
            for _ in qs {
                g.rot(&[],&cat1(k,r_top),1);
                let route=|g:&mut C| {
                    for i in (1..9).rev() {
                        g.x(r_lo[i]);
                        g.swap(&[r_lo[i]],k[i],k[i+1]);
                        g.x(r_lo[i]);
                    }
                };
                route(g);
                g.x(r_lo[0]); g.swap(&[r_lo[0]],k[0],k[1]); g.x(r_lo[0]);
                g.rev(route);
                g.subtract_ge_624(r_lo,k,r_top);
                g.pick_first_624(r_lo,k,r_top, |_| false);
            }
            for i in 2..=9 {
                if qs.len()%i==0 {continue;}
                let mut test=r[..i].to_vec();
                if i<9 {test.push(r[i]);}
                g.xs(&r[..i]);
                g.op(&test,r_top);
                g.rot(&[r_top],&k[..i],-(qs.len() as i64));
                g.op(&test,r_top);
                g.xs(&r[..i]);
            }
        });
        self.x(r_top);
        self.residue_loop_624(r, k, a, qs);
    }

    fn residue_pre_624(&mut self, r: &S, y: &S, k: &S, h0: i32) {
        self.residue_pre_624_outer(r, y, k, h0);
        self.residue_pre_624_mid(r, y, k, h0);
        self.rev(|g| g.residue_pre_624_outer(r, y, k, h0));
    }

    // Exact 0-stash iter0 for Q=624: k enters with k_arith == 0 (tag in k[0..9]), c0 = r[127] holds q_masked[129].
    // Outputs k_arith = c0 * (r_norm - a_arith) (so if c0==1 && a_arith==0, k_arith = r_norm!).
    fn iter0_neg_a_arith_rtop1(&mut self, r_lo: &S, k: &S, a: &S, c0: i32, d_rem: &S, d0: i32) {
        let n = k.len();
        assert!(matches!(n, 120 | 123 | 124 | 125 | 126 | 127 | 128));
        assert!(d_rem.len() >= n + 1);
        // Step 1: k[i] ^= c0 & [i >= ell] & !a[i] -> k = tag + c0 * (2^128 - 2^ell - a_arith)
        self.xs(a);
        for i in 0..n {
            self.raw(c0, a[i], k[i]);
        }
        self.xs(r_lo);
        let pre = cat(&[c0], r_lo);
        self.prefix(&pre, &d_rem[..n - 1], |g, j, hv| {
            if j >= 1 {
                g.raw(hv, a[j - 1], k[j - 1]);
            }
        });
        self.xs(r_lo);
        self.xs(a);

        // Step 2: k += c0 * r_norm -> k = tag + c0 * ((r_norm - a_arith - 2^ell) mod 2^128)
        self.add_rtop1(&[c0], r_lo, k);

        // The tag occupies at most min(ell,9) bits. Fill the
        // zero gap [9,ell) with c0, then inject at min(ell,9).
        // For ell>9 this runs through the gap and clears it.
        self.xs(r_lo);
        self.prefix(&pre,&d_rem[..n-1],|g,j,h| {
            if j>=10 {g.cx(h,k[j-1]);}
        });
        self.xs(r_lo);

        // A single increment of the long suffix uses the carry
        // from the selected low slice. Two dirty-controlled
        // involutions cancel the arbitrary initial value of d0.
        let carry=|g:&mut C| {
            for i in 0..=9 {
                let mut test=cat1(&r_lo[..i],c0);
                if i<9 {test.push(r_lo[i]);}
                test.extend_from_slice(&k[i..9]);
                g.xs(&r_lo[..i]);
                g.op(&test,d0);
                g.xs(&r_lo[..i]);
            }
        };
        let high=&k[9..];
        self.inc(&[d0],high,d_rem);
        for &q in high {self.cx(d0,q);}
        carry(self);
        self.inc(&[d0],high,d_rem);
        carry(self);
        for &q in high {self.cx(d0,q);}

        // Lower carries are read before changing any source bit.
        for j in (0..9).rev() {
            for i in 0..=j {
                let test=cat(&cat(&[c0],&r_lo[..=i]),&k[i..j]);
                self.xs(&r_lo[..i]);
                self.op(&test,k[j]);
                self.xs(&r_lo[..i]);
            }
        }
    }

    fn transfer_overflow_624_rtop1(&mut self, r_lo: &S, k: &S, a: &S, f: i32) {
        self.subtract_ge_624(r_lo, k, f);
        self.add_rtop1(&[f], r_lo, a);
        self.x(f);
        self.lt_rtop1(&[], r_lo, a, f);
    }

    // Exact 0-clean-wire rev(norm_barrel_body) for Q=624!
    fn rev_norm_barrel_0clean(&mut self, r: &S, k: &S) {
        let n = r.len();
        assert!(matches!(n, 120 | 123 | 124 | 125 | 126 | 127 | 128));
        // s >= 9: flip r[127] 1 -> 0 iff P9 = (r[0..9] == 0^9 && k[8] == 1)
        self.xs(&r[..9]);
        self.op(&cat1(&r[..9], k[8]), r[n - 1]);
        self.xs(&r[..9]);
        self.x(r[n - 1]); // Now (r[127] & k[8]) === [s >= 9]!
        self.rot_nctrl(&[r[n - 1], k[8]], &r[..n - 1], -9);
        self.op(&[r[n - 1], k[8]], r[n - 10]); // r[118] ^= [s >= 9] (moves MSB 1 down by 9)
        for b in 0..7 {
            let step = 1usize << b;
            if step >= n - 9 {
                continue;
            }
            self.rot_nctrl(&[r[n - 1], k[8], k[b]], &r[..n - 9], -(step as i64));
            let hi_slice = &r[n - 9 - step..n - 9];
            self.xs(hi_slice);
            self.op(&cat(&[r[n - 1], k[8]], hi_slice), k[b]);
            self.xs(hi_slice);
        }
        self.x(r[n - 1]); // r[127] == 0 for s >= 9, 1 for s <= 8
        self.zero(&r[n - 9..n], k[8]); // clears k[8] iff s >= 9 (now k[0..9] == 0^9 for all s >= 9!)

        // j = 8..=1:
        for j in (1..=8).rev() {
            self.xs(&r[..j]);
            self.op(&cat1(&r[..j], k[j - 1]), r[n - 1]);
            self.xs(&r[..j]);
            self.x(r[n - 1]); // Now (r[127] & k[j-1]) === [s == j]!
            self.rot_nctrl(&[r[n - 1], k[j - 1]], &r[..n - 1], -(j as i64));
            self.op(&[r[n - 1], k[j - 1]], r[n - 1 - j]);
            self.x(r[n - 1]);
            self.xs(&r[n - j..n]);
            self.op(&cat(&[r[n - 1 - j]], &r[n - j..n]), k[j - 1]);
            self.xs(&r[n - j..n]);
        }
    }

    fn rev_norm_0clean(&mut self, r: &S, k: &S, d0: i32) {
        self.rev_norm_barrel_0clean(r, k);
        let hi: V = r.iter().copied().rev().collect();
        self.rev(|g| g.shift_dirty_fast(&hi, k, d0, 1));
        self.rev(|g| g.shift_dirty_fast(r, k, d0, 1));
    }

    fn residue_post_624(&mut self, r: &S, y: &S, k: &S, h0: i32, pass: &S, bit0: u16) {
        let begin = self.g.len();
        let n = r.len();
        assert!(matches!(n, 120 | 123 | 124 | 125 | 126 | 127 | 128));
        let r_lo = &r[..n - 1];
        let r_top = r[n - 1];
        let data = cat(&cat1(y, h0), &[r_top]); // 258 bits: [y[0..256], h0, c0=r[n-1]]
        let a = &data[..n];
        let qs = &data[n..];
        assert_eq!(qs.len(), 258 - n);
        let qs_rem = &qs[..qs.len() - 1]; // (257 - n) bits: [y[n..256], h0]
        let d_rem = qs_rem;

        // 1. norm_zero_k (k[0..128] ALL clean |0>!)
        let prev_sp = self.clean_spare;
        if prev_sp.is_none() {
            self.clean_spare = Some(k[n - 2]);
        }
        self.norm_zero_k(r, k, k[n - 1]);
        self.clean_spare = prev_sp;

        // 2. Flip r[127] 1 -> 0 to serve as c0 = data[257], then divide_rtop1 + pack_clean_ladder_rtop1
        self.x(r_top);
        self.divide_rtop1(r_lo, &data);
        self.pack_clean_ladder_rtop1(r_lo, a, k[n - 3], k[n - 2], k[n - 1], &k[9..n - 3]);

        // 3. iter0_neg_a_arith_rtop1 + toggle_k_arith_nonzero_rtop1 + transfer_overflow_624_rtop1
        self.iter0_neg_a_arith_rtop1(r_lo, k, a, r_top, d_rem, pass[0]);
        {
            let mut mask = [false; 630];
            for &q in r.iter().chain(k) {
                mask[q as usize] = true;
            }
            let pool: V = (0..self.width as i32)
                .rev()
                .filter(|&q| !mask[q as usize])
                .take(190)
                .collect();
            self.toggle_zero_hi_unstashed(r_lo, k, r_top, &pool);
            self.x(r_top); // r_top ^= [k_arith != 0]
        }
        self.transfer_overflow_624_rtop1(r_lo, k, a, r_top);
        self.x(r_top); // Restore r[127] = 1!

        // 4. 129 packed steps including the overflow case a_arith == r_norm.
        self.residue_loop_624(r, k, a, qs_rem);

        // 5. rev_norm_0clean -> repay Z(k, bit0) -> exact unitary unwind!
        self.rev_norm_0clean(r, k, pass[0]);
        let end = self.g.len();
        phases(&mut self.g, 7, k, bit0);
        self.g.extend_from_within(begin..end);
        self.g[end + k.len()..].reverse();
    }

    // ---- signrec_624 primitives (h = [h0] ONLY, u[127] === 0 on entry!) ----

    // Adds all(c) * (2 * a_hi + 1) into b[0..n], XORing carry-out into h! (a[0] === 1 implicit!)
    fn add_a0_is_1(&mut self, c: &S, a_hi: &S, b: &S, h: Option<i32>) {
        let n = a_hi.len() + 1;
        assert!(n >= 2 && b.len() == n);
        let k = n - 1;
        for i in 1..n {
            self.raw(a_hi[i - 1], -1, b[i]);
        }
        if let Some(h) = h {
            self.op(&cat1(c, a_hi[k - 1]), h);
        }
        for i in (1..=n - 2).rev() {
            self.raw(a_hi[i - 1], -1, a_hi[i]);
        }
        self.raw(b[0], -1, a_hi[0]);
        for i in 1..n - 1 {
            self.raw(b[i], a_hi[i - 1], a_hi[i]);
        }
        if let Some(h) = h {
            self.op(&cat(c, &[b[k], a_hi[k - 1]]), h);
        }
        self.op(&cat1(c, a_hi[k - 1]), b[k]);
        for i in (1..=n - 2).rev() {
            self.raw(b[i], a_hi[i - 1], a_hi[i]);
            self.op(&cat1(c, a_hi[i - 1]), b[i]);
        }
        self.raw(b[0], -1, a_hi[0]);
        self.op(c, b[0]);
        for i in 1..n - 1 {
            self.raw(a_hi[i - 1], -1, a_hi[i]);
        }
        for i in 1..n {
            self.raw(a_hi[i - 1], -1, b[i]);
        }
    }

    // h ^= all(c) & [b < (2 * a_hi + 1)] (a[0] === 1 implicit!)
    fn lt_a0_is_1(&mut self, c: &S, a_hi: &S, b: &S, h: i32) {
        let n = a_hi.len() + 1;
        assert!(n >= 2 && b.len() == n);
        let k = n - 1;
        self.xs(b);
        for i in 1..n {
            self.raw(a_hi[i - 1], -1, b[i]);
        }
        self.op(&cat1(c, a_hi[k - 1]), h);
        for i in (1..=n - 2).rev() {
            self.raw(a_hi[i - 1], -1, a_hi[i]);
        }
        self.raw(b[0], -1, a_hi[0]);
        for i in 1..n - 1 {
            self.raw(b[i], a_hi[i - 1], a_hi[i]);
        }
        self.op(&cat(c, &[b[k], a_hi[k - 1]]), h);
        for i in (1..=n - 2).rev() {
            self.raw(b[i], a_hi[i - 1], a_hi[i]);
        }
        self.raw(b[0], -1, a_hi[0]);
        for i in 1..n - 1 {
            self.raw(a_hi[i - 1], -1, a_hi[i]);
        }
        for i in 1..n {
            self.raw(a_hi[i - 1], -1, b[i]);
        }
        self.xs(b);
    }

    // dst += all(c) * (2^127 + 2 * r_mid + 1) mod 2^128
    fn add_r_odd_top1(&mut self, c: &S, r_mid: &S, dst: &S) {
        let m = dst.len() - 1;
        assert_eq!(r_mid.len(), m - 1);
        self.add_a0_is_1(c, r_mid, &dst[..m], Some(dst[m]));
        self.op(c, dst[m]);
    }

    // One sweep for comparison and subtraction with an implicit low 1.
    // The full-width branch also has an implicit top 1. Otherwise the
    // high digit is included in a. The rotation inserts a zero at x[0].
    fn reduce_odd_624(&mut self, a: &S, x: &S, f: i32) {
        let k = a.len();
        let top = x.get(k + 1).copied();
        self.xs(&x[..=k]);
        for i in 1..=k { self.cx(a[i - 1], x[i]); }
        if let Some(t) = top {
            self.cx(t, f);
            self.raw(t, a[k - 1], f);
        } else {
            self.x(f);
            self.cx(a[k - 1], f);
        }
        for i in (1..k).rev() { self.cx(a[i - 1], a[i]); }
        self.cx(x[0], a[0]);
        for i in 1..k { self.raw(x[i], a[i - 1], a[i]); }
        if let Some(t) = top {
            self.op(&[t, x[k], a[k - 1]], f);
            self.op(&[f, x[k], a[k - 1]], t);
        } else {
            self.raw(x[k], a[k - 1], f);
        }
        self.raw(f, a[k - 1], x[k]);
        for i in (1..k).rev() {
            self.raw(x[i], a[i - 1], a[i]);
            self.raw(f, a[i - 1], x[i]);
        }
        self.cx(x[0], a[0]);
        self.cx(f, x[0]);
        for i in 1..k { self.cx(a[i - 1], a[i]); }
        if let Some(t) = top {
            self.raw(f, a[k - 1], t);
            self.cx(f, t);
        }
        for i in 1..=k { self.cx(a[i - 1], x[i]); }
        self.xs(&x[..=k]);
    }

    fn double_b1_624(&mut self, r_mid: &S, u: &S, f: i32) {
        self.rot(&[], &cat1(u, f), 1);
        self.reduce_odd_624(r_mid, u, f);
        self.cx(u[0], f);
    }

    fn add_mod_b1_624(&mut self, r_mid: &S, u: &S, d_mod: &S, f: i32) {
        let m = d_mod.len() - 1;
        self.add(&[], u, d_mod, Some(f));
        self.cx(d_mod[m], f);
        self.lt_a0_is_1(&[d_mod[m]], r_mid, &d_mod[..m], f);
        self.rev(|g| g.add_r_odd_top1(&[f], r_mid, d_mod));
        self.lt(&[], u, d_mod, f);
    }

    fn naf_b1_624(&mut self, r_mid: &S, u: &S, d_mod: &S, f: i32) {
        let step_sub = |g: &mut C| g.rev(|g| g.add_mod_b1_624(r_mid, u, d_mod, f));
        let step_add = |g: &mut C| g.add_mod_b1_624(r_mid, u, d_mod, f);
        step_sub(self);
        for _ in 0..4 { self.double_b1_624(r_mid, u, f); }
        step_sub(self);
        for _ in 0..2 { self.double_b1_624(r_mid, u, f); }
        step_add(self);
        for _ in 0..4 { self.double_b1_624(r_mid, u, f); }
        step_sub(self);
        for _ in 0..22 { self.double_b1_624(r_mid, u, f); }
        step_sub(self);
        for _ in 0..224 { self.double_b1_624(r_mid, u, f); }
        step_add(self);
    }

    fn double_b2_624(&mut self, rr: &S, uu: &S, f: i32) {
        self.rot(&[], &cat1(uu, f), 1);
        self.sub_if_625(rr, uu, f);
        self.cx(uu[0], f);
    }

    fn naf_b2_624(&mut self, rr: &S, uu: &S, d_mod: &S, f: i32) {
        let step_sub = |g: &mut C| g.rev(|g| g.madd_625(rr, uu, d_mod, f));
        let step_add = |g: &mut C| g.madd_625(rr, uu, d_mod, f);
        step_sub(self);
        for _ in 0..4 { self.double_b2_624(rr, uu, f); }
        step_sub(self);
        for _ in 0..2 { self.double_b2_624(rr, uu, f); }
        step_add(self);
        for _ in 0..4 { self.double_b2_624(rr, uu, f); }
        step_sub(self);
        for _ in 0..22 { self.double_b2_624(rr, uu, f); }
        step_sub(self);
        for _ in 0..224 { self.double_b2_624(rr, uu, f); }
        step_add(self);
    }

    // Exact 0-extra-clean-wire signrec for Q=624 (h = [h0], u[127] === 0 on entry!).
    fn naf_low_624(&mut self, r_sub: &S, u_sub: &S, d_mod: &S, f: i32, d_pick: &S) {
        let step_sub = |g: &mut C| g.rev(|g| g.madd_625(r_sub, u_sub, d_mod, f));
        let step_add = |g: &mut C| g.madd_625(r_sub, u_sub, d_mod, f);
        step_sub(self);
        for _ in 0..4 { self.dbl_625(r_sub, u_sub, f, d_pick); }
        step_sub(self);
        for _ in 0..2 { self.dbl_625(r_sub, u_sub, f, d_pick); }
        step_add(self);
        for _ in 0..4 { self.dbl_625(r_sub, u_sub, f, d_pick); }
        step_sub(self);
        for _ in 0..22 { self.dbl_625(r_sub, u_sub, f, d_pick); }
        step_sub(self);
        // For the long gap, change coordinates once. The physical
        // top of r_sub belongs to d_mod throughout. Use f to materialize
        // the implicit leading one and trade it for an implicit low one.
        let m = r_sub.len();
        let rr = cat1(&r_sub[1..m-1], f);
        let z = r_sub[0];
        let unpack = |g: &mut C| {
            g.x(f);
            g.x(z);
            // If normalized r is even, both low bits are zero. Remove
            // one padding bit and undo the remaining normalization
            // at width m-1, using u[0] as the conditional zero.
            let a = &rr[..];
            let b = &u_sub[1..];
            let h = u_sub[0];
            let n = a.len();
            for bit in 0..7 {
                let step = 1usize << bit;
                let pre = &a[..n-1];
                g.xs(pre);
                g.prefix(pre, d_pick, |g, j, q| {
                    if (j + 1) % step == 0 { g.raw(z, q, h); }
                });
                g.xs(pre);
                g.rot_nctrl(&[z, h], b, -(step as i64));
                g.rot_nctrl(&[z, h], a, -(step as i64));
                g.xs(&a[n-step..]);
                g.op(&cat1(&a[n-step..], z), h);
                g.xs(&a[n-step..]);
            }
            // The right rotation puts the odd unit bit at the top.
            // Clear it on padded inputs. On unpadded inputs the top
            // remains one. Thus the top tells us how to clear z.
            g.rot(&[z], u_sub, -1);
            g.rot(&[z], a, -1);
            g.cx(z, f);
            g.x(z);
            g.cx(f, z);
        };
        unpack(self);
        for _ in 0..224 {
            self.rot(&[], &cat1(u_sub, z), 1);
            self.reduce_odd_624(&rr, u_sub, z);
            self.cx(u_sub[0], z);
        }
        self.rev(unpack);
        step_add(self);
    }

    fn signrec_624(&mut self, r: &S, u: &S, h0: i32, loan: &S) {
        self.signrec_624_impl(r, u, h0, loan, false);
    }

    fn signrec_624_marked(&mut self, r: &S, u: &S, h0: i32, loan: &S) {
        self.signrec_624_impl(r, u, h0, loan, true);
    }

    fn signrec_624_impl(&mut self, r: &S, u: &S, h0: i32, loan: &S, marked: bool) {
        let n = r.len();
        let m = n - 1;
        assert!(matches!(n, 120 | 123 | 124 | 125 | 126 | 127 | 128) && loan.len() >= 256);
        let d = loan[254];
        let sg = h0;

        // Branch 0: 4 | r (!r[0] && !r[1])
        if marked { self.g.push([1, 0xE001, N, N]); }
        self.x(r[0]);
        self.x(r[1]);
        self.x(u[1]);
        self.op(&[r[0], r[1], u[0], u[1]], sg);
        self.x(u[1]);
        self.x(r[1]);
        self.x(r[0]);
        if marked { self.g.push([1, 0xE002, N, N]); }

        // Branch 1: save d in the orientation for full odd r.
        // For short r save it as payload in the vacated top bit.
        let f=d;
        let hi=r[m];
        let upper=|g:&mut C,ctl:&S,t:i32| {
            g.op(&cat1(ctl,u[m-1]),t);
            g.x(u[m-1]);g.lt(&cat1(ctl,u[m-1]),&u[..m-1],&r[1..m],t);g.x(u[m-1]);
        };
        let setup=|g:&mut C| {
            g.swap(&[],d,u[m]);g.swap(&[r[0],hi],d,u[m]);
            let ctrl=[r[0],hi,d];
            g.xs(&r[1..m]);
            g.add(&ctrl,&r[1..m],&u[1..m],Some(u[m]));
            g.xs(&r[1..m]);
            for &q in &u[1..] {g.cx(u[0],q);}
            g.op(&ctrl,u[0]);
            for &q in &u[1..] {g.cx(u[0],q);}
            g.op(&[r[0],hi,u[m]],d);
            g.x(u[m]);g.lt(&[r[0],hi,u[m],u[m-1]],&u[..m-1],&r[1..m],d);g.x(u[m]);
            g.x(r[0]);
            g.rot(&[r[0]],&r[1..],-1);
            // For 4t complement u above its odd unit, and
            // negate t in the upper (m - 1) bits of the odd word.
            g.x(hi);
            for &q in &u[1..m] {g.raw(r[0],hi,q);}
            for &q in &r[1..m] {g.raw(r[0],hi,q);}
            g.inc(&[r[0],hi],&r[1..m],&loan[..m-1]);
            g.x(hi);
            // Reflect short lifts below half the odd modulus.
            g.x(hi);
            g.raw(r[0],hi,d);
            g.x(hi);
            // d is now the 4t marker. Clear hi on lifts only.
            g.cx(r[0],hi);g.cx(d,hi);
            g.x(d);
            upper(g,&[r[0],d],hi);
            g.raw(r[0],d,hi);
            g.xs(&r[1..m]);
            g.add(&[r[0],d,hi],&r[1..m],&u[1..m],None);
            g.xs(&r[1..m]);
            for &q in &u[1..m] {g.cx(u[0],q);}
            g.op(&[r[0],d,hi],u[0]);
            for &q in &u[1..m] {g.cx(u[0],q);}
            g.x(u[0]);g.op(&[r[0],d,u[0]],hi);g.x(u[0]);
            g.x(d);
            // Restore an odd low unit. Lift equals upper-half on
            // valid low words. The 4t words are all at least s.
            g.x(hi);upper(g,&[hi],r[0]);g.x(hi);
            g.x(r[0]);
            g.x(hi);g.cx(hi,d);g.lt(&[hi],&r[..m],&u[..m],d);g.x(hi);
            g.xs(&r[1..]);g.op(&cat1(&r[1..],u[0]),d);g.xs(&r[1..]);
        };
        setup(self);
        // Correct the chosen orientation before undoing the encoding.
        let correction=|g:&mut C| {
            g.raw(hi,u[m],sg);
            g.x(u[m]);g.lt(&[hi,u[m],u[m-1]],&u[..m-1],&r[1..m],sg);g.x(u[m]);
            g.x(hi);g.x(u[0]);g.op(&[hi,u[0],u[m-1]],sg);g.x(u[m-1]);g.lt(&[hi,u[0],u[m-1]],&u[1..m-1],&r[2..m],sg);g.x(u[m-1]);
            g.x(u[0]);g.x(hi);
        };
        if marked { self.g.push([1, 0xE001, N, N]); }
        correction(self);
        if marked { self.g.push([1, 0xE002, N, N]); }
        let dp=&loan[..m];
        let align=|g:&mut C| {
            g.x(hi);g.swap(&[hi],r[0],f);g.x(hi);
            // f now selects a short modulus. Its high position is zero.
            g.rot(&[f],&r[1..],1);g.rot(&[f],u,1);
            g.cx(f,r[1]);g.x(f);g.cx(r[0],f);
            let a=&r[1..];
            for b in (0..7).rev() {
                let step=1<<b;
                g.zero(&a[m-step..],f);
                g.rot(&[f],a,step as i64);
                g.rot(&[f],&u[1..],step as i64);
                let pre=&a[..m-1];
                g.x(r[0]);g.xs(pre);
                g.prefix(pre,dp,|g,j,q|if (j+1)%step==0 {g.raw(r[0],q,f);});
                g.xs(pre);g.x(r[0]);
            }
            g.x(hi);
        };
        align(self);
        let dm=cat1(&loan[..m],hi);
        let rest=&loan[m..2*m];
        // XOR a predicate into a dirty target. The normalized odd
        // digit stream permutes the legal padded states.
        let tap=|g:&mut C,post:bool| {
            let a=loan[251];let b=loan[252];let c=loan[253];let w=loan[255];
            let sign=|g:&mut C| {
                g.pick_first_624(&r[..m-1],&dm[1..],w, |_|false);
                // Keep X=dm[t] gathered while h changes by the next
                // modulus digit N. The two visits in this Gray cycle
                // restore h. The intervening reads leave it alone.
                let h=loan[250];
                let gather=|g:&mut C| {
                    for i in (0..m).rev() {g.cx(dm[i],dm[i+1]);}
                    for i in (0..m).rev() {
                        g.cx(dm[i+1],dm[i]);
                        g.raw(r[i],dm[i+1],dm[i]);
                    }
                };
                gather(g);
                if post {g.x(dm[0]);}
                g.raw(h,dm[0],w);
                // Two samples of the same dirty word differ by
                // r[t+1], with a sentinel one for t >= m - 1.
                for _ in 0..2 {
                    g.pick_first_624(&r[..m-1],&u[..m],h, |_|false);
                    for i in 0..m-1 {g.cx(r[i+1],u[i]);}
                    g.x(u[m-1]);
                }
                g.raw(h,dm[0],w);
                if post {g.cx(dm[0],w);g.x(dm[0]);}
                g.rev(gather);
            };
            let cmp=|g:&mut C,x:&S,t:i32| {
                g.x(t);g.cx(x[m],t);g.lt(&[x[m]],&r[..m],&x[..m],t);
            };
            let padding=|g:&mut C| {
                let q=cat1(dp,loan[249]);
                g.xs(&u[1..m-1]);
                for root in [true,false] {
                    let chain=|g:&mut C| {
                        if root {g.x(q[0]);}
                        g.cx(q[0],q[1]);
                        for i in 1..m-1 {g.raw(q[i],u[i],q[i+1]);}
                    };
                    chain(g);
                    g.pick_first_624(&r[..m],&q,c, |_|false);
                    g.rev(chain);
                }
                g.xs(&u[1..m-1]);
            };
            // Test the normalized word, excluding s=1.
            let read=|g:&mut C| {
                if marked { g.g.push([1, 0xE001, N, N]); }
                g.x(f);g.op(&[a,b,c,w,f],sg);g.x(f);
                if marked { g.g.push([1, 0xE002, N, N]); }
            };
            // Cyclic Gray traversal of the four independent tests.
            for j in 1usize..=16 {
                read(g);
                match j.trailing_zeros() {
                    0=>cmp(g,u,a),
                    1=>cmp(g,&dm,b),
                    2=>padding(g),
                    _=>sign(g),
                }
            }
        };
        // The remaining odd moduli have one payload bit at u[0].
        let run=|g:&mut C| {
            let limb=|g:&mut C,cmp:bool| {
                let a=u;let x=&dm;let k=m;
                if cmp {g.xs(x);}
                for i in 1..=k {g.cx(a[i],x[i]);}
                g.cx(a[k],f);
                for i in (1..k).rev(){g.cx(a[i],a[i+1]);}
                g.op(&[r[0],a[0],x[0]],a[1]);
                for i in 1..k {g.raw(x[i],a[i],a[i+1]);}
                g.raw(x[k],a[k],f);
                if !cmp {g.cx(a[k],x[k]);}
                for i in (1..k).rev(){
                    g.raw(x[i],a[i],a[i+1]);
                    if !cmp {g.cx(a[i],x[i]);}
                }
                g.op(&[r[0],a[0],x[0]],a[1]);
                if !cmp {g.raw(r[0],a[0],x[0]);}
                for i in 1..k {g.cx(a[i],a[i+1]);}
                for i in 1..=k {g.cx(a[i],x[i]);}
                if cmp {g.xs(x);}
            };
            let add=|g:&mut C| {
                limb(g,false);
                g.sub_if_625(r,&dm,f);
                limb(g,true);
            };
            for (n,plus) in [(4,false),(2,false),(4,true),(22,false)] {
                if plus {add(g);}else{g.rev(add);}
                for _ in 0..n {
                    g.swap(&[r[0]],f,u[0]);
                    g.rot(&[],&cat1(&u[1..],f),1);
                    g.sub_if_625(r,u,f);
                    g.pick_first_624(&r[..m],u,f, |_|false);
                }
            }
            g.rev(add);
            // Remove padding below the odd unit for the long gap.
            let mid=cat1(&r[1..m],f);
            let z=r[0];
            let unpack=|g:&mut C| {
                g.x(f);
                g.x(z);
                let h=u[1];
                let a=&mid[1..];
                let q=r[1];
                g.x(q);
                // Only the modulus supplies the next shift predicate.
                // Rotate the payload using the complement on a borrowed
                // branch and reflect its coordinates at both endpoints.
                let d=loan[255];
                let data=&u[2..];
                let reflect=|g:&mut C,p:usize| {
                    for i in 0..data.len() {
                        let j=(p+data.len()-i)%data.len();
                        if i<j {g.swap(&[d],data[i],data[j]);}
                    }
                };
                reflect(g,127%data.len());
                for j in 0..7 {
                    let step=1<<j;
                    let pre=&a[..a.len()-1];
                    g.xs(pre);
                    g.prefix(&cat(&[z,q],pre),rest,|g,i,t|if i>=2 && (i-1)%step==0 {g.cx(t,h);});
                    g.xs(pre);
                    g.op(&[z,q,h],d);
                    g.rot(&[d],data,-(step as i64));
                    g.op(&[z,q,h],d);
                    g.rot_nctrl(&[z,q,h],a,-(step as i64));
                    g.xs(&a[a.len()-step..]);g.op(&cat(&[z,q],&a[a.len()-step..]),h);g.xs(&a[a.len()-step..]);
                }
                reflect(g,0);
                g.x(q);
                // Use the implicit second zero to restore the unit.
                g.x(q);g.rot_nctrl(&[z,q],&u[1..],-1);g.x(q);
                // r[1] is a fixed zero on that arm. Rotate its slot
                // virtually using the low bit of the unshifted word.
                g.x(q);g.rot_nctrl(&[z,q],a,-1);g.x(q);
                // Old a[0]=1, now f. For t=1 f is the implicit one.
                g.x(q);g.raw(z,q,f);g.x(q);
                // Need q=1 and f=0 for t>=2; t=1 has q=f=1.
                g.x(f);g.raw(z,f,q);g.x(f);
                g.rot(&[z],u,-1);g.rot(&[z],&mid,-1);
                g.cx(z,f);g.x(z);g.cx(f,z);
            };
            unpack(g);
            // M = 1 + 2A, with A[126] = f. Store S = X-A-1.
            // On a legal residue, S is in [-A-1,A). Double it
            // by 2S + A + 1 for S<0, and 2S - A otherwise.
            // The low result bit XOR A[0] recovers the old sign.
            // Short words leave u[127] as an unrelated payload.
            let a=&r[1..m];
            let t=u[m];
            let limb=|g:&mut C| {
                let k=a.len()-1;
                for i in 1..=k {g.cx(a[i],u[i]);}
                g.cx(f,u[m-1]);
                g.cx(f,t);
                g.op(&[f,u[m-1],a[k]],t);
                g.raw(f,u[m-1],t);
                for i in (1..k).rev(){g.cx(a[i],a[i+1]);}
                for i in 0..k {g.raw(u[i],a[i],a[i+1]);}
                g.op(&[f,u[m-1],u[k],a[k]],t);
                g.raw(u[k],a[k],u[m-1]);
                g.cx(a[k],u[k]);
                for i in (0..k).rev(){
                    g.raw(u[i],a[i],a[i+1]);g.cx(a[i],u[i]);
                }
                for i in 1..k {g.cx(a[i],a[i+1]);}
                for i in 1..=k {g.cx(a[i],u[i]);}
                g.cx(a[k],u[m-1]);
            };
            let center=|g:&mut C| {
                g.xs(a);
                g.x(f);
                g.add(&[],&cat1(a,f),&u[..m],None);
                g.x(f);
                g.cx(f,t);
                // Carry of the complemented add into bit 127.
                g.x(u[m-1]);g.lt(&[f,u[m-1]],&a,&u[..m-1],t);g.x(u[m-1]);
                g.xs(a);
            };
            center(g);
            for _ in 0..224 {
                g.rot(&[],&cat1(&u[..m],z),1);
                g.swap(&[f],t,z);
                g.cx(z,u[0]);
                g.x(z);
                for &q in u {g.cx(z,q);}
                limb(g);
                for &q in u {g.cx(z,q);}
                g.x(z);
                g.cx(u[0],z);g.cx(a[0],z);
            }
            g.rev(center);
            g.rev(unpack);

            add(g);
        };
        tap(self,false);
        run(self);
        tap(self,true);
        self.rev(run);
        self.rev(align);
        self.rev(setup);

        // Step 4: Negate u <- r - u controlled on sg (= h0, === 0 on !A-Lo -> exact I!), then uncompute sg = [2*u > r] (gated)!
        self.xs(r);
        self.add(&[sg], r, u, None);
        self.xs(r);
        for &z in u {
            self.cx(sg, z);
        }
        if marked { self.g.push([1, 0xE001, N, N]); }
        self.cx(u[m], sg);
        self.x(u[m]);
        self.lt(&[u[m]], &u[..m], &r[1..], sg);
        self.x(u[m]);
        if marked { self.g.push([1, 0xE002, N, N]); }
    }

    fn inv_prelude_set_624(&mut self, r: &S, u: &S, h0: i32, loan: &S) {
        let n = r.len();
        self.pmod_short_624(r, u, h0, loan);
        let high = u[n - 1];
        self.cx(high, h0);
        self.x(high);
        self.lt(&[high], &u[..n - 1], &r[1..], h0);
        self.x(high);
        self.xs(r);
        self.add(&[h0], r, u, None);
        self.xs(r);
        for &z in u {
            self.cx(h0, z);
        }
    }

    fn inv_body_624(&mut self, r: &S, u: &S, h0: i32, loan: &S) {
        let n = r.len();
        assert_eq!(n, 128);
        let l = r.to_vec();
        let b = cat1(u, h0);
        self.x(h0);
        let cfg = relay::Relay2n1Cfg {
            n,
            l: l.clone(),
            r: b.clone(),
            loan: loan.to_vec(),
            sign: None,
            back: false,
            all_gcd: false,
            no_prelude: true,
        };
        relay::emit_2n1_canonical(&cfg, &[], |kind, a, b, t| {
            self.g.push(match kind {
                0 => [6, t, N, N],
                1 => [8, b, t, N],
                2 => [13, a, b, t],
                _ => unreachable!(),
            })
        })
        .unwrap();
        self.x(l[0]);
        let rev_b: V = b[1..].iter().rev().copied().collect();
        let mut u_src: V = l[1..].iter().rev().copied().collect();
        u_src.push(l[0]);
        self.permute(
            &cat1(&cat(&rev_b, &u_src), b[0]),
            &cat1(&cat(r, u), h0),
        );
        self.signrec_624(r, u, h0, loan);
    }

    // u = sum_{j=1..127} (2u_j-1) 2^(j-1) + 2^127 - !u_0.
    // Complementing the destination conjugates addition to subtraction.
    // The high bit stays write-only, including the two complement taps.
    fn mask_body_624(&mut self, r: &S, dst: &S, u: &S, pass: &S) {
        let mut d=cat(pass,&u[1..]);
        self.asymmetric_dirty(&[],r,&dst[u.len()-1..],&d);
        self.x(u[0]);
        self.rev(|g|g.asymmetric_dirty(&u[..1],r,dst,&d));
        self.x(u[0]);
        for (j,&q) in u.iter().enumerate().skip(1) {
            let x=&dst[j-1..];
            d[pass.len()+j-1]=u[0];
            self.x(q);
            for &t in x {self.cx(q,t);}
            self.asymmetric_dirty(&[],r,x,&d);
            for &t in x {self.cx(q,t);}
            self.x(q);
            d[pass.len()+j-1]=q;
        }
    }

    fn inv3_pre_toggle_624(&mut self, r: &S, k: &S, h0: i32, d0: i32) {
        let n = r.len();
        let toggle_r_ge_3 = |g: &mut C| {
            g.x(h0);
            g.cx(r[1], r[0]);
            g.xs(&r[2..]);
            g.op(&cat1(&r[2..], r[0]), h0);
            g.xs(&r[2..]);
            g.cx(r[1], r[0]);
        };
        let cneg_k = |g: &mut C, c0: i32, c1: i32| {
            g.xs(r);
            g.add(&[c0, c1], r, k, None);
            g.xs(r);
            for &z in &k[1..] { g.cx(k[0], z); }
            g.raw(c0, c1, k[0]);
            for &z in &k[1..] { g.cx(k[0], z); }
        };
        let orient = |g: &mut C| {
            let high = k[n - 1];
            g.raw(h0, high, d0);
            g.x(high);
            g.lt(&[h0, high], &k[..n - 1], &r[1..], d0);
            g.x(high);
        };
        toggle_r_ge_3(self);
        cneg_k(self, h0, d0);
        orient(self);
        toggle_r_ge_3(self);
    }

    // Exact inv3_rev for Q=624 (maps (r, k=u_min(r), h0=0) -> (r, k=0^128, h0=0) and repays bit_sg2!).
    fn inv3_prelude_uncompute_624(
        &mut self,
        r: &S,
        k: &S,
        h0: i32,
        y: &S,
        d0: i32,
        bit_sg2: u16,
        omit_sg2_mutant: bool,
    ) {
        let n = r.len();
        // On a nonzero modulus the only exceptions are 1 and 2.
        // They form one affine line, with odd parity on the low pair.
        let toggle_r_ge_3 = |g: &mut C| {
            g.x(h0);
            g.cx(r[1],r[0]);
            g.xs(&r[2..]);
            g.op(&cat1(&r[2..],r[0]),h0);
            g.xs(&r[2..]);
            g.cx(r[1],r[0]);
        };
        let cneg_k = |g: &mut C, c0: i32, c1: i32| {
            g.xs(r);
            g.add(&[c0, c1], r, k, None);
            g.xs(r);
            // Conjugating one toggle by fanout broadcasts it.
            for &z in &k[1..] {g.cx(k[0],z);}
            g.raw(c0,c1,k[0]);
            for &z in &k[1..] {g.cx(k[0],z);}
        };

        // For r>=3 the two representatives are distinct. Transfer
        // D into the orientation, freeing d0. For r=1,2 leave D alone.
        let orient=|g:&mut C| {
            let high=k[n-1];
            g.raw(h0,high,d0);
            g.x(high);
            g.lt(&[h0,high],&k[..n-1],&r[1..],d0);
            g.x(high);
        };
        if !omit_sg2_mutant { self.g.push([7,d0 as u16,bit_sg2,N]); }
        toggle_r_ge_3(self);
        cneg_k(self,h0,d0);
        orient(self);
        toggle_r_ge_3(self);

        // The adjoint reaches all zeros exactly for the P residue.
        // A nonzero word marks D XOR sg. Together the phases read sg.
        self.rev(|g|g.pmod_short_624(r,k,h0,y));
        self.x(d0);
        self.zero(&cat1(k,h0),d0);
        if !omit_sg2_mutant { self.g.push([7,d0 as u16,bit_sg2,N]); }
        self.pmod_short_624(r,k,h0,y);

        // Correct the orientation, restore the dirty loan and erase.
        toggle_r_ge_3(self);
        cneg_k(self,h0,d0);
        orient(self);
        toggle_r_ge_3(self);
        self.rev(|g|g.pmod_short_624(r,k,h0,y));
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
/// With n == 129 && clean.len() == 132 (627Q compact h[3]-free Item 10), uses 2*n+6 private classical bits
/// (bit0..bit0+263: bit_q129=bit0+261=64861, bit_sg1=64862, bit_sg2=64863 for BIT0_ITEM10=64600)
/// and fits strictly inside width 627 (max_q <= 626).
pub(crate) fn emit_impl(r: &S, y: &S, clean: &S, pass: &S, bit0: u16, spare: bool) -> G {
    emit_impl_inner(r, y, clean, pass, bit0, spare, false, false, false)
}

/// Explicit 627Q entrypoint (`alt_dirty = true` + Row 627-A exact Big-4 levers; leaves all 628Q calls byte-identical).
pub(crate) fn emit_impl_627(r: &S, y: &S, clean: &S, pass: &S, bit0: u16) -> G {
    emit_impl_inner(r, y, clean, pass, bit0, false, true, false, false)
}

/// Explicit 626Q `Sym-(128, 128)` entrypoint (`n = 128`, `clean = n + 3 = 131`, `pass = 111`, `max_q <= 625`).
/// 100% exact (`0` exceptions, `ext < 2^{257}` always, `259` private classical bits `bit0..bit0+259`).
pub(crate) fn emit_impl_626(r: &S, y: &S, clean: &S, pass: &S, bit0: u16) -> G {
    emit_impl_inner(r, y, clean, pass, bit0, false, true, false, false)
}

/// Explicit 625Q `Sym-(128, 128)` entrypoint (`n = 128`, `clean = n + 2 = 130`, `pass = 111`, `max_q <= 624`).
/// 100% exact (`0` exceptions, `2n+2` Sectored Graded-Relay + `pack_1clean` + `pmod_1clean` + `signrec_625` + `residue_post_625`;
/// `259` private classical bits `bit0..bit0+259`, ZERO extra Hmr!).
pub(crate) fn emit_impl_625(r: &S, y: &S, clean: &S, pass: &S, bit0: u16) -> G {
    emit_impl_inner(r, y, clean, pass, bit0, false, true, false, false)
}

/// Explicit 624Q `Sym-(128, 128)` entrypoint (`n = 128`, `clean = n + 1 = 129`, `pass = 111`, `max_q <= 623`).
/// 100% exact (`0` exceptions, `257w` unsigned `Relay2n1` + `mul1_624` + `residue_pre_624` + `signrec_624` +
/// `mask_body_624` + `residue_post_624` + `inv3_prelude_uncompute_624`; `259` private classical bits
/// `bit0..bit0+259`, ZERO extra Hmr, ZERO lambda, exact `phase = 0`, `0` ancilla/spectator leaks!).
pub(crate) fn emit_impl_624(r: &S, y: &S, clean: &S, pass: &S, bit0: u16) -> G {
    emit_impl_624_inner(r, y, clean, pass, bit0, false, false, false)
}

#[cfg(test)]
pub(crate) fn emit_impl_624_sg1_mutant(r: &S, y: &S, clean: &S, pass: &S, bit0: u16) -> G {
    emit_impl_624_inner(r, y, clean, pass, bit0, true, false, false)
}

#[cfg(test)]
pub(crate) fn emit_impl_624_sg2_mutant(r: &S, y: &S, clean: &S, pass: &S, bit0: u16) -> G {
    emit_impl_624_inner(r, y, clean, pass, bit0, false, true, false)
}

#[cfg(test)]
pub(crate) fn emit_impl_624_bit2_mutant(r: &S, y: &S, clean: &S, pass: &S, bit0: u16) -> G {
    emit_impl_624_inner(r, y, clean, pass, bit0, false, false, true)
}

fn emit_impl_624_inner(
    r: &S,
    y: &S,
    clean: &S,
    pass: &S,
    bit0: u16,
    omit_sg1_mutant: bool,
    omit_sg2_mutant: bool,
    omit_bit2_mutant: bool,
) -> G {
    let n = r.len();
    assert_eq!(n, 128);
    assert_eq!(y.len(), 256);
    assert_eq!(clean.len(), 129);
    assert!(matches!(pass.len(), 110 | 111));
    let width = 513 + pass.len();
    let mut all = [r, y, clean, pass].concat();
    all.sort_unstable();
    assert_eq!(all, (0..width as i32).collect::<V>());
    // 259 private classical bits: bit0..bit0+259 (bit0[128], bit1[128], bit2[1], bit_sg1[1], bit_sg2[1])
    let bit1 = bit0 + 128;
    let bit2 = bit1 + 128;
    let bit_sg1 = bit2 + 1;
    let bit_sg2 = bit2 + 2;
    let last_bit = bit_sg2;
    assert!(
        last_bit < 65032
            && (last_bit < 14400 || bit0 >= 20900)
            && (last_bit < 62550 || bit0 >= 64000)
    );

    let (k, h) = clean.split_at(n);
    let h0 = h[0];
    let ext257 = cat1(y, h0);
    let hi: V = r.iter().rev().copied().collect();

    let mut b = C {
        g: Vec::with_capacity(170_000_000),
        width,
        clean_spare: None,
    };

    // 1. mul1_624 + residue_pre_624 + Hmr(k -> bit0)
    let limb=b.g.len();
    b.mul1_624(r, y, k, h0, pass);
    relay::factor_limb(&mut b.g,limb);
    let limb=b.g.len();
    b.residue_pre_624(r, y, k, h0);
    relay::factor_limb(&mut b.g,limb);
    phases(&mut b.g, 12, k, bit0);

    // 2. inv1: prelude -> Hmr(h0 -> bit_sg1) -> inv_body_624 (257w unsigned Relay2n1 + signrec_624)
    let pre_st = b.g.len();
    let limb=b.g.len();
    b.inv_prelude_set_624(r, k, h0, y);
    relay::factor_limb(&mut b.g,limb);
    let pre_len = b.g.len() - pre_st;
    b.g.push([12, h0 as u16, bit_sg1, N]);
    let body_st = b.g.len();
    let limb=b.g.len();
    b.inv_body_624(r, k, h0, y);
    relay::factor_limb(&mut b.g,limb);
    let body_len = b.g.len() - body_st;

    // 3. mask1(ext257) + Hmr(k -> bit1)
    let limb=b.g.len();
    b.pack_turn_624(&hi[..127], k, h0);
    b.mask_body_624(r, &ext257, k, pass);
    b.rev(|g| g.shift_dirty_fast(&hi, k, pass[0], 1));
    relay::factor_limb(&mut b.g,limb);
    phases(&mut b.g, 12, k, bit1);

    // 4. residue_post_624 (repays bit0) + Hmr(h0 -> bit2)
    let limb=b.g.len();
    b.residue_post_624(r, y, k, h0, pass, bit0);
    relay::factor_limb(&mut b.g,limb);
    phases(&mut b.g, 12, &[h0], bit2);

    // 5. inv2: prelude -> Z(h0, bit_sg1) -> Hmr(h0 -> bit_sg2) -> inv_body_624
    b.g.extend_from_within(pre_st..pre_st + pre_len);
    if !omit_sg1_mutant {
        b.g.push([7, h0 as u16, bit_sg1, N]);
    }
    b.g.push([12, h0 as u16, bit_sg2, N]);
    b.g.extend_from_within(body_st..body_st + body_len);

    // 6. The high bit of an extended mask is a write-only XOR
    // target. After the shift, substitute a phase for each high write
    // in the inverse mask. Its XOR is exactly the original overflow.
    phases(&mut b.g, 7, k, bit1);
    b.pack_turn_624(&hi[..127], k, h0);
    let cut = b.g.len();
    b.rev(|g| g.mask_body_624(r, &ext257, k, pass));
    let tail = b.g.split_off(cut);
    for row in tail {
        let hi = h0 as u16;
        // TTK with no carry output never reads the last target bit.
        match row {
            [8, a, t, _] if t == hi => {
                if omit_bit2_mutant { continue; }
                b.g.push([7, a, bit2, N]);
            }
            [13, a, c, t] if t == hi => {
                if omit_bit2_mutant { continue; }
                b.g.push(row);
                b.g.push([7, hi, bit2, N]);
                b.g.push(row);
            }
            _ => {
                assert!(!row[1..].contains(&hi));
                b.g.push(row);
            }
        }
    }
    b.rev(|g| g.pack_turn_624(&hi[..127], k, h0));

    // 7. inv3_rev: rev(inv_body_624) + inv3_prelude_uncompute_624 (repays bit_sg2 & restores k=0, h0=0)
    b.g.extend_from_within(body_st..body_st + body_len);
    let last = b.g.len();
    b.g[last - body_len..].reverse();
    let limb=b.g.len();
    b.inv3_prelude_uncompute_624(r, k, h0, y, pass[0], bit_sg2, omit_sg2_mutant);
    relay::factor_limb(&mut b.g,limb);

    b.g
}

#[cfg(test)]
pub(crate) fn emit_impl_625_sg_mutant(r: &S, y: &S, clean: &S, pass: &S, bit0: u16) -> G {
    emit_impl_inner(r, y, clean, pass, bit0, false, true, false, true)
}

#[cfg(test)]
pub(crate) fn emit_impl_q129_mutant(r: &S, y: &S, clean: &S, pass: &S, bit0: u16) -> G {
    emit_impl_inner(r, y, clean, pass, bit0, false, true, true, false)
}

#[cfg(test)]
pub(crate) fn emit_impl_sg_mutant(r: &S, y: &S, clean: &S, pass: &S, bit0: u16) -> G {
    emit_impl_inner(r, y, clean, pass, bit0, false, true, false, true)
}

fn emit_impl_inner(
    r: &S,
    y: &S,
    clean: &S,
    pass: &S,
    bit0: u16,
    spare: bool,
    alt_dirty: bool,
    omit_q129_phase_mutant: bool,
    omit_sg_phase_mutant: bool,
) -> G {
    assert!(!spare || r.len() == 127);
    let n = r.len();
    let compact625 = n == 128 && clean.len() == n + 2;
    let compact626 = n == 128 && clean.len() == n + 3;
    let compact627 = n == 129 && clean.len() == n + 3;
    let i2_spare627 = alt_dirty && B4_01_I2_H3_SPARE && n == 127 && !spare && clean.len() == n + 4;
    let width = if compact625 {
        625
    } else if compact626 {
        626
    } else if compact627 {
        627
    } else if n == 129 {
        assert_eq!(clean.len(), n + 4);
        628
    } else {
        assert_eq!(n, 127);
        assert_eq!(clean.len(), n + 4);
        627
    };
    assert_eq!(y.len(), 256);
    let mut all = [r, y, clean, pass].concat();
    all.sort_unstable();
    assert_eq!(all, (0..width as i32).collect::<V>());
    let extra_bits = if compact625 || compact626 { 2 } else if compact627 { 5 } else if i2_spare627 { 4 } else { 2 };
    assert!(bit0 as usize + 2 * n + extra_bits < 65533);
    let bit1 = bit0 + n as u16;
    let bit2 = bit1 + n as u16;
    let bit_q129 = bit2 + 3;
    let bit_sg1 = if compact625 || compact626 { bit2 + 1 } else if compact627 { bit2 + 4 } else { bit2 + 3 };
    let bit_sg2 = if compact625 || compact626 { bit2 + 2 } else if compact627 { bit2 + 5 } else { bit2 + 4 };
    let last_bit = bit2 + extra_bits as u16;
    assert!(last_bit < 65533 && (last_bit < 14400 || bit0 >= 20900));
    let (k, h) = clean.split_at(n);
    let fast_res = alt_dirty && B4_10_RESIDUE_OPT;
    let mut b = C {
        g: Vec::with_capacity(150_000_000),
        width,
        clean_spare: None,
    };
    b.mul1(r, y, k, h, pass);
    if compact625 {
        b.residue_pre_625(r, y, k, h, fast_res);
    } else if compact626 || compact627 {
        b.residue_pre_627(r, y, k, h, fast_res);
    } else {
        b.residue_opt(r, y, k, h, false, fast_res);
    }
    phases(&mut b.g, 12, k, bit0);
    let ext = if compact625 { V::new() } else { cat(y, &h[..3]) };
    if compact625 {
        // Exact Q = 625 n = 128, C = n + 2 = 130 path (max_q <= 624, 0 extra Hmr!):
        let ext257 = cat1(y, h[0]);
        let pre_st = b.g.len();
        b.inv_prelude_set_625(r, k, h, y);
        let pre_len = b.g.len() - pre_st;
        b.g.push([12, h[1] as u16, bit_sg1, N]);
        let body_st = b.g.len();
        b.inv_body_625(r, k, h, y);
        let body_len = b.g.len() - body_st;

        b.mask(r, &ext257, k, h[1], pass);
        phases(&mut b.g, 12, k, bit1);

        b.residue_post_625(r, y, k, h, bit0, fast_res);
        phases(&mut b.g, 12, &[h[0]], bit2);

        b.g.extend_from_within(pre_st..pre_st + pre_len);
        if !omit_sg_phase_mutant {
            b.g.push([7, h[1] as u16, bit_sg1, N]);
        }
        b.g.push([12, h[1] as u16, bit_sg2, N]);
        b.g.extend_from_within(body_st..body_st + body_len);

        phases(&mut b.g, 7, k, bit1);
        b.rev(|g| g.mask(r, y, k, h[1], pass));
        b.mask(r, &ext257, k, h[1], pass);
        phases(&mut b.g, 7, &[h[0]], bit2);
        b.rev(|g| g.mask(r, &ext257, k, h[1], pass));

        b.g.extend_from_within(body_st..body_st + body_len);
        let last = b.g.len();
        b.g[last - body_len..].reverse();
        b.rev(|g| g.pmod_1clean(r, k, h[0], y));
        b.x(h[1]);
        b.zero(&cat1(k, h[0]), h[1]);
        b.pmod_1clean(r, k, h[0], y);
        b.g.push([7, h[1] as u16, bit_sg2, N]);
        b.g.extend_from_within(pre_st..pre_st + pre_len);
        let last = b.g.len();
        b.g[last - pre_len..].reverse();
    } else if compact626 {
        // Exact Q = 626 n = 128, C = n + 3 = 131 path: ext < 2^257 ALWAYS -> h[1], h[2] stay clean |0>!
        let ext257 = cat1(y, h[0]);
        let pre_st = b.g.len();
        b.inv_prelude_set_627(r, k, h, y);
        let pre_len = b.g.len() - pre_st;
        b.g.push([12, h[2] as u16, bit_sg1, N]);
        let body_st = b.g.len();
        b.inv_body_627(r, k, h, None, y, alt_dirty && B4_11_SIGNREC_OPT);
        let body_len = b.g.len() - body_st;

        b.mask(r, &ext257, k, h[1], pass);
        phases(&mut b.g, 12, k, bit1);

        // Exact residue_post on data = [y[256], h[0], h[1]=0] (258 bits, initial top 128 bits < 2^127 <= r_norm!)
        // using clean f = h[2] and clean tmp = k[n-3..n]!
        {
            let data = cat(y, &h[..2]);
            let a = &data[..n];
            let qs = &data[n..];
            let f = h[2];
            let d = qs;
            assert!(d.len() >= n - 1);
            let w_st = b.g.len();
            b.norm(r, k, f);
            b.divide(r, &data);
            b.pack(r, a, k[n - 3], k[n - 2], k[n - 1]);
            for &c in qs.iter().rev() {
                b.double_opt(r, k, f, d, fast_res);
                b.rev(|g| {
                    g.mac_opt(
                        r,
                        k,
                        a,
                        c,
                        f,
                        &d.iter().copied().filter(|&z| z != c).collect::<V>(),
                        fast_res,
                    )
                });
            }
            b.rev(|g| g.norm(r, k, f));
            let w_end = b.g.len();
            phases(&mut b.g, 7, k, bit0);
            b.g.extend_from_within(w_st..w_end);
            let last = b.g.len();
            b.g[last - (w_end - w_st)..].reverse();
        }
        phases(&mut b.g, 12, &[h[0]], bit2);

        b.g.extend_from_within(pre_st..pre_st + pre_len);
        if !omit_sg_phase_mutant {
            b.g.push([7, h[2] as u16, bit_sg1, N]);
        }
        b.g.push([12, h[2] as u16, bit_sg2, N]);
        b.g.extend_from_within(body_st..body_st + body_len);

        phases(&mut b.g, 7, k, bit1);
        b.rev(|g| g.mask(r, y, k, h[1], pass));
        b.mask(r, &ext257, k, h[1], pass);
        phases(&mut b.g, 7, &[h[0]], bit2);
        b.rev(|g| g.mask(r, &ext257, k, h[1], pass));

        b.g.extend_from_within(body_st..body_st + body_len);
        let last = b.g.len();
        b.g[last - body_len..].reverse();
        b.rev(|g| g.pmod(r, k, h[0], h[1], y));
        b.x(h[2]);
        b.zero(&cat(k, &[h[0], h[1]]), h[2]);
        b.pmod(r, k, h[0], h[1], y);
        b.g.push([7, h[2] as u16, bit_sg2, N]);
        b.g.extend_from_within(pre_st..pre_st + pre_len);
        let last = b.g.len();
        b.g[last - pre_len..].reverse();
    } else if compact627 {
        // inv1: 1x pmod prelude -> Hmr(h[2] -> bit_sg1) -> unitary inv_body_627!
        let pre_st = b.g.len();
        b.inv_prelude_set_627(r, k, h, y);
        let pre_len = b.g.len() - pre_st;
        b.g.push([12, h[2] as u16, bit_sg1, N]);
        let body_st = b.g.len();
        b.inv_body_627(r, k, h, None, y, alt_dirty && B4_11_SIGNREC_OPT);
        let body_len = b.g.len() - body_st;

        b.mask_ext_627(r, &ext, k, pass);
        phases(&mut b.g, 12, k, bit1);
        b.residue_post_and_repay_627(r, y, k, h, bit0, bit_q129, omit_q129_phase_mutant, fast_res);
        phases(&mut b.g, 12, &h[..3], bit2);

        // inv2: 1x pmod prelude -> Z(h[2], bit_sg1) cancels inv1 phase! -> Hmr(h[2] -> bit_sg2) -> unitary inv_body_627!
        b.g.extend_from_within(pre_st..pre_st + pre_len);
        if !omit_sg_phase_mutant {
            b.g.push([7, h[2] as u16, bit_sg1, N]);
        }
        b.g.push([12, h[2] as u16, bit_sg2, N]);
        b.g.extend_from_within(body_st..body_st + body_len);

        phases(&mut b.g, 7, k, bit1);
        b.rev(|g| g.mask(r, y, k, h[0], pass));
        b.mask_ext_627(r, &ext, k, pass);
        phases(&mut b.g, 7, &h[..3], bit2);
        b.rev(|g| g.mask_ext_627(r, &ext, k, pass));

        // inv3_rev: rev(inv_body_627) -> recover h[2]=sg(r) via rev(pmod) -> Z(h[2], bit_sg2) -> rev(prelude)!
        b.g.extend_from_within(body_st..body_st + body_len);
        let last = b.g.len();
        b.g[last - body_len..].reverse();
        b.rev(|g| g.pmod(r, k, h[0], h[1], y));
        b.x(h[2]);
        b.zero(&cat(k, &[h[0], h[1]]), h[2]);
        b.pmod(r, k, h[0], h[1], y);
        b.g.push([7, h[2] as u16, bit_sg2, N]);
        b.g.extend_from_within(pre_st..pre_st + pre_len);
        let last = b.g.len();
        b.g[last - pre_len..].reverse();
    } else if i2_spare627 {
        // B4-01 (exact, +2 Hmr on free bits 64357..=64358): lease h[3] as clean spare_wire across all 3 relays!
        let pre_st = b.g.len();
        b.inv_prelude_set_627(r, k, &h[..3], y);
        let pre_len = b.g.len() - pre_st;
        b.g.push([12, h[2] as u16, bit_sg1, N]);
        let body_st = b.g.len();
        b.inv_body_627(r, k, &h[..3], Some(h[3]), y, alt_dirty && B4_11_SIGNREC_OPT);
        let body_len = b.g.len() - body_st;

        b.mask(r, &ext, k, h[3], pass);
        phases(&mut b.g, 12, k, bit1);
        let w = b.g.len();
        b.residue_opt(r, y, k, h, true, fast_res);
        let end = b.g.len();
        phases(&mut b.g, 7, k, bit0);
        b.g.extend_from_within(w..end);
        let last = b.g.len();
        b.g[last - (end - w)..].reverse();
        phases(&mut b.g, 12, &h[..3], bit2);

        b.g.extend_from_within(pre_st..pre_st + pre_len);
        if !omit_sg_phase_mutant {
            b.g.push([7, h[2] as u16, bit_sg1, N]);
        }
        b.g.push([12, h[2] as u16, bit_sg2, N]);
        b.g.extend_from_within(body_st..body_st + body_len);

        phases(&mut b.g, 7, k, bit1);
        b.rev(|g| g.mask(r, y, k, h[3], pass));
        b.mask(r, &ext, k, h[3], pass);
        phases(&mut b.g, 7, &h[..3], bit2);
        b.rev(|g| g.mask(r, &ext, k, h[3], pass));

        b.g.extend_from_within(body_st..body_st + body_len);
        let last = b.g.len();
        b.g[last - body_len..].reverse();
        b.rev(|g| g.pmod(r, k, h[0], h[1], y));
        b.x(h[2]);
        b.zero(&cat(k, &[h[0], h[1]]), h[2]);
        b.pmod(r, k, h[0], h[1], y);
        b.g.push([7, h[2] as u16, bit_sg2, N]);
        b.g.extend_from_within(pre_st..pre_st + pre_len);
        let last = b.g.len();
        b.g[last - pre_len..].reverse();
    } else {
        let st = b.g.len();
        b.inv_inner(r, k, h, y, spare, alt_dirty);
        let len = b.g.len() - st;
        b.mask(r, &ext, k, h[3], pass);
        phases(&mut b.g, 12, k, bit1);
        let w = b.g.len();
        b.residue_opt(r, y, k, h, true, fast_res);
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
    }
    b.g
}

/// Pre-factored physical-wire chunks for `mul_p0b_622` Regime A (`n_lo = 128`, `h0 := clean[128]`),
/// emitted over a virtual `0..620` bijection that strictly excludes `hi` and `d0_ctrl`.
pub(crate) struct YmaskRegAChunks {
    pub residue_pre: G,       // pure {X, CX, CCX}: (r_lo, y, k_lo, h0=0) -> (r_lo, y, W, h0=0)
    pub inv_prelude: G,       // pure {X, CX, CCX}: (r_lo, k_lo=0, h0=0) -> (r_lo, u_min, sg)
    pub relay_only: G,        // pure {X, CX, CCX}: UNCONTROLLED Relay2n1 + x(l[0]) + permute (1^-1 = 1!)
    pub signrec: G,           // pure {X, CX, CCX}: signrec_624
    pub mask1: G,             // pure {X, CX, CCX}: pack_turn + mask_body + rev(shift_dirty_fast)
    pub residue_post: G,      // diagonal U^dag * Z(k_lo, bit0) * U: gate ONLY Z via emit_phase_gated!
    pub mask1_inv_phase: G,   // {X, CX, CCX, Z(bit2)}: pack_turn + rev(mask_body w/ bit2) + rev(pack_turn)
    pub inv3_prelude: G,      // {X, CX, CCX, Z(bit_sg2)}: inv3_prelude_uncompute_624
}

fn map_rows_virt_to_phys(rows: &[Row], v2p: &[u16]) -> G {
    rows.iter()
        .map(|&[k, a, b, c]| match k {
            6 => [6, v2p[a as usize], N, N],
            7 => [7, v2p[a as usize], b, N],
            8 => [8, v2p[a as usize], v2p[b as usize], N],
            12 => [12, v2p[a as usize], b, N],
            13 => {
                let pa = v2p[a as usize];
                let pb = v2p[b as usize];
                let (c1, c2) = if pa < pb { (pa, pb) } else { (pb, pa) };
                [13, c1, c2, v2p[c as usize]]
            }
            _ => [k, a, b, c],
        })
        .collect()
}

pub(crate) fn build_ymask_reg_a_chunks_n(
    r_lo: &[u16],     // n_lo in {126, 127, 128}
    y: &[u16],        // 256
    k_lo: &[u16],     // n_lo
    h0: u16,          // 1
    pass_sub: &[u16], // 620 - 257 - 2 * n_lo (111 / 109 / 107)
    bit0: u16,
    bit2: u16,
    bit_sg2: u16,
    omit_bit2_mutant: bool,
    omit_sg2_mutant: bool,
) -> YmaskRegAChunks {
    let n_lo = r_lo.len();
    assert!(matches!(n_lo, 126 | 127 | 128));
    assert_eq!(y.len(), 256);
    assert_eq!(k_lo.len(), n_lo);
    assert_eq!(pass_sub.len(), 620 - 257 - 2 * n_lo);
    // Build virtual 0..620 bijection strictly excluding hi and d0_ctrl:
    let mut v2p: Vec<u16> = Vec::with_capacity(620);
    v2p.extend_from_slice(r_lo);      // 0..n_lo
    v2p.extend_from_slice(k_lo);      // n_lo..2*n_lo
    v2p.extend_from_slice(y);         // 2*n_lo..2*n_lo+256
    v2p.push(h0);                     // 2*n_lo+256
    v2p.extend_from_slice(pass_sub);  // 2*n_lo+257..620
    assert_eq!(v2p.len(), 620);
    {
        let mut chk = v2p.clone();
        chk.sort_unstable();
        chk.dedup();
        assert_eq!(chk.len(), 620, "build_ymask_reg_a_chunks_n duplicate wire!");
    }

    let n_i = n_lo as i32;
    let vr: V = (0..n_i).collect();
    let vk: V = (n_i..2 * n_i).collect();
    let vy: V = (2 * n_i..2 * n_i + 256).collect();
    let vh0: i32 = 2 * n_i + 256;
    let vp: V = (2 * n_i + 257..620).collect();
    let vext257 = cat1(&vy, vh0);
    let vhi: V = vr.iter().rev().copied().collect();

    fn run_c<F: FnOnce(&mut C)>(v2p: &[u16], factor: bool, f: F) -> G {
        let mut c = C { g: Vec::new(), width: 620, clean_spare: None };
        f(&mut c);
        if factor {
            relay::factor_limb(&mut c.g, 0);
        }
        map_rows_virt_to_phys(&c.g, v2p)
    }

    let residue_pre = run_c(&v2p, true, |c| {
        // Caller converts k_full -> 2^t * k_mul1 on Regime A; rotate right by t = ctz(r) -> k_mul1!
        c.shift(&vr, &vk, vh0, -1);
        c.residue_pre_624(&vr, &vy, &vk, vh0);
    });
    let inv_prelude = run_c(&v2p, true, |c| c.inv_prelude_set_624(&vr, &vk, vh0, &vy));
    let relay_only = run_c(&v2p, true, |c| {
        let l = vr.clone();
        let b = cat1(&vk, vh0);
        c.x(vh0);
        let cfg = relay::Relay2n1Cfg {
            n: n_lo,
            l: l.clone(),
            r: b.clone(),
            loan: vy.clone(),
            sign: None,
            back: false,
            all_gcd: false,
            no_prelude: true,
        };
        relay::emit_2n1_canonical(&cfg, &[], |kind, a, bc, t| {
            c.g.push(match kind {
                0 => [6, t, N, N],
                1 => [8, bc, t, N],
                2 => [13, a, bc, t],
                _ => unreachable!(),
            })
        })
        .unwrap();
        c.x(l[0]);
        let rev_b: V = b[1..].iter().rev().copied().collect();
        let mut u_src: V = l[1..].iter().rev().copied().collect();
        u_src.push(l[0]);
        c.permute(&cat1(&cat(&rev_b, &u_src), b[0]), &cat1(&cat(&vr, &vk), vh0));
    });
    let signrec = run_c(&v2p, true, |c| c.signrec_624(&vr, &vk, vh0, &vy));
    let mask1 = run_c(&v2p, true, |c| {
        c.pack_turn_624(&vhi[..n_lo - 1], &vk, vh0);
        c.mask_body_624(&vr, &vext257, &vk, &vp);
        c.rev(|g| g.shift_dirty_fast(&vhi, &vk, vp[0], 1));
    });
    let residue_post = run_c(&v2p, true, |c| c.residue_post_624(&vr, &vy, &vk, vh0, &vp, bit0));
    let mask1_inv_phase = run_c(&v2p, false, |c| {
        c.pack_turn_624(&vhi[..n_lo - 1], &vk, vh0);
        let cut = c.g.len();
        c.rev(|g| g.mask_body_624(&vr, &vext257, &vk, &vp));
        let tail = c.g.split_off(cut);
        for row in tail {
            let hi_u = vh0 as u16;
            match row {
                [8, a, t, _] if t == hi_u => {
                    if omit_bit2_mutant { continue; }
                    c.g.push([7, a, bit2, N]);
                }
                [13, a, cc, t] if t == hi_u => {
                    if omit_bit2_mutant { continue; }
                    c.g.push(row);
                    c.g.push([7, hi_u, bit2, N]);
                    c.g.push(row);
                }
                _ => {
                    assert!(!row[1..].contains(&hi_u));
                    c.g.push(row);
                }
            }
        }
        c.rev(|g| g.pack_turn_624(&vhi[..n_lo - 1], &vk, vh0));
    });
    let inv3_prelude = run_c(&v2p, true, |c| {
        c.inv3_prelude_uncompute_624(&vr, &vk, vh0, &vy, vp[0], bit_sg2, omit_sg2_mutant)
    });

    YmaskRegAChunks {
        residue_pre,
        inv_prelude,
        relay_only,
        signrec,
        mask1,
        residue_post,
        mask1_inv_phase,
        inv3_prelude,
    }
}


/// Generalized `Q = 621` `A-Lo` (`n_lo in {125, 126, 127}`) `ymask` chunk builder over a virtual `0..617`
/// bijection strictly excluding `r[n-1]`, `r[n-2]`, `d0_ctrl`, and `d1_ctrl`.
pub(crate) struct YmaskRegAChunksQ621 {
    pub respre_shift: G,
    pub respre_outer: G,
    pub respre_mid: G,
    pub inv_prelude: G,
    pub relay_only: G,
    pub signrec_marked: G,
    pub mask1: G,
    pub residue_post: G,
    pub mask1_inv_phase: G,
    pub inv3_pre_toggle: G,
    pub inv3_pmod: G,
    pub inv3_zero_d0: G,
}

pub(crate) fn build_ymask_reg_a_chunks_q621(
    r_lo: &[u16],     // n_lo in {125, 126, 127}
    y: &[u16],        // 256
    k_lo: &[u16],     // n_lo
    h0: u16,          // 1
    pass_sub: &[u16], // 617 - 257 - 2 * n_lo (110 / 108 / 106)
    bit0: u16,
    bit2: u16,
    _bit_sg2: u16,
    omit_bit2_mutant: bool,
    _omit_sg2_mutant: bool,
) -> YmaskRegAChunksQ621 {
    let n_lo = r_lo.len();
    assert!(matches!(n_lo, 120 | 123 | 124 | 125 | 126 | 127));
    assert_eq!(y.len(), 256);
    assert_eq!(k_lo.len(), n_lo);
    let vw: usize = 257 + 2 * n_lo + pass_sub.len(); assert!(matches!(vw, 616 | 617));
    assert_eq!(pass_sub.len(), vw - 257 - 2 * n_lo);
    let mut v2p: Vec<u16> = Vec::with_capacity(vw);
    v2p.extend_from_slice(r_lo);
    v2p.extend_from_slice(k_lo);
    v2p.extend_from_slice(y);
    v2p.push(h0);
    v2p.extend_from_slice(pass_sub);
    assert_eq!(v2p.len(), vw);
    {
        let mut chk = v2p.clone();
        chk.sort_unstable();
        chk.dedup();
        assert_eq!(chk.len(), vw, "build_ymask_reg_a_chunks_q621 duplicate wire!");
    }

    let n_i = n_lo as i32;
    let vr: V = (0..n_i).collect();
    let vk: V = (n_i..2 * n_i).collect();
    let vy: V = (2 * n_i..2 * n_i + 256).collect();
    let vh0: i32 = 2 * n_i + 256;
    let vp: V = (2 * n_i + 257..vw as i32).collect();
    let vext257 = cat1(&vy, vh0);
    let vhi: V = vr.iter().rev().copied().collect();

    fn run_c<F: FnOnce(&mut C)>(v2p: &[u16], vw: usize, factor: bool, f: F) -> G {
        let mut c = C { g: Vec::new(), width: vw, clean_spare: None };
        f(&mut c);
        if factor {
            relay::factor_limb(&mut c.g, 0);
        }
        map_rows_virt_to_phys(&c.g, v2p)
    }

    let respre_shift = run_c(&v2p, vw, true, |c| c.shift(&vr, &vk, vh0, -1));
    let respre_outer = run_c(&v2p, vw, true, |c| c.residue_pre_624_outer(&vr, &vy, &vk, vh0));
    let respre_mid = run_c(&v2p, vw, true, |c| c.residue_pre_624_mid(&vr, &vy, &vk, vh0));
    let inv_prelude = run_c(&v2p, vw, true, |c| c.inv_prelude_set_624(&vr, &vk, vh0, &vy));
    let relay_only = run_c(&v2p, vw, true, |c| {
        let l = vr.clone();
        let b = cat1(&vk, vh0);
        c.x(vh0);
        let cfg = relay::Relay2n1Cfg {
            n: n_lo,
            l: l.clone(),
            r: b.clone(),
            loan: vy.clone(),
            sign: None,
            back: false,
            all_gcd: false,
            no_prelude: true,
        };
        relay::emit_2n1_canonical(&cfg, &[], |kind, a, bc, t| {
            c.g.push(match kind {
                0 => [6, t, N, N],
                1 => [8, bc, t, N],
                2 => [13, a, bc, t],
                _ => unreachable!(),
            })
        })
        .unwrap();
        c.x(l[0]);
        let rev_b: V = b[1..].iter().rev().copied().collect();
        let mut u_src: V = l[1..].iter().rev().copied().collect();
        u_src.push(l[0]);
        c.permute(&cat1(&cat(&rev_b, &u_src), b[0]), &cat1(&cat(&vr, &vk), vh0));
    });
    // Run signrec_624_marked with opt=false so markers [1, 0xE001/0xE002, N, N] stay intact,
    // and optimize each unmarked/marked span independently inside factor_limb!
    let signrec_marked = {
        let mut c = C { g: Vec::new(), width: vw, clean_spare: None };
        c.signrec_624_marked(&vr, &vk, vh0, &vy);
        let mut out: G = Vec::with_capacity(c.g.len());
        let mut span: G = Vec::new();
        let flush_span = |span: &mut G, out: &mut G| {
            if span.is_empty() { return; }
            relay::factor_limb(span, 0);
            out.extend_from_slice(&map_rows_virt_to_phys(span, &v2p));
            span.clear();
        };
        for row in c.g {
            if row[0] == 1 && (row[1] == 0xE001 || row[1] == 0xE002) {
                flush_span(&mut span, &mut out);
                out.push(row);
            } else {
                span.push(row);
            }
        }
        flush_span(&mut span, &mut out);
        out
    };
    let mask1 = run_c(&v2p, vw, true, |c| {
        c.pack_turn_624(&vhi[..n_lo - 1], &vk, vh0);
        c.mask_body_624(&vr, &vext257, &vk, &vp);
        c.rev(|g| g.shift_dirty_fast(&vhi, &vk, vp[0], 1));
    });
    let residue_post = run_c(&v2p, vw, true, |c| c.residue_post_624(&vr, &vy, &vk, vh0, &vp, bit0));
    let mask1_inv_phase = run_c(&v2p, vw, false, |c| {
        c.pack_turn_624(&vhi[..n_lo - 1], &vk, vh0);
        let cut = c.g.len();
        c.rev(|g| g.mask_body_624(&vr, &vext257, &vk, &vp));
        let tail = c.g.split_off(cut);
        for row in tail {
            let hi_u = vh0 as u16;
            match row {
                [8, a, t, _] if t == hi_u => {
                    if omit_bit2_mutant { continue; }
                    c.g.push([7, a, bit2, N]);
                }
                [13, _a, _cc, t] if t == hi_u => {
                    if omit_bit2_mutant { continue; }
                    c.g.push(row);
                    c.g.push([7, hi_u, bit2, N]);
                    c.g.push(row);
                }
                _ => {
                    assert!(!row[1..].contains(&hi_u));
                    c.g.push(row);
                }
            }
        }
        c.rev(|g| g.pack_turn_624(&vhi[..n_lo - 1], &vk, vh0));
    });
    let inv3_pre_toggle = run_c(&v2p, vw, true, |c| c.inv3_pre_toggle_624(&vr, &vk, vh0, vp[0]));
    let inv3_pmod = run_c(&v2p, vw, true, |c| c.pmod_short_624(&vr, &vk, vh0, &vy));
    let inv3_zero_d0 = run_c(&v2p, vw, false, |c| {
        c.x(vp[0]);
        c.zero(&cat1(&vk, vh0), vp[0]);
    });

    YmaskRegAChunksQ621 {
        respre_shift,
        respre_outer,
        respre_mid,
        inv_prelude,
        relay_only,
        signrec_marked,
        mask1,
        residue_post,
        mask1_inv_phase,
        inv3_pre_toggle,
        inv3_pmod,
        inv3_zero_d0,
    }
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
