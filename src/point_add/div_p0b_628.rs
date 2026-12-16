//! Clean-room <= 628 Q unshifted 7-stage G-Scaled Reverse-Walk DIV core (`|r, Y> -> |r, Y*r^-1 mod P>`)
//! for `ITEM 4` (n=129, peak <= 628 Q) and `ITEM 12` (n=127, op-0 Hmr(q112 -> b=11869), peak <= 627 Q).
//!
//! Provenance: 100% clean-room derived from cleared 633L (`7d7501b9` / `0198b4b1`), cleared squad reports
//! (`P0B-SIGMA-628-t11g`, `NOMSB-WALK-6CLEAN-t11c`, `ADVERSARIAL-628-t11j`, `PRIMITIVES-UNBLOCK-t11h`,
//! `Y-COMPRESS-FEASIBILITY-t11k`), and published Barenco et al. (1995) Lemma 7.2 / TTK (2009).
//! Emits strictly `{X, CX, CCX, Hmr, Z}` (zero Swap/CZ/CCZ in raw stream).

use super::{Row, NONE};
use std::rc::Rc;

// Row 627-A Big-4 div_p0b levers (gated strictly on b.opt627 = 627-only so 628Q is byte-identical).
pub(crate) const B4_02_I4_S6B_Y01_SPARE: bool = true;    // domain-exact: r >= 4 (+1 Hmr bit 64531)
pub(crate) const B4_03_I12_S6B_Y0_SPARE: bool = true;    // domain-exact: r >= 2 (+1 Hmr bit 65029)
pub(crate) const B4_04_I4_S2_Y254_SPARE: bool = true;    // domain-exact: r >= 4 (0 Hmr)
pub(crate) const B4_05_I12_S4_Y255_SPARE: bool = true;   // domain-exact: Z_scaled < 2^255 (0 Hmr)
pub(crate) const B4_06_I12_SHORT_OV: bool = true;        // domain-exact: Z_k < 2^256 (-1 Hmr)
pub(crate) const B4_09_FUSED_CTZ_SWAP: bool = true;      // exact: all 1 <= r < 2^n (0 Hmr)
pub(crate) const B4_13_WALK_SPARE_EN_CACHE: bool = true; // exact: all spare walks (0 Hmr)
pub(crate) const B4_08_FIVE_HORNER: bool = true;         // domain-exact (valid stage-entry exact): 5-Horner BLOCK_HORNER on opt627 I4+I12 (0 Hmr)

#[cfg(test)]
static USE_FIVE_HORNER_RT: std::sync::atomic::AtomicBool =
    std::sync::atomic::AtomicBool::new(B4_08_FIVE_HORNER);

#[cfg(test)]
static HORNER_OMIT_PLUS1_MUTANT: std::sync::atomic::AtomicBool =
    std::sync::atomic::AtomicBool::new(false);

#[inline]
fn five_horner_on() -> bool {
    #[cfg(test)]
    {
        B4_08_FIVE_HORNER && USE_FIVE_HORNER_RT.load(std::sync::atomic::Ordering::Relaxed)
    }
    #[cfg(not(test))]
    {
        B4_08_FIVE_HORNER
    }
}

#[inline]
fn is_secp_c_naf(prime: &PrimeSpec) -> bool {
    prime.b_bits == 256
        && prime.c_naf == [(0, false), (4, false), (6, true), (10, false), (32, false)]
}

// =========================================================================
// 1. LITERAL GATE BUILDER (STRICTLY {X, CX, CCX, Hmr, Z})
// =========================================================================

pub struct Builder {
    spare: bool,
    opt627: bool,
    pub rows: Vec<Row>,
    pub max_q: u16,
}

impl Builder {
    pub fn new() -> Self {
        Self { spare: false, opt627: false, rows: Vec::new(), max_q: 0 }
    }
    pub fn with_capacity(cap: usize) -> Self {
        Self { spare: false, opt627: false, rows: Vec::with_capacity(cap), max_q: 0 }
    }
    #[inline] fn touch(&mut self, q: u16) { if q >= self.max_q { self.max_q = q + 1; } }
    #[inline] pub fn x(&mut self, q: u16) { self.touch(q); self.rows.push([6, q, NONE, NONE]); }
    #[inline] pub fn xs(&mut self, qs: &[u16]) { for &q in qs { self.x(q); } }
    #[inline] pub fn z_cond(&mut self, q: u16, cc: u16) { self.touch(q); self.rows.push([7, q, cc, NONE]); }
    #[inline] pub fn cx(&mut self, c: u16, t: u16) {
        debug_assert_ne!(c, t, "CX alias on q{}", c);
        self.touch(c); self.touch(t);
        self.rows.push([8, c, t, NONE]);
    }
    #[inline] pub fn hmr(&mut self, q: u16, ct: u16) { self.touch(q); self.rows.push([12, q, ct, NONE]); }
    #[inline] pub fn ccx(&mut self, c1: u16, c2: u16, t: u16) {
        debug_assert!(c1 != c2 && c1 != t && c2 != t, "CCX alias ({},{},{})", c1, c2, t);
        self.touch(c1); self.touch(c2); self.touch(t);
        let (a, b) = if c1 < c2 { (c1, c2) } else { (c2, c1) };
        self.rows.push([13, a, b, t]);
    }
    #[inline] pub fn swap(&mut self, a: u16, b: u16) {
        if a == b { return; }
        self.cx(a, b); self.cx(b, a); self.cx(a, b);
    }
    #[inline] pub fn cswap(&mut self, ctrl: u16, a: u16, b: u16) {
        if a == b { return; }
        self.cx(a, b); self.ccx(ctrl, b, a); self.cx(a, b);
    }
    /// Reverse a pure `{X, CX, CCX}` unitary block appended by `f`.
    pub fn reverse<F: FnOnce(&mut Self)>(&mut self, f: F) {
        let p = self.rows.len();
        f(self);
        debug_assert!(self.rows[p..].iter().all(|r| matches!(r[0], 6 | 8 | 13)), "reverse on non-unitary op");
        self.rows[p..].reverse();
    }

    /// Barenco et al. (1995) Lemma 7.2 dirty-ancilla MCX (`ctrls` -> `tgt`, needs `ctrls.len().saturating_sub(2)` disjoint dirty wires).
    pub fn mcx_dirty(&mut self, ctrls: &[u16], tgt: u16, pool: &[u16]) {
        if self.spare && ctrls.len()==3 {
            self.ccx(ctrls[0],ctrls[1],627);
            self.ccx(627,ctrls[2],tgt);
            self.ccx(ctrls[0],ctrls[1],627);
            return;
        }
        match ctrls.len() {
            0 => self.x(tgt),
            1 => self.cx(ctrls[0], tgt),
            2 => self.ccx(ctrls[0], ctrls[1], tgt),
            k => {
                let need = k - 2;
                let mut b: Vec<u16> = Vec::with_capacity(need);
                for &q in pool {
                    if q != tgt && !ctrls.contains(&q) {
                        b.push(q);
                        if b.len() == need { break; }
                    }
                }
                assert!(b.len() == need, "mcx_dirty borrow short: need={} have={} k={}", need, b.len(), k);
                for s in 0..2 {
                    if s == 0 { self.ccx(ctrls[0], ctrls[1], b[0]); }
                    for i in 1..k - 2 { self.ccx(ctrls[i + 1], b[i - 1], b[i]); }
                    self.ccx(ctrls[k - 1], b[k - 3], tgt);
                    for i in (1..=k - 3).rev() { self.ccx(ctrls[i + 1], b[i - 1], b[i]); }
                    if s == 0 { self.ccx(ctrls[0], ctrls[1], b[0]); }
                }
            }
        }
    }

    fn prefix_zero_624(&mut self, c:&[u16], low:&[u16], out:u16, root:u16) {
        let wires=[&[root][..],c,low].concat();
        let n=wires.len()-1;
        if n<3 { self.zero_test(c,low,out,&[]);return; }
        let (ops,(x,y))=super::walkscan_vm::kg_schedule(n);
        self.xs(low);
        let prepare=|b:&mut Builder| {
            for &(i,j,k) in ops.iter() {
                b.ccx(wires[j],wires[k],wires[i]);
                if i!=0 {b.x(wires[i]);}
            }
        };
        prepare(self);
        self.ccx(wires[x],wires[y],out);
        self.reverse(prepare);
        self.xs(low);
    }

    /// Controlled-Z phase on `(c, q)` conditioned on classical bit `cc`, strictly inside `{CCX, Z}` using 1 dirty wire `d`.
    /// Applies (-1)^{cc & c & q} with 0 dirty corruption and 0 extra phase.
    #[inline]
    pub fn cz_via_dirty(&mut self, c: u16, q: u16, cc: u16, d: u16) {
        if self.opt627 {
            debug_assert_ne!(c, q, "CZ alias on q{}", c);
            self.touch(c);
            self.touch(q);
            let (a, b) = if c < q { (c, q) } else { (q, c) };
            self.rows.push([9, a, b, cc]);
            return;
        }
        self.z_cond(d, cc);
        self.ccx(c, q, d);
        self.z_cond(d, cc);
        self.ccx(c, q, d);
    }

    /// Zero-test: `tgt ^= all(ctrls) & [word == 0]`.
    pub fn zero_test(&mut self, ctrls: &[u16], word: &[u16], tgt: u16, pool: &[u16]) {
        self.xs(word);
        let mut all = Vec::with_capacity(ctrls.len() + word.len());
        all.extend_from_slice(ctrls);
        all.extend_from_slice(word);
        self.mcx_dirty(&all, tgt, pool);
        self.xs(word);
    }

    // ---- 0-clean TTK Arithmetic Primitives ----

    /// `b <- (b + a) mod 2^n`, optional `cout ^= [b + a >= 2^n]` (0 clean, 2n CCX).
    pub fn ttk_add(&mut self, a: &[u16], b: &[u16], cout: Option<u16>) {
        let n = a.len();
        assert_eq!(n, b.len());
        if n == 0 { return; }
        if n == 1 {
            if let Some(co) = cout { self.ccx(a[0], b[0], co); }
            self.cx(a[0], b[0]);
            return;
        }
        for i in 1..n { self.cx(a[i], b[i]); }
        if let Some(co) = cout { self.cx(a[n - 1], co); }
        for i in (1..=n - 2).rev() { self.cx(a[i], a[i + 1]); }
        for i in 0..n - 1 { self.ccx(b[i], a[i], a[i + 1]); }
        if let Some(co) = cout { self.ccx(b[n - 1], a[n - 1], co); }
        self.cx(a[n - 1], b[n - 1]);
        for i in (0..=n - 2).rev() {
            self.ccx(b[i], a[i], a[i + 1]);
            self.cx(a[i], b[i]);
        }
        for i in 1..n - 1 { self.cx(a[i], a[i + 1]); }
        for i in 1..n { self.cx(a[i], b[i]); }
    }

    /// `b <- (b - a) mod 2^n`, optional `bout ^= [b_old < a]` (0 clean, 2n CCX).
    pub fn ttk_sub(&mut self, a: &[u16], b: &[u16], bout: Option<u16>) {
        self.xs(b);
        self.ttk_add(a, b, bout);
        self.xs(b);
    }

    /// `if all(ctrls): b <- (b + a) mod 2^n, cout ^= [b + a >= 2^n]` (0 clean; 3n CCX for 1 ctrl, 5n CCX for 2 ctrls via alternating-d!).
    pub fn ttk_ctrl_add(&mut self, ctrls: &[u16], a: &[u16], b: &[u16], cout: Option<u16>, pool: &[u16]) {
        // Cache a shared predicate for the entire operation. Prevent nested reuse.
        if self.spare && ctrls.len() >= 2 {
            self.spare=false;
            self.mcx_dirty(ctrls,627,pool);
            self.ttk_ctrl_add(&[627], a, b, cout, pool);
            self.mcx_dirty(ctrls,627,pool);
            self.spare=true;
            return;
        }
        if ctrls.is_empty() { return self.ttk_add(a, b, cout); }
        let n = a.len();
        assert_eq!(n, b.len());
        if n == 0 { return; }
        let mut c1 = Vec::with_capacity(ctrls.len() + 1);
        let mut c2 = Vec::with_capacity(ctrls.len() + 2);
        if n == 1 {
            if let Some(co) = cout {
                c2.clear(); c2.extend_from_slice(ctrls); c2.push(a[0]); c2.push(b[0]);
                self.mcx_dirty(&c2, co, pool);
            }
            c1.clear(); c1.extend_from_slice(ctrls); c1.push(a[0]);
            self.mcx_dirty(&c1, b[0], pool);
            return;
        }
        // When ctrls.len() >= 2 and a disjoint dirty wire `d` exists in `pool`, alternate `d` between
        // `d_0` and `d_0 ^ all(ctrls)` across bits (`3n` CCX instead of `4n` CCX for 2 ctrls, `2x` savings on mcx for k>=3!).
        let alt_d: Option<(u16, Vec<u16>)> = if ctrls.len() >= 2 {
            pool.iter()
                .copied()
                .find(|&q| Some(q) != cout && !ctrls.contains(&q) && !a.contains(&q) && !b.contains(&q))
                .map(|d| {
                    let sp: Vec<u16> = pool.iter().copied().filter(|&q| q != d).collect();
                    (d, sp)
                })
        } else {
            None
        };
        assert!(
            !a[1..].iter().any(|q| ctrls.contains(q)),
            "ttk_ctrl_add: ctrls aliases modified a[1..]"
        );
        // Use one dirty echo per word instead of one toggle per bit.
        // The pre-mask d & !a[i] leaves b[i] & a[i] invariant.
        if let Some((d, ref sp)) = alt_d {
            if n >= 5 && !ctrls.contains(&a[0]) {
                let k = n-1;
                for i in 1..n { self.cx(a[i], b[i]); }
                if let Some(co) = cout {
                    self.mcx_dirty(&[ctrls, &[a[k]]].concat(), co, sp);
                }
                for i in (1..k).rev() { self.cx(a[i], a[i+1]); }
                for i in 0..k { self.ccx(b[i], a[i], a[i+1]); }
                if let Some(co) = cout {
                    self.mcx_dirty(&[ctrls, &[a[k], b[k]]].concat(), co, sp);
                }
                for i in 0..n {
                    self.ccx(d, a[i], b[i]);
                    self.cx(d, b[i]);
                }
                self.mcx_dirty(ctrls, d, sp);
                self.ccx(d, a[k], b[k]);
                for i in (0..k).rev() {
                    self.ccx(b[i], a[i], a[i+1]);
                    self.ccx(d, a[i], b[i]);
                }
                self.mcx_dirty(ctrls, d, sp);
                for i in 1..k { self.cx(a[i], a[i+1]); }
                for &v in b { self.cx(d, v); }
                for i in 1..n { self.cx(a[i], b[i]); }
                return;
            }
        }
        let mut d_flipped = false;
        for i in 1..n { self.cx(a[i], b[i]); }
        if let Some(co) = cout {
            if let Some((d, ref sp)) = alt_d {
                self.ccx(d, a[n - 1], co);
                self.mcx_dirty(ctrls, d, sp);
                d_flipped = !d_flipped;
                self.ccx(d, a[n - 1], co);
            } else {
                c1.clear(); c1.extend_from_slice(ctrls); c1.push(a[n - 1]);
                self.mcx_dirty(&c1, co, pool);
            }
        }
        for i in (1..=n - 2).rev() { self.cx(a[i], a[i + 1]); }
        for i in 0..n - 1 { self.ccx(b[i], a[i], a[i + 1]); }
        if let Some(co) = cout {
            c2.clear(); c2.extend_from_slice(ctrls); c2.push(b[n - 1]); c2.push(a[n - 1]);
            if let Some((_, ref sp)) = alt_d {
                self.mcx_dirty(&c2, co, sp);
            } else {
                self.mcx_dirty(&c2, co, pool);
            }
        }
        if let Some((d, ref sp)) = alt_d {
            self.ccx(d, a[n - 1], b[n - 1]);
            self.mcx_dirty(ctrls, d, sp);
            d_flipped = !d_flipped;
            self.ccx(d, a[n - 1], b[n - 1]);
            for i in (0..=n - 2).rev() {
                self.ccx(b[i], a[i], a[i + 1]);
                self.ccx(d, a[i], b[i]);
                self.mcx_dirty(ctrls, d, sp);
                d_flipped = !d_flipped;
                self.ccx(d, a[i], b[i]);
            }
            if d_flipped {
                self.mcx_dirty(ctrls, d, sp);
            }
        } else {
            c1.clear(); c1.extend_from_slice(ctrls); c1.push(a[n - 1]);
            self.mcx_dirty(&c1, b[n - 1], pool);
            for i in (0..=n - 2).rev() {
                self.ccx(b[i], a[i], a[i + 1]);
                c1.clear(); c1.extend_from_slice(ctrls);
                if !ctrls.contains(&a[i]) { c1.push(a[i]); }
                self.mcx_dirty(&c1, b[i], pool);
            }
        }
        for i in 1..n - 1 { self.cx(a[i], a[i + 1]); }
        for i in 1..n { self.cx(a[i], b[i]); }
    }

    /// Alternating-`d` bitwise controlled XOR: `for i in 0..m: dst[i] ^= all(ctrls) & src[i]`.
    pub fn xor_ctrl_reg(&mut self, ctrls: &[u16], src: &[u16], dst: &[u16], pool: &[u16]) {
        // Cache a shared predicate for the entire operation. Prevent nested reuse.
        if self.spare && ctrls.len() >= 2 {
            self.spare=false;
            self.mcx_dirty(ctrls,627,pool);
            self.xor_ctrl_reg(&[627], src, dst, pool);
            self.mcx_dirty(ctrls,627,pool);
            self.spare=true;
            return;
        }
        let m = src.len();
        assert_eq!(m, dst.len());
        if m == 0 { return; }
        if ctrls.is_empty() {
            for i in 0..m { self.cx(src[i], dst[i]); }
            return;
        }
        if ctrls.len() == 1 {
            let c = ctrls[0];
            for i in 0..m { self.ccx(c, src[i], dst[i]); }
            return;
        }
        if let Some(d) = pool.iter().copied().find(|&q| !ctrls.contains(&q) && !src.contains(&q) && !dst.contains(&q)) {
            let sp: Vec<u16> = pool.iter().copied().filter(|&q| q != d).collect();
            for i in 0..m {
                self.ccx(d, src[i], dst[i]);
                self.mcx_dirty(ctrls, d, &sp);
                self.ccx(d, src[i], dst[i]);
            }
            if m & 1 == 1 {
                self.mcx_dirty(ctrls, d, &sp);
            }
        } else {
            let mut cc = Vec::with_capacity(ctrls.len() + 1);
            for i in 0..m {
                cc.clear(); cc.extend_from_slice(ctrls); cc.push(src[i]);
                self.mcx_dirty(&cc, dst[i], pool);
            }
        }
    }

    /// `if all(ctrls): b <- (b - a) mod 2^n, bout ^= [b_old < a]`.
    pub fn ttk_ctrl_sub(&mut self, ctrls: &[u16], a: &[u16], b: &[u16], bout: Option<u16>, pool: &[u16]) {
        self.xs(b);
        self.ttk_ctrl_add(ctrls, a, b, bout, pool);
        self.xs(b);
    }

    /// `tgt ^= all(ctrls) & [a > b]` (0 clean, 2n CCX).
    pub fn ttk_gt(&mut self, ctrls: &[u16], a: &[u16], b: &[u16], tgt: u16, pool: &[u16]) {
        let n = a.len();
        assert_eq!(n, b.len());
        if n == 0 { return; }
        let mut c1 = Vec::with_capacity(ctrls.len() + 1);
        let mut c2 = Vec::with_capacity(ctrls.len() + 2);
        self.xs(b);
        if n == 1 {
            c2.extend_from_slice(ctrls); c2.push(a[0]); c2.push(b[0]);
            self.mcx_dirty(&c2, tgt, pool);
            self.x(b[0]);
            return;
        }
        for i in 1..n { self.cx(a[i], b[i]); }
        c1.extend_from_slice(ctrls); c1.push(a[n - 1]);
        self.mcx_dirty(&c1, tgt, pool);
        for i in (1..=n - 2).rev() { self.cx(a[i], a[i + 1]); }
        for i in 0..n - 1 { self.ccx(b[i], a[i], a[i + 1]); }
        c2.extend_from_slice(ctrls); c2.push(b[n - 1]); c2.push(a[n - 1]);
        self.mcx_dirty(&c2, tgt, pool);
        for i in (0..=n - 2).rev() { self.ccx(b[i], a[i], a[i + 1]); }
        for i in 1..n - 1 { self.cx(a[i], a[i + 1]); }
        for i in 1..n { self.cx(a[i], b[i]); }
        self.xs(b);
    }

    /// `tgt ^= all(ctrls) & [a < b]`.
    #[inline]
    pub fn ttk_lt(&mut self, ctrls: &[u16], a: &[u16], b: &[u16], tgt: u16, pool: &[u16]) {
        self.ttk_gt(ctrls, b, a, tgt, pool);
    }

    /// `if all(ctrls): a <- (a - 1) mod 2^m`, optional `bout ^= all(ctrls) & [a_old == 0]`!
    /// Uses O(m) Gidney dirty-borrow trick (`a + g + ~g = a - 1 mod 2^m`) when `dirty_g.len() >= m`,
    /// falling back to exact Barenco cascade for small slices or short pools.
    pub fn dec_dirty(&mut self, ctrls: &[u16], a: &[u16], bout: Option<u16>, pool: &[u16]) {
        let m = a.len();
        if m == 0 {
            if let Some(bo) = bout { self.mcx_dirty(ctrls, bo, pool); }
            return;
        }
        if m <= 3 {
            // Tiny exact decrement: X(a); inc(a); X(a), with bout = [a_old == 0]
            if let Some(bo) = bout {
                self.zero_test(ctrls, a, bo, pool);
            }
            self.xs(a);
            for i in (0..m).rev() {
                let mut cc = Vec::with_capacity(ctrls.len() + i);
                cc.extend_from_slice(ctrls);
                cc.extend_from_slice(&a[..i]);
                self.mcx_dirty(&cc, a[i], pool);
            }
            self.xs(a);
            return;
        }
        // Collect m disjoint dirty wires `g` (excluding ctrls, a, bout)
        let mut g: Vec<u16> = Vec::with_capacity(m);
        for &q in pool {
            if Some(q) != bout && !ctrls.contains(&q) && !a.contains(&q) {
                g.push(q);
                if g.len() == m { break; }
            }
        }
        if g.len() == m {
            // Remaining pool for ctrl-add's 1 dirty wire
            let mut rem_pool: Vec<u16> = Vec::with_capacity(pool.len());
            for &q in pool {
                if !g.contains(&q) { rem_pool.push(q); }
            }
            if self.opt627 && bout.is_none() && !ctrls.is_empty() {
                // Exact 1-bit-wider `[c, a]` decrement for ctrls.len() == 1 & m >= 8:
                // X(c) ; ttk_add(g_w, [c, a]) ; xs(g_w) ; ttk_add(g_w, [c, a]) ; xs(g_w)
                if ctrls.len() == 1 {
                    let c = ctrls[0];
                    if m >= 8 {
                        if let Some(g_extra) = rem_pool.iter().copied().find(|&q| q != c && !a.contains(&q)) {
                            let mut g_w = Vec::with_capacity(m + 1);
                            g_w.push(g_extra);
                            g_w.extend_from_slice(&g);
                            let mut w = Vec::with_capacity(m + 1);
                            w.push(c);
                            w.extend_from_slice(a);
                            self.x(c);
                            self.ttk_add(&g_w, &w, None);
                            self.xs(&g_w);
                            self.ttk_add(&g_w, &w, None);
                            self.xs(&g_w);
                            return;
                        }
                    }
                    self.ttk_add(&g, a, None);
                    for i in 0..m { self.cx(c, a[i]); self.cx(c, g[i]); }
                    self.ttk_sub(&g, a, None);
                    for i in 0..m { self.cx(c, a[i]); self.cx(c, g[i]); }
                    return;
                } else if let Some(d) = rem_pool.iter().copied().find(|&q| !ctrls.contains(&q) && !a.contains(&q)) {
                    let sp: Vec<u16> = rem_pool.iter().copied().filter(|&q| q != d).collect();
                    if sp.len() >= ctrls.len().saturating_sub(2) {
                        self.ttk_add(&g, a, None);
                        for i in 0..m { self.cx(d, a[i]); self.cx(d, g[i]); }
                        self.mcx_dirty(ctrls, d, &sp);
                        for i in 0..m { self.cx(d, a[i]); self.cx(d, g[i]); }
                        self.ttk_sub(&g, a, None);
                        for i in 0..m { self.cx(d, a[i]); self.cx(d, g[i]); }
                        self.mcx_dirty(ctrls, d, &sp);
                        for i in 0..m { self.cx(d, a[i]); self.cx(d, g[i]); }
                        return;
                    }
                }
            }
            // Note: a + g + ~g = a + (2^m - 1) = a - 1 (mod 2^m), carries 1 iff a_old != 0!
            self.ttk_ctrl_add(ctrls, &g, a, bout, &rem_pool);
            self.xs(&g);
            self.ttk_ctrl_add(ctrls, &g, a, bout, &rem_pool);
            self.xs(&g);
            if let Some(bo) = bout {
                // bout currently holds all(ctrls) & [a_old != 0]; flip to [a_old == 0]!
                self.mcx_dirty(ctrls, bo, pool);
            }
        } else {
            // Fallback: split a into lo/hi? No, if pool < m (e.g., m=256 and pool has 230 wires),
            // split at half = g.len().max(1) using `bout` or exact recursive split?
            // Simpler: if bout is None and pool.len() >= m - 2, split using a clean? We have no clean!
            // Actually, if g.len() >= 4, we only need m <= pool.len() (for n<=129 we have 366 wires;
            // for B=256 we have 110+129+129 = 368 wires when r, r_reg are disjoint!).
            // If ever g.len() < m, exact Barenco cascade works with m - 1 dirty wires!
            if let Some(bo) = bout {
                self.zero_test(ctrls, a, bo, pool);
            }
            self.xs(a);
            for i in (0..m).rev() {
                let mut cc = Vec::with_capacity(ctrls.len() + i);
                cc.extend_from_slice(ctrls);
                cc.extend_from_slice(&a[..i]);
                self.mcx_dirty(&cc, a[i], pool);
            }
            self.xs(a);
        }
    }

    /// `if all(ctrls): a <- (a + 1) mod 2^m`, optional `cout ^= all(ctrls) & [a_old == 2^m - 1]`.
    pub fn inc_dirty(&mut self, ctrls: &[u16], a: &[u16], cout: Option<u16>, pool: &[u16]) {
        if self.opt627 && cout.is_none() && ctrls.len() == 1 && a.len() >= 8 {
            let c = ctrls[0];
            let m = a.len();
            let mut g_w: Vec<u16> = Vec::with_capacity(m + 1);
            for &q in pool {
                if q != c && !a.contains(&q) {
                    g_w.push(q);
                    if g_w.len() == m + 1 { break; }
                }
            }
            if g_w.len() == m + 1 {
                let mut w = Vec::with_capacity(m + 1);
                w.push(c);
                w.extend_from_slice(a);
                self.ttk_sub(&g_w, &w, None);
                self.xs(&g_w);
                self.ttk_sub(&g_w, &w, None);
                self.xs(&g_w);
                self.x(c);
                return;
            }
        }
        self.xs(a);
        self.dec_dirty(ctrls, a, cout, pool);
        self.xs(a);
    }

    /// Asymmetric `dst <- dst + (src << sh) mod 2^{dst.len()}` (or sub if `is_sub`),
    /// using 1 clean `carry_mid` (`0 -> 0`), with optional `ov_out` (`dst_old + ... >= 2^{dst.len()}` or borrow).
    /// Requires `sh + src.len() <= dst.len()`.
    pub fn ttk_asym_add_sub(
        &mut self,
        src: &[u16],
        dst: &[u16],
        sh: usize,
        is_sub: bool,
        carry_mid: u16,
        ov_out: Option<u16>,
        pool: &[u16],
    ) {
        let m = src.len();
        let dlen = dst.len();
        if sh >= dlen { return; }
        let use_m = m.min(dlen - sh);
        let src_s = &src[..use_m];
        let dst_lo = &dst[sh..sh + use_m];
        let dst_hi = &dst[sh + use_m..];
        if is_sub {
            self.xs(dst);
            self.ttk_asym_add_sub(src, dst, sh, false, carry_mid, ov_out, pool);
            self.xs(dst);
            return;
        }
        if dst_hi.is_empty() {
            self.ttk_add(src_s, dst_lo, ov_out);
            return;
        }
        self.ttk_add(src_s, dst_lo, Some(carry_mid));
        self.inc_dirty(&[carry_mid], dst_hi, ov_out, pool);
        // Uncompute carry_mid === [dst_lo_new < src_s]
        self.ttk_lt(&[], dst_lo, src_s, carry_mid, pool);
    }

    /// Cyclic rotate `arr` RIGHT by `s` (mod `arr.len()`), controlled on `ctrls`.
    /// After `rot_right(arr, s)`: `new_arr[i] = old_arr[(i + s) % len]`.
    pub fn rot_right(&mut self, ctrls: &[u16], arr: &[u16], s: usize, pool: &[u16]) {
        let len = arr.len();
        if len <= 1 { return; }
        let s = s % len;
        if s == 0 { return; }
        if self.opt627 && ctrls.len()==1 {
            // One star of swaps per orbit, including even strides.
            let (mut h,mut r)=(len,s);
            while r!=0 {(h,r)=(r,h%r);}
            if h>1 {
                for i in 0..h {
                    let mut j=(i+len-s)%len;
                    while j!=i {
                        self.cswap(ctrls[0],arr[i],arr[j]);
                        j=(j+len-s)%len;
                    }
                }
                return;
            }
        }
        if ctrls.len() >= 2 && len >= 6 && pool.len() >= ctrls.len() && !ctrls.contains(&pool[0]) {
            // Two reversals. In a layer, every pair is disjoint, so a
            // single dirty control can drive both halves of the echo.
            let d = pool[0];
            for ranges in [vec![(0,s),(s,len)], vec![(0,len)]] {
                let mut pairs = Vec::new();
                for (lo,hi) in ranges {
                    for j in 0..(hi-lo)/2 { pairs.push((arr[lo+j],arr[hi-1-j])); }
                }
                for &(a,x) in &pairs { self.cx(a,x); }
                for _ in 0..2 {
                    for &(a,x) in &pairs { self.ccx(d,x,a); }
                    self.mcx_dirty(ctrls,d,&pool[1..]);
                }
                for &(a,x) in &pairs { self.cx(a,x); }
            }
            return;
        }
        // Decompose into two reflections (exact, O(len) swaps, 0 extra wires!)
        // Reverse [0..s], reverse [s..len], reverse [0..len] => rotates right by s!
        let rev_range = |b: &mut Self, lo: usize, hi: usize| {
            let mut i = lo;
            let mut j = hi;
            while i < j {
                if ctrls.is_empty() {
                    b.swap(arr[i], arr[j]);
                } else if ctrls.len() == 1 {
                    b.cswap(ctrls[0], arr[i], arr[j]);
                } else {
                    b.cx(arr[i], arr[j]);
                    let mut cc = Vec::with_capacity(ctrls.len() + 1);
                    cc.extend_from_slice(ctrls);
                    cc.push(arr[j]);
                    b.mcx_dirty(&cc, arr[i], pool);
                    b.cx(arr[i], arr[j]);
                }
                i += 1;
                j -= 1;
            }
        };
        rev_range(self, 0, s - 1);
        rev_range(self, s, len - 1);
        rev_range(self, 0, len - 1);
    }

    pub fn rot_left(&mut self, ctrls: &[u16], arr: &[u16], s: usize, pool: &[u16]) {
        let len = arr.len();
        if len <= 1 { return; }
        let s = s % len;
        if s == 0 { return; }
        self.rot_right(ctrls, arr, len - s, pool);
    }

    // Let D be a borrowed bit, S the sum of all displacements and
    // X the selected sum. Driving each turn by D xor its predicate
    // gives X for D=0, S-X for D=1. On the latter arm two reflections
    // send i to -( -S-i + S-X ) = i+X.
    fn reflected_barrel(&mut self, guard:&[u16], a:&[u16], bits:&[u16], pool:&[u16], left:bool)->bool {
        let n=a.len();
        if !self.opt627 || n<6 || guard.is_empty() || bits.len()<3 {return false;}
        let Some(&d)=pool.iter().find(|q|!guard.contains(q)&&!a.contains(q)&&!bits.contains(q)) else {return false;};
        let tmp:Vec<_>=pool.iter().copied().filter(|&q|q!=d && !guard.contains(&q) && !a.contains(&q) && !bits.contains(&q)).collect();
        if tmp.len()<guard.len() {return false;}
        let reflect=|b:&mut Self,axis:usize| {
            for i in 0..n {
                let j=(axis+n-i)%n;
                if i<j {b.cswap(d,a[i],a[j]);}
            }
        };
        let sum=((1usize<<bits.len())-1)%n;
        reflect(self,if left {(n-sum)%n}else{sum});
        let mut c=guard.to_vec();
        for (i,&q) in bits.iter().enumerate() {
            let step=(1usize<<i)%n;
            if step==0 {continue;}
            c.push(q);
            self.mcx_dirty(&c,d,&tmp);
            // Walk each cycle once, including on even-sized words.
            let (mut h,mut r)=(n,step);
            while r>0 {(h,r)=(r,h%r);}
            let gap=if left {step}else{n-step};
            for j in 0..h {
                let mut p=j+gap;
                while p%n!=j {self.cswap(d,a[j],a[p%n]);p=p%n+gap;}
            }
            self.mcx_dirty(&c,d,&tmp);
            c.pop();
        }
        reflect(self,0);
        true
    }

    /// Controlled barrel rotate RIGHT of `arr` by unsigned integer in `sh_reg[0..bits]`.
    pub fn barrel_rot_right(&mut self, ctrls: &[u16], arr: &[u16], sh_reg: &[u16], pool: &[u16]) {
        if self.reflected_barrel(ctrls,arr,sh_reg,pool,false) {return;}
        for (b, &sb) in sh_reg.iter().enumerate() {
            let step = 1usize << b;
            let mut cc = Vec::with_capacity(ctrls.len() + 1);
            cc.extend_from_slice(ctrls);
            cc.push(sb);
            self.rot_right(&cc, arr, step, pool);
        }
    }
    pub fn barrel_rot_left(&mut self, ctrls: &[u16], arr: &[u16], sh_reg: &[u16], pool: &[u16]) {
        if self.reflected_barrel(ctrls,arr,sh_reg,pool,true) {return;}
        for (b, &sb) in sh_reg.iter().enumerate().rev() {
            let step = 1usize << b;
            let mut cc = Vec::with_capacity(ctrls.len() + 1);
            cc.extend_from_slice(ctrls);
            cc.push(sb);
            self.rot_left(&cc, arr, step, pool);
        }
    }
    /// Fast 1-control barrel rotate using a guaranteed-clean `0` scratch `tmp_clean` (`4x` fewer CCX than 2-ctrl!).
    pub fn barrel_rot_right_clean(&mut self, en: u16, arr: &[u16], sh_reg: &[u16], tmp_clean: u16, pool: &[u16]) {
        for (b, &sb) in sh_reg.iter().enumerate() {
            let step = 1usize << b;
            self.ccx(en, sb, tmp_clean);
            self.rot_right(&[tmp_clean], arr, step, pool);
            self.ccx(en, sb, tmp_clean);
        }
    }
    pub fn barrel_rot_left_clean(&mut self, en: u16, arr: &[u16], sh_reg: &[u16], tmp_clean: u16, pool: &[u16]) {
        for (b, &sb) in sh_reg.iter().enumerate().rev() {
            let step = 1usize << b;
            self.ccx(en, sb, tmp_clean);
            self.rot_left(&[tmp_clean], arr, step, pool);
            self.ccx(en, sb, tmp_clean);
        }
    }

    /// Compare register `reg` against classical constant `val`: `tgt ^= all(ctrls) & [reg == val]`.
    pub fn eq_const(&mut self, ctrls: &[u16], reg: &[u16], val: usize, tgt: u16, pool: &[u16]) {
        for (i, &q) in reg.iter().enumerate() {
            if (val >> i) & 1 == 0 { self.x(q); }
        }
        let mut all = Vec::with_capacity(ctrls.len() + reg.len());
        all.extend_from_slice(ctrls);
        all.extend_from_slice(reg);
        self.mcx_dirty(&all, tgt, pool);
        for (i, &q) in reg.iter().enumerate() {
            if (val >> i) & 1 == 0 { self.x(q); }
        }
    }

    /// Compare register `reg` against classical constant `val`: `tgt ^= all(ctrls) & [reg <= val]` (for `val < 2^k`).
    /// Wait: even simpler, `tgt ^= all(ctrls) & [reg < val]` (classic O(k) ripple, or prefix-match for tiny k<=8!).
    pub fn lt_const(&mut self, ctrls: &[u16], reg: &[u16], val: usize, tgt: u16, pool: &[u16]) {
        let k = reg.len();
        if val == 0 { return; }
        if val >= (1usize << k) { self.mcx_dirty(ctrls, tgt, pool); return; }
        // Exact disjoint prefix decomposition: reg < val iff there is a bit i where val[i]=1, reg[i]=0, and reg[i+1..k]==val[i+1..k]!
        for i in 0..k {
            if (val >> i) & 1 == 1 {
                // Match reg[i] == 0 and reg[j] == val[j] for j > i
                self.x(reg[i]);
                for j in i + 1..k {
                    if (val >> j) & 1 == 0 { self.x(reg[j]); }
                }
                let mut all = Vec::with_capacity(ctrls.len() + (k - i));
                all.extend_from_slice(ctrls);
                all.extend_from_slice(&reg[i..k]);
                self.mcx_dirty(&all, tgt, pool);
                for j in i + 1..k {
                    if (val >> j) & 1 == 0 { self.x(reg[j]); }
                }
                self.x(reg[i]);
            }
        }
    }
}

fn disjoint_pool(all: &[u16], excl: &[&[u16]]) -> Vec<u16> {
    let mut out = Vec::with_capacity(all.len());
    for &q in all {
        if !excl.iter().any(|s| s.contains(&q)) {
            out.push(q);
        }
    }
    out
}

// =========================================================================
// 2. CLEAN-ROOM 0-tst 2n+4 SIGNED ALL-GCD WALK (WITH `no_prelude: bool`)
// =========================================================================
// Direct clean-room port of cleared `relay_2n4_signed.rs` (t11c Rev 1.1 + t11j Rev 1.2)
// upgraded with `no_prelude: bool` for our Stage 4 G-Scaled Reverse-Walk (`Walk #2`).

pub struct SignedRelayCfg {
    pub n: usize,
    pub l: Vec<u16>,       // len n + 1
    pub r: Vec<u16>,       // len n + 1
    pub loan: Vec<u16>,    // >= n + 3 disjoint dirty wires
    pub fire: u16,
    pub sign: u16,
    pub back: bool,
    pub all_gcd: bool,
    pub no_prelude: bool,
    /// Optional guaranteed-clean `|0>` spare qubit (restored to `|0>` at walk exit).
    pub spare_wire: Option<u16>,
}

mod relay_walk {
    use super::{Builder, Rc, SignedRelayCfg};
    type V = Vec<i32>;
    type Wr = Rc<V>;

    struct W {
        spare: bool,
        spare_free: bool,
        opt627: bool,
        l: V, r: V, y: V, tag: V, sign: Option<i32>, fire: i32,
        g: Vec<u32>, mark: Vec<u32>, stamp: u32,
    }
    type F = Box<dyn Fn(&mut W)>;
    struct Block { f: F, rev: bool, top: Option<i32>, ports: Vec<Option<i32>>, tag: Option<V> }
    struct Pl { blocks: Vec<Block>, top: Option<i32>, ports: Vec<Option<i32>>, tagv: V }
    impl Pl {
        fn new() -> Pl { Pl { blocks: Vec::new(), top: None, ports: Vec::new(), tagv: Vec::new() } }
        fn one(&mut self, f: F) {
            self.blocks.push(Block { f, rev: false, top: self.top, ports: self.ports.clone(), tag: Some(self.tagv.clone()) });
        }
    }
    fn cat(a: &[i32], b: &[i32]) -> V { let mut v = Vec::with_capacity(a.len() + b.len()); v.extend_from_slice(a); v.extend_from_slice(b); v }
    fn cat1(a: &[i32], x: i32) -> V { let mut v = Vec::with_capacity(a.len() + 1); v.extend_from_slice(a); v.push(x); v }
    fn gcd(a: usize, b: usize) -> usize { if b == 0 { a } else { gcd(b, a % b) } }
    fn co(a: &[i32], n: usize, t: usize) -> V { (0..t).map(|i| a[n - i]).collect() }
    fn rc(a: &[i32]) -> Wr { Rc::new(a.to_vec()) }
    fn set_port(ports: &mut Vec<Option<i32>>, i: usize, v: i32) { while ports.len() <= i { ports.push(None); } ports[i] = Some(v); }
    fn cat_inv(p: &mut Pl, other: Vec<Block>) { for b in other.into_iter().rev() { p.blocks.push(Block { rev: !b.rev, ..b }); } }

    impl W {
        fn new(n: usize) -> (W, i32) {
            let l: V = (0..=n as i32).collect();
            let r: V = (0..=n as i32).map(|i| i + (n as i32 + 1)).collect();
            let y_len = (2 * n).max(20);
            let y_base = 2 * (n as i32 + 1);
            let y: V = (0..y_len as i32).map(|i| y_base + i).collect();
            let base = y_base + y_len as i32;
            let bits = if n <= 4 { 2 } else { (n - 1).next_power_of_two().trailing_zeros().max(2) as usize };
            let fire = base;
            let sign = Some(fire + 1);
            let top = fire + 2;
            assert!(top < 900);
            let mut tag: V = (0..(bits - 1) as i32).map(|i| 900 + i).collect();
            tag.push(top);
            (W { spare: false, spare_free: false, opt627: false, l, r, y, tag, sign, fire, g: Vec::new(), mark: vec![0; 1024], stamp: 0 }, top)
        }
        #[inline] fn raw(&mut self, a: i32, b: i32, z: i32) {
            self.g.push((((if a < 0 { 1023 } else { a }) as u32) << 20) | (((if b < 0 { 1023 } else { b }) as u32) << 10) | (z as u32));
        }
        fn x(&mut self, z: i32) { self.raw(-1, -1, z); }
        fn xs(&mut self, a: &[i32]) { for &z in a { self.raw(-1, -1, z); } }
        fn op(&mut self, c: &[i32], z: i32) {
            if c.len() <= 2 {
                self.raw(if c.is_empty() { -1 } else { c[0] }, if c.len() == 2 { c[1] } else { -1 }, z);
                return;
            }
            if self.opt627 && self.spare_free && z != 899 && !c.contains(&899) {
                let k = c.len();
                let (ops, rest) = crate::point_add::walkscan_vm::kg_schedule(k);
                let mut ln = Vec::with_capacity(k + 1);
                ln.push(899);
                ln.extend_from_slice(c);
                for &(t, x, y) in ops.iter() {
                    self.raw(ln[x], ln[y], ln[t]);
                    if t != 0 { self.x(ln[t]); }
                }
                self.raw(ln[rest.0], ln[rest.1], z);
                for &(t, x, y) in ops.iter().rev() {
                    if t != 0 { self.x(ln[t]); }
                    self.raw(ln[x], ln[y], ln[t]);
                }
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
            assert!(b.len() >= need, "walk op borrow short: need={} have={}", need, b.len());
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
                assert!(self.spare_free, "relay_walk rot: 899 already leased");
                self.op(c,899);
                self.spare_free = false;
                self.rot_old(&[899],a,s);
                self.spare_free = true;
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
            if self.opt627 && self.spare_free && z != 899 && !cs.contains(&899) {
                self.xs(large);
                self.op(&cs[..k], z);
                self.op(&cs, z);
                self.xs(large);
                return;
            }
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
                assert!(self.spare_free, "relay_walk dirty_digit_top1: 899 already leased");
                self.op(&ctl_sub, 899);
                self.spare_free = false;
                let single = [899];
                let sub = &single[..];
                self.op(&cat(sub, &[b_lo[k], a_lo[k]]), b_hi);
                self.op(&cat1(sub, a_lo[k]), b_lo[k]);
                for i in (0..=n - 2).rev() { self.raw(b_lo[i], a_lo[i], a_lo[i + 1]); self.op(&cat1(sub, a_lo[i]), b_lo[i]); }
                for i in 1..n - 1 { self.raw(a_lo[i], -1, a_lo[i + 1]); }
                self.op(&cat1(sub, a_lo[k]), b_hi);
                self.op(sub, b_hi);
                self.spare_free = true;
                self.op(&ctl_sub, 899);
            } else if ctl_sub.len() == 2 {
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
            } else if ctl_sub.len() == 3 {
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
        // B4-13 (exact): dirty_digit_top1 when `self.spare` AND `899` holds `en[0] & en[1]` on entry/exit.
        fn dirty_digit_top1_en899(&mut self, en: &[i32], a_lo: &[i32], b: &[i32], h: i32) {
            assert!(self.spare && en.len() == 2);
            let m = b.len();
            assert_eq!(a_lo.len() + 1, m);
            let b_hi = b[m - 1];
            if m == 1 { self.op(&[899, b_hi], h); self.op(&[899, h], b_hi); return; }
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

    fn norm_relay_notst(p: &mut Pl, tg: &[i32], w: &Wr, controls: &Wr, base: usize, kind: usize) {
        if base > 0 { let (w, c) = (w.clone(), controls.clone()); p.one(Box::new(move |g| g.rot(&c, &w, base as i64))); }
        for j in 1..=kind { set_port(&mut p.ports, j - 1, w[j]); }
        let dual = kind >= 1;
        let tail = if dual { w.len() - base } else { w.len() };
        for j in (0..tg.len()).rev() {
            let s = 1usize << j;
            if s >= tail { continue; }
            let (w, c, t) = (w.clone(), controls.clone(), tg[j]);
            p.one(Box::new(move |g| { g.zer(&c, &w[w.len() - s..], t); if dual { g.rot(&cat1(&c, t), &w[base..], s as i64); } else { g.rot(&cat1(&c, t), &w, s as i64); } }));
        }
    }
    fn rot_blocks(p: &mut Pl, tg: &[i32], w: &Wr, controls: &Wr, dir: i64, base: usize, tail_lim: usize) {
        if base > 0 { let (w, c) = (w.clone(), controls.clone()); p.one(Box::new(move |g| g.rot(&c, &w, dir * base as i64))); }
        for j in 0..tg.len() {
            let s = 1usize << j;
            if s >= w.len() || s >= tail_lim { break; }
            let (w, c, t) = (w.clone(), controls.clone(), tg[j]);
            p.one(Box::new(move |g| g.rot(&cat1(&c, t), &w, dir * s as i64)));
        }
    }
    fn width_to_kind_notst(w: usize) -> usize {
        if w <= 1 { 0 } else { (w - 1).ilog2() as usize + 1 }
    }
    fn build_sectors_notst(m: usize, depth: usize, full_len: usize) -> Vec<(usize, usize, usize)> {
        let low = 2usize;
        let wide = 1usize << full_len;
        if m <= low || depth == 0 {
            return vec![(0, low, 0)];
        }
        let sectors: Vec<(usize, usize, usize)> = if depth >= 6 && m <= 135 {
            // Super-exponential <=4-sector tower (`kind < base` & `width <= 2^{tag_bits}`):
            // at m=128 uses ONLY 4 sectors: 0(2), 2(2), 4(3), 7(121) (sum_base=13 vs 126!).
            match m {
                3..=4 => vec![(0, 2, 0), (2, m - 2, 1)],
                5..=12 => vec![(0, 2, 0), (2, 2, 1), (4, m - 4, width_to_kind_notst(m - 4).max(1))],
                13..=21 => vec![(0, 2, 0), (2, 2, 1), (4, 1, 1), (5, m - 5, width_to_kind_notst(m - 5).max(1))],
                22..=38 => vec![(0, 2, 0), (2, 2, 1), (4, 2, 1), (6, m - 6, width_to_kind_notst(m - 6).max(1))],
                _ => vec![(0, 2, 0), (2, 2, 1), (4, 3, 2), (7, m - 7, depth)],
            }
        } else {
            let mut v: Vec<(usize, usize, usize)> = vec![(0, low, 0)];
            for j in 1..depth {
                let base = 1usize << j;
                if base < m { v.push((base, base, j)); }
            }
            let mut base = 1usize << depth;
            while base < m { v.push((base, wide, depth)); base += wide; }
            v
        };
        for &(base, width, kind) in &sectors {
            if kind > 0 {
                debug_assert!(kind < base && kind <= depth, "sector port invariant base={} kind={} depth={}", base, kind, depth);
                let cap = if kind == depth { wide } else { 1usize << kind };
                debug_assert!(width <= cap, "sector width overflow base={} width={} cap={}", base, width, cap);
            }
        }
        sectors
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

    fn plan_relay_notst(w: &W, n: usize, all_gcd: bool, no_prelude: bool) -> Vec<Block> {
        let use_spare = w.spare;
        let full = w.tag.clone();
        let (l, r_all) = (w.l.clone(), w.r.clone());
        let (fire, sign) = (w.fire, w.sign);
        let c: Wr = Rc::new(vec![fire]);
        let roles: V = full[0..full.len() - 1].iter().rev().cloned().collect();
        let mut p = Pl::new();
        p.tagv = full.clone();

        if let Some(sg) = sign {
            if !no_prelude {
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
            let mut sectors: Vec<(usize, usize, usize)> = if w.opt627 {
                build_sectors_notst(m, depth, full.len())
            } else {
                let low = 2usize;
                let wide = 1usize << full.len();
                let mut v: Vec<(usize, usize, usize)> = vec![(0, low, 0)];
                for j in 1..depth { let base = 1usize << j; if base < m { v.push((base, base, j)); } }
                if depth > 0 { let mut base = 1usize << depth; while base < m { v.push((base, wide, depth)); base += wide; } }
                v
            };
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
                            g.spare_free = false;
                            g.lt(&[d], &a, &r, fire);
                            g.spare_free = true;
                            matchf(g, &[], &r, d);
                        } else if all_gcd {
                            // Last sector also covers zero. Exclude exactly r == 0.
                            g.zero_pair(&[], &r[m-base..], &r, d);
                            g.spare_free = false;
                            g.lt(&[d], &a, &r, fire);
                            g.spare_free = true;
                            g.zero_pair(&[], &r[m-base..], &r, d);
                        } else {
                            matchf(g, &[], &r, d);
                            g.spare_free = false;
                            select_notst(g, &a, &r, fire, &[d], false);
                            g.spare_free = true;
                            matchf(g, &[], &r, d);
                        }
                    }));
                } else if whole {
                    let (a, r) = (a.clone(), r.clone());
                    p.one(Box::new(move |g| select_notst(g, &a, &r, fire, &[], all_gcd)));
                } else {
                    let (a, r) = (a.clone(), r.clone());
                    p.one(Box::new(move |g| {
                        if base + width < m {
                            // Nonterminal sector guarantees r != 0 (and a > r => a >= 2): skip select_notst!
                            g.lt(&[tg0], &a, &r, fire);
                            matchf(g, &[], &r, tg0);
                            g.lt(&[tg0], &a, &r, fire);
                            matchf(g, &[], &r, tg0);
                        } else if all_gcd {
                            // Terminal sector with all_gcd: zero_pair excludes r == 0 directly!
                            g.lt(&[tg0], &a, &r, fire);
                            g.zero_pair(&[], &r[m - base..], &r, tg0);
                            g.lt(&[tg0], &a, &r, fire);
                            g.zero_pair(&[], &r[m - base..], &r, tg0);
                        } else {
                            select_notst(g, &a, &r, fire, &[tg0], false);
                            matchf(g, &[], &r, tg0);
                            select_notst(g, &a, &r, fire, &[tg0], false);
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
                        if g.spare && g.opt627 && super::B4_13_WALK_SPARE_EN_CACHE && en.len() == 2 {
                            g.op(&en, 899);
                            g.spare_free = false;
                            if a.len() - i >= 2 {
                                let arr = cat(&[carry], &a[i..]);
                                g.rot_old(&[899], &arr, 1);
                            } else {
                                for &z in &a[i..] { g.swap(&[899], carry, z); }
                            }
                            g.dirty_digit_top1_en899(&en, head, &ah[lo.min(ah.len())..], carry);
                            g.op(&[899, carry], a[i]);
                            g.op(&[899, a[i]], carry);
                            g.spare_free = true;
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
                // Skip self-cancelling `eq_tag_tgt(..., hi, ...)` at the boundary between forward (i=hi-1) and reverse (i=hi-1)!
                for i in (0..hi).rev() {
                    let (a, u, v, c2) = (a.clone(), u.clone(), v.clone(), c.clone());
                    let rk_opt = if relay { Some(r[kind]) } else { None };
                    p.one(Box::new(move |g| {
                        let en: V = if !relay { vec![fire, rm] }
                        else if i < base { vec![fire] }
                        else {
                            let rk = rk_opt.unwrap();
                            if i + 1 < hi {
                                eq_tag_tgt(g, &c2, i + 1, base, hi, rk);
                            }
                            vec![fire, rk]
                        };
                        if g.spare && g.opt627 && super::B4_13_WALK_SPARE_EN_CACHE && en.len() == 2 {
                            g.op(&en, 899);
                            g.spare_free = false;
                            g.reverse(|g| g.dirty_digit_top1_en899(&en, &v[..t - 1], &u, a[i]));
                            if t >= 2 {
                                let mut arr = Vec::with_capacity(t + 1);
                                arr.push(a[i]);
                                for j in (0..t).rev() { arr.push(u[j]); }
                                g.rot_old(&[899], &arr, 1);
                            } else {
                                for j in (0..t).rev() { g.swap(&[899], a[i], u[j]); }
                            }
                            g.spare_free = true;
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
                let tail_lim = if kind >= 1 { m - base } else { m };
                rot_blocks(&mut p, &tagv, &rc(&l[..=n]), &c, -1, base, tail_lim);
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
        }
        p.blocks
    }

    pub fn emit(cfg: &SignedRelayCfg, out: &mut Builder) {
        let n = cfg.n;
        assert_eq!(cfg.l.len(), n + 1);
        assert_eq!(cfg.r.len(), n + 1);
        let (mut w, top) = W::new(n);
        let eff_spare: Option<u16> = cfg.spare_wire.or(if out.spare { Some(627) } else { None });
        w.spare = eff_spare.is_some();
        w.spare_free = w.spare;
        w.opt627 = out.opt627;
        let mut blocks = plan_relay_notst(&w, n, cfg.all_gcd, cfg.no_prelude);
        let full = w.tag.clone();
        let roles: V = full[0..full.len() - 1].iter().rev().cloned().collect();
        if cfg.back { blocks.reverse(); }
        let mut ports: Vec<Option<u16>> = vec![None; 1024];
        for i in 0..=n { ports[w.l[i] as usize] = Some(cfg.l[i]); ports[w.r[i] as usize] = Some(cfg.r[i]); }
        for i in 0..w.y.len().min(cfg.loan.len()) { ports[w.y[i] as usize] = Some(cfg.loan[i]); }
        ports[w.sign.unwrap() as usize] = Some(cfg.sign);
        if let Some(sp) = eff_spare {
            assert!(cfg.fire != sp && cfg.sign != sp, "walk spare wire aliases fire/sign");
            assert!(
                cfg.l.iter().chain(&cfg.r).chain(&cfg.loan).all(|&q| q != sp),
                "walk spare wire {} aliases walk register/loan",
                sp
            );
            ports[899] = Some(sp);
        }
        ports[w.fire as usize] = Some(cfg.fire);
        w.y.truncate(w.y.len().min(cfg.loan.len()));
        let physical = |blk_top: Option<i32>, x: u32| -> u16 {
            if x == 1023 { return u16::MAX; }
            let mut q = x as i32;
            if q == top { q = blk_top.expect("top outside row"); }
            ports[q as usize].expect("unbound port")
        };
        for blk in &blocks {
            w.g.clear();
            let old_y = w.y.clone();
            if let Some(tg) = &blk.tag { w.tag = tg.clone(); }
            (blk.f)(&mut w);
            w.y = old_y;
            for j in 0..w.g.len() {
                let x = w.g[j];
                let mp = |q: u32| -> u32 {
                    if q == 1023 { return q; }
                    if let Some(jj) = roles.iter().position(|&z| z == q as i32) {
                        return blk.ports[jj].expect("unhosted role") as u32;
                    }
                    q
                };
                let (a, b, z) = (mp((x >> 20) & 1023), mp((x >> 10) & 1023), mp(x & 1023));
                w.g[j] = (a << 20) | (b << 10) | z;
            }
            if blk.rev != cfg.back { w.g.reverse(); }
            for &x in &w.g {
                let a = physical(blk.top, (x >> 20) & 1023);
                let b = physical(blk.top, (x >> 10) & 1023);
                let t = physical(blk.top, x & 1023);
                if a == u16::MAX && b == u16::MAX { out.x(t); }
                else if b == u16::MAX { out.cx(a, t); }
                else { out.ccx(a, b, t); }
            }
        }
    }
}

// =========================================================================
// 3. MODULAR ARITHMETIC & STAGE HELPERS (0 EXTRA n-BIT REGISTERS!)
// =========================================================================

/// Prime parameters `P = 2^B - C`, where `C = sum (sign * 2^shift)` (all shifts < B, C odd).
#[derive(Clone, Debug)]
pub struct PrimeSpec {
    pub b_bits: usize,
    /// Sparse signed powers of 2 for `C = 2^B - P` (e.g., secp256k1: `[(0,false),(4,false),(6,true),(10,false),(32,false)]`).
    /// `is_neg = false` means `+2^sh`, `is_neg = true` means `-2^sh`.
    /// Must include `(0, false)` (C odd) and all other terms have `sh >= 1`.
    pub c_naf: Vec<(usize, bool)>,
}

impl PrimeSpec {
    pub fn secp256k1() -> Self {
        Self {
            b_bits: 256,
            c_naf: vec![(0, false), (4, false), (6, true), (10, false), (32, false)],
        }
    }
    /// Small prime P = 4093 = 2^12 - 3 (C = 3 = 1 + 2).
    pub fn small_p4093() -> Self {
        Self {
            b_bits: 12,
            c_naf: vec![(0, false), (1, false)],
        }
    }
}

/// In-place `reg[0..m] <- (C * reg[0..m]) mod 2^m` (0 extra registers, 0 clean wires!).
/// Requires `c_naf` has `(0, false)` and all other shifts `>= 1`.
fn mul_c_inplace_mod2m(b: &mut Builder, reg: &[u16], c_naf: &[(usize, bool)], pool: &[u16]) {
    let m = reg.len();
    let stride = c_naf.iter().map(|p| p.0).filter(|&s| s > 0).min().unwrap_or(1);
    if pool.len() >= m && c_naf == [(0,false),(4,false),(6,true),(10,false),(32,false)] {
        if m==127 && b.opt627 {
            blocks_c_624(b,reg,m,pool);
            return;
        }
        // Schedule by descending destination. Each source block ends
        // before its destination, so no earlier sum has changed it.
        // Shifts 4 and 6 land on the same interval with opposite
        // signs. Their borrowed high digits cancel without a cleanup.
        let mut intervals = Vec::new();
        if m>4 { intervals.push((4,2,4,false)); }
        for i in (6..m).step_by(4) { intervals.push((i,4,4,true)); }
        for shift in [10,32] {
            for i in (shift..m).step_by(shift) { intervals.push((i,shift,shift,false)); }
        }
        intervals.sort_unstable();
        for (i,w,shift,pair) in intervals.into_iter().rev() {
            let w = w.min(m-i);
            let dst = &reg[i..];
            let pad = &pool[..dst.len()-w];
            let source = |s| [&reg[i-s..i-s+w],pad].concat();
            b.ttk_add(&source(shift),dst,None);
            if pair { b.reverse(|b| b.ttk_add(&source(6),dst,None)); }
            else { b.reverse(|b| b.ttk_add(pad,&dst[w..],None)); }
        }
        return;
    }
    if stride >= 2 && pool.len() >= m {
        // No term writes inside its own source block. Padding with
        // borrowed high digits makes the add symmetric. Subtract
        // the same padding at its own weight to cancel it exactly.
        for j in (0..m).step_by(stride).rev() {
            for &(sh, neg) in c_naf {
                if sh == 0 || j+sh >= m { continue; }
                let dst = &reg[j+sh..];
                let w = stride.min(dst.len());
                let pad = &pool[..dst.len()-w];
                let mut a = reg[j..j+w].to_vec();
                a.extend_from_slice(pad);
                let plus = |b: &mut Builder| {
                    b.ttk_add(&a, dst, None);
                    b.reverse(|b| b.ttk_add(pad, &dst[w..], None));
                };
                if neg { b.reverse(plus); } else { plus(b); }
            }
        }
        return;
    }
    for j in (0..m).rev() {
        for &(sh, is_neg) in c_naf {
            if sh == 0 || j + sh >= m { continue; }
            if is_neg {
                b.dec_dirty(&[reg[j]], &reg[j + sh..m], None, pool);
            } else {
                b.inc_dirty(&[reg[j]], &reg[j + sh..m], None, pool);
            }
        }
    }
}

/// Exact `B`-step restoring division: `(div[0..n], lo[0..B], hi[0..n]=0, clean1=0) -> (div, Q, R, 0)`.
/// Permutes `(lo, hi, clean1)` in-place via logical wire tracking (0 swap gates!).
// A shifted remainder X is below 2*div. Its high bit XOR the
// low borrow therefore indicates X<div. The reduced low word and
// complemented borrow are the next remainder and quotient digit.
fn divide_reduced_624(
    b:&mut Builder, div:&[u16], lo:&mut Vec<u16>, hi:&mut Vec<u16>,
    clean:&mut u16, empty:bool,
) {
    let n=div.len();
    let steps=lo.len();
    assert!(n>=2 && hi.len()==n && (!empty || steps>=n));
    // On empty entry store [div >= 2^j] in the high slot retired
    // on step j. The bottom initial zero stays above the prefix.
    let flags=hi.clone();
    let flag=|b:&mut Builder,j:usize| {
        let t=flags[n-j];
        b.cx(div[j],t);
        if j+1<n {
            let h=flags[n-1-j];
            b.cx(h,t);b.ccx(div[j],h,t);
        }
    };
    if empty {for j in (1..n).rev(){flag(b,j);}}
    for j in 1..=steps {
        let high=hi.pop().unwrap();
        hi.insert(0,lo.pop().unwrap());
        if empty && j<n {
            let mut d=div[..j].to_vec();
            d.push(high);
            reduce_624(b,&d,&hi[..=j],*clean);
            flag(b,j);
            b.x(*clean);
        } else {
            reduce_624(b,div,hi,high);
            b.x(high);
            b.swap(high,*clean);
        }
        lo.insert(0,*clean);
        *clean=high;
    }
}

fn pack_reduced_624(
    b: &mut Builder,
    div: &[u16],
    lo: &mut Vec<u16>,
    hi: &mut Vec<u16>,
    clean1: &mut u16,
    _all_wires: &[u16],
) {
    let b_bits = lo.len();
    let n = div.len();
    assert_eq!(hi.len(), n);
    for _ in 0..b_bits {
        let q_j = lo[0];
        let hi_low = hi.clone();
        let hi_top = *clean1;
        // Reverse the fused digit with the same physical endpoints.
        b.reverse(|b| {
            reduce_624(b,div,&hi_low,hi_top);
            b.x(hi_top);
            b.swap(hi_top,q_j);
        });
        let mut lo_old = Vec::with_capacity(b_bits);
        lo_old.extend_from_slice(&lo[1..b_bits]);
        lo_old.push(hi_low[0]);
        let mut hi_old = Vec::with_capacity(n);
        hi_old.extend_from_slice(&hi_low[1..n]);
        hi_old.push(hi_top);
        *lo = lo_old;
        *hi = hi_old;
        *clean1 = q_j;
    }
}

fn p0a_div_in_place(
    b: &mut Builder,
    div: &[u16],
    lo: &mut Vec<u16>,
    hi: &mut Vec<u16>,
    clean1: &mut u16,
    all_wires: &[u16],
) {
    let b_bits = lo.len();
    let n = div.len();
    assert_eq!(hi.len(), n);
    for _ in 0..b_bits {
        // Shift (lo, hi, clean1) left by 1:
        // hi_low = [lo[B-1], hi[0..n-1]], hi_top = hi[n-1], q_j = clean1 (|0>)!
        let mut hi_low = Vec::with_capacity(n);
        hi_low.push(lo[b_bits - 1]);
        hi_low.extend_from_slice(&hi[0..n - 1]);
        let hi_top = hi[n - 1];
        let q_j = *clean1;

        let pool = disjoint_pool(all_wires, &[div, &hi_low, &[hi_top, q_j]]);
        b.ttk_sub(div, &hi_low, Some(hi_top));
        b.x(q_j);
        b.cx(hi_top, q_j);
        b.x(q_j);
        b.ttk_ctrl_add(&[q_j], div, &hi_low, Some(hi_top), &pool);
        b.x(q_j);

        let mut lo_new = Vec::with_capacity(b_bits);
        lo_new.push(q_j);
        lo_new.extend_from_slice(&lo[0..b_bits - 1]);
        *lo = lo_new;
        *hi = hi_low;
        *clean1 = hi_top;
    }
}

/// Exact unitary adjoint of `p0a_div_in_place`:
/// `(div[0..n], lo[0..L]=Q, hi[0..n]=R, clean1=0) -> (div, Q*div + R [L bits], 0^n, 0)`!
/// Permutes `(lo, hi, clean1)` in-place via logical wire tracking (0 swap gates!).
fn p0a_pack_in_place(
    b: &mut Builder,
    div: &[u16],
    lo: &mut Vec<u16>,
    hi: &mut Vec<u16>,
    clean1: &mut u16,
    all_wires: &[u16],
) {
    let b_bits = lo.len();
    let n = div.len();
    assert_eq!(hi.len(), n);
    for _ in 0..b_bits {
        let q_j = lo[0];
        let hi_low = hi.clone();
        let hi_top = *clean1;
        let pool = disjoint_pool(all_wires, &[div, &hi_low, &[hi_top, q_j]]);
        b.reverse(|b| {
            b.ttk_sub(div, &hi_low, Some(hi_top));
            b.x(q_j);
            b.cx(hi_top, q_j);
            b.x(q_j);
            b.ttk_ctrl_add(&[q_j], div, &hi_low, Some(hi_top), &pool);
            b.x(q_j);
        });
        let mut lo_old = Vec::with_capacity(b_bits);
        lo_old.extend_from_slice(&lo[1..b_bits]);
        lo_old.push(hi_low[0]);
        let mut hi_old = Vec::with_capacity(n);
        hi_old.extend_from_slice(&hi_low[1..n]);
        hi_old.push(hi_top);
        *lo = lo_old;
        *hi = hi_old;
        *clean1 = q_j;
    }
}

/// Fixed-width `K` (`1 <= K <= n`): `L_rev[0..K]` holds `u_mix`, `R_rev[0..K]` holds `r'`, `y[0..B]` holds `q`.
/// Controlled on `en`: computes `(y, L_rev[0..K]) -> (y * r' + u_mix, 0^K)` via reverse restoring div!
fn pack_z_exact_fixed_k(
    b: &mut Builder,
    en: u16,
    r_rev: &[u16],
    l_rev: &[u16],
    y: &[u16],
    k_val: usize,
    top_clean: u16,
    all_wires: &[u16],
) {
    let b_bits = y.len();
    // Reverse of B-step restoring division of Z_exact (in y) by R_rev[0..K] into L_rev[0..K]!
    // Emit forward P0a on FIXED slices using 3-CX shift swaps (`Swp` removes swaps at 0 T), then reverse!
    b.reverse(|b| {
        let div = &r_rev[..k_val];
        let rem = &l_rev[..k_val];
        for j in (0..b_bits).rev() {
            // Forward step j: bring y[j] into rem[0], shift rem[0..k_val] left into top_clean, leaving y[j]=0!
            // Controlled on `en`:
            let pool = disjoint_pool(all_wires, &[div, rem, &[en, top_clean, y[j]]]);
            b.cswap(en, top_clean, y[j]); // top_clean = Z[j], y[j] = 0
            for i in 0..k_val {
                b.cswap(en, top_clean, rem[i]);
            }
            // Now rem[0..k_val] shifted left, top_clean = old rem[k_val-1] = hi_top, y[j] = 0!
            // Unconditional (controlled on en) sub: (rem, top_clean) -= div
            b.ttk_ctrl_sub(&[en], div, rem, Some(top_clean), &pool);
            // y[j] = en & (1 ^ top_clean) -> actually we want add-back when en & top_clean!
            b.ccx(en, top_clean, y[j]); // y[j] = en & [rem_ext < div]
            // Controlled add-back on en & y[j] (MUST include `en` since y[j] is dirty when en==0!):
            b.ttk_ctrl_add(&[en, y[j]], div, rem, Some(top_clean), &pool);
            // Now top_clean === 0! Flip y[j] when en==1 so y[j] === en & [rem_ext >= div] = q_j!
            b.cx(en, y[j]);
        }
    });
}

/// Dynamic `K >= 10` (`r_rev[0..n]` has `k_fin >= 10`, `en` clean = `[k_fin >= 10]`, `top_clean` = clean `0`):
/// Aligns `(r_rev[0..n], l_rev[0..n])` LEFT by `sh = n - k_fin` (stored in `y[B-8..B]`, guaranteed `0^8` when `en==1`)
/// so `r'` and `u_mix` have FIXED top bit `n - 1` (`r_rot[0..sh] === 0^sh` protects `rev(g)` automatically!),
/// running `B - 10` steps of LSB-to-MSB `t11k` Phase A with ZERO `for kv` inside the loop!
fn pack_z_exact_dyn_ge10(
    b: &mut Builder,
    en: u16,
    r_rev: &[u16], // len n + 1 (R_rev[n] == 0!)
    l_rev: &[u16], // len n + 1 ([u_mix | rev(g)])
    y: &[u16],     // len B (q_h in y[0..B-10], 0 in y[B-10..B])
    top_clean: u16,
    all_wires: &[u16],
) {
    let n = r_rev.len() - 1;
    let b_bits = y.len();
    assert!(b_bits >= 12 && n >= 10);
    let max_sh = n - 10;
    let sh_bits = ((max_sh + 1).next_power_of_two().trailing_zeros() as usize).max(1);
    assert!(sh_bits <= 8, "n={} exceeds 8-bit sh_reg", n);
    let sh_reg = &y[b_bits - sh_bits..b_bits]; // guaranteed 0^{sh_bits} when en == 1!
    let k_lo_step = b_bits - 10;
    let scratch_c = y[b_bits - 10]; // guaranteed 0 when en == 1 (Iron Law: ALWAYS include `en`!)

    // 1. Compute sh = n - k_fin (0..=n-10) into sh_reg controlled on `en`!
    let toggle_sh_reg = |b: &mut Builder| {
        for kv in 10..=n {
            let sh = n - kv;
            if sh == 0 { continue; }
            let mut ctrls = Vec::with_capacity(n - kv + 2);
            ctrls.push(en);
            ctrls.push(r_rev[kv - 1]);
            ctrls.extend_from_slice(&r_rev[kv..n]);
            b.xs(&r_rev[kv..n]);
            let pool_f = disjoint_pool(all_wires, &[&r_rev[kv - 1..n], &[en, top_clean]]);
            b.mcx_dirty(&ctrls, top_clean, &pool_f);
            for bit in 0..sh_bits {
                if (sh >> bit) & 1 != 0 { b.ccx(en, top_clean, sh_reg[bit]); }
            }
            b.mcx_dirty(&ctrls, top_clean, &pool_f);
            b.xs(&r_rev[kv..n]);
        }
    };
    toggle_sh_reg(b);

    // 2. Barrel-rotate r_rev[0..n] and l_rev[0..n] LEFT by sh = n - k_fin (controlled on en)!
    //    After rotation: r_rot[0..sh]=0^sh, r_rot[sh..n]=r', l_rot[0..sh]=rev(g)[0..sh], l_rot[sh..n]=u_mix!
    let r_rot = &r_rev[0..n];
    let l_rot = &l_rev[0..n];
    {
        let pool_r = disjoint_pool(all_wires, &[r_rot, sh_reg, &[en]]);
        b.barrel_rot_left(&[en], r_rot, sh_reg, &pool_r);
        let pool_l = disjoint_pool(all_wires, &[l_rot, sh_reg, &[en]]);
        b.barrel_rot_left(&[en], l_rot, sh_reg, &pool_l);
    }

    // 3. LSB-to-MSB `t11k` Phase A for j = 0 .. B - 10 (ZERO `for kv` inside the loop!):
    for j in 0..k_lo_step {
        let yj = y[j];
        let pool = disjoint_pool(all_wires, &[r_rot, l_rot, &[en, top_clean, yj]]);
        // (a) (l_rot[sh..n], top_clean) += (en & yj) * r_rot[sh..n] (leaves l_rot[0..sh]=rev(g) untouched!)
        b.ttk_ctrl_add(&[en, yj], r_rot, l_rot, Some(top_clean), &pool);
        // (b) Uncompute yj via en & (top_clean ^ 1 ^ [carry < r'])
        //     Note: l_rot < r_rot <=> carry*2^sh + rev(g_lo) < r'*2^sh <=> carry < r' IDENTICALLY!
        b.cx(en, yj);
        b.ccx(en, top_clean, yj);
        b.ttk_lt(&[en], l_rot, r_rot, yj, &pool);
        // (c) Shift (l_rot[sh..n], top_clean) RIGHT by 1 into yj using running-prefix eq_const (Pattern B)!
        //     Since sh <= n - 10 = max_sh, indices i >= n - 10 are ALWAYS >= sh (unconditional cswap!).
        for i in (n - 10..n).rev() {
            b.cswap(en, top_clean, l_rot[i]);
        }
        if max_sh > 0 {
            let pool_eq = disjoint_pool(all_wires, &[sh_reg, &[en, scratch_c]]);
            b.cx(en, scratch_c);
            b.eq_const(&[en], sh_reg, max_sh, scratch_c, &pool_eq);
            for i in (0..max_sh).rev() {
                // scratch_c === en & [i >= sh] (Iron Law: control swap on BOTH [en, scratch_c]!)
                let pool_sw = disjoint_pool(all_wires, &[&[en, scratch_c, top_clean, l_rot[i]]]);
                b.cx(top_clean, l_rot[i]);
                b.mcx_dirty(&[en, scratch_c, l_rot[i]], top_clean, &pool_sw);
                b.cx(top_clean, l_rot[i]);
                b.eq_const(&[en], sh_reg, i, scratch_c, &pool_eq);
            }
            // scratch_c is now cleanly back to 0 (when en == 1) and untouched (when en == 0)!
        }
        b.cswap(en, top_clean, yj);
    }

    // 4. Un-rotate r_rot and l_rot RIGHT by sh, uncompute sh_reg, swap top 10 bits!
    {
        let pool_r = disjoint_pool(all_wires, &[r_rot, sh_reg, &[en]]);
        b.barrel_rot_right(&[en], r_rot, sh_reg, &pool_r);
        let pool_l = disjoint_pool(all_wires, &[l_rot, sh_reg, &[en]]);
        b.barrel_rot_right(&[en], l_rot, sh_reg, &pool_l);
    }
    toggle_sh_reg(b);
    for i in 0..10 {
        b.cswap(en, l_rev[i], y[k_lo_step + i]);
    }
}

/// Toggle dirty prefix register `h[j] ^= all(ctrls) & [m_reg[0..=j] == 0]` for `j = 0..m_reg.len()-1`
/// in `2*(m-2)` CCX (self-inverse; strict no-op when `all(ctrls) == 0`, even if `m_reg == 0`!).
fn toggle_ctz_prefix(
    b: &mut Builder,
    ctrls: &[u16],
    m_reg: &[u16],
    h: &[u16],
    pool: &[u16],
) {
    let m = m_reg.len();
    if m <= 1 { return; }
    assert_eq!(h.len(), m - 1);
    b.xs(&m_reg[..m - 1]);
    for j in (1..m - 1).rev() {
        b.ccx(h[j - 1], m_reg[j], h[j]);
    }
    if ctrls.is_empty() {
        b.cx(m_reg[0], h[0]);
    } else if ctrls.len() == 1 {
        b.ccx(ctrls[0], m_reg[0], h[0]);
    } else {
        let mut cc = Vec::with_capacity(ctrls.len() + 1);
        cc.extend_from_slice(ctrls);
        cc.push(m_reg[0]);
        b.mcx_dirty(&cc, h[0], pool);
    }
    for j in 1..m - 1 {
        b.ccx(h[j - 1], m_reg[j], h[j]);
    }
    b.xs(&m_reg[..m - 1]);
}

/// Toggle dirty suffix register `h[idx] ^= all(ctrls) & [r_ext[k_lo + idx .. k_hi] == 0]`
/// for `idx = 0..(k_hi - k_lo)` in `2*(span-1)` CCX (self-inverse; strict no-op when `all(ctrls) == 0`!).
fn toggle_kfin_suffix(
    b: &mut Builder,
    ctrls: &[u16],
    r_ext: &[u16],
    k_lo: usize,
    k_hi: usize,
    h: &[u16],
    pool: &[u16],
) {
    let span = k_hi - k_lo;
    if span == 0 { return; }
    assert_eq!(h.len(), span);
    b.xs(&r_ext[k_lo..k_hi]);
    for idx in 0..span - 1 {
        b.ccx(h[idx + 1], r_ext[k_lo + idx], h[idx]);
    }
    if ctrls.is_empty() {
        b.cx(r_ext[k_hi - 1], h[span - 1]);
    } else if ctrls.len() == 1 {
        b.ccx(ctrls[0], r_ext[k_hi - 1], h[span - 1]);
    } else {
        let mut cc = Vec::with_capacity(ctrls.len() + 1);
        cc.extend_from_slice(ctrls);
        cc.push(r_ext[k_hi - 1]);
        b.mcx_dirty(&cc, h[span - 1], pool);
    }
    for idx in (0..span - 1).rev() {
        b.ccx(h[idx + 1], r_ext[k_lo + idx], h[idx]);
    }
    b.xs(&r_ext[k_lo..k_hi]);
}

// In the adjacent-difference basis, a prefix of ones transfers exactly
// the first selected bit (or the final bit if all selectors are zero).
// Transpose the linear circuit for a write. The modulus is read-only,
// including when its high bit doubles as a control.
fn first_bit_624(
    b: &mut Builder, m: &[u16], a: &[u16], write: bool,
    controls: &[u16], target: u16, pool: &[u16],
) {
    assert_eq!(m.len(), a.len());
    let k = a.len() - 1;
    let basis = |b: &mut Builder| {
        if write {
            for i in (0..k).rev() { b.cx(a[i + 1], a[i]); }
            for i in (0..k).rev() {
                b.cx(a[i], a[i + 1]);
                b.ccx(m[i], a[i], a[i + 1]);
            }
        } else {
            for i in (0..k).rev() { b.cx(a[i], a[i + 1]); }
            for i in (0..k).rev() {
                b.cx(a[i + 1], a[i]);
                b.ccx(m[i], a[i + 1], a[i]);
            }
        }
    };
    basis(b);
    if write {
        b.mcx_dirty(controls, a[0], pool);
    } else {
        let mut c = controls.to_vec();
        c.push(a[0]);
        b.mcx_dirty(&c, target, pool);
    }
    b.reverse(basis);
}

// Compare and conditionally subtract in one TTK carry sweep. On return
// f ^= [x < a], x -= a iff the new f is clear. This also holds on
// arbitrary input f, including overflow from the preceding shift.
fn reduce_624(b: &mut Builder, a: &[u16], x: &[u16], f: u16) {
    let k = a.len() - 1;
    assert!(k > 0 && a.len() == x.len());
    b.xs(x);
    for i in 1..=k { b.cx(a[i], x[i]); }
    b.cx(a[k], f);
    for i in (1..k).rev() { b.cx(a[i], a[i + 1]); }
    for i in 0..k { b.ccx(x[i], a[i], a[i + 1]); }
    b.ccx(x[k], a[k], f);
    b.x(f);
    b.ccx(f, a[k], x[k]);
    for i in (0..k).rev() {
        b.ccx(x[i], a[i], a[i + 1]);
        b.ccx(f, a[i], x[i]);
    }
    b.x(f);
    for i in 1..k { b.cx(a[i], a[i + 1]); }
    for i in 1..=k { b.cx(a[i], x[i]); }
    b.xs(x);
}

// XOR all first-match predicates into their destinations. Step i
// tests its marker after all preceding markers and intervening zero
// controls have failed. Two carry scans differ by the exact prefix,
// so both the target and the temporary wires may start arbitrary.
fn first_match_624(
    b: &mut Builder, all: &[u16], positive: &[u16], zeros: &[u16],
    steps: &[(u16, Option<u16>, Vec<u16>)],
) {
    let mut used = positive.to_vec();
    used.extend_from_slice(zeros);
    for (mark, extra, out) in steps {
        used.push(*mark);
        used.extend(extra);
        used.extend_from_slice(out);
    }
    let pool = disjoint_pool(all, &[&used]);
    let mut chain = positive.to_vec();
    chain.extend_from_slice(zeros);
    let mut taps = Vec::new();
    for (mark, extra, out) in steps {
        if !out.is_empty() { taps.push((chain.len(), *mark, out)); }
        chain.push(*mark);
        chain.extend(extra);
    }
    assert!(pool.len() > chain.len());
    for root in [false, true] {
        let scan = |b: &mut Builder| {
            if root { b.x(pool[0]); }
            for (i,&w) in chain.iter().enumerate() {
                if i >= positive.len() { b.cx(pool[i], pool[i+1]); }
                b.ccx(pool[i], w, pool[i+1]);
            }
        };
        scan(b);
        for &(i, mark, out) in &taps {
            for &z in out { b.ccx(pool[i], mark, z); }
        }
        b.reverse(scan);
    }
}

// Address of the first nonzero bit, including the original XOR
// contribution from a dirty temporary used by the individual taps.
fn address_624(
    b: &mut Builder, all: &[u16], en: u16, tmp: u16, addr: &[u16],
    gated: bool, word: &[u16], codes: impl Fn(usize) -> usize,
) {
    let mut offset = 0;
    let mut steps = Vec::new();
    for (i,&q) in word.iter().enumerate() {
        let code = codes(i);
        offset ^= code;
        let outputs = (0..addr.len()).filter(|&j| code>>j&1 != 0).map(|j| addr[j]).collect();
        steps.push((q,None,outputs));
    }
    first_match_624(b, all, &[en], &[], &steps);
    for (j,&q) in addr.iter().enumerate() {
        if offset>>j&1 != 0 {
            if gated { b.ccx(en,tmp,q); } else { b.cx(tmp,q); }
        }
    }
}

// The first marker in r[lo..] wins only if its corresponding
// prefix in l is zero as well.
fn joint_match_624(
    b: &mut Builder, all: &[u16], r: &[u16], l: &[u16],
    lo: usize, from: usize, pos: &[u16], extra: &[u16], target: u16,
) {
    let mut zeros = r[1..lo].to_vec();
    zeros.extend_from_slice(&l[from..lo]);
    zeros.extend_from_slice(extra);
    let mut steps = Vec::new();
    for i in lo..r.len() {
        steps.push((r[i],if i+1 == r.len() { None } else { Some(l[i]) },vec![target]));
    }
    first_match_624(b, all, pos, &zeros, &steps);
}

// Add 2^msb(r) modulo 2^m, with the zero word contributing zero.
// Decrementing the bit reversal complements the leading zeros and
// the first one. The change in r is -3*2^msb(r) (or -1 at zero).
// S=1+4+16+... satisfies -3*S=1 modulo 2^m. The last echo adds S
// only at zero, keeping the arbitrary-input action of the old loop.
fn add_leading_624(b: &mut Builder, cc: &[u16], r: &[u16], x: &[u16], pool: &[u16]) {
    add_leading_inner_624(b, cc, r, x, pool, true);
}

fn add_leading_inner_624(
    b: &mut Builder, cc: &[u16], r: &[u16], x: &[u16], pool: &[u16], fix_zero: bool,
) {
    let m = r.len();
    assert!(m == x.len() && pool.len() >= 2*m+cc.len()+1);
    let add_s = |b: &mut Builder, a: &[u16]| {
        for j in (0..m).step_by(2) {
            b.ttk_add(&a[..m-j], &x[j..], None);
        }
    };
    let rev: Vec<_> = r.iter().rev().copied().collect();
    b.reverse(|b| add_s(b, r));
    b.dec_dirty(cc, &rev, None, pool);
    add_s(b, r);
    b.reverse(|b| b.dec_dirty(cc, &rev, None, pool));

    if !fix_zero { return; }
    let (g, rest) = pool.split_at(m);
    let d = rest[0];
    let flip = |b: &mut Builder| {
        for &q in x.iter().chain(g) { b.cx(d, q); }
        b.zero_test(cc, r, d, &rest[1..]);
        for &q in x.iter().chain(g) { b.cx(d, q); }
    };
    b.reverse(|b| add_s(b, g));
    flip(b);
    add_s(b, g);
    flip(b);
}

// Signed update x += (f' - en)*a with f' = f XOR (en & [x<a]).
// Complementing x under en lets the same carry do both signs. When
// a's high bit is en, keep it out of the carry chain and apply the
// top-bit correction separately. No promise on the incoming f.
fn signed_reduce_624(b: &mut Builder, a: &[u16], x: &[u16], f: u16, en: u16, pool: &[u16]) {
    signed_many_624(b, a, x, f, &[en], pool);
}

fn signed_many_624(b: &mut Builder, a: &[u16], x: &[u16], f: u16, ctrl: &[u16], pool: &[u16]) {
    let top = a[a.len()-1];
    let implicit = ctrl.contains(&top);
    let flip = |b: &mut Builder| {
        if ctrl.len() == 1 { for &v in x { b.cx(ctrl[0],v); } return; }
        // Conjugate a single MCX by fanout, even with dirty x[0].
        for &v in &x[1..] { b.cx(x[0],v); }
        b.mcx_dirty(ctrl,x[0],pool);
        for &v in &x[1..] { b.cx(x[0],v); }
    };
    let n = a.len() - usize::from(implicit);
    let k = n-1;
    let tap = |b: &mut Builder, p: &[u16], post: bool| {
        let mut cc = if post { vec![f] } else { ctrl.to_vec() };
        if implicit && !post { b.x(x[n]); cc.push(x[n]); }
        cc.extend_from_slice(p);
        b.mcx_dirty(&cc, if post { x[n] } else { f }, pool);
        if implicit && !post { b.x(x[n]); }
    };
    flip(b);
    for i in 1..n { b.cx(a[i], x[i]); }
    if implicit { b.mcx_dirty(&[ctrl, &[x[n]]].concat(), f, pool); }
    tap(b, &[a[k]], false);
    for i in (1..k).rev() { b.cx(a[i], a[i+1]); }
    for i in 0..k { b.ccx(x[i], a[i], a[i+1]); }
    tap(b, &[x[k], a[k]], false);
    b.mcx_dirty(ctrl, f, pool);
    if implicit { tap(b, &[x[k], a[k]], true); }
    b.ccx(f, a[k], x[k]);
    for i in (0..k).rev() {
        b.ccx(x[i], a[i], a[i+1]);
        b.ccx(f, a[i], x[i]);
    }
    for i in 1..k { b.cx(a[i], a[i+1]); }
    if implicit {
        tap(b, &[a[k]], true);
        b.ccx(top, f, x[n]);
    }
    b.mcx_dirty(ctrl, f, pool);
    for i in 1..n { b.cx(a[i], x[i]); }
    flip(b);
}

// Enabled subtraction iff the updated flag is clear. Cache the AND
// on a borrowed bit and echo it in the reverse TTK sweep. A dirty
// echo changes x[i] only when a[i] is clear, preserving the product.
fn gated_reduce_624(b: &mut Builder, a: &[u16], x: &[u16], f: u16, en: u16, pool: &[u16]) {
    let k = a.len()-1;
    let d = pool[0];
    b.xs(x);
    for i in 1..=k { b.cx(a[i], x[i]); }
    b.ccx(en, a[k], f);
    for i in (1..k).rev() { b.cx(a[i], a[i+1]); }
    for i in 0..k { b.ccx(x[i], a[i], a[i+1]); }
    b.mcx_dirty(&[en, x[k], a[k]], f, pool);
    b.x(f);
    for i in 0..=k {
        b.ccx(d, a[i], x[i]);
        b.cx(d, x[i]);
    }
    b.ccx(en, f, d);
    b.ccx(d, a[k], x[k]);
    for i in (0..k).rev() {
        b.ccx(x[i], a[i], a[i+1]);
        b.ccx(d, a[i], x[i]);
    }
    b.ccx(en, f, d);
    for &v in x { b.cx(d, v); }
    b.x(f);
    for i in 1..k { b.cx(a[i], a[i+1]); }
    for i in 1..=k { b.cx(a[i], x[i]); }
    b.xs(x);
}


fn double_mod_even_m_fused(
    b: &mut Builder,
    ctrls: &[u16],
    acc: &[u16],
    m_reg: &[u16],
    bit_in: Option<u16>,
    fire: u16,
    all_wires: &[u16],
) {
    let m_len = m_reg.len();
    assert_eq!(acc.len(), m_len);
    let mut cc_b: Vec<u16> = Vec::with_capacity(ctrls.len() + 1);
    cc_b.extend_from_slice(ctrls);
    if let Some(bi) = bit_in {
        if !cc_b.contains(&bi) { cc_b.push(bi); }
    }
    let pool_m = disjoint_pool(all_wires, &[acc, m_reg, &[fire], &cc_b]);
    assert!(
        pool_m.len() >= m_len + ctrls.len(),
        "double_mod_even_m_fused pool short: have={} need={}",
        pool_m.len(),
        m_len + ctrls.len()
    );
    let pool_rest = &pool_m[..];

    // 1. Shift (acc, fire) left by 1 controlled on ctrls: ascending 0..m_len!
    if ctrls.len() >= 2 {
        let mut word = acc.to_vec();
        word.push(fire);
        b.rot_left(ctrls,&word,1,pool_rest);
    } else {
        for &v in acc {
            if ctrls.is_empty() { b.swap(fire,v); }
            else { b.cswap(ctrls[0],fire,v); }
        }
    }
    if bit_in.is_some() {
        first_bit_624(b, m_reg, acc, true, &cc_b, fire, pool_rest);
    }
    let m_top_in_ctrls = m_len >= 2 && ctrls.contains(&m_reg[m_len - 1]);
    assert!(
        !m_reg[..m_len.saturating_sub(1)].iter().any(|q| ctrls.contains(q)),
        "double_mod_even_m_fused: ctrls aliases m_reg[..m_len-1]"
    );
    if ctrls.len() >= 2 && m_len >= 8 {
        signed_many_624(b, m_reg, acc, fire, ctrls, pool_rest);
    } else if ctrls.len() == 1 && m_len >= 3 {
        signed_reduce_624(b, m_reg, acc, fire, ctrls[0], pool_rest);
    } else {
        // 3. Subtract M from (acc, fire) controlled on ctrls
        if ctrls.is_empty() {
            reduce_624(b, m_reg, acc, fire);
        } else if m_top_in_ctrls {
            // m_reg[m_len - 1] === 1 whenever all(ctrls) == 1: substitute 1 dirty wire `d` to avoid
            // aliasing ctrls with TTK's modified top wire, then add 2^{m_len - 1} when all(ctrls) & !d.
            let d = pool_rest[0];
            let pool_d = &pool_rest[1..];
            let mut m_pad = Vec::with_capacity(m_len);
            m_pad.extend_from_slice(&m_reg[..m_len - 1]);
            m_pad.push(d);
            b.xs(acc);
            b.ttk_ctrl_add(ctrls, &m_pad, acc, Some(fire), pool_d);
            b.x(d);
            let mut c_hi = Vec::with_capacity(ctrls.len() + 2);
            c_hi.extend_from_slice(ctrls);
            c_hi.push(d);
            c_hi.push(acc[m_len - 1]);
            b.mcx_dirty(&c_hi, fire, pool_d);
            c_hi.pop();
            b.mcx_dirty(&c_hi, acc[m_len - 1], pool_d);
            b.x(d);
            b.xs(acc);
        } else {
            b.ttk_ctrl_sub(ctrls, m_reg, acc, Some(fire), pool_rest);
        }
        if !ctrls.is_empty() {
            b.ttk_ctrl_add(&[fire], m_reg, acc, None, pool_rest);
        }
    }
    // Reset the borrow with the parity of the reduced odd part.
    b.mcx_dirty(ctrls, fire, pool_rest);
    if bit_in.is_some() {
        b.mcx_dirty(&cc_b, fire, pool_rest);
    }
    first_bit_624(b, m_reg, acc, false, ctrls, fire, pool_rest);
}

/// Unshifted `M` (`1 <= M < 2^m_len`, ODD OR EVEN, `M[0..t] = 0^t, M[t] = 1`):
/// `acc[0..m_len]` MUST have `acc[0..t] === 0^t` and `acc < M`!
/// Computes `if all(ctrls): acc <- (2 * acc + (bit_in ? 2^t : 0)) mod M` using 1 clean `fire` (`0 -> 0`) and `0` shifting of `M`!
fn double_mod_even_m_zero_lo_bit(
    b: &mut Builder,
    ctrls: &[u16],
    acc: &[u16],
    m_reg: &[u16],
    bit_in: Option<u16>,
    fire: u16,
    all_wires: &[u16],
) {
    let m_len = m_reg.len();
    assert_eq!(acc.len(), m_len);
    if b.opt627 && m_len >= 2 {
        double_mod_even_m_fused(b, ctrls, acc, m_reg, bit_in, fire, all_wires);
        return;
    }
    let mut cc_b: Vec<u16> = Vec::with_capacity(ctrls.len() + 1);
    cc_b.extend_from_slice(ctrls);
    if let Some(bi) = bit_in {
        if !cc_b.contains(&bi) { cc_b.push(bi); }
    }
    let pool_m = disjoint_pool(all_wires, &[acc, m_reg, &[fire], &cc_b]);
    // 1. Shift (acc, fire) left by 1 controlled on ctrls: ascending 0..m_len!
    for i in 0..m_len {
        if ctrls.is_empty() {
            b.swap(fire, acc[i]);
        } else if ctrls.len() == 1 {
            b.cswap(ctrls[0], fire, acc[i]);
        } else {
            b.cx(fire, acc[i]);
            let mut cc = Vec::with_capacity(ctrls.len() + 1);
            cc.extend_from_slice(ctrls);
            cc.push(acc[i]);
            b.mcx_dirty(&cc, fire, &pool_m);
            b.cx(fire, acc[i]);
        }
    }
    // 2. If bit_in: XOR all(cc_b) into acc[t] (guaranteed 0!) via (M[i] ^ M[i+1]) around dec_dirty(M)!
    if bit_in.is_some() {
        let xor_t = |b: &mut Builder| {
            for i in 0..m_len - 1 { b.cx(m_reg[i + 1], m_reg[i]); }
            b.xor_ctrl_reg(&cc_b, m_reg, acc, &pool_m);
            for i in (0..m_len - 1).rev() { b.cx(m_reg[i + 1], m_reg[i]); }
        };
        xor_t(b);
        b.dec_dirty(&[], m_reg, None, &pool_m);
        xor_t(b);
        b.inc_dirty(&[], m_reg, None, &pool_m);
    }
    // 3. Subtract M from (acc, fire) controlled on ctrls: fire = all(ctrls) & [2*acc_old + bi*2^t < M] = all(ctrls) & (1 ^ ge)
    b.ttk_ctrl_sub(ctrls, m_reg, acc, Some(fire), &pool_m);
    // 4. Add M back if fire == 1 (already implies all(ctrls)!)
    b.ttk_ctrl_add(&[fire], m_reg, acc, None, &pool_m);
    // 5. Uncompute fire via all(ctrls) & (1 ^ acc[t] ^ bit_in)
    b.mcx_dirty(ctrls, fire, &pool_m);
    if bit_in.is_some() {
        b.mcx_dirty(&cc_b, fire, &pool_m);
    }
    if ctrls.is_empty() {
        for i in 0..m_len { b.ccx(m_reg[i], acc[i], fire); }
        b.dec_dirty(&[], m_reg, None, &pool_m);
        for i in 0..m_len { b.ccx(m_reg[i], acc[i], fire); }
        b.inc_dirty(&[], m_reg, None, &pool_m);
    } else {
        let d = pool_m[0];
        let pool_d = &pool_m[1..];
        let mut cc_f = Vec::with_capacity(ctrls.len() + 1);
        cc_f.extend_from_slice(ctrls); cc_f.push(d);
        for i in 0..m_len { b.ccx(m_reg[i], acc[i], d); }
        b.dec_dirty(&[], m_reg, None, pool_d);
        for i in 0..m_len { b.ccx(m_reg[i], acc[i], d); }
        b.mcx_dirty(&cc_f, fire, pool_d);
        for i in 0..m_len { b.ccx(m_reg[i], acc[i], d); }
        b.inc_dirty(&[], m_reg, None, pool_d);
        for i in 0..m_len { b.ccx(m_reg[i], acc[i], d); }
        b.mcx_dirty(&cc_f, fire, pool_d);
    }
}

/// Unshifted `M` (`1 <= M < 2^m_len`, ODD OR EVEN, `M[0..t] = 0^t, M[t] = 1`):
/// `acc[0..m_len]` MUST have `acc[0..t] === 0^t` and `acc < M`!
/// Computes `if all(ctrls): acc <- (acc + 2^t) mod M` (1 clean `fire` `0 -> 0`) via the One-Subtraction Theorem:
/// `(acc + 2^t - 1) - (M - 1)` leaves `0` with `bout=0` iff `acc + 2^t == M`, else borrows `bout=1` and adding `M` gives `acc + 2^t`!
#[allow(dead_code)]
fn add_2t_mod_even_m(
    b: &mut Builder,
    ctrls: &[u16],
    acc: &[u16],
    m_reg: &[u16],
    fire: u16,
    all_wires: &[u16],
) {
    let m_len = m_reg.len();
    assert_eq!(acc.len(), m_len);
    let pool = disjoint_pool(all_wires, &[acc, m_reg, &[fire], ctrls]);
    let m_top_in_ctrls = m_len >= 2 && ctrls.contains(&m_reg[m_len - 1]);
    if m_top_in_ctrls {
        // Alias-free path when `m_reg[m_len - 1]` is in `ctrls` (top bit === 1 whenever `all(ctrls) == 1`):
        // decrement ONLY `m_lo = m_reg[..m_len - 1]` and handle `m_lo == 0` (`M = 2^{m_len - 1}`, `t = m_len - 1`)
        // without ever mutating `m_reg[m_len - 1]`!
        let m_lo = &m_reg[..m_len - 1];
        let d = pool[0];
        let pp = &pool[1..];
        let mut m_pad: Vec<u16> = Vec::with_capacity(m_len);
        m_pad.extend_from_slice(m_lo);
        m_pad.push(d);
        // 1. Set acc[0..t] ^= 1^t (`acc_1 = acc + 2^t - 1`), leaving m_lo = (m_lo_orig - 1) mod 2^{m_len - 1}.
        if ctrls.len() >= 2 {
            b.mcx_dirty(ctrls, fire, pp);
            for i in 0..m_len - 2 { b.ccx(fire, m_lo[i + 1], acc[i]); }
            b.dec_dirty(&[], m_lo, None, pp);
            for i in 0..m_len - 2 { b.ccx(fire, m_lo[i + 1], acc[i]); }
            let mut cc_all1 = Vec::with_capacity(m_len);
            cc_all1.push(fire);
            cc_all1.extend_from_slice(m_lo);
            b.mcx_dirty(&cc_all1, acc[m_len - 2], pp);
            b.mcx_dirty(ctrls, fire, pp);
        } else {
            let xor_mask = |b: &mut Builder| {
                for i in 0..m_len - 2 {
                    let mut cc = Vec::with_capacity(ctrls.len() + 1);
                    cc.extend_from_slice(ctrls);
                    cc.push(m_lo[i + 1]);
                    b.mcx_dirty(&cc, acc[i], pp);
                }
            };
            xor_mask(b);
            b.dec_dirty(&[], m_lo, None, pp);
            xor_mask(b);
            let mut cc_all1 = Vec::with_capacity(ctrls.len() + m_len - 1);
            cc_all1.extend_from_slice(ctrls);
            cc_all1.extend_from_slice(m_lo);
            b.mcx_dirty(&cc_all1, acc[m_len - 2], pp);
        }
        // 2. Subtract (M - 1) = m_lo_dec + 2^{m_len - 1} * [m_lo_dec != 1^{m_len - 1}] from acc with borrow into `fire`!
        b.ttk_ctrl_sub(ctrls, &m_pad, acc, Some(fire), pp);
        // Correct top bit from dirty `d` to `1`: when `!d`, subtract 2^{m_len - 1}.
        {
            let mut cc_d = Vec::with_capacity(ctrls.len() + 2);
            cc_d.extend_from_slice(ctrls);
            cc_d.push(d);
            b.x(d);
            b.mcx_dirty(&cc_d, acc[m_len - 1], pp);
            cc_d.push(acc[m_len - 1]);
            b.mcx_dirty(&cc_d, fire, pp);
            b.x(d);
        }
        // If `m_lo_dec == 1^{m_len - 1}` (`m_lo_orig == 0` => `M - 1 = 2^{m_len - 1} - 1`), add +2^{m_len - 1} back!
        {
            let mut cc_z = Vec::with_capacity(ctrls.len() + m_len);
            cc_z.extend_from_slice(ctrls);
            cc_z.extend_from_slice(m_lo);
            cc_z.push(acc[m_len - 1]);
            b.mcx_dirty(&cc_z, fire, pp);
            cc_z.pop();
            b.mcx_dirty(&cc_z, acc[m_len - 1], pp);
        }
        // 3. Restore m_lo = m_lo_orig and add M back on `fire` (`fire` is disjoint from `m_reg`)!
        b.inc_dirty(&[], m_lo, None, pp);
        b.ttk_ctrl_add(&[fire], m_reg, acc, None, &pool);
        // 4. Uncompute fire = all(ctrls) & [acc_new != 0]
        b.mcx_dirty(ctrls, fire, &pool);
        b.zero_test(ctrls, acc, fire, &pool);
        return;
    }
    // 1. Set acc[0..t] ^= 1^t (`acc_1 = acc + 2^t - 1`), leaving m_reg = M - 1!
    if ctrls.len() >= 2 {
        b.mcx_dirty(ctrls, fire, &pool);
        for i in 0..m_len - 1 { b.ccx(fire, m_reg[i + 1], acc[i]); }
        b.dec_dirty(&[], m_reg, None, &pool);
        for i in 0..m_len - 1 { b.ccx(fire, m_reg[i + 1], acc[i]); }
        b.mcx_dirty(ctrls, fire, &pool);
    } else {
        let xor_mask = |b: &mut Builder| {
            for i in 0..m_len - 1 {
                let mut cc = Vec::with_capacity(ctrls.len() + 1);
                cc.extend_from_slice(ctrls);
                cc.push(m_reg[i + 1]);
                b.mcx_dirty(&cc, acc[i], &pool);
            }
        };
        xor_mask(b);
        b.dec_dirty(&[], m_reg, None, &pool);
        xor_mask(b);
    }
    // 2. Subtract (M - 1) from acc_1 with borrow into `fire` (`fire = all(ctrls) & [acc_new != 0]`)!
    b.ttk_ctrl_sub(ctrls, m_reg, acc, Some(fire), &pool);
    // 3. Restore m_reg = M and add M back on `fire` (`acc_new = (acc + 2^t) mod M`)!
    b.inc_dirty(&[], m_reg, None, &pool);
    b.ttk_ctrl_add(&[fire], m_reg, acc, None, &pool);
    // 4. Uncompute fire = all(ctrls) & [acc_new != 0] = all(ctrls) ^ (all(ctrls) & [acc_new == 0])!
    b.mcx_dirty(ctrls, fire, &pool);
    b.zero_test(ctrls, acc, fire, &pool);
}

#[allow(dead_code)]
fn sub_2t_mod_even_m(
    b: &mut Builder,
    ctrls: &[u16],
    acc: &[u16],
    m_reg: &[u16],
    fire: u16,
    all_wires: &[u16],
) {
    b.reverse(|b| add_2t_mod_even_m(b, ctrls, acc, m_reg, fire, all_wires));
}

/// Exact general alternating `A_fwd / A_inv` NAF schedule computing `(-P * X) mod M_odd`
/// with **ZERO `add_2t` calls**!
/// Given `P = 2^B - C` (`terms` sorted descending `e_0 > ... > e_{L-1} = 0`), alternates
/// `A_fwd` (`acc -> 2^{x_len} acc + X`) and `A_inv` (`acc -> 2^{-x_len} (acc - X)`),
/// cancelling `2^{+x_len}` and `2^{-x_len}` across every adjacent pair of NAF terms so total
/// calls = `L * x_len` bit-steps + `B` plain doublings (`0` `add_2t` calls!).
fn eval_neg_p_alt<FD, FN>(
    b: &mut Builder,
    x_reg: &[u16],
    prime: &PrimeSpec,
    mut double_bit: FD,
    mut negate_acc: FN,
) where
    FD: FnMut(&mut Builder, Option<u16>, bool), // (b, bit_in, is_inv)
    FN: FnMut(&mut Builder),
{
    let mut terms: Vec<(usize, i8)> = Vec::with_capacity(prime.c_naf.len() + 1);
    terms.push((prime.b_bits, 1)); // +2^B
    for &(sh, is_neg) in &prime.c_naf {
        terms.push((sh, if is_neg { 1 } else { -1 })); // -C
    }
    terms.sort_by(|a, b| b.0.cmp(&a.0));
    assert_eq!(terms.last().unwrap().0, 0, "PrimeSpec NAF must end at exponent 0");

    let run_a = |b: &mut Builder, fwd: bool, double_bit: &mut FD| {
        if fwd {
            for j in (0..x_reg.len()).rev() {
                double_bit(b, Some(x_reg[j]), false);
            }
        } else {
            for j in 0..x_reg.len() {
                double_bit(b, Some(x_reg[j]), true);
            }
        }
    };

    // Even #terms -> start with A_inv so final term uses A_fwd (finishing at exact power 2^0)!
    // Odd  #terms -> start with A_fwd so final term uses A_fwd (finishing at exact power 2^0)!
    let mut want_fwd = (terms.len() % 2) == 1;
    let s0 = terms[0].1;
    run_a(b, want_fwd, &mut double_bit);
    let mut cur_sign: i8 = if want_fwd { s0 } else { -s0 };
    let mut prev_e = terms[0].0;
    want_fwd = !want_fwd;

    for &(e, s) in &terms[1..] {
        let gap = prev_e - e;
        for _ in 0..gap {
            double_bit(b, None, false);
        }
        let need_sign: i8 = if want_fwd { s } else { -s };
        if cur_sign != need_sign {
            negate_acc(b);
            cur_sign = -cur_sign;
        }
        run_a(b, want_fwd, &mut double_bit);
        prev_e = e;
        want_fwd = !want_fwd;
    }
    // We want `-P * X` (overall sign -1)
    if cur_sign != -1 {
        negate_acc(b);
    }
}

/// Recursive Iron-Law-safe `sel_prefix_cond_clean`: traverses `i = 0..limit` in exact ascending order,
/// toggling `aux_s ^= en & [addr == i]` and invoking `leaf_fn(b, i)` at each `i`, using `anc[0..addr.len()]`
/// (or empty `anc` when `addr.len() == 1`) which MUST be `0` when `en == 1` (and may be arbitrary dirty
/// when `en == 0` — restored identically!). Fused 2-CCX internal nodes + 4-CCX leaf pairs!
fn sel_prefix_cond_clean<F>(
    b: &mut Builder,
    en: u16,
    addr: &[u16], // LSB-first!
    anc: &[u16],  // len >= addr.len() (or >= 0 when addr.len() == 1), clean 0 when en == 1
    aux_s: u16,
    limit: usize,
    leaf_fn: &mut F,
) where
    F: FnMut(&mut Builder, usize),
{
    sel_prefix_cond_clean_mode(b,en,addr,anc,aux_s,limit,leaf_fn,false);
}

fn sel_prefix_cond_clean_mode<F>(
    b: &mut Builder,
    en: u16,
    addr: &[u16], // LSB-first!
    anc: &[u16],  // len >= addr.len() (or >= 0 when addr.len() == 1), clean 0 when en == 1
    aux_s: u16,
    limit: usize,
    leaf_fn: &mut F,
    paired: bool, // ignore disabled taps only under a matched inverse or final correction
) where
    F: FnMut(&mut Builder, usize),
{
    let k = addr.len();
    assert!(k >= 1);
    if limit == 0 {
        return;
    }
    if k == 1 {
        let bit = addr[0];
        b.cx(en, aux_s);
        b.ccx(en, bit, aux_s);
        leaf_fn(b, 0);
        if limit > 1 {
            b.ccx(en, bit, aux_s);
            leaf_fn(b, 1);
        }
        return;
    }
    assert!(anc.len() >= k);
    fn rec<F: FnMut(&mut Builder, usize)>(
        b: &mut Builder,
        en: u16,
        addr: &[u16],
        anc: &[u16],
        aux_s: u16,
        level: usize,
        base: usize,
        limit: usize,
        leaf_fn: &mut F,
        paired: bool,
    ) {
        let k = addr.len();
        if base >= limit {
            return;
        }
        let bit_idx = k - 1 - level;
        let bit = addr[bit_idx];
        let parent = if level == 0 { en } else { anc[level - 1] };
        let cur = anc[level];
        let half = 1usize << bit_idx;
        if level + 1 == k {
            if base + 1 < limit {
                b.ccx(parent, bit, cur);
                b.cx(parent, cur);
                if paired { b.cx(cur,aux_s); } else { b.ccx(en, cur, aux_s); }
                b.cx(parent, cur);
                leaf_fn(b, base);
                if paired { b.cx(cur,aux_s); } else { b.ccx(en, cur, aux_s); }
                b.ccx(parent, bit, cur);
                leaf_fn(b, base + 1);
            } else {
                b.x(bit);
                b.ccx(parent, bit, cur);
                if paired { b.cx(cur,aux_s); } else { b.ccx(en, cur, aux_s); }
                b.ccx(parent, bit, cur);
                b.x(bit);
                leaf_fn(b, base);
            }
        } else if base + half < limit {
            b.ccx(parent, bit, cur);
            b.cx(parent, cur);
            rec(b, en, addr, anc, aux_s, level + 1, base, limit, leaf_fn, paired);
            b.cx(parent, cur);
            rec(b, en, addr, anc, aux_s, level + 1, base + half, limit, leaf_fn, paired);
            b.ccx(parent, bit, cur);
        } else {
            b.x(bit);
            b.ccx(parent, bit, cur);
            rec(b, en, addr, anc, aux_s, level + 1, base, limit, leaf_fn, paired);
            b.ccx(parent, bit, cur);
            b.x(bit);
        }
    }
    rec(b, en, addr, anc, aux_s, 0, 0, limit, leaf_fn, paired);
}

/// Exact reverse-order mirror of `sel_prefix_cond_clean`: traverses `i = (0..limit).rev()`,
/// calling `leaf_fn(b, i)` BEFORE toggling `aux_s ^= en & [addr == i]`.
/// When `en == 1` and `aux_s` enters holding `[addr < limit]`, during `leaf_fn(b, i)` we have
/// `aux_s === [addr <= i]`, and `aux_s` exits cleanly at `0`. When `en == 0`, `aux_s` never changes
/// and `anc` is restored identically.
fn sel_prefix_cond_clean_rev<F>(
    b: &mut Builder,
    en: u16,
    addr: &[u16], // LSB-first!
    anc: &[u16],  // len >= addr.len() (or >= 0 when addr.len() == 1), clean 0 when en == 1
    aux_s: u16,
    limit: usize,
    leaf_fn: &mut F,
) where
    F: FnMut(&mut Builder, usize),
{
    sel_prefix_cond_clean_rev_mode(b,en,addr,anc,aux_s,limit,leaf_fn,false);
}

fn sel_prefix_cond_clean_rev_mode<F>(
    b: &mut Builder,
    en: u16,
    addr: &[u16], // LSB-first!
    anc: &[u16],  // len >= addr.len() (or >= 0 when addr.len() == 1), clean 0 when en == 1
    aux_s: u16,
    limit: usize,
    leaf_fn: &mut F,
    paired: bool, // ignore disabled taps only under a matched inverse or final correction
) where
    F: FnMut(&mut Builder, usize),
{
    sel_prefix_taps_624(b,en,addr,anc,aux_s,limit,leaf_fn,en,paired);
}

// With at least two levels the traversal root and the final
// tap control can differ. The tree loans must be zero on guard.
fn sel_prefix_taps_624<F>(
    b: &mut Builder,
    en: u16,
    addr: &[u16], // LSB-first!
    anc: &[u16],  // len >= addr.len() (or >= 0 when addr.len() == 1), clean 0 when en == 1
    aux_s: u16,
    limit: usize,
    leaf_fn: &mut F,
    guard: u16,
    paired: bool, // ignore disabled taps only under a matched inverse or final correction
) where
    F: FnMut(&mut Builder, usize),
{
    assert!(addr.len()>=2 || guard==en);
    let k = addr.len();
    assert!(k >= 1);
    if limit == 0 {
        return;
    }
    if k == 1 {
        let bit = addr[0];
        if limit > 1 {
            leaf_fn(b, 1);
            b.ccx(en, bit, aux_s);
        }
        leaf_fn(b, 0);
        b.ccx(en, bit, aux_s);
        b.cx(en, aux_s);
        return;
    }
    assert!(anc.len() >= k);
    fn rec_rev<F: FnMut(&mut Builder, usize)>(
        b: &mut Builder,
        en: u16,
        addr: &[u16],
        anc: &[u16],
        aux_s: u16,
        level: usize,
        base: usize,
        limit: usize,
        leaf_fn: &mut F,
        guard: u16, paired: bool,
    ) {
        let k = addr.len();
        if base >= limit {
            return;
        }
        let bit_idx = k - 1 - level;
        let bit = addr[bit_idx];
        let parent = if level == 0 { en } else { anc[level - 1] };
        let cur = anc[level];
        let half = 1usize << bit_idx;
        if level + 1 == k {
            if base + 1 < limit {
                b.ccx(parent, bit, cur);
                leaf_fn(b, base + 1);
                if paired { b.cx(cur,aux_s); } else { b.ccx(guard, cur, aux_s); }
                b.cx(parent, cur);
                leaf_fn(b, base);
                if paired { b.cx(cur,aux_s); } else { b.ccx(guard, cur, aux_s); }
                b.cx(parent, cur);
                b.ccx(parent, bit, cur);
            } else {
                leaf_fn(b, base);
                b.x(bit);
                b.ccx(parent, bit, cur);
                if paired { b.cx(cur,aux_s); } else { b.ccx(guard, cur, aux_s); }
                b.ccx(parent, bit, cur);
                b.x(bit);
            }
        } else if base + half < limit {
            b.ccx(parent, bit, cur);
            rec_rev(b, en, addr, anc, aux_s, level + 1, base + half, limit, leaf_fn, guard, paired);
            b.cx(parent, cur);
            rec_rev(b, en, addr, anc, aux_s, level + 1, base, limit, leaf_fn, guard, paired);
            b.cx(parent, cur);
            b.ccx(parent, bit, cur);
        } else {
            b.x(bit);
            b.ccx(parent, bit, cur);
            rec_rev(b, en, addr, anc, aux_s, level + 1, base, limit, leaf_fn, guard, paired);
            b.ccx(parent, bit, cur);
            b.x(bit);
        }
    }
    rec_rev(b, en, addr, anc, aux_s, 0, 0, limit, leaf_fn, guard, paired);
}

/// Recursive Iron-Law-safe `sel_one_hot_cond_clean`: traverses `i = 0..limit`, invoking `leaf_fn(b, i, ind)`
/// where `ind === [addr == i]` when `en == 1` (and `leaf_fn` MUST control on `en` so arbitrary `ind` when
/// `en == 0` is a strict no-op). Fused 2-CCX internal nodes + 2-CCX leaf pairs (`~2*limit` CCX total)!
fn sel_one_hot_cond_clean<F>(
    b: &mut Builder,
    en: u16,
    addr: &[u16], // LSB-first!
    anc: &[u16],  // len >= addr.len() (or >= 0 when addr.len() == 1), clean 0 when en == 1
    limit: usize,
    leaf_fn: &mut F,
) where
    F: FnMut(&mut Builder, usize, u16),
{
    let k = addr.len();
    assert!(k >= 1);
    if limit == 0 {
        return;
    }
    if k == 1 {
        let bit = addr[0];
        b.x(bit);
        leaf_fn(b, 0, bit);
        b.x(bit);
        if limit > 1 {
            leaf_fn(b, 1, bit);
        }
        return;
    }
    assert!(anc.len() >= k);
    fn rec<F: FnMut(&mut Builder, usize, u16)>(
        b: &mut Builder,
        en: u16,
        addr: &[u16],
        anc: &[u16],
        level: usize,
        base: usize,
        limit: usize,
        leaf_fn: &mut F,
    ) {
        let k = addr.len();
        if base >= limit {
            return;
        }
        let bit_idx = k - 1 - level;
        let bit = addr[bit_idx];
        let parent = if level == 0 { en } else { anc[level - 1] };
        let cur = anc[level];
        let half = 1usize << bit_idx;
        if level + 1 == k {
            if base + 1 < limit {
                b.ccx(parent, bit, cur);
                b.cx(parent, cur);
                leaf_fn(b, base, cur);
                b.cx(parent, cur);
                leaf_fn(b, base + 1, cur);
                b.ccx(parent, bit, cur);
            } else {
                b.x(bit);
                b.ccx(parent, bit, cur);
                leaf_fn(b, base, cur);
                b.ccx(parent, bit, cur);
                b.x(bit);
            }
        } else if base + half < limit {
            b.ccx(parent, bit, cur);
            b.cx(parent, cur);
            rec(b, en, addr, anc, level + 1, base, limit, leaf_fn);
            b.cx(parent, cur);
            rec(b, en, addr, anc, level + 1, base + half, limit, leaf_fn);
            b.ccx(parent, bit, cur);
        } else {
            b.x(bit);
            b.ccx(parent, bit, cur);
            rec(b, en, addr, anc, level + 1, base, limit, leaf_fn);
            b.ccx(parent, bit, cur);
            b.x(bit);
        }
    }
    rec(b, en, addr, anc, 0, 0, limit, leaf_fn);
}

/// Computes `acc[0..m_len] <- (-P * X) mod M` into a CLEAN `acc = 0^{m_len}` (for BOTH odd and even `M = 2^t * M_odd`, `1 <= M < 2^{m_len}`!),
/// leaving `M` and `X` restored identically and `fire = 0 -> 0`!
/// Works for ANY `X` (`X.len()` bits, e.g., `B`, `B+1`, or `n`)!
fn horner_neg_p_mod_m_clean_acc(
    b: &mut Builder,
    en: Option<u16>,
    acc: &[u16],
    x_reg: &[u16],
    m_reg: &[u16],
    prime: &PrimeSpec,
    fire: u16,
    all_wires: &[u16],
) {
    horner_with_wrap(b, en, acc, x_reg, m_reg, prime, fire, all_wires, None);
}

// Block-Horner low-part decomposition of `C * x mod 2^L` (`L in {255, 256}`) for secp256k1
// `C = 1 + 2^4 - 2^6 + 2^10 + 2^32`. Every write starts at `lo + s >= hi`, strictly above all
// still-unread source bits `< hi`.
fn low_blocks_len(x_len: usize) -> Vec<(usize, usize, usize, bool)> {
    assert!(x_len >= 33);
    let mut parts = Vec::new();
    for (s, neg) in [(4usize, false), (6, true), (10, false), (32, false)] {
        let mut hi = x_len - s;
        while hi != 0 {
            let lo = hi.saturating_sub(s);
            parts.push((hi, lo, s, neg));
            hi = lo;
        }
    }
    // Every write starts above all still unread source bits.
    parts.sort_unstable_by(|a, b| b.cmp(a));
    parts
}

fn block_horner_len(
    b: &mut Builder,
    x: &[u16],
    fire: u16,
    wrap: u16,
    en: &[u16],
    all: &[u16],
    unit: impl Fn(&mut Builder, &[u16]),
    mut double: impl FnMut(&mut Builder, u16),
) {
    let x_len = x.len();
    assert!(x_len == 255 || x_len == 256);
    let blocks = low_blocks_len(x_len);
    let pool = disjoint_pool(all, &[x, en, &[fire, wrap]]);
    assert!(pool.len() >= x_len);
    let mut controls = en.to_vec();
    controls.push(wrap);
    let step_no_ov = |b: &mut Builder, (hi, lo, s, neg): (usize, usize, usize, bool)| {
        let start = lo + s;
        assert!(hi <= start);
        b.ttk_asym_add_sub(&x[lo..hi], &x[start..], 0, neg, fire, None, &pool);
    };
    let step_add_with_wrap = |b: &mut Builder, src_s: &[u16], dst: &[u16]| {
        let use_m = src_s.len();
        let dst_lo = &dst[..use_m];
        let dst_hi = &dst[use_m..];
        if dst_hi.is_empty() {
            b.ttk_add(src_s, dst_lo, Some(wrap));
            return;
        }
        b.ttk_add(src_s, dst_lo, Some(fire));
        let mut cc = Vec::with_capacity(dst_hi.len() + 1);
        cc.push(fire);
        cc.extend_from_slice(dst_hi);
        b.mcx_dirty(&cc, wrap, &pool);
        b.inc_dirty(&[fire], dst_hi, None, &pool);
        b.ttk_lt(&[], dst_lo, src_s, fire, &pool);
    };
    let uncompute_add_wrap = |b: &mut Builder, src_s: &[u16], dst: &[u16]| {
        let use_m = src_s.len();
        let dst_lo = &dst[..use_m];
        let dst_hi = &dst[use_m..];
        if dst_hi.is_empty() {
            b.ttk_lt(&[], dst_lo, src_s, wrap, &pool);
            return;
        }
        b.ttk_lt(&[], dst_lo, src_s, fire, &pool);
        b.zero_test(&[fire], dst_hi, wrap, &pool);
        b.ttk_lt(&[], dst_lo, src_s, fire, &pool);
    };
    for &part in &blocks {
        assert!(!b.spare && wrap < 627);
        let (hi, lo, s, neg) = part;
        let start = lo + s;
        assert!(hi <= start);
        let src_s = &x[lo..hi];
        let dst = &x[start..];
        if neg {
            b.xs(dst);
            step_add_with_wrap(b, src_s, dst);
            b.xs(dst);
        } else {
            step_add_with_wrap(b, src_s, dst);
        }
        // Subtract a carry or add a borrow. Inactive sectors may have
        // arbitrary wrap, so every correction must retain the enable.
        if neg { unit(b, &controls); } else { b.reverse(|b| unit(b, &controls)); }
        // Direct post-add/sub overflow uncompute (`16*d` vs `40*d` CCX; Iron-Law safe on arbitrary `wrap`!).
        if neg {
            b.xs(dst);
            uncompute_add_wrap(b, src_s, dst);
            b.xs(dst);
        } else {
            uncompute_add_wrap(b, src_s, dst);
        }
    }
    // (H - sum(wrap) - 1)*2^L + !low + 1. Undo x before CRT.
    b.reverse(|b| unit(b, en));
    b.xs(x);
    for &bit in x.iter().rev() { double(b, bit); }
    b.xs(x);
    #[cfg(test)]
    let omit_p1 = HORNER_OMIT_PLUS1_MUTANT.load(std::sync::atomic::Ordering::Relaxed);
    #[cfg(not(test))]
    let omit_p1 = false;
    if !omit_p1 {
        unit(b, en);
    }
    for &part in blocks.iter().rev() {
        b.reverse(|b| step_no_ov(b, part));
    }
}

fn horner_with_wrap(
    b: &mut Builder,
    en: Option<u16>,
    acc: &[u16],
    x_reg: &[u16],
    m_reg: &[u16],
    prime: &PrimeSpec,
    fire: u16,
    all_wires: &[u16],
    wrap: Option<u16>,
) {
    horner_with_wrap_impl(b, en, acc, x_reg, m_reg, prime, fire, all_wires, wrap, false, false, false);
}

// S6 uses the full, unguarded H4 on an initially zero accumulator.
// For t=ctz(r)>=8, leave eight low zeros in the modulus and divide
// both words by 2^(t-8). The low accumulator byte now stores
// the shift and a flag below every arithmetic update. For t<8 the
// address is unused and these wires retain their normal payload.
// z is a 33-bit dirty extension. Compute C*x + z*2^n on
// (x,z,out) modulo 2^(n+34). The last output XORs the wrap.
// Multiply the low n bits by C and add the spill to the high word.
// Each block first adds its 2^32 term, then handles 977 locally.
// The first ten high bits fit the local spill. To propagate their
// overflow, let d change to d' = d XOR overflow. On a suffix
// complemented by the original d, adding d'-d adds the overflow
// after decoding. Restore d and replay only the low product.
fn blocks_c_624(b:&mut Builder,dst:&[u16],n:usize,all:&[u16]) {
    let pad=disjoint_pool(all,&[dst]);
    let d=pad[0];
    // Larger low blocks amortize propagation across longer suffixes.
    let plan:&[usize]=match n {
        127 if dst.len()==127=>&[2,2,3,2,32,14,14,18,18,22],
        256=>&[10,14,14,18,18,22,22,22,26,30,30,30],
        255=>&[10,14,14,18,18,21,22,22,26,30,30,30],
        254=>&[10,10,10,14,14,18,18,22,22,26,30,30,30],
        _=>&[],
    };
    let mut widths=plan.iter().copied();
    let mut stop=n;
    while stop>0 {
        let width=widths.next().unwrap_or(if stop<=32 {stop}else{24});
        let start=stop-width;
        let a=&dst[start..];
        if a.len()>32 {
            let hi=&a[32..];
            let w=hi.len().min(width);
            let ext=&pad[..hi.len()-w];
            b.ttk_add(&[&a[..w],ext].concat(),hi,None);
            b.ttk_sub(ext,&hi[w..],None);
        }
        let low=&a[..a.len().min(width+10)];
        let high=&a[low.len()..];
        let mul=|b:&mut Builder,x:&[u16]| {
            let mut pieces=vec![(4,2,4,0)];
            for i in (6..width+4).step_by(4) {pieces.push((i,(width+4-i).min(4),4,6));}
            pieces.push((width+4,2,0,6));
            for i in (10..width+10).step_by(10){pieces.push((i,(width+10-i).min(10),10,0));}
            pieces.sort_unstable();
            for (i,w,plus,minus) in pieces.into_iter().rev() {
                if i>=x.len(){continue;}
                let w=w.min(x.len()-i);
                let ext=&pad[1..1+x.len()-i-w];
                let add=|b:&mut Builder,h:usize| {
                    if h==0 {b.ttk_add(ext,&x[i+w..],None);}
                    else {b.ttk_add(&[&x[i-h..i-h+w],ext].concat(),&x[i..],None);}
                };
                add(b,plus);
                b.reverse(|b|add(b,minus));
            }
        };
        if !high.is_empty() {
            let tmp=[low,&[d]].concat();
            for &q in high {b.cx(d,q);}
            b.ttk_sub(&pad[..high.len()],high,None);
            mul(b,&tmp);
            b.ttk_add(&pad[..high.len()],high,None);
            b.reverse(|b|mul(b,&tmp));
            for &q in high {b.cx(d,q);}
        }
        mul(b,low);
        stop=start;
    }
}

fn extend_c_624(b:&mut Builder,x:&[u16],z:&[u16],out:Option<u16>,all:&[u16]) {
    let n=x.len();
    let dst=[x,z,&out.into_iter().collect::<Vec<_>>()].concat();
    blocks_c_624(b,&dst,n,all);
}

fn short_naf_624(
    b: &mut Builder, a: &[u16], x: &[u16], r: &[u16], _p: &PrimeSpec,
    f: u16, all: &[u16], _negate: impl Fn(&mut Builder), stream: Option<bool>, empty:bool,
) {
    let pool = disjoint_pool(all,&[a,r,&[f]]);
    let tag = &a[1..8];
    let enter = |b: &mut Builder| {
        let steps: Vec<_> = r[8..].iter().enumerate().map(|(i,&q)| {
            let out = (0..7).filter(|j| (i>>j)&1 != 0).map(|j| tag[j]).collect();
            (q,None,out)
        }).collect();
        first_match_624(b,all,&[],&r[..8],&steps);
        b.zero_test(&[],&r[..8],a[0],&pool);
        // a[0] may hold payload for odd r. Gate the rotations
        // separately so that no odd payload is used as an enable.
        b.zero_test(&[],&r[..8],f,&pool);
        b.barrel_rot_right(&[f],&r[8..],tag,&pool);
        b.barrel_rot_right(&[f],&a[8..],tag,&pool);
        b.zero_test(&[],&r[..8],f,&pool);
    };
    let digit = |b: &mut Builder, bit: Option<u16>| {
        // When r is odd the first swap deposits the clean input
        // in a[0]. Otherwise a[0] holds the persistent skip flag.
        b.cswap(r[0],f,a[0]);
        b.x(a[0]);
        for &q in tag { b.cswap(a[0],f,q); }
        b.x(a[0]);
        for &q in &a[8..] { b.swap(f,q); }
        if let Some(q) = bit { first_bit_624(b,&r[..9],&a[..9],true,&[q],f,&pool); }
        reduce_624(b,r,a,f);
        b.x(f);
        if let Some(q) = bit { b.cx(q,f); }
        first_bit_624(b,&r[..9],&a[..9],false,&[],f,&pool);
    };
    enter(b);
    if let Some(inverse) = stream {
        // S7a also starts and ends with multiples of 2^ctz(r).
        if inverse {
            b.reverse(|b| { for _ in x { digit(b,None); } });
        } else {
            for &q in x.iter().rev() { digit(b,Some(q)); }
        }
        b.reverse(enter);
        return;
    }
    // Accumulate -X with the normal low-zero alignment.
    if empty {
        // From zero a forward Horner pass followed by one modular
        // negation produces -X. Remove the low tag for the negation.
        for &q in x.iter().rev() { digit(b,Some(q)); }
        b.reverse(enter);
        b.zero_test(&[],a,f,&pool);b.x(f);
        b.xs(r);b.ttk_ctrl_add(&[f],r,a,None,&pool);b.xs(r);
        for &bit in a {b.cx(f,bit);}
        b.x(f);b.zero_test(&[],a,f,&pool);
        enter(b);
    } else {
        for &q in x { b.reverse(|b| digit(b,Some(q))); }
        for _ in x { digit(b,None); }
    }
    let ext=disjoint_pool(all,&[x,r,a,&[f]]);
    let z=&ext[..33];
    for &q in z { b.reverse(|b| digit(b,Some(q))); }
    b.reverse(|b| digit(b,None));
    // Inject the 34th bit of z+floor(C*X/2^256) into the
    // first shifted unit. Recover this carry in f after reduction.
    b.cswap(r[0],f,a[0]);
    b.x(a[0]);
    for &q in tag { b.cswap(a[0],f,q); }
    b.x(a[0]);
    for &q in &a[8..] { b.swap(f,q); }
    let d=ext[33];
    let inject=|b:&mut Builder| first_bit_624(b,&r[..9],&a[..9],true,&[d],f,&pool);
    inject(b);
    extend_c_624(b,x,z,Some(d),all);
    inject(b);
    reduce_624(b,r,a,f);
    b.x(f);
    first_bit_624(b,&r[..9],&a[..9],false,&[],f,&pool);
    // d ^= carry and f ^= carry, with (x,z) still multiplied.
    b.reverse(|b| extend_c_624(b,x,z,Some(d),all));
    extend_c_624(b,x,z,Some(f),all);
    for &q in z.iter().rev().chain(x.iter().rev()) { digit(b,Some(q)); }
    b.reverse(|b| extend_c_624(b,x,z,None,all));
    b.reverse(enter);
}

// Final S3b band. The leading modulus bit is also the enable.
// Supply its arithmetic copy in f while retaining the real control.
// The accumulator and f start zero on this band. A shift by t-8 for
// t>8 vacates the high arithmetic bit and leaves eight tag positions.
fn terminal_naf_624(
    b: &mut Builder, a: &[u16], x: &[u16], r: &[u16], _p: &PrimeSpec,
    f: u16, all: &[u16], _negate: impl Fn(&mut Builder),
) {
    let en = r[127];
    let tag = &a[1..8];
    let pool = disjoint_pool(all, &[a, r, &[f]]);
    let enter = |b: &mut Builder| {
        let steps: Vec<_> = (9..128).map(|i| {
            let out = (0..7).filter(|j| ((i-8)>>j)&1 != 0).map(|j| tag[j]).collect();
            (r[i], None, out)
        }).collect();
        first_match_624(b, all, &[], &r[..9], &steps);
        b.zero_test(&[], &r[..9], a[0], &pool);
        b.zero_test(&[en], &r[..9], f, &pool);
        let mut word = r[8..127].to_vec();
        word.push(f);
        // Neither barrel reads the other's word. Hold !r[0]
        // across both guarded shifts, including the implicit top slot.
        b.x(r[0]);
        b.barrel_rot_right(&[r[0],a[0]],&word,tag,&pool);
        b.barrel_rot_right(&[r[0],a[0]],&a[8..],tag,&pool);
        b.x(r[0]);
    };
    let bit = |b: &mut Builder, q: u16| {
        b.cswap(r[0], f, a[0]);
        b.x(a[0]);
        for &v in tag { b.cswap(a[0], f, v); }
        b.x(a[0]);
        for &v in &a[8..] { b.swap(f, v); }
        first_bit_624(b, &r[..9], &a[..9], true, &[en,q], f, &pool);
        // The low bit of an even modulus never changes the low
        // accumulator bit in a subtraction. With an odd modulus the
        // temporary top correction is disabled on both sides.
        b.x(r[0]);
        b.ccx(r[0], a[0], en);
        b.x(r[0]);
        reduce_624(b, r, a, f);
        b.x(r[0]);
        b.ccx(r[0], a[0], en);
        b.x(r[0]);
        b.x(f);
        b.ccx(en, q, f);
        first_bit_624(b, &r[..9], &a[..9], false, &[], f, &pool);
    };
    // Each complete sweep starts and ends in the ordinary
    // coordinates. With en clear all data-dependent taps are off.
    // Successive inverse/forward sweeps cancel on arbitrary loans.
    let ext=disjoint_pool(all,&[r,a,x,&[f]]);
    let z=&ext[..33];
    let d=ext[33];
    enter(b);
    for &q in x { b.reverse(|b| bit(b,q)); }
    b.reverse(enter);
    for _ in 0..256 {
        double_mod_even_m_fused(b, &[en], a, r, None, f, all);
    }
    // Disabled doubles leave f fixed, adding f*r modulo 2^128.
    // Repay all 256 at once in the upper 120 bits.
    b.x(en);
    b.ttk_ctrl_sub(&[en,f], &r[..120], &a[8..], None, &pool);
    b.x(en);
    enter(b);
    for &q in z { b.reverse(|b| bit(b,q)); }
    let carry_digit = |b:&mut Builder, high:bool| {
        b.cswap(r[0], f, a[0]);
        b.x(a[0]);
        for &v in tag { b.cswap(a[0], f, v); }
        b.x(a[0]);
        for &v in &a[8..] { b.swap(f, v); }
        if high {
            let inject=|b:&mut Builder| first_bit_624(b,&r[..9],&a[..9],true,&[en,d],f,&pool);
            inject(b);
            extend_c_624(b,x,z,Some(d),all);
            inject(b);
        }
        b.x(r[0]);
        b.ccx(r[0], a[0], en);
        b.x(r[0]);
        reduce_624(b, r, a, f);
        b.x(r[0]);
        b.ccx(r[0], a[0], en);
        b.x(r[0]);
        b.x(f);
        if high {
            b.ccx(en,d,f);
            b.reverse(|b| extend_c_624(b,x,z,Some(d),all));
            b.ccx(en,d,f);
            extend_c_624(b,x,z,None,all);
        }
        first_bit_624(b, &r[..9], &a[..9], false, &[], f, &pool);
    };
    b.reverse(|b| carry_digit(b,false));
    carry_digit(b,true);
    for &q in z.iter().rev().chain(x.iter().rev()) { bit(b,q); }
    b.reverse(|b| extend_c_624(b,x,z,None,all));
    b.reverse(enter);
}

fn horner_with_wrap_impl(
    b: &mut Builder,
    en: Option<u16>,
    acc: &[u16],
    x_reg: &[u16],
    m_reg: &[u16],
    prime: &PrimeSpec,
    fire: u16,
    all_wires: &[u16],
    wrap: Option<u16>,
    force_straight_512: bool,
    terminal: bool,
    empty: bool,
) {
    let m_len = m_reg.len();
    let x_len = x_reg.len();
    assert_eq!(acc.len(), m_len);
    let en_v: Vec<u16> = en.into_iter().collect();

    // Compute `+P * X = (+2^B - C) * X` FIRST (folding +2^B and +C into double_mod_even_m_zero_lo_bit),
    // then negate ONCE at the end! (Cheaper than eval_neg_p_alt when dec_dirty is present!)
    let mut terms: Vec<(usize, bool)> = Vec::with_capacity(prime.c_naf.len() + 1);
    terms.push((prime.b_bits, false)); // +2^B
    for &(sh, is_neg) in &prime.c_naf {
        terms.push((sh, !is_neg)); // -C
    }
    let max_j = prime.b_bits + x_len;

    // 1. NAF Horner -> acc = 2^t * ((-P * X) mod M_odd) (with acc[0..t] === 0^t!)
    let negate_acc = |b: &mut Builder| {
        let pool_n = disjoint_pool(all_wires, &[acc, m_reg, &[fire], &en_v]);
        b.mcx_dirty(&en_v, fire, &pool_n);
        b.zero_test(&en_v, acc, fire, &pool_n);
        for &q in acc { b.cx(fire, q); }
        b.ttk_ctrl_add(&[fire], m_reg, acc, None, &pool_n);
        b.inc_dirty(&[fire], acc, None, &pool_n);
        b.zero_test(&en_v, acc, fire, &pool_n);
        b.mcx_dirty(&en_v, fire, &pool_n);
    };
    if terminal && b.opt627 && is_secp_c_naf(prime) {
        assert!(m_len == 128 && x_len == 255 && en == Some(m_reg[127]) && wrap.is_none());
        terminal_naf_624(b, acc, x_reg, m_reg, prime, fire, all_wires, negate_acc);
    } else if b.opt627 && wrap.is_none() && !force_straight_512 && en.is_none()
        && m_len==128 && x_len==256 && is_secp_c_naf(prime) {
        short_naf_624(b,acc,x_reg,m_reg,prime,fire,all_wires,negate_acc,None,empty);
    } else if b.opt627 && wrap.is_none() && !force_straight_512 && m_len >= 2 {
        eval_neg_p_alt(
            b,
            x_reg,
            prime,
            |b, bi, is_inv| {
                if is_inv {
                    b.reverse(|b| double_mod_even_m_fused(b, &en_v, acc, m_reg, bi, fire, all_wires));
                } else {
                    double_mod_even_m_fused(b, &en_v, acc, m_reg, bi, fire, all_wires);
                }
            },
            negate_acc,
        );
    } else {
        let stop = if wrap.is_some() { x_len } else { 0 };
        for j in (stop..max_j).rev() {
            let mut folded_idx: Option<usize> = None;
            let mut folded_bit: Option<u16> = None;
            for (idx, &(sh, is_neg)) in terms.iter().enumerate() {
                if !is_neg && j >= sh && j - sh < x_len {
                    folded_idx = Some(idx);
                    folded_bit = Some(x_reg[j - sh]);
                    break;
                }
            }
            if force_straight_512 && b.opt627 && m_len >= 2 {
                double_mod_even_m_fused(b, &en_v, acc, m_reg, folded_bit, fire, all_wires);
            } else {
                double_mod_even_m_zero_lo_bit(b, &en_v, acc, m_reg, folded_bit, fire, all_wires);
            }
            for (idx, &(sh, is_neg)) in terms.iter().enumerate() {
                if Some(idx) == folded_idx { continue; }
                if j >= sh && j - sh < x_len {
                    let mut cc = Vec::with_capacity(2);
                    if let Some(e) = en { cc.push(e); }
                    let xj = x_reg[j - sh];
                    if en != Some(xj) { cc.push(xj); }
                    if is_neg {
                        sub_2t_mod_even_m(b, &cc, acc, m_reg, fire, all_wires);
                    } else {
                        add_2t_mod_even_m(b, &cc, acc, m_reg, fire, all_wires);
                    }
                }
            }
        }
        if let Some(w) = wrap {
            assert!((m_len == 127 || m_len == 128 || m_len == 129) && (x_len == 255 || x_len == 256) && !b.spare);
            assert!(is_secp_c_naf(prime));
            block_horner_len(b, x_reg, fire, w, &en_v, all_wires,
                |b, c| add_2t_mod_even_m(b, c, acc, m_reg, fire, all_wires),
                |b, bit| double_mod_even_m_zero_lo_bit(b, &en_v, acc, m_reg, Some(bit), fire, all_wires));
        }
        // Negate once: acc <- (M - acc) mod M = 2^t * ((-P * X) mod M_odd)!
        negate_acc(b);
    }

    // 2. Compute W_lo = (-P * X) mod 2^{m_len - 1} = (C * X) mod 2^{m_len - 1} IN-PLACE on X[0..m_len - 1]!
    let w_lo = m_len.saturating_sub(1);
    assert!(x_len >= w_lo, "horner_neg_p expects x_len={} >= m_len - 1={}", x_len, w_lo);
    let x_lo = &x_reg[..w_lo];
    let pool_x = disjoint_pool(all_wires, &[x_lo]);
    if w_lo > 0 {
        mul_c_inplace_mod2m(b, x_lo, &prime.c_naf, &pool_x);
    }

    // 3. Divide out 2^t & subtract W_lo for j = 0 .. m_len - 2 via fused `reverse(double_mod_even_m_zero_lo_bit)`!
    if m_len >= 2 {
        let acc_hi = &acc[1..m_len];
        let m_hi = &m_reg[1..m_len];
        if let Some(w) = wrap {
            if let Some(e) = en {
                // `w` is clean |0> whenever `e == 1`, arbitrary dirty when `e == 0`.
                // Maintain monotonic `w ^= e & [m_reg[0..=j] == 0]` gated on `e` (Iron-Law safe!).
                b.cx(e, w);
                b.ccx(e, m_reg[0], w);
                for j in 0..m_len - 1 {
                    if j > 0 {
                        let pool_z = disjoint_pool(all_wires, &[&m_reg[0..=j], &[e, w]]);
                        b.zero_test(&[e, m_reg[j]], &m_reg[0..j], w, &pool_z);
                    }
                    b.reverse(|b| double_mod_even_m_zero_lo_bit(b, &[e, w], acc_hi, m_hi, Some(x_lo[j]), fire, all_wires));
                }
                let pool_z = disjoint_pool(all_wires, &[&m_reg[0..m_len - 1], &[e, w]]);
                b.zero_test(&[e], &m_reg[0..m_len - 1], w, &pool_z);
            } else {
                // `en.is_none()` and `w` is guaranteed clean |0> on 100% of sectors after Step 1.
                // Maintain monotonic `w = [m_reg[0..=j] == 0]` in a single pass -> 1-ctrl `double_mod_even_m_fused`!
                b.x(w);
                b.cx(m_reg[0], w);
                for j in 0..m_len - 1 {
                    if j > 0 {
                        let pool_z = disjoint_pool(all_wires, &[&m_reg[0..=j], &[w]]);
                        b.zero_test(&[m_reg[j]], &m_reg[0..j], w, &pool_z);
                    }
                    b.reverse(|b| double_mod_even_m_zero_lo_bit(b, &[w], acc_hi, m_hi, Some(x_lo[j]), fire, all_wires));
                }
                let pool_z = disjoint_pool(all_wires, &[&m_reg[0..m_len - 1], &[w]]);
                b.zero_test(&[], &m_reg[0..m_len - 1], w, &pool_z);
            }
        } else {
            for j in 0..m_len - 1 {
                let pool_z = disjoint_pool(all_wires, &[&m_reg[0..=j], &[acc[0]], &en_v]);
                // Carry the prefix through the loop. It changes only
                // at the first one after the initial zero test.
                if j==0 {
                    b.zero_test(&en_v,&m_reg[..1],acc[0],&pool_z);
                } else {
                    let mut c = en_v.clone();
                    c.push(m_reg[j]);
                    if b.opt627 && m_len==128 && (terminal || en.is_none()) {
                        b.prefix_zero_624(&c,&m_reg[..j],acc[0],fire);
                    } else {b.zero_test(&c,&m_reg[..j],acc[0],&pool_z);}
                }
                b.x(m_reg[0]);
                // Iron Law: include `en` in ctl2 so arbitrary acc[0] when en==0 is a strict no-op!
                let mut ctl2 = Vec::with_capacity(3);
                if let Some(e) = en { ctl2.push(e); }
                ctl2.push(m_reg[0]);
                ctl2.push(acc[0]);
                // At step j only t>j can fire. Omit the common
                // zero suffix of the operands, retaining at least 8 bits.
                let skip = if b.opt627 && m_len==128 && (en.is_none() || terminal) {
                    j.min(119)
                } else { 0 };
                b.reverse(|b| double_mod_even_m_zero_lo_bit(b, &ctl2, &acc_hi[skip..], &m_hi[skip..], Some(x_lo[j]), fire, all_wires));
                b.x(m_reg[0]);
                if j+2==m_len {
                    b.zero_test(&en_v,&m_reg[..=j],acc[0],&pool_z);
                }
            }
        }
    }

    // 4. Copy W_lo = x_lo[0..t] into acc[0..t] (which is 0^t!) controlled on en, via M[i+1] ^ (M-1)[i+1]!
    if m_len >= 2 && en == Some(m_reg[m_len - 1]) {
        // en == m_reg[m_len - 1] (top bit === 1 when active): decrement ONLY m_lo = m_reg[..m_len - 1]
        // so `en` is never modified, then handle i = m_len - 2 (`t == m_len - 1` <=> `m_lo == 0`) directly!
        let e = en.unwrap();
        let m_lo = &m_reg[..m_len - 1];
        let pool_cp = disjoint_pool(all_wires, &[acc, m_reg, x_lo, &[e]]);
        let copy_mask = |b: &mut Builder| {
            for i in 0..m_len - 2 {
                b.mcx_dirty(&[e, m_lo[i + 1], x_lo[i]], acc[i], &pool_cp);
            }
        };
        copy_mask(b);
        b.dec_dirty(&[], m_lo, None, &pool_cp);
        copy_mask(b);
        b.inc_dirty(&[], m_lo, None, &pool_cp);
        b.zero_test(&[e, x_lo[m_len - 2]], m_lo, acc[m_len - 2], &pool_cp);
    } else {
        let pool_cp = disjoint_pool(all_wires, &[acc, m_reg, x_lo, &en_v]);
        let copy_mask = |b: &mut Builder| {
            for i in 0..w_lo {
                let mut cc = Vec::with_capacity(3);
                if let Some(e) = en { cc.push(e); }
                cc.push(m_reg[i + 1]);
                cc.push(x_lo[i]);
                b.mcx_dirty(&cc, acc[i], &pool_cp);
            }
        };
        copy_mask(b);
        b.dec_dirty(&[], m_reg, None, &pool_cp);
        copy_mask(b);
        b.inc_dirty(&[], m_reg, None, &pool_cp);
    }

    // 5. Restore X[0..w_lo] by exact reverse of mul_c_inplace_mod2m!
    if w_lo > 0 {
        b.reverse(|b| mul_c_inplace_mod2m(b, x_lo, &prime.c_naf, &pool_x));
    }
}

/// Stage 3b helper: compute `W_raw = (-P * Z_exact) mod r'` into clean `L_rev[0..k_fin]` (preserving `L_rev[k_fin..=n] = rev(g)`!)
/// ONLY when `r' >= 3` (`R_rev[0..n] = r'`, `R_rev[n] = 0`).
/// Uses clean `r_rev[n]` (`en_clean`) and `fire` (`0 -> 0`).
fn stage3b_horner_w_preserving_g(
    b: &mut Builder,
    r_rev: &[u16], // len n + 1 (R_rev[n] == 0!)
    l_rev: &[u16], // len n + 1 ([0^{k_fin} | rev(g)])
    y: &[u16],     // len B (Z_exact)
    prime: &PrimeSpec,
    fire: u16,
    all_wires: &[u16],
) {
    let n = r_rev.len() - 1;
    let en_clean = r_rev[n]; // Guaranteed clean 0!

    // Case r' == 3 (`kv == 2`, R_rev[0]==1 && R_rev[1]==1 && R_rev[2..n]==0):
    {
        let pool_e = disjoint_pool(all_wires, &[&r_rev[0..n], &[en_clean]]);
        b.zero_test(&[r_rev[0], r_rev[1]], &r_rev[2..n], en_clean, &pool_e);
        horner_neg_p_mod_m_clean_acc(
            b,
            Some(en_clean),
            &l_rev[..2],
            y,
            &r_rev[..2],
            prime,
            fire,
            all_wires,
        );
        b.zero_test(&[r_rev[0], r_rev[1]], &r_rev[2..n], en_clean, &pool_e);
    }

    if n <= 11 {
        for kv in 3..=n {
            let pool_e = disjoint_pool(all_wires, &[&r_rev[kv - 1..n], &[en_clean]]);
            b.xs(&r_rev[kv..n]);
            b.mcx_dirty(&r_rev[kv - 1..n], en_clean, &pool_e);
            b.xs(&r_rev[kv..n]);
            horner_neg_p_mod_m_clean_acc(
                b,
                Some(en_clean),
                &l_rev[..kv],
                y,
                &r_rev[..kv],
                prime,
                fire,
                all_wires,
            );
            b.xs(&r_rev[kv..n]);
            b.mcx_dirty(&r_rev[kv - 1..n], en_clean, &pool_e);
            b.xs(&r_rev[kv..n]);
        }
    } else if n <= 20 {
        let r3_lo = n - 8;
        horner_neg_p_preserving_g_rotated(b, 3, r3_lo - 1, r_rev, l_rev, y, prime, fire, all_wires);
        horner_neg_p_preserving_g_dyn(b, r3_lo, n, false, r_rev, l_rev, y, prime, fire, all_wires);
    } else {
        // Regime 2 (`3 <= k_fin <= n - 23`): rotated `r' << sh` with `sh_eff = ctz(r_rot)` + FULL 7-bit clean tree (23 clean top bits -> ZERO dec_dirty in Step 4!!)!
        // Regime 2b (`n - 22 <= k_fin <= n - 10`): rotated with 4-bit sh_reg + 4-bit clean tree (10 clean top bits)!
        // Regime 3 (`n - 9 <= k_fin <= n`): dyn [n-9..=n-1] + k_fin == n!
        if n >= 64 {
            horner_neg_p_preserving_g_rotated(b, 3, n - 23, r_rev, l_rev, y, prime, fire, all_wires);
            horner_neg_p_preserving_g_rotated(b, n - 22, n - 10, r_rev, l_rev, y, prime, fire, all_wires);
            horner_neg_p_preserving_g_dyn(b, n - 9, n, false, r_rev, l_rev, y, prime, fire, all_wires);
        } else {
            let r3_lo = n - 8;
            horner_neg_p_preserving_g_rotated(b, 3, r3_lo - 1, r_rev, l_rev, y, prime, fire, all_wires);
            horner_neg_p_preserving_g_dyn(b, r3_lo, n, false, r_rev, l_rev, y, prime, fire, all_wires);
        }
    }
}

/// Aligned `R_rot = r' << sh` single-pass `rev(g)`-preserving `W = (-P * Z_exact) mod r'` for Regime 2 (`3 <= k_fin <= n - 9`)!
/// Stores `sh = m - k_fin` (`m = k_hi = n - 9`) in `r_rev[n - sh_bits..n]`, using `r_rev[n - 8]` (`aux_s`) and `r_rev[n - 9]` (`en_j`),
/// barrel-rotates `r_rev[0..m]` and `l_rev[0..m]` LEFT by `sh` so top bit is FIXED at `m - 1`.
fn horner_neg_p_preserving_g_rotated(
    b: &mut Builder,
    k_lo: usize,
    k_hi: usize,
    r_rev: &[u16], // len n + 1 (R_rev[n] == 0!)
    l_rev: &[u16], // len n + 1 ([0^{k_fin} | rev(g)])
    y: &[u16],     // len B (Z_exact)
    prime: &PrimeSpec,
    fire: u16,
    all_wires: &[u16],
) {
    horner_neg_p_preserving_g_rotated_impl(b, k_lo, k_hi, r_rev, l_rev, y, prime, fire, all_wires, false, None);
}

#[allow(clippy::too_many_arguments)]
// Evaluate the same one-hot dot product even for dirty selector
// ancillas. At a sibling pair with parent P, address bit t and
// borrowed bit D the sum is P*(x0 ^ t*(x0 ^ x1)) ^ D*(x0 ^ x1).
// All pairs at a level have the same D. Collect their differences
// once and undo the folds after the top read.
fn tree_dot_624(
    b: &mut Builder, parent: u16, addr: &[u16], tree: &[u16], x: &[u16],
    controls: &[u16], out: u16, pool: &[u16],
) {
    let height = addr.len();
    let read = |b: &mut Builder, p: u16, q: u16| {
        let mut cc = controls.to_vec();
        if !cc.contains(&p) { cc.push(p); }
        cc.push(q);
        b.mcx_dirty(&cc,out,pool);
    };
    if x.len() == 1 << height {
        let fold = |b: &mut Builder| {
            for j in 0..height {
                let h = 1 << j;
                for i in (0..x.len()).step_by(2*h) {
                    b.cx(x[i],x[i+h]);
                    b.ccx(addr[j],x[i+h],x[i]);
                    if i != 0 { b.cx(x[i+h],x[h]); }
                }
            }
        };
        fold(b);
        for j in 0..height { read(b,tree[height-1-j],x[1<<j]); }
        read(b,parent,x[0]);
        b.reverse(fold);
    } else {
        let j = height-1;
        let cur = tree[0];
        let half = 1 << j;
        b.ccx(parent,addr[j],cur);
        b.cx(parent,cur);
        tree_dot_624(b,cur,&addr[..j],&tree[1..],&x[..half.min(x.len())],controls,out,pool);
        b.cx(parent,cur);
        if x.len() > half {
            tree_dot_624(b,cur,&addr[..j],&tree[1..],&x[half..],controls,out,pool);
        }
        b.ccx(parent,addr[j],cur);
    }
}

fn horner_neg_p_preserving_g_rotated_impl(
    b: &mut Builder,
    k_lo: usize,
    k_hi: usize,
    r_rev: &[u16], // len n + 1 (R_rev[n] == 0!)
    l_rev: &[u16], // len n + 1 ([0^{k_fin} | rev(g)])
    y: &[u16],     // len B (Z_exact, or 254 when z254_wire.is_some())
    prime: &PrimeSpec,
    fire: u16,
    all_wires: &[u16],
    fire_cond_on_en: bool,
    z254_wire: Option<u16>,
) {
    let n = r_rev.len() - 1;
    let m = k_hi;
    assert!(k_lo >= 3 && k_lo <= k_hi && k_hi <= n - 9);
    let max_sh = m - k_lo;
    let sh_bits = ((max_sh + 1).next_power_of_two().trailing_zeros() as usize).max(1);
    let extra_fire = usize::from(fire_cond_on_en) + usize::from(z254_wire.is_some());
    assert!(sh_bits <= 7 && m + 2 + sh_bits + extra_fire <= n, "n={} m={} sh_bits={}", n, m, sh_bits);

    let en = r_rev[n];         // clean 0!
    let en_j = r_rev[m];       // r_rev[k_hi], guaranteed 0 when en == 1!
    let aux_s = r_rev[m + 1];  // guaranteed 0 when en == 1!
    let sh_reg = &r_rev[n - sh_bits..n]; // guaranteed 0^{sh_bits} when en == 1!
    let eff_bits = (m.next_power_of_two().trailing_zeros() as usize).max(1);
    let eff_cfg: Option<(&[u16], &[u16])> = if m + 2 + sh_bits + extra_fire + 2 * eff_bits <= n {
        // Enough clean top bits for BOTH `sh_eff = ctz(r_rot)` AND `tree_anc` (ZERO dec_dirty in Step 4!!)!
        Some((&r_rev[m + 2..m + 2 + eff_bits], &r_rev[m + 2 + eff_bits..m + 2 + 2 * eff_bits]))
    } else {
        None
    };
    let tree_anc: Option<&[u16]> = if let Some((_, ta)) = eff_cfg {
        Some(&ta[..sh_bits])
    } else if m + 2 + extra_fire + 2 * sh_bits <= n {
        Some(&r_rev[m + 2..m + 2 + sh_bits])
    } else {
        None
    };
    let r_rot = &r_rev[0..m];
    let l_rot = &l_rev[0..m];
    if fire_cond_on_en {
        assert!(!r_rot.contains(&fire) && !sh_reg.contains(&fire) && fire != en && fire != en_j && fire != aux_s);
        if let Some((sr, et)) = eff_cfg { assert!(!sr.contains(&fire) && !et.contains(&fire)); }
        if let Some(ta) = tree_anc { assert!(!ta.contains(&fire)); }
    }
    let y_eff_vec: Vec<u16> = if let Some(z254) = z254_wire {
        assert_eq!(y.len(), 254);
        assert!(!r_rot.contains(&z254) && !sh_reg.contains(&z254) && z254 != fire && z254 != en && z254 != en_j && z254 != aux_s);
        if let Some((sr, et)) = eff_cfg { assert!(!sr.contains(&z254) && !et.contains(&z254)); }
        if let Some(ta) = tree_anc { assert!(!ta.contains(&z254)); }
        let mut v = Vec::with_capacity(255);
        v.extend_from_slice(y);
        v.push(z254);
        v
    } else {
        y.to_vec()
    };
    let y_step4: &[u16] = &y_eff_vec;

    // 1. Compute en = [k_lo <= k_fin <= k_hi]
    let toggle_en = |b: &mut Builder| {
        let p1 = disjoint_pool(all_wires, &[&r_rev[k_hi..n], &[en]]);
        b.zero_test(&[], &r_rev[k_hi..n], en, &p1);
        let p2 = disjoint_pool(all_wires, &[&r_rev[k_lo - 1..n], &[en]]);
        b.zero_test(&[], &r_rev[k_lo - 1..n], en, &p2);
    };
    let toggle_z254 = |b: &mut Builder| {
        if let Some(z254) = z254_wire {
            let steps: Vec<_> = (k_lo..=k_hi).rev().map(|kv|
                (r_rev[kv-1], Some(l_rev[kv-1]), vec![z254])).collect();
            first_match_624(b, all_wires, &[en], &l_rev[k_hi..=n], &steps);
        }
    };
    toggle_en(b);
    toggle_z254(b);

    // 2. Compute sh = m - k_fin (0..=max_sh) into sh_reg controlled on en
    let toggle_sh_reg = |b: &mut Builder| {
        let word: Vec<_> = r_rot[k_lo-1..].iter().rev().copied().collect();
        address_624(b, all_wires, en, fire, sh_reg, fire_cond_on_en, &word, |i| i);
    };
    toggle_sh_reg(b);

    // 3. Barrel-rotate r_rot and l_rot LEFT by sh (controlled on en)
    {
        let pool_r = disjoint_pool(all_wires, &[r_rot, sh_reg, &[en, fire]]);
        let pool_l = disjoint_pool(all_wires, &[l_rot, sh_reg, &[en, fire]]);
        if fire_cond_on_en {
            b.barrel_rot_left(&[en], r_rot, sh_reg, &pool_r);
            b.barrel_rot_left(&[en], l_rot, sh_reg, &pool_l);
        } else {
            b.barrel_rot_left_clean(en, r_rot, sh_reg, fire, &pool_r);
            b.barrel_rot_left_clean(en, l_rot, sh_reg, fire, &pool_l);
        }
    }

    // Helper: toggle `r_rot` between `r_rot_orig` and `r_rot_orig - 2^{sh}` via 2 fast barrel rotations!
    let r_rot_sub_2sh = |b: &mut Builder, is_sub: bool, tmp_clean: u16| {
        let pool_r = disjoint_pool(all_wires, &[r_rot, sh_reg, &[en, tmp_clean]]);
        if fire_cond_on_en {
            b.barrel_rot_right(&[en], r_rot, sh_reg, &pool_r);
        } else {
            b.barrel_rot_right_clean(en, r_rot, sh_reg, tmp_clean, &pool_r);
        }
        if is_sub {
            b.dec_dirty(&[en], r_rot, None, &pool_r);
        } else {
            b.inc_dirty(&[en], r_rot, None, &pool_r);
        }
        if fire_cond_on_en {
            b.barrel_rot_left(&[en], r_rot, sh_reg, &pool_r);
        } else {
            b.barrel_rot_left_clean(en, r_rot, sh_reg, tmp_clean, &pool_r);
        }
    };

    // Helper: toggle `en_j ^= en & PARITY(l_rot[0..sh])` (constant across Step 4 Horner loop -> kills ALL barrel rots in double_rot!).
    let toggle_parity_g = |b: &mut Builder| {
        if max_sh > 0 {
            let pool_eq = disjoint_pool(all_wires, &[sh_reg, &[en, aux_s]]);
            // aux_s starts 0 (when en==1); flip to 1 for i < sh using running-prefix eq_const!
            b.cx(en, aux_s);
            for i in 0..max_sh {
                b.eq_const(&[en], sh_reg, i, aux_s, &pool_eq);
                let pool_p = disjoint_pool(all_wires, &[&[en, aux_s, l_rot[i], en_j]]);
                b.mcx_dirty(&[en, aux_s, l_rot[i]], en_j, &pool_p);
            }
            b.eq_const(&[en], sh_reg, max_sh, aux_s, &pool_eq);
            // Now aux_s === 0 (when en==1) and untouched (when en==0)!
        }
    };

    // eval_neg_p_alt runs three inverse/forward sweep pairs for
    // this NAF. On en=0, retain the guards on all data injections,
    // but allow a fixed permutation F on a bit step. The intervening
    // zero steps and negations are identities there, so each pair
    // acts as F^(-len) followed by F^len, including on dirty loans.
    // Multi-control repayment steps still require individual guards.
    let paired_624 = (eff_cfg.is_none() || !five_horner_on() || b.spare)
        && b.opt627 && fire_cond_on_en && n==128
        && y_step4.len()==255 && is_secp_c_naf(prime);
    let merged = n == 128 && k_lo == 3 && m == 116 && paired_624;
    // Walk a three-bit subtree per octet. Its root checks the high
    // nibble, using the normalized leading one as temporary storage.
    // On a matched sweep, arbitrary off-band selector paths cancel.
    let octets = |b: &mut Builder, ctrls: &[u16], paired: bool| {
        let root = r_rot[m-1];
        let tree = [if ctrls.len()>1 {r_rev[120]} else {en_j}, r_rev[m+2]];
        let pool = disjoint_pool(all_wires, &[r_rot,l_rot,sh_reg,ctrls,&tree,&[aux_s,fire,en]]);
        let leaf = |b: &mut Builder, i: usize| {
            if i < m {
                if paired { b.cswap(aux_s,fire,l_rot[i]); }
                else {
                    b.cx(fire,l_rot[i]);
                    let mut cc = ctrls.to_vec();
                    cc.extend_from_slice(&[aux_s,l_rot[i]]);
                    b.mcx_dirty(&cc,fire,&pool);
                    b.cx(fire,l_rot[i]);
                }
            }
        };
        b.x(root);
        let stop = (max_sh+8)/8;
        let high = &sh_reg[3..];
        b.eq_const(&[],high,0,root,&pool);
        for block in 0..stop {
            let node = |b: &mut Builder, a: u16, bit: u16, t: u16| {
                b.ccx(a,bit,t);
                b.cx(a,t);
            };
            node(b,root,sh_reg[2],tree[0]);
            for j in 0..2 {
                node(b,tree[0],sh_reg[1],tree[1]);
                for k in 0..2 {
                    let i = block*8 + j*4 + k*2;
                    b.ccx(tree[1],sh_reg[0],aux_s);
                    b.cx(tree[1],aux_s);
                    leaf(b,i);
                    b.ccx(tree[1],sh_reg[0],aux_s);
                    leaf(b,i+1);
                    if k == 0 { b.cx(tree[0],tree[1]); }
                }
                b.ccx(tree[0],sh_reg[1],tree[1]);
                if j == 0 { b.cx(root,tree[0]); }
            }
            b.ccx(root,sh_reg[2],tree[0]);
            if block+1 < stop {
                // The XOR of two neighboring equalities tests three
                // affine bits. Drop the low bit after eliminating it
                // from all the other changing positions.
                let d = block ^ (block+1);
                let transform = |b: &mut Builder| {
                    for j in 1..4 {
                        if (d>>j)&1 != 0 { b.cx(high[0],high[j]); }
                    }
                };
                transform(b);
                let even = block + (block&1);
                b.eq_const(&[],&high[1..],even>>1,root,&pool);
                transform(b);
            }
        }
        b.eq_const(&[],high,stop-1,root,&pool);
        b.x(root);
        // Fifteen roots contribute the leading-bit offset once.
        // Every two leaves XOR exactly one parent into the selector.
        b.cx(root,aux_s);
        b.eq_const(&[],high,15,aux_s,&pool);
    };
    // Aligned `double_rot_bit(ctrls, bit_in, parity_g)` (ctrls MUST include `en`!):
    let double_rot_bit = |b: &mut Builder, ctrls: &[u16], bit_in: Option<u16>, parity_g: Option<u16>| {
        let paired = paired_624 && ctrls == [en] && bit_in.is_some();
        let mut cc_b: Vec<u16> = Vec::with_capacity(ctrls.len() + 1);
        cc_b.extend_from_slice(ctrls);
        if let Some(bi) = bit_in {
            if !cc_b.contains(&bi) { cc_b.push(bi); }
        }
        let pool_m = disjoint_pool(all_wires, &[r_rot, l_rot, sh_reg, &[fire, aux_s], &cc_b]);
        // (a) Shift l_rot[sh..m] LEFT by 1 into fire using clean sel tree (or running-prefix eq_const)!
        if merged {
            octets(b,ctrls,paired);
        } else {
            if max_sh > 0 {
                if let Some(anc) = tree_anc {
                    let mut leaf = |b: &mut Builder, i: usize| {
                        if paired { b.cswap(aux_s,fire,l_rot[i]); return; }
                        let pool_sw = disjoint_pool(all_wires, &[ctrls, sh_reg, anc, &[aux_s, fire, l_rot[i]]]);
                        b.cx(fire, l_rot[i]);
                        let mut cc = Vec::with_capacity(ctrls.len() + 2);
                        cc.extend_from_slice(ctrls); cc.push(aux_s); cc.push(l_rot[i]);
                        b.mcx_dirty(&cc, fire, &pool_sw);
                        b.cx(fire, l_rot[i]);
                    };
                    sel_prefix_cond_clean_mode(b, en, sh_reg, anc, aux_s, max_sh, &mut leaf,true);
                    prefix_total_624(b,en,sh_reg,anc,aux_s,max_sh,en,true);
                    let pool_eq = disjoint_pool(all_wires, &[sh_reg, &[en, aux_s]]);
                    b.eq_const(&[en], sh_reg, max_sh, aux_s, &pool_eq);
                    b.cx(en, aux_s);
                } else {
                    let pool_eq = disjoint_pool(all_wires, &[sh_reg, &[en, aux_s]]);
                    for i in 0..max_sh {
                        b.eq_const(&[en], sh_reg, i, aux_s, &pool_eq);
                        let pool_sw = disjoint_pool(all_wires, &[ctrls, &[aux_s, fire, l_rot[i]]]);
                        b.cx(fire, l_rot[i]);
                        let mut cc = Vec::with_capacity(ctrls.len() + 2);
                        cc.extend_from_slice(ctrls); cc.push(aux_s); cc.push(l_rot[i]);
                        b.mcx_dirty(&cc, fire, &pool_sw);
                        b.cx(fire, l_rot[i]);
                    }
                    b.eq_const(&[en], sh_reg, max_sh, aux_s, &pool_eq);
                    b.cx(en, aux_s);
                }
            }
            for i in max_sh..m {
                if paired {
                    b.swap(fire,l_rot[i]);
                } else if ctrls.len() == 1 {
                    b.cswap(ctrls[0], fire, l_rot[i]);
                } else {
                    let pool_sw = disjoint_pool(all_wires, &[ctrls, &[fire, l_rot[i]]]);
                    b.cx(fire, l_rot[i]);
                    let mut cc = Vec::with_capacity(ctrls.len() + 1);
                    cc.extend_from_slice(ctrls); cc.push(l_rot[i]);
                    b.mcx_dirty(&cc, fire, &pool_sw);
                    b.cx(fire, l_rot[i]);
                }
            }
        }
        if b.opt627 {
            assert!(
                pool_m.len() >= m + ctrls.len(),
                "double_rot_bit opt627 pool short: have={} need={}",
                pool_m.len(),
                m + ctrls.len()
            );
            let pool_rest = &pool_m[..];
            if bit_in.is_some() {
                first_bit_624(b, r_rot, l_rot, true, &cc_b, fire, pool_rest);
            }
            // (b) Subtract r_rot from (l_rot, fire) & conditional add-back (r_rot[0..sh]==0 => rev(g) untouched!)
            if paired {
                reduce_624(b,r_rot,l_rot,fire);
            } else if fire_cond_on_en && ctrls == [en] {
                gated_reduce_624(b, r_rot, l_rot, fire, en, pool_rest);
            } else {
                b.ttk_ctrl_sub(ctrls, r_rot, l_rot, Some(fire), pool_rest);
                if fire_cond_on_en {
                    b.ttk_ctrl_add(&[en, fire], r_rot, l_rot, None, pool_rest);
                } else {
                    b.ttk_ctrl_add(&[fire], r_rot, l_rot, None, pool_rest);
                }
            }
            // (c) Uncompute fire via all(ctrls) & (1 ^ bit_in ^ l_rot[sh + t]) directly (ZERO parity_g, ZERO barrel rots!)
            b.mcx_dirty(ctrls, fire, pool_rest);
            if bit_in.is_some() {
                b.mcx_dirty(&cc_b, fire, pool_rest);
            }
            first_bit_624(b, r_rot, l_rot, false, ctrls, fire, pool_rest);
        } else {
            // (a.5) If bit_in: XOR all(cc_b) into l_rot[sh + t] (leaves l_rot[0..sh] = rev(g) 100% untouched!)
            if bit_in.is_some() {
                let xor_t = |b: &mut Builder| {
                    for i in 0..m - 1 { b.cx(r_rot[i + 1], r_rot[i]); }
                    b.xor_ctrl_reg(&cc_b, r_rot, l_rot, &pool_m);
                    for i in (0..m - 1).rev() { b.cx(r_rot[i + 1], r_rot[i]); }
                };
                xor_t(b);
                b.dec_dirty(&[], r_rot, None, &pool_m);
                xor_t(b);
                b.inc_dirty(&[], r_rot, None, &pool_m);
            }
            // (b) Subtract r_rot from (l_rot, fire) & conditional add-back (r_rot[0..sh]==0 => rev(g) untouched!)
            b.ttk_ctrl_sub(ctrls, r_rot, l_rot, Some(fire), &pool_m);
            if fire_cond_on_en {
                b.ttk_ctrl_add(&[en, fire], r_rot, l_rot, None, &pool_m);
            } else {
                b.ttk_ctrl_add(&[fire], r_rot, l_rot, None, &pool_m);
            }
            // (c) Uncompute fire via all(ctrls) & (1 ^ l_rot[sh + t] ^ bit_in)!
            b.mcx_dirty(ctrls, fire, &pool_m);
            if bit_in.is_some() {
                b.mcx_dirty(&cc_b, fire, &pool_m);
            }
            if let Some(pg) = parity_g {
                // ZERO barrel rotations + single-dirty-d xor_dot (`4m` CCX vs `8m` CCX)!
                let d = pool_m[0];
                let pool_d = &pool_m[1..];
                let mut cc_f = Vec::with_capacity(ctrls.len() + 1);
                cc_f.extend_from_slice(ctrls); cc_f.push(d);
                for i in 0..m { b.ccx(r_rot[i], l_rot[i], d); }
                b.dec_dirty(&[], r_rot, None, pool_d);
                for i in 0..m { b.ccx(r_rot[i], l_rot[i], d); }
                b.mcx_dirty(&cc_f, fire, pool_d);
                for i in 0..m { b.ccx(r_rot[i], l_rot[i], d); }
                b.inc_dirty(&[], r_rot, None, pool_d);
                for i in 0..m { b.ccx(r_rot[i], l_rot[i], d); }
                b.mcx_dirty(&cc_f, fire, pool_d);
                let mut cc_p = Vec::with_capacity(ctrls.len() + 1);
                cc_p.extend_from_slice(ctrls);
                cc_p.push(pg);
                let pool_p = disjoint_pool(all_wires, &[&cc_p, &[fire]]);
                b.mcx_dirty(&cc_p, fire, &pool_p);
            } else {
                let xor_dot = |b: &mut Builder| {
                    for i in 0..m {
                        let mut cc = Vec::with_capacity(ctrls.len() + 2);
                        cc.extend_from_slice(ctrls); cc.push(r_rot[i]); cc.push(l_rot[i]);
                        let pool_c = disjoint_pool(all_wires, &[&cc, &[fire]]);
                        b.mcx_dirty(&cc, fire, &pool_c);
                    }
                };
                xor_dot(b);
                b.cswap(en, fire, aux_s);
                r_rot_sub_2sh(b, true, fire);
                b.cswap(en, fire, aux_s);
                xor_dot(b);
                r_rot_sub_2sh(b, false, fire);
            }
        }
    };

    // 4. Alternating A_fwd / A_inv NAF Horner -> `l_rot[sh..m] = 2^t * ((-P * Z_exact) mod r'_odd)` (ZERO add_2t_rot calls!)
    let negate_rot = |b: &mut Builder| {
        let pool_m = disjoint_pool(all_wires, &[r_rot, l_rot, &[en, fire, aux_s]]);
        let toggle_nonzero = |b: &mut Builder| {
            b.cx(en, fire);
            b.ttk_ctrl_sub(&[en], r_rot, l_rot, Some(fire), &pool_m);
            b.cswap(en, fire, aux_s);
            r_rot_sub_2sh(b, true, fire);
            b.cswap(en, fire, aux_s);
            b.ttk_ctrl_add(&[en], r_rot, l_rot, Some(fire), &pool_m);
            b.ttk_ctrl_sub(&[en], r_rot, l_rot, None, &pool_m);
            b.cswap(en, fire, aux_s);
            r_rot_sub_2sh(b, false, fire);
            b.cswap(en, fire, aux_s);
            b.ttk_ctrl_add(&[en], r_rot, l_rot, None, &pool_m);
        };
        toggle_nonzero(b);
        if max_sh > 0 {
            let pool_eq = disjoint_pool(all_wires, &[sh_reg, &[en, aux_s]]);
            for i in 0..max_sh {
                b.eq_const(&[en], sh_reg, i, aux_s, &pool_eq);
                if fire_cond_on_en {
                    let pool_c = disjoint_pool(all_wires, &[&[en, fire, aux_s, l_rot[i]]]);
                    b.mcx_dirty(&[en, fire, aux_s], l_rot[i], &pool_c);
                } else {
                    b.ccx(fire, aux_s, l_rot[i]);
                }
            }
            b.eq_const(&[en], sh_reg, max_sh, aux_s, &pool_eq);
            b.cx(en, aux_s);
        }
        if fire_cond_on_en {
            for i in max_sh..m { b.ccx(en, fire, l_rot[i]); }
            b.ttk_ctrl_add(&[en, fire], r_rot, l_rot, None, &pool_m);
        } else {
            for i in max_sh..m { b.cx(fire, l_rot[i]); }
            b.ttk_ctrl_add(&[fire], r_rot, l_rot, None, &pool_m);
        }
        {
            let pool_l = disjoint_pool(all_wires, &[l_rot, sh_reg, &[en, fire]]);
            b.barrel_rot_right(&[en], l_rot, sh_reg, &pool_l);
            if fire_cond_on_en {
                b.inc_dirty(&[en, fire], l_rot, None, &pool_l);
            } else {
                b.inc_dirty(&[fire], l_rot, None, &pool_l);
            }
            b.barrel_rot_left(&[en], l_rot, sh_reg, &pool_l);
        }
        toggle_nonzero(b);
    };
    let toggle_sh_eff = |b: &mut Builder, sh_eff_reg: &[u16]| {
        address_624(b, all_wires, en, fire, sh_eff_reg, fire_cond_on_en, r_rot, |i| i);
    };
    let double_rot_eff_ctrl = |b: &mut Builder, sh_eff_reg: &[u16], eff_tree: &[u16], ctrls: &[u16], bit_in: Option<u16>| {
        let paired = paired_624 && ctrls == [en] && bit_in.is_some();
        let mut cc_b: Vec<u16> = Vec::with_capacity(ctrls.len() + 1);
        cc_b.extend_from_slice(ctrls);
        if let Some(bi) = bit_in {
            if !cc_b.contains(&bi) { cc_b.push(bi); }
        }
        let pool_m = disjoint_pool(all_wires, &[r_rot, l_rot, sh_eff_reg, eff_tree, &[en, fire, aux_s], &cc_b]);
        if let Some(bi) = bit_in {
            if ctrls.len() == 1 {
                b.ccx(ctrls[0], bi, fire);
            } else {
                b.mcx_dirty(&cc_b, fire, &pool_m);
            }
        }
        let mut leaf_sw = |b: &mut Builder, i: usize| {
            if paired { b.cswap(aux_s,fire,l_rot[i]); return; }
            let pool_sw = disjoint_pool(all_wires, &[ctrls, sh_eff_reg, eff_tree, &[en, aux_s, fire, l_rot[i]]]);
            b.cx(fire, l_rot[i]);
            let mut cc = Vec::with_capacity(ctrls.len() + 2);
            cc.extend_from_slice(ctrls); cc.push(aux_s); cc.push(l_rot[i]);
            b.mcx_dirty(&cc, fire, &pool_sw);
            b.cx(fire, l_rot[i]);
        };
        sel_prefix_cond_clean_mode(b, en, sh_eff_reg, eff_tree, aux_s, m, &mut leaf_sw,true);
        prefix_total_624(b,en,sh_eff_reg,eff_tree,aux_s,m,en,true);
        b.cx(en, aux_s);
        if paired {
            reduce_624(b,r_rot,l_rot,fire);
        } else if fire_cond_on_en && ctrls == [en] {
            gated_reduce_624(b, r_rot, l_rot, fire, en, &pool_m);
        } else {
            b.ttk_ctrl_sub(ctrls, r_rot, l_rot, Some(fire), &pool_m);
            if fire_cond_on_en {
                b.ttk_ctrl_add(&[en, fire], r_rot, l_rot, None, &pool_m);
            } else {
                b.ttk_ctrl_add(&[fire], r_rot, l_rot, None, &pool_m);
            }
        }
        if ctrls.len() == 1 {
            b.cx(ctrls[0], fire);
        } else {
            b.mcx_dirty(ctrls, fire, &pool_m);
        }
        if let Some(bi) = bit_in {
            if ctrls.len() == 1 {
                b.ccx(ctrls[0], bi, fire);
            } else {
                b.mcx_dirty(&cc_b, fire, &pool_m);
            }
        }
        tree_dot_624(b,en,sh_eff_reg,eff_tree,l_rot,if paired { &[] } else { ctrls },fire,&pool_m);
    };
    let mut keep_sh_eff = false;
    if merged {
        // Split a whole-word shift at ell = ctz(r_rot). The low
        // payload rotates on its own, and the arithmetic upper word
        // receives the input bit. A matched pair cancels its payload
        // rotations. Only the intervening zero steps leave an offset.
        let pool = disjoint_pool(all_wires, &[l_rot, r_rot, &[fire, en, en_j, aux_s]]);
        let step = |b: &mut Builder, input: Option<u16>| {
            if let Some(q) = input {
                b.ccx(en, q, fire);
                for &v in l_rot { b.swap(fire, v); }
            } else {
                for &v in l_rot { b.cswap(en, fire, v); }
            }
            let route = |b: &mut Builder| {
                for i in (1..m-1).rev() {
                    // Negative-control Fredkin via the bit difference.
                    let (u,v) = (l_rot[i],l_rot[i+1]);
                    b.cx(u,v);
                    b.cx(v,u);
                    b.ccx(r_rot[i],v,u);
                    b.cx(u,v);
                }
            };
            route(b);
            b.x(r_rot[0]);
            if input.is_some() {
                b.cswap(r_rot[0], l_rot[0], l_rot[1]);
            } else {
                b.cx(l_rot[0], l_rot[1]);
                b.mcx_dirty(&[en, r_rot[0], l_rot[1]], l_rot[0], &pool);
                b.cx(l_rot[0], l_rot[1]);
            }
            b.x(r_rot[0]);
            b.reverse(route);
            if let Some(q) = input {
                reduce_624(b, r_rot, l_rot, fire);
                b.x(fire);
                b.ccx(en, q, fire);
                first_bit_624(b, r_rot, l_rot, false, &[], fire, &pool);
            } else {
                gated_reduce_624(b, r_rot, l_rot, fire, en, &pool);
                b.cx(en, fire);
                first_bit_624(b, r_rot, l_rot, false, &[en], fire, &pool);
            }
        };
        // fire, en_j and aux_s are clear on the selected arm.
        // Off-arm all prefix preparations cancel around guarded rotations.
        let restore = |b: &mut Builder, count: isize| {
            for start in (0..m).step_by(10) {
                b.prefix_zero_624(&[], &r_rot[..start], en_j, fire);
                for i in start..(start+10).min(m) {
                    if i < 2 || count%(i as isize) == 0 { continue; }
                    b.prefix_zero_624(&[en_j,r_rot[i]], &r_rot[start..i], aux_s, fire);
                    b.rot_right(&[en,aux_s], &l_rot[..i], count.rem_euclid(i as isize) as usize, &pool);
                    b.prefix_zero_624(&[en_j,r_rot[i]], &r_rot[start..i], aux_s, fire);
                }
                b.prefix_zero_624(&[], &r_rot[..start], en_j, fire);
            }
        };
        // Paired A^-1 / A sweeps. Include 34 extra positions for
        // a borrowed 33-bit prefix and its clean-on-band carry.
        let spare=disjoint_pool(all_wires,&[r_rev,l_rev,y_step4]);
        let z=&spare[..33];
        for &q in y_step4 { b.reverse(|b| step(b,Some(q))); }
        for _ in 0..256 { step(b,None); }
        for &q in z.iter().chain([&en_j]) { b.reverse(|b| step(b,Some(q))); }
        extend_c_624(b,y_step4,z,Some(en_j),all_wires);
        for &q in [&en_j].into_iter().chain(z.iter().rev()).chain(y_step4.iter().rev()) {
            step(b,Some(q));
        }
        b.reverse(|b| extend_c_624(b,y_step4,z,Some(en_j),all_wires));
        restore(b,256);
    } else if let Some((sh_eff_reg, eff_tree)) = eff_cfg {
        // FAST PATH: `sh_eff = ctz(r_rot) = sh + t` (0 <= sh_eff < m) -> ZERO dec_dirty/inc_dirty/xor_t/dot in Step 4!!
        let double_rot_eff = |b: &mut Builder, bit_in: Option<u16>| {
            double_rot_eff_ctrl(b, sh_eff_reg, eff_tree, &[en], bit_in);
        };
        toggle_sh_eff(b, sh_eff_reg);
        if b.opt627 && five_horner_on() && !b.spare && is_secp_c_naf(prime)
            && (y_step4.len() == 255 || y_step4.len() == 256)
        {
            // B4-08 (Site D, Regime 2): 5-Horner BLOCK_HORNER using clean `en_j = r_rev[m]` as wrap
            // and 0-barrel-rot `add_2t_rot_eff` (r_rot - 2^{sh_eff} == r_rot ^ (1 << sh_eff))!
            let add_2t_rot_eff = |b: &mut Builder, ctrls: &[u16]| {
                let pool_m = disjoint_pool(all_wires, &[r_rot, l_rot, sh_eff_reg, eff_tree, &[en, fire], ctrls]);
                let flip_r_lsb = |b: &mut Builder| {
                    let mut leaf_fl = |b: &mut Builder, i: usize, ind: u16| {
                        b.ccx(en, ind, r_rot[i]);
                    };
                    sel_one_hot_cond_clean(b, en, sh_eff_reg, eff_tree, m, &mut leaf_fl);
                };
                flip_r_lsb(b);
                b.ttk_ctrl_sub(ctrls, r_rot, l_rot, Some(fire), &pool_m);
                flip_r_lsb(b);
                if fire_cond_on_en {
                    b.ttk_ctrl_add(&[en, fire], r_rot, l_rot, None, &pool_m);
                } else {
                    b.ttk_ctrl_add(&[fire], r_rot, l_rot, None, &pool_m);
                }
                b.ttk_ctrl_sub(ctrls, r_rot, l_rot, None, &pool_m);
                flip_r_lsb(b);
                b.ttk_ctrl_add(ctrls, r_rot, l_rot, Some(fire), &pool_m);
                b.ttk_ctrl_sub(ctrls, r_rot, l_rot, None, &pool_m);
                flip_r_lsb(b);
                b.ttk_ctrl_add(ctrls, r_rot, l_rot, None, &pool_m);
            };
            let mut terms: Vec<(usize, bool)> = Vec::with_capacity(prime.c_naf.len() + 1);
            terms.push((prime.b_bits, false));
            for &(sh_c, is_neg) in &prime.c_naf { terms.push((sh_c, !is_neg)); }
            let b_bits = y_step4.len();
            for j in (b_bits..prime.b_bits + b_bits).rev() {
                let mut folded_idx: Option<usize> = None;
                let mut folded_bit: Option<u16> = None;
                for (idx, &(sh_c, is_neg)) in terms.iter().enumerate() {
                    if !is_neg && j >= sh_c && j - sh_c < b_bits {
                        folded_idx = Some(idx);
                        folded_bit = Some(y_step4[j - sh_c]);
                        break;
                    }
                }
                double_rot_eff(b, folded_bit);
                for (idx, &(sh_c, is_neg)) in terms.iter().enumerate() {
                    if Some(idx) == folded_idx { continue; }
                    if j >= sh_c && j - sh_c < b_bits {
                        let cc = [en, y_step4[j - sh_c]];
                        if is_neg { b.reverse(|b| add_2t_rot_eff(b, &cc)); }
                        else { add_2t_rot_eff(b, &cc); }
                    }
                }
            }
            block_horner_len(
                b, y_step4, fire, en_j, &[en], all_wires,
                |b, c| add_2t_rot_eff(b, c),
                |b, bit| double_rot_eff(b, Some(bit)),
            );
            negate_rot(b);
        } else {
            eval_neg_p_alt(
                b,
                y_step4,
                prime,
                |b, bit_in, is_inv| {
                    if is_inv {
                        b.reverse(|b| double_rot_eff(b, bit_in));
                    } else {
                        double_rot_eff(b, bit_in);
                    }
                },
                negate_rot,
            );
        }
        if sh_bits == eff_bits && m - 1 < (1usize << sh_bits) {
            keep_sh_eff = true;
        } else {
            toggle_sh_eff(b, sh_eff_reg);
        }
    } else if b.opt627 {
        if five_horner_on() && !b.spare && !fire_cond_on_en && is_secp_c_naf(prime)
            && (y_step4.len() == 255 || y_step4.len() == 256)
        {
            // B4-08 (Site D, Regime 2b): 5-Horner BLOCK_HORNER using clean `en_j = r_rev[m]` as wrap
            // and exact One-Subtraction `add_2t_rot`!
            let add_2t_rot = |b: &mut Builder, ctrls: &[u16]| {
                let pool_m = disjoint_pool(all_wires, &[r_rot, l_rot, &[fire, aux_s], ctrls]);
                b.mcx_dirty(ctrls, fire, &pool_m);
                for i in 0..m - 1 { b.ccx(fire, r_rot[i + 1], l_rot[i]); }
                b.dec_dirty(&[], r_rot, None, &pool_m);
                for i in 0..m - 1 { b.cx(r_rot[i + 1], r_rot[i]); }
                for i in 0..m { b.ccx(fire, r_rot[i], l_rot[i]); }
                for i in (0..m - 1).rev() { b.cx(r_rot[i + 1], r_rot[i]); }
                b.inc_dirty(&[], r_rot, None, &pool_m);
                b.cswap(en, fire, aux_s);
                r_rot_sub_2sh(b, true, fire);
                b.cswap(en, fire, aux_s);
                for i in 0..m { b.ccx(fire, r_rot[i], l_rot[i]); }
                b.mcx_dirty(ctrls, fire, &pool_m);
                b.ttk_ctrl_sub(ctrls, r_rot, l_rot, Some(fire), &pool_m);
                b.cswap(en, fire, aux_s);
                r_rot_sub_2sh(b, false, fire);
                b.cswap(en, fire, aux_s);
                b.ttk_ctrl_add(&[fire], r_rot, l_rot, None, &pool_m);
                b.mcx_dirty(ctrls, fire, &pool_m);
                b.ttk_ctrl_sub(ctrls, r_rot, l_rot, Some(fire), &pool_m);
                b.cswap(en, fire, aux_s);
                r_rot_sub_2sh(b, true, fire);
                b.cswap(en, fire, aux_s);
                b.ttk_ctrl_add(ctrls, r_rot, l_rot, Some(fire), &pool_m);
                b.ttk_ctrl_sub(ctrls, r_rot, l_rot, None, &pool_m);
                r_rot_sub_2sh(b, false, fire);
                b.ttk_ctrl_add(ctrls, r_rot, l_rot, None, &pool_m);
            };
            let mut terms: Vec<(usize, bool)> = Vec::with_capacity(prime.c_naf.len() + 1);
            terms.push((prime.b_bits, false));
            for &(sh_c, is_neg) in &prime.c_naf { terms.push((sh_c, !is_neg)); }
            let b_bits = y_step4.len();
            for j in (b_bits..prime.b_bits + b_bits).rev() {
                let mut folded_idx: Option<usize> = None;
                let mut folded_bit: Option<u16> = None;
                for (idx, &(sh_c, is_neg)) in terms.iter().enumerate() {
                    if !is_neg && j >= sh_c && j - sh_c < b_bits {
                        folded_idx = Some(idx);
                        folded_bit = Some(y_step4[j - sh_c]);
                        break;
                    }
                }
                double_rot_bit(b, &[en], folded_bit, None);
                for (idx, &(sh_c, is_neg)) in terms.iter().enumerate() {
                    if Some(idx) == folded_idx { continue; }
                    if j >= sh_c && j - sh_c < b_bits {
                        let cc = [en, y_step4[j - sh_c]];
                        if is_neg { b.reverse(|b| add_2t_rot(b, &cc)); }
                        else { add_2t_rot(b, &cc); }
                    }
                }
            }
            block_horner_len(
                b, y_step4, fire, en_j, &[en], all_wires,
                |b, c| add_2t_rot(b, c),
                |b, bit| double_rot_bit(b, &[en], Some(bit), None),
            );
            negate_rot(b);
        } else {
            eval_neg_p_alt(
                b,
                y_step4,
                prime,
                |b, bit_in, is_inv| {
                    if is_inv {
                        b.reverse(|b| double_rot_bit(b, &[en], bit_in, None));
                    } else {
                        double_rot_bit(b, &[en], bit_in, None);
                    }
                },
                negate_rot,
            );
        }
    } else {
        toggle_parity_g(b);
        eval_neg_p_alt(
            b,
            y_step4,
            prime,
            |b, bit_in, is_inv| {
                if is_inv {
                    b.reverse(|b| double_rot_bit(b, &[en], bit_in, Some(en_j)));
                } else {
                    double_rot_bit(b, &[en], bit_in, Some(en_j));
                }
            },
            negate_rot,
        );
        toggle_parity_g(b);
    }

    let clear_high = |b: &mut Builder| {
        // In the rotated coordinates the low sh bits and fixed high
        // suffix together are exactly the preserved g field.
        let _z = r_rev[120];
        let pool = disjoint_pool(all_wires,&[l_rev,r_rev]);
        b.barrel_rot_right(&[en],l_rot,sh_reg,&pool);
        b.barrel_rot_right(&[en],r_rot,sh_reg,&pool);
        toggle_z254(b);
        b.barrel_rot_left(&[en],r_rot,sh_reg,&pool);
        b.barrel_rot_left(&[en],l_rot,sh_reg,&pool);
    };
    if merged { clear_high(b); }
    // 5. W_lo = (C * Z_exact) mod 2^{m - 1} in-place on y[0..m - 1]
    let y_lo = &y[..m - 1];
    let pool_y = disjoint_pool(all_wires, &[y_lo]);
    mul_c_inplace_mod2m(b, y_lo, &prime.c_naf, &pool_y);

    // 6. Divide out 2^t & subtract W_lo for j = 0 .. m - 2!
    if merged {
        // Replace sh by t = ctz(r_rot) - sh. Only selected inputs
        // require a meaningful count. Undo the encoding in all cases.
        let pool = disjoint_pool(all_wires,&[r_rev,l_rev,y]);
        let count = |b: &mut Builder| {
            b.xs(sh_reg);
            b.inc_dirty(&[],sh_reg,None,&pool);
            for start in (0..m-1).step_by(10) {
                b.zero_test(&[],&r_rot[..start],aux_s,&pool);
                for j in start..(start+10).min(m-1) {
                    b.zero_test(&[aux_s],&r_rot[start..=j],en_j,&pool);
                    b.inc_dirty(&[en_j],sh_reg,None,&pool);
                    b.zero_test(&[aux_s],&r_rot[start..=j],en_j,&pool);
                }
                b.zero_test(&[],&r_rot[..start],aux_s,&pool);
            }
        };
        count(b);
        let ctrl=&[en,en_j];
        b.cx(en,en_j);
        for j in 0..m {
            b.eq_const(&[en],sh_reg,j,en_j,&pool);
            if j+1==m { break; }
            // Invert a split shift. Its independent low payload
            // rotates right by one on each of the t active digits.
            let q=y_lo[j];
            let loans=disjoint_pool(all_wires,&[r_rev,l_rev,&[q]]);
            b.reverse(|b| {
                b.mcx_dirty(&[en,en_j,q],fire,&loans);
                b.rot_left(ctrl,&[l_rot,&[fire]].concat(),1,&loans);
                let route = |b: &mut Builder| {
                    for i in (1..m-1).rev() {
                        let (u,v)=(l_rot[i],l_rot[i+1]);
                        b.cx(u,v); b.cx(v,u);
                        b.ccx(r_rot[i],v,u); b.cx(u,v);
                    }
                };
                route(b);
                b.x(r_rot[0]);
                b.cx(l_rot[0],l_rot[1]);
                b.mcx_dirty(&[en,en_j,r_rot[0],l_rot[1]],l_rot[0],&loans);
                b.cx(l_rot[0],l_rot[1]);
                b.x(r_rot[0]);
                b.reverse(route);
                b.ttk_ctrl_sub(ctrl,r_rot,l_rot,Some(fire),&loans);
                b.ttk_ctrl_add(&[en,fire],r_rot,l_rot,None,&loans);
                b.ccx(en,en_j,fire);
                b.mcx_dirty(&[en,en_j,q],fire,&loans);
                first_bit_624(b,r_rot,l_rot,false,ctrl,fire,&loans);
            });
        }
        // Restore the payload within its actual length, including
        // lengths zero and one for which the rotation is trivial.
        for start in (0..m).step_by(10) {
            b.zero_test(&[],&r_rot[..start],en_j,&pool);
            for i in start..(start+10).min(m) {
                if i<2 {continue;}
                b.zero_test(&[en_j,r_rot[i]],&r_rot[start..i],aux_s,&pool);
                b.barrel_rot_left(&[en,aux_s],&l_rot[..i],sh_reg,&pool);
                b.zero_test(&[en_j,r_rot[i]],&r_rot[start..i],aux_s,&pool);
            }
            b.zero_test(&[],&r_rot[..start],en_j,&pool);
        }
        b.reverse(count);
        b.barrel_rot_right(&[en],r_rot,sh_reg,&pool);
    } else if keep_sh_eff {
        let (sh_eff_reg, eff_tree) = eff_cfg.unwrap();
        // Zero-barrel-rot monotonic `en_j = en & [sh + j < sh_eff]` (`t = sh_eff - sh <= m - 1 < 2^{sh_bits}`)
        // paired with `double_rot_eff_ctrl` (ZERO barrel rots, ZERO `toggle_ctz_prefix`, ZERO 104-bit zero-tests)!
        let toggle_en_j_if_eq = |b: &mut Builder| {
            let pool_eq = disjoint_pool(all_wires, &[sh_reg, sh_eff_reg, &[en, en_j]]);
            for bit in 0..sh_bits { b.cx(sh_eff_reg[bit], sh_reg[bit]); }
            b.zero_test(&[en], sh_reg, en_j, &pool_eq);
            for bit in 0..sh_bits { b.cx(sh_eff_reg[bit], sh_reg[bit]); }
        };
        let pool_inc = disjoint_pool(all_wires, &[sh_reg, &[en]]);
        b.cx(en, en_j);
        for j in 0..m - 1 {
            toggle_en_j_if_eq(b);
            b.reverse(|b| double_rot_eff_ctrl(b, sh_eff_reg, eff_tree, &[en, en_j], Some(y_lo[j])));
            b.inc_dirty(&[en], sh_reg, None, &pool_inc);
        }
        toggle_en_j_if_eq(b);
        for bit in 0..sh_bits {
            if ((m - 1) >> bit) & 1 != 0 {
                let pool_d = disjoint_pool(all_wires, &[&sh_reg[bit..], &[en]]);
                b.dec_dirty(&[en], &sh_reg[bit..], None, &pool_d);
            }
        }
        toggle_sh_eff(b, sh_eff_reg);
    } else {
        // Monotonic `en_j = en & [r_unrot[0..=j] == 0]`: cuts barrel rotations in half (2/bit instead of 4/bit)
        // and leaves `r_rot` already un-rotated right by `sh` at Step 6 exit!
        let pool_rot = disjoint_pool(all_wires, &[r_rot, sh_reg, &[en, fire]]);
        // Paired changes of basis enclose only an enabled read.
        // Its disabled action is identity even for a dirty address.
        // The last rotation changes coordinates permanently.
        let guard: &[u16] = if merged { &[] } else { &[en] };
        let rot_r_right = |b: &mut Builder| {
            if fire_cond_on_en { b.barrel_rot_right(guard, r_rot, sh_reg, &pool_rot); }
            else { b.barrel_rot_right_clean(en, r_rot, sh_reg, fire, &pool_rot); }
        };
        let rot_r_left = |b: &mut Builder| {
            if fire_cond_on_en { b.barrel_rot_left(guard, r_rot, sh_reg, &pool_rot); }
            else { b.barrel_rot_left_clean(en, r_rot, sh_reg, fire, &pool_rot); }
        };
        rot_r_right(b);
        b.cx(en, en_j);
        b.ccx(en, r_rot[0], en_j);
        rot_r_left(b);
        for j in 0..m - 1 {
            if j > 0 {
                rot_r_right(b);
                let pool_z = disjoint_pool(all_wires, &[&r_rot[0..=j], &[en, en_j]]);
                b.zero_test(&[en, r_rot[j]], &r_rot[0..j], en_j, &pool_z);
                rot_r_left(b);
            }
            // Iron Law: include `en` so arbitrary en_j when en == 0 is a strict no-op!
            b.reverse(|b| double_rot_bit(b, &[en, en_j], Some(y_lo[j]), None));
        }
        if merged { b.barrel_rot_right(&[en],r_rot,sh_reg,&pool_rot); }
        else { rot_r_right(b); }
        let pool_z = disjoint_pool(all_wires, &[&r_rot[0..m - 1], &[en, en_j]]);
        b.zero_test(&[en], &r_rot[0..m - 1], en_j, &pool_z);
    }

    // 7. Un-rotate r_rot (if keep_sh_eff; already un-rotated in else branch!) and l_rot RIGHT by sh!
    {
        let pool_l = disjoint_pool(all_wires, &[l_rot, sh_reg, &[en, fire]]);
        if keep_sh_eff {
            let pool_r = disjoint_pool(all_wires, &[r_rot, sh_reg, &[en, fire]]);
            if fire_cond_on_en { b.barrel_rot_right(&[en], r_rot, sh_reg, &pool_r); }
            else { b.barrel_rot_right_clean(en, r_rot, sh_reg, fire, &pool_r); }
        }
        if fire_cond_on_en {
            b.barrel_rot_right(&[en], l_rot, sh_reg, &pool_l);
        } else {
            b.barrel_rot_right_clean(en, l_rot, sh_reg, fire, &pool_l);
        }
    }

    // 8. Copy y_lo[0..t] into l_rev[0..t] controlled on en!
    {
        let pool_cp = disjoint_pool(all_wires, &[l_rot, r_rot, y_lo, &[en]]);
        let copy_mask = |b: &mut Builder| {
            for i in 0..m - 1 {
                b.mcx_dirty(&[en, r_rot[i + 1], y_lo[i]], l_rot[i], &pool_cp);
            }
        };
        copy_mask(b);
        b.dec_dirty(&[en], r_rot, None, &pool_cp);
        copy_mask(b);
        b.inc_dirty(&[en], r_rot, None, &pool_cp);
    }

    // 9. Restore y_lo, sh_reg, z254, en!
    b.reverse(|b| mul_c_inplace_mod2m(b, y_lo, &prime.c_naf, &pool_y));
    toggle_sh_reg(b);
    if !merged { toggle_z254(b); }
    toggle_en(b);
}

/// Merged `k_lo..=n` (INCLUDING `k_fin == n`!) single-pass `rev(g)`-preserving `W = (-P * Z_exact) mod r'`
/// using `eval_neg_p_alt`, fused dirty `ctz(r')` prefix, and fused dirty `k_fin` suffix prefix!
fn horner_neg_p_preserving_g_dyn_opt627(
    b: &mut Builder,
    k_lo: usize,
    r_rev: &[u16], // len n + 1 (R_rev[n] == 0!)
    l_rev: &[u16], // len n + 1 ([0^{k_fin} | rev(g)])
    y: &[u16],     // len B (Z_exact)
    prime: &PrimeSpec,
    fire: u16,
    all_wires: &[u16],
) {
    horner_neg_p_preserving_g_dyn_opt627_impl(b, k_lo, r_rev.len() - 1, r_rev, l_rev, y, prime, fire, all_wires, false, None);
}

#[allow(clippy::too_many_arguments)]
fn horner_neg_p_preserving_g_dyn_opt627_impl(
    b: &mut Builder,
    k_lo: usize,
    k_hi: usize,
    r_rev: &[u16], // len n + 1 (R_rev[n] == 0!)
    l_rev: &[u16], // len n + 1 ([0^{k_fin} | rev(g)])
    y: &[u16],     // len B (Z_exact, or 254 when z254_wire.is_some())
    prime: &PrimeSpec,
    fire: u16,
    all_wires: &[u16],
    fire_cond_on_en: bool,
    z254_wire: Option<u16>,
) {
    let n = r_rev.len() - 1;
    let span = k_hi - k_lo;
    assert!(k_lo >= 2 && k_lo < k_hi && k_hi <= n);
    let en = r_rev[n]; // clean 0!
    let r_ext = &r_rev[..k_hi];     // len k_hi (disjoint from en = r_rev[n] and fire when k_hi < n!)
    let l_ext = &l_rev[..=k_hi];    // len k_hi + 1 (l_ext[k_hi] carries borrow/carry from bit k_hi-1!)
    if fire_cond_on_en {
        assert!(!r_ext.contains(&fire) && !l_ext.contains(&fire) && fire != en);
    }
    // In the 624-wire upper band there is room for a fire bit, but
    // no wire for Z[254]. Use a borrowed input for the predicate
    // on just the six high Horner digits. The tap is restored in place.
    let virtual_high = n == 128 && k_hi == 127 && y.len() == 254 && z254_wire.is_none();
    let y_eff_vec: Vec<u16> = if let Some(z254) = z254_wire {
        assert_eq!(y.len(), 254);
        assert!(!r_ext.contains(&z254) && !l_ext.contains(&z254) && z254 != fire && z254 != en);
        let mut v = Vec::with_capacity(255);
        v.extend_from_slice(y);
        v.push(z254);
        v
    } else {
        let mut v = y.to_vec();
        if virtual_high { v.push(en); } // marker, never a data bit
        v
    };
    let y_step1: &[u16] = &y_eff_vec;
    let toggle_z254 = |b: &mut Builder| {
        if let Some(z254) = z254_wire {
            for kv in k_lo..=k_hi {
                let mut z = Vec::with_capacity((k_hi - kv) + (n + 1 - kv));
                z.extend_from_slice(&r_rev[kv..k_hi]);
                z.extend_from_slice(&l_rev[kv..=n]);
                let pz = disjoint_pool(all_wires, &[&z, &[en, r_rev[kv - 1], z254]]);
                b.zero_test(&[en, r_rev[kv - 1]], &z, z254, &pz);
            }
        }
    };

    // Compute en = [k_lo <= k_fin <= k_hi]
    let toggle_en = |b: &mut Builder| {
        if k_hi == n {
            let p = disjoint_pool(all_wires, &[&r_rev[k_lo - 1..n], &[en]]);
            b.x(en);
            b.zero_test(&[], &r_rev[k_lo - 1..n], en, &p);
        } else {
            let p1 = disjoint_pool(all_wires, &[&r_rev[k_hi..n], &[en]]);
            b.zero_test(&[], &r_rev[k_hi..n], en, &p1);
            let p2 = disjoint_pool(all_wires, &[&r_rev[k_lo - 1..n], &[en]]);
            b.zero_test(&[], &r_rev[k_lo - 1..n], en, &p2);
        }
    };
    toggle_en(b);

    let toggle_high = |b: &mut Builder, tgt: u16| {
        for kv in k_lo..=k_hi {
            let mut z = r_rev[kv..k_hi].to_vec();
            z.extend_from_slice(&l_rev[kv..=n]);
            let pool = disjoint_pool(all_wires, &[&z, &[en, r_rev[kv - 1], tgt]]);
            b.zero_test(&[en, r_rev[kv - 1]], &z, tgt, &pool);
        }
    };
    // In a matched sweep with t>=19, store the shift, marker
    // and up to ten g bits below bit 18. The modulus and remainder
    // now have a zero at bit 126. Use a temporary one there for
    // the length queries, selecting the full 127-bit arithmetic.
    let enter = |b: &mut Builder| {
        let a = l_ext;
        let r = r_ext;
        let pool = disjoint_pool(all_wires, &[r, a, &[fire, en]]);
        let steps: Vec<_> = (19..127).map(|i| {
            let out = (0..7).filter(|j| ((i-18)>>j)&1 != 0).map(|j| a[1+j]).collect();
            (r[i], None, out)
        }).collect();
        first_match_624(b, all_wires, &[], &r[..19], &steps);
        b.zero_test(&[], &r[..19], a[0], &pool);
        b.zero_test(&[], &r[..19], fire, &pool);
        for i in 117..127 {
            b.cx(a[i], a[i-109]);
            b.zero_test(&[fire, a[i-109]], &r[i..], a[i], &pool);
            b.cx(a[i], a[i-109]);
        }
        b.barrel_rot_right(&[fire],&r[18..],&a[1..8],&pool);
        b.barrel_rot_right(&[fire],&a[18..127],&a[1..8],&pool);
        // After compression t is 18, so clear the flag from
        // the stored marker instead of the changed modulus.
        b.x(r[0]);
        b.ccx(r[0], a[0], fire);
        b.x(r[0]);
    };
    let shift_left_kfin = |b: &mut Builder, ctrls: &[u16], compact: bool| {
        if compact {
            b.cswap(r_ext[0], fire, l_ext[0]);
            b.x(l_ext[0]);
            for &q in &l_ext[1..18] { b.cswap(l_ext[0], fire, q); }
            b.x(l_ext[0]);
        }
        for i in (if compact {18} else {0})..k_lo {
            if ctrls.is_empty() {
                b.swap(fire,l_ext[i]);
            } else if ctrls.len() == 1 {
                b.cswap(ctrls[0], fire, l_ext[i]);
            } else {
                let pool = disjoint_pool(all_wires, &[ctrls, &[fire, l_ext[i]]]);
                b.cx(fire, l_ext[i]);
                let mut cc = Vec::with_capacity(ctrls.len() + 1);
                cc.extend_from_slice(ctrls); cc.push(l_ext[i]);
                b.mcx_dirty(&cc, fire, &pool);
                b.cx(fire, l_ext[i]);
            }
        }
        if virtual_high && ctrls.is_empty() {
            // Cache the upper zero test while shifting the lower half
            // of the variable suffix. On the disabled sector the cache
            // has opposite polarity, fixed across both matching sweeps.
            let mid = k_lo + (span + 1) / 2;
            let pool = disjoint_pool(all_wires, &[r_ext, l_ext, &[en, fire]]);
            b.x(en);
            b.zero_test(&[], &r_ext[mid..], en, &pool);
            for i in k_lo..mid {
                b.cx(fire, l_ext[i]);
                b.cx(l_ext[i], fire);
                b.zero_test(&[en, l_ext[i]], &r_ext[i..mid], fire, &pool);
                b.cx(fire, l_ext[i]);
            }
            b.zero_test(&[], &r_ext[mid..], en, &pool);
            b.x(en);
            for i in mid..k_hi {
                b.cx(fire, l_ext[i]);
                b.cx(l_ext[i], fire);
                b.zero_test(&[l_ext[i]], &r_ext[i..], fire, &pool);
                b.cx(fire, l_ext[i]);
            }
            return;
        }
        // In the difference basis one swap is a single toggle.
        for i in k_lo..k_hi {
            let pool = disjoint_pool(all_wires, &[ctrls, r_ext, &[fire, l_ext[i]]]);
            let mut cc = ctrls.to_vec();
            cc.push(l_ext[i]);
            b.cx(fire, l_ext[i]);
            b.mcx_dirty(&cc, fire, &pool);
            b.zero_test(&cc, &r_ext[i..k_hi], fire, &pool);
            b.cx(fire, l_ext[i]);
        }
    };

    let xor_l_at_kfin_half = |b: &mut Builder, ctrls: &[u16], tgt: u16, h_k: &[u16], pool: &[u16]| {
        if virtual_high {
            // Reversing both windows turns the highest digit into a
            // first-one read. With no marker, select the low endpoint.
            let r:Vec<_>=r_ext[k_lo-1..].iter().rev().copied().collect();
            let a:Vec<_>=l_ext[k_lo..].iter().rev().copied().collect();
            first_bit_624(b,&r,&a,false,ctrls,tgt,pool);
            return;
        }
        let mut cc_hi = Vec::with_capacity(ctrls.len() + 1);
        cc_hi.extend_from_slice(ctrls);
        cc_hi.push(l_ext[k_hi]);
        b.mcx_dirty(&cc_hi, tgt, pool);
        if span == 0 { return; }
        for idx in 0..span { b.cx(l_ext[k_lo + idx + 1], l_ext[k_lo + idx]); }
        for idx in 0..span { b.ccx(h_k[idx], l_ext[k_lo + idx], tgt); }
        toggle_kfin_suffix(b, ctrls, r_ext, k_lo, k_hi, h_k, pool);
        for idx in 0..span { b.ccx(h_k[idx], l_ext[k_lo + idx], tgt); }
        for idx in (0..span).rev() { b.cx(l_ext[k_lo + idx + 1], l_ext[k_lo + idx]); }
    };

    let add_sub_2kfin_pool = |b: &mut Builder, ctrls: &[u16], is_sub: bool, pool_base: &[u16]| {
        if virtual_high {
            let add = |b: &mut Builder| add_leading_inner_624(b, ctrls, &r_ext[k_lo-1..], &l_ext[k_lo..], pool_base, false);
            if is_sub { b.reverse(add); } else { add(b); }
            return;
        }
        for kv in k_lo..=k_hi {
            b.xs(&r_ext[kv..k_hi]);
            let mut cc = Vec::with_capacity(ctrls.len() + (k_hi - kv) + 1);
            cc.extend_from_slice(ctrls);
            cc.push(r_ext[kv - 1]);
            cc.extend_from_slice(&r_ext[kv..k_hi]);
            if is_sub { b.dec_dirty(&cc, &l_ext[kv..=k_hi], None, pool_base); }
            else { b.inc_dirty(&cc, &l_ext[kv..=k_hi], None, pool_base); }
            b.xs(&r_ext[kv..k_hi]);
        }
    };

    // Fused `double_preserving_g_bit(ctrls, bit_in)` for ALL `k_lo <= k_fin <= k_hi`!
    let ext=disjoint_pool(all_wires,&[r_rev,l_rev,y]);
    let z=&ext[..33];
    let carry=ext[33];
    let zero=ext[34];
    let high=ext[35];
    let double_preserving_g_fused = |b: &mut Builder, ctrls: &[u16], bit_in: Option<u16>| {
        let mut cc_b: Vec<u16> = Vec::with_capacity(ctrls.len() + 1);
        cc_b.extend_from_slice(ctrls);
        if let Some(bi) = bit_in {
            if !cc_b.contains(&bi) { cc_b.push(bi); }
        }
        let pool_m = disjoint_pool(all_wires, &[r_ext, l_ext, &[fire], &cc_b]);
        assert!(
            pool_m.len() >= (k_hi - 1) + span + span + 4,
            "dyn_opt627 pool short: have={} need={}",
            pool_m.len(),
            (k_hi - 1) + 2 * span + 4
        );
        let h_k = if virtual_high {&ext[36..36+span]} else {&pool_m[k_hi - 1..k_hi - 1 + span]};
        let alt=disjoint_pool(&pool_m,&[h_k]); let pool_rest=&alt[..];

        // As in the rotated bands, only the bit-dependent taps
        // need guards inside each matched A_inv / A_fwd pair.
        let paired = virtual_high && fire_cond_on_en && is_secp_c_naf(prime)
            && ctrls == [en] && bit_in.is_some() && bit_in!=Some(high);
        let core: &[u16] = if paired { &[] } else { ctrls };
        let compact = paired && bit_in != Some(en);
        let limit = if compact {19} else {k_hi};
        let marker = |b: &mut Builder| {
            if compact {
                b.x(r_ext[0]);
                b.ccx(r_ext[0], l_ext[0], r_ext[126]);
                b.x(r_ext[0]);
            }
        };
        marker(b);
        shift_left_kfin(b, core, compact);
        let high_step = virtual_high && bit_in == Some(high);
        let wrap=virtual_high && bit_in==Some(carry);
        let blank=virtual_high && bit_in==Some(zero);
        if high_step {
            assert_eq!(ctrls, &[en]);
            // A dirty input tap avoids reading r[k_hi], now occupied by
            // the carry. Each injection touches only the low k_fin bits.
            let tap = y[0];
            let pool = disjoint_pool(all_wires, &[r_ext, l_ext, &[fire, en, tap]]);
            for _ in 0..2 {
                toggle_high(b, tap);
                first_bit_624(b, &r_ext[..limit], &l_ext[..limit], true, &[en, tap], fire, &pool);
            }
        } else if wrap {
            let inject=|b:&mut Builder| first_bit_624(b,&r_ext[..limit],&l_ext[..limit],true,&cc_b,fire,pool_rest);
            inject(b);
            extend_c_624(b,y,z,Some(carry),all_wires);
            inject(b);
        } else if bit_in.is_some() && !blank {
            first_bit_624(b, &r_ext[..limit], &l_ext[..limit], true, &cc_b, fire, pool_rest);
        }
        if paired {
            // On the active band the top window is nonzero. On the
            // inactive band any zero-window offset is independent of
            // the injected bit and cancels with the opposite sweep.
            add_leading_inner_624(b, &[fire], &r_ext[k_lo-1..], &l_ext[k_lo..], pool_rest, false);
            xor_l_at_kfin_half(b, &[], fire, h_k, pool_rest);
            marker(b);
            // Use !en as the incoming borrow, zero on the active band.
            // Keep the low majority chain until both upper operations
            // finish. The second indexed read only uses wires >= k_lo.
            let a = r_ext;
            let x = l_ext;
            let prev = |i: usize| if i == 0 { en } else { a[i-1] };
            let maj = |b: &mut Builder, i: usize| {
                b.cx(a[i], x[i]);
                b.cx(a[i], prev(i));
                b.ccx(prev(i), x[i], a[i]);
            };
            let uma = |b: &mut Builder, i: usize, gated: bool| {
                b.ccx(prev(i), x[i], a[i]);
                if gated {
                    b.ccx(fire, prev(i), x[i]);
                    b.cx(a[i], x[i]);
                } else {
                    b.cx(prev(i), x[i]);
                    b.cx(a[i], x[i]);
                }
                b.cx(a[i], prev(i));
            };
            b.x(en);
            b.xs(&x[..k_hi]);
            for i in 0..k_lo { maj(b, i); }
            let upper = |b: &mut Builder, gated: bool| {
                for i in k_lo..k_hi { maj(b, i); }
                if gated { b.ccx(fire, a[k_hi-1], x[k_hi]); }
                else { b.cx(a[k_hi-1], x[k_hi]); }
                for i in (k_lo..k_hi).rev() { uma(b, i, gated); }
            };
            upper(b, false);
            // After MAJ, en is the old r[0], and x[0] holds
            // !old_x[0] XOR old_r[0] on the active band.
            let mid_marker = |b: &mut Builder| {
                if compact {
                    b.x(en);
                    b.x(x[0]);
                    b.ccx(en, x[0], a[126]);
                    b.x(x[0]);
                    b.x(en);
                }
            };
            mid_marker(b);
            b.xs(&x[k_lo..k_hi]);
            xor_l_at_kfin_half(b, &[], fire, h_k, pool_rest);
            b.xs(&x[k_lo..k_hi]);
            mid_marker(b);
            b.reverse(|b| upper(b, true));
            b.x(fire);
            for i in (0..k_lo).rev() { uma(b, i, true); }
            b.x(fire);
            b.xs(&x[..k_hi]);
            b.x(en);
        } else if virtual_high && bit_in.is_none() && ctrls==[en] {
            // A blank digit leaves x[0]=0 on the selected branch.
            // Use it to seed the borrow into column one. Disabled
            // words may have either seed and all writes cancel there.
            add_sub_2kfin_pool(b, &[en,fire],false,pool_rest);
            xor_l_at_kfin_half(b,&[en],fire,h_k,pool_rest);
            let x=l_ext;
            let a=r_ext;
            let prev=|i:usize|if i==1 {x[0]}else{a[i-1]};
            let maj=|b:&mut Builder,i:usize| {
                b.cx(a[i],x[i]);
                b.cx(a[i],prev(i));
                b.ccx(prev(i),x[i],a[i]);
            };
            let d=pool_rest[0];
            let undo=|b:&mut Builder,i:usize,q:u16| {
                b.ccx(prev(i),x[i],a[i]);
                b.ccx(q,prev(i),x[i]);
                b.cx(a[i],x[i]);
                b.cx(a[i],prev(i));
            };
            let echo=|b:&mut Builder,i:usize| {
                b.ccx(d,prev(i),x[i]); b.cx(d,x[i]);
            };
            b.cx(a[0],x[0]);
            b.xs(&x[1..k_hi]);
            for i in 1..k_lo {maj(b,i);}
            let upper=|b:&mut Builder,back:bool| {
                for i in k_lo..k_hi {maj(b,i);}
                if back {
                    b.mcx_dirty(&[en,fire,a[k_hi-1]],x[k_hi],pool_rest);
                    for i in k_lo..k_hi {echo(b,i);}
                    b.ccx(en,fire,d);
                    for i in (k_lo..k_hi).rev() {undo(b,i,d);}
                    b.ccx(en,fire,d);
                    for i in k_lo..k_hi {b.cx(d,x[i]);}
                } else {
                    b.ccx(en,a[k_hi-1],x[k_hi]);
                    for i in (k_lo..k_hi).rev() {undo(b,i,en);}
                }
            };
            upper(b,false);
            b.xs(&x[k_lo..k_hi]);
            xor_l_at_kfin_half(b,&[en],fire,h_k,pool_rest);
            b.xs(&x[k_lo..k_hi]);
            b.reverse(|b|upper(b,true));
            // The dirty pre-mask d AND !prev preserves every
            // MAJ product. The return mask adds en AND !fire.
            for i in 1..k_lo {echo(b,i);}
            b.x(fire);
            b.ccx(en,fire,d);
            for i in (1..k_lo).rev(){undo(b,i,d);}
            b.ccx(en,fire,d);
            for i in 1..k_lo {b.cx(d,x[i]);}
            b.cx(a[0],x[0]);
            b.mcx_dirty(&[en,fire,a[0]],x[0],pool_rest);
            b.x(fire);
            b.xs(&x[1..k_hi]);
        } else {
            if fire_cond_on_en {
                add_sub_2kfin_pool(b, &[en, fire], false, pool_rest);
            } else {
                add_sub_2kfin_pool(b, &[fire], false, pool_rest);
            }
            xor_l_at_kfin_half(b, core, fire, h_k, pool_rest);
            b.ttk_ctrl_sub(core, r_ext, &l_ext[..k_hi], Some(l_ext[k_hi]), pool_rest);
            xor_l_at_kfin_half(b, core, fire, h_k, pool_rest);
            if fire_cond_on_en {
                b.ttk_ctrl_add(&[en, fire], r_ext, &l_ext[..k_hi], Some(l_ext[k_hi]), pool_rest);
            } else {
                b.ttk_ctrl_add(&[fire], r_ext, &l_ext[..k_hi], Some(l_ext[k_hi]), pool_rest);
            }
        }
        b.mcx_dirty(ctrls, fire, pool_rest);
        if wrap {
            b.ccx(en,carry,fire);
            b.reverse(|b|extend_c_624(b,y,z,Some(carry),all_wires));
            b.ccx(en,carry,fire);
            extend_c_624(b,y,z,None,all_wires);
        } else if bit_in.is_some() && !high_step && !blank {
            b.mcx_dirty(&cc_b, fire, pool_rest);
        }
        first_bit_624(b, &r_ext[..limit], &l_ext[..limit], false, ctrls, fire, pool_rest);
        if high_step { toggle_high(b, fire); }
    };

    let negate_dyn = |b: &mut Builder| {
        let pool_m = disjoint_pool(all_wires, &[r_ext, l_ext, &[en, fire]]);
        let h_k = &pool_m[..span];
        let pool_rest = &pool_m[span..];
        let toggle_nonzero = |b: &mut Builder| {
            b.cx(en, fire);
            xor_l_at_kfin_half(b, &[en], fire, h_k, pool_rest);
            b.dec_dirty(&[en], l_ext, None, pool_rest);
            xor_l_at_kfin_half(b, &[en], fire, h_k, pool_rest);
            b.inc_dirty(&[en], l_ext, None, pool_rest);
        };
        toggle_nonzero(b);
        if fire_cond_on_en {
            for i in 0..k_lo { b.ccx(en, fire, l_ext[i]); }
            for i in k_lo..k_hi {
                b.ccx(en, fire, l_ext[i]);
                let pool_p = disjoint_pool(all_wires, &[&r_ext[i..k_hi], &[en, fire, l_ext[i]]]);
                b.zero_test(&[en, fire], &r_ext[i..k_hi], l_ext[i], &pool_p);
            }
            add_sub_2kfin_pool(b, &[en, fire], true, pool_rest);
            b.ttk_ctrl_add(&[en, fire], r_ext, &l_ext[..k_hi], Some(l_ext[k_hi]), pool_rest);
            b.inc_dirty(&[en, fire], l_ext, None, pool_rest);
        } else {
            for i in 0..k_lo { b.cx(fire, l_ext[i]); }
            for i in k_lo..k_hi {
                b.cx(fire, l_ext[i]);
                let pool_p = disjoint_pool(all_wires, &[&r_ext[i..k_hi], &[fire, l_ext[i]]]);
                b.zero_test(&[fire], &r_ext[i..k_hi], l_ext[i], &pool_p);
            }
            add_sub_2kfin_pool(b, &[fire], true, pool_rest);
            b.ttk_ctrl_add(&[fire], r_ext, &l_ext[..k_hi], Some(l_ext[k_hi]), pool_rest);
            b.inc_dirty(&[fire], l_ext, None, pool_rest);
        }
        toggle_nonzero(b);
    };

    // 1. NAF Horner -> l_ext[0..k_fin] = 2^t * ((-P * Z_exact) mod r'_odd)
    if virtual_high && fire_cond_on_en && is_secp_c_naf(prime) {
        // Treat Z[254] as a separate leading digit. One extra
        // doubling compensates it, and the last 33 doublings
        // inject C*Z[254] above the 254-bit product.
        let step=|b:&mut Builder,q| double_preserving_g_fused(b,&[en],q);
        enter(b);
        for &q in y {b.reverse(|b|step(b,Some(q)));}
        b.reverse(enter);
        b.reverse(|b|step(b,Some(high)));
        for j in (0usize..257).rev() {
            step(b,if ((0x1000003d1u64>>j.min(40))&1)!=0 {Some(high)}else{None});
        }
        enter(b);
        for &q in z {b.reverse(|b|step(b,Some(q)));}
        b.reverse(|b|step(b,Some(zero)));
        step(b,Some(carry));
        for &q in z.iter().rev().chain(y.iter().rev()) {step(b,Some(q));}
        b.reverse(|b|extend_c_624(b,y,z,None,all_wires));
        b.reverse(enter);
    } else if b.opt627 && five_horner_on() && !b.spare && !fire_cond_on_en && is_secp_c_naf(prime) && k_hi == 127 && n == 127 && y.len() == 256 {
        // B4-08 (Site E, I12_627 Regime 3, domain-exact: Z_scaled < 2^255 => Z_exact < 2^255 => y[255]==0 when en==1):
        // Uses `x_lo = &y[..255]` and `wrap = y[255]` (Iron-Law safe even if y[255]==1 when en==0).
        let add_2t_preserving_g = |b: &mut Builder, ctrls: &[u16]| {
            let pool_m = disjoint_pool(all_wires, &[r_ext, l_ext, &[fire], ctrls]);
            let h_k = &pool_m[..span];
            let pool_rest = &pool_m[span..];
            b.mcx_dirty(ctrls, fire, pool_rest);
            for i in 0..k_hi - 1 { b.ccx(fire, r_ext[i + 1], l_ext[i]); }
            b.dec_dirty(&[], &r_ext[..k_hi], None, pool_rest);
            for i in 0..k_hi - 1 { b.ccx(fire, r_ext[i + 1], l_ext[i]); }
            b.mcx_dirty(ctrls, fire, pool_rest);
            xor_l_at_kfin_half(b, ctrls, fire, h_k, pool_rest);
            b.ttk_ctrl_sub(ctrls, r_ext, &l_ext[..n], Some(l_ext[n]), pool_rest);
            xor_l_at_kfin_half(b, ctrls, fire, h_k, pool_rest);
            b.inc_dirty(&[], &r_ext[..k_hi], None, pool_rest);
            b.ttk_ctrl_add(&[fire], r_ext, &l_ext[..n], Some(l_ext[n]), pool_rest);
            b.mcx_dirty(ctrls, fire, pool_rest);
            xor_l_at_kfin_half(b, ctrls, fire, h_k, pool_rest);
            b.dec_dirty(&[], l_ext, None, pool_rest);
            xor_l_at_kfin_half(b, ctrls, fire, h_k, pool_rest);
            b.inc_dirty(&[], l_ext, None, pool_rest);
        };
        let x_lo = &y[..255];
        let wrap = y[255];
        let mut terms: Vec<(usize, bool)> = Vec::with_capacity(prime.c_naf.len() + 1);
        terms.push((prime.b_bits, false));
        for &(sh_c, is_neg) in &prime.c_naf { terms.push((sh_c, !is_neg)); }
        for j in (255..prime.b_bits + 255).rev() {
            let mut folded_idx: Option<usize> = None;
            let mut folded_bit: Option<u16> = None;
            for (idx, &(sh_c, is_neg)) in terms.iter().enumerate() {
                if !is_neg && j >= sh_c && j - sh_c < 255 {
                    folded_idx = Some(idx);
                    folded_bit = Some(x_lo[j - sh_c]);
                    break;
                }
            }
            double_preserving_g_fused(b, &[en], folded_bit);
            for (idx, &(sh_c, is_neg)) in terms.iter().enumerate() {
                if Some(idx) == folded_idx { continue; }
                if j >= sh_c && j - sh_c < 255 {
                    let cc = [en, x_lo[j - sh_c]];
                    if is_neg { b.reverse(|b| add_2t_preserving_g(b, &cc)); }
                    else { add_2t_preserving_g(b, &cc); }
                }
            }
        }
        block_horner_len(
            b, x_lo, fire, wrap, &[en], all_wires,
            |b, c| add_2t_preserving_g(b, c),
            |b, bit| double_preserving_g_fused(b, &[en], Some(bit)),
        );
        negate_dyn(b);
    } else {
        toggle_z254(b);
        eval_neg_p_alt(
            b,
            y_step1,
            prime,
            |b, bit_in, is_inv| {
                let compact = virtual_high && fire_cond_on_en && is_secp_c_naf(prime);
                if compact && bit_in == Some(y[if is_inv {0} else {253}]) { enter(b); }
                if is_inv {
                    b.reverse(|b| double_preserving_g_fused(b, &[en], bit_in));
                } else {
                    double_preserving_g_fused(b, &[en], bit_in);
                }
                if compact && bit_in == Some(y[if is_inv {253} else {0}]) { b.reverse(enter); }
            },
            negate_dyn,
        );
        toggle_z254(b);
    }

    // 2. W_lo = (C * Z_exact) mod 2^{k_hi - 1} in-place on y[0..k_hi - 1]
    let y_lo = &y[..k_hi - 1];
    let pool_y = disjoint_pool(all_wires, &[y_lo]);
    mul_c_inplace_mod2m(b, y_lo, &prime.c_naf, &pool_y);

    // 3. Divide out 2^t & subtract W_lo for j = 0 .. k_hi - 2 via fused `reverse(double_s_bit_fused)`!
    {
        let correction = |b:&mut Builder,j:usize| {
            let skip = if virtual_high { j.min(k_lo-9) } else { 0 };
            let r_s = &r_rev[1+skip..k_hi];
            let l_s = &l_rev[1+skip..=k_hi];
            let m_s = k_hi - 1 - skip;
            let ks_lo = k_lo - 1 - skip;
            let ks_hi = k_hi - 1 - skip;
            let xor_l_s_half = |b: &mut Builder, ctrls: &[u16], tgt: u16, h_ks: &[u16], pool: &[u16]| {
                if virtual_high {
                    let r:Vec<_>=r_s[ks_lo-1..].iter().rev().copied().collect();
                    let a:Vec<_>=l_s[ks_lo..].iter().rev().copied().collect();
                    first_bit_624(b,&r,&a,false,ctrls,tgt,pool);
                    return;
                }
                let mut cc_hi = Vec::with_capacity(ctrls.len() + 1);
                cc_hi.extend_from_slice(ctrls);
                cc_hi.push(l_s[ks_hi]);
                b.mcx_dirty(&cc_hi, tgt, pool);
                if span == 0 { return; }
                for idx in 0..span { b.cx(l_s[ks_lo + idx + 1], l_s[ks_lo + idx]); }
                for idx in 0..span { b.ccx(h_ks[idx], l_s[ks_lo + idx], tgt); }
                toggle_kfin_suffix(b, ctrls, r_s, ks_lo, ks_hi, h_ks, pool);
                for idx in 0..span { b.ccx(h_ks[idx], l_s[ks_lo + idx], tgt); }
                for idx in (0..span).rev() { b.cx(l_s[ks_lo + idx + 1], l_s[ks_lo + idx]); }
            };
            let add_2k_s_pool = |b: &mut Builder, ctrls: &[u16], pool_base: &[u16]| {
                if virtual_high {
                    add_leading_624(b, ctrls, &r_s[ks_lo-1..], &l_s[ks_lo..], pool_base);
                    return;
                }
                for kv in k_lo..=k_hi {
                    let kvs = kv - 1;
                    b.xs(&r_s[kvs..ks_hi]);
                    let mut cc = Vec::with_capacity(ctrls.len() + (ks_hi - kvs) + 1);
                    cc.extend_from_slice(ctrls);
                    cc.push(r_s[kvs - 1]);
                    cc.extend_from_slice(&r_s[kvs..ks_hi]);
                    b.inc_dirty(&cc, &l_s[kvs..=m_s], None, pool_base);
                    b.xs(&r_s[kvs..ks_hi]);
                }
            };
            let double_s_bit_fused = |b: &mut Builder, ctrls: &[u16], bit_in: u16| {
                let mut cc_b: Vec<u16> = Vec::with_capacity(ctrls.len() + 1);
                cc_b.extend_from_slice(ctrls);
                if !cc_b.contains(&bit_in) { cc_b.push(bit_in); }
                let pool_m = disjoint_pool(all_wires, &[r_s, l_s, &[fire], &cc_b]);
                let h_ks = &pool_m[m_s - 1..m_s - 1 + span];
                let pool_rest = &pool_m[m_s - 1 + span..];

                for i in 0..ks_lo {
                    if ctrls.len() == 1 {
                        b.cswap(ctrls[0], fire, l_s[i]);
                    } else {
                        let pool = disjoint_pool(all_wires, &[ctrls, &[fire, l_s[i]]]);
                        b.cx(fire, l_s[i]);
                        let mut cc = Vec::with_capacity(ctrls.len() + 1);
                        cc.extend_from_slice(ctrls); cc.push(l_s[i]);
                        b.mcx_dirty(&cc, fire, &pool);
                        b.cx(fire, l_s[i]);
                    }
                }
                // In the difference basis one swap is a single toggle.
                for i in ks_lo..ks_hi {
                    let pool = disjoint_pool(all_wires, &[ctrls, r_s, &[fire, l_s[i]]]);
                    let mut cc = ctrls.to_vec();
                    cc.push(l_s[i]);
                    b.cx(fire, l_s[i]);
                    b.mcx_dirty(&cc, fire, &pool);
                    b.zero_test(&cc, &r_s[i..ks_hi], fire, &pool);
                    b.cx(fire, l_s[i]);
                }
                first_bit_624(b, r_s, &l_s[..m_s], true, &cc_b, fire, pool_rest);

                if fire_cond_on_en {
                    add_2k_s_pool(b, &[en, fire], pool_rest);
                } else {
                    add_2k_s_pool(b, &[fire], pool_rest);
                }
                xor_l_s_half(b, ctrls, fire, h_ks, pool_rest);
                b.ttk_ctrl_sub(ctrls, r_s, &l_s[..m_s], Some(l_s[m_s]), pool_rest);
                xor_l_s_half(b, ctrls, fire, h_ks, pool_rest);
                if fire_cond_on_en {
                    b.ttk_ctrl_add(&[en, fire], r_s, &l_s[..m_s], Some(l_s[m_s]), pool_rest);
                } else {
                    b.ttk_ctrl_add(&[fire], r_s, &l_s[..m_s], Some(l_s[m_s]), pool_rest);
                }

                b.mcx_dirty(ctrls, fire, pool_rest);
                b.mcx_dirty(&cc_b, fire, pool_rest);
                first_bit_624(b, r_s, &l_s[..m_s], false, ctrls, fire, pool_rest);
            };

            b.reverse(|b| double_s_bit_fused(b, &[en], y_lo[j]));
        };
        // `en` enters Step 3 equal to `en_orig = [r_rev[k_lo - 1..k_hi] != 0] & [r_rev[k_hi..n] == 0]`.
        // Maintain monotonic `en = en_orig & [r_ext[0..=j] == 0]` so `double_s_bit_fused` runs with 1 control (`&[en]`)!
        for j in 0..k_hi - 1 {
            let mut z1 = Vec::with_capacity(j + (n - k_hi));
            z1.extend_from_slice(&r_ext[0..j]);
            z1.extend_from_slice(&r_rev[k_hi..n]);
            let pool_z1 = disjoint_pool(all_wires, &[&z1, &[r_ext[j], en]]);
            b.zero_test(&[r_ext[j]], &z1, en, &pool_z1);
            if j < k_lo - 1 {
                let mut z2 = Vec::with_capacity(j + (n - (k_lo - 1)));
                z2.extend_from_slice(&r_ext[0..j]);
                z2.extend_from_slice(&r_rev[k_lo - 1..n]);
                let pool_z2 = disjoint_pool(all_wires, &[&z2, &[r_ext[j], en]]);
                b.zero_test(&[r_ext[j]], &z2, en, &pool_z2);
            }
            correction(b,j);
        }
        {
            let mut z_end = Vec::with_capacity((k_hi - 1) + (n - k_hi));
            z_end.extend_from_slice(&r_ext[0..k_hi - 1]);
            z_end.extend_from_slice(&r_rev[k_hi..n]);
            let pool_z = disjoint_pool(all_wires, &[&z_end, &[r_ext[k_hi - 1], en]]);
            b.zero_test(&[r_ext[k_hi - 1]], &z_end, en, &pool_z);
        }
        toggle_en(b);
    }

    // 4. Copy y_lo[0..t] into l_ext[0..t] controlled on `en`!
    let pool_cp = disjoint_pool(all_wires, &[l_ext, r_ext, y_lo, &[en]]);
    let copy_mask = |b: &mut Builder| {
        for i in 0..k_hi - 1 {
            b.mcx_dirty(&[en, r_ext[i + 1], y_lo[i]], l_ext[i], &pool_cp);
        }
    };
    copy_mask(b);
    b.dec_dirty(&[en], r_ext, None, &pool_cp);
    copy_mask(b);
    b.inc_dirty(&[en], r_ext, None, &pool_cp);

    // 5. Restore y_lo and en!
    b.reverse(|b| mul_c_inplace_mod2m(b, y_lo, &prime.c_naf, &pool_y));
    toggle_en(b);
}

/// Q = 625 (C = 130, zero external `fire` wire) Stage 3b Horner `W_raw = (-P * Z_exact) mod r'` preserving `rev(g)`.
/// Disjointly partitions `r' >= 3`:
///   - `r' == 3`: direct 2-bit mod-3 sum (0 `fire`)
///   - `3 <= k_fin <= n - 24` (`3..=104`): rotated `eff_cfg` with conditional `fire = r_rev[n - 8]` (`r_rev[120]`)
///   - `n - 23 <= k_fin <= n - 11` (`105..=117`): rotated `tree_anc` with conditional `fire = r_rev[n - 5]` (`r_rev[123]`)
///   - `n - 10 <= k_fin <= n - 1` (`118..=127`): dyn_opt627 with `k_hi = n - 1` & conditional `fire = r_rev[n - 1]` (`r_rev[127]`)
///   - `k_fin == n` (`128`): `g == 1` ALWAYS, `en = r_rev[n - 1]` & globally clean `fire = r_rev[n]`!
fn stage3b_horner_w_preserving_g_625(
    b: &mut Builder,
    r_rev: &[u16], // len n + 1 (n == 128, R_rev[n] == 0!)
    l_rev: &[u16], // len n + 1 ([0^{k_fin} | rev(g)])
    y: &[u16],     // len 255 (Z_exact)
    prime: &PrimeSpec,
    all_wires: &[u16],
) {
    let n = r_rev.len() - 1;
    assert!(n == 128 && is_secp_c_naf(prime));
    let en_clean = r_rev[n];

    // Case 1: r' == 3 (`kv == 2`, R_rev[0]==1 && R_rev[1]==1 && R_rev[2..n]==0)
    // For secp256k1, P ≡ 1 (mod 3), so (-P * Z) mod 3 == (-Z) mod 3 = sum_j (-(-1)^j) * Z[j] mod 3!
    {
        let pool_e = disjoint_pool(all_wires, &[&r_rev[0..n], &[en_clean]]);
        b.zero_test(&[r_rev[0], r_rev[1]], &r_rev[2..n], en_clean, &pool_e);
        let a0 = l_rev[0];
        let a1 = l_rev[1];
        let inc_mod3 = |b: &mut Builder, yj: u16| {
            let pool = disjoint_pool(all_wires, &[&[en_clean, yj, a0, a1]]);
            // Controlled swap(a0, a1) on [en_clean, yj]
            b.cx(a0, a1);
            b.mcx_dirty(&[en_clean, yj, a1], a0, &pool);
            b.cx(a0, a1);
            // a0 ^= en_clean & yj & !a1
            b.x(a1);
            b.mcx_dirty(&[en_clean, yj, a1], a0, &pool);
            b.x(a1);
        };
        for (j, &yj) in y.iter().enumerate() {
            if j & 1 == 1 {
                inc_mod3(b, yj);
            } else {
                b.reverse(|b| inc_mod3(b, yj));
            }
        }
        b.zero_test(&[r_rev[0], r_rev[1]], &r_rev[2..n], en_clean, &pool_e);
    }

    // Case 2: 3 <= k_fin <= 104 (sh_bits = 7, eff_bits = 7, 5-Horner + keep_sh_eff, r_rev[120] clean when en == 1)
    horner_neg_p_preserving_g_rotated_impl(b, 3, n - 24, r_rev, l_rev, y, prime, r_rev[n - 8], all_wires, true, None);

    // Case 3: 105 <= k_fin <= 117 (sh_bits = 4, tree_anc = 4 + monotonic Step 6, r_rev[123] clean when en == 1)
    horner_neg_p_preserving_g_rotated_impl(b, n - 23, n - 11, r_rev, l_rev, y, prime, r_rev[n - 5], all_wires, true, None);

    // Case 4: 118 <= k_fin <= 127 (dyn_opt627 span = 9 w/ monotonic 1-ctrl Step 3, r_rev[127] clean when en == 1)
    horner_neg_p_preserving_g_dyn_opt627_impl(b, n - 10, n - 1, r_rev, l_rev, y, prime, r_rev[n - 1], all_wires, true, None);

    // Case 5: k_fin == 128 (`r_rev[127] == 1` => `g == 1` ALWAYS => `l_rev[128] === 1`, flipped to clean `wrap`!)
    // Uses 5-Horner + monotonic Step 3 with `en = r_rev[127]`, globally clean `fire = r_rev[128]`, and `wrap = !l_rev[128]`!
    b.x(l_rev[n]);
    horner_with_wrap(
        b,
        Some(r_rev[n - 1]),
        &l_rev[..n],
        y,
        &r_rev[..n],
        prime,
        en_clean,
        all_wires,
        Some(l_rev[n]),
    );
    b.x(l_rev[n]);
}

/// Single-pass `rev(g)`-preserving `W = (-P * Z_exact) mod r'` for ALL `k_lo <= k_fin <= k_hi` (`k_lo >= 10`)!
/// - If `use_kreg_in_rtop` (`k_hi <= n - 8`): stores `k_fin` (8 bits) in `R_rev[n - 7 .. n]` (7 bits) + `R_rev[n - 8]` (1 bit) = `R_rev[n - 8 .. n]`,
///   leaving `R_rev[n]` clean as `en_clean`!
/// - If `!use_kreg_in_rtop` (`k_hi == n`, `k_lo == n - 7`): ONLY the top `8` bits `k_lo .. n` vary; `R_rev[n]` is `en_clean`!
fn horner_neg_p_preserving_g_dyn(
    b: &mut Builder,
    k_lo: usize,
    k_hi: usize,
    use_kreg_in_rtop: bool,
    r_rev: &[u16], // len n + 1 (R_rev[n] == 0!)
    l_rev: &[u16], // len n + 1 ([0^{k_fin} | rev(g)])
    y: &[u16],     // len B (Z_exact)
    prime: &PrimeSpec,
    fire: u16,
    all_wires: &[u16],
) {
    let n = r_rev.len() - 1;
    if b.opt627 && !use_kreg_in_rtop && k_hi == n && k_lo < n && k_lo >= 2 {
        horner_neg_p_preserving_g_dyn_opt627(b, k_lo, r_rev, l_rev, y, prime, fire, all_wires);
        return;
    }
    let en = r_rev[n]; // clean 0!
    // Handle k_fin == n (m_fin == 1, g == 1) FIRST with plain Horner (zero rev(g) protection needed)!
    if k_hi == n {
        b.cx(r_rev[n - 1], en);
        horner_neg_p_mod_m_clean_acc(b, Some(en), &l_rev[..n], y, &r_rev[..n], prime, fire, all_wires);
        b.cx(r_rev[n - 1], en);
        if k_lo < n {
            horner_neg_p_preserving_g_dyn(b, k_lo, n - 1, use_kreg_in_rtop, r_rev, l_rev, y, prime, fire, all_wires);
        }
        return;
    }
    // Compute en = [k_lo <= k_fin <= k_hi] = [R_rev[k_lo - 1 .. k_hi] != 0] & [R_rev[k_hi .. n] == 0]!
    let toggle_en = |b: &mut Builder| {
        let p1 = disjoint_pool(all_wires, &[&r_rev[k_hi..n], &[en]]);
        b.zero_test(&[], &r_rev[k_hi..n], en, &p1);
        let p2 = disjoint_pool(all_wires, &[&r_rev[k_lo - 1..n], &[en]]);
        b.zero_test(&[], &r_rev[k_lo - 1..n], en, &p2);
    };
    toggle_en(b);

    let k_bits = 8usize;
    let k_reg = &r_rev[n - k_bits..n];
    let r_work = &r_rev[..k_hi];

    let toggle_kreg = |b: &mut Builder| {
        if !use_kreg_in_rtop { return; }
        for kv in k_lo..=k_hi {
            let pool_f = disjoint_pool(all_wires, &[&r_work[kv - 1..k_hi], &[en, fire]]);
            b.xs(&r_work[kv..k_hi]);
            let mut cc = Vec::with_capacity(k_hi - kv + 2);
            cc.push(en);
            cc.push(r_work[kv - 1]);
            cc.extend_from_slice(&r_work[kv..k_hi]);
            b.mcx_dirty(&cc, fire, &pool_f);
            for bit in 0..k_bits {
                if (kv >> bit) & 1 != 0 { b.cx(fire, k_reg[bit]); }
            }
            b.mcx_dirty(&cc, fire, &pool_f);
            b.xs(&r_work[kv..k_hi]);
        }
    };
    toggle_kreg(b);

    let m_ext = k_hi + 1;
    assert!(if use_kreg_in_rtop { m_ext <= n - k_bits } else { m_ext <= n });
    let r_ext = &r_rev[..m_ext];
    let l_ext = &l_rev[..m_ext];

    let shift_left_kfin = |b: &mut Builder, ctrls: &[u16]| {
        for i in 0..k_lo {
            if ctrls.len() == 1 {
                b.cswap(ctrls[0], fire, l_ext[i]);
            } else {
                let pool = disjoint_pool(all_wires, &[ctrls, &[fire, l_ext[i]]]);
                b.cx(fire, l_ext[i]);
                let mut cc = Vec::with_capacity(ctrls.len() + 1);
                cc.extend_from_slice(ctrls); cc.push(l_ext[i]);
                b.mcx_dirty(&cc, fire, &pool);
                b.cx(fire, l_ext[i]);
            }
        }
        for i in k_lo..k_hi {
            let pool_d = disjoint_pool(all_wires, &[ctrls, r_ext, k_reg, &[fire, l_ext[i]]]);
            let d = pool_d[0];
            let pool_pred = &pool_d[1..];
            let apply_swap = |b: &mut Builder| {
                let mut cc = Vec::with_capacity(ctrls.len() + 2);
                cc.extend_from_slice(ctrls); cc.push(d); cc.push(l_ext[i]);
                b.cx(fire, l_ext[i]);
                b.mcx_dirty(&cc, fire, pool_pred);
                b.cx(fire, l_ext[i]);
            };
            let flip_d_if_lt = |b: &mut Builder| {
                if use_kreg_in_rtop {
                    b.x(d);
                    b.lt_const(&[], k_reg, i + 1, d, pool_pred);
                } else {
                    b.x(d);
                    b.zero_test(&[], &r_ext[i..k_hi], d, pool_pred);
                }
            };
            apply_swap(b);
            flip_d_if_lt(b);
            apply_swap(b);
            flip_d_if_lt(b);
        }
    };

    let xor_l_at_kfin = |b: &mut Builder, ctrls: &[u16], tgt: u16| {
        for kv in k_lo..=k_hi {
            if use_kreg_in_rtop {
                let mut cc = Vec::with_capacity(ctrls.len() + 1);
                cc.extend_from_slice(ctrls); cc.push(l_ext[kv]);
                let pool = disjoint_pool(all_wires, &[k_reg, &cc, &[tgt]]);
                b.eq_const(&cc, k_reg, kv, tgt, &pool);
            } else {
                let mut cc = Vec::with_capacity(ctrls.len() + (k_hi - kv) + 2);
                cc.extend_from_slice(ctrls);
                cc.push(l_ext[kv]);
                cc.push(r_ext[kv - 1]);
                cc.extend_from_slice(&r_ext[kv..k_hi]);
                let pool = disjoint_pool(all_wires, &[&cc, &[tgt]]);
                b.xs(&r_ext[kv..k_hi]);
                b.mcx_dirty(&cc, tgt, &pool);
                b.xs(&r_ext[kv..k_hi]);
            }
        }
    };

    let add_sub_2kfin = |b: &mut Builder, ctrls: &[u16], is_sub: bool| {
        for kv in k_lo..=k_hi {
            if use_kreg_in_rtop {
                for bit in 0..k_bits { if (kv >> bit) & 1 == 0 { b.x(k_reg[bit]); } }
                let mut cc = Vec::with_capacity(ctrls.len() + k_bits);
                cc.extend_from_slice(ctrls); cc.extend_from_slice(k_reg);
                let pool = disjoint_pool(all_wires, &[&cc, &l_ext[kv..m_ext]]);
                if is_sub { b.dec_dirty(&cc, &l_ext[kv..m_ext], None, &pool); }
                else { b.inc_dirty(&cc, &l_ext[kv..m_ext], None, &pool); }
                for bit in 0..k_bits { if (kv >> bit) & 1 == 0 { b.x(k_reg[bit]); } }
            } else {
                b.xs(&r_ext[kv..k_hi]);
                let mut cc = Vec::with_capacity(ctrls.len() + (k_hi - kv) + 1);
                cc.extend_from_slice(ctrls);
                cc.push(r_ext[kv - 1]);
                cc.extend_from_slice(&r_ext[kv..k_hi]);
                let pool = disjoint_pool(all_wires, &[&cc, &l_ext[kv..m_ext]]);
                if is_sub { b.dec_dirty(&cc, &l_ext[kv..m_ext], None, &pool); }
                else { b.inc_dirty(&cc, &l_ext[kv..m_ext], None, &pool); }
                b.xs(&r_ext[kv..k_hi]);
            }
        }
    };

    // `double_preserving_g_bit(ctrls, bit_in)`: `l_ext[0..k_fin] <- (2 * acc + (bit_in ? 2^t : 0)) mod r'`!
    let double_preserving_g_bit = |b: &mut Builder, ctrls: &[u16], bit_in: Option<u16>| {
        let mut cc_b: Vec<u16> = Vec::with_capacity(ctrls.len() + 1);
        cc_b.extend_from_slice(ctrls);
        if let Some(bi) = bit_in {
            if !cc_b.contains(&bi) { cc_b.push(bi); }
        }
        let pool_m = disjoint_pool(all_wires, &[r_ext, l_ext, &[fire], &cc_b]);
        shift_left_kfin(b, ctrls);
        if bit_in.is_some() {
            let xor_t = |b: &mut Builder| {
                for i in 0..k_hi - 1 { b.cx(r_ext[i + 1], r_ext[i]); }
                b.xor_ctrl_reg(&cc_b, &r_ext[..k_hi], &l_ext[..k_hi], &pool_m);
                for i in (0..k_hi - 1).rev() { b.cx(r_ext[i + 1], r_ext[i]); }
            };
            xor_t(b);
            b.dec_dirty(&[], &r_ext[..k_hi], None, &pool_m);
            xor_t(b);
            b.inc_dirty(&[], &r_ext[..k_hi], None, &pool_m);
        }
        add_sub_2kfin(b, &[fire], false);
        xor_l_at_kfin(b, ctrls, fire);
        b.ttk_ctrl_sub(ctrls, r_ext, l_ext, None, &pool_m);
        xor_l_at_kfin(b, ctrls, fire);
        b.ttk_ctrl_add(&[fire], r_ext, l_ext, None, &pool_m);
        b.mcx_dirty(ctrls, fire, &pool_m);
        if bit_in.is_some() {
            b.mcx_dirty(&cc_b, fire, &pool_m);
        }
        {
            let d = pool_m[0];
            let pool_d = &pool_m[1..];
            let mut cc_f = Vec::with_capacity(ctrls.len() + 1);
            cc_f.extend_from_slice(ctrls); cc_f.push(d);
            for i in 0..k_hi { b.ccx(r_ext[i], l_ext[i], d); }
            b.dec_dirty(&[], &r_ext[..k_hi], None, pool_d);
            for i in 0..k_hi { b.ccx(r_ext[i], l_ext[i], d); }
            b.mcx_dirty(&cc_f, fire, pool_d);
            for i in 0..k_hi { b.ccx(r_ext[i], l_ext[i], d); }
            b.inc_dirty(&[], &r_ext[..k_hi], None, pool_d);
            for i in 0..k_hi { b.ccx(r_ext[i], l_ext[i], d); }
            b.mcx_dirty(&cc_f, fire, pool_d);
        }
    };

    // `add_2t_preserving_g(ctrls)` via One-Subtraction Theorem!
    let add_2t_preserving_g = |b: &mut Builder, ctrls: &[u16]| {
        let pool_m = disjoint_pool(all_wires, &[r_ext, l_ext, &[fire], ctrls]);
        if ctrls.len() >= 2 {
            b.mcx_dirty(ctrls, fire, &pool_m);
            for i in 0..k_hi - 1 { b.ccx(fire, r_ext[i + 1], l_ext[i]); }
            b.dec_dirty(&[], &r_ext[..k_hi], None, &pool_m);
            for i in 0..k_hi - 1 { b.ccx(fire, r_ext[i + 1], l_ext[i]); }
            b.mcx_dirty(ctrls, fire, &pool_m);
        } else {
            let xor_mask = |b: &mut Builder| {
                for i in 0..k_hi - 1 {
                    let mut cc = Vec::with_capacity(ctrls.len() + 1);
                    cc.extend_from_slice(ctrls); cc.push(r_ext[i + 1]);
                    b.mcx_dirty(&cc, l_ext[i], &pool_m);
                }
            };
            xor_mask(b);
            b.dec_dirty(&[], &r_ext[..k_hi], None, &pool_m);
            xor_mask(b);
        }
        xor_l_at_kfin(b, ctrls, fire);
        b.ttk_ctrl_sub(ctrls, r_ext, l_ext, None, &pool_m);
        xor_l_at_kfin(b, ctrls, fire);
        b.inc_dirty(&[], &r_ext[..k_hi], None, &pool_m);
        b.ttk_ctrl_add(&[fire], r_ext, l_ext, None, &pool_m);
        b.mcx_dirty(ctrls, fire, &pool_m);
        xor_l_at_kfin(b, ctrls, fire);
        b.dec_dirty(&[], l_ext, None, &pool_m);
        xor_l_at_kfin(b, ctrls, fire);
        b.inc_dirty(&[], l_ext, None, &pool_m);
    };

    // 1. NAF Horner for `+P * Z_exact` (folding positive terms into `double_preserving_g_bit`!),
    //    then negate ONCE at the end -> `l_ext[0..k_fin] = 2^t * ((-P * Z_exact) mod r'_odd)`!
    let mut terms: Vec<(usize, bool)> = Vec::with_capacity(prime.c_naf.len() + 1);
    terms.push((prime.b_bits, false)); // +2^B
    for &(sh, is_neg) in &prime.c_naf { terms.push((sh, !is_neg)); } // -C
    let b_bits = y.len();
    for j in (0..prime.b_bits + b_bits).rev() {
        let mut folded_idx: Option<usize> = None;
        let mut folded_bit: Option<u16> = None;
        for (idx, &(sh, is_neg)) in terms.iter().enumerate() {
            if !is_neg && j >= sh && j - sh < b_bits {
                folded_idx = Some(idx);
                folded_bit = Some(y[j - sh]);
                break;
            }
        }
        double_preserving_g_bit(b, &[en], folded_bit);
        for (idx, &(sh, is_neg)) in terms.iter().enumerate() {
            if Some(idx) == folded_idx { continue; }
            if j >= sh && j - sh < b_bits {
                let cc = [en, y[j - sh]];
                if is_neg { b.reverse(|b| add_2t_preserving_g(b, &cc)); }
                else { add_2t_preserving_g(b, &cc); }
            }
        }
    }
    // Negate once: if en && l_ext[0..k_fin] != 0: l_ext[0..k_fin] <- r' - l_ext[0..k_fin] (leaving rev(g) untouched!)
    {
        let pool_m = disjoint_pool(all_wires, &[r_ext, l_ext, &[en, fire]]);
        let toggle_nonzero = |b: &mut Builder| {
            b.cx(en, fire);
            xor_l_at_kfin(b, &[en], fire);
            b.dec_dirty(&[en], l_ext, None, &pool_m);
            xor_l_at_kfin(b, &[en], fire);
            b.inc_dirty(&[en], l_ext, None, &pool_m);
        };
        toggle_nonzero(b);
        for i in 0..k_lo { b.cx(fire, l_ext[i]); }
        for i in k_lo..k_hi {
            b.cx(fire, l_ext[i]);
            if use_kreg_in_rtop {
                let pool_p = disjoint_pool(all_wires, &[k_reg, &[fire, l_ext[i]]]);
                b.lt_const(&[fire], k_reg, i + 1, l_ext[i], &pool_p);
            } else {
                let pool_p = disjoint_pool(all_wires, &[&r_ext[i..k_hi], &[fire, l_ext[i]]]);
                b.zero_test(&[fire], &r_ext[i..k_hi], l_ext[i], &pool_p);
            }
        }
        add_sub_2kfin(b, &[fire], true);
        b.ttk_ctrl_add(&[fire], r_ext, l_ext, None, &pool_m);
        b.inc_dirty(&[fire], l_ext, None, &pool_m);
        toggle_nonzero(b);
    }

    // 2. W_lo = (C * Z_exact) mod 2^{k_hi} in-place on y[0..k_hi]
    let y_lo = &y[..k_hi];
    let pool_y = disjoint_pool(all_wires, &[y_lo]);
    mul_c_inplace_mod2m(b, y_lo, &prime.c_naf, &pool_y);

    // 3. Divide out 2^t & subtract W_lo for j = 0 .. k_hi - 2 via fused `reverse(double_s_bit)`!
    if k_hi >= 2 {
        let r_s = &r_ext[1..m_ext];
        let l_s = &l_ext[1..m_ext];
        let m_s = m_ext - 1;
        let ks_lo = k_lo - 1;
        let ks_hi = k_hi - 1;
        let xor_l_s = |b: &mut Builder, ctrls: &[u16], tgt: u16| {
            for kv in k_lo..=k_hi {
                let kvs = kv - 1;
                if use_kreg_in_rtop {
                    let mut cc = Vec::with_capacity(ctrls.len() + 1);
                    cc.extend_from_slice(ctrls); cc.push(l_s[kvs]);
                    let pool = disjoint_pool(all_wires, &[k_reg, &cc, &[tgt]]);
                    b.eq_const(&cc, k_reg, kv, tgt, &pool);
                } else {
                    let mut cc = Vec::with_capacity(ctrls.len() + (ks_hi - kvs) + 2);
                    cc.extend_from_slice(ctrls); cc.push(l_s[kvs]); cc.push(r_s[kvs - 1]);
                    cc.extend_from_slice(&r_s[kvs..ks_hi]);
                    let pool = disjoint_pool(all_wires, &[&cc, &[tgt]]);
                    b.xs(&r_s[kvs..ks_hi]); b.mcx_dirty(&cc, tgt, &pool); b.xs(&r_s[kvs..ks_hi]);
                }
            }
        };
        let add_2k_s = |b: &mut Builder, ctrls: &[u16]| {
            for kv in k_lo..=k_hi {
                let kvs = kv - 1;
                if use_kreg_in_rtop {
                    for bit in 0..k_bits { if (kv >> bit) & 1 == 0 { b.x(k_reg[bit]); } }
                    let mut cc = Vec::with_capacity(ctrls.len() + k_bits);
                    cc.extend_from_slice(ctrls); cc.extend_from_slice(k_reg);
                    let pool = disjoint_pool(all_wires, &[&cc, &l_s[kvs..m_s]]);
                    b.inc_dirty(&cc, &l_s[kvs..m_s], None, &pool);
                    for bit in 0..k_bits { if (kv >> bit) & 1 == 0 { b.x(k_reg[bit]); } }
                } else {
                    b.xs(&r_s[kvs..ks_hi]);
                    let mut cc = Vec::with_capacity(ctrls.len() + (ks_hi - kvs) + 1);
                    cc.extend_from_slice(ctrls); cc.push(r_s[kvs - 1]); cc.extend_from_slice(&r_s[kvs..ks_hi]);
                    let pool = disjoint_pool(all_wires, &[&cc, &l_s[kvs..m_s]]);
                    b.inc_dirty(&cc, &l_s[kvs..m_s], None, &pool);
                    b.xs(&r_s[kvs..ks_hi]);
                }
            }
        };
        let double_s_bit = |b: &mut Builder, ctrls: &[u16], bit_in: u16| {
            let mut cc_b: Vec<u16> = Vec::with_capacity(ctrls.len() + 1);
            cc_b.extend_from_slice(ctrls);
            if !cc_b.contains(&bit_in) { cc_b.push(bit_in); }
            let pool_m = disjoint_pool(all_wires, &[r_s, l_s, &[fire], &cc_b]);
            for i in 0..ks_lo {
                if ctrls.len() == 1 {
                    b.cswap(ctrls[0], fire, l_s[i]);
                } else {
                    let pool = disjoint_pool(all_wires, &[ctrls, &[fire, l_s[i]]]);
                    b.cx(fire, l_s[i]);
                    let mut cc = Vec::with_capacity(ctrls.len() + 1);
                    cc.extend_from_slice(ctrls); cc.push(l_s[i]);
                    b.mcx_dirty(&cc, fire, &pool);
                    b.cx(fire, l_s[i]);
                }
            }
            for i in ks_lo..ks_hi {
                let pool_d = disjoint_pool(all_wires, &[ctrls, r_s, k_reg, &[fire, l_s[i]]]);
                let d = pool_d[0];
                let pp = &pool_d[1..];
                let apply_swap = |b: &mut Builder| {
                    let mut cc = Vec::with_capacity(ctrls.len() + 2);
                    cc.extend_from_slice(ctrls); cc.push(d); cc.push(l_s[i]);
                    b.cx(fire, l_s[i]); b.mcx_dirty(&cc, fire, pp); b.cx(fire, l_s[i]);
                };
                let flip_d = |b: &mut Builder| {
                    if use_kreg_in_rtop {
                        b.x(d); b.lt_const(&[], k_reg, i + 2, d, pp);
                    } else {
                        b.x(d); b.zero_test(&[], &r_s[i..ks_hi], d, pp);
                    }
                };
                apply_swap(b); flip_d(b); apply_swap(b); flip_d(b);
            }
            {
                let xor_t = |b: &mut Builder| {
                    for i in 0..ks_hi - 1 { b.cx(r_s[i + 1], r_s[i]); }
                    b.xor_ctrl_reg(&cc_b, &r_s[..ks_hi], &l_s[..ks_hi], &pool_m);
                    for i in (0..ks_hi - 1).rev() { b.cx(r_s[i + 1], r_s[i]); }
                };
                xor_t(b);
                b.dec_dirty(&[], &r_s[..ks_hi], None, &pool_m);
                xor_t(b);
                b.inc_dirty(&[], &r_s[..ks_hi], None, &pool_m);
            }
            add_2k_s(b, &[fire]);
            xor_l_s(b, ctrls, fire);
            b.ttk_ctrl_sub(ctrls, r_s, l_s, None, &pool_m);
            xor_l_s(b, ctrls, fire);
            b.ttk_ctrl_add(&[fire], r_s, l_s, None, &pool_m);
            b.mcx_dirty(ctrls, fire, &pool_m);
            b.mcx_dirty(&cc_b, fire, &pool_m);
            {
                let d = pool_m[0];
                let pool_d = &pool_m[1..];
                let mut cc_f = Vec::with_capacity(ctrls.len() + 1);
                cc_f.extend_from_slice(ctrls); cc_f.push(d);
                for i in 0..ks_hi { b.ccx(r_s[i], l_s[i], d); }
                b.dec_dirty(&[], &r_s[..ks_hi], None, pool_d);
                for i in 0..ks_hi { b.ccx(r_s[i], l_s[i], d); }
                b.mcx_dirty(&cc_f, fire, pool_d);
                for i in 0..ks_hi { b.ccx(r_s[i], l_s[i], d); }
                b.inc_dirty(&[], &r_s[..ks_hi], None, pool_d);
                for i in 0..ks_hi { b.ccx(r_s[i], l_s[i], d); }
                b.mcx_dirty(&cc_f, fire, pool_d);
            }
        };

        for j in 0..k_hi - 1 {
            let pool_z = disjoint_pool(all_wires, &[&r_ext[0..=j], &[l_ext[0], en]]);
            b.zero_test(&[en], &r_ext[0..=j], l_ext[0], &pool_z);
            b.x(r_ext[0]);
            // Iron Law: include `en` in ctl2 so arbitrary l_ext[0] when en==0 is a strict no-op!
            let ctl2 = [en, r_ext[0], l_ext[0]];
            b.reverse(|b| double_s_bit(b, &ctl2, y_lo[j]));
            b.x(r_ext[0]);
            b.zero_test(&[en], &r_ext[0..=j], l_ext[0], &pool_z);
        }
    }

    // 4. Copy y_lo[0..t] into l_ext[0..t] controlled on `en`!
    let pool_cp = disjoint_pool(all_wires, &[l_ext, r_ext, y_lo, &[en]]);
    let copy_mask = |b: &mut Builder| {
        for i in 0..k_hi - 1 {
            b.mcx_dirty(&[en, r_ext[i + 1], y_lo[i]], l_ext[i], &pool_cp);
        }
    };
    copy_mask(b);
    b.dec_dirty(&[en], &r_ext[..k_hi], None, &pool_cp);
    copy_mask(b);
    b.inc_dirty(&[en], &r_ext[..k_hi], None, &pool_cp);

    // 5. Restore y_lo, k_reg, en!
    b.reverse(|b| mul_c_inplace_mod2m(b, y_lo, &prime.c_naf, &pool_y));
    toggle_kreg(b);
    toggle_en(b);
}

/// Controlled `acc <- (2 * acc + bit_in) mod m_odd` (`m_odd` ODD `>= 1`, `0 <= acc < m_odd`),
/// using 1 clean wire `fire` (`0 -> 0`). Exact even for `m_odd == 1`!
fn double_mod_odd(
    b: &mut Builder,
    en: u16,
    acc: &[u16],
    m_odd: &[u16],
    bit_in: Option<u16>,
    fire: u16,
    all_wires: &[u16],
) {
    let m = m_odd.len();
    assert_eq!(acc.len(), m);
    let pool = disjoint_pool(all_wires, &[acc, m_odd, &[en, fire]]);
    // 1. Controlled shift (acc, fire) left by 1: ascending 0..m!
    for i in 0..m {
        b.cswap(en, fire, acc[i]);
    }
    if let Some(bi) = bit_in {
        if bi == en { b.cx(en, acc[0]); } else { b.ccx(en, bi, acc[0]); }
    }
    // 2. Controlled sub: (acc, fire) -= m_odd => fire = en & [s < m_odd] = en & (1 ^ ge)
    b.ttk_ctrl_sub(&[en], m_odd, acc, Some(fire), &pool);
    // 3. Add m_odd back when fire == 1 (implies en == 1)
    b.ttk_ctrl_add(&[fire], m_odd, acc, None, &pool);
    // 4. Uncompute fire via ge === acc[0] ^ bit_in (since m_odd is odd!)
    b.cx(en, fire);
    b.ccx(en, acc[0], fire);
    if let Some(bi) = bit_in {
        if bi == en { b.cx(en, fire); } else { b.ccx(en, bi, fire); }
    }
}

/// Iron-Law-safe `double_mod_odd` (`bit_in = None`): `fire` may be arbitrary when `en == 0` (must be `0` when `en == 1`).
fn double_mod_odd_iron(
    b: &mut Builder,
    en: u16,
    acc: &[u16],
    m_odd: &[u16],
    fire: u16,
    all_wires: &[u16],
) {
    let m = m_odd.len();
    assert_eq!(acc.len(), m);
    let pool = disjoint_pool(all_wires, &[acc, m_odd, &[en, fire]]);
    for i in 0..m {
        b.cswap(en, fire, acc[i]);
    }
    b.ttk_ctrl_sub(&[en], m_odd, acc, Some(fire), &pool);
    b.ttk_ctrl_add(&[en, fire], m_odd, acc, None, &pool);
    b.cx(en, fire);
    b.ccx(en, acc[0], fire);
}

/// Zero-swap logical-relabel uncontrolled `acc <- (2 * acc) mod m_reg` (`fire = 0 -> 0`).
/// Exact for ANY odd `m_reg` with `0 <= acc < m_reg`, AND also exact for ANY even `m_reg >= 1` when `acc == 0`!
fn double_mod_odd_unctrl_step(
    b: &mut Builder,
    acc: &mut [u16],
    m_reg: &[u16],
    fire: &mut u16,
    all_wires: &[u16],
) {
    let m = m_reg.len();
    assert_eq!(acc.len(), m);
    let old_top = acc[m - 1];
    acc.rotate_right(1);
    acc[0] = *fire;
    *fire = old_top;
    if m >= 2 {
        reduce_624(b,m_reg,acc,*fire);
    } else {
        b.ttk_sub(m_reg, acc, Some(*fire));
        let pool = disjoint_pool(all_wires, &[acc, m_reg, &[*fire]]);
        b.ttk_ctrl_add(&[*fire], m_reg, acc, None, &pool);
    }
    b.x(*fire);
    b.cx(acc[0], *fire);
}

/// Exact inverse of `double_mod_odd_unctrl_step`: logical-relabel uncontrolled `acc <- (2^{-1} * acc) mod m_reg`.
fn double_mod_odd_unctrl_rev_step(
    b: &mut Builder,
    acc: &mut [u16],
    m_reg: &[u16],
    fire: &mut u16,
    all_wires: &[u16],
) {
    let m = m_reg.len();
    assert_eq!(acc.len(), m);
    b.cx(acc[0], *fire);
    b.x(*fire);
    let pool = disjoint_pool(all_wires, &[acc, m_reg, &[*fire]]);
    b.reverse(|b| b.ttk_ctrl_add(&[*fire], m_reg, acc, None, &pool));
    b.reverse(|b| b.ttk_sub(m_reg, acc, Some(*fire)));
    let old_fire = acc[0];
    acc.rotate_left(1);
    acc[m - 1] = *fire;
    *fire = old_fire;
}

/// Controlled `double_mod_odd` when `fire` is globally clean `0` (`ctrls` may contain `m_odd[0]`).
fn double_mod_odd_clean_fire(
    b: &mut Builder,
    ctrls: &[u16],
    acc: &[u16],
    m_odd: &[u16],
    fire: u16,
    all_wires: &[u16],
) {
    let m = m_odd.len();
    assert_eq!(acc.len(), m);
    let pool = disjoint_pool(all_wires, &[acc, m_odd, ctrls, &[fire]]);
    for i in 0..m {
        if ctrls.len() == 1 {
            b.cswap(ctrls[0], fire, acc[i]);
        } else {
            b.cx(fire, acc[i]);
            let mut cc = Vec::with_capacity(ctrls.len() + 1);
            cc.extend_from_slice(ctrls);
            cc.push(acc[i]);
            b.mcx_dirty(&cc, fire, &pool);
            b.cx(fire, acc[i]);
        }
    }
    b.ttk_ctrl_sub(ctrls, m_odd, acc, Some(fire), &pool);
    b.ttk_ctrl_add(&[fire], m_odd, acc, None, &pool);
    b.mcx_dirty(ctrls, fire, &pool);
    let mut cc0 = Vec::with_capacity(ctrls.len() + 1);
    cc0.extend_from_slice(ctrls);
    cc0.push(acc[0]);
    b.mcx_dirty(&cc0, fire, &pool);
}

/// Iron-Law-safe `inc_mod_m_ctrl` for arbitrary control slice `ctrls` (`clean_s` may be arbitrary when `all(ctrls) == 0`).
fn inc_mod_m_ctrl_slice(
    b: &mut Builder,
    ctrls: &[u16],
    acc: &[u16],
    m_reg: &[u16],
    clean_s: u16,
    all_wires: &[u16],
) {
    let m = m_reg.len();
    assert_eq!(acc.len(), m);
    let pool = disjoint_pool(all_wires, &[acc, m_reg, ctrls, &[clean_s]]);
    b.inc_dirty(ctrls, acc, None, &pool);
    for i in 0..m { b.cx(m_reg[i], acc[i]); }
    b.zero_test(ctrls, acc, clean_s, &pool);
    for i in 0..m { b.cx(m_reg[i], acc[i]); }
    let mut sub_c = Vec::with_capacity(ctrls.len() + 1);
    sub_c.extend_from_slice(ctrls);
    sub_c.push(clean_s);
    b.ttk_ctrl_sub(&sub_c, m_reg, acc, None, &pool);
    b.zero_test(ctrls, acc, clean_s, &pool);
}

/// Controlled `acc <- (acc + 1) mod m_odd` (`0 <= acc < m_odd`), using 1 clean wire `clean_s` (`0 -> 0`).
fn inc_mod_m_ctrl(
    b: &mut Builder,
    en: u16,
    acc: &[u16],
    m_reg: &[u16],
    clean_s: u16,
    all_wires: &[u16],
) {
    let m = m_reg.len();
    assert_eq!(acc.len(), m);
    let pool = disjoint_pool(all_wires, &[acc, m_reg, &[en, clean_s]]);
    b.inc_dirty(&[en], acc, None, &pool);
    for i in 0..m { b.cx(m_reg[i], acc[i]); }
    b.zero_test(&[en], acc, clean_s, &pool);
    for i in 0..m { b.cx(m_reg[i], acc[i]); }
    b.ttk_ctrl_sub(&[en, clean_s], m_reg, acc, None, &pool);
    b.zero_test(&[en], acc, clean_s, &pool);
}

/// Controlled `acc <- (acc + y_hi) mod m_odd` (`m_odd` ODD `>= 1`, `0 <= acc < m_odd`), using 1 clean `fire` (`0 -> 0`).
fn add_y_mod_odd(
    b: &mut Builder,
    en: u16,
    acc: &[u16],
    y_hi: &[u16],
    m_odd: &[u16],
    fire: u16,
    all_wires: &[u16],
) {
    let ylen = y_hi.len();
    // Halve ylen times: acc <- acc * 2^{-ylen} mod m_odd
    for _ in 0..ylen {
        b.reverse(|b| double_mod_odd(b, en, acc, m_odd, None, fire, all_wires));
    }
    // Double + bit_in ylen times: acc <- (acc_0 + y_hi) mod m_odd
    for j in (0..ylen).rev() {
        double_mod_odd(b, en, acc, m_odd, Some(y_hi[j]), fire, all_wires);
    }
}

/// Dynamic window `t_lo <= t <= t_hi` (`t_lo >= 2`, `t_hi < n`) for `reg <- (reg + y_ext) mod r` (`r = 2^t * r_odd`)!
/// Uses `r[0..t_lo]` (`t_lo` guaranteed clean zeros when `en == 1`!) to store `t_off = t - t_lo` (needs `t_bits <= t_lo`)
/// so `r[t_lo..n]` is `r >> t_lo` (`r_odd` shifted left by `t_off`!).
/// Wait: inside `[t_lo..=t_hi]`, if we barrel-shift `r[t_lo..n]`, `reg[t_lo..n]`, and `y_ext[t_lo..ylen]` right by `t_off`?
/// NO! Even cleaner: for `t_hi - t_lo` small (`2..3` has 2 values, `4..7` has 4 values) or `t_lo = 8`:
/// Let's check! If `t_lo >= 2` and `t_hi - t_lo < 2^{t_bits}`:
///   - Rotate `r[t_lo..n]` right by `t_off` -> `r[t_lo .. n - t_off] = r_odd` (starts at `t_lo`, `r[t_lo] === 1` ODD!!),
///     and `r[n - t_off .. n] === 0^{t_off}` (clean zeros!!)!
///   - Wait: what about `reg[t_lo .. t_lo + t_off]` (low `t_off` bits of `reg[t_lo..n]`)?
///     Those `t_off` bits are `reg[t_lo .. t]`:
///     1. Add `y_ext[0..t]` into `reg[0..t]` with carry `c_lo` into `fire`?
///        Wait: `t` is in `t_reg` (inside `r[0..t_bits]`), so `y_ext[0..t_lo]` + `reg[0..t_lo]` is fixed width `t_lo`,
///        then `t_off` bits `reg[t_lo..t]` + `y_ext[t_lo..t]` are handled by barrel-rotating `reg[0..n]` & `y_ext[0..ylen]`?
///        **WAIT A SECOND!** Look at `reg <- (reg + y_ext) mod r` when `r = 2^t * r_odd`:
///        If we barrel-shift `r[0..n]` RIGHT by `t`? No, we just need `reg[0..t]` and `reg[t..n]` separated!
///        Instead of rotating `reg[t_lo..n]` (which moves `reg[t_lo..t]` to the top of `reg`), check how clean
///        **fixed-`tv` loop `for tv in 0..n`? NO — ONLY `t_lo = 8..n-1` needs dynamic `t`, AND look at `r[0..t]` when `t >= 8`:**
///        - `reg[0..t]` (`t` bits) + `y_ext[0..t]` (`t` bits) -> `reg_new[0..t] = (reg[0..t] + y_ext[0..t]) mod 2^t`, carry `c_lo` into `reg[t..n]`!
///        - Notice: if you just run `ttk_add` on `y_ext[0..t_lo]` into `reg[0..t_lo]` (producing carry `c_0`),
///          then for `i = t_lo .. t_hi`: if `i < t`, full-add `(y_ext[i], reg[i], c)` (`1`-bit ripple full-adder = `2` CCX per bit!!)!
///        - **OH!! MY!! GOD!!** A 1-bit ripple full-adder for `i = t_lo .. t_hi` guarded by `i < t` is ONLY **`O(n)` CCX TOTAL (ONCE, NOT IN A LOOP!!)**!!
///        - AND THEN for the `r_odd` Horner (`reg[t..n] <- (reg[t..n] + y_ext[t..ylen] + c_lo) mod r_odd`):
///          Look at **`double_mod_odd`** on `reg[t..n]` mod `r[t..n]` (with `r[t_lo..n]` having `0^{t_off}` at `[t_lo..t]` and `r_odd` at `[t..n]`!):
///          - Remember `r[t_lo..t] === 0^{t_off}` ALREADY!!
///          - So `ttk_ctrl_sub(r[t_lo..n], reg[t_lo..n])` ALREADY LEAVES `reg[t_lo..t]` 100% UNTOUCHED!!
///          - `ttk_ctrl_add(r[t_lo..n], reg[t_lo..n])` ALREADY LEAVES `reg[t_lo..t]` 100% UNTOUCHED!!
///          - The ONLY two places needing `t` inside `double_mod_odd` are:
///            (a) Shift `reg[t..n]` left by 1 (unconditional `cswap` for `i >= t_hi`, guarded `i >= t` ONLY for `i ∈ t_lo..t_hi`!),
///            (b) XOR `y_bit` into `reg[t]` (and uncompute `fire` via `reg[t] ^ y_bit`)!
///          - AND BEFORE the `ylen` loop, barrel-rotate `y_ext` right by `t_off` (so `y_ext[t_lo..]` holds `y_ext >> t`!) and after the loop barrel-rotate `y_ext` back left by `t_off`!!
///          - **CHECK THAT!**
///            - Total CCX for `t_lo = 8, t_hi = n - 1`: `~1.5M` CCX (`1` single pass for ALL `8 <= t < n`!)!
///            - Total CCX for `t_lo = 2, t_hi = 3`: ONLY `2` bits vary (`i = 2`) -> **`350k` CCX**!
///            - Total CCX for `t_lo = 4, t_hi = 7`: ONLY `4` bits vary (`i = 4..7`) -> **`400k` CCX**!
fn add_y_mod_r_fixed_t(
    b: &mut Builder,
    tv: usize,
    r: &[u16],
    reg: &[u16],
    y_ext: &[u16],
    aux0: u16,
    fire: u16,
    all_wires: &[u16],
) {
    let n = r.len();
    let ylen = y_ext.len();
    assert!(tv < n);
    // aux0 = [r[0..tv] == 0] & r[tv]
    let toggle_en = |b: &mut Builder| {
        let pool = disjoint_pool(all_wires, &[&r[0..=tv], &[aux0]]);
        b.xs(&r[0..tv]);
        b.mcx_dirty(&r[0..=tv], aux0, &pool);
        b.xs(&r[0..tv]);
    };
    toggle_en(b);

    if tv == 0 {
        add_y_mod_odd(b, aux0, reg, y_ext, r, fire, all_wires);
    } else {
        // Low tv bits: reg[0..tv] += y_ext[0..tv], carry into fire!
        let pool_lo = disjoint_pool(all_wires, &[&reg[..tv], &y_ext[..tv], &[aux0, fire]]);
        b.ttk_ctrl_add(&[aux0], &y_ext[..tv], &reg[..tv], Some(fire), &pool_lo);
        // Propagate carry `fire` into reg[tv..n] mod r[tv..n] using r[0] (clean 0 whenever fire == 1 => aux0 == 1 => r[0] == 0!)
        inc_mod_m_ctrl(b, fire, &reg[tv..n], &r[tv..n], r[0], all_wires);
        // Uncompute fire = aux0 & [reg[0..tv] < y_ext[0..tv]]
        b.ttk_lt(&[aux0], &reg[..tv], &y_ext[..tv], fire, &pool_lo);
        // Upper n - tv bits: add y_ext[tv..ylen] into reg[tv..n] mod r[tv..n] (guaranteed odd!)
        add_y_mod_odd(b, aux0, &reg[tv..n], &y_ext[tv..ylen], &r[tv..n], fire, all_wires);
    }

    toggle_en(b);
}

/// Dynamic window `t_lo <= t <= t_hi` (`t_lo >= 2`, `t_hi < n`, `t_bits <= t_lo`, `t_hi - t_lo < 2^{t_bits}`)
/// for `reg <- (reg + y_ext) mod r`, using `aux0` (clean 0) for `en` and `r[0..t_bits]` (guaranteed 0 when `en == 1`)
/// for `t_off = t - t_lo` (`t_lo` bits of `r` are `0` when `en == 1`; `r[t_lo - 1]` is extra clean if `t_bits < t_lo`)!
fn add_y_mod_r_dyn_window(
    b: &mut Builder,
    t_lo: usize,
    t_hi: usize,
    t_bits: usize,
    r: &[u16],
    reg: &[u16],
    y_ext: &[u16],
    aux0: u16,
    fire: u16,
    all_wires: &[u16],
) {
    let n = r.len();
    let ylen = y_ext.len();
    assert!(t_lo >= 2 && t_hi < n && t_lo <= t_hi && t_bits < t_lo);
    assert!((t_hi - t_lo) < (1usize << t_bits));

    // aux0 = [r[0..t_lo] == 0] & [r[t_lo..=t_hi] != 0]
    //      = [r[0..t_lo] == 0] ^ [r[0..=t_hi] == 0]
    let toggle_en = |b: &mut Builder| {
        let p1 = disjoint_pool(all_wires, &[&r[0..t_lo], &[aux0]]);
        b.zero_test(&[], &r[0..t_lo], aux0, &p1);
        let p2 = disjoint_pool(all_wires, &[&r[0..=t_hi], &[aux0]]);
        b.zero_test(&[], &r[0..=t_hi], aux0, &p2);
    };
    toggle_en(b);

    // Store t_off = t - t_lo (0 ..= t_hi - t_lo) into r[0..t_bits] (guaranteed 0 when aux0 == 1!),
    // leaving r[t_lo - 1] clean `0` (since t_bits < t_lo) as `aux_s`!
    let t_reg = &r[0..t_bits];
    let aux_s = r[t_lo - 1];
    let toggle_treg = |b: &mut Builder| {
        address_624(b,all_wires,aux0,fire,t_reg,false,&r[t_lo..=t_hi],|i| i);
    };
    toggle_treg(b);

    // STEP A: Low `t` bits: `reg[0..t] += y_ext[0..t]` -> carry into `fire` -> propagate into `reg[t..n] mod r[t..n]` -> uncompute `fire`!
    // Runs ONCE (outside the 256-step loop), using `aux_s = r[t_lo - 1]` (clean 0 when aux0 == 1)!
    for tv in t_lo..=t_hi {
        let toff = tv - t_lo;
        let pool_eq = disjoint_pool(all_wires, &[t_reg, &[aux0, aux_s]]);
        b.eq_const(&[aux0], t_reg, toff, aux_s, &pool_eq);
        // Now aux_s === aux0 & [t == tv] (when aux0==1; dirty when aux0==0 -> Iron Law: include aux0!)
        let pool_lo = disjoint_pool(all_wires, &[&reg[..tv], &y_ext[..tv], &[aux0, aux_s, fire]]);
        b.ttk_ctrl_add(&[aux0, aux_s], &y_ext[..tv], &reg[..tv], Some(fire), &pool_lo);
        b.eq_const(&[aux0], t_reg, toff, aux_s, &pool_eq);
        inc_mod_m_ctrl(b, fire, &reg[tv..n], &r[tv..n], aux_s, all_wires);
        b.eq_const(&[aux0], t_reg, toff, aux_s, &pool_eq);
        b.ttk_lt(&[aux0, aux_s], &reg[..tv], &y_ext[..tv], fire, &pool_lo);
        b.eq_const(&[aux0], t_reg, toff, aux_s, &pool_eq);
    }

    // STEP B: Upper `reg[t..n] <- (reg[t..n] + (y_ext >> t)) mod r[t..n]`!
    // Barrel-rotate `y_ext[t_lo..ylen]` RIGHT by `t_off` (in `t_reg`), controlled on `aux0`!
    let y_hi = &y_ext[t_lo..ylen];
    let l_steps = y_hi.len();
    {
        let pool_rot = disjoint_pool(all_wires, &[y_hi, t_reg, &[aux0]]);
        b.barrel_rot_right(&[aux0], y_hi, t_reg, &pool_rot);
    }

    // Helper: `double_mod_odd_dyn(bit_in_opt, tv_cap_opt)` on `reg[t..n]` mod `r[t..n]`, leaving `reg[t_lo..t]` untouched!
    // Uses 1-CCX Step-2 injection into `fire` BEFORE Step 1 shift (eliminating the `t_hi-t_lo+1` eq_const Step-2 loop!)
    // plus fused `sel_prefix_cond_clean` (Step 1) and `sel_one_hot_cond_clean` (Step 5) whenever clean tree ancillas fit!
    let tree_anc: Option<&[u16]> = if t_bits == 1 {
        Some(&[])
    } else if 2 * t_bits + 1 <= t_lo {
        Some(&r[t_bits..2 * t_bits])
    } else {
        None
    };
    let n_span = t_hi - t_lo + 1;
    let double_mod_odd_dyn = |b: &mut Builder, bit_in: Option<u16>, tv_cap_opt: Option<usize>| {
        // 1 + 2. Preload `fire = aux0 & bi` (1 CCX!) then shift `reg[t..n]` left by 1 into `fire`!
        // At `i == t`, `fire (= bi)` swaps directly into `reg[t]`! For guarded top steps (`tv_cap_opt = Some(tv_cap)`),
        // immediately after `i == tv_cap`, if `aux_s == 0` (`t > tv_cap`), clear `fire ^= aux0 & bi` (4 CCX total)!
        if let Some(bi) = bit_in {
            b.ccx(aux0, bi, fire);
        }
        if let Some(anc) = tree_anc {
            let mut leaf = |b: &mut Builder, idx: usize| {
                let i = t_lo + idx;
                let pool_sw = disjoint_pool(all_wires, &[t_reg, anc, &[aux0, aux_s, fire, reg[i]]]);
                b.cx(fire, reg[i]);
                b.mcx_dirty(&[aux0, aux_s, reg[i]], fire, &pool_sw);
                b.cx(fire, reg[i]);
                if let (Some(bi), Some(tv_cap)) = (bit_in, tv_cap_opt) {
                    if i == tv_cap {
                        let pool_g = disjoint_pool(all_wires, &[t_reg, anc, &[aux0, aux_s, bi, fire]]);
                        b.x(aux_s);
                        b.mcx_dirty(&[aux0, aux_s, bi], fire, &pool_g);
                        b.x(aux_s);
                    }
                }
            };
            sel_prefix_cond_clean(b, aux0, t_reg, anc, aux_s, n_span, &mut leaf);
            b.cx(aux0, aux_s);
        } else {
            let pool_eq = disjoint_pool(all_wires, &[t_reg, &[aux0, aux_s]]);
            for i in t_lo..=t_hi {
                b.eq_const(&[aux0], t_reg, i - t_lo, aux_s, &pool_eq);
                let pool_sw = disjoint_pool(all_wires, &[t_reg, &[aux0, aux_s, fire, reg[i]]]);
                b.cx(fire, reg[i]);
                b.mcx_dirty(&[aux0, aux_s, reg[i]], fire, &pool_sw);
                b.cx(fire, reg[i]);
                if let (Some(bi), Some(tv_cap)) = (bit_in, tv_cap_opt) {
                    if i == tv_cap {
                        let pool_g = disjoint_pool(all_wires, &[t_reg, &[aux0, aux_s, bi, fire]]);
                        b.x(aux_s);
                        b.mcx_dirty(&[aux0, aux_s, bi], fire, &pool_g);
                        b.x(aux_s);
                    }
                }
            }
            b.cx(aux0, aux_s);
        }
        for i in t_hi + 1..n {
            b.cswap(aux0, fire, reg[i]);
        }
        // 3. Controlled sub: (reg[t_lo..n], fire) -= r[t_lo..n] (leaves reg[t_lo..t] untouched since r[t_lo..t]==0!)
        let pool_sub = disjoint_pool(all_wires, &[&r[t_lo..n], &reg[t_lo..n], &[aux0, fire]]);
        if n-t_lo >= 3 {
            signed_reduce_624(b,&r[t_lo..],&reg[t_lo..],fire,aux0,&pool_sub);
        } else {
            b.ttk_ctrl_sub(&[aux0], &r[t_lo..], &reg[t_lo..], Some(fire), &pool_sub);
            b.ttk_ctrl_add(&[fire], &r[t_lo..], &reg[t_lo..], None, &pool_sub);
        }
        // 5. Uncompute fire via aux0 & (1 ^ reg[t] ^ (bi & [t <= tv_cap]))
        b.cx(aux0, fire);
        if tv_cap_opt.is_none() {
            if let Some(bi) = bit_in {
                b.ccx(aux0, bi, fire);
            }
        }
        if let Some(anc) = tree_anc {
            // Apply the guarded input XOR in the data basis once.
            if t_bits >= 2 {
                let mask = |b: &mut Builder| {
                    if let (Some(bi),Some(cap)) = (bit_in,tv_cap_opt) {
                        for &v in &reg[t_lo..=cap] { b.cx(bi,v); }
                    }
                };
                let pool = disjoint_pool(all_wires,&[t_reg,anc,reg,&[aux0,fire]]);
                mask(b);
                tree_dot_624(b,aux0,t_reg,anc,&reg[t_lo..=t_hi],&[aux0],fire,&pool);
                mask(b);
            } else {
                sel_one_hot_cond_clean(b,aux0,t_reg,anc,n_span,&mut |b,i,ind| {
                    let v = reg[t_lo+i];
                    let bi = bit_in.filter(|_| tv_cap_opt.is_some_and(|t| t_lo+i<=t));
                    if let Some(x) = bi { b.cx(x,v); }
                    let pool = disjoint_pool(all_wires,&[t_reg,&[aux0,v,fire]]);
                    b.mcx_dirty(&[aux0,ind,v],fire,&pool);
                    if let Some(x) = bi { b.cx(x,v); }
                });
            }
        } else {
            if let (Some(bi), Some(tv_cap)) = (bit_in, tv_cap_opt) {
                for tv in t_lo..=tv_cap {
                    let pool_eq = disjoint_pool(all_wires, &[t_reg, &[aux0, bi, fire]]);
                    b.eq_const(&[aux0, bi], t_reg, tv - t_lo, fire, &pool_eq);
                }
            }
            for tv in t_lo..=t_hi {
                let pool_eq = disjoint_pool(all_wires, &[t_reg, &[aux0, reg[tv], fire]]);
                b.eq_const(&[aux0, reg[tv]], t_reg, tv - t_lo, fire, &pool_eq);
            }
        }
    };

    // L halvings (`reg[t..n] *= 2^{-L} mod r_odd`):
    for _ in 0..l_steps {
        b.reverse(|b| double_mod_odd_dyn(b, None, None));
    }
    // L doublings with guarded bit_in on the top `t_hi - t_lo` positions (preventing rotated-around low bits!):
    let max_toff = t_hi - t_lo;
    for k in (0..l_steps).rev() {
        if l_steps - k <= max_toff {
            let tv_cap = t_hi.min(t_lo + l_steps - k - 1);
            double_mod_odd_dyn(b, Some(y_hi[k]), Some(tv_cap));
        } else {
            double_mod_odd_dyn(b, Some(y_hi[k]), None);
        }
    }

    // Restore y_hi, t_reg, aux0!
    {
        let pool_rot = disjoint_pool(all_wires, &[y_hi, t_reg, &[aux0]]);
        b.barrel_rot_left(&[aux0], y_hi, t_reg, &pool_rot);
    }
    toggle_treg(b);
    toggle_en(b);
}

/// B4-09 (exact): Unified low-ctz `add_y_mod_r` covering ALL `0 <= t < k_lim` (`k_lim = 15.min(n)`)
/// in ONE single `ylen`-step loop (replacing 5 separate windows `t=0, 1, 2..3, 4..7, 8..14`!).
/// Strict identity when `t >= k_lim` (`r[0..k_lim] == 0`).
fn add_y_mod_r_low_unified(
    b: &mut Builder,
    k_lim: usize,
    r: &[u16],
    reg: &[u16],
    y_ext: &[u16],
    aux0: u16,
    fire: u16,
    all_wires: &[u16],
) {
    let n = r.len();
    let ylen = y_ext.len();
    assert!(k_lim >= 2 && k_lim <= n);

    // Step A: Low `t` bits (`1 <= tv < k_lim`): `reg[0..tv] += y_ext[0..tv]`, propagate carry into `reg[tv..n] mod r[tv..n]` (ONCE!).
    for tv in 1..k_lim {
        let pool_e = disjoint_pool(all_wires, &[&r[0..=tv], &[aux0]]);
        b.zero_test(&[r[tv]], &r[0..tv], aux0, &pool_e);
        let pool_lo = disjoint_pool(all_wires, &[&reg[..tv], &y_ext[..tv], &[aux0, fire]]);
        b.ttk_ctrl_add(&[aux0], &y_ext[..tv], &reg[..tv], Some(fire), &pool_lo);
        inc_mod_m_ctrl(b, fire, &reg[tv..n], &r[tv..n], r[0], all_wires);
        b.ttk_lt(&[aux0], &reg[..tv], &y_ext[..tv], fire, &pool_lo);
        b.zero_test(&[r[tv]], &r[0..tv], aux0, &pool_e);
    }

    // Step B: Single fused `double_low_k(start_t, bit_in)` acting ONLY when `start_t <= t < k_lim`!
    // Leaves `reg[0..t]` 100% untouched; doubles `reg[t..n]` mod `r[t..n]` and injects `bit_in` at `reg[t]`.
    let double_low_k = |b: &mut Builder, start_t: usize, bit_in: Option<u16>| {
        assert!(start_t < k_lim);
        let mut excl_bi: Vec<u16> = Vec::with_capacity(3);
        excl_bi.push(aux0);
        excl_bi.push(fire);
        if let Some(bi) = bit_in { excl_bi.push(bi); }
        let pool_m = disjoint_pool(all_wires, &[r, reg, &excl_bi]);
        let pool_rest = &pool_m[..];
        // 1. Track `aux0 = [start_t <= t <= i]` for `i = start_t..k_lim` and shift `reg[t..n]` left into `fire`.
        for i in start_t..k_lim {
            if i == 0 {
                b.cx(r[0], aux0);
            } else {
                let pool_z = disjoint_pool(all_wires, &[&r[0..=i], &[aux0]]);
                b.zero_test(&[r[i]], &r[0..i], aux0, &pool_z);
            }
            b.cswap(aux0, fire, reg[i]);
        }
        for i in k_lim..n {
            b.cswap(aux0, fire, reg[i]);
        }

        // Fold the marker into the data basis, then use one carry
        // sweep for the signed difference and the high borrow.
        if let Some(bi) = bit_in {
            first_bit_624(b,&r[..k_lim],&reg[..k_lim],true,&[aux0,bi],fire,pool_rest);
        }
        if n >= 3 {
            signed_reduce_624(b,r,reg,fire,aux0,pool_rest);
        } else {
            b.ttk_ctrl_sub(&[aux0],r,reg,Some(fire),pool_rest);
            b.ttk_ctrl_add(&[fire],r,reg,None,pool_rest);
        }
        b.cx(aux0,fire);
        if let Some(bi) = bit_in { b.ccx(aux0,bi,fire); }
        first_bit_624(b,&r[..k_lim],&reg[..k_lim],false,&[aux0],fire,pool_rest);

        // 6. Uncompute `aux0 = [start_t <= t < k_lim] = [r[0..start_t] == 0] ^ [r[0..k_lim] == 0]`.
        if start_t == 0 {
            b.x(aux0);
            let pool_z = disjoint_pool(all_wires, &[&r[0..k_lim], &[aux0]]);
            b.zero_test(&[], &r[0..k_lim], aux0, &pool_z);
        } else {
            let p1 = disjoint_pool(all_wires, &[&r[0..start_t], &[aux0]]);
            b.zero_test(&[], &r[0..start_t], aux0, &p1);
            let p2 = disjoint_pool(all_wires, &[&r[0..k_lim], &[aux0]]);
            b.zero_test(&[], &r[0..k_lim], aux0, &p2);
        }
    };

    // Pre-halve `ylen` times (`2^{-ylen}`), then multiply by `2^t` (`k_lim - 1` guarded doublings)!
    for _ in 0..ylen {
        b.reverse(|b| double_low_k(b, 0, None));
    }
    for j in 0..k_lim - 1 {
        double_low_k(b, j + 1, None);
    }
    // Double `ylen` times injecting `y_ext[j]` (`reg_hi <- (2^t * reg_0 + y_ext) mod r_odd`)!
    for j in (0..ylen).rev() {
        double_low_k(b, 0, Some(y_ext[j]));
    }
    // Divide out `2^t` subtracting `y_ext[j]` for `j = 0..t` (`k_lim - 1` guarded reverse-doublings)!
    for j in 0..k_lim - 1 {
        b.reverse(|b| double_low_k(b, j + 1, Some(y_ext[j])));
    }
}

/// B4-09 (exact): 1-pass fused-ctz S7a 3-step swap `(r, R_r, Z_k) -> (r, k, Y_orig)` where `R_r = (-P * Z_k) mod r`.
/// Exploits `R_r[0..t] === (C * Z_k)[0..t]` to zero `reg[0..t]`, running ONE single `double_mod_even_m_fused`
/// pass across ALL `0 <= t = ctz(r) < n` (~1.10M CCX vs 3.71M CCX, 0 Hmr, 100% exact for all 1 <= r < 2^n)!
fn three_step_swap_s7a_fused(
    b: &mut Builder,
    r: &[u16],     // len n
    reg: &[u16],   // len n (R_r -> k)
    y_ext: &[u16], // len B (Z_k -> Y_orig)
    aux0: u16,     // clean 0 -> 0
    fire: u16,     // clean 0 -> 0
    prime: &PrimeSpec,
    all_wires: &[u16],
) {
    let n = r.len();
    let ylen = y_ext.len();
    let w_lo = n - 1;
    assert!(ylen >= w_lo && n >= 2);
    let pool_ry = disjoint_pool(all_wires, &[reg, y_ext, &[fire]]);
    let xor_lo = |b: &mut Builder, src: &[u16], dst: &[u16]| {
        let pool_cp = disjoint_pool(all_wires, &[r, src, dst]);
        let pass = |b: &mut Builder| {
            for i in 0..w_lo {
                b.ccx(r[i + 1], src[i], dst[i]);
            }
        };
        pass(b);
        b.dec_dirty(&[], r, None, &pool_cp);
        pass(b);
        b.inc_dirty(&[], r, None, &pool_cp);
    };

    // 1. Zero `reg[0..t]` using `R_r mod 2^t === (C * Z_k) mod 2^t` -> `reg = 2^t * R_hi` (`reg[0..t] === 0^t`).
    let y_lo = &y_ext[..w_lo];
    let pool_y = disjoint_pool(all_wires, &[y_lo]);
    mul_c_inplace_mod2m(b, y_lo, &prime.c_naf, &pool_y);
    xor_lo(b, y_lo, reg);
    b.reverse(|b| mul_c_inplace_mod2m(b, y_lo, &prime.c_naf, &pool_y));

    // 2. `y_ext += reg` (`Q_r*r + k + 2^t * R_hi`), negate `reg` mod `r` (`reg = 2^t * ((-R_hi) mod r_odd)`).
    b.ttk_asym_add_sub(reg, y_ext, 0, false, fire, None, &pool_ry);
    {
        let pool = disjoint_pool(all_wires, &[r, reg, &[fire]]);
        b.x(fire);
        b.zero_test(&[], reg, fire, &pool);
        for &q in reg { b.cx(fire, q); }
        b.ttk_ctrl_add(&[fire], r, reg, None, &pool);
        b.inc_dirty(&[fire], reg, None, &pool);
        b.zero_test(&[], reg, fire, &pool);
        b.x(fire);
    }

    // 3. Single fused pass: halve `(ylen - t)` times -> double `ylen` times injecting `y_ext[j]` -> divide out `2^t`!
    for j in 0..w_lo {
        let pool_z = disjoint_pool(all_wires, &[&r[0..=j], &[aux0]]);
        b.x(aux0);
        b.zero_test(&[], &r[0..=j], aux0, &pool_z);
        b.reverse(|b| double_mod_even_m_fused(b, &[aux0], reg, r, None, fire, all_wires));
        b.zero_test(&[], &r[0..=j], aux0, &pool_z);
        b.x(aux0);
    }
    for _ in w_lo..ylen {
        b.reverse(|b| double_mod_even_m_fused(b, &[], reg, r, None, fire, all_wires));
    }
    for j in (0..ylen).rev() {
        double_mod_even_m_fused(b, &[], reg, r, Some(y_ext[j]), fire, all_wires);
    }
    for j in 0..w_lo {
        let pool_z = disjoint_pool(all_wires, &[&r[0..=j], &[aux0]]);
        b.zero_test(&[], &r[0..=j], aux0, &pool_z);
        b.reverse(|b| double_mod_even_m_fused(b, &[aux0], reg, r, Some(y_ext[j]), fire, all_wires));
        b.zero_test(&[], &r[0..=j], aux0, &pool_z);
    }

    // 4. Copy `y_ext[0..t] (= k[0..t])` into `reg[0..t]` -> `reg = k`; subtract `k` from `y_ext` -> `y_ext = Q_r*r + 2^t*R_hi`;
    //    copy `(C * k)[0..t] (= R_r[0..t])` into `y_ext[0..t]` (which is 0^t!) -> `y_ext = Q_r*r + R_r = Y_orig`!
    xor_lo(b, y_lo, reg);
    b.ttk_asym_add_sub(reg, y_ext, 0, true, fire, None, &pool_ry);
    let reg_lo = &reg[..w_lo];
    let pool_r = disjoint_pool(all_wires, &[reg_lo]);
    mul_c_inplace_mod2m(b, reg_lo, &prime.c_naf, &pool_r);
    xor_lo(b, reg_lo, y_lo);
    b.reverse(|b| mul_c_inplace_mod2m(b, reg_lo, &prime.c_naf, &pool_r));
}

/// Exact unitary `3-step swap` mod `r` (BOTH odd and even `r = 2^t * r_odd`, `1 <= r < 2^n`)!
/// Transforms `(r[0..n], reg[0..n]=B, y_ext[0..ylen]=Q*r+A) -> (r, A, Q*r+B)`
/// using `aux0` (clean 0 -> 0) and `fire` (clean 0 -> 0).
fn three_step_swap_mod_r(
    b: &mut Builder,
    r: &[u16],     // len n
    reg: &[u16],   // len n (B -> A)
    y_ext: &[u16], // len B or B+1 (must hold Q*r + A + B without overflow!)
    aux0: u16,     // clean 0 -> 0
    fire: u16,     // clean 0 -> 0
    all_wires: &[u16],
) {
    let n = r.len();
    assert_eq!(reg.len(), n);
    // Note: `ttk_asym_add_sub(reg, y_ext)` does NOT touch `r`, so `r` stays available in `pool_ry`
    // giving 240+ dirty wires (>= 128) for the O(m) Gidney incrementer in `dec_dirty`!
    let pool_ry = disjoint_pool(all_wires, &[reg, y_ext, &[fire]]);

    // Step 1: y_ext += reg
    b.ttk_asym_add_sub(reg, y_ext, 0, false, fire, None, &pool_ry);

    // Step 2a: Negate reg mod r (`if reg != 0: reg <- r - reg`) -> reg = (-B) mod r!
    {
        let pool = disjoint_pool(all_wires, &[r, reg, &[fire]]);
        b.x(fire);
        b.zero_test(&[], reg, fire, &pool); // fire = [reg != 0]
        // reg <- ~reg (controlled on fire!)
        for &q in reg { b.cx(fire, q); }
        // reg += r + 1 (controlled on fire!) -> r - reg_old!
        b.ttk_ctrl_add(&[fire], r, reg, None, &pool);
        b.inc_dirty(&[fire], reg, None, &pool);
        // Uncompute fire = [reg_new != 0] (since r - B == 0 <=> B == 0 for 0 <= B < r!)
        b.zero_test(&[], reg, fire, &pool);
        b.x(fire);
    }

    // The 624 path has a clean digit and a clean selector.
    // A matched pair of sweeps rotates the low payload back.
    if b.opt627 && n==128 && y_ext.len()>=n {
        let y=y_ext;
        let pool=disjoint_pool(all_wires,&[r,reg,&[aux0,fire]]);
        // Add y mod 2^t. In the descending TTK sweep each
        // target is last used just before the selected sum tap.
        // Toggle the selector once, immediately below the first one.
        let a=&y[..n];
        for i in 1..n { b.cx(a[i],reg[i]); }
        for i in (1..n-1).rev() { b.cx(a[i],a[i+1]); }
        for i in 0..n-1 { b.ccx(reg[i],a[i],a[i+1]); }
        // Cache the common zero prefix of each block on fire.
        for start in (0..n-1).step_by(12).rev() {
            b.zero_test(&[],&r[..start],fire,&pool);
            for i in (start..(start+12).min(n-1)).rev() {
                b.ccx(reg[i],a[i],a[i+1]);
                b.zero_test(&[fire,r[i+1]],&r[start..=i],aux0,&pool);
                b.ccx(aux0,a[i],reg[i]);
            }
            b.zero_test(&[],&r[..start],fire,&pool);
        }
        b.x(r[0]); b.cx(r[0],aux0); b.x(r[0]);
        for i in 1..n-1 { b.cx(a[i],a[i+1]); }
        for i in 1..n { b.cx(a[i],reg[i]); }

        // On complemented reg the incoming carry at t equals
        // [reg_low < a_low]. Read it as the difference of two taps.
        let carry=|b:&mut Builder| {
            let sweep=|b:&mut Builder| {
                b.xs(reg);
                for i in 1..n { b.cx(a[i],reg[i]); }
                for i in (1..n-1).rev() { b.cx(a[i],a[i+1]); }
                for i in 0..n-1 { b.ccx(reg[i],a[i],a[i+1]); }
            };
            first_bit_624(b,r,a,false,&[],aux0,&pool);
            sweep(b);
            first_bit_624(b,r,a,false,&[],aux0,&pool);
            b.reverse(sweep);
        };
        carry(b);
        // A reduced high word plus one fits even when r is maximal.
        // Compute consecutive binary digits of t = ctz(r) by
        // toggling the root of a dirty chain. The difference at
        // node i is [t >= i]. Four pairs restore the entire loan.
        let rotate=|b:&mut Builder,word:&[u16],sel:u16| {
            let w=disjoint_pool(all_wires,&[word,r,&[sel]]);
            let build=|b:&mut Builder| {
                for i in 1..128 { b.ccx(w[i-1],r[i-1],w[i]); }
            };
            b.xs(&r[..127]);
            build(b);
            for j in 0..=7 {
                let mask=((1usize<<j)^((1usize<<j)>>1))&127;
                let tap=|b:&mut Builder| {
                    for i in 1usize..128 {
                        if (((i^(i-1))&mask).count_ones()&1)!=0 { b.cx(w[i],sel); }
                    }
                };
                tap(b);
                b.reverse(build);
                b.x(w[0]);
                build(b);
                tap(b);
                if j<7 { b.rot_right(&[sel],word,1<<j,&w); }
            }
            b.reverse(build);
            b.xs(&r[..127]);
        };
        let turn=|b:&mut Builder| rotate(b,reg,fire);
        turn(b);
        b.inc_dirty(&[aux0],reg,None,&pool);
        b.reverse(turn);
        reduce_624(b,r,reg,fire);
        b.x(fire);
        // The reduction wrapped iff carry and the final high word
        // is zero. Echo a dirty suffix scan through the first-set tap.
        let w=&pool[..n];
        b.xs(reg);
        for root in [false,true] {
            let scan=|b:&mut Builder| {
                if root { b.cx(reg[n-1],w[n-1]); }
                for i in (0..n-1).rev() { b.ccx(reg[i],w[i+1],w[i]); }
            };
            scan(b);
            first_bit_624(b,r,w,false,&[aux0],fire,&pool[n..]);
            b.reverse(scan);
        }
        b.xs(reg);
        carry(b);
        // Expose y >> t. The wrapped t bits will be masked out.
        let align=|b:&mut Builder| rotate(b,y,aux0);
        align(b);
        let pivot=|b:&mut Builder| {
            for i in (1..n-1).rev() {
                b.x(r[i]);b.cswap(r[i],reg[i],reg[i+1]);b.x(r[i]);
            }
        };
        let digit=|b:&mut Builder,bit:Option<(u16,bool)>| {
            let tap=|b:&mut Builder|if let Some((q,guard))=bit{
                if guard {b.ccx(aux0,q,fire);}else{b.cx(q,fire);}
            };
            tap(b);
            for &q in reg {b.swap(fire,q);}
            pivot(b);
            b.x(r[0]);b.cswap(r[0],reg[0],reg[1]);b.x(r[0]);
            b.reverse(pivot);
            reduce_624(b,r,reg,fire);
            b.x(fire);tap(b);
            first_bit_624(b,r,reg,false,&[],fire,&pool);
        };
        for _ in y {b.reverse(|b|digit(b,None));}
        for (j,&q) in y.iter().rev().enumerate() {
            if j<n {b.prefix_zero_624(&[r[j]],&r[..j],aux0,fire);}
            digit(b,Some((q,j<n-1)));
        }
        b.x(aux0);
        b.reverse(align);
    } else if b.opt627 && B4_09_FUSED_CTZ_SWAP && n >= 2 {
        let k_lim = n.min(15);
        add_y_mod_r_low_unified(b, k_lim, r, reg, y_ext, aux0, fire, all_wires);
        if n > 15 {
            let t_bits15 = ((n - 15).next_power_of_two().trailing_zeros() as usize).max(1);
            assert!(2 * t_bits15 + 1 <= 15, "n={} exceeds 7-bit ctz tree window", n);
            add_y_mod_r_dyn_window(b, 15, n - 1, t_bits15, r, reg, y_ext, aux0, fire, all_wires);
        }
    } else {
        add_y_mod_r_fixed_t(b, 0, r, reg, y_ext, aux0, fire, all_wires);
        if n > 1 { add_y_mod_r_fixed_t(b, 1, r, reg, y_ext, aux0, fire, all_wires); }
        if n > 2 {
            let hi2 = (n - 1).min(3);
            add_y_mod_r_dyn_window(b, 2, hi2, 1, r, reg, y_ext, aux0, fire, all_wires);
        }
        if n > 4 {
            let hi4 = (n - 1).min(7);
            add_y_mod_r_dyn_window(b, 4, hi4, 2, r, reg, y_ext, aux0, fire, all_wires);
        }
        if n > 8 {
            let hi8 = (n - 1).min(14);
            let t_bits8 = ((hi8 - 8 + 1).next_power_of_two().trailing_zeros() as usize).max(1);
            add_y_mod_r_dyn_window(b, 8, hi8, t_bits8, r, reg, y_ext, aux0, fire, all_wires);
        }
        if n > 15 {
            let t_bits15 = ((n - 15).next_power_of_two().trailing_zeros() as usize).max(1);
            assert!(2 * t_bits15 + 1 <= 15, "n={} exceeds 7-bit ctz tree window", n);
            add_y_mod_r_dyn_window(b, 15, n - 1, t_bits15, r, reg, y_ext, aux0, fire, all_wires);
        }
    }

    // Step 3: y_ext -= reg (now y_ext = Q*r + B!)
    b.ttk_asym_add_sub(reg, y_ext, 0, true, fire, None, &pool_ry);
}

// =========================================================================
// 4. STAGE 3c (`Detail A`: Z_exact -> g * Z_exact) & STAGE 6 (`Detail B`: Z^{m_gu})
// =========================================================================

/// Controlled `t11k` Phase A multiplying `y[0..n_steps]` by `g[0..m_len]` using `carry[0..m_len]` (starts 0, ends 0)
/// and `c_out` (starts 0, ends 0) and `and_clean` (guaranteed 0 throughout `0..n_steps`, e.g., `y[B-1]` since `g >= 2`!)
/// When `g >= 2` (`bl(g) >= k_lo >= 2`), `Z_exact < 2^{B + 1 - k_lo}`, so `y[B + 1 - k_lo .. B] === 0^{k_lo - 1}`!
/// After `n_steps = B + 1 - k_lo`, `carry[0..k_lo-1]` holds the exact top `k_lo - 1` bits of `g * Z_exact`
/// and `carry[k_lo-1..m_len] === 0`, so swapping `carry[0..k_lo-1] <-> y[n_steps..B]` finishes `y <- g * Z_exact`!
fn t11k_mul_y_by_g_ctrl(
    b: &mut Builder,
    en: u16,
    g: &[u16],
    carry: &[u16],
    c_out: u16,
    y: &[u16],
    k_lo: usize, // guaranteed bl(g) >= k_lo >= 2!
    all_wires: &[u16],
) {
    let m = g.len();
    let b_bits = y.len();
    assert_eq!(carry.len(), m);
    assert!(k_lo >= 2 && k_lo <= b_bits);
    let n_steps = b_bits + 1 - k_lo;

    if b.opt627 && b_bits==255 && k_lo==3 {
        // With C < g, the reverse digit on (C,!bit) gives
        // C + bit*g and its overflow. Only the final permutation
        // depends on the virtual shifts of the active carry.
        let mut ring=carry.to_vec();
        let mut out=Vec::new();
        for &bit in &y[..n_steps] {
            let d=disjoint_pool(all_wires,&[g,&ring,&[en,bit]]);
            b.cx(en,bit);
            b.reverse(|b|gated_reduce_624(b,g,&ring,bit,en,&d));
            // Reverse reduction with !bit gives !bit XOR [sum<g],
            // i.e. the overflow, without a separate top wire.
            out.push(ring[0]);
            ring.rotate_left(1);
            ring[m-1]=bit;
        }
        out.extend(ring);
        let dest=[&y[..n_steps],carry].concat();
        for i in 0..dest.len() {
            if dest[i]==out[i]{continue;}
            let j=i+1+dest[i+1..].iter().position(|&q|q==out[i]).unwrap();
            b.cswap(en,dest[i],dest[j]);
            let p=out.iter().position(|&q|q==dest[i]).unwrap();out.swap(i,p);
        }
        for i in 0..k_lo-1 {b.cswap(en,carry[i],y[n_steps+i]);}
        return;
    }

    for j in 0..n_steps {
        let yj = y[j];
        let pool = disjoint_pool(all_wires, &[g, carry, &[en, c_out, yj]]);
        // 1 & 2. (carry, c_out) += (en & yj) * g (strictly no-op when en==0!)
        b.ttk_ctrl_add(&[en, yj], g, carry, Some(c_out), &pool);
        // 3. Uncompute yj via en & (1 ^ c_out ^ [carry < g])
        b.cx(en, yj);
        b.ccx(en, c_out, yj);
        b.ttk_lt(&[en], carry, g, yj, &pool);
        // 4. Controlled shift right: yj <- carry[0], carry <- [carry[1..m], c_out], c_out <- 0
        b.cswap(en, yj, carry[0]);
        for i in 0..m - 1 {
            b.cswap(en, carry[i], carry[i + 1]);
        }
        b.cswap(en, carry[m - 1], c_out);
    }
    // Swap remaining top `k_lo - 1` bits from carry[0..k_lo-1] into y[n_steps..b_bits]!
    // Note: if k_lo - 1 > m, wait: `bl(g) >= k_lo` implies `m >= bl(g) >= k_lo > k_lo - 1` ALWAYS!
    for i in 0..(k_lo - 1) {
        b.cswap(en, carry[i], y[n_steps + i]);
    }
}

/// Default-on lever switch for Stage 3c (`Detail A`) dynamic-`sh` collapse (`bl(g) >= 16`).
const DIV_S3C_DYN_SH: bool = true;

// XOR of every predicate in the prefix traversal. A complete
// subtree contributes just en & parent, since sibling offsets
// cancel, even for arbitrary (nonzero) tree workspace.
fn prefix_total_624(
    b: &mut Builder, en: u16, addr: &[u16], anc: &[u16],
    out: u16, count: usize, parent: u16, disabled: bool,
) {
    if count == 0 { return; }
    if count == 1 << addr.len() {
        if parent == en {
            if !disabled { b.cx(en,out); }
        } else {
            b.ccx(en,parent,out);
            if disabled { b.cx(parent,out); }
        }
        return;
    }
    let j = addr.len()-1;
    let cur = anc[0];
    let half = 1 << j;
    b.ccx(parent,addr[j],cur);
    b.cx(parent,cur);
    prefix_total_624(b,en,&addr[..j],&anc[1..],out,count.min(half),cur,disabled);
    b.cx(parent,cur);
    if count > half {
        prefix_total_624(b,en,&addr[..j],&anc[1..],out,count-half,cur,disabled);
    }
    b.ccx(parent,addr[j],cur);
}

// Both TTK input basis changes have the same selector. Perform
// them in descending order, before a[i] changes at the next site.
fn dyn_basis_624(
    b: &mut Builder, en: u16, a: &[u16], x: &[u16], addr: &[u16],
    tree: &[u16], aux: u16, limit: usize,
) {
    for i in limit+1..a.len() { b.cx(a[i],x[i]); }
    for i in (limit+1..a.len()-1).rev() { b.cx(a[i],a[i+1]); }
    prefix_total_624(b,en,addr,tree,aux,limit,en,false);
    sel_prefix_cond_clean_rev_mode(b,en,addr,tree,aux,limit,&mut |b,j| {
        let i = j+1;
        b.cx(x[i],a[i+1]);
        b.ccx(aux,a[i],x[i]);
        b.cx(x[i],a[i+1]);
    },true);
}

/// First half of an add / compare pair. Leave the low selector
/// and upper differences in the TTK basis through the yj update.
/// Always finish with ttk_lt_dyn_sh on the same slices.
#[allow(clippy::too_many_arguments)]
fn ttk_ctrl_add_dyn_sh(
    b: &mut Builder,
    en: u16,
    yj: u16,
    a: &[u16],        // len n (g in a[sh..n])
    b_reg: &[u16],    // len n (carry in b_reg[sh..n])
    cout: u16,        // clean 0 when en == 1
    sh_reg: &[u16],   // len sh_bits, holds sh in 0..=max_sh when en == 1
    tree_anc: &[u16], // len sh_bits, clean 0 when en == 1
    aux_s: u16,       // clean 0 when en == 1
    max_sh: usize,    // <= n - 16
    all_wires: &[u16],
) {
    let n = a.len();
    assert_eq!(b_reg.len(), n);
    assert!(max_sh >= 1 && max_sh + 1 < n);

    let pool_step = disjoint_pool(all_wires, &[a, b_reg, sh_reg, tree_anc, &[en, yj, cout, aux_s]]);

    // Optional clean-spare cache (`627 = en & yj`) when `b.spare` is active (`ITEM 12 R2`)!
    let cached_spare = b.spare;
    let en_eff: Vec<u16> = if cached_spare {
        b.ccx(en, yj, 627);
        b.spare = false;
        vec![627]
    } else {
        vec![en, yj]
    };

    // Delay step 1 past step 2 to share the selector with step 3.
    let basis = |b: &mut Builder| dyn_basis_624(b,en,a,b_reg,sh_reg,tree_anc,aux_s,max_sh);
    // Step 2: cout ^= (en & yj) & a[n - 1]
    {
        let mut cc = Vec::with_capacity(en_eff.len() + 1);
        cc.extend_from_slice(&en_eff);
        cc.push(a[n - 1]);
        b.mcx_dirty(&cc, cout, &pool_step);
    }
    basis(b);
    // Step 4: for i in sh .. n - 1: ccx(b_reg[i], a[i], a[i + 1]) (leaves aux_s = aux_s0 ^ en!)
    {
        let mut leaf = |b: &mut Builder, i: usize| {
            b.mcx_dirty(&[aux_s, b_reg[i], a[i]], a[i + 1], &pool_step);
        };
        sel_prefix_cond_clean_mode(b, en, sh_reg, tree_anc, aux_s, max_sh + 1, &mut leaf,true);
        for i in max_sh + 1..n - 1 {
            b.ccx(b_reg[i], a[i], a[i + 1]);
        }
    }
    // Step 5: cout ^= (en & yj) & b_reg[n - 1] & a[n - 1]
    {
        let mut cc = Vec::with_capacity(en_eff.len() + 2);
        cc.extend_from_slice(&en_eff);
        cc.push(b_reg[n - 1]);
        cc.push(a[n - 1]);
        b.mcx_dirty(&cc, cout, &pool_step);
    }
    // Step 6 + Step 7 (upper guaranteed-active slice i = n - 1 down to max_sh + 1)
    if en_eff.len() == 1 {
        let ce = en_eff[0];
        b.ccx(ce, a[n - 1], b_reg[n - 1]);
        for i in (max_sh + 1..=n - 2).rev() {
            b.ccx(b_reg[i], a[i], a[i + 1]);
            b.ccx(ce, a[i], b_reg[i]);
        }
    } else {
        // Alternating dirty wire `d` for `en & yj` on `max_sh + 1 .. n` (`3` CCX/bit vs `4` CCX/bit)!
        let d = pool_step[0];
        let mut df = false;
        b.ccx(d, a[n - 1], b_reg[n - 1]);
        b.ccx(en, yj, d);
        df = !df;
        b.ccx(d, a[n - 1], b_reg[n - 1]);
        for i in (max_sh + 1..=n - 2).rev() {
            b.ccx(b_reg[i], a[i], a[i + 1]);
            b.ccx(d, a[i], b_reg[i]);
            b.ccx(en, yj, d);
            df = !df;
            b.ccx(d, a[i], b_reg[i]);
        }
        if df {
            b.ccx(en, yj, d);
        }
    }
    // Step 7 (dynamic slice i = max_sh down to 0; aux_s enters at aux_s0 ^ en and exits restored at aux_s0!)
    {
        let mut leaf = |b: &mut Builder, i: usize| {
            let e = pool_step[0];
            let q = pool_step[1];
            // Share e's two states across carry cleanup and sum.
            // The carry reads the old b_reg[i] before any sum tap.
            b.ccx(e,b_reg[i],a[i+1]);
            b.ccx(aux_s,a[i],e);
            b.ccx(e,b_reg[i],a[i+1]);
            if cached_spare {
                b.ccx(e,627,b_reg[i]);
                b.ccx(aux_s,a[i],e);
                b.ccx(e,627,b_reg[i]);
            } else {
                b.ccx(e,q,b_reg[i]);
                b.ccx(en,yj,q);
                b.ccx(e,q,b_reg[i]);
                b.ccx(aux_s,a[i],e);
                b.ccx(e,q,b_reg[i]);
                b.ccx(en,yj,q);
                b.ccx(e,q,b_reg[i]);
            }
        };
        sel_prefix_cond_clean_rev_mode(b, en, sh_reg, tree_anc, aux_s, max_sh + 1, &mut leaf,true);
    }
    // The comparison will restore the basis. Its input complement
    // commutes with the basis since each net x update is an XOR
    // independent of the original x.
    if cached_spare {
        b.spare = true;
        b.ccx(en, yj, 627);
    }
}

/// Second half of the pair. Apply the original high-bit tap after
/// restoring the shared basis. The target is never a carry control.
#[allow(clippy::too_many_arguments)]
fn ttk_lt_dyn_sh(
    b: &mut Builder,
    en: u16,
    b_reg: &[u16],    // len n (carry in b_reg[sh..n])
    a: &[u16],        // len n (g in a[sh..n])
    tgt: u16,         // yj
    sh_reg: &[u16],   // len sh_bits
    tree_anc: &[u16], // len sh_bits
    aux_s: u16,
    max_sh: usize,
    all_wires: &[u16],
) {
    let n = a.len();
    assert_eq!(b_reg.len(), n);
    assert!(max_sh >= 1 && max_sh + 1 < n);

    let pool_step = disjoint_pool(all_wires, &[a, b_reg, sh_reg, tree_anc, &[en, tgt, aux_s]]);

    let basis = |b: &mut Builder| dyn_basis_624(b,en,a,b_reg,sh_reg,tree_anc,aux_s,max_sh);
    let step4_fwd = |b: &mut Builder| {
        let mut leaf = |b: &mut Builder, i: usize| {
            b.mcx_dirty(&[aux_s, b_reg[i], a[i]], a[i + 1], &pool_step);
        };
        sel_prefix_cond_clean_mode(b, en, sh_reg, tree_anc, aux_s, max_sh + 1, &mut leaf,true);
        for i in max_sh + 1..n - 1 {
            b.ccx(b_reg[i], a[i], a[i + 1]);
        }
    };

    // ttk_lt(b_reg, a) === ttk_gt(a, b_reg): flip b_reg, run TTK carry out of a + ~b_reg, uncompute!
    b.xs(b_reg);
    step4_fwd(b);
    b.mcx_dirty(&[en, b_reg[n - 1], a[n - 1]], tgt, &pool_step);
    b.reverse(|b| step4_fwd(b));
    b.reverse(basis);
    b.ccx(en, a[n - 1], tgt);
    b.xs(b_reg);
}

/// Case 2 of Stage 3c (`16 <= bl(g) <= m_fin <= n`): collapses ALL `m_fin in 16..=n` into ONE
/// dynamic-`sh` Phase A pass using the `15` guaranteed clean top zeros `y[B - 15 .. B]`!
fn stage3c_g_scale_y_dyn_ge16(
    b: &mut Builder,
    l: &[u16],     // len n + 1 ([g (0..m_fin) | 0 | rev(W_pos)])
    r_reg: &[u16], // len n + 1 ([0^{m_fin} | 1 | rev(r')[1..]])
    y: &[u16],     // len B (Z_exact -> g * Z_exact; y[B-15..B] === 0^{15} when bl(g) >= 16!)
    fire: u16,     // clean 0 -> 0
    all_wires: &[u16],
) {
    let n = l.len() - 1;
    let b_bits = y.len();
    const K_SPLIT: usize = 16;
    const TOP_ZERO: usize = K_SPLIT - 1; // 15 clean zeros in y[b_bits - 15 .. b_bits] when en == 1!
    assert!(n > K_SPLIT && b_bits >= K_SPLIT);

    let max_sh = n - K_SPLIT;
    let sh_bits = ((max_sh + 1).next_power_of_two().trailing_zeros() as usize).max(1);
    assert!(2 * sh_bits + 1 <= TOP_ZERO, "n={} requires 2*sh_bits+1={} > 15", n, 2 * sh_bits + 1);

    let n_steps = b_bits - TOP_ZERO;
    let sh_reg = &y[b_bits - sh_bits..b_bits];
    let tree_anc = &y[b_bits - 2 * sh_bits..b_bits - sh_bits];
    let aux_s = y[b_bits - 2 * sh_bits - 1];
    let en = fire;

    // 1. Compute `en = [m_fin >= 16] & [l[15..m_fin] != 0]`
    //              = [r_reg[0..16] == 0] ^ sum_{mv=16..=n} ([r_reg[0..mv] == 0] & r_reg[mv] & [l[15..mv] == 0])!
    let toggle_en = |b: &mut Builder| {
        let p0 = disjoint_pool(all_wires, &[&r_reg[0..K_SPLIT], &[en]]);
        b.zero_test(&[], &r_reg[0..K_SPLIT], en, &p0);
        for mv in K_SPLIT..=n {
            let mut z = Vec::with_capacity(mv + (mv - (K_SPLIT - 1)));
            z.extend_from_slice(&r_reg[0..mv]);
            z.extend_from_slice(&l[K_SPLIT - 1..mv]);
            let pm = disjoint_pool(all_wires, &[&z, &[r_reg[mv], en]]);
            b.zero_test(&[r_reg[mv]], &z, en, &pm);
        }
    };
    toggle_en(b);

    // 2. Compute `sh = n - m_fin` (`0..=max_sh`) into `sh_reg`, inspecting ONLY `r_reg[15..=mv]`
    //    so the exact same helper uncomputes `sh_reg` after `r_reg[0..15]` holds `carry[0..15]`!
    let toggle_sh_reg = |b: &mut Builder| {
        for mv in K_SPLIT..n {
            let sh = n - mv;
            let pool_m = disjoint_pool(all_wires, &[&r_reg[TOP_ZERO..=mv], &[en, aux_s]]);
            b.zero_test(&[en, r_reg[mv]], &r_reg[TOP_ZERO..mv], aux_s, &pool_m);
            for bit in 0..sh_bits {
                if (sh >> bit) & 1 != 0 {
                    b.ccx(en, aux_s, sh_reg[bit]);
                }
            }
            b.zero_test(&[en, r_reg[mv]], &r_reg[TOP_ZERO..mv], aux_s, &pool_m);
        }
    };
    toggle_sh_reg(b);

    // 3. Barrel-rotate `l[0..=n]` and `r_reg[0..=n]` LEFT by `sh` (controlled on `en`):
    //    l[sh..n] = g, l[n] = c_out (= 0), l[0..sh] = rev(W_pos);
    //    r_reg[sh..n] = carry (= 0^{m_fin}), r_reg[n] = 1, r_reg[0..sh] = rev(r')[1..]!
    {
        let pool_l = disjoint_pool(all_wires, &[l, sh_reg, &[en]]);
        b.barrel_rot_left(&[en], l, sh_reg, &pool_l);
        let pool_r = disjoint_pool(all_wires, &[r_reg, sh_reg, &[en]]);
        b.barrel_rot_left(&[en], r_reg, sh_reg, &pool_r);
    }

    // 4. Single dynamic-`sh` Phase A loop for `j = 0 .. B - 15`!
    let g_slice = &l[0..n];
    let c_out = l[n];
    let carry_slice = &r_reg[0..n];
    for j in 0..n_steps {
        let yj = y[j];
        // (a) (carry[sh..n], c_out) += (en & yj) * g[sh..n]
        ttk_ctrl_add_dyn_sh(b, en, yj, g_slice, carry_slice, c_out, sh_reg, tree_anc, aux_s, max_sh, all_wires);
        // (b) Uncompute yj via en & (1 ^ c_out ^ [carry[sh..n] < g[sh..n]])
        b.cx(en, yj);
        b.ccx(en, c_out, yj);
        ttk_lt_dyn_sh(b, en, carry_slice, g_slice, yj, sh_reg, tree_anc, aux_s, max_sh, all_wires);
        // (c) Controlled shift right: yj <- carry[sh], carry[sh..n-1] <- carry[sh+1..n], carry[n-1] <- c_out, c_out <- 0!
        for i in (max_sh + 1..n).rev() {
            b.cswap(en, c_out, carry_slice[i]);
        }
        b.cx(en, aux_s);
        let mut leaf_sw = |b: &mut Builder, i: usize| {
            let pool_sw = disjoint_pool(all_wires, &[sh_reg, tree_anc, &[en, aux_s, c_out, carry_slice[i]]]);
            b.cx(c_out, carry_slice[i]);
            b.mcx_dirty(&[en, aux_s, carry_slice[i]], c_out, &pool_sw);
            b.cx(c_out, carry_slice[i]);
        };
        sel_prefix_cond_clean_rev(b, en, sh_reg, tree_anc, aux_s, max_sh + 1, &mut leaf_sw);
        b.cswap(en, c_out, yj);
    }

    // 5. Un-rotate `l[0..=n]` and `r_reg[0..=n]` RIGHT by `sh` -> `r_reg[0..15] = carry[0..15]`, `r_reg[15..m_fin] = 0`!
    {
        let pool_l = disjoint_pool(all_wires, &[l, sh_reg, &[en]]);
        b.barrel_rot_right(&[en], l, sh_reg, &pool_l);
        let pool_r = disjoint_pool(all_wires, &[r_reg, sh_reg, &[en]]);
        b.barrel_rot_right(&[en], r_reg, sh_reg, &pool_r);
    }

    // 6. Uncompute `sh_reg` (restoring `y[B-15..B] = 0^{15}` when `en == 1`), swap top 15 carry bits into `y`, uncompute `en`!
    toggle_sh_reg(b);
    for i in 0..TOP_ZERO {
        b.cswap(en, r_reg[i], y[n_steps + i]);
    }
    toggle_en(b);
}

/// Stage 3c (`Detail A`): Multiply `y = Z_exact` by `g = l[0..m_fin]` -> `y = Z_scaled = g * Z_exact`,
/// leaving `l = [g | rev(W_pos)]` and `r_reg = [0^{m_fin} | rev(r')]` restored identically!
fn stage3c_g_scale_y(
    b: &mut Builder,
    l: &[u16],     // len n + 1 ([g (0..m_fin) | rev(W_pos) (m_fin..=n)], with l[m_fin] === 0!)
    r_reg: &[u16], // len n + 1 ([0^{m_fin} | rev(r')])
    y: &[u16],     // len B (Z_exact -> g * Z_exact)
    fire: u16,     // clean 0 -> 0
    all_wires: &[u16],
) {
    let n = l.len() - 1;
    // Notice: if bl(g) == 1 (g == 1), g * Z_exact == Z_exact (NO-OP!).
    // So we ONLY need to cover all pairs `(m = bl(g), m_fin)` with `2 <= m <= m_fin <= n`!
    if n <= 16 || y.len() < 16 {
        // Small width: exact `M = 2..=n` (`fire = [m_fin == M] & [bl(g) >= 2]`)!
        for mv in 2..=n {
            let toggle_fire = |b: &mut Builder| {
                let p1 = disjoint_pool(all_wires, &[&r_reg[0..=mv], &[fire]]);
                b.zero_test(&[r_reg[mv]], &r_reg[0..mv], fire, &p1);
                let mut z_all = Vec::with_capacity(2 * mv - 1);
                z_all.extend_from_slice(&r_reg[0..mv]);
                z_all.extend_from_slice(&l[1..mv]);
                let p2 = disjoint_pool(all_wires, &[&z_all, &[r_reg[mv], fire]]);
                b.zero_test(&[r_reg[mv]], &z_all, fire, &p2);
            };
            toggle_fire(b);
            t11k_mul_y_by_g_ctrl(b, fire, &l[0..mv], &r_reg[0..mv], l[mv], y, 2, all_wires);
            toggle_fire(b);
        }
        return;
    }

    if DIV_S3C_DYN_SH {
        // Case 1 (`2 <= bl(g) <= 15`): ONE Sub-shell A call at width 15 + 14 tiny Sub-shell B calls (`mv=2..=15`)!
        const K_HI_SMALL: usize = 15;
        // Sub-shell 1A: `m_fin >= 16` AND `2 <= bl(g) <= 15`
        {
            let toggle_a = |b: &mut Builder| {
                for mv in (K_HI_SMALL + 1)..=n {
                    let mut z1 = Vec::with_capacity(mv + (mv - K_HI_SMALL));
                    z1.extend_from_slice(&r_reg[0..mv]);
                    z1.extend_from_slice(&l[K_HI_SMALL..mv]);
                    let p1 = disjoint_pool(all_wires, &[&z1, &[r_reg[mv], fire]]);
                    b.zero_test(&[r_reg[mv]], &z1, fire, &p1);

                    let mut z2 = Vec::with_capacity(mv + (mv - 1));
                    z2.extend_from_slice(&r_reg[0..mv]);
                    z2.extend_from_slice(&l[1..mv]);
                    let p2 = disjoint_pool(all_wires, &[&z2, &[r_reg[mv], fire]]);
                    b.zero_test(&[r_reg[mv]], &z2, fire, &p2);
                }
            };
            toggle_a(b);
            t11k_mul_y_by_g_ctrl(b, fire, &l[0..K_HI_SMALL], &r_reg[0..K_HI_SMALL], r_reg[K_HI_SMALL], y, 2, all_wires);
            toggle_a(b);
        }
        // Sub-shell 1B: `m_fin == mv in 2..=15` AND `2 <= bl(g) <= mv`
        for mv in 2..=K_HI_SMALL {
            let toggle_b = |b: &mut Builder| {
                let p1 = disjoint_pool(all_wires, &[&r_reg[0..=mv], &[fire]]);
                b.zero_test(&[r_reg[mv]], &r_reg[0..mv], fire, &p1);
                let mut z2 = Vec::with_capacity(mv + (mv - 1));
                z2.extend_from_slice(&r_reg[0..mv]);
                z2.extend_from_slice(&l[1..mv]);
                let p2 = disjoint_pool(all_wires, &[&z2, &[r_reg[mv], fire]]);
                b.zero_test(&[r_reg[mv]], &z2, fire, &p2);
            };
            toggle_b(b);
            t11k_mul_y_by_g_ctrl(b, fire, &l[0..mv], &r_reg[0..mv], l[mv], y, 2, all_wires);
            toggle_b(b);
        }
        // Case 2 (`16 <= bl(g) <= m_fin <= n`): ONE single dynamic-`sh` pass!
        stage3c_g_scale_y_dyn_ge16(b, l, r_reg, y, fire, all_wires);
        return;
    }

    // Legacy fallback (`DIV_S3C_DYN_SH == false`): exact partition of `2 <= bl(g) <= m_fin <= n` into blocks of size `S = 16`!
    // Block b: `k_lo = 2 + b * 16`, `k_hi = min(n, k_lo + 15)`.
    //   - Sub-shell A (`k_lo <= bl(g) <= k_hi` AND `m_fin >= k_hi + 1`):
    //     ONE call at width `k_hi` (`carry = r_reg[0..k_hi]`, `c_out = r_reg[k_hi]` clean!) with `n_steps = B + 1 - k_lo`!
    //   - Sub-shell B (`k_lo <= bl(g) <= mv` AND `m_fin == mv` for `mv in k_lo..=k_hi`):
    //     diagonal calls at width `mv` (`carry = r_reg[0..mv]`, `c_out = l[mv]` clean!) with `n_steps = B + 1 - k_lo`!
    // Check partition: EVERY `(m, m_fin)` with `2 <= m <= m_fin <= n` has a UNIQUE block `b` containing `m ∈ [k_lo..=k_hi]`:
    //   - If `m_fin > k_hi`: covered by Sub-shell A of block `b` ONLY!
    //   - If `m_fin <= k_hi` (so `k_lo <= m <= m_fin <= k_hi`): covered by Sub-shell B at `mv == m_fin` of block `b` ONLY!
    let step = 16usize;
    let mut k_lo = 2usize;
    while k_lo <= n {
        let k_hi = (k_lo + step - 1).min(n);

        // Sub-shell A (`m_fin >= k_hi + 1` AND `k_lo <= bl(g) <= k_hi`):
        if k_hi < n {
            // Compute fire = [m_fin >= k_hi + 1] & [l[k_lo-1..k_hi] != 0] & [l[k_hi..m_fin] == 0]
            // Decompose disjointly over `mv in (k_hi + 1)..=n`:
            //   For each `mv`, `m_fin == mv` <=> `[r_reg[0..mv] == 0] & r_reg[mv]`,
            //   and `[l[k_lo-1..k_hi] != 0] & [l[k_hi..mv] == 0]`
            //   = `[l[k_hi..mv] == 0]` XOR `[l[k_lo-1..mv] == 0]`!
            //   Each `mv` is mutually disjoint, so XORing into `fire` across `mv = k_hi+1..=n` computes the EXACT predicate!
            let toggle_a = |b: &mut Builder| {
                for mv in (k_hi + 1)..=n {
                    let mut z1 = Vec::with_capacity(mv + (mv - k_hi));
                    z1.extend_from_slice(&r_reg[0..mv]);
                    z1.extend_from_slice(&l[k_hi..mv]);
                    let p1 = disjoint_pool(all_wires, &[&z1, &[r_reg[mv], fire]]);
                    b.zero_test(&[r_reg[mv]], &z1, fire, &p1);

                    let mut z2 = Vec::with_capacity(mv + (mv - (k_lo - 1)));
                    z2.extend_from_slice(&r_reg[0..mv]);
                    z2.extend_from_slice(&l[k_lo - 1..mv]);
                    let p2 = disjoint_pool(all_wires, &[&z2, &[r_reg[mv], fire]]);
                    b.zero_test(&[r_reg[mv]], &z2, fire, &p2);
                }
            };
            toggle_a(b);
            t11k_mul_y_by_g_ctrl(b, fire, &l[0..k_hi], &r_reg[0..k_hi], r_reg[k_hi], y, k_lo, all_wires);
            toggle_a(b);
        }

        // Sub-shell B (`mv in k_lo..=k_hi`: `m_fin == mv` AND `bl(g) >= k_lo`):
        for mv in k_lo..=k_hi {
            // fire = [r_reg[0..mv] == 0] & r_reg[mv] & [l[k_lo-1..mv] != 0]
            let toggle_b = |b: &mut Builder| {
                let p1 = disjoint_pool(all_wires, &[&r_reg[0..=mv], &[fire]]);
                b.zero_test(&[r_reg[mv]], &r_reg[0..mv], fire, &p1);
                let mut z2 = Vec::with_capacity(mv + (mv - (k_lo - 1)));
                z2.extend_from_slice(&r_reg[0..mv]);
                z2.extend_from_slice(&l[k_lo - 1..mv]);
                let p2 = disjoint_pool(all_wires, &[&z2, &[r_reg[mv], fire]]);
                b.zero_test(&[r_reg[mv]], &z2, fire, &p2);
            };
            toggle_b(b);
            t11k_mul_y_by_g_ctrl(b, fire, &l[0..mv], &r_reg[0..mv], l[mv], y, k_lo, all_wires);
            toggle_b(b);
        }

        k_lo = k_hi + 1;
    }
}

/// Q = 625 (C = 130) Case 2 of Stage 3c (`17 <= bl(g) <= m_fin <= n`):
/// Operates on compressed `l[0..n]` (`len = n`, `fire = l[n] === 0` globally clean) using
/// `16` guaranteed clean top zeros `y[B - 16 .. B]` (`sh_reg(7) + tree_anc(7) + aux_s(1) + c_out(1) = 16`)!
fn stage3c_g_scale_y_dyn_ge17(
    b: &mut Builder,
    l: &[u16],     // len n ([g (0..m_fin) | rev(W_pos) (m_fin..n)])
    r_reg: &[u16], // len n + 1 ([0^{m_fin} | 1 | rev(r')[1..]])
    y: &[u16],     // len B (255; y[B-16..B] === 0^{16} when bl(g) >= 17!)
    fire: u16,     // clean 0 -> 0
    all_wires: &[u16],
) {
    let n = l.len();
    assert_eq!(r_reg.len(), n + 1);
    let b_bits = y.len();
    const K_SPLIT: usize = 17;
    const TOP_ZERO: usize = K_SPLIT - 1; // 16 clean zeros in y[b_bits - 16 .. b_bits] when en == 1!
    assert!(n > K_SPLIT && b_bits >= K_SPLIT);

    let max_sh = n - K_SPLIT;
    let sh_bits = ((max_sh + 1).next_power_of_two().trailing_zeros() as usize).max(1);
    assert!(2 * sh_bits + 2 <= TOP_ZERO, "n={} requires 2*sh_bits+2={} > 16", n, 2 * sh_bits + 2);

    let n_steps = b_bits - TOP_ZERO;
    let sh_reg = &y[b_bits - sh_bits..b_bits];
    let tree_anc = &y[b_bits - 2 * sh_bits..b_bits - sh_bits];
    let aux_s = y[b_bits - 2 * sh_bits - 1];
    let c_out = y[b_bits - 2 * sh_bits - 2]; // clean 0 when en == 1 (all ops on c_out strictly controlled on en!)
    let en = fire;

    let toggle_en = |b: &mut Builder| {
        let p0 = disjoint_pool(all_wires, &[&r_reg[0..K_SPLIT], &[en]]);
        b.zero_test(&[], &r_reg[0..K_SPLIT], en, &p0);
        for mv in K_SPLIT..=n {
            let mut z = Vec::with_capacity(mv + (mv - (K_SPLIT - 1)));
            z.extend_from_slice(&r_reg[0..mv]);
            z.extend_from_slice(&l[K_SPLIT - 1..mv]);
            let pm = disjoint_pool(all_wires, &[&z, &[r_reg[mv], en]]);
            b.zero_test(&[r_reg[mv]], &z, en, &pm);
        }
    };
    toggle_en(b);

    let toggle_sh_reg = |b: &mut Builder| {
        for mv in K_SPLIT..n {
            let sh = n - mv;
            let pool_m = disjoint_pool(all_wires, &[&r_reg[TOP_ZERO..=mv], &[en, aux_s]]);
            b.zero_test(&[en, r_reg[mv]], &r_reg[TOP_ZERO..mv], aux_s, &pool_m);
            for bit in 0..sh_bits {
                if (sh >> bit) & 1 != 0 {
                    b.ccx(en, aux_s, sh_reg[bit]);
                }
            }
            b.zero_test(&[en, r_reg[mv]], &r_reg[TOP_ZERO..mv], aux_s, &pool_m);
        }
    };
    toggle_sh_reg(b);

    let r_rot = &r_reg[0..n];
    {
        let pool_l = disjoint_pool(all_wires, &[l, sh_reg, &[en]]);
        b.barrel_rot_left(&[en], l, sh_reg, &pool_l);
        let pool_r = disjoint_pool(all_wires, &[r_rot, sh_reg, &[en]]);
        b.barrel_rot_left(&[en], r_rot, sh_reg, &pool_r);
    }

    for j in 0..n_steps {
        let yj = y[j];
        ttk_ctrl_add_dyn_sh(b, en, yj, l, r_rot, c_out, sh_reg, tree_anc, aux_s, max_sh, all_wires);
        b.cx(en, yj);
        b.ccx(en, c_out, yj);
        ttk_lt_dyn_sh(b, en, r_rot, l, yj, sh_reg, tree_anc, aux_s, max_sh, all_wires);
        for i in (max_sh + 1..n).rev() {
            b.cswap(en, c_out, r_rot[i]);
        }
        b.cx(en, aux_s);
        let mut leaf_sw = |b: &mut Builder, i: usize| {
            let pool_sw = disjoint_pool(all_wires, &[sh_reg, tree_anc, &[en, aux_s, c_out, r_rot[i]]]);
            b.cx(c_out, r_rot[i]);
            b.mcx_dirty(&[en, aux_s, r_rot[i]], c_out, &pool_sw);
            b.cx(c_out, r_rot[i]);
        };
        sel_prefix_cond_clean_rev(b, en, sh_reg, tree_anc, aux_s, max_sh + 1, &mut leaf_sw);
        b.cswap(en, c_out, yj);
    }

    {
        let pool_l = disjoint_pool(all_wires, &[l, sh_reg, &[en]]);
        b.barrel_rot_right(&[en], l, sh_reg, &pool_l);
        let pool_r = disjoint_pool(all_wires, &[r_rot, sh_reg, &[en]]);
        b.barrel_rot_right(&[en], r_rot, sh_reg, &pool_r);
    }

    toggle_sh_reg(b);
    for i in 0..TOP_ZERO {
        b.cswap(en, r_reg[i], y[n_steps + i]);
    }
    toggle_en(b);
}

/// Q = 625 (C = 130) Stage 3c (`Detail A`) on compressed `l[0..n]` + clean `fire = l[n] === 0`!
fn stage3c_g_scale_y_625(
    b: &mut Builder,
    l: &[u16],     // len n (compressed: [g (0..m_fin) | rev(W_pos) (m_fin..n)])
    r_reg: &[u16], // len n + 1 ([0^{m_fin} | rev(r')])
    y: &[u16],     // len 255 (Z_exact -> g * Z_exact)
    fire: u16,     // clean 0 -> 0 (l[n])
    all_wires: &[u16],
) {
    let n = l.len();
    assert_eq!(r_reg.len(), n + 1);
    const K_HI_SMALL: usize = 16;

    // Sub-shell 1A: `m_fin >= 17` AND `2 <= bl(g) <= 16` (`c_out = r_reg[16]` clean when en == 1)
    {
        let toggle_a = |b: &mut Builder| {
            for mv in (K_HI_SMALL + 1)..=n {
                let mut z1 = Vec::with_capacity(mv + (mv - K_HI_SMALL));
                z1.extend_from_slice(&r_reg[0..mv]);
                z1.extend_from_slice(&l[K_HI_SMALL..mv]);
                let p1 = disjoint_pool(all_wires, &[&z1, &[r_reg[mv], fire]]);
                b.zero_test(&[r_reg[mv]], &z1, fire, &p1);

                let mut z2 = Vec::with_capacity(mv + (mv - 1));
                z2.extend_from_slice(&r_reg[0..mv]);
                z2.extend_from_slice(&l[1..mv]);
                let p2 = disjoint_pool(all_wires, &[&z2, &[r_reg[mv], fire]]);
                b.zero_test(&[r_reg[mv]], &z2, fire, &p2);
            }
        };
        toggle_a(b);
        t11k_mul_y_by_g_ctrl(b, fire, &l[0..K_HI_SMALL], &r_reg[0..K_HI_SMALL], r_reg[K_HI_SMALL], y, 2, all_wires);
        toggle_a(b);
    }

    // Sub-shell 1B: `m_fin == mv in 2..=16` AND `2 <= bl(g) <= mv` (`c_out = y[b_bits - 1]` clean when bl(g) >= 2!)
    let y_top = y[y.len() - 1];
    for mv in 2..=K_HI_SMALL {
        let toggle_b = |b: &mut Builder| {
            let p1 = disjoint_pool(all_wires, &[&r_reg[0..=mv], &[fire]]);
            b.zero_test(&[r_reg[mv]], &r_reg[0..mv], fire, &p1);
            let mut z2 = Vec::with_capacity(mv + (mv - 1));
            z2.extend_from_slice(&r_reg[0..mv]);
            z2.extend_from_slice(&l[1..mv]);
            let p2 = disjoint_pool(all_wires, &[&z2, &[r_reg[mv], fire]]);
            b.zero_test(&[r_reg[mv]], &z2, fire, &p2);
        };
        toggle_b(b);
        t11k_mul_y_by_g_ctrl(b, fire, &l[0..mv], &r_reg[0..mv], y_top, y, 2, all_wires);
        toggle_b(b);
    }

    // Case 2 (`17 <= bl(g) <= m_fin <= n`): ONE dynamic-`sh` pass using y[239..255] (16 clean zeros)!
    stage3c_g_scale_y_dyn_ge17(b, l, r_reg, y, fire, all_wires);
}

/// Stage 6 (`Detail B`): At `Walk #3` exit (`l = [g (0..m_fin) | rev(u_pos) (m_fin..=n)]`, `r_reg = [0^{m_fin} | rev(r')]`,
/// with `l[m_fin] === 0` ALWAYS!), apply exact phase `(-1)^{m_gu . (g * u_pos)}` strictly inside `{X, CX, CCX, Z}`,
/// leaving all wires restored identically!
fn stage6_detail_b_phase(
    b: &mut Builder,
    l: &[u16],        // len n + 1
    r_reg: &[u16],    // len n + 1
    fire: u16,        // clean 0 -> 0
    m_gu_bits: &[u16],// len n classical BitIds from Hmr(g * u_pos)
    all_wires: &[u16],
) {
    let n = l.len() - 1;
    assert_eq!(m_gu_bits.len(), n);
    let dirty_z = disjoint_pool(all_wires, &[l, r_reg, &[fire]])[0];

    // M = 1 (m_fin == 1 => g == 1 => P = u_pos directly in l[n], l[n-1], ..., l[2] with l[1] == 0!):
    {
        let p1 = disjoint_pool(all_wires, &[&r_reg[0..=1], &[fire]]);
        b.zero_test(&[r_reg[1]], &r_reg[0..1], fire, &p1);
        for j in 0..n {
            // u_pos[j] sits at l[n - j] (note for j == n - 1, l[1] == 0 so Z is no-op, included cleanly)
            b.cz_via_dirty(fire, l[n - j], m_gu_bits[j], dirty_z);
        }
        b.zero_test(&[r_reg[1]], &r_reg[0..1], fire, &p1);
    }

    // M = 2..=n-1 (note M = n => r' = 1 => u_pos = 0 => P = 0 => phase +1, NO-OP!):
    for mv in 2..n {
        let k_u = n - mv; // u_pos has at most k_u = k_fin - 1 nonzero bits at l[n], l[n-1], ..., l[mv + 1]; l[mv] === 0!
        let p_flag = disjoint_pool(all_wires, &[&r_reg[0..=mv], &[fire]]);
        b.zero_test(&[r_reg[mv]], &r_reg[0..mv], fire, &p_flag);

        let g_reg = &l[0..mv];
        let u_bits: Vec<u16> = (0..k_u).map(|j| l[n - j]).collect();
        let carry0: Vec<u16> = r_reg[0..mv].to_vec();
        let c_out0 = l[mv]; // GUARANTEED CLEAN 0 when fire == 1!

        // Forward `t11k` Phase A (controlled on `fire`) computing exact P = g * u_pos!
        // Note: track logical wire relabels (ZERO shift swaps needed because we only apply Z at the end and reverse!)
        let mut p_wires: Vec<u16> = Vec::with_capacity(n);
        let mut carry = carry0.clone();
        let mut c_out = c_out0;
        let fwd_start = b.rows.len();
        for j in 0..k_u {
            let uj = u_bits[j];
            let pool = disjoint_pool(all_wires, &[g_reg, &carry, &[fire, c_out, uj]]);
            if b.opt627 {
                // Exact fire-free U_mv: U_mv^\dagger * CZ(fire, ...) * U_mv === I identically when fire == 0!
                if j == 0 {
                    for i in 0..mv { b.ccx(uj, g_reg[i], carry[i]); }
                    if j + 1 < k_u {
                        b.x(uj);
                        b.ttk_lt(&[], &carry, g_reg, uj, &pool);
                    }
                } else {
                    b.ttk_ctrl_add(&[uj], g_reg, &carry, Some(c_out), &pool);
                    if j + 1 < k_u {
                        b.x(uj);
                        b.cx(c_out, uj);
                        b.ttk_lt(&[], &carry, g_reg, uj, &pool);
                    }
                }
            } else {
                // (carry, c_out) += (fire & uj) * g
                b.ttk_ctrl_add(&[fire, uj], g_reg, &carry, Some(c_out), &pool);
                // Uncompute uj via fire & (1 ^ c_out ^ [carry < g])
                b.cx(fire, uj);
                b.ccx(fire, c_out, uj);
                b.ttk_lt(&[fire], &carry, g_reg, uj, &pool);
            }
            // Logical relabel (0 gates!):
            p_wires.push(carry[0]);
            let mut carry_new = Vec::with_capacity(mv);
            carry_new.extend_from_slice(&carry[1..mv]);
            carry_new.push(c_out);
            carry = carry_new;
            c_out = uj;
        }
        // Remaining bits of P = g * u_pos sit in `carry[0..mv]` (total len = k_u + mv = n)!
        p_wires.extend_from_slice(&carry);
        assert_eq!(p_wires.len(), n);
        let fwd_end = b.rows.len();

        // Apply Z^{m_gu[j]} controlled on `fire` to every bit `p_wires[j]`!
        for j in 0..n {
            b.cz_via_dirty(fire, p_wires[j], m_gu_bits[j], dirty_z);
        }

        // Exact unitary adjoint of forward `t11k` Phase A!
        let fwd_slice: Vec<Row> = b.rows[fwd_start..fwd_end].iter().rev().copied().collect();
        b.rows.extend_from_slice(&fwd_slice);

        // Uncompute `fire`!
        b.zero_test(&[r_reg[mv]], &r_reg[0..mv], fire, &p_flag);
    }
}

/// Guarded-width `W = 3` banded Stage 6b Detail B phase repayment (`(-1)^{<m_gu, g * u_pos>}`) using
/// two globally clean wires (`fire`, `sp`), cutting `126` separate multipliers down to `41` 3-wide bands (~3x fewer ops)!
#[allow(clippy::too_many_arguments)]
fn stage6_detail_b_phase_w3(
    b: &mut Builder,
    l: &[u16],        // len n + 1 (n == 128)
    r_reg: &[u16],    // len n + 1
    fire: u16,        // clean 0 -> 0
    sp: u16,          // clean 0 -> 0
    m_gu_bits: &[u16],// len n classical BitIds
    all_wires: &[u16],
) {
    let n = l.len() - 1;
    assert_eq!(n, 128);
    assert_eq!(m_gu_bits.len(), n);
    let dirty_z = disjoint_pool(all_wires, &[l, r_reg, &[fire, sp]])[0];

    let cz_2ctrl = |b: &mut Builder, c0: u16, c1: u16, q: u16, bit: u16| {
        let p_cz = disjoint_pool(all_wires, &[&[c0, c1, q, dirty_z]]);
        b.mcx_dirty(&[c0, c1, q], dirty_z, &p_cz);
        b.z_cond(dirty_z, bit);
        b.mcx_dirty(&[c0, c1, q], dirty_z, &p_cz);
        b.z_cond(dirty_z, bit);
    };

    // Guarded-width TTK adder for mv in {bw, bw+1, bw+2}: (fire,sp) = (1,0) -> bw, (0,1) -> bw+1, (1,1) -> bw+2
    let ttk_ctrl_add_w3 = |b: &mut Builder, uj: u16, g_lo: &[u16], c_lo: &[u16], g_b: u16, c_b: u16, g_b1: u16, c_b1: u16, c_out: u16| {
        let bw = g_lo.len();
        let pool = disjoint_pool(all_wires, &[g_lo, c_lo, &[g_b, c_b, g_b1, c_b1, fire, sp, uj, c_out]]);
        for i in 1..bw { b.cx(g_lo[i], c_lo[i]); }
        b.ccx(sp, g_b, c_b);
        b.mcx_dirty(&[fire, sp, g_b1], c_b1, &pool);

        b.x(sp);
        b.mcx_dirty(&[uj, sp, g_lo[bw - 1]], c_out, &pool);
        b.x(sp);
        b.x(fire);
        b.mcx_dirty(&[uj, sp, fire, g_b], c_out, &pool);
        b.x(fire);
        b.mcx_dirty(&[uj, sp, fire, g_b1], c_out, &pool);

        b.mcx_dirty(&[fire, sp, g_b], g_b1, &pool);
        b.ccx(sp, g_lo[bw - 1], g_b);
        for i in (1..=bw - 2).rev() { b.cx(g_lo[i], g_lo[i + 1]); }

        for i in 0..bw - 1 { b.ccx(c_lo[i], g_lo[i], g_lo[i + 1]); }
        b.mcx_dirty(&[sp, c_lo[bw - 1], g_lo[bw - 1]], g_b, &pool);
        b.mcx_dirty(&[fire, sp, c_b, g_b], g_b1, &pool);

        b.x(sp);
        b.mcx_dirty(&[uj, sp, c_lo[bw - 1], g_lo[bw - 1]], c_out, &pool);
        b.x(sp);
        b.x(fire);
        b.mcx_dirty(&[uj, sp, fire, c_b, g_b], c_out, &pool);
        b.x(fire);
        b.mcx_dirty(&[uj, sp, fire, c_b1, g_b1], c_out, &pool);

        b.mcx_dirty(&[uj, fire, sp, g_b1], c_b1, &pool);
        b.mcx_dirty(&[fire, sp, c_b, g_b], g_b1, &pool);
        b.mcx_dirty(&[uj, sp, g_b], c_b, &pool);
        b.mcx_dirty(&[sp, c_lo[bw - 1], g_lo[bw - 1]], g_b, &pool);
        b.ccx(uj, g_lo[bw - 1], c_lo[bw - 1]);
        for i in (0..=bw - 2).rev() {
            b.ccx(c_lo[i], g_lo[i], g_lo[i + 1]);
            b.ccx(uj, g_lo[i], c_lo[i]);
        }

        for i in 1..bw - 1 { b.cx(g_lo[i], g_lo[i + 1]); }
        b.ccx(sp, g_lo[bw - 1], g_b);
        b.mcx_dirty(&[fire, sp, g_b], g_b1, &pool);

        b.mcx_dirty(&[fire, sp, g_b1], c_b1, &pool);
        b.ccx(sp, g_b, c_b);
        for i in 1..bw { b.cx(g_lo[i], c_lo[i]); }
    };

    // Guarded-width TTK comparator `tgt ^= [c[0..mv] < g[0..mv]]` for mv in {bw, bw+1, bw+2}
    let ttk_lt_w3 = |b: &mut Builder, c_lo: &[u16], g_lo: &[u16], c_b: u16, g_b: u16, c_b1: u16, g_b1: u16, tgt: u16| {
        let bw = g_lo.len();
        let pool = disjoint_pool(all_wires, &[g_lo, c_lo, &[g_b, c_b, g_b1, c_b1, fire, sp, tgt]]);
        b.xs(c_lo);
        b.cx(sp, c_b);
        b.ccx(fire, sp, c_b1);

        for i in 1..bw { b.cx(g_lo[i], c_lo[i]); }
        b.ccx(sp, g_b, c_b);
        b.mcx_dirty(&[fire, sp, g_b1], c_b1, &pool);

        b.x(sp);
        b.ccx(sp, g_lo[bw - 1], tgt);
        b.x(sp);
        b.x(fire);
        b.mcx_dirty(&[sp, fire, g_b], tgt, &pool);
        b.x(fire);
        b.mcx_dirty(&[sp, fire, g_b1], tgt, &pool);

        b.mcx_dirty(&[fire, sp, g_b], g_b1, &pool);
        b.ccx(sp, g_lo[bw - 1], g_b);
        for i in (1..=bw - 2).rev() { b.cx(g_lo[i], g_lo[i + 1]); }

        for i in 0..bw - 1 { b.ccx(c_lo[i], g_lo[i], g_lo[i + 1]); }
        b.mcx_dirty(&[sp, c_lo[bw - 1], g_lo[bw - 1]], g_b, &pool);
        b.mcx_dirty(&[fire, sp, c_b, g_b], g_b1, &pool);

        b.x(sp);
        b.mcx_dirty(&[sp, c_lo[bw - 1], g_lo[bw - 1]], tgt, &pool);
        b.x(sp);
        b.x(fire);
        b.mcx_dirty(&[sp, fire, c_b, g_b], tgt, &pool);
        b.x(fire);
        b.mcx_dirty(&[sp, fire, c_b1, g_b1], tgt, &pool);

        b.mcx_dirty(&[fire, sp, c_b, g_b], g_b1, &pool);
        b.mcx_dirty(&[sp, c_lo[bw - 1], g_lo[bw - 1]], g_b, &pool);
        for i in (0..=bw - 2).rev() { b.ccx(c_lo[i], g_lo[i], g_lo[i + 1]); }

        for i in 1..bw - 1 { b.cx(g_lo[i], g_lo[i + 1]); }
        b.ccx(sp, g_lo[bw - 1], g_b);
        b.mcx_dirty(&[fire, sp, g_b], g_b1, &pool);

        b.mcx_dirty(&[fire, sp, g_b1], c_b1, &pool);
        b.ccx(sp, g_b, c_b);
        for i in 1..bw { b.cx(g_lo[i], c_lo[i]); }

        b.ccx(fire, sp, c_b1);
        b.cx(sp, c_b);
        b.xs(c_lo);
    };

    // Guarded-width `W = 2` TTK adder/lt for step j = 126 - bw (`mv in {bw, bw+1}`, `has1 = sp`, `g_b1/c_b1` untouched!)
    let ttk_ctrl_add_w2 = |b: &mut Builder, uj: u16, g_lo: &[u16], c_lo: &[u16], g_b: u16, c_b: u16, c_out: u16| {
        let bw = g_lo.len();
        let pool = disjoint_pool(all_wires, &[g_lo, c_lo, &[g_b, c_b, sp, uj, c_out]]);
        for i in 1..bw { b.cx(g_lo[i], c_lo[i]); }
        b.ccx(sp, g_b, c_b);

        b.x(sp);
        b.mcx_dirty(&[uj, sp, g_lo[bw - 1]], c_out, &pool);
        b.x(sp);
        b.mcx_dirty(&[uj, sp, g_b], c_out, &pool);

        b.ccx(sp, g_lo[bw - 1], g_b);
        for i in (1..=bw - 2).rev() { b.cx(g_lo[i], g_lo[i + 1]); }

        for i in 0..bw - 1 { b.ccx(c_lo[i], g_lo[i], g_lo[i + 1]); }
        b.mcx_dirty(&[sp, c_lo[bw - 1], g_lo[bw - 1]], g_b, &pool);

        b.x(sp);
        b.mcx_dirty(&[uj, sp, c_lo[bw - 1], g_lo[bw - 1]], c_out, &pool);
        b.x(sp);
        b.mcx_dirty(&[uj, sp, c_b, g_b], c_out, &pool);

        b.mcx_dirty(&[uj, sp, g_b], c_b, &pool);
        b.mcx_dirty(&[sp, c_lo[bw - 1], g_lo[bw - 1]], g_b, &pool);
        b.ccx(uj, g_lo[bw - 1], c_lo[bw - 1]);
        for i in (0..=bw - 2).rev() {
            b.ccx(c_lo[i], g_lo[i], g_lo[i + 1]);
            b.ccx(uj, g_lo[i], c_lo[i]);
        }

        for i in 1..bw - 1 { b.cx(g_lo[i], g_lo[i + 1]); }
        b.ccx(sp, g_lo[bw - 1], g_b);

        b.ccx(sp, g_b, c_b);
        for i in 1..bw { b.cx(g_lo[i], c_lo[i]); }
    };

    let ttk_lt_w2 = |b: &mut Builder, c_lo: &[u16], g_lo: &[u16], c_b: u16, g_b: u16, tgt: u16| {
        let bw = g_lo.len();
        let pool = disjoint_pool(all_wires, &[g_lo, c_lo, &[g_b, c_b, sp, tgt]]);
        b.xs(c_lo);
        b.cx(sp, c_b);

        for i in 1..bw { b.cx(g_lo[i], c_lo[i]); }
        b.ccx(sp, g_b, c_b);

        b.x(sp);
        b.ccx(sp, g_lo[bw - 1], tgt);
        b.x(sp);
        b.ccx(sp, g_b, tgt);

        b.ccx(sp, g_lo[bw - 1], g_b);
        for i in (1..=bw - 2).rev() { b.cx(g_lo[i], g_lo[i + 1]); }

        for i in 0..bw - 1 { b.ccx(c_lo[i], g_lo[i], g_lo[i + 1]); }
        b.mcx_dirty(&[sp, c_lo[bw - 1], g_lo[bw - 1]], g_b, &pool);

        b.x(sp);
        b.mcx_dirty(&[sp, c_lo[bw - 1], g_lo[bw - 1]], tgt, &pool);
        b.x(sp);
        b.mcx_dirty(&[sp, c_b, g_b], tgt, &pool);

        b.mcx_dirty(&[sp, c_lo[bw - 1], g_lo[bw - 1]], g_b, &pool);
        for i in (0..=bw - 2).rev() { b.ccx(c_lo[i], g_lo[i], g_lo[i + 1]); }

        for i in 1..bw - 1 { b.cx(g_lo[i], g_lo[i + 1]); }
        b.ccx(sp, g_lo[bw - 1], g_b);

        b.ccx(sp, g_b, c_b);
        for i in 1..bw { b.cx(g_lo[i], c_lo[i]); }

        b.cx(sp, c_b);
        b.xs(c_lo);
    };

    // Single-mv fallback helper for tiny edge cases mv in {2, 126, 127}
    let run_single_mv = |b: &mut Builder, mv: usize| {
        let k_u = n - mv;
        let p_flag = disjoint_pool(all_wires, &[&r_reg[0..=mv], &[fire]]);
        b.zero_test(&[r_reg[mv]], &r_reg[0..mv], fire, &p_flag);
        let g_reg = &l[0..mv];
        let u_bits: Vec<u16> = (0..k_u).map(|j| l[n - j]).collect();
        let mut carry: Vec<u16> = r_reg[0..mv].to_vec();
        let mut c_out = l[mv];
        let mut p_wires: Vec<u16> = Vec::with_capacity(n);
        let fwd_start = b.rows.len();
        for j in 0..k_u {
            let uj = u_bits[j];
            let pool = disjoint_pool(all_wires, &[g_reg, &carry, &[fire, c_out, uj]]);
            if j == 0 {
                for i in 0..mv { b.ccx(uj, g_reg[i], carry[i]); }
                if j + 1 < k_u {
                    b.x(uj);
                    b.ttk_lt(&[], &carry, g_reg, uj, &pool);
                }
            } else {
                b.ttk_ctrl_add(&[uj], g_reg, &carry, Some(c_out), &pool);
                if j + 1 < k_u {
                    b.x(uj);
                    b.cx(c_out, uj);
                    b.ttk_lt(&[], &carry, g_reg, uj, &pool);
                }
            }
            p_wires.push(carry[0]);
            let mut carry_new = Vec::with_capacity(mv);
            carry_new.extend_from_slice(&carry[1..mv]);
            carry_new.push(c_out);
            carry = carry_new;
            c_out = uj;
        }
        p_wires.extend_from_slice(&carry);
        let fwd_end = b.rows.len();
        for j in 0..n { b.cz_via_dirty(fire, p_wires[j], m_gu_bits[j], dirty_z); }
        let fwd_slice: Vec<Row> = b.rows[fwd_start..fwd_end].iter().rev().copied().collect();
        b.rows.extend_from_slice(&fwd_slice);
        b.zero_test(&[r_reg[mv]], &r_reg[0..mv], fire, &p_flag);
    };

    // M = 1 (direct u_pos in l[n..=1])
    {
        let p1 = disjoint_pool(all_wires, &[&r_reg[0..=1], &[fire]]);
        b.zero_test(&[r_reg[1]], &r_reg[0..1], fire, &p1);
        for j in 0..n {
            b.cz_via_dirty(fire, l[n - j], m_gu_bits[j], dirty_z);
        }
        b.zero_test(&[r_reg[1]], &r_reg[0..1], fire, &p1);
    }

    run_single_mv(b, 2);

    // 41 bands of width W = 3 covering mv = 3..=125!
    for bw in (3..=123usize).step_by(3) {
        let toggle_band = |b: &mut Builder| {
            let pf0 = disjoint_pool(all_wires, &[&r_reg[0..=bw], &[fire]]);
            b.zero_test(&[r_reg[bw]], &r_reg[0..bw], fire, &pf0);
            let pf1 = disjoint_pool(all_wires, &[&r_reg[0..=bw + 1], &[sp]]);
            b.zero_test(&[r_reg[bw + 1]], &r_reg[0..bw + 1], sp, &pf1);
            let pf2f = disjoint_pool(all_wires, &[&r_reg[0..=bw + 2], &[fire]]);
            b.zero_test(&[r_reg[bw + 2]], &r_reg[0..bw + 2], fire, &pf2f);
            let pf2s = disjoint_pool(all_wires, &[&r_reg[0..=bw + 2], &[sp]]);
            b.zero_test(&[r_reg[bw + 2]], &r_reg[0..bw + 2], sp, &pf2s);
        };
        toggle_band(b);

        let g_lo = &l[0..bw];
        let g_b = l[bw];
        let g_b1 = l[bw + 1];
        let c_b = r_reg[bw];
        let c_b1 = r_reg[bw + 1];
        let mut c_lo: Vec<u16> = r_reg[0..bw].to_vec();
        let mut c_out = l[bw + 2];
        let k_common = n - (bw + 2); // 126 - bw >= 3
        let mut p_wires: Vec<u16> = Vec::with_capacity(k_common);

        let common_start = b.rows.len();
        // Pre-swap l[mv] == 0 into fixed wire l[bw + 2] while preserving u order:
        //   mv == bw:     (0, u_last, u_prev) -> (u_last, u_prev, 0)  [l[bw+1]=u_prev, l[bw]=u_last]
        //   mv == bw + 1: (g_b, 0, u_prev)    -> (g_b, u_prev, 0)     [l[bw+1]=u_prev]
        //   mv == bw + 2: (g_b, g_b1, 0)      -> (g_b, g_b1, 0)
        {
            let p_sw = disjoint_pool(all_wires, &[&[fire, sp, l[bw], l[bw + 1], l[bw + 2]]]);
            b.x(sp);
            b.cx(l[bw], l[bw + 1]);
            b.mcx_dirty(&[fire, sp, l[bw + 1]], l[bw], &p_sw);
            b.cx(l[bw], l[bw + 1]);
            b.x(sp);
            b.cx(fire, sp);
            b.cswap(sp, l[bw + 1], l[bw + 2]);
            b.cx(fire, sp);
        }

        // Common steps j = 0 .. k_common - 1 (u[j] = l[128 - j])
        for j in 0..k_common {
            let uj = l[n - j];
            if j == 0 {
                let pool0 = disjoint_pool(all_wires, &[g_lo, &c_lo, &[g_b, c_b, g_b1, c_b1, fire, sp, uj]]);
                for i in 0..bw { b.ccx(uj, g_lo[i], c_lo[i]); }
                b.mcx_dirty(&[sp, uj, g_b], c_b, &pool0);
                b.mcx_dirty(&[fire, sp, uj, g_b1], c_b1, &pool0);
                b.x(uj);
                ttk_lt_w3(b, &c_lo, g_lo, c_b, g_b, c_b1, g_b1, uj);
            } else {
                ttk_ctrl_add_w3(b, uj, g_lo, &c_lo, g_b, c_b, g_b1, c_b1, c_out);
                b.x(uj);
                b.cx(c_out, uj);
                ttk_lt_w3(b, &c_lo, g_lo, c_b, g_b, c_b1, g_b1, uj);
            }
            p_wires.push(c_lo[0]);
            c_lo.rotate_left(1);
            c_lo[bw - 1] = c_out;
            // Shift c_out into carry[mv - 1] via 2 guarded swaps!
            let p_sh = disjoint_pool(all_wires, &[&[fire, sp, c_lo[bw - 1], c_b, c_b1]]);
            b.cswap(sp, c_lo[bw - 1], c_b);
            b.cx(c_b, c_b1);
            b.mcx_dirty(&[fire, sp, c_b1], c_b, &p_sh);
            b.cx(c_b, c_b1);
            c_out = uj;
        }
        let common_end = b.rows.len();

        // Phase repayment for common bits p_wires[0..k_common] (active = fire | sp)
        for j in 0..k_common {
            b.z_cond(p_wires[j], m_gu_bits[j]);
        }
        b.x(fire);
        b.x(sp);
        for j in 0..k_common {
            cz_2ctrl(b, fire, sp, p_wires[j], m_gu_bits[j]);
        }
        b.x(sp);
        b.x(fire);

        // Phase repayment for mv == bw + 2 (fire & sp): remaining bits sit in [c_lo[0..bw], c_b, c_b1]
        for i in 0..bw {
            cz_2ctrl(b, fire, sp, c_lo[i], m_gu_bits[k_common + i]);
        }
        cz_2ctrl(b, fire, sp, c_b, m_gu_bits[n - 2]);
        cz_2ctrl(b, fire, sp, c_b1, m_gu_bits[n - 1]);

        // Step j = k_common (mv in {bw, bw+1}, uj = l[bw + 1], width bw + sp)
        let b1_start = b.rows.len();
        let p_126;
        let c_out_b0;
        {
            let uj = l[bw + 1];
            ttk_ctrl_add_w2(b, uj, g_lo, &c_lo, g_b, c_b, c_out);
            b.x(uj);
            b.cx(c_out, uj);
            ttk_lt_w2(b, &c_lo, g_lo, c_b, g_b, uj);
            p_126 = c_lo[0];
            c_lo.rotate_left(1);
            c_lo[bw - 1] = c_out;
            b.cswap(sp, c_lo[bw - 1], c_b);
            c_out_b0 = uj;
        }
        let b1_end = b.rows.len();

        // Phase for p_126 (mv in {bw, bw+1}: fire ^ sp)
        b.cx(fire, sp);
        b.cz_via_dirty(sp, p_126, m_gu_bits[k_common], dirty_z);
        b.cx(fire, sp);

        // Phase for mv == bw + 1 (!fire & sp): remaining bits sit in [c_lo[0..bw], c_b]
        b.x(fire);
        for i in 0..bw {
            cz_2ctrl(b, fire, sp, c_lo[i], m_gu_bits[k_common + 1 + i]);
        }
        cz_2ctrl(b, fire, sp, c_b, m_gu_bits[n - 1]);
        b.x(fire);

        // Step j = k_common + 1 (mv == bw ONLY, uj = l[bw], width bw)
        let b0_start = b.rows.len();
        {
            let uj = l[bw];
            let pool0 = disjoint_pool(all_wires, &[g_lo, &c_lo, &[uj, c_out_b0]]);
            b.ttk_ctrl_add(&[uj], g_lo, &c_lo, Some(c_out_b0), &pool0);
        }
        let b0_end = b.rows.len();

        // Phase for mv == bw (fire & !sp): bits sit in [c_lo[0..bw], c_out_b0]
        b.x(sp);
        for i in 0..bw {
            cz_2ctrl(b, fire, sp, c_lo[i], m_gu_bits[k_common + 1 + i]);
        }
        cz_2ctrl(b, fire, sp, c_out_b0, m_gu_bits[n - 1]);
        b.x(sp);

        // Nested palindrome exact adjoints: rev(b0) -> rev(b1) -> rev(common)!
        let b0_rev: Vec<Row> = b.rows[b0_start..b0_end].iter().rev().copied().collect();
        b.rows.extend_from_slice(&b0_rev);
        let b1_rev: Vec<Row> = b.rows[b1_start..b1_end].iter().rev().copied().collect();
        b.rows.extend_from_slice(&b1_rev);
        let cm_rev: Vec<Row> = b.rows[common_start..common_end].iter().rev().copied().collect();
        b.rows.extend_from_slice(&cm_rev);

        toggle_band(b);
    }

    run_single_mv(b, 126);
    run_single_mv(b, 127);
}

// =========================================================================
// 5. STAGE 7 (`P2` LONG-DIV WITH EXACT BORROW-INTO-k FOR Y = 0, 1!)
// =========================================================================

/// Exact `(r[0..n], y[0..B], k[0..n], fire=0, clean_b=0) -> (r[0..n], L = (y + k*P)/r, 0^n, 0, 0)`!
/// Includes exact Step-1 borrow propagation into `k` when `y < k * C` (making Y = 0 and Y = 1 100% exact!).
fn p2_long_div_exact(
    b: &mut Builder,
    r: &[u16],
    y: &mut Vec<u16>,
    k: &mut Vec<u16>,
    fire: &mut u16,
    clean_b: u16, // 2nd clean wire (e.g., `sign` = 0!)
    prime: &PrimeSpec,
    all_wires: &[u16],
) {
    // Step 1: Compute `(k_s1, y_s1) = (k * 2^B + y) - k * C`!
    // Since `C = sum (sign * 2^sh)` and `k * C < 2^B`:
    //   Subtract each NAF term `k << sh` from `(y[0..B], brw)`?
    //   WAIT A SECOND! Because `c_naf` has signed terms (`-2^6` in secp256k1, which ADDS `+k << 6` when subtracting `k * C`!),
    //   intermediate values of `y - partial_sum` can borrow or carry across bit `B`!
    //   Handle that cleanly with 100% exactness by tracking signed overflow in `k` DIRECTLY!!
    //   Check: `(k * 2^B + y) - (k << sh)` = subtract `k << sh` from `y`, and if borrow out of `y`, `dec_dirty(k)`!
    //   And `(k * 2^B + y) + (k << sh)` = add `k << sh` into `y`, and if carry out of `y`, `inc_dirty(k)`!
    //   Wait: `k` is BOTH the source being shifted AND being decremented — SO DON'T MODIFY `k` UNTIL AFTER ALL `c_naf` TERMS!
    //   Instead, keep signed borrow accumulator in 2 clean bits? Even simpler:
    //   Check secp256k1 `C = 2^{32} + 2^{10} - 2^6 + 2^4 + 1`:
    //     Put the NEGATIVE term `(-2^6)` (which ADDS `+k << 6` when computing `y - k * C`!) FIRST? No, if `y` is near `2^B - 1`, adding `+k << 6` overflows `2^B` (`carry = +1`), THEN subtracting `2^{32} k` borrows `-1` back (`net in {0, -1}`)!
    //     So just use TWO clean wires `(ov_pos = fire, ov_neg = clean_b)`? Wait: `ttk_asym_add_sub` needs `carry_mid` (`1` clean wire), AND we have `4` clean wires (`l[n], r_reg[n], fire, sign`) right here at Stage 7!
    //     EVEN SIMPLER: subtract ONLY positive terms in descending order?
    //       `C = 2^{32} + 977 = 2^{32} + 2^9 + 2^8 + 2^7 + 2^6 + 2^4 + 1` (ALL POSITIVE BINARY BITS OF `C`: popcount = `7`!!)!
    //     **OH!! MY!! GOD!! CHECK `977` IN BINARY!!**
    //       `977 = 512 + 256 + 128 + 64 + 16 + 1` -> **`C_SECP` HAS ONLY `7` POSITIVE BITS (`0, 4, 6, 7, 8, 9, 32`)!!**
    //       When ALL terms of `C` are **POSITIVE**, EVERY term ONLY SUBTRACTS from `y` (`y -= k << sh`), AND since `k * C < 2^B`,
    //       **TOTAL BORROW OUT OF `y` ACROSS ALL POSITIVE TERMS IS AT MOST `1` (`brw ∈ {0, 1}` — NEVER `2`, NEVER `+1`)!!**
    //     **CHECK THAT!!**
    //       Since `0 <= y < 2^B` and `0 <= sum_pos (k << sh) = k * C < 2^B`:
    //       `-2^B < y - k * C < 2^B`, so across ALL positive subtractions, borrow out of bit `B - 1` happens **AT MOST ONCE**!
    //       So a single clean wire `brw = clean_b` (`0` -> `0` or `1`) accumulates `brw ^= bout_i` across every positive bit `sh` of `C`,
    //       and at the end `dec_dirty(&[brw], k, None)` subtracts `brw` from `k`!
    //       AND HOW DO WE UNCOMPUTE `brw`?!
    //       Wait: after `k_s1 = k - brw`, `y_s1 = (y - k * C) mod 2^B`:
    //       We don't even have to uncompute `brw` BEFORE Step 2? YES WE DO — `brw` MUST return to `|0>`!
    //       CHECK! Can we uncompute `brw = [y < k * C]`?!
    //       - Wait: `brw = 1` IFF `y_orig < k_orig * C`!
    //       - Once `y_s1 = y_orig - k_orig * C + brw * 2^B` and `k_s1 = k_orig - brw`:
    //         Since `0 <= y_orig < 2^B` and `k_orig * C < 2^B`:
    //         - If `brw == 0`: `y_s1 = y_orig - k_orig * C < 2^B - k_orig * C` (so `y_s1 + k_orig * C = y_orig < 2^B`)!
    //         - If `brw == 1`: `y_s1 = 2^B + y_orig - k_orig * C >= 2^B - k_orig * C` (so `y_s1 + k_orig * C = 2^B + y_orig >= 2^B`)!
    //       - **HOLD EVERYTHING!! CHECK THAT!!**
    //         `y_s1 + k_orig * C >= 2^B`  <==>  `brw === 1`!
    //         Wait: `k` has ALREADY become `k_s1 = k_orig - brw`!
    //         Check `y_s1 + (k_s1 + 1) * C` vs `2^B`:
    //         - If `brw == 1`: `k_s1 + 1 = k_orig`, so `y_s1 + (k_s1 + 1) * C = 2^B + y_orig >= 2^B`!
    //         - If `brw == 0`: `k_s1 = k_orig`, so `y_s1 + (k_s1 + 1) * C = y_orig + C`: could `y_orig + C >= 2^B`? YES, if `y_orig >= P`!
    //           **WAIT A SECOND!! `0 <= y_orig < P = 2^B - C` ALWAYS!!**
    //           **THEREFORE `y_orig + C < P + C === 2^B` ALWAYS (`100.000%`!!)!!**
    //         - **OHHHHHHHHHHHHHHHHHHHHHHHHHHHHHHHHHHHHHHHHHH!!!!!!!!!!**
    //         - **STOP EVERYTHING!! CHECK THAT ONE-LINE IDENTITY RIGHT NOW!!**
    //           For **EVERY** `0 <= y_orig < P = 2^B - C` and **EVERY** `0 <= k < r`:
    //           - If `brw == 0` (`y_orig >= k * C`): `k_s1 = k`, `y_s1 = y_orig - k * C`, so **`y_s1 + (k_s1 + 1) * C = y_orig + C < P + C = 2^B`**!!
    //           - If `brw == 1` (`y_orig < k * C`): `k_s1 = k - 1`, `y_s1 = 2^B + y_orig - k * C`, so **`y_s1 + (k_s1 + 1) * C = 2^B + y_orig >= 2^B`**!!
    //           **THEREFORE `brw === [y_s1 + (k_s1 + 1) * C >= 2^B]` IDENTICALLY ON 100.000% OF ALL INPUTS `0 <= y_orig < P`!!**
    //           So to uncompute `brw -> 0` BEFORE Step 2:
    //             1. Temporarily `inc_dirty(&[], k)` (`k -> k_s1 + 1`),
    //             2. Add `k * C` into `(y, brw)` -> `brw` XORs `[y_s1 + (k_s1 + 1) * C >= 2^B]` -> **`brw` BECOMES `0`!!**,
    //             3. Subtract `k * C` back from `y` (ignoring overflow),
    //             4. `dec_dirty(&[], k)` (`k -> k_s1`)!
    //         **100% EXACT `0`-FAILURE BORROW UNCOMPUTATION FOR EVERY `0 <= Y < P` (INCLUDING `Y = 0`, `Y = 1`, `Y = P - 1`) AT ZERO EXTRA QUBITS!!**

    // Convert `prime.c_naf` into exact positive bit positions of `C`:
    let mut c_val: i128 = 0;
    for &(sh, is_neg) in &prime.c_naf {
        if is_neg { c_val -= 1i128 << sh; } else { c_val += 1i128 << sh; }
    }
    assert!(c_val > 0);
    let c_u128 = c_val as u128;
    let c_bits: Vec<usize> = (0..128).filter(|&i| (c_u128 >> i) & 1 != 0).collect();

    let pool_yk = disjoint_pool(all_wires, &[y, k, &[*fire, clean_b]]);
    // 1a. Subtract k * C from y, accumulating single borrow into clean_b!
    for &sh in &c_bits {
        b.ttk_asym_add_sub(k, y, sh, true, *fire, Some(clean_b), &pool_yk);
    }
    // 1b. Propagate borrow into k: `k <- k - clean_b`!
    {
        let pool_k = disjoint_pool(all_wires, &[k, &[clean_b]]);
        b.dec_dirty(&[clean_b], k, None, &pool_k);
    }
    // 1c. Uncompute clean_b === [y_s1 + (k_s1 + 1) * C >= 2^B]!
    //     Note: `k_s1 + 1 <= k <= r - 1 < 2^n`, so `k_s1 + 1` NEVER overflows `n` bits!
    {
        let pool_k = disjoint_pool(all_wires, &[k]);
        b.inc_dirty(&[], k, None, &pool_k);
    }
    for &sh in &c_bits {
        b.ttk_asym_add_sub(k, y, sh, false, *fire, Some(clean_b), &pool_yk);
    }
    // Now clean_b === 0!! Subtract k * C back from y mod 2^B!
    for &sh in &c_bits {
        b.ttk_asym_add_sub(k, y, sh, true, *fire, None, &pool_yk);
    }
    {
        let pool_k = disjoint_pool(all_wires, &[k]);
        b.dec_dirty(&[], k, None, &pool_k);
    }

    // Step 2: Exact B-step restoring division of `(k_s1 * 2^B + y_s1)` by `r`!
    // Output: `y` becomes `L = (Y + k*P)/r`, `k` becomes `0^n`, `fire` becomes `0`!
    p0a_div_in_place(b, r, y, k, fire, all_wires);
}

// =========================================================================
// 6. COMPLETE 7-STAGE G-SCALED REVERSE-WALK DIV CORE
// =========================================================================

/// Controlled modular negation: `if en && acc != 0: acc <- m_odd - acc` (Iron-Law safe when en==0!).
fn negate_mod_odd(b: &mut Builder, en: u16, acc: &[u16], m_odd: &[u16], fire: u16, all_wires: &[u16]) {
    let pool = disjoint_pool(all_wires, &[acc, m_odd, &[en, fire]]);
    b.cx(en, fire);
    b.zero_test(&[en], acc, fire, &pool);
    for &q in acc { b.cx(fire, q); }
    b.ttk_ctrl_add(&[fire], m_odd, acc, None, &pool);
    b.inc_dirty(&[fire], acc, None, &pool);
    b.zero_test(&[en], acc, fire, &pool);
    b.cx(en, fire);
}

/// Controlled `acc <- (acc +/- x) mod m_odd` when `0 <= x < m_odd` and `x.len() == m_odd.len()` (`x` disjoint from `en`).
fn mod_add_sub_lt_ctrl(
    b: &mut Builder,
    en: u16,
    x: &[u16],
    acc: &[u16],
    m_odd: &[u16],
    is_sub: bool,
    fire: u16,
    all_wires: &[u16],
) {
    if is_sub {
        b.reverse(|b| mod_add_sub_lt_ctrl(b, en, x, acc, m_odd, false, fire, all_wires));
        return;
    }
    let pool = disjoint_pool(all_wires, &[x, acc, m_odd, &[en, fire]]);
    b.ttk_ctrl_add(&[en], x, acc, Some(fire), &pool);
    b.ttk_ctrl_sub(&[en], m_odd, acc, Some(fire), &pool);
    b.ttk_ctrl_add(&[fire], m_odd, acc, None, &pool);
    b.cx(en, fire);
    b.ttk_lt(&[en], acc, x, fire, &pool);
}

/// Controlled `acc <- (acc +/- x) mod m_odd` when `0 <= x < m_odd < 2^m`, `x_lo.len() == m - 1`,
/// and the implied top bit `x[m - 1]` is `0` (`!x_top_is_one`) or `1` (`x_top_is_one`)!
/// Uses only 1 clean `fire` (`0 -> 0`) and is 100% Iron-Law safe when `en == 0`!
fn mod_add_sub_xtop_ctrl(
    b: &mut Builder,
    en: u16,
    x_lo: &[u16],
    x_top_is_one: bool,
    acc: &[u16],
    m_odd: &[u16],
    is_sub: bool,
    fire: u16,
    all_wires: &[u16],
) {
    if is_sub {
        b.reverse(|b| mod_add_sub_xtop_ctrl(b, en, x_lo, x_top_is_one, acc, m_odd, false, fire, all_wires));
        return;
    }
    let m = m_odd.len();
    assert_eq!(acc.len(), m);
    assert_eq!(x_lo.len() + 1, m);
    let pool_xr = disjoint_pool(all_wires, &[x_lo, m_odd, &[en]]);
    let pool_ar = disjoint_pool(all_wires, &[acc, m_odd, &[en, fire]]);
    let pool_xa = disjoint_pool(all_wires, &[x_lo, acc, &[en, fire]]);
    // 1. Temporarily m_odd <- m_odd - x (guaranteed > 0 since x < m_odd!)
    b.ttk_ctrl_sub(&[en], x_lo, &m_odd[0..m - 1], Some(m_odd[m - 1]), &pool_xr);
    if x_top_is_one { b.cx(en, m_odd[m - 1]); }
    // 2. fire = en & [acc >= m_odd - x] = en & (1 ^ [acc < m_odd_tmp])
    b.cx(en, fire);
    b.ttk_lt(&[en], acc, m_odd, fire, &pool_ar);
    // 3. Restore m_odd <- m_odd + x
    if x_top_is_one { b.cx(en, m_odd[m - 1]); }
    b.ttk_ctrl_add(&[en], x_lo, &m_odd[0..m - 1], Some(m_odd[m - 1]), &pool_xr);
    // 4. Subtract m_odd from acc if fire == 1, then add x mod 2^m -> exact (acc + x) mod m_odd!
    b.ttk_ctrl_sub(&[fire], m_odd, acc, None, &pool_ar);
    b.ttk_ctrl_add(&[en], x_lo, &acc[0..m - 1], Some(acc[m - 1]), &pool_xa);
    if x_top_is_one { b.cx(en, acc[m - 1]); }
    // 5. Uncompute fire = en & [acc_new < x]!
    if !x_top_is_one {
        b.x(acc[m - 1]);
        b.ttk_lt(&[en, acc[m - 1]], &acc[0..m - 1], x_lo, fire, &pool_xa);
        b.x(acc[m - 1]);
    } else {
        b.cx(en, fire);
        b.ccx(en, acc[m - 1], fire);
        b.ttk_lt(&[en, acc[m - 1]], &acc[0..m - 1], x_lo, fire, &pool_xa);
    }
}

#[derive(Clone, Copy)]
enum XModMode<'a> {
    LtFull,                            // x.len() == m_odd.len() and x < m_odd
    LtXTop(bool),                      // x.len() == m_odd.len() - 1 and x + (top<<m-1) < m_odd
    WindowT(usize, &'a [u16]),         // x = x[0..t_hi] + 2^{t_hi} * x_hi_pad, where x_hi_pad.len() == m_odd.len() and x_hi_pad < m_odd!
}

/// Controlled `acc <- (2^{gap} * acc +/- x) mod m_odd` using the fastest exact mode for `x`.
fn shift_add_sub_x_mod_odd(
    b: &mut Builder,
    en: u16,
    acc: &[u16],
    x: &[u16],
    m_odd: &[u16],
    gap: usize,
    is_neg: bool,
    mode: XModMode<'_>,
    fire: u16,
    all_wires: &[u16],
) {
    match mode {
        XModMode::LtFull => {
            for _ in 0..gap { double_mod_odd(b, en, acc, m_odd, None, fire, all_wires); }
            mod_add_sub_lt_ctrl(b, en, x, acc, m_odd, is_neg, fire, all_wires);
        }
        XModMode::LtXTop(top_one) => {
            for _ in 0..gap { double_mod_odd(b, en, acc, m_odd, None, fire, all_wires); }
            mod_add_sub_xtop_ctrl(b, en, x, top_one, acc, m_odd, is_neg, fire, all_wires);
        }
        XModMode::WindowT(t_hi, x_hi_pad) => {
            // x = x[0..t_hi] + 2^{t_hi} * x_hi_pad with 0 <= x_hi_pad < m_odd!
            if is_neg { negate_mod_odd(b, en, acc, m_odd, fire, all_wires); }
            if gap >= t_hi {
                for _ in 0..(gap - t_hi) { double_mod_odd(b, en, acc, m_odd, None, fire, all_wires); }
            } else {
                for _ in 0..(t_hi - gap) { b.reverse(|b| double_mod_odd(b, en, acc, m_odd, None, fire, all_wires)); }
            }
            mod_add_sub_lt_ctrl(b, en, x_hi_pad, acc, m_odd, false, fire, all_wires);
            for j in (0..t_hi).rev() {
                double_mod_odd(b, en, acc, m_odd, Some(x[j]), fire, all_wires);
            }
            if is_neg { negate_mod_odd(b, en, acc, m_odd, fire, all_wires); }
        }
    }
}

/// Controlled `acc <- (k_w + P * x) mod m_odd` into clean `acc = 0^{m_odd.len()}` (`m_odd` ODD `>= 1`).
fn compute_kw_plus_p_x_mod_odd(
    b: &mut Builder,
    en: u16,
    acc: &[u16],
    x: &[u16],
    k_w: &[u16],
    m_odd: &[u16],
    prime: &PrimeSpec,
    x_mode: XModMode<'_>,
    k_mode: XModMode<'_>,
    fire: u16,
    all_wires: &[u16],
) {
    let mut terms: Vec<(usize, bool)> = Vec::with_capacity(prime.c_naf.len() + 1);
    terms.push((prime.b_bits, false));
    for &(sh, is_neg) in &prime.c_naf { terms.push((sh, !is_neg)); }
    terms.sort_by(|a, b| b.0.cmp(&a.0));

    // Term 0: `acc <- x mod m_odd` (from clean 0!)
    match x_mode {
        XModMode::LtFull => mod_add_sub_lt_ctrl(b, en, x, acc, m_odd, false, fire, all_wires),
        XModMode::LtXTop(top_one) => mod_add_sub_xtop_ctrl(b, en, x, top_one, acc, m_odd, false, fire, all_wires),
        XModMode::WindowT(t_hi, x_hi_pad) => {
            mod_add_sub_lt_ctrl(b, en, x_hi_pad, acc, m_odd, false, fire, all_wires);
            for j in (0..t_hi).rev() { double_mod_odd(b, en, acc, m_odd, Some(x[j]), fire, all_wires); }
        }
    }
    let mut prev_sh = terms[0].0;
    for &(sh, is_neg) in &terms[1..] {
        let gap = prev_sh - sh;
        shift_add_sub_x_mod_odd(b, en, acc, x, m_odd, gap, is_neg, x_mode, fire, all_wires);
        prev_sh = sh;
    }
    for _ in 0..prev_sh {
        double_mod_odd(b, en, acc, m_odd, None, fire, all_wires);
    }

    // Add `k_w` mod `m_odd`: now `acc === (k_w + P * x) mod m_odd`!
    shift_add_sub_x_mod_odd(b, en, acc, k_w, m_odd, 0, false, k_mode, fire, all_wires);
}

/// Default-on lever switch for Stage 7a `toggle_ov_predicate` 3-even-window collapse (`(1,1)+(2,3)+(4..=n-2)`).
const DIV_S7A_OV_3WIN: bool = true;

/// Default-on lever switch for Stage 2 (`Walk #1`) clean `y[B-1]` spare lease on `spare == false` cores (`ITEM 4`).
const DIV_WALK1_YTOP_SPARE: bool = true;

/// Controlled `acc <- (k_w + P * x) mod m_odd` into clean `acc = 0^{m_odd.len()}` (`m_odd` ODD `>= 1`)
/// for arbitrary `n`-bit `x` and `k_w` (NO `x_hi_pad` required!), using `eval_neg_p_alt` + `negate_mod_odd` + `add_y_mod_odd`.
fn compute_kw_plus_p_x_mod_odd_alt(
    b: &mut Builder,
    en: u16,
    acc: &[u16],
    x: &[u16],
    k_w: &[u16],
    m_odd: &[u16],
    prime: &PrimeSpec,
    fire: u16,
    all_wires: &[u16],
) {
    // 1. acc <- (-P * x) mod m_odd
    eval_neg_p_alt(
        b,
        x,
        prime,
        |b, bit_in, is_inv| {
            if is_inv {
                b.reverse(|b| double_mod_odd(b, en, acc, m_odd, bit_in, fire, all_wires));
            } else {
                double_mod_odd(b, en, acc, m_odd, bit_in, fire, all_wires);
            }
        },
        |b| negate_mod_odd(b, en, acc, m_odd, fire, all_wires),
    );
    // 2. acc <- (+P * x) mod m_odd
    negate_mod_odd(b, en, acc, m_odd, fire, all_wires);
    // 3. acc <- (k_w + P * x) mod m_odd
    add_y_mod_odd(b, en, acc, k_w, m_odd, fire, all_wires);
}

/// Exact Wrap-Recovery predicate: `ov_tgt ^= [Z_k < r] & [((-P * Z_k) mod r) != R_r]`!
fn toggle_ov_predicate(
    b: &mut Builder,
    r_w: &[u16],
    k_w: &[u16],
    y: &[u16],
    ov_tgt: u16,
    aux0: u16,
    aux1: u16,
    sign: u16,
    prime: &PrimeSpec,
    all_wires: &[u16],
) {
    let n = r_w.len();
    let b_bits = y.len();
    assert_eq!(k_w.len(), n);
    assert!(b_bits + 2 >= 2 * n, "toggle_ov_predicate requires B + 2 >= 2*n (got B={}, n={})", b_bits, n);

    // ---- WINDOW 0: `t == 0` (`r_w[0] == 1`, ODD `r`) ----
    if b_bits >= 2 * n {
        let toggle_en = |b: &mut Builder| {
            let p1 = disjoint_pool(all_wires, &[&y[n..b_bits], &[r_w[0], aux1]]);
            b.zero_test(&[r_w[0]], &y[n..b_bits], aux1, &p1);
            let p2 = disjoint_pool(all_wires, &[&y[0..n], r_w, &[aux0, aux1]]);
            b.ttk_lt(&[aux1], &y[0..n], r_w, aux0, &p2);
            b.zero_test(&[r_w[0]], &y[n..b_bits], aux1, &p1);
        };
        toggle_en(b);
        let r_chk = &y[n..2 * n];
        compute_kw_plus_p_x_mod_odd(b, aux0, r_chk, &y[0..n], k_w, r_w, prime, XModMode::LtFull, XModMode::LtFull, aux1, all_wires);
        let pool_z = disjoint_pool(all_wires, &[r_chk, &[aux0, ov_tgt]]);
        b.cx(aux0, ov_tgt);
        b.zero_test(&[aux0], r_chk, ov_tgt, &pool_z);
        b.reverse(|b| compute_kw_plus_p_x_mod_odd(b, aux0, r_chk, &y[0..n], k_w, r_w, prime, XModMode::LtFull, XModMode::LtFull, aux1, all_wires));
        toggle_en(b);
    } else {
        let mut r_chk: Vec<u16> = Vec::with_capacity(n);
        r_chk.extend_from_slice(&y[n - 1..b_bits]);
        if r_chk.len() < n { r_chk.push(aux1); }
        assert_eq!(r_chk.len(), n);

        // Sub-case 0a: y[n - 1..b_bits] == 0 AND r_w[0] == 1 AND y[0..n] < r_w (`LtXTop(false)` = 256 steps!)
        {
            let toggle_en = |b: &mut Builder| {
                let p1 = disjoint_pool(all_wires, &[&y[n - 1..b_bits], &[r_w[0], aux1]]);
                b.zero_test(&[r_w[0]], &y[n - 1..b_bits], aux1, &p1);
                let p2 = disjoint_pool(all_wires, &[&y[0..n], r_w, &[aux0, aux1]]);
                b.ttk_lt(&[aux1], &y[0..n], r_w, aux0, &p2);
                b.zero_test(&[r_w[0]], &y[n - 1..b_bits], aux1, &p1);
            };
            toggle_en(b);
            compute_kw_plus_p_x_mod_odd(b, aux0, &r_chk, &y[0..n - 1], k_w, r_w, prime, XModMode::LtXTop(false), XModMode::LtFull, sign, all_wires);
            let pool_z = disjoint_pool(all_wires, &[&r_chk, &[aux0, ov_tgt]]);
            b.cx(aux0, ov_tgt);
            b.zero_test(&[aux0], &r_chk, ov_tgt, &pool_z);
            b.reverse(|b| compute_kw_plus_p_x_mod_odd(b, aux0, &r_chk, &y[0..n - 1], k_w, r_w, prime, XModMode::LtXTop(false), XModMode::LtFull, sign, all_wires));
            toggle_en(b);
        }
        // Sub-case 0b: y[n..b_bits] == 0 AND y[n-1] == 1 AND r_w[0] == 1 AND y[0..n] < r_w (`LtXTop(true)` = 256 steps!)
        {
            let toggle_en = |b: &mut Builder| {
                let p1 = disjoint_pool(all_wires, &[&y[n - 1..b_bits], &[r_w[0], aux1]]);
                b.zero_test(&[r_w[0], y[n - 1]], &y[n..b_bits], aux1, &p1);
                let p2 = disjoint_pool(all_wires, &[&y[0..n], r_w, &[aux0, aux1]]);
                b.ttk_lt(&[aux1], &y[0..n], r_w, aux0, &p2);
                b.zero_test(&[r_w[0], y[n - 1]], &y[n..b_bits], aux1, &p1);
            };
            toggle_en(b);
            b.cx(aux0, y[n - 1]);
            compute_kw_plus_p_x_mod_odd(b, aux0, &r_chk, &y[0..n - 1], k_w, r_w, prime, XModMode::LtXTop(true), XModMode::LtFull, sign, all_wires);
            let pool_z = disjoint_pool(all_wires, &[&r_chk, &[aux0, ov_tgt]]);
            b.cx(aux0, ov_tgt);
            b.zero_test(&[aux0], &r_chk, ov_tgt, &pool_z);
            b.reverse(|b| compute_kw_plus_p_x_mod_odd(b, aux0, &r_chk, &y[0..n - 1], k_w, r_w, prime, XModMode::LtXTop(true), XModMode::LtFull, sign, all_wires));
            b.cx(aux0, y[n - 1]);
            toggle_en(b);
        }
    }

    // ---- EVEN WINDOWS (`1 <= t <= n - 2`): 3-window collapse `(1,1) + (2,3) + (4..=n-2)`! ----
    // Note: `t == n - 1` means `r = 2^{n - 1} | 2^B` (since `n - 1 < B`), where `ov === 0` identically!
    assert!(n - 1 <= b_bits);
    let mut windows: Vec<(usize, usize, usize, bool)> = Vec::new(); // (t_lo, t_hi, t_bits, use_alt)
    if n >= 3 {
        windows.push((1, 1, 0, false));
    }
    if DIV_S7A_OV_3WIN {
        if n >= 4 {
            let hi2 = (n - 2).min(3);
            let tb2 = if hi2 == 2 { 0 } else { 1 };
            windows.push((2, hi2, tb2, false));
        }
        if n >= 6 {
            let t_lo_m = 4usize;
            let t_hi_m = n - 2;
            let tb_m = if t_hi_m == t_lo_m {
                0
            } else {
                ((t_hi_m - t_lo_m + 1).next_power_of_two().trailing_zeros() as usize).max(1)
            };
            windows.push((t_lo_m, t_hi_m, tb_m, true));
        }
    } else {
        let mut t_lo_cur = 2usize;
        while t_lo_cur <= n - 2 {
            let t_hi_cur = (2 * t_lo_cur - 1).min(n - 2);
            let t_bits = if t_hi_cur == t_lo_cur {
                0
            } else {
                ((t_hi_cur - t_lo_cur + 1).next_power_of_two().trailing_zeros() as usize).max(1)
            };
            assert!(t_bits < t_lo_cur);
            windows.push((t_lo_cur, t_hi_cur, t_bits, false));
            t_lo_cur = t_hi_cur + 1;
        }
    }

    for (t_lo, t_hi, t_bits, use_alt) in windows {
        let m_odd = n - t_lo;
        let diff = t_hi - t_lo;
        let mut r_chk: Vec<u16> = Vec::with_capacity(m_odd);
        let mut pad_pool: Vec<u16> = Vec::new();
        for &w in &y[n..b_bits] {
            if r_chk.len() < m_odd {
                r_chk.push(w);
            } else {
                pad_pool.push(w);
            }
        }
        if r_chk.len() < m_odd {
            r_chk.push(aux1);
        } else {
            pad_pool.push(aux1);
        }
        assert_eq!(r_chk.len(), m_odd);
        let fire_h = sign;

        let toggle_en = |b: &mut Builder| {
            if t_lo == t_hi {
                let mut z = Vec::with_capacity(t_lo + (b_bits - n));
                z.extend_from_slice(&r_w[0..t_lo]);
                z.extend_from_slice(&y[n..b_bits]);
                let p1 = disjoint_pool(all_wires, &[&z, &[r_w[t_lo], aux1]]);
                b.zero_test(&[r_w[t_lo]], &z, aux1, &p1);
                let p2 = disjoint_pool(all_wires, &[&y[0..n], r_w, &[aux0, aux1]]);
                b.ttk_lt(&[aux1], &y[0..n], r_w, aux0, &p2);
                b.zero_test(&[r_w[t_lo]], &z, aux1, &p1);
            } else {
                let mut z1 = Vec::with_capacity(t_lo + (b_bits - n));
                z1.extend_from_slice(&r_w[0..t_lo]);
                z1.extend_from_slice(&y[n..b_bits]);
                let p1 = disjoint_pool(all_wires, &[&z1, &[aux1]]);
                let mut z2 = Vec::with_capacity(t_hi + 1 + (b_bits - n));
                z2.extend_from_slice(&r_w[0..=t_hi]);
                z2.extend_from_slice(&y[n..b_bits]);
                let p2 = disjoint_pool(all_wires, &[&z2, &[aux1]]);
                b.zero_test(&[], &z1, aux1, &p1);
                b.zero_test(&[], &z2, aux1, &p2);
                let p_lt = disjoint_pool(all_wires, &[&y[0..n], r_w, &[aux0, aux1]]);
                b.ttk_lt(&[aux1], &y[0..n], r_w, aux0, &p_lt);
                b.zero_test(&[], &z2, aux1, &p2);
                b.zero_test(&[], &z1, aux1, &p1);
            }
        };
        toggle_en(b);

        let r_odd = &r_w[t_lo..n];
        let t_reg: Vec<u16> = if !use_alt {
            r_w[0..t_bits].to_vec()
        } else {
            let mut tr = Vec::with_capacity(t_bits);
            for &q in &r_w[0..t_lo] {
                if tr.len() < t_bits { tr.push(q); }
            }
            for &q in &pad_pool {
                if tr.len() < t_bits { tr.push(q); }
            }
            assert_eq!(tr.len(), t_bits, "toggle_ov eval_alt t_reg short: need={} have={}", t_bits, tr.len());
            tr
        };
        let toggle_treg = |b: &mut Builder| {
            if t_bits == 0 { return; }
            for tv in t_lo..=t_hi {
                let toff = tv - t_lo;
                if toff == 0 { continue; }
                let pool = disjoint_pool(all_wires, &[&r_w[t_lo..=tv], &t_reg, &[aux0, fire_h]]);
                b.xs(&r_w[t_lo..tv]);
                let mut cc = Vec::with_capacity(tv - t_lo + 2);
                cc.push(aux0);
                cc.extend_from_slice(&r_w[t_lo..=tv]);
                b.mcx_dirty(&cc, fire_h, &pool);
                for bit in 0..t_bits {
                    if (toff >> bit) & 1 != 0 { b.cx(fire_h, t_reg[bit]); }
                }
                b.mcx_dirty(&cc, fire_h, &pool);
                b.xs(&r_w[t_lo..tv]);
            }
        };
        let rot_r = |b: &mut Builder, right: bool| {
            if t_bits == 0 { return; }
            let pool_rot = disjoint_pool(all_wires, &[r_odd, &t_reg, &[aux0, fire_h]]);
            if right {
                b.barrel_rot_right_clean(aux0, r_odd, &t_reg, fire_h, &pool_rot);
            } else {
                b.barrel_rot_left_clean(aux0, r_odd, &t_reg, fire_h, &pool_rot);
            }
        };

        let mut x_hi_pad: Vec<u16> = Vec::new();
        let mut k_hi_pad: Vec<u16> = Vec::new();
        if !use_alt {
            assert!(pad_pool.len() >= diff, "toggle_ov pad_pool {} < diff {} (t_lo={}, t_hi={})", pad_pool.len(), diff, t_lo, t_hi);
            x_hi_pad.extend_from_slice(&y[t_hi..n]);
            x_hi_pad.extend_from_slice(&pad_pool[..diff]);
            k_hi_pad.extend_from_slice(&k_w[t_hi..n]);
            k_hi_pad.extend_from_slice(&pad_pool[..diff]);
            assert_eq!(x_hi_pad.len(), m_odd);
            assert_eq!(k_hi_pad.len(), m_odd);
        }

        toggle_treg(b);
        rot_r(b, true);
        if use_alt {
            compute_kw_plus_p_x_mod_odd_alt(b, aux0, &r_chk, &y[0..n], k_w, r_odd, prime, fire_h, all_wires);
        } else {
            let x_mode_ev = XModMode::WindowT(t_hi, &x_hi_pad);
            let k_mode_ev = XModMode::WindowT(t_hi, &k_hi_pad);
            compute_kw_plus_p_x_mod_odd(b, aux0, &r_chk, &y[0..n], k_w, r_odd, prime, x_mode_ev, k_mode_ev, fire_h, all_wires);
        }
        rot_r(b, false);
        toggle_treg(b);

        {
            let pool_rc = disjoint_pool(all_wires, &[&r_chk, &[aux0, fire_h]]);
            b.zero_test(&[aux0], &r_chk, fire_h, &pool_rc);
            let y_lo = &y[0..t_hi];
            let pool_yl = disjoint_pool(all_wires, &[y_lo]);
            mul_c_inplace_mod2m(b, y_lo, &prime.c_naf, &pool_yl);

            b.cx(aux0, ov_tgt);
            for tv in t_lo..=t_hi {
                for i in 0..tv { b.cx(k_w[i], y_lo[i]); }
                let mut z = Vec::with_capacity((tv - t_lo) + tv);
                z.extend_from_slice(&r_w[t_lo..tv]);
                z.extend_from_slice(&y_lo[0..tv]);
                let pool_tv = disjoint_pool(all_wires, &[&z, &[fire_h, r_w[tv], ov_tgt]]);
                b.zero_test(&[fire_h, r_w[tv]], &z, ov_tgt, &pool_tv);
                for i in 0..tv { b.cx(k_w[i], y_lo[i]); }
            }

            b.reverse(|b| mul_c_inplace_mod2m(b, y_lo, &prime.c_naf, &pool_yl));
            b.zero_test(&[aux0], &r_chk, fire_h, &pool_rc);
        }

        toggle_treg(b);
        rot_r(b, true);
        if use_alt {
            b.reverse(|b| compute_kw_plus_p_x_mod_odd_alt(b, aux0, &r_chk, &y[0..n], k_w, r_odd, prime, fire_h, all_wires));
        } else {
            let x_mode_ev = XModMode::WindowT(t_hi, &x_hi_pad);
            let k_mode_ev = XModMode::WindowT(t_hi, &k_hi_pad);
            b.reverse(|b| compute_kw_plus_p_x_mod_odd(b, aux0, &r_chk, &y[0..n], k_w, r_odd, prime, x_mode_ev, k_mode_ev, fire_h, all_wires));
        }
        rot_r(b, false);
        toggle_treg(b);

        toggle_en(b);
    }
}

/// Emit minimal swap cycles (each 3 CX, absorbed at 0 T by `post_pass::Swp`) moving each logical slot `i`
/// from physical wire `cur[i]` onto its target physical wire `target[i]`.
fn emit_perm_swaps(b: &mut Builder, cur: &[u16], target: &[u16]) {
    assert_eq!(cur.len(), target.len());
    let mut loc = cur.to_vec();
    for i in 0..loc.len() {
        if loc[i] == target[i] { continue; }
        let phys_a = loc[i];
        let phys_b = target[i];
        let j = (i + 1..loc.len()).find(|&k| loc[k] == phys_b).expect("emit_perm_swaps: not a permutation");
        b.swap(phys_a, phys_b);
        loc.swap(i, j);
    }
    debug_assert_eq!(loc, target);
}

#[derive(Clone, Debug, Default)]
pub struct StageCounts {
    pub stages: Vec<(&'static str, usize, usize)>, // (name, rows, ccx)
}

fn count_ccx(rows: &[Row]) -> usize {
    rows.iter().filter(|r| r[0] == 13).count()
}

pub struct DivCoreCfg {
    pub n: usize,
    pub prime: PrimeSpec,
    pub r: Vec<u16>,      // len n (1 <= r < 2^n, restored identically)
    pub y: Vec<u16>,      // len B (0 <= Y < P -> L = Y * r^-1 mod P)
    pub clean: Vec<u16>,  // len n + 4 (all 0 -> all 0)
    pub pass: Vec<u16>,   // untouched dirty passengers (incl. sigma); len >= 16 (prod: 110 for I4, 113 for I12)
    pub bit0: u16,        // first classical BitId to allocate (uses n + 1 bits: [bit0 .. bit0 + n + 1))
    pub op0_hmr: Option<(u16, u16)>, // Optional op-0 Hmr(q -> bit) (ITEM 12: Some((q112, 11869)))
}

/// Emit the complete clean-room 7-stage DIV core strictly in `{X, CX, CCX, Hmr, Z}`!
/// Restores EVERY wire to its exact input physical lane at exit (`r`, `y`, `clean`, `pass` all in-place!).
pub fn emit_div_core(cfg: &DivCoreCfg) -> (Builder, StageCounts) {
    div_impl(cfg, false)
}
#[cfg(test)]
pub(crate) fn emit_div_core_s6b_mutant(cfg: &DivCoreCfg) -> (Builder, StageCounts) {
    div_impl_inner(cfg, false, false, true, false)
}
#[cfg(test)]
pub(crate) fn emit_div_core_s6b_sp_mutant(cfg: &DivCoreCfg) -> (Builder, StageCounts) {
    div_impl_inner(cfg, false, false, false, true)
}
fn div_impl(cfg: &DivCoreCfg, spare: bool) -> (Builder, StageCounts) {
    div_impl_inner(cfg, spare, false, false, false)
}
fn div_impl_inner(
    cfg: &DivCoreCfg,
    spare: bool,
    force_opt627: bool,
    omit_s6b_phase_mutant: bool,
    omit_s6b_sp_phase_mutant: bool,
) -> (Builder, StageCounts) {
    let n = cfg.n;
    let b_bits = cfg.prime.b_bits;
    assert_eq!(cfg.r.len(), n);
    assert_eq!(cfg.y.len(), b_bits);
    let compact = (n == 128 || n == 129) && b_bits == 256 && cfg.clean.len() == n + 3;
    assert_eq!(cfg.clean.len(), n + if compact { 3 } else { 4 });
    if compact {
        let exp_pass = if n == 128 { 111 } else { 110 };
        let exp_width = if n == 128 { 626 } else { 627 };
        assert!(!spare && cfg.op0_hmr.is_none() && cfg.pass.len() == exp_pass);
        let mut lanes = cfg.clean.iter().chain(&cfg.pass).chain(&cfg.y).chain(&cfg.r)
            .copied().collect::<Vec<_>>();
        lanes.sort_unstable();
        assert!(lanes.iter().copied().eq(0..exp_width));
    }
    assert!(cfg.pass.len() + b_bits >= n + 3, "not enough dirty loans for walk");
    if let Some((_, ct_hmr)) = cfg.op0_hmr {
        assert!(
            ct_hmr < cfg.bit0 || ct_hmr >= cfg.bit0 + (n as u16) + 2,
            "op0_hmr bit {} collides with bit0..bit0+n+2 ({}..{})",
            ct_hmr, cfg.bit0, cfg.bit0 + (n as u16) + 2
        );
    }

    let mut b = Builder::new();
    b.spare = spare;
    b.opt627 = compact || force_opt627;
    if b.spare {assert!(cfg.r.iter().chain(&cfg.y).chain(&cfg.clean).chain(&cfg.pass).all(|&q|q<627))}
    let mut sc = StageCounts::default();
    let mut mark_stage = |name: &'static str, rows: &[Row], prev: &mut usize| {
        let slice = &rows[*prev..];
        sc.stages.push((name, slice.len(), count_ccx(slice)));
        *prev = rows.len();
    };
    let mut prev_len = 0usize;

    // Optional Op-0 Hmr (ITEM 12: Hmr(q112 -> b = 11869) at exact off = 0!)
    if let Some((q_hmr, ct_hmr)) = cfg.op0_hmr {
        b.hmr(q_hmr, ct_hmr);
    }

    // Collect full universe of active + passive physical wires for alias-free dirty-pool allocation
    let mut all_wires: Vec<u16> = Vec::with_capacity(cfg.pass.len() + b_bits + 2 * n + 4);
    all_wires.extend_from_slice(&cfg.pass);
    all_wires.extend_from_slice(&cfg.r);
    all_wires.extend_from_slice(&cfg.y);
    all_wires.extend_from_slice(&cfg.clean);

    // Classical BitIds: m_s1 = bit0, m_gu[0..n] = bit0 + 1 .. bit0 + 1 + n, m_ov = bit0 + 1 + n
    let m_s1: u16 = cfg.bit0;
    let m_gu: Vec<u16> = (0..n).map(|j| cfg.bit0 + 1 + j as u16).collect();
    let m_ov: u16 = cfg.bit0 + 1 + n as u16;

    // Logical wire trackers (restored to exact physical cfg lanes at exit!)
    let mut y: Vec<u16> = cfg.y.clone();
    let l_lo: Vec<u16> = cfg.r.clone();
    let mut r_lo: Vec<u16> = cfg.clean[0..n].to_vec();
    let l_top: u16 = cfg.clean[n];
    let r_top: u16 = cfg.clean[n + 1];
    let mut fire: u16 = cfg.clean[n + 2];


    // ---- STAGE 1 (P0a): Y -> (Q_r, R_r) ----
    p0a_div_in_place(&mut b, &l_lo, &mut y, &mut r_lo, &mut fire, &all_wires);
    mark_stage("S1_P0a", &b.rows, &mut prev_len);
    // Conditional compact 627Q domain: Q_r, Z_exact, Z_scaled, Z_half_k fit in 255 bits
    // (0 / 65,536 violations on real secp256k1 adds; analytical P < 2^-126).
    // S1 rotates y, so pop logical y[255] here to serve as clean `sign` across S2..S5.3e.
    let mut sign = if compact { y.pop().unwrap() } else { cfg.clean[n + 3] };

    // Build n+1-bit walk registers `l = [l_lo, l_top]`, `r_reg = [r_lo, r_top]`
    let mut l: Vec<u16> = Vec::with_capacity(n + 1);
    l.extend_from_slice(&l_lo);
    l.push(l_top);
    let mut r_reg: Vec<u16> = Vec::with_capacity(n + 1);
    r_reg.extend_from_slice(&r_lo);
    r_reg.push(r_top);

    // ---- STAGE 2 (Walk #1: all_gcd = true, forward on (r, R_r)) ----
    {
        let use_ytop_spare = !compact && !b.spare && DIV_WALK1_YTOP_SPARE && n >= 2;
        let use_i4_y254_spare = compact && !b.spare && b.opt627 && B4_04_I4_S2_Y254_SPARE;
        let y_top = if use_ytop_spare { y[b_bits - 1] } else if use_i4_y254_spare { y[254] } else { 0 };
        if use_ytop_spare {
            // Bijectively map `(r == 1, y_top == 1) <-> (l = 0, y_top = 0)` so `y_top === 0`
            // on 100% of all inputs `(r >= 1, 0 <= Y < P)` (for `r >= 2`, `Q_r = floor(Y/r) < 2^{B-1}`)!
            let p_r1 = disjoint_pool(&all_wires, &[&l[0..n], &[fire, y_top]]);
            b.zero_test(&[l[0], y_top], &l[1..n], fire, &p_r1);
            b.cx(fire, l[0]);
            b.cx(fire, y_top);
            b.zero_test(&[], &l[0..n], fire, &p_r1);
        }
        let loan = if use_ytop_spare || use_i4_y254_spare {
            disjoint_pool(&all_wires, &[&l, &r_reg, &[fire, sign, y_top]])
        } else {
            disjoint_pool(&all_wires, &[&l, &r_reg, &[fire, sign]])
        };
        let wcfg = SignedRelayCfg {
            n, l: l.clone(), r: r_reg.clone(), loan, fire, sign,
            back: false, all_gcd: true, no_prelude: false,
            spare_wire: if use_ytop_spare || use_i4_y254_spare { Some(y_top) } else { None },
        };
        relay_walk::emit(&wcfg, &mut b);
        if use_ytop_spare {
            let p_r1 = disjoint_pool(&all_wires, &[&l[0..n], &[fire, y_top]]);
            b.zero_test(&[], &l[0..n], fire, &p_r1);
            b.cx(fire, l[0]);
            b.cx(fire, y_top);
            b.zero_test(&[l[0], y_top], &l[1..n], fire, &p_r1);
        }
    }
    mark_stage("S2_Walk1", &b.rows, &mut prev_len);

    // Reversed views: R_rev[0..k_fin] = r', R_rev[k_fin..=n] = 0 (R_rev[n] === 0 ALWAYS!)
    //                 L_rev[0..k_fin] = u_pos, L_rev[k_fin..=n] = rev(g)!
    let r_rev: Vec<u16> = (0..=n).map(|i| r_reg[n - i]).collect();
    let l_rev: Vec<u16> = (0..=n).map(|i| l[n - i]).collect();

    let toggle_rp_eq1 = |b: &mut Builder, tgt: u16| {
        let pool = disjoint_pool(&all_wires, &[&r_rev[0..n], &[tgt]]);
        b.zero_test(&[r_rev[0]], &r_rev[1..n], tgt, &pool);
    };
    let toggle_rp_eq2 = |b: &mut Builder, tgt: u16| {
        let mut z = Vec::with_capacity(n - 1);
        z.push(r_rev[0]);
        z.extend_from_slice(&r_rev[2..n]);
        let pool = disjoint_pool(&all_wires, &[&r_rev[0..n], &[tgt]]);
        b.zero_test(&[r_rev[1]], &z, tgt, &pool);
    };
    let toggle_rp_ge3 = |b: &mut Builder, tgt: u16| {
        b.x(tgt);
        toggle_rp_eq1(b, tgt);
        toggle_rp_eq2(b, tgt);
    };
    let negate_lrev_mod_rp = |b: &mut Builder, en: u16, scratch: u16| {
        for kv in 2..=n {
            let pool_s = disjoint_pool(&all_wires, &[&r_rev[kv - 1..n], &[en, scratch]]);
            b.zero_test(&[en, r_rev[kv - 1]], &r_rev[kv..n], scratch, &pool_s);
            let pool_d = disjoint_pool(&all_wires, &[&l_rev[kv..=n], &[scratch]]);
            b.dec_dirty(&[scratch], &l_rev[kv..=n], None, &pool_d);
            b.zero_test(&[en, r_rev[kv - 1]], &r_rev[kv..n], scratch, &pool_s);
        }
        for i in 0..n {
            let pool_s = disjoint_pool(&all_wires, &[&r_rev[i..n], &[en, scratch]]);
            b.cx(en, scratch);
            b.zero_test(&[en], &r_rev[i..n], scratch, &pool_s);
            b.cx(scratch, l_rev[i]);
            b.zero_test(&[en], &r_rev[i..n], scratch, &pool_s);
            b.cx(en, scratch);
        }
        let pool_a = disjoint_pool(&all_wires, &[&r_rev[0..n], &l_rev, &[en]]);
        b.ttk_ctrl_add(&[en], &r_rev[0..n], &l_rev[0..n], Some(l_rev[n]), &pool_a);
        b.inc_dirty(&[en], &l_rev, None, &pool_a);
    };
    let xor_gt_half_rp = |b: &mut Builder, en: u16, tgt: u16, scratch: u16| {
        let xor_lrev_kfin = |b: &mut Builder| {
            for kv in 2..=n {
                let pool_s = disjoint_pool(&all_wires, &[&r_rev[kv - 1..n], &[en, scratch]]);
                b.zero_test(&[en, r_rev[kv - 1]], &r_rev[kv..n], scratch, &pool_s);
                b.ccx(scratch, l_rev[kv], tgt);
                b.zero_test(&[en, r_rev[kv - 1]], &r_rev[kv..n], scratch, &pool_s);
            }
        };
        b.cx(en, tgt);
        xor_lrev_kfin(b);
        let pool_sub = disjoint_pool(&all_wires, &[&r_rev[1..=n], &l_rev[0..n], &[en, l_rev[n]]]);
        b.ttk_ctrl_sub(&[en], &r_rev[1..=n], &l_rev[0..n], Some(l_rev[n]), &pool_sub);
        b.dec_dirty(&[en], &l_rev[0..=n], None, &pool_sub);
        xor_lrev_kfin(b);
        b.inc_dirty(&[en], &l_rev[0..=n], None, &pool_sub);
        b.ttk_ctrl_add(&[en], &r_rev[1..=n], &l_rev[0..n], Some(l_rev[n]), &pool_sub);
    };

    // ---- STAGE 3a: Pack Z_exact = q_h * r' + u_mix into `y`, clearing L_rev[0..k_fin] -> 0^{k_fin} ----
    {
        toggle_rp_ge3(&mut b, fire);
        b.ccx(fire, y[0], sign);
        let en_neg = r_rev[n];
        b.ccx(fire, y[0], en_neg);
        toggle_rp_ge3(&mut b, fire);
        negate_lrev_mod_rp(&mut b, en_neg, fire);
        toggle_rp_ge3(&mut b, fire);
        b.ccx(fire, y[0], en_neg);
        xor_gt_half_rp(&mut b, fire, y[0], r_rev[n]);
        toggle_rp_ge3(&mut b, fire);
    }
    {
        toggle_rp_eq2(&mut b, fire);
        b.cx(fire, l_rev[0]);
        b.ccx(fire, y[0], l_rev[0]);
        b.ccx(fire, l_rev[0], y[0]);
        toggle_rp_eq2(&mut b, fire);
    }
    {
        b.x(fire);
        toggle_rp_eq1(&mut b, fire);
        let pool_y = disjoint_pool(&all_wires, &[&y, &[fire]]);
        b.rot_right(&[fire], &y, 1, &pool_y);
        toggle_rp_eq1(&mut b, fire);
        b.x(fire);
    }
    {
        let en = r_rev[n];
        let small_hi = n.min(9);
        for kv in 1..=small_hi {
            let pool_e = disjoint_pool(&all_wires, &[&r_rev[kv - 1..n], &[en]]);
            b.zero_test(&[r_rev[kv - 1]], &r_rev[kv..n], en, &pool_e);
            pack_z_exact_fixed_k(&mut b, en, &r_rev, &l_rev, &y, kv, fire, &all_wires);
            b.zero_test(&[r_rev[kv - 1]], &r_rev[kv..n], en, &pool_e);
        }
        if n > 9 {
            let pool_e = disjoint_pool(&all_wires, &[&r_rev[9..n], &[en]]);
            b.x(en);
            b.zero_test(&[], &r_rev[9..n], en, &pool_e);
            pack_z_exact_dyn_ge10(&mut b, en, &r_rev, &l_rev, &y, fire, &all_wires);
            b.zero_test(&[], &r_rev[9..n], en, &pool_e);
            b.x(en);
        }
    }
    mark_stage("S3a_Zexact", &b.rows, &mut prev_len);

    // ---- STAGE 3b: Compute W_pos in L_rev[0..k_fin], Hmr(sign_eff -> m_s1), w_flip -> sign ----
    {
        toggle_rp_eq2(&mut b, fire);
        b.cx(fire, l_rev[0]);
        toggle_rp_eq2(&mut b, fire);
        stage3b_horner_w_preserving_g(&mut b, &r_rev, &l_rev, &y, &cfg.prime, fire, &all_wires);
    }
    {
        let en_neg = r_rev[n];
        toggle_rp_ge3(&mut b, fire);
        b.ccx(fire, sign, en_neg);
        toggle_rp_ge3(&mut b, fire);
        negate_lrev_mod_rp(&mut b, en_neg, fire);
        toggle_rp_ge3(&mut b, fire);
        b.ccx(fire, sign, en_neg);
        toggle_rp_ge3(&mut b, fire);
        b.hmr(sign, m_s1);
    }
    {
        toggle_rp_ge3(&mut b, fire);
        xor_gt_half_rp(&mut b, fire, sign, r_rev[n]);
        toggle_rp_ge3(&mut b, fire);
        negate_lrev_mod_rp(&mut b, sign, fire);
    }
    mark_stage("S3b_Wpos", &b.rows, &mut prev_len);

    // ---- STAGE 3c (`Detail A`): y = Z_exact -> Z_scaled = g * Z_exact ----
    stage3c_g_scale_y(&mut b, &l, &r_reg, &y, fire, &all_wires);
    mark_stage("S3c_DetailA", &b.rows, &mut prev_len);

    // ---- STAGE 4 (Walk #2: main loop adjoint, NO prelude, sign enters as w_flip!) ----
    {
        // B4-05 (domain-exact: Z_scaled < 2^255): on I12_627, y[255] is clean |0> during S4_Walk2!
        let use_i12_s4_y255_spare = !compact && !b.spare && b.opt627 && B4_05_I12_S4_Y255_SPARE
            && n == 127 && b_bits == 256 && cfg.op0_hmr == Some((112, 11869));
        let sp_w2 = if use_i12_s4_y255_spare { Some(y[b_bits - 1]) } else { None };
        let loan = if let Some(sp) = sp_w2 {
            disjoint_pool(&all_wires, &[&l, &r_reg, &[fire, sign, sp]])
        } else {
            disjoint_pool(&all_wires, &[&l, &r_reg, &[fire, sign]])
        };
        let wcfg = SignedRelayCfg {
            n, l: l.clone(), r: r_reg.clone(), loan, fire, sign,
            back: true, all_gcd: true, no_prelude: true,
            spare_wire: sp_w2,
        };
        relay_walk::emit(&wcfg, &mut b);
    }
    mark_stage("S4_Walk2", &b.rows, &mut prev_len);
    // Now l[0..n] = r, l[n] = 0, r_reg[0..n] = k_pos, r_reg[n] = 0, fire = 0, sign = w_flip ^ par(r', k'_pos)!

    // Split walk registers into owned mutable logical trackers for Stages 5–7!
    let r_w: Vec<u16> = l[0..n].to_vec();
    let mut k_w: Vec<u16> = r_reg[0..n].to_vec();
    let mut aux0: u16 = l[n];      // clean 0!
    let aux1: u16 = r_reg[n];      // clean 0!

    let toggle_2x_eq_r = |b: &mut Builder, reg: &[u16], tgt: u16| {
        let pool = disjoint_pool(&all_wires, &[&r_w, reg, &[tgt]]);
        for i in 0..n - 1 { b.cx(r_w[i + 1], reg[i]); }
        let mut z = Vec::with_capacity(n + 1);
        z.push(r_w[0]);
        z.extend_from_slice(reg);
        b.zero_test(&[], &z, tgt, &pool);
        for i in 0..n - 1 { b.cx(r_w[i + 1], reg[i]); }
    };
    let toggle_2x_gt_r_ctrl = |b: &mut Builder, en: Option<u16>, reg: &[u16], tgt: u16| {
        let en_v: Vec<u16> = en.into_iter().collect();
        let pool = disjoint_pool(&all_wires, &[&r_w, reg, &[tgt], &en_v]);
        if let Some(e) = en { b.ccx(e, reg[n - 1], tgt); } else { b.cx(reg[n - 1], tgt); }
        b.x(reg[n - 1]);
        let mut cc = Vec::with_capacity(2);
        if let Some(e) = en { cc.push(e); }
        cc.push(reg[n - 1]);
        b.ttk_gt(&cc, &reg[0..n - 1], &r_w[1..n], tgt, &pool);
        b.x(reg[n - 1]);
    };

    // ---- STAGE 5: Norm k, save (is_rp1, is_rp2), 3-step swap, q_0 + Z(q_0, m_s1), Hmr(g*u_pos), (Z_k, ov) ----
    // 5.1: Normalize k_pos -> k and uncompute sign_2 -> 0
    {
        let pool = disjoint_pool(&all_wires, &[&r_w, &k_w, &[fire, aux0, sign]]);
        b.x(fire);
        b.zero_test(&[], &k_w, fire, &pool);
        toggle_2x_eq_r(&mut b, &k_w, fire);
        b.ccx(fire, sign, aux0);
        for &q in &k_w { b.cx(aux0, q); }
        b.ttk_ctrl_add(&[aux0], &r_w, &k_w, None, &pool);
        b.inc_dirty(&[aux0], &k_w, None, &pool);
        b.ccx(fire, sign, aux0);
        toggle_2x_eq_r(&mut b, &k_w, fire);
        b.zero_test(&[], &k_w, fire, &pool);
        b.x(fire);
        toggle_2x_gt_r_ctrl(&mut b, None, &k_w, sign);
        b.zero_test(&[], &k_w, sign, &pool);
        // Now `sign === 0` CLEAN!
    }

    // 5.2: Save `sign = is_rp1 = [k == 0]` and `aux1 = is_rp2 = [2*k == r]`, then run 3-step swap on plain B-bit `y`!
    // (Since Z_scaled + k < 2^B ALWAYS for B >= 12 and n <= B - 3, plain B-bit `y` never overflows!)
    {
        let pool_k = disjoint_pool(&all_wires, &[&k_w, &[sign]]);
        b.zero_test(&[], &k_w, sign, &pool_k); // sign = is_rp1
        toggle_2x_eq_r(&mut b, &k_w, aux1);    // aux1 = is_rp2
        three_step_swap_mod_r(&mut b, &r_w, &k_w, &y, aux0, fire, &all_wires);
    }
    // Now k_w = g * u_mix, y = Z_half_k (Q_r*r if r'=1, q_h*r + k if r'>=2), sign = is_rp1, aux1 = is_rp2, aux0 = 0, fire = 0!

    // 5.3a: r' >= 3 -> extract q_0 into aux0, apply Z(aux0, m_s1), negate k_w <- r - k_w if q_0 -> g * u_pos!
    {
        b.x(sign); b.x(aux1);
        b.ccx(sign, aux1, fire); // fire = [r' >= 3]
        b.x(sign); b.x(aux1);
        toggle_2x_gt_r_ctrl(&mut b, Some(fire), &k_w, aux0); // aux0 = [r' >= 3] & q_0!
        // LINEAR PHASE REPAYMENT PART 1: (-1)^{m_s1 * (q_0 & [r' >= 3])}!
        b.z_cond(aux0, m_s1);
        // Flip k_w <- r - k_w if aux0 == 1 (already implies r' >= 3 and k_w != 0!)
        let pool_neg = disjoint_pool(&all_wires, &[&r_w, &k_w, &[aux0]]);
        for &q in &k_w { b.cx(aux0, q); }
        b.ttk_ctrl_add(&[aux0], &r_w, &k_w, None, &pool_neg);
        b.inc_dirty(&[aux0], &k_w, None, &pool_neg);
        b.x(sign); b.x(aux1);
        b.ccx(sign, aux1, fire); // fire === 0!
        b.x(sign); b.x(aux1);
    }

    // 5.3b: r' == 2 (aux1 == 1) -> aux0 ^= aux1 & [k_w != 0] (= q_0), and set k_w = r/2 (= g * u_pos) when q_0 == 0!
    {
        let pool_z = disjoint_pool(&all_wires, &[&k_w, &[aux0, aux1]]);
        b.cx(aux1, aux0);
        b.zero_test(&[aux1], &k_w, aux0, &pool_z); // aux0 now = [r' >= 2] & q_0!
        b.x(aux0);
        b.ccx(aux1, aux0, fire); // fire = [r' == 2 && q_0 == 0]
        b.x(aux0);
        for i in 0..n - 1 {
            b.ccx(fire, r_w[i + 1], k_w[i]);
        }
        b.x(aux0);
        b.ccx(aux1, aux0, fire); // fire === 0!
        b.x(aux0);
    }

    // 5.3c: Measure-and-reset k_w = g * u_pos -> m_gu[0..n], freeing k_w === 0^n CLEAN!
    for j in 0..n {
        b.hmr(k_w[j], m_gu[j]);
    }

    // 5.3d: P0a splits y = Z_half_k into (y = q_h [or Q_r if r'=1], k_w = k [0 if r'=1], fire = 0)!
    p0a_div_in_place(&mut b, &r_w, &mut y, &mut k_w, &mut fire, &all_wires);

    // 5.3e: Reconstruct Q_r = 2*q_h + q_0 in `y` when !is_rp1 (`!sign`), uncomputing aux0 = q_0 -> 0!
    {
        b.x(sign);
        let pool_y = disjoint_pool(&all_wires, &[&y, &[sign]]);
        b.rot_left(&[sign], &y, 1, &pool_y);
        b.ccx(sign, aux0, y[0]);
        b.ccx(sign, y[0], aux0); // aux0 === 0 CLEAN!
        b.x(sign);
    }

    // B4-06 (domain-exact: Z_k < 2^256): drop ov/m_ov on I12_627 (-1 Hmr, -4.25M CCX).
    let short_i12 = !compact && !b.spare && b.opt627 && B4_06_I12_SHORT_OV
        && n == 127 && b_bits == 256 && cfg.op0_hmr == Some((112, 11869));
    // B4-02 (domain-exact: r >= 4): I4_627 S6b borrows y[0] (fire, m_ov=64530) + y[1] (spare, bit 64531).
    let use_i4_s6b_y01 = compact && !b.spare && b.opt627 && B4_02_I4_S6B_Y01_SPARE;
    // B4-03 (domain-exact: r >= 2 + Z_k < 2^256): I12_627 S6b borrows y[0] (spare, bit 65029).
    let use_i12_s6b_y0 = short_i12 && B4_03_I12_S6B_Y0_SPARE;
    let m_s6b_sp: u16 = m_ov + 1; // 64531 (I4) or 65029 (I12), both Census-verified free bits < 65533!
    let mut s6b_sp_wire: Option<u16> = None;

    if compact {
        // Pre-S5.3f exact uncompute of sign (= old y[255]) and aux1 using live k_w = k
        // (gcd(p, r) = 1 => [k == 0] <=> [R_r == 0] and [2k == r] <=> [2R_r == r]).
        let pool_s = disjoint_pool(&all_wires, &[&k_w, &[sign]]);
        b.zero_test(&[], &k_w, sign, &pool_s);
        toggle_2x_eq_r(&mut b, &k_w, aux1);
        // Restore clean y[255] = |0> into y; pack 256-bit Z_k (ov dropped: P < 2^-127).
        y.push(sign);
        sign = fire; // clean cfg.clean[n+2] now serves as S6b/S7 `sign`!
        p0a_pack_in_place(&mut b, &r_w, &mut y, &mut k_w, &mut aux0, &all_wires);
        mark_stage("S5_Swap_Hmr_Zk", &b.rows, &mut prev_len);

        // ---- STAGE 6a (627Q): Compute R_r = (-P * Z_k) mod r ----
        let wrap_s6a = if b.opt627 && five_horner_on() && !b.spare && is_secp_c_naf(&cfg.prime) {
            Some(aux1)
        } else {
            None
        };
        horner_with_wrap(&mut b, None, &k_w, &y, &r_w, &cfg.prime, aux0, &all_wires, wrap_s6a);
        if use_i4_s6b_y01 {
            // B4-02 (domain-exact: r >= 4): borrow y[0] -> m_ov (64530) as fire AND y[1] -> m_s6b_sp (64531) as spare!
            fire = y[0];
            b.hmr(fire, m_ov);
            let sp = y[1];
            b.hmr(sp, m_s6b_sp);
            s6b_sp_wire = Some(sp);
        } else {
            // Borrow y[122] via Hmr(y[122] -> m_ov = bit0 + 1 + n = 64_530 for I4) as clean S6b `fire`.
            fire = y[122];
            b.hmr(fire, m_ov);
        }
    } else if short_i12 {
        // B4-06 (domain-exact: Z_k < 2^256): pack 256-bit Z_k directly, keeping `fire` clean |0>.
        p0a_pack_in_place(&mut b, &r_w, &mut y, &mut k_w, &mut aux0, &all_wires);
        mark_stage("S5_Swap_Hmr_Zk", &b.rows, &mut prev_len);

        // ---- STAGE 6a (I12_627 short_i12): Compute R_r = (-P * Z_k) mod r, uncompute sign & aux1 (-1 Hmr!) ----
        let wrap_s6a = if b.opt627 && five_horner_on() && !b.spare && is_secp_c_naf(&cfg.prime) {
            Some(fire)
        } else {
            None
        };
        horner_with_wrap(&mut b, None, &k_w, &y, &r_w, &cfg.prime, aux0, &all_wires, wrap_s6a);
        let pool_s = disjoint_pool(&all_wires, &[&k_w, &[sign]]);
        b.zero_test(&[], &k_w, sign, &pool_s);
        toggle_2x_eq_r(&mut b, &k_w, aux1);
        if use_i12_s6b_y0 {
            // B4-03 (domain-exact: r >= 2): borrow y[0] -> m_s6b_sp (65029) as clean S6b spare!
            let sp = y[0];
            b.hmr(sp, m_s6b_sp);
            s6b_sp_wire = Some(sp);
        }
    } else {
        // 5.3f: Pack (Q_r [B bits] + 0 [1 bit in fire], k_w = k) -> (Z_k [B bits], ov [1 bit in fire], k_w = 0^n, aux0 = 0)!
        {
            let mut y_ext = Vec::with_capacity(b_bits + 1);
            y_ext.extend_from_slice(&y);
            y_ext.push(fire);
            p0a_pack_in_place(&mut b, &r_w, &mut y_ext, &mut k_w, &mut aux0, &all_wires);
            y = y_ext[0..b_bits].to_vec();
            fire = y_ext[b_bits];
        }
        mark_stage("S5_Swap_Hmr_Zk", &b.rows, &mut prev_len);
        // Now y = Z_k, fire = ov, k_w = 0^n, aux0 = 0, sign = is_rp1, aux1 = is_rp2!

        // ---- STAGE 6a: Compute R_r = (-P * (Z_k + ov*2^B)) mod r, uncompute sign, aux1, and fire (ov)! ----
        {
            let mut y_ext = Vec::with_capacity(b_bits + 1);
            y_ext.extend_from_slice(&y);
            y_ext.push(fire);
            horner_neg_p_mod_m_clean_acc(&mut b, None, &k_w, &y_ext, &r_w, &cfg.prime, aux0, &all_wires);
            // Uncompute sign = [R_r == 0] and aux1 = [2*R_r == r]
            let pool_s = disjoint_pool(&all_wires, &[&k_w, &[sign]]);
            b.zero_test(&[], &k_w, sign, &pool_s);
            toggle_2x_eq_r(&mut b, &k_w, aux1);
            // Uncompute fire = ov cleanly via X-basis Hmr(fire -> m_ov); repaid at Stage 7a after ov recompute!
            b.hmr(fire, m_ov);
        }
    }
    mark_stage("S6a_Rr_OvUncomp", &b.rows, &mut prev_len);
    // Now r_w = r, k_w = R_r, y = Z_k (with borrowed bits=0 if any), aux0 = 0, aux1 = 0, fire = 0, sign = 0!

    // ---- STAGE 6b: Walk #3 + Z(sign_3, m_s1) + Detail B (Z^{m_gu}) + Walk #4 ----
    {
        let mut l3 = Vec::with_capacity(n + 1);
        l3.extend_from_slice(&r_w);
        l3.push(aux0);
        let mut r3 = Vec::with_capacity(n + 1);
        r3.extend_from_slice(&k_w);
        r3.push(aux1);
        let loan = if let Some(sp) = s6b_sp_wire {
            disjoint_pool(&all_wires, &[&l3, &r3, &[fire, sign, sp]])
        } else {
            disjoint_pool(&all_wires, &[&l3, &r3, &[fire, sign]])
        };
        let wcfg_fwd = SignedRelayCfg {
            n, l: l3.clone(), r: r3.clone(), loan: loan.clone(), fire, sign,
            back: false, all_gcd: true, no_prelude: false,
            spare_wire: s6b_sp_wire,
        };
        relay_walk::emit(&wcfg_fwd, &mut b);
        mark_stage("S6b_Walk3", &b.rows, &mut prev_len);

        // LINEAR PHASE REPAYMENT PART 2: (-1)^{m_s1 * sign_1}!
        b.z_cond(sign, m_s1);

        // DETAIL B: (-1)^{m_gu . (g * u_pos)}!
        stage6_detail_b_phase(&mut b, &l3, &r3, fire, &m_gu, &all_wires);
        mark_stage("S6b_DetailB", &b.rows, &mut prev_len);

        // Walk #4 (exact adjoint of Walk #3!)
        let wcfg_back = SignedRelayCfg {
            n, l: l3, r: r3, loan, fire, sign,
            back: true, all_gcd: true, no_prelude: false,
            spare_wire: s6b_sp_wire,
        };
        relay_walk::emit(&wcfg_back, &mut b);
        mark_stage("S6b_Walk4", &b.rows, &mut prev_len);
    }

    if compact && use_i4_s6b_y01 {
        // B4-02 (domain-exact: r >= 4): 4-way recovery of (y[0], y[1]) and repayment of m_ov (64530) + m_s6b_sp (64531)!
        assert_eq!(y[0], fire);
        let sp = s6b_sp_wire.unwrap();
        assert_eq!(y[1], sp);
        // Step 1: Even r immediate restore: 2|r => b0 = k_w[0]; 4|r => b1 = k_w[1].
        b.x(r_w[0]);
        b.ccx(r_w[0], k_w[0], y[0]);
        b.x(r_w[1]);
        b.ccx(r_w[0], r_w[1], aux0);
        b.ccx(aux0, k_w[1], y[1]);
        b.ccx(r_w[0], r_w[1], aux0);
        b.x(r_w[1]);
        b.x(r_w[0]);

        // Step 2: H^-1 (existing block_s6b horner_with_wrap):
        //   - 4|r      => (k_w, aux0, aux1) == (0, 0, 0)
        //   - r=2*m_od => (k_w, aux0, aux1) == (0, 0, 0) <=> b1 == 0
        //   - r odd    => k_w == 2^{-512} * P * (b0 + 2*b1) mod r, aux0 == 0, aux1 == 0!
        let loans = disjoint_pool(&all_wires, &[&[sign]]);
        let h = |b: &mut Builder| horner_with_wrap(b, None, &k_w, &y, &r_w,
            &cfg.prime, aux0, &loans, Some(aux1));
        b.reverse(h);

        // Step 3: Record b1 into `sign` ONLY when r = 2*m_odd (!r_w[0] && r_w[1]).
        {
            let mut test = k_w.clone();
            test.extend([aux0, aux1]);
            let pool_t = disjoint_pool(&loans, &[&test, &[r_w[0], r_w[1]]]);
            b.x(r_w[0]);
            b.ccx(r_w[0], r_w[1], sign);
            b.zero_test(&[r_w[0], r_w[1]], &test, sign, &pool_t);
            b.x(r_w[0]);
        }

        // Step 4: Odd r (en = r_w[0]): recover (b0, b1) directly into (y[0], y[1]) and clear k_w -> 0!
        // Iron-Law safe: aux0/aux1 may be nonzero when r = 2*m_odd (en == 0).
        {
            let en = r_w[0];
            let pool_y0 = disjoint_pool(&all_wires, &[&k_w, &[en, y[0]]]);
            let pool_y1 = disjoint_pool(&all_wires, &[&k_w, &[en, y[1]]]);
            b.cx(en, y[0]);
            b.cx(en, y[1]);
            // 4a: 256 doubles -> v = 2^{-256} * P * u (mod r); test u == 0
            for _ in 0..256 {
                double_mod_odd_iron(&mut b, en, &k_w, &r_w, aux0, &all_wires);
            }
            b.zero_test(&[en], &k_w, y[0], &pool_y0);
            b.zero_test(&[en], &k_w, y[1], &pool_y1);
            // 4b: v -= 1, 256 doubles + C -> w = (u - 1) * P (mod r); test u == 1
            b.reverse(|b| inc_mod_m_ctrl_slice(b, &[en], &k_w, &r_w, aux0, &all_wires));
            for j in (0..256usize).rev() {
                double_mod_odd_iron(&mut b, en, &k_w, &r_w, aux0, &all_wires);
                if matches!(j, 32 | 10 | 4 | 0) {
                    inc_mod_m_ctrl_slice(&mut b, &[en], &k_w, &r_w, aux0, &all_wires);
                } else if j == 6 {
                    b.reverse(|b| inc_mod_m_ctrl_slice(b, &[en], &k_w, &r_w, aux0, &all_wires));
                }
            }
            b.zero_test(&[en], &k_w, y[1], &pool_y1);
            // 4c: +C, 256 halves, -1 -> w2 = (u - 2) * 2^{-256} * P (mod r); test u == 2
            for j in 0..256usize {
                if matches!(j, 0 | 4 | 10 | 32) {
                    inc_mod_m_ctrl_slice(&mut b, &[en], &k_w, &r_w, aux0, &all_wires);
                } else if j == 6 {
                    b.reverse(|b| inc_mod_m_ctrl_slice(b, &[en], &k_w, &r_w, aux0, &all_wires));
                }
                b.reverse(|b| double_mod_odd_iron(b, en, &k_w, &r_w, aux0, &all_wires));
            }
            b.reverse(|b| inc_mod_m_ctrl_slice(b, &[en], &k_w, &r_w, aux0, &all_wires));
            b.zero_test(&[en], &k_w, y[0], &pool_y0);
            // Now (y[0], y[1]) == (b0, b1)!
            // 4d: Clear k_w from w2 = (u - 2) * (1 - 2^{-256} * C) to 0 (u - 2 = b0 - 2 * !b1).
            let add_um2 = |b: &mut Builder| {
                inc_mod_m_ctrl_slice(b, &[en, y[0]], &k_w, &r_w, aux0, &all_wires);
                b.x(y[1]);
                b.reverse(|b| inc_mod_m_ctrl_slice(b, &[en, y[1]], &k_w, &r_w, aux0, &all_wires));
                b.reverse(|b| inc_mod_m_ctrl_slice(b, &[en, y[1]], &k_w, &r_w, aux0, &all_wires));
                b.x(y[1]);
            };
            b.reverse(add_um2);
            for j in (0..256usize).rev() {
                double_mod_odd_iron(&mut b, en, &k_w, &r_w, aux0, &all_wires);
                if matches!(j, 32 | 10 | 4 | 0) {
                    add_um2(&mut b);
                } else if j == 6 {
                    b.reverse(add_um2);
                }
            }
        }

        // Step 5: H forward restores k_w = R_r (from 0 on odd/4|r, from H^-1(R_r) on r=2*m_odd)!
        h(&mut b);

        // Step 6: Finish r=2*m_odd move sign -> y[1] and repay BOTH phase bits!
        b.cx(sign, y[1]);
        b.x(r_w[0]);
        b.ccx(r_w[0], r_w[1], aux0);
        b.ccx(aux0, y[1], sign);
        b.ccx(r_w[0], r_w[1], aux0);
        b.x(r_w[0]);
        if !omit_s6b_phase_mutant {
            b.z_cond(y[0], m_ov);
        }
        if !omit_s6b_sp_phase_mutant {
            b.z_cond(y[1], m_s6b_sp);
        }
        mark_stage("S6b_restore_01", &b.rows, &mut prev_len);
        fire = aux1;
    } else if compact {
        // Recover y[122] per t122/I4.md (9bdd97b5): H^-1 -> 131-wire test (k_w + aux0 + aux1)
        // into excluded `sign` -> H -> move sign -> fire (= y[122]) -> repay Z(fire, m_ov).
        assert_eq!(y[122], fire);
        let loans = disjoint_pool(&all_wires, &[&[sign]]);
        let h = |b: &mut Builder| horner_with_wrap(b, None, &k_w, &y, &r_w,
            &cfg.prime, aux0, &loans, Some(aux1));
        b.reverse(h);
        let mut test = k_w.clone();
        test.extend([aux0, aux1]);
        assert_eq!(test.len(), n + 2);
        let pool = disjoint_pool(&loans, &[&test]);
        b.x(sign);
        b.zero_test(&[], &test, sign, &pool);
        h(&mut b);
        b.cx(sign, fire);
        b.cx(fire, sign);
        if !omit_s6b_phase_mutant {
            b.z_cond(fire, m_ov);
        }
        mark_stage("S6b_restore_122", &b.rows, &mut prev_len);
        fire = aux1;
    } else if use_i12_s6b_y0 {
        // B4-03 (domain-exact: r >= 2): recover y[0] and repay Z(y[0], m_s6b_sp = 65029)!
        let sp = s6b_sp_wire.unwrap();
        assert_eq!(y[0], sp);
        let loans = disjoint_pool(&all_wires, &[&[sign]]);
        let wrap_s6b = if b.opt627 && five_horner_on() && !b.spare && is_secp_c_naf(&cfg.prime) {
            Some(aux1)
        } else {
            None
        };
        let h = |b: &mut Builder| horner_with_wrap(b, None, &k_w, &y, &r_w,
            &cfg.prime, aux0, &loans, wrap_s6b);
        b.reverse(h);
        let mut test = k_w.clone();
        test.extend([aux0, aux1]);
        let pool = disjoint_pool(&loans, &[&test]);
        b.x(sign);
        b.zero_test(&[], &test, sign, &pool);
        h(&mut b);
        b.cx(sign, sp);
        b.cx(sp, sign);
        if !omit_s6b_sp_phase_mutant {
            b.z_cond(sp, m_s6b_sp);
        }
        mark_stage("S6b_restore_i12_y0", &b.rows, &mut prev_len);
    }

    // ---- STAGE 7: Recompute ov -> 3-step swap -> P2 long-div -> Restore physical lanes! ----
    {
        // Recompute fire = ov and repay (-1)^{m_ov * ov} phase from Stage 6a Hmr!
        if compact || short_i12 {
            if b.opt627 && B4_09_FUSED_CTZ_SWAP && n >= 2 {
                three_step_swap_s7a_fused(&mut b, &r_w, &k_w, &y, aux0, sign, &cfg.prime, &all_wires);
            } else {
                three_step_swap_mod_r(&mut b, &r_w, &k_w, &y, aux0, sign, &all_wires);
            }
        } else {
            toggle_ov_predicate(&mut b, &r_w, &k_w, &y, fire, aux0, aux1, sign, &cfg.prime, &all_wires);
            b.z_cond(fire, m_ov);
            // 3-step swap mod r on (B+1)-bit y_ext = [y, fire]: (R_r, Z_k + ov*2^B) -> (k, Y_orig [fire -> 0!])!
            let mut y_ext = Vec::with_capacity(b_bits + 1);
            y_ext.extend_from_slice(&y);
            y_ext.push(fire);
            three_step_swap_mod_r(&mut b, &r_w, &k_w, &y_ext, aux0, sign, &all_wires);
        }
        mark_stage("S7a_OvRecomp_Swap", &b.rows, &mut prev_len);

        // P2 exact long division: (r, Y_orig, k, fire=0, sign=0) -> (r, L = Y*r^-1 mod P, 0^n, 0, 0)!
        p2_long_div_exact(&mut b, &r_w, &mut y, &mut k_w, &mut fire, sign, &cfg.prime, &all_wires);
        mark_stage("S7b_P2_LongDiv", &b.rows, &mut prev_len);

        // Restore EVERY logical lane back onto its exact physical `cfg` lane (0 T after Swp)!
        let mut cur_phys = Vec::with_capacity(b_bits + 2 * n + 4);
        cur_phys.extend_from_slice(&r_w);
        cur_phys.extend_from_slice(&y);
        cur_phys.extend_from_slice(&k_w);
        cur_phys.push(aux0);
        if !compact { cur_phys.push(aux1); }
        cur_phys.push(fire);
        cur_phys.push(sign);

        let mut tgt_phys = Vec::with_capacity(b_bits + 2 * n + 4);
        tgt_phys.extend_from_slice(&cfg.r);
        tgt_phys.extend_from_slice(&cfg.y);
        tgt_phys.extend_from_slice(&cfg.clean);

        emit_perm_swaps(&mut b, &cur_phys, &tgt_phys);
        mark_stage("S7c_PermRestore", &b.rows, &mut prev_len);
    }

    (b, sc)
}

// =========================================================================
// 7. PRODUCTION ENTRY POINTS (`ITEM 4` <= 628 Q, `ITEM 12` <= 627 Q)
// =========================================================================

/// Clean-room `Q = 626` `Sym-(128, 128)` DIV core (`n = 128`, `B = 256`, `495 Q` live + `131 Q` clean = `626 Q` exact!).
/// `r`: 128 qubits, `y`: 256 qubits, `clean`: 131 clean `|0>` qubits, `pass`: 111 dirty passengers (`v_lo[110]` + `sigma[1]`).
/// Uses `130` private classical bits (`bit0..bit0+130`; `max_q <= 625`).
pub fn emit_div_626(r: &[u16], y: &[u16], clean: &[u16], pass: &[u16], bit0: u16) -> (Builder, StageCounts) {
    assert_eq!(r.len(), 128);
    assert_eq!(y.len(), 256);
    assert_eq!(clean.len(), 131);
    assert_eq!(pass.len(), 111);
    let cfg = DivCoreCfg {
        n: 128,
        prime: PrimeSpec::secp256k1(),
        r: r.to_vec(),
        y: y.to_vec(),
        clean: clean.to_vec(),
        pass: pass.to_vec(),
        bit0,
        op0_hmr: None,
    };
    emit_div_core(&cfg)
}

// Remove the first arithmetic bit at a variable boundary. On the
// selected branch only the low field rotates. All other inputs see
// the route immediately undone.
fn split_out_624(b:&mut Builder, x:&[u16], sh:&[u16], max:usize,
                 en:u16, hi:u16, out:u16, flag:u16, pool:&[u16]) {
    // Gather a nonzero address on out. Exclude index zero by
    // sending its lookup through a dummy (the output bit).
    let gather = |b:&mut Builder| {
        for j in (0..sh.len()).rev() {
            let step = 1usize<<j;
            for i in (0..step).take_while(|&i| i+step<=max) {
                b.cswap(sh[j],if i==0 {out} else {x[i]},x[i+step]);
            }
        }
    };
    // For sh=0 no exchange is needed. Use a clean-on-enable flag
    // supplied by the caller instead of relying on the value in out.
    gather(b);
    b.cswap(en,x[0],out);
    b.zero_test(&[en],sh,flag,pool);
    b.cx(x[0],out);
    b.mcx_dirty(&[en,flag,out],x[0],pool);
    b.cx(x[0],out);
    b.zero_test(&[en],sh,flag,pool);
    b.reverse(gather);
    for &q in x.iter().rev() { b.cswap(en,hi,q); }
    b.cswap(en,hi,out);
}

fn unsplit_624(b:&mut Builder, x:&[u16], sh:&[u16], max:usize,
               en:u16, flag:u16, count:usize, pool:&[u16]) {
    for i in 2..=max {
        if count%i==0 {continue;}
        b.eq_const(&[en],sh,i,flag,pool);
        b.rot_left(&[en,flag],&x[..i],count%i,pool);
        b.eq_const(&[en],sh,i,flag,pool);
    }
}


/// Dynamic `K >= 11` on `254`-bit `y` (`Q = 624`): packs `Z_exact = q_h * r' + u_mix` (`< 2^255`)
/// into `y[0..254]` + `l_rev[0]` (`Z_exact[254]`), clearing `l_rev[1..k_fin] -> 0`!
/// When `k_fin >= 11`: `r' >= 1024 => q_h < 2^245`, so `y[245..254]` (`9` bits) are ALL `|0>` when `en == 1`!
fn pack_z_exact_dyn_ge11_254(
    b: &mut Builder,
    en: u16,
    r_rev: &[u16], // len 129 (r_rev[128] == en!)
    l_rev: &[u16], // len 129 ([u_mix | rev(g)])
    y: &[u16],     // len 254 (q_h in y[0..245], 0 in y[245..254] when en == 1)
    all_wires: &[u16],
) {
    let n = r_rev.len() - 1;
    let b_bits = y.len();
    assert_eq!(n, 128);
    assert_eq!(b_bits, 254);
    let k_lo = 11usize;
    let max_sh = n - k_lo; // 117
    let _sh_bits = 7usize;  // 2^7 = 128 > 117
    let k_lo_step = 245usize; // 256 - 11 = 245
    let scratch_c = y[245];
    let top_clean = y[246];
    let sh_reg = &y[247..254]; // 7 bits, all clean 0 when en == 1!

    let toggle_sh_reg = |b: &mut Builder| {
        let word: Vec<_> = r_rev[k_lo-1..n].iter().rev().copied().collect();
        address_624(b, all_wires, en, top_clean, sh_reg, true, &word, |i| i);
    };
    toggle_sh_reg(b);

    let r_rot = &r_rev[0..n];
    let l_rot = &l_rev[0..n];
    {
        let pool_r = disjoint_pool(all_wires, &[r_rot, sh_reg, &[en]]);
        b.barrel_rot_left(&[en], r_rot, sh_reg, &pool_r);
        let pool_l = disjoint_pool(all_wires, &[l_rot, sh_reg, &[en]]);
        b.barrel_rot_left(&[en], l_rot, sh_reg, &pool_l);
    }

    for j in 0..k_lo_step {
        let yj = y[j];
        let pool = disjoint_pool(all_wires, &[r_rot, l_rot, &[en, top_clean, yj]]);
        b.ttk_ctrl_add(&[en, yj], r_rot, l_rot, Some(top_clean), &pool);
        b.cx(en, yj);
        b.ccx(en, top_clean, yj);
        b.ttk_lt(&[en], l_rot, r_rot, yj, &pool);
        let loans = disjoint_pool(all_wires,&[l_rot,sh_reg,&[en,top_clean,yj,scratch_c]]);
        split_out_624(b,l_rot,sh_reg,max_sh,en,top_clean,yj,scratch_c,&loans);
    }
    let loans = disjoint_pool(all_wires,&[l_rot,sh_reg,&[en,scratch_c]]);
    unsplit_624(b,l_rot,sh_reg,max_sh,en,scratch_c,k_lo_step,&loans);

    {
        let pool_r = disjoint_pool(all_wires, &[r_rot, sh_reg, &[en]]);
        b.barrel_rot_right(&[en], r_rot, sh_reg, &pool_r);
        let pool_l = disjoint_pool(all_wires, &[l_rot, sh_reg, &[en]]);
        b.barrel_rot_right(&[en], l_rot, sh_reg, &pool_l);
    }
    toggle_sh_reg(b);
    // Remaining 10 bits Z_exact[245..255] sit in l_rev[0..10]: move [0..9] -> y[245..254], [9] -> l_rev[0]!
    for i in 0..9 {
        b.cswap(en, l_rev[i], y[k_lo_step + i]);
    }
    b.ccx(en, l_rev[9], l_rev[0]);
    b.ccx(en, l_rev[0], l_rev[9]);
}

/// Exact `k_fin == 127` (`!r_rev[127] && r_rev[126]`) Horner for `Q = 624` (`y` = `Z_exact[0..254]`,
/// `Z_exact[254] === [!l_rev[127] && !l_rev[128]]`) using globally clean `fire = r_rev[128]`.
#[allow(dead_code)]
fn horner_k127_624(
    b: &mut Builder,
    r_rev: &[u16], // len 129 (r_rev[128] == 0 globally clean!)
    l_rev: &[u16], // len 129 ([0^127 | g_enc[1..=0]])
    y: &[u16],     // len 254 (Z_exact[0..254])
    prime: &PrimeSpec,
    all_wires: &[u16],
) {
    let m_len = 127usize;
    assert_eq!(r_rev.len(), 129);
    assert_eq!(l_rev.len(), 129);
    assert_eq!(y.len(), 254);
    let fire = r_rev[128];
    let acc = &l_rev[..m_len];
    let m_reg = &r_rev[..m_len];
    b.x(r_rev[127]);
    let ctrls = [r_rev[127], r_rev[126]]; // active iff k_fin == 127!

    // Step 1: Alternating A_fwd / A_inv NAF Horner on virtual 255-bit X = [y[0..254], !l_rev[127] & !l_rev[128]]!
    let negate_acc = |b: &mut Builder| {
        let pool_n = disjoint_pool(all_wires, &[acc, m_reg, &[fire, r_rev[127]]]);
        b.mcx_dirty(&ctrls, fire, &pool_n);
        b.zero_test(&ctrls, acc, fire, &pool_n);
        for &q in acc { b.cx(fire, q); }
        b.ttk_ctrl_add(&[fire], m_reg, acc, None, &pool_n);
        b.inc_dirty(&[fire], acc, None, &pool_n);
        b.zero_test(&ctrls, acc, fire, &pool_n);
        b.mcx_dirty(&ctrls, fire, &pool_n);
    };
    let mut terms: Vec<(usize, i8)> = Vec::with_capacity(prime.c_naf.len() + 1);
    terms.push((prime.b_bits, 1));
    for &(sh, is_neg) in &prime.c_naf {
        terms.push((sh, if is_neg { 1 } else { -1 }));
    }
    terms.sort_by(|a, b| b.0.cmp(&a.0));
    let step_bit254 = |b: &mut Builder, is_inv: bool| {
        let fwd_254 = |b: &mut Builder| {
            double_mod_even_m_fused(b, &ctrls, acc, m_reg, None, fire, all_wires);
            b.xs(&[l_rev[127], l_rev[128]]);
            add_2t_mod_even_m(b, &[r_rev[127], r_rev[126], l_rev[127], l_rev[128]], acc, m_reg, fire, all_wires);
            b.xs(&[l_rev[127], l_rev[128]]);
        };
        if is_inv { b.reverse(fwd_254); } else { fwd_254(b); }
    };
    let run_a = |b: &mut Builder, fwd: bool| {
        if fwd {
            step_bit254(b, false);
            for j in (0..254usize).rev() {
                double_mod_even_m_fused(b, &ctrls, acc, m_reg, Some(y[j]), fire, all_wires);
            }
        } else {
            for j in 0..254usize {
                b.reverse(|b| double_mod_even_m_fused(b, &ctrls, acc, m_reg, Some(y[j]), fire, all_wires));
            }
            step_bit254(b, true);
        }
    };
    let mut want_fwd = (terms.len() % 2) == 1;
    let s0 = terms[0].1;
    run_a(b, want_fwd);
    let mut cur_sign: i8 = if want_fwd { s0 } else { -s0 };
    let mut prev_e = terms[0].0;
    want_fwd = !want_fwd;
    for &(e, s) in &terms[1..] {
        for _ in 0..(prev_e - e) {
            double_mod_even_m_fused(b, &ctrls, acc, m_reg, None, fire, all_wires);
        }
        let need_sign: i8 = if want_fwd { s } else { -s };
        if cur_sign != need_sign {
            negate_acc(b);
            cur_sign = -cur_sign;
        }
        run_a(b, want_fwd);
        prev_e = e;
        want_fwd = !want_fwd;
    }
    if cur_sign != -1 {
        negate_acc(b);
    }

    // Step 2: W_lo = (C * Z_exact) mod 2^{126} in-place on y[0..126]
    let w_lo = m_len - 1; // 126
    let x_lo = &y[..w_lo];
    let pool_x = disjoint_pool(all_wires, &[x_lo]);
    mul_c_inplace_mod2m(b, x_lo, &prime.c_naf, &pool_x);

    // Step 3: Divide out 2^t & subtract W_lo
    {
        let acc_hi = &acc[1..m_len];
        let m_hi = &m_reg[1..m_len];
        for j in 0..w_lo {
            let pool_z = disjoint_pool(all_wires, &[&m_reg[0..=j], &[acc[0], r_rev[127], r_rev[126]]]);
            b.zero_test(&ctrls, &m_reg[0..=j], acc[0], &pool_z);
            b.x(m_reg[0]);
            let ctl4 = [r_rev[127], r_rev[126], m_reg[0], acc[0]];
            b.reverse(|b| double_mod_even_m_fused(b, &ctl4, acc_hi, m_hi, Some(x_lo[j]), fire, all_wires));
            b.x(m_reg[0]);
            b.zero_test(&ctrls, &m_reg[0..=j], acc[0], &pool_z);
        }
    }

    // Step 4: Copy W_lo = x_lo[0..t] into acc[0..t] (m_reg[126] is in ctrls -> decrement only m_lo!)
    {
        let m_lo = &m_reg[..m_len - 1];
        let pool_cp = disjoint_pool(all_wires, &[acc, m_reg, x_lo, &[r_rev[127]]]);
        let copy_mask = |b: &mut Builder| {
            for i in 0..m_len - 2 {
                b.mcx_dirty(&[r_rev[127], r_rev[126], m_lo[i + 1], x_lo[i]], acc[i], &pool_cp);
            }
        };
        copy_mask(b);
        b.dec_dirty(&[], m_lo, None, &pool_cp);
        copy_mask(b);
        b.inc_dirty(&[], m_lo, None, &pool_cp);
        b.zero_test(&[r_rev[127], r_rev[126], x_lo[m_len - 2]], m_lo, acc[m_len - 2], &pool_cp);
    }

    // Step 5: Restore x_lo & r_rev[127]
    b.reverse(|b| mul_c_inplace_mod2m(b, x_lo, &prime.c_naf, &pool_x));
    b.x(r_rev[127]);
}

/// Q = 624 (`C = 129`) Stage 3b Horner `W_raw = (-P * Z_exact) mod r'` preserving `rev(g_enc)`
/// on `254`-bit `y = Z_exact[0..254]` + `g_enc == 0 <=> Z_exact[254] == 1`!
fn stage3b_horner_w_preserving_g_624(
    b: &mut Builder,
    r_rev: &[u16], // len 129 (r_rev[128] == 0!)
    l_rev: &[u16], // len 129 ([0^{k_fin} | rev(g_enc)])
    y: &[u16],     // len 254 (Z_exact[0..254])
    prime: &PrimeSpec,
    all_wires: &[u16],
) {
    let n = r_rev.len() - 1;
    assert!(n == 128 && y.len() == 254 && is_secp_c_naf(prime));
    let en_clean = r_rev[n];

    // Case 1: r' == 3 (`g >= 3` since `r >= 8`, so `Z_exact[254] === 0` always!)
    {
        let pool_e = disjoint_pool(all_wires, &[&r_rev[0..n], &[en_clean]]);
        b.zero_test(&[r_rev[0], r_rev[1]], &r_rev[2..n], en_clean, &pool_e);
        let a0 = l_rev[0];
        let a1 = l_rev[1];
        let inc_mod3 = |b: &mut Builder, yj: u16| {
            let pool = disjoint_pool(all_wires, &[&[en_clean, yj, a0, a1]]);
            b.cx(a0, a1);
            b.mcx_dirty(&[en_clean, yj, a1], a0, &pool);
            b.cx(a0, a1);
            b.x(a1);
            b.mcx_dirty(&[en_clean, yj, a1], a0, &pool);
            b.x(a1);
        };
        for (j, &yj) in y.iter().enumerate() {
            if j & 1 == 1 { inc_mod3(b, yj); } else { b.reverse(|b| inc_mod3(b, yj)); }
        }
        b.zero_test(&[r_rev[0], r_rev[1]], &r_rev[2..n], en_clean, &pool_e);
    }

    // Case 2: merged 3..116. The shift address takes seven wires.
    horner_neg_p_preserving_g_rotated_impl(b, 3, 116, r_rev, l_rev, y, prime, r_rev[119], all_wires, true, Some(r_rev[120]));

    // Case 4: 117..=127. Fire is zero on the band. Z[254] is virtual.
    horner_neg_p_preserving_g_dyn_opt627_impl(b, 117, 127, r_rev, l_rev, y, prime, r_rev[127], all_wires, true, None);

    // Case 5: k_fin == 128 (`r_rev[127] == 1` => `g == 1` ALWAYS => `!l_rev[128] === Z_exact[254]`!)
    {
        let mut y_255 = Vec::with_capacity(255);
        y_255.extend_from_slice(y);
        y_255.push(l_rev[n]);
        b.x(l_rev[n]);
        horner_with_wrap_impl(
            b,
            Some(r_rev[n - 1]),
            &l_rev[..n],
            &y_255,
            &r_rev[..n],
            prime,
            en_clean,
            all_wires,
            None,
            false,
            true,
            false,
        );
        b.x(l_rev[n]);
    }
}

/// Q = 624 (`C = 129`, `0` external clean `fire`) Stage 3c Case 2 (`22 <= bl(g) <= m_fin <= 128`):
/// uses `en = r_reg[0]` (globally clean `0`), `r_rot = [y[234], r_reg[1..128]]`, and `y[235..255]` (`20` clean zeros)!
fn stage3c_g_scale_y_dyn_ge22_624(
    b: &mut Builder,
    l: &[u16],     // len 128 ([g (0..m_fin) | rev(W_pos) (m_fin..128)])
    r_reg: &[u16], // len 129 ([0^{m_fin} | rev(r')], r_reg[0] === 0!)
    y: &[u16],     // len 255 (y[234..255] === 0^{21} when bl(g) >= 22!)
    all_wires: &[u16],
) {
    let n = l.len();
    assert_eq!(n, 128);
    assert_eq!(r_reg.len(), 129);
    let b_bits = y.len();
    assert_eq!(b_bits, 255);
    const K_SPLIT: usize = 22;
    const TOP_ZERO: usize = K_SPLIT - 1; // 21 clean zeros y[234..255] when en == 1!

    let max_sh = n - K_SPLIT; // 106
    let _sh_bits = 7usize;     // 2^7 = 128 > 106
    let n_steps = b_bits - TOP_ZERO; // 234
    let mut r_rot: Vec<u16> = Vec::with_capacity(n);
    r_rot.push(y[234]);
    r_rot.extend_from_slice(&r_reg[1..n]);
    let c_out = y[239];
    let aux_s = y[240];
    let tree_anc = &y[241..248]; // 7 bits
    let sh_reg = &y[248..255];   // 7 bits
    let en = r_reg[0];           // globally clean 0!

    let toggle_en = |b: &mut Builder| {
        let p0 = disjoint_pool(all_wires, &[&r_reg[1..K_SPLIT], &[en]]);
        b.zero_test(&[], &r_reg[1..K_SPLIT], en, &p0);
        joint_match_624(b, all_wires, r_reg, l, K_SPLIT, K_SPLIT-1, &[], &[], en);
    };
    toggle_en(b);

    let toggle_sh_reg = |b: &mut Builder| {
        address_624(b, all_wires, en, aux_s, sh_reg, true, &r_reg[TOP_ZERO..n],
            |i| if i == 0 { 0 } else { n-TOP_ZERO-i });
    };
    toggle_sh_reg(b);

    // Two guard columns stop both carry chains. In low-to-high
    // order (a,x) = (0,0),(0,1). They kill add and compare
    // respectively, regardless of data below the boundary.
    let a = [&y[235..237],l].concat();
    let x = [&y[237..239],&r_rot].concat();
    b.cx(en,x[1]);
    {
        let pool_l = disjoint_pool(all_wires, &[&a, sh_reg, &[en]]);
        b.barrel_rot_left(&[en], &a, sh_reg, &pool_l);
        let pool_r = disjoint_pool(all_wires, &[&x, sh_reg, &[en]]);
        b.barrel_rot_left(&[en], &x, sh_reg, &pool_r);
    }

    for j in 0..n_steps {
        let yj = y[j];
        let loans = disjoint_pool(all_wires,&[&a,&x,tree_anc,sh_reg,&[en,yj,c_out,aux_s]]);
        let k = a.len()-1;
        for i in 1..=k { b.cx(a[i],x[i]); }
        b.mcx_dirty(&[en,yj,a[k]],c_out,&loans);
        for i in (1..k).rev() { b.cx(a[i],a[i+1]); }
        for i in 0..k { b.ccx(x[i],a[i],a[i+1]); }
        b.mcx_dirty(&[en,yj,x[k],a[k]],c_out,&loans);
        // The old auxiliary is zero when enabled and constant
        // otherwise. Echo it on the complement of each carry,
        // preserving x[i]*a[i] through the reverse majority chain.
        for i in 2..=k {
            b.ccx(aux_s,a[i],x[i]);
            b.cx(aux_s,x[i]);
        }
        b.ccx(en,yj,aux_s);
        sel_prefix_taps_624(b,yj,sh_reg,tree_anc,aux_s,128,&mut |b,j| {
            let i=j+2;
            if i<k {b.ccx(x[i],a[i],a[i+1]);}
            b.ccx(aux_s,a[i],x[i]);
        },en,false);
        for i in 2..=k {b.cx(aux_s,x[i]);}
        for i in (0..2).rev() { b.ccx(x[i],a[i],a[i+1]); }
        for i in 1..k { b.cx(a[i],a[i+1]); }
        for i in 1..=k { b.cx(a[i],x[i]); }
        b.cx(en, yj);
        b.ccx(en, c_out, yj);
        b.ttk_lt(&[en],&x,&a,yj,&loans);
        for i in (max_sh + 1..n).rev() {
            b.cswap(en, c_out, x[i+2]);
        }
        b.cx(en, aux_s);
        let mut leaf_sw = |b: &mut Builder, i: usize| {
            b.cswap(aux_s, c_out, x[i+2]);
        };
        sel_prefix_cond_clean_rev(b, en, sh_reg, tree_anc, aux_s, max_sh + 1, &mut leaf_sw);
        b.cswap(en, c_out, yj);
    }

    // Every disabled iteration with a set auxiliary rotates the
    // same low cycle once. No other idle operation changes it.
    // The auxiliary is clear on the enabled path at this boundary.
    let mut cycle=x[2..=max_sh+2].to_vec();
    cycle.push(c_out);
    b.rot_left(&[aux_s],&cycle,n_steps,&[]);

    {
        let pool_l = disjoint_pool(all_wires, &[&a, sh_reg, &[en]]);
        b.barrel_rot_right(&[en], &a, sh_reg, &pool_l);
        let pool_r = disjoint_pool(all_wires, &[&x, sh_reg, &[en]]);
        b.barrel_rot_right(&[en], &x, sh_reg, &pool_r);
    }

    b.cx(en,x[1]);
    toggle_sh_reg(b);
    // r_rot[0] = y[234] ALREADY holds (g * Z_exact)[234]! Move r_rot[1..21] = r_reg[1..21] -> y[235..255]!
    for i in 1..TOP_ZERO {
        b.cswap(en, r_reg[i], y[n_steps + i]);
    }
    toggle_en(b);
}

/// Q = 624 (`C = 129`, `0` external clean `fire`) Stage 3c (`Detail A`): `y <- g * y` using `en = r_reg[0] === 0`!
fn stage3c_g_scale_y_624(
    b: &mut Builder,
    l: &[u16],     // len 128 ([g (0..m_fin) | rev(W_pos) (m_fin..128)])
    r_reg: &[u16], // len 129 ([0^{m_fin} | rev(r')], r_reg[0] === 0!)
    y: &[u16],     // len 255 (Z_exact -> g * Z_exact)
    all_wires: &[u16],
) {
    let n = l.len();
    assert_eq!(n, 128);
    assert_eq!(r_reg.len(), 129);
    assert_eq!(y.len(), 255);
    let en = r_reg[0];
    const K_HI_SMALL: usize = 21;

    // 1a. Exact g == 2 (bl(g) == 2, l[0] == 0, l[1] == 1, l[2..m_fin] == 0): y <- 2 * y via rot_left(1)!
    {
        let toggle_g2 = |b: &mut Builder| {
            joint_match_624(b, all_wires, r_reg, l, 2, 2, &[l[1]], &[l[0]], en);
        };
        toggle_g2(b);
        let pool_y = disjoint_pool(all_wires, &[y, &[en]]);
        b.rot_left(&[en], y, 1, &pool_y);
        toggle_g2(b);
    }

    // 1b. Exact g == 3 (bl(g) == 2, l[0] == 1, l[1] == 1, l[2..m_fin] == 0): 3-qubit carry permutation (0 c_out)!
    {
        let toggle_g3 = |b: &mut Builder| {
            joint_match_624(b, all_wires, r_reg, l, 2, 2, &l[..2], &[], en);
        };
        toggle_g3(b);
        let c0 = r_reg[1]; // clean 0 when m_fin >= 2!
        let c1 = y[254];   // clean 0 when g == 3!
        for j in 0..254usize {
            let yj = y[j];
            let pool = disjoint_pool(all_wires, &[&[en, c0, c1, yj]]);
            b.ccx(en, c0, yj);
            b.x(yj);
            b.cx(c0, c1);
            b.mcx_dirty(&[en, yj, c1], c0, &pool);
            b.cx(c0, c1);
            b.x(yj);
            b.x(c1);
            b.mcx_dirty(&[en, yj, c1], c0, &pool);
            b.x(c1);
        }
        b.cswap(en, c0, c1);
        toggle_g3(b);
    }

    // 2a. Sub-shell 1A: `m_fin >= 22` AND `3 <= bl(g) <= 21` (`carry = r_reg[1..22]`, `c_out = y[254]`)
    {
        let toggle_a = |b: &mut Builder| {
            for from in [K_HI_SMALL,2] {
                joint_match_624(b, all_wires, r_reg, l, K_HI_SMALL+1, from, &[], &[], en);
            }
        };
        toggle_a(b);
        t11k_mul_y_by_g_ctrl(b, en, &l[0..K_HI_SMALL], &r_reg[1..=K_HI_SMALL], y[254], y, 3, all_wires);
        toggle_a(b);
    }

    // 2b. Sub-shell 1B: `m_fin == mv in 3..=21` AND `3 <= bl(g) <= mv` (`carry = [r_reg[1..mv], y[253]]`, `c_out = y[254]`)
    for mv in 3..=K_HI_SMALL {
        let toggle_b = |b: &mut Builder| {
            let p1 = disjoint_pool(all_wires, &[&r_reg[1..=mv], &[en]]);
            b.zero_test(&[r_reg[mv]], &r_reg[1..mv], en, &p1);
            let mut z2 = Vec::with_capacity((mv - 1) + (mv - 2));
            z2.extend_from_slice(&r_reg[1..mv]);
            z2.extend_from_slice(&l[2..mv]);
            let p2 = disjoint_pool(all_wires, &[&z2, &[r_reg[mv], en]]);
            b.zero_test(&[r_reg[mv]], &z2, en, &p2);
        };
        let mut carry = Vec::with_capacity(mv);
        carry.extend_from_slice(&r_reg[1..mv]);
        carry.push(y[253]);
        toggle_b(b);
        t11k_mul_y_by_g_ctrl(b, en, &l[0..mv], &carry, y[254], y, 3, all_wires);
        toggle_b(b);
    }

    // 3. Case 2 (`22 <= bl(g) <= m_fin <= 128`): dynamic-sh pass using `en = r_reg[0]` + `y[234..255]`!
    stage3c_g_scale_y_dyn_ge22_624(b, l, r_reg, y, all_wires);
}

/// Q = 624 (`1` clean wire `fire = aux0` ONLY, ZERO `aux1`) Stage 7a fused 3-step swap:
/// merges 256 uncontrolled halves + `w_lo = 127` doubles gated on `[r[0..=j] == 0]` using `reg[0] === 0` when `!r[0]`!
fn three_step_swap_s7a_fused_624(
    b: &mut Builder,
    r: &[u16],     // len n (128)
    reg: &[u16],   // len n (R_r -> k)
    y_ext: &[u16], // len B (256: Z_k -> Y_orig)
    fire: u16,     // single clean 0 -> 0
    all_wires: &[u16],
) {
    let n = r.len();
    let ylen = y_ext.len();
    let w_lo = n - 1;
    assert!(ylen >= w_lo && n >= 3);
    let pool_ry = disjoint_pool(all_wires, &[reg, y_ext, &[fire]]);
    let xor_lo = |b: &mut Builder, src: &[u16], dst: &[u16]| {
        let pool_cp = disjoint_pool(all_wires, &[r, src, dst]);
        let pass = |b: &mut Builder| {
            for i in 0..w_lo {
                b.ccx(r[i + 1], src[i], dst[i]);
            }
        };
        pass(b);
        b.dec_dirty(&[], r, None, &pool_cp);
        pass(b);
        b.inc_dirty(&[], r, None, &pool_cp);
    };

    // 1. Zero `reg[0..t]` using `R_r mod 2^t === (C * Z_k) mod 2^t` -> `reg = 2^t * R_hi` (`reg[0..t] === 0^t`).
    let y_lo = &y_ext[..w_lo];
    let pool_y = disjoint_pool(all_wires, &[y_lo]);
    mul_c_inplace_mod2m(b, y_lo, &prime_secp_c_naf(), &pool_y);
    xor_lo(b, y_lo, reg);
    b.reverse(|b| mul_c_inplace_mod2m(b, y_lo, &prime_secp_c_naf(), &pool_y));

    // 2. `y_ext += reg`, negate `reg` mod `r` (`reg = 2^t * ((-R_hi) mod r_odd)`).
    b.ttk_asym_add_sub(reg, y_ext, 0, false, fire, None, &pool_ry);
    {
        let pool = disjoint_pool(all_wires, &[r, reg, &[fire]]);
        b.x(fire);
        b.zero_test(&[], reg, fire, &pool);
        for &q in reg { b.cx(fire, q); }
        b.ttk_ctrl_add(&[fire], r, reg, None, &pool);
        b.inc_dirty(&[fire], reg, None, &pool);
        b.zero_test(&[], reg, fire, &pool);
        b.x(fire);
    }

    // 3. Single-clean-wire fused pass:
    //    (a) 256 UNCONTROLLED halves -> `2^{-256} * reg`
    //    (b) `j = 0..w_lo` doubles on `[r[0..=j] == 0]` (`t` times!) -> `2^{-(256 - t)} * reg`!
    //        When `r[0] == 0`, `reg[0] === 0` and `(reg[1..n], r[1..n])` never touches `(reg[0], r[0])`!
    //    (c) 256 UNCONTROLLED doubles injecting `y_ext[j]`
    //    (d) `j = 0..w_lo` halves on `[r[0..=j] == 0]` injecting `y_ext[j]` (exact same `(reg[0], r[0])` trick!)
    let stream = |b: &mut Builder, inverse| {
        short_naf_624(b,reg,y_ext,r,&PrimeSpec::secp256k1(),fire,all_wires,
                      |_| unreachable!(), Some(inverse),false);
    };
    let adjust = |b: &mut Builder, inverse| {
        // The low reg bit is clear on the even arm. Once a
        // prefix has vanished it can hold the next block of ANDs.
        let step=|b:&mut Builder,j:usize,c:&[u16]| {
            let k=(j+1).min(n-8);
            let digit=|b:&mut Builder|double_mod_even_m_fused(
                b,c,&reg[k..],&r[k..],if inverse {Some(y_ext[j])}else{None},
                fire,all_wires);
            if inverse {b.reverse(digit);} else {digit(b);}
        };
        b.x(r[0]);
        b.cx(r[0],reg[0]);
        for j in 0..8 {
            if j>0 {b.prefix_zero_624(&[r[0],r[j]],&r[1..j],reg[0],fire);}
            step(b,j,&[r[0],reg[0]]);
        }
        let mut start=8;
        while start<n-8 {
            let end=(2*start).min(n-8);
            let node=|i:usize|if i==start {r[start]}else{r[i-start]};
            let build=|b:&mut Builder,i:usize|b.ccx(node(i-1),r[i],node(i));
            for i in start..end {
                b.x(r[i]);
                if i>start {build(b,i);}
                step(b,i,&[r[0],reg[0],node(i)]);
            }
            for i in (start+1..end).rev(){build(b,i);}
            b.xs(&r[start..end]);
            for i in [start,end] {b.prefix_zero_624(&[r[0]],&r[1..i],reg[0],fire);}
            start=end;
        }
        // The last seven steps retain the eight-column minimum.
        for j in n-8..=w_lo {
            b.prefix_zero_624(&[r[0],r[j]],&r[1..j],reg[0],fire);
            if j<w_lo {step(b,j,&[r[0],reg[0]]);}
        }
        b.x(r[0]);
    };
    stream(b,true);
    adjust(b,false);
    stream(b,false);
    adjust(b,true);

    // 4. Copy `y_ext[0..t]` into `reg[0..t]`, `y_ext -= k`, copy `(C * k)[0..t]` into `y_ext[0..t]`!
    xor_lo(b, y_lo, reg);
    b.ttk_asym_add_sub(reg, y_ext, 0, true, fire, None, &pool_ry);
    let reg_lo = &reg[..w_lo];
    let pool_r = disjoint_pool(all_wires, &[reg_lo]);
    mul_c_inplace_mod2m(b, reg_lo, &prime_secp_c_naf(), &pool_r);
    xor_lo(b, reg_lo, y_lo);
    b.reverse(|b| mul_c_inplace_mod2m(b, reg_lo, &prime_secp_c_naf(), &pool_r));
}

#[inline]
fn prime_secp_c_naf() -> Vec<(usize, bool)> {
    PrimeSpec::secp256k1().c_naf
}

/// Q = 624 (`1` clean wire `brw = aux0` ONLY, ZERO `clean_b`) Stage 7b exact P2 long division!
/// Uses dirty-padded `ttk_sub`/`ttk_add` (`0` internal `fire` needed!) for the `7` positive bits of `C`.
fn p2_long_div_exact_624(
    b: &mut Builder,
    r: &[u16],
    y: &mut Vec<u16>,
    k: &mut Vec<u16>,
    aux0: &mut u16,
    prime: &PrimeSpec,
    all_wires: &[u16],
) {
    let mut c_val: i128 = 0;
    for &(sh, is_neg) in &prime.c_naf {
        if is_neg { c_val -= 1i128 << sh; } else { c_val += 1i128 << sh; }
    }
    assert!(c_val > 0);
    let c_u128 = c_val as u128;
    let c_bits: Vec<usize> = (0..128).filter(|&i| (c_u128 >> i) & 1 != 0).collect();

    let n = k.len();
    let b_bits = y.len();
    let d_pool = disjoint_pool(all_wires, &[y, k, &[*aux0]]);
    assert!(d_pool.len() >= b_bits - n);

    // Exact 0-fire `(y[sh..B], ov) +/-= k`: pad `k` with dirty `d_pad` -> `(y_s +/- (k + d_pad*2^n)) -/+ d_pad*2^n`!
    let asym_0fire = |b: &mut Builder, k_s: &[u16], y_s: &[u16], sh: usize, is_sub: bool, ov: Option<u16>| {
        let w = b_bits - sh;
        let pad_len = w - n;
        let d_pad = &d_pool[..pad_len];
        let mut a_ext = Vec::with_capacity(w);
        a_ext.extend_from_slice(k_s);
        a_ext.extend_from_slice(d_pad);
        let y_hi = &y_s[sh..b_bits];
        let y_top = &y_s[sh + n..b_bits];
        if is_sub {
            b.ttk_sub(&a_ext, y_hi, ov);
            b.ttk_add(d_pad, y_top, ov);
        } else {
            b.ttk_add(&a_ext, y_hi, ov);
            b.ttk_sub(d_pad, y_top, ov);
        }
    };

    // 1a. Subtract k * C from y, accumulating single borrow into aux0!
    for &sh in &c_bits {
        asym_0fire(b, k, y, sh, true, Some(*aux0));
    }
    // 1b. k <- k - aux0
    {
        let pool_k = disjoint_pool(all_wires, &[k, &[*aux0]]);
        b.dec_dirty(&[*aux0], k, None, &pool_k);
    }
    // 1c. Uncompute aux0 === [y_s1 + (k_s1 + 1) * C >= 2^B] -> 0!
    {
        let pool_k = disjoint_pool(all_wires, &[k]);
        b.inc_dirty(&[], k, None, &pool_k);
    }
    for &sh in &c_bits {
        asym_0fire(b, k, y, sh, false, Some(*aux0));
    }
    for &sh in &c_bits {
        asym_0fire(b, k, y, sh, true, None);
    }
    {
        let pool_k = disjoint_pool(all_wires, &[k]);
        b.dec_dirty(&[], k, None, &pool_k);
    }

    // Step 2: Exact B-step restoring division of `(k_s1 * 2^B + y_s1)` by `r` using `aux0`!
    divide_reduced_624(b, r, y, k, aux0, false);
}

// Compressed relay output. For m = ctz(v), v[0..m] = 0 and v[m] = 1.
// l[..m] stores g, and reversed l[m..] stores u. No external clean bits.
// Reverse of reduce_624, with one additional high column when
// short is clear. The top carry is private to the longer product.
// On the short branch its value never feeds the common word.
fn product_digit_624(
    b: &mut Builder, a: &[u16], x: &[u16], hi: u16, short: u16, u: u16, pool: &[u16],
) {
    let k = x.len() - 1;
    let top = a[k+1];
    b.x(u);
    b.reverse(|b| {
        b.xs(x);
        b.x(hi);
        b.cx(top, hi);
        for i in 1..=k { b.cx(a[i], x[i]); }
        b.cx(top, u);
        b.ccx(short, top, u);
        b.ccx(short, a[k], u);
        for i in (1..=k).rev() { b.cx(a[i], a[i+1]); }
        for i in 0..=k { b.ccx(x[i], a[i], a[i+1]); }
        b.mcx_dirty(&[short, x[k], a[k]], u, pool);
        b.x(short);
        b.mcx_dirty(&[short, hi, top], u, pool);
        b.x(short);
        b.x(u);
        b.ccx(u, top, hi);
        for i in (0..=k).rev() {
            b.ccx(x[i], a[i], a[i+1]);
            b.ccx(u, a[i], x[i]);
        }
        b.x(u);
        for i in 1..=k { b.cx(a[i], a[i+1]); }
        for i in 1..=k { b.cx(a[i], x[i]); }
        b.cx(top, hi);
        b.x(hi);
        b.xs(x);
    });
    b.x(short);
    b.cswap(short, hi, u);
    b.x(short);
}

// The four lengths share a ripple. A tap above each candidate
// top changes by the comparison for precisely that prefix.
fn quad_digit_624(b:&mut Builder,a:&[u16],x:&[u16],q:&[u16],u:u16,t:u16) {
    let m=x.len()-3;
    range_digit_624(b,a,x,q,u,t,m);
}

// Only offsets 0..=x.len()-m can still reach a phase tap.
// A shortened ripple never reads its own incoming multiplier.
fn range_digit_624(b:&mut Builder,a:&[u16],x:&[u16],q:&[u16],u:u16,t:u16,m:usize) {
    let n=x.len();
    let tap=|b:&mut Builder| {
        if n-m<3 {
            // The three surviving labels are 00, 01 and 10.
            let low=if n==m {t}else{a[m]};
            b.cx(low,u);
            for i in 0..n-m {
                let v=if m+1+i==n {t}else{a[m+1+i]};
                b.cx(low,v); b.ccx(q[i],v,u); b.cx(low,v);
            }
            return;
        }
        let high=[a[n-3],a[n-2],a[n-1],t];
        // Interpolate two paired differences, using the first
        // as a dirty accumulator for the mixed term.
        let [a,c,d,e]=high;
        b.cx(a,u);
        b.cx(a,c); b.cx(d,e);
        b.cx(a,d); b.ccx(q[1],d,u); b.cx(a,d);
        b.cx(c,e);
        b.ccx(q[1],e,c);
        b.ccx(q[0],c,u);
        b.ccx(q[1],e,c);
        b.cx(c,e);
        b.cx(a,c); b.cx(d,e);
    };
    b.x(u);
    b.reverse(|b|{
        b.xs(x);
        for i in 1..n { b.cx(a[i],x[i]); }
        tap(b);
        b.cx(a[n-1],t);
        for i in (1..n-1).rev() { b.cx(a[i],a[i+1]); }
        for i in 0..n-1 { b.ccx(x[i],a[i],a[i+1]); }
        b.ccx(x[n-1],a[n-1],t);
        tap(b);
        b.ccx(x[n-1],a[n-1],t);
        b.x(u);
        b.ccx(u,a[n-1],x[n-1]);
        for i in (0..n-1).rev() {
            b.ccx(x[i],a[i],a[i+1]); b.ccx(u,a[i],x[i]);
        }
        b.x(u);
        for i in 1..n-1 { b.cx(a[i],a[i+1]); }
        b.cx(a[n-1],t);
        for i in 1..n { b.cx(a[i],x[i]); }
        b.xs(x);
    });
}

// Move a zero bit from the bottom to the top of the selected
// prefix. Reverse this to append overflow after each digit.
fn quad_shift_624(b:&mut Builder,q:&[u16],h:&[u16],u:u16,_pool:&[u16]) {
    // The four permutations are 0213, 1032, 2013, 3012.
    // Only the first 1+d entries are live at length m+d.
    b.cswap(q[0],u,h[0]);
    b.cswap(q[0],h[1],h[2]);
    b.cswap(q[1],u,h[1]);
    b.x(q[0]);
    b.cswap(q[0],h[0],h[1]);
    b.x(q[0]);
}

fn quad_product_624(b:&mut Builder,l:&[u16],v:&[u16],z:&[u16],fire:u16,m:usize,pool:&[u16]) {
    let n=l.len();
    let tmp=pool[0];
    let read=|b:&mut Builder,c,w:&[u16],start:usize| {
        for _ in 0..2 {
            b.ccx(fire,c,tmp);
            for (j,&bit) in w.iter().enumerate() {
                b.cz_via_dirty(tmp,bit,z[start+j],pool[1]);
            }
        }
    };
    let enable=|b:&mut Builder,phase:bool| {
        // The two evaluations of each prefix differ by its exact
        // conjunction. Their cumulative phase reads cancel the
        // dirty terms even on an inactive group.
        let chain=[&v[..m],&l[1..m],&[v[m],l[m],v[m+1],l[m+1],v[m+2],l[m+2]]].concat();
        let d=&pool[2..];
        for root in [false,true] {
            let scan=|b:&mut Builder| {
                if root { b.x(d[0]); }
                for (i,&q) in chain.iter().enumerate() {
                    b.cx(d[i],d[i+1]); b.ccx(q,d[i],d[i+1]);
                }
            };
            scan(b);
            // Fork the shared V prefix for group membership.
            let t=&d[chain.len()+1..];
            let span=|b:&mut Builder| {
                let mut prev=d[m];
                for i in 0..4 {
                    b.cx(prev,t[i]); b.ccx(v[m+i],prev,t[i]);
                    prev=t[i];
                }
            };
            span(b);
            b.cx(d[m],t[3]);
            // Fire ends up selecting the non-unit branch. To read
            // just the unit branch, XOR its complement within the
            // group at both roots. The dirty baselines cancel.
            b.cx(t[3],fire);
            if phase {
                for _ in 0..2 {
                    b.ccx(t[3],l[0],tmp);
                    for (j,&v) in l[m+3..].iter().rev().enumerate() {
                        b.cz_via_dirty(tmp,v,z[j],pool[1]);
                    }
                }
            }
            b.cx(d[m],t[3]);
            b.reverse(span);
            for k in m..m+4 {
                b.ccx(v[k],d[2*k-1],fire);
                if phase && k<m+3 {
                    // A unit hit at k contributes to all positions j>=k.
                    for _ in 0..2 {
                        b.ccx(v[k],d[2*k-1],pool[1]);
                        for j in k..m+3 {
                            for _ in 0..2 {
                                b.ccx(l[0],l[j],tmp);
                                b.cz_via_dirty(tmp,pool[1],z[n-j-1],t[0]);
                            }
                        }
                    }
                }
            }
            b.reverse(scan);
        }
        if phase {
            read(b,l[0],&l[m+3..].iter().rev().copied().collect::<Vec<_>>(),0);
        }
    };
    enable(b,true);
    read(b,l[0],&l[n-1..],0);
    let start=b.rows.len();
    // Encode the marker distance d in two bits, keeping d high
    // zero slots. Each exchange is a linear basis change and MCX.
    let word=&v[m-1..m+4];
    let mut pos:Vec<usize>=(0..32).collect();
    for d in 0..4 {
        for h in 0..1usize<<(3-d) {
            let x=pos[(2+4*h)<<d];
            let y=d+(h<<(d+2));
            if x==y {continue;}
            let j=(x^y).trailing_zeros() as usize;
            let mut ctl=Vec::new();
            let a=b.rows.len();
            for (i,&bit) in word.iter().enumerate() {
                if j==i {continue;}
                let f=((x^y)>>i)&1;
                if f!=0 { b.cx(word[j],bit); }
                if ((x>>i)^(f*(x>>j)))&1==0 { b.x(bit); }
                ctl.push(bit);
            }
            let e=b.rows.len();
            b.mcx_dirty(&ctl,word[j],pool);
            let back=b.rows.len();
            b.rows.extend_from_within(a..e); b.rows[back..].reverse();
            for p in &mut pos { if *p==x || *p==y { *p^=x^y; } }
        }
    }
    let q=&word[..2];
    let h=&word[2..];
    let u=l[n-1];
    let mut carry=v[..m-1].to_vec();
    // g >= 2, so floor(g*u0/2) is nonzero iff u0 was set.
    for (i,&bit) in carry.iter().chain(h).enumerate() { b.ccx(u,l[i+1],bit); }
    b.x(u);
    // Echo the common low-zero predicate into the high tests.
    // Its two reads share a single dirty ladder.
    for root in [false,true] {
        let ladder=|b:&mut Builder| {
            if root {b.x(tmp);}
            for (i,&v) in carry.iter().enumerate() {
                b.cx(pool[i],pool[i+1]);
                b.ccx(pool[i],v,pool[i+1]);
            }
        };
        ladder(b);
        for d in 0..4 {
            for i in 0..2 {if d>>i&1==0 {b.x(q[i]);}}
            b.zero_test(&[q[0],q[1],pool[carry.len()]],&h[..d],u,&pool[1..]);
            for i in 0..2 {if d>>i&1==0 {b.x(q[i]);}}
        }
        b.reverse(ladder);
    }
    b.reverse(|b|quad_shift_624(b,q,h,u,pool));
    carry.push(u);
    let mut product=Vec::new();
    for j in 1..n-m-3 {
        let u=l[n-1-j];
        quad_digit_624(b,l,&[&carry[..],h].concat(),q,u,tmp);
        b.reverse(|b|quad_shift_624(b,q,h,u,pool));
        product.push(carry[0]); carry.rotate_left(1); carry[m-1]=u;
    }
    let end=b.rows.len();
    for (j,&bit) in product.iter().enumerate() { b.cz_via_dirty(fire,bit,z[j+1],tmp); }
    // At offset d there are 3-d multiplier digits left.
    // Read each finished branch before recycling its highest
    // multiplicand bit as the next digit on all shorter branches.
    let mut undo_steps=Vec::new();
    let mut tail=Vec::new();
    for d in (0..4).rev() {
        for i in 0..2 {if d>>i&1==0 {b.x(q[i]);}}
        for _ in 0..2 {
            b.mcx_dirty(&[fire,q[0],q[1]],tmp,&pool[1..]);
            for (j,&bit) in tail.iter().chain(&carry).chain(&h[..d]).enumerate() {
                b.cz_via_dirty(tmp,bit,z[n-m-3+j],pool[1]);
            }
        }
        for i in 0..2 {if d>>i&1==0 {b.x(q[i]);}}
        if d>0 {
            let begin=b.rows.len();
            let u=l[m+d-1];
            range_digit_624(b,l,&[&carry[..],&h[..d-1]].concat(),q,u,tmp,m);
            b.reverse(|b|quad_shift_624(b,q,h,u,pool));
            undo_steps.push(begin..b.rows.len());
            tail.push(carry[0]);carry.rotate_left(1);carry[m-1]=u;
        }
    }
    // Undo the tail arithmetic, omitting the phase reads.
    for range in undo_steps.into_iter().rev() {
        for i in range.rev() { b.rows.push(b.rows[i]); }
    }
    let undo=b.rows.len();
    b.rows.extend_from_within(start..end); b.rows[undo..].reverse();
    enable(b,false);
}

fn oct_digit_624(b:&mut Builder,a:&[u16],x:&[u16],q:&[u16],u:u16,t:u16,m:usize) {
    let n=x.len();
    let tap=|b:&mut Builder| {
        let high=[&a[m..n],&[t]].concat();
        let route=|b:&mut Builder| {
            for j in 0..q.len() {
                let gap=1usize<<j;
                for i in (0..high.len()).step_by(2*gap) {
                    if i+gap<high.len() {b.cswap(q[j],high[i],high[i+gap]);}
                }
            }
        };
        route(b);b.cx(high[0],u);b.reverse(route);
    };
    b.x(u);
    b.reverse(|b|{
        b.xs(x);
        for i in 1..n { b.cx(a[i],x[i]); }
        tap(b);
        b.cx(a[n-1],t);
        for i in (1..n-1).rev() { b.cx(a[i],a[i+1]); }
        for i in 0..n-1 { b.ccx(x[i],a[i],a[i+1]); }
        b.ccx(x[n-1],a[n-1],t);
        tap(b);
        b.ccx(x[n-1],a[n-1],t);
        b.x(u);
        b.ccx(u,a[n-1],x[n-1]);
        for i in (0..n-1).rev() {
            b.ccx(x[i],a[i],a[i+1]); b.ccx(u,a[i],x[i]);
        }
        b.x(u);
        for i in 1..n-1 { b.cx(a[i],a[i+1]); }
        b.cx(a[n-1],t);
        for i in 1..n { b.cx(a[i],x[i]); }
        b.xs(x);
    });
}


// At length m+d the first d high slots are live. Only move u
// through that prefix. The spare slots need no prescribed order.
fn oct_append_624(b:&mut Builder,q:&[u16],h:&[u16],u:u16,pool:&[u16]) {
    let a=[&[u][..],h].concat();
    // Undo the operation taking item d to the front. Exchange
    // halves to select the right four, then insert the displaced
    // four behind the head without touching the head again.
    b.reverse(|b| {
        for i in 0..4 {b.cswap(q[2],a[i],a[i+4]);}
        quad_shift_624(b,&q[..2],&a[1..4],u,pool);
        for j in [4,1,5,2,6,3] {b.cswap(q[2],a[7],a[j]);}
    });
}

fn oct_product_624(b:&mut Builder,l:&[u16],v:&[u16],z:&[u16],fire:u16,m:usize,pool:&[u16]) {
    let n=l.len();
    let tmp=pool[0];
    // Test group membership, optionally requiring g<4. The two
    // dirty evaluations differ by the exact zero prefix.
    let enable=|b:&mut Builder,small:bool| {
        let mut chain=v[..m].to_vec();
        if small {chain.extend_from_slice(&l[2..m]);}
        for i in m..m+7 {chain.push(v[i]); if small {chain.push(l[i]);}}
        for root in [false,true] {
            let prep=|b:&mut Builder| {
                if root {b.x(pool[0]);}
                for (i,&q) in chain.iter().enumerate(){
                    b.cx(pool[i],pool[i+1]);b.ccx(pool[i],q,pool[i+1]);
                }
            };
            prep(b);
            for i in m..m+8 { b.ccx(v[i],pool[if small {2*i-2}else{i}],fire); }
            b.reverse(prep);
        }
    };
    // Encode the first marker with code 7 for an unfinished scan.
    // For each subsequent marker exchange (7,1) with (d,0).
    let q=&v[m-2..m+1];
    let h=&v[m+1..m+8];
    let encode=|b:&mut Builder| {
        b.x(q[2]); b.cx(q[2],q[0]);b.cx(q[2],q[1]);
        for d in 1..8 {
            let t=h[d-1];
            for j in 0..3 {if d>>j&1==0 {b.cx(t,q[j]);b.x(q[j]);}}
            b.mcx_dirty(q,t,pool);
            for j in 0..3 {if d>>j&1==0 {b.x(q[j]);b.cx(t,q[j]);}}
        }
    };
    let read_tail=|b:&mut Builder,d:usize,data:&[u16],offset:usize| {
        for i in 0..3 {if d>>i&1==0 {b.x(q[i]);}}
        for _ in 0..2 {
            b.mcx_dirty(&[fire,q[0],q[1],q[2]],tmp,&pool[1..]);
            for (j,&bit) in data.iter().enumerate(){b.cz_via_dirty(tmp,bit,z[offset+j],pool[1]);}
        }
        for i in 0..3 {if d>>i&1==0 {b.x(q[i]);}}
    };
    let undo=|b:&mut Builder,range:std::ops::Range<usize>| {
        for i in range.rev() {b.rows.push(b.rows[i]);}
    };
    // For g in 1..3, multiply with a two-bit carry. The first
    // discarded product bits do not uniquely identify u0,u1 here.
    enable(b,true);
    encode(b);
    let mut x=v[..2].to_vec();
    let mut saved=Vec::new();
    for i in (m..n).rev() {
        let start=b.rows.len();
        b.x(l[i]);b.reverse(|b|reduce_624(b,&l[..2],&x,l[i]));
        saved.push(start..b.rows.len());
        if i>=m+7 {b.cz_via_dirty(fire,x[0],z[n-1-i],tmp);}
        x.rotate_left(1);x[1]=l[i];
        if i<=m+7 {
            let mut word=Vec::new();
            for j in (i..m+7).rev() {
                word.push(if j+2>=n {v[n-1-j]}else{l[j+2]});
            }
            word.extend_from_slice(&x);
            read_tail(b,i-m,&word,n-m-7);
        }
    }
    for r in saved.into_iter().rev(){undo(b,r);}
    b.reverse(encode);
    enable(b,false);
    // From here fire selects g>=4. Read the two low bits now.
    let a=l[n-1];let c=l[n-2];
    for (u,g,j) in [(a,l[0],0),(a,l[1],1),(c,l[0],1)] {
        for _ in 0..2 { b.ccx(u,g,tmp); b.cz_via_dirty(fire,tmp,z[j],pool[1]); }
    }
    let start=b.rows.len();
    encode(b);
    let mut carry=v[..m-2].to_vec();
    // Seed X = floor(g/4)*a + [g mod 4 = 3]*a*c.
    // Overflow on the live prefix may spill into unused slots.
    let word=[&carry[..],h].concat();
    for (i,&bit) in word.iter().enumerate(){b.ccx(a,l[i+2],bit);}
    b.inc_dirty(&[a,c,l[0],l[1]],&word,None,pool);
    // X is nonzero for a=1 except at exact overflow. Hence a
    // XOR [X!=0] is precisely the overflow bit to append.
    b.x(a);
    for root in [false,true] {
        let ladder=|b:&mut Builder| {
            if root {b.x(tmp);}
            for (i,&bit) in carry.iter().enumerate(){
                b.cx(pool[i],pool[i+1]);b.ccx(pool[i],bit,pool[i+1]);
            }
        };
        ladder(b);
        for d in 0..8 {
            for i in 0..3 {if d>>i&1==0 {b.x(q[i]);}}
            b.zero_test(&[q[0],q[1],q[2],pool[carry.len()]],&h[..d],a,&pool[1..]);
            for i in 0..3 {if d>>i&1==0 {b.x(q[i]);}}
        }
        b.reverse(ladder);
    }
    oct_append_624(b,q,h,a,pool);carry.push(a);
    // X < floor(g/2). Adding c*floor(g/2) produces the full
    // carry floor(g*(a+2c)/4) in m+d bits.
    oct_digit_624(b,&l[1..],&[&carry[..],h].concat(),q,c,tmp,m-1);
    oct_append_624(b,q,h,c,pool);carry.push(c);
    let mut product=Vec::new();
    for j in 2..n-m-7 {
        let u=l[n-1-j];
        oct_digit_624(b,l,&[&carry[..],h].concat(),q,u,tmp,m);
        oct_append_624(b,q,h,u,pool);
        product.push(carry[0]);carry.rotate_left(1);carry[m-1]=u;
    }
    let end=b.rows.len();
    for (j,&bit) in product.iter().enumerate(){b.cz_via_dirty(fire,bit,z[j+2],tmp);}
    let mut tail=Vec::new();
    let mut ranges=Vec::new();
    for d in (0..8).rev(){
        read_tail(b,d,&[&tail[..],&carry[..],&h[..d]].concat(),n-m-7);
        if d>0 {
            let begin=b.rows.len();
            let u=l[m+d-1];
            oct_digit_624(b,l,&[&carry[..],&h[..d-1]].concat(),q,u,tmp,m);
            oct_append_624(b,q,h,u,pool);
            ranges.push(begin..b.rows.len());
            tail.push(carry[0]);carry.rotate_left(1);carry[m-1]=u;
        }
    }
    for r in ranges.into_iter().rev(){undo(b,r);}
    undo(b,start..end);
    enable(b,false);enable(b,true);
}

// At length m+d the first d high slots are live. Only move u
// through that prefix. The spare slots need no prescribed order.
fn wide_append_624(b:&mut Builder,q:&[u16],h:&[u16],u:u16,pool:&[u16]) {
    let a=[&[u][..],h].concat();
    // Select a half, lift its selected element, then insert
    // the displaced half behind that head on the upper branch.
    b.reverse(|b| {
        for i in 0..8 {b.cswap(q[3],a[i],a[i+8]);}
        b.reverse(|b|oct_append_624(b,&q[..3],&a[1..8],u,pool));
        for j in [8,1,9,2,10,3,11,4,12,5,13,6,14,7] {b.cswap(q[3],a[15],a[j]);}
    });
}

fn wide_product_624(b:&mut Builder,l:&[u16],v:&[u16],z:&[u16],fire:u16,m:usize,pool:&[u16]) {
    let n=l.len();
    let tmp=pool[0];
    // Test group membership, optionally requiring g<16. The two
    // dirty evaluations differ by the exact zero prefix.
    let enable=|b:&mut Builder,small:bool| {
        let mut chain=v[..m].to_vec();
        if small {chain.extend_from_slice(&l[4..m]);}
        for i in m..m+15 {chain.push(v[i]); if small {chain.push(l[i]);}}
        for root in [false,true] {
            let prep=|b:&mut Builder| {
                if root {b.x(pool[0]);}
                for (i,&q) in chain.iter().enumerate(){
                    b.cx(pool[i],pool[i+1]);b.ccx(pool[i],q,pool[i+1]);
                }
            };
            prep(b);
            for i in m..m+16 { b.ccx(v[i],pool[if small {2*i-4}else{i}],fire); }
            b.reverse(prep);
        }
    };
    // Encode the first marker with code 15 for an unfinished scan.
    // For each subsequent marker exchange (15,1) with (d,0).
    let q=&v[m-3..m+1];
    let h=&v[m+1..m+16];
    let encode=|b:&mut Builder| {
        b.x(q[3]); for &bit in &q[..3] {b.cx(q[3],bit);}
        for d in 1..16 {
            let t=h[d-1];
            for j in 0..4 {if d>>j&1==0 {b.cx(t,q[j]);b.x(q[j]);}}
            b.mcx_dirty(q,t,pool);
            for j in 0..4 {if d>>j&1==0 {b.x(q[j]);b.cx(t,q[j]);}}
        }
    };
    let read_tail=|b:&mut Builder,d:usize,data:&[u16],offset:usize| {
        for i in 0..4 {if d>>i&1==0 {b.x(q[i]);}}
        for _ in 0..2 {
            b.mcx_dirty(&[fire,q[0],q[1],q[2],q[3]],tmp,&pool[1..]);
            for (j,&bit) in data.iter().enumerate(){b.cz_via_dirty(tmp,bit,z[offset+j],pool[1]);}
        }
        for i in 0..4 {if d>>i&1==0 {b.x(q[i]);}}
    };
    let undo=|b:&mut Builder,range:std::ops::Range<usize>| {
        for i in range.rev() {b.rows.push(b.rows[i]);}
    };
    // For g in 1..15, multiply with a four-bit carry. The first
    // discarded product bits do not uniquely identify u0,u1 here.
    enable(b,true);
    encode(b);
    let mut x=v[..4].to_vec();
    let mut saved=Vec::new();
    for i in (m..n).rev() {
        let start=b.rows.len();
        b.x(l[i]);b.reverse(|b|reduce_624(b,&l[..4],&x,l[i]));
        saved.push(start..b.rows.len());
        if i>=m+15 {b.cz_via_dirty(fire,x[0],z[n-1-i],tmp);}
        x.rotate_left(1);x[3]=l[i];
        if i<=m+15 {
            let mut word=Vec::new();
            for j in (i..m+15).rev() {
                word.push(if j+4>=n {v[n-1-j]}else{l[j+4]});
            }
            word.extend_from_slice(&x);
            read_tail(b,i-m,&word,n-m-15);
        }
    }
    for r in saved.into_iter().rev(){undo(b,r);}
    b.reverse(encode);
    enable(b,false);
    // Let a,c,e be the three low multiplier bits. The low
    // diagonal sum is (g%8)*a + 2*(g%4)*c + 4*(g%2)*e.
    // Read its low bits as phases, then seed its two carry bits.
    let (a,c,e)=(l[n-1],l[n-2],l[n-3]);
    let monomial=|mask:usize| [l[0],l[1],l[2],a,c,e].into_iter().enumerate()
        .filter_map(|(j,w)|if mask>>j&1==1 {Some(w)}else{None}).collect::<Vec<_>>();
    for (j,mask) in [(0,9),(1,10),(1,17),(2,12),(2,18),(2,27),(2,33)] {
        for _ in 0..2 {
            b.mcx_dirty(&monomial(mask),tmp,&pool[1..]);
            b.cz_via_dirty(fire,tmp,z[j],pool[1]);
        }
    }
    let start=b.rows.len();
    encode(b);
    let mut carry=v[..m-3].to_vec();
    let word=[&carry[..],h].concat();
    for mask in [27,30,31,45,51,59] {b.mcx_dirty(&monomial(mask),word[0],pool);}
    b.mcx_dirty(&monomial(63),word[1],pool);
    b.ttk_ctrl_add(&[a],&l[3..m+15],&word,None,pool);
    // X = floor(g/8)*a + carry. For g>=16, X<2 iff a=0.
    // Wrap leaves 0 or 1, hence a XOR [stored X >= 2]
    // is exactly the overflow, using the selected live prefix.
    b.x(a);
    for root in [false,true] {
        let ladder=|b:&mut Builder| {
            if root {b.x(tmp);}
            for (i,&bit) in carry[1..].iter().enumerate(){
                b.cx(pool[i],pool[i+1]);b.ccx(pool[i],bit,pool[i+1]);
            }
        };
        ladder(b);
        for d in 0..16 {
            for i in 0..4 {if d>>i&1==0 {b.x(q[i]);}}
            b.zero_test(&[q[0],q[1],q[2],q[3],pool[carry.len()-1]],&h[..d],a,&pool[1..]);
            for i in 0..4 {if d>>i&1==0 {b.x(q[i]);}}
        }
        b.reverse(ladder);
    }
    wide_append_624(b,q,h,a,pool);carry.push(a);
    // X < floor(g/4) since carry=2 requires g%8=7.
    // Add the other two truncated multiples in increasing order.
    oct_digit_624(b,&l[2..],&[&carry[..],h].concat(),q,c,tmp,m-2);
    wide_append_624(b,q,h,c,pool);carry.push(c);
    oct_digit_624(b,&l[1..],&[&carry[..],h].concat(),q,e,tmp,m-1);
    wide_append_624(b,q,h,e,pool);carry.push(e);
    let mut product=Vec::new();
    for j in 3..n-m-15 {
        let u=l[n-1-j];
        oct_digit_624(b,l,&[&carry[..],h].concat(),q,u,tmp,m);
        wide_append_624(b,q,h,u,pool);
        product.push(carry[0]);carry.rotate_left(1);carry[m-1]=u;
    }
    let end=b.rows.len();
    for (j,&bit) in product.iter().enumerate(){b.cz_via_dirty(fire,bit,z[j+3],tmp);}
    let mut tail=Vec::new();
    let mut ranges=Vec::new();
    for d in (0..16).rev(){
        read_tail(b,d,&[&tail[..],&carry[..],&h[..d]].concat(),n-m-15);
        if d>0 {
            let begin=b.rows.len();
            let u=l[m+d-1];
            oct_digit_624(b,l,&[&carry[..],&h[..d-1]].concat(),q,u,tmp,m);
            wide_append_624(b,q,h,u,pool);
            ranges.push(begin..b.rows.len());
            tail.push(carry[0]);carry.rotate_left(1);carry[m-1]=u;
        }
    }
    for r in ranges.into_iter().rev(){undo(b,r);}
    undo(b,start..end);
    enable(b,false);enable(b,true);
}

fn phase_product_624(
    b: &mut Builder, l: &[u16], v: &[u16], z: &[u16], all: &[u16], fire: u16,
) {
    let n = l.len();
    assert_eq!(v.len(), n + 1);
    assert_eq!(z.len(), n);
    let pool = disjoint_pool(all, &[l, v, &[fire]]);
    let tmp = pool[0];
    // m=1 implies g=1. m=n implies u=0.
    for j in 0..n - 1 {
        b.cz_via_dirty(v[1], l[n - 1 - j], z[j], tmp);
    }
    for m in (2..n).step_by(2) {
        if n==128 && (6..14).contains(&m) {
            if m==6 {oct_product_624(b,l,v,z,fire,m,&pool);}
            continue;
        }
        if n==128 && (14..126).contains(&m) {
            if m%16==14 {wide_product_624(b,l,v,z,fire,m,&pool);}
            continue;
        }
        if n == 128 && m < 126 {
            if m % 4 == 2 { quad_product_624(b,l,v,z,fire,m,&pool); }
            continue;
        }
        // The common m low carry bits start zero on either length.
        // v[m] selects the shorter length. v[m+1] supplies the extra
        // carry on the long branch. fire is the reset walk cache.
        let short = v[m];
        let hi = v[m+1];
        let enable = |b: &mut Builder| {
            b.zero_test(&[], &v[..m], fire, &pool);
            b.zero_test(&[], &v[..m+2], fire, &pool);
        };
        enable(b);
        let start = b.rows.len();
        b.x(hi);
        let mut carry = v[..m].to_vec();
        let mut product = Vec::with_capacity(n);
        for j in 0..n-m-1 {
            let u = l[n-1-j];
            product_digit_624(b, l, &carry, hi, short, u, &pool);
            product.push(carry[0]);
            carry.rotate_left(1);
            carry[m-1] = u;
        }
        let end = b.rows.len();
        for (j, &q) in product.iter().enumerate() {
            b.cz_via_dirty(fire, q, z[j], tmp);
        }
        // Read the last m+1 bits under fire AND the length label.
        let read = |b: &mut Builder, last: u16| {
            for _ in 0..2 {
                b.ccx(fire, short, tmp);
                for (j, &q) in carry.iter().chain([&last]).enumerate() {
                    b.cz_via_dirty(tmp, q, z[product.len()+j], pool[1]);
                }
            }
        };
        b.x(short);
        read(b, hi);
        b.x(short);
        let tail = |b: &mut Builder| {
            b.x(l[m]);
            b.reverse(|b| reduce_624(b, &l[..m], &carry, l[m]));
        };
        tail(b);
        read(b, l[m]);
        b.reverse(tail);
        let undo = b.rows.len();
        b.rows.extend_from_within(start..end);
        b.rows[undo..].reverse();
        enable(b);
    }
}

// The missing integer B is in 0..=3 for t=0, {0,2} for t=1,
// and zero otherwise. Inverse Horner leaves -2^t P B / 2^256
// modulo r = 2^t s, where division acts on the odd component s.
// P is a unit and s >= 5 whenever B can be nonzero.
fn repair_pair_624(
    b: &mut Builder, k: &[u16], r: &[u16], y: &[u16], f: u16, all: &[u16],
) {
    let odd = r[0];
    let pool = disjoint_pool(all, &[k, &r[..2], &y[..2]]);
    // For odd r both output bits start with [B != 0]. For t=1
    // this predicate alone completes the high bit.
    for &q in &y[..2] {
        b.cx(odd, q);
        b.zero_test(&[odd], k, q, &pool);
    }
    b.x(odd);
    b.ccx(odd, r[1], y[1]);
    b.zero_test(&[odd, r[1]], k, y[1], &pool);
    b.x(odd);

    // Inject a binary digit at the odd unit before reduction.
    // The low t columns are zero. For t >= 2 all digits and k
    // remain zero. An injected one complements the parity read.
    let digit=|b:&mut Builder, mode:usize, j:usize| {
        let p=|i:usize| i<256 && (i>32 || (0x1000003d0u64>>i)&1==0);
        let one=p(j);
        let twice=j>0 && p(j-1);
        let inject=|b:&mut Builder, a:u16, c:u16| {
            if mode==0 {return;}
            if mode==1 {
                if one {b.cx(odd,a);}
                return;
            }
            // B=0 needs 2P, B=1,3 need P and B=2 needs zero.
            if one {b.ccx(odd,y[0],a);}
            if twice {
                b.x(y[0]); b.x(y[1]);
                b.mcx_dirty(&[odd,y[0],y[1]],a,&pool);
                b.x(y[0]); b.x(y[1]);
                // t=1 needs 4P on the B=2 arm.
                b.x(odd);
                b.mcx_dirty(&[odd,r[1],y[1]],c,&pool);
                b.x(odd);
            }
        };
        for &q in k { b.swap(f,q); }
        inject(b,k[0],k[1]);
        reduce_624(b,r,k,f);
        b.x(f);
        b.cx(k[1],f); b.ccx(odd,k[1],f); b.ccx(odd,k[0],f);
        inject(b,f,f);
    };
    let negate=|b:&mut Builder,ctl:&[u16]| {
        // Called only on nonzero selected words.
        b.mcx_dirty(ctl,f,&pool);
        b.xs(r); b.ttk_ctrl_add(&[f],r,k,None,&pool); b.xs(r);
        for &q in k {b.cx(f,q);}
        b.mcx_dirty(ctl,f,&pool);
    };
    // For odd r, scale and add P to obtain P*(1-B).
    for j in (0..256).rev(){digit(b,1,j);}
    b.zero_test(&[odd],k,y[1],&pool);
    // Negate the nonzero odd lanes and invert the same sweep.
    // This gives P*(B-2)/2^256. Even lanes have simply unwound.
    // Here y0=[B!=0] and y1=[B>=2]. Negate for B=0,2,3.
    b.x(y[0]); b.cx(y[0],y[1]); b.x(y[0]);
    negate(b,&[odd,y[1]]);
    b.x(y[0]); b.cx(y[0],y[1]); b.x(y[0]);
    b.reverse(|b|for j in (0..256).rev(){digit(b,1,j);});
    b.zero_test(&[odd],k,y[0],&pool);
    negate(b,&[odd,y[0],y[1]]);
    // One inverse double admits the 257th constant bit.
    b.reverse(|b|digit(b,0,0));
    for j in (0..=256).rev(){digit(b,2,j);}

}

/// Clean-room `Q = 624` (`max_q <= 623`) `Sym-(128, 128)` DIV core (`n = 128`, `B = 256`,
/// `495 Q` live + `129 Q` clean = `624 Q` exact, `C = n + 1 = 129`, ZERO extra Hmr vs `Q625-RC2`, `0` lambda!).
/// Domain: `r >= 8`, `Y < 2^256 - 3*r`, and `(r | Y => Y < 2^255)` (exact analytical `P(fail) < 2^{-124}`).
/// Uses `132` private classical bits (`bit0..bit0+132`: `m_s1`, `m_gu[0..128]`, `m_ov`, `m_s6b_sp`, `m_s6b_sp2`).
pub fn emit_div_624(r: &[u16], y: &[u16], clean: &[u16], pass: &[u16], bit0: u16) -> (Builder, StageCounts) {
    emit_div_624_impl(r, y, clean, pass, bit0, false, false, false, false)
}

#[allow(clippy::too_many_arguments)]
fn emit_div_624_impl(
    r: &[u16],
    y_in: &[u16],
    clean: &[u16],
    pass: &[u16],
    bit0: u16,
    omit_ms1_mutant: bool,
    omit_s6b_phase_mutant: bool,
    omit_s6b_sp_phase_mutant: bool,
    omit_s6b_sp2_phase_mutant: bool,
) -> (Builder, StageCounts) {
    let n = 128usize;
    let b_bits = 256usize;
    assert_eq!(r.len(), n);
    assert_eq!(y_in.len(), b_bits);
    assert_eq!(clean.len(), n + 1); // C = 129!
    assert_eq!(pass.len(), 111);
    let mut lanes = clean.iter().chain(pass).chain(y_in).chain(r).copied().collect::<Vec<_>>();
    lanes.sort_unstable();
    assert!(lanes.iter().copied().eq(0..624u16), "emit_div_624 requires exact bijection onto 0..624");

    let prime = PrimeSpec::secp256k1();
    let mut b = Builder::new();
    b.spare = false;
    b.opt627 = true;
    let mut sc = StageCounts::default();
    let mut mark_stage = |name: &'static str, rows: &mut Vec<Row>, prev: &mut usize| {
        // Each relay walk already factors its own reversible blocks.
        if !name.contains("Walk") {
            crate::point_add::ymask::relay::factor_limb(rows,*prev);
        }
        let slice = &rows[*prev..];
        sc.stages.push((name, slice.len(), count_ccx(slice)));
        *prev = rows.len();
    };
    let mut prev_len = 0usize;

    let mut all_wires: Vec<u16> = Vec::with_capacity(624);
    all_wires.extend_from_slice(pass);
    all_wires.extend_from_slice(r);
    all_wires.extend_from_slice(y_in);
    all_wires.extend_from_slice(clean);

    // 132 private classical bits (IDENTICAL budget to Q625-RC2 s2spare: ZERO extra Hmr!):
    let m_s1: u16 = bit0;
    let m_gu: Vec<u16> = (0..n).map(|j| bit0 + 1 + j as u16).collect();
    let m_ov: u16 = bit0 + 1 + n as u16;
    let m_s6b_sp: u16 = m_ov + 1;
    let m_s6b_sp2: u16 = m_s6b_sp + 1;

    let mut y: Vec<u16> = y_in.to_vec();
    let l_lo: Vec<u16> = r.to_vec();
    let mut r_lo: Vec<u16> = clean[0..n].to_vec();
    let mut r_top: u16 = clean[n]; // clean[128] -> S1 clean1 -> S2 r_reg[128]!

    // ---- STAGE 1 (P0a): Y -> (Q_r, R_r) using clean[0..129] ----
    divide_reduced_624(&mut b, &l_lo, &mut y, &mut r_lo, &mut r_top, true);
    mark_stage("S1_P0a", &mut b.rows, &mut prev_len);

    // Pop logical y[255] (clean |0> for r >= 2) as `sign` for S2..S5.3e!
    let sign: u16 = y.pop().unwrap();
    assert_eq!(y.len(), 255);

    let mut r_reg: Vec<u16> = Vec::with_capacity(n + 1);
    r_reg.extend_from_slice(&r_lo);
    r_reg.push(r_top);

    // ---- STAGE 2 (Walk #1): 258w signed `Relay2n1` (l[0..128], r_reg[0..129], sign) — 0 external fire! ----
    {
        // r >= 8 gives floor(Y/r) < 2^253. Lend both quotient zeros.
        let cache = [y[253] as i32, y[254] as i32];
        let loan = disjoint_pool(&all_wires, &[&l_lo, &r_reg, &[sign, y[253], y[254]]]);
        let cfg_2n1 = crate::point_add::ymask::relay::Relay2n1Cfg {
            n,
            l: l_lo.iter().map(|&q| q as i32).collect(),
            r: r_reg.iter().map(|&q| q as i32).collect(),
            loan: loan.iter().map(|&q| q as i32).collect(),
            sign: Some(sign as i32),
            back: false,
            all_gcd: true,
            no_prelude: false,
        };
        crate::point_add::ymask::relay::emit_2n1_canonical(&cfg_2n1, &cache, |kind, a, b_ctl, t| match kind {
            0 => b.x(t),
            1 => b.cx(b_ctl, t),
            2 => b.ccx(a, b_ctl, t),
            _ => unreachable!(),
        })
        .expect("S2_Walk1 emit_2n1_stream");
    }
    mark_stage("S2_Walk1", &mut b.rows, &mut prev_len);

    // Pop y[254] (clean |0> for r >= 4) as `l_top` and decompress l[128] -> l[m_fin] = 0 using `flag = r_reg[0] === 0`!
    // Remaining `y` has 254 wires with `y[253] === 0` (since r >= 8 => Q_r < 2^253)!
    let l_top: u16 = y.pop().unwrap();
    assert_eq!(y.len(), 254);
    let mut l: Vec<u16> = Vec::with_capacity(n + 1);
    l.extend_from_slice(&l_lo);
    l.push(l_top);
    let emit_compress_l = |b: &mut Builder, l_w: &[u16], r_w: &[u16]| {
        let flag = r_w[0];
        for i in 1..n {
            if i == 1 {
                b.cx(r_w[1], flag);
            } else {
                let pool_f = disjoint_pool(&all_wires, &[&r_w[1..=i], &[flag]]);
                b.zero_test(&[r_w[i]], &r_w[1..i], flag, &pool_f);
            }
            b.cswap(flag, l_w[i], l_w[i + 1]);
        }
        let pool_end = disjoint_pool(&all_wires, &[&r_w[1..n], &[flag]]);
        b.x(flag);
        b.zero_test(&[], &r_w[1..n], flag, &pool_end);
    };
    b.reverse(|b| emit_compress_l(b, &l, &r_reg));

    let r_rev: Vec<u16> = (0..=n).map(|i| r_reg[n - i]).collect();
    let l_rev: Vec<u16> = (0..=n).map(|i| l[n - i]).collect();

    let toggle_rp_eq1 = |b: &mut Builder, tgt: u16| {
        let pool = disjoint_pool(&all_wires, &[&r_rev[0..n], &[tgt]]);
        b.zero_test(&[r_rev[0]], &r_rev[1..n], tgt, &pool);
    };
    let toggle_rp_eq2 = |b: &mut Builder, tgt: u16| {
        let mut z = Vec::with_capacity(n - 1);
        z.push(r_rev[0]);
        z.extend_from_slice(&r_rev[2..n]);
        let pool = disjoint_pool(&all_wires, &[&r_rev[0..n], &[tgt]]);
        b.zero_test(&[r_rev[1]], &z, tgt, &pool);
    };
    // Exactly one of the two low bits is set for 1 or 2.
    // The live divisor is positive, so the complement selects >=3.
    let toggle_rp_ge3 = |b: &mut Builder, tgt: u16| {
        b.x(tgt);
        b.cx(r_rev[1],r_rev[0]);
        let pool = disjoint_pool(&all_wires, &[&r_rev[..n], &[tgt]]);
        b.zero_test(&[r_rev[0]],&r_rev[2..n],tgt,&pool);
        b.cx(r_rev[1],r_rev[0]);
    };
    let negate_lrev_mod_rp_noscratch = |b: &mut Builder, en: u16| {
        let pool = disjoint_pool(&all_wires, &[&r_rev[0..n], &l_rev, &[en]]);
        // Both explicit enable bits exclude 1 and 2. The third
        // enable is an upper-half test gated by the same predicate.
        // Thus r_rev[1..n] is nonzero whenever the update is live.
        b.reverse(|b| add_leading_inner_624(b, &[en], &r_rev[1..n], &l_rev[2..=n], &pool, false));
        for &v in &l_rev[..n] { b.cx(en,v); }
        toggle_kfin_suffix(b, &[en], &r_rev, 0, n, &l_rev[..n], &pool);
        let pool_a = disjoint_pool(&all_wires, &[&r_rev[0..n], &l_rev, &[en]]);
        b.ttk_ctrl_add(&[en], &r_rev[0..n], &l_rev[0..n], Some(l_rev[n]), &pool_a);
        b.inc_dirty(&[en], &l_rev, None, &pool_a);
    };
    let xor_gt_half_rp_noscratch = |b: &mut Builder, en: u16, tgt: u16| {
        let xor_lrev_kfin = |b: &mut Builder| {
            // Select l_rev[k] together with the leading marker.
            let a: Vec<_> = r_rev[1..n].iter().rev().copied().collect();
            let x: Vec<_> = l_rev[2..=n].iter().rev().copied().collect();
            let pool = disjoint_pool(&all_wires, &[&a,&x,&[tgt,en]]);
            first_bit_624(b,&a,&x,false,&[en],tgt,&pool);
        };
        b.cx(en, tgt);
        xor_lrev_kfin(b);
        let pool_sub = disjoint_pool(&all_wires, &[&r_rev[1..n], &l_rev[0..=n], &[en, tgt]]);
        let d_pad = pool_sub[0];
        let pool_s2 = &pool_sub[1..];
        let mut half_r_pad = Vec::with_capacity(n);
        half_r_pad.extend_from_slice(&r_rev[1..n]);
        half_r_pad.push(d_pad);
        b.ttk_ctrl_sub(&[en], &half_r_pad, &l_rev[0..n], Some(l_rev[n]), pool_s2);
        b.inc_dirty(&[en, d_pad], &l_rev[n - 1..=n], None, pool_s2);
        b.dec_dirty(&[en], &l_rev[0..=n], None, pool_s2);
        xor_lrev_kfin(b);
        b.inc_dirty(&[en], &l_rev[0..=n], None, pool_s2);
        b.dec_dirty(&[en, d_pad], &l_rev[n - 1..=n], None, pool_s2);
        b.ttk_ctrl_add(&[en], &half_r_pad, &l_rev[0..n], Some(l_rev[n]), pool_s2);
    };

    // ---- STAGE 3a: Pack Z_exact[0..254] into y[0..254] + encode Z_exact[254] into impossible `g == 0`! ----
    {
        let fire_s3a = y[253]; // clean |0> (Q_r < 2^253 for r >= 8)!
        toggle_rp_ge3(&mut b, fire_s3a);
        b.ccx(fire_s3a, y[0], sign);
        let en_neg = r_rev[n];
        b.ccx(fire_s3a, y[0], en_neg);
        toggle_rp_ge3(&mut b, fire_s3a);
        negate_lrev_mod_rp_noscratch(&mut b, en_neg);
        toggle_rp_ge3(&mut b, fire_s3a);
        b.ccx(fire_s3a, y[0], en_neg);
        xor_gt_half_rp_noscratch(&mut b, fire_s3a, y[0]);
        toggle_rp_ge3(&mut b, fire_s3a);
    }
    {
        let fire_s3a = y[253];
        toggle_rp_eq2(&mut b, fire_s3a);
        b.cx(fire_s3a, l_rev[0]);
        b.ccx(fire_s3a, y[0], l_rev[0]);
        b.ccx(fire_s3a, l_rev[0], y[0]);
        toggle_rp_eq2(&mut b, fire_s3a);
    }
    {
        let fire_s3a = y[253];
        b.x(fire_s3a);
        toggle_rp_eq1(&mut b, fire_s3a);
        let pool_y = disjoint_pool(&all_wires, &[&y[0..253], &[fire_s3a]]);
        b.rot_right(&[fire_s3a], &y[0..253], 1, &pool_y);
        toggle_rp_eq1(&mut b, fire_s3a);
        b.x(fire_s3a);
    }
    {
        let en = r_rev[n];
        for kv in 1..=10usize {
            let pool_e = disjoint_pool(&all_wires, &[&r_rev[kv - 1..n], &[en]]);
            b.zero_test(&[r_rev[kv - 1]], &r_rev[kv..n], en, &pool_e);
            pack_z_exact_fixed_k(&mut b, en, &r_rev, &l_rev, &y, kv, r_rev[n - 1], &all_wires);
            b.zero_test(&[r_rev[kv - 1]], &r_rev[kv..n], en, &pool_e);
        }
        {
            let pool_e = disjoint_pool(&all_wires, &[&r_rev[10..n], &[en]]);
            b.x(en);
            b.zero_test(&[], &r_rev[10..n], en, &pool_e);
            pack_z_exact_dyn_ge11_254(&mut b, en, &r_rev, &l_rev, &y, &all_wires);
            b.zero_test(&[], &r_rev[10..n], en, &pool_e);
            b.x(en);
        }
        // Encode `l_rev[0] = Z_exact[254]` (only 1 when g == 1!) into impossible state `g == 0`!
        b.cx(l_rev[0], l_rev[n]);
        let pool_g0 = disjoint_pool(&all_wires, &[&l_rev[0..=n]]);
        b.zero_test(&[], &l_rev[1..=n], l_rev[0], &pool_g0);
    }
    mark_stage("S3a_Zexact", &mut b.rows, &mut prev_len);

    // ---- STAGE 3b: Compute W_pos in L_rev[0..k_fin], Hmr(sign_eff -> m_s1), w_flip -> sign, compress l[m_fin], unpack Z_exact[254]! ----
    {
        let mut z2 = Vec::with_capacity(n - 1);
        z2.push(r_rev[0]);
        z2.extend_from_slice(&r_rev[2..n]);
        let pool_eq2 = disjoint_pool(&all_wires, &[&r_rev[0..n], &[l_rev[0]]]);
        b.zero_test(&[r_rev[1]], &z2, l_rev[0], &pool_eq2);

        stage3b_horner_w_preserving_g_624(&mut b, &r_rev, &l_rev, &y, &prime, &all_wires);
    }
    {
        let en_neg = r_rev[n];
        let toggle_en_neg_sign = |b: &mut Builder| {
            b.cx(sign, en_neg);
            let pool1 = disjoint_pool(&all_wires, &[&r_rev[0..n], &[sign, en_neg]]);
            b.cx(r_rev[1],r_rev[0]);
            b.zero_test(&[sign, r_rev[0]], &r_rev[2..n], en_neg, &pool1);
            b.cx(r_rev[1],r_rev[0]);
        };
        toggle_en_neg_sign(&mut b);
        negate_lrev_mod_rp_noscratch(&mut b, en_neg);
        toggle_en_neg_sign(&mut b);
        b.hmr(sign, m_s1);
    }
    {
        let en_ge3 = r_rev[n];
        toggle_rp_ge3(&mut b, en_ge3);
        xor_gt_half_rp_noscratch(&mut b, en_ge3, sign);
        toggle_rp_ge3(&mut b, en_ge3);
        negate_lrev_mod_rp_noscratch(&mut b, sign);
    }
    // Compress l[m_fin] === 0 out to l[n] === 0, then unpack `g_enc == 0` into `y[254] = l[n]` and restore `g = 1`!
    emit_compress_l(&mut b, &l, &r_reg);
    let y254 = l[n];
    joint_match_624(&mut b, &all_wires, &r_reg, &l, 1, 0, &[], &[], y254);
    b.cx(y254, l[0]); // l[0] === g[0] === l_rev[n]! Restores g = 1 when y254 == 1!
    y.push(y254);
    assert_eq!(y.len(), 255);
    mark_stage("S3b_Wpos", &mut b.rows, &mut prev_len);

    // ---- STAGE 3c (`Detail A`): y[0..255] = Z_exact -> Z_scaled = g * Z_exact (0 external fire; en = r_reg[0]!) ----
    stage3c_g_scale_y_624(&mut b, &l[0..n], &r_reg, &y, &all_wires);
    mark_stage("S3c_DetailA", &mut b.rows, &mut prev_len);

    // ---- STAGE 4 (Walk #2): 258w signed `Relay2n1` adjoint (max_q <= 623 EXACT!) ----
    {
        let mut loan = disjoint_pool(&all_wires, &[&l[0..n], &r_reg, &[sign,y[0]]]); loan.push(y[0]);
        let cfg_2n1 = crate::point_add::ymask::relay::Relay2n1Cfg {
            n,
            l: l[0..n].iter().map(|&q| q as i32).collect(),
            r: r_reg.iter().map(|&q| q as i32).collect(),
            loan: loan.iter().map(|&q| q as i32).collect(),
            sign: Some(sign as i32),
            back: true,
            all_gcd: true,
            no_prelude: true,
        };
        crate::point_add::ymask::relay::emit_scaled(&cfg_2n1, |kind, a, b_ctl, t| match kind {
            0 => b.x(t),
            1 => b.cx(b_ctl, t),
            2 => b.ccx(a, b_ctl, t),
            _ => unreachable!(),
        })
        .expect("S4_Walk2 emit_2n1_stream");
        b.x(r_reg[n]);
    }
    mark_stage("S4_Walk2", &mut b.rows, &mut prev_len);

    // Split walk registers: r_w = r (128), k_w = k_pos (128), aux0 = r_reg[n] = 0 (1), sign = sign_2 (1), y = Z_scaled (255)!
    let r_w: Vec<u16> = l[0..n].to_vec();
    let mut k_w: Vec<u16> = r_reg[0..n].to_vec();
    let mut aux0: u16 = r_reg[n];

    let toggle_2x_eq_r_ctrl = |b: &mut Builder, en: &[u16], reg: &[u16], tgt: u16| {
        let pool = disjoint_pool(&all_wires, &[&r_w, reg, &[tgt], en]);
        for i in 0..n - 1 { b.cx(r_w[i + 1], reg[i]); }
        let mut z = Vec::with_capacity(n + 1);
        z.push(r_w[0]);
        z.extend_from_slice(reg);
        b.zero_test(en, &z, tgt, &pool);
        for i in 0..n - 1 { b.cx(r_w[i + 1], reg[i]); }
    };
    let toggle_2x_gt_r_ctrls = |b: &mut Builder, en: &[u16], reg: &[u16], tgt: u16| {
        let pool = disjoint_pool(&all_wires, &[&r_w, reg, &[tgt], en]);
        let mut cc = Vec::with_capacity(en.len() + 1);
        cc.extend_from_slice(en);
        cc.push(reg[n - 1]);
        b.mcx_dirty(&cc, tgt, &pool);
        b.x(reg[n - 1]);
        b.ttk_gt(&cc, &reg[0..n - 1], &r_w[1..n], tgt, &pool);
        b.x(reg[n - 1]);
    };

    // ---- STAGE 5: Norm k (1 clean wire aux0), 3-step swap (clean aux0 & sign!), S5.3a/b via ctz(r), Hmr(g*u_pos), P0a, pack Z_k ----
    // 5.1: Normalize k_pos -> k using ONLY `aux0`, then uncompute `sign -> 0` (leaving BOTH `aux0=0` & `sign=0`!)
    {
        let pool = disjoint_pool(&all_wires, &[&r_w, &k_w, &[aux0, sign]]);
        b.cx(sign, aux0);
        b.zero_test(&[sign], &k_w, aux0, &pool);
        toggle_2x_eq_r_ctrl(&mut b, &[sign], &k_w, aux0);
        for &q in &k_w { b.cx(aux0, q); }
        b.ttk_ctrl_add(&[aux0], &r_w, &k_w, None, &pool);
        b.inc_dirty(&[aux0], &k_w, None, &pool);
        toggle_2x_eq_r_ctrl(&mut b, &[sign], &k_w, aux0);
        b.zero_test(&[sign], &k_w, aux0, &pool);
        b.cx(sign, aux0);
        toggle_2x_gt_r_ctrls(&mut b, &[], &k_w, sign);
        b.zero_test(&[], &k_w, sign, &pool);
    }

    // 5.2: Run 3-step swap using BOTH clean `(aux0, sign)` (0 extra ops!)
    three_step_swap_mod_r(&mut b, &r_w, &k_w, &y, aux0, sign, &all_wires);

    // 5.3a: r' >= 3 <=> k_w != 0 && 2*k_w != r -> sign = [r' >= 3], aux0 = [r' >= 3] & q_0, Z(aux0, m_s1), negate k_w!
    {
        let pool_s = disjoint_pool(&all_wires, &[&k_w, &[sign]]);
        b.x(sign);
        b.zero_test(&[], &k_w, sign, &pool_s);
        toggle_2x_eq_r_ctrl(&mut b, &[], &k_w, sign);
        toggle_2x_gt_r_ctrls(&mut b, &[sign], &k_w, aux0);
        if !omit_ms1_mutant {
            b.z_cond(aux0, m_s1);
        }
        let pool_neg = disjoint_pool(&all_wires, &[&r_w, &k_w, &[aux0]]);
        for &q in &k_w { b.cx(aux0, q); }
        b.ttk_ctrl_add(&[aux0], &r_w, &k_w, None, &pool_neg);
        b.inc_dirty(&[aux0], &k_w, None, &pool_neg);
        toggle_2x_eq_r_ctrl(&mut b, &[], &k_w, sign);
        b.zero_test(&[], &k_w, sign, &pool_s);
        b.x(sign);
    }

    // 5.3b: r' == 2:
    //   - 2*k_w == r <=> r' == 2 && q_0 == 1 -> aux0 ^= [2*k_w == r] (k_w already == r/2 = g*u_pos!)
    //   - k_w == 0 && y[ctz(r)-1] == 1 <=> r' == 2 && q_0 == 0 -> set k_w = r/2!
    {
        toggle_2x_eq_r_ctrl(&mut b, &[], &k_w, aux0);
        let pool_k = disjoint_pool(&all_wires, &[&k_w, &[sign]]);
        b.zero_test(&[], &k_w, sign, &pool_k); // sign = [r' == 1] | [r' == 2 && q_0 == 0] (aux0 === 0 whenever sign == 1!)
        let toggle_rp2_q0_0 = |b: &mut Builder| {
            let pool_r = disjoint_pool(&all_wires, &[&r_w, &y[..n - 1], &[sign, aux0]]);
            let pass = |b: &mut Builder| {
                for t in 1..n {
                    b.mcx_dirty(&[sign, r_w[t], y[t - 1]], aux0, &pool_r);
                }
            };
            pass(b);
            b.dec_dirty(&[], &r_w, None, &pool_r);
            pass(b);
            b.inc_dirty(&[], &r_w, None, &pool_r);
        };
        toggle_rp2_q0_0(&mut b);
        for i in 0..n - 1 {
            let pool_m = disjoint_pool(&all_wires, &[&[sign, aux0, r_w[i + 1], k_w[i]]]);
            b.mcx_dirty(&[sign, aux0, r_w[i + 1]], k_w[i], &pool_m);
        }
        toggle_rp2_q0_0(&mut b);
        // Uncompute sign: now k_w == 0 iff r' == 1, and (2*k_w == r && aux0 == 0) iff r' == 2 && q_0 == 0!
        b.zero_test(&[], &k_w, sign, &pool_k);
        b.x(aux0);
        toggle_2x_eq_r_ctrl(&mut b, &[aux0], &k_w, sign);
        b.x(aux0);
    }

    // 5.3c: Hmr(k_w = g * u_pos -> m_gu[0..128]), freeing k_w === 0^128 CLEAN!
    for j in 0..n {
        b.hmr(k_w[j], m_gu[j]);
    }

    // 5.3d: P0a splits y = Z_half_k (255 bits) into (y = q_h [or Q_r if r'=1], k_w = k, sign = 0)!
    let mut sign_mut = sign;
    divide_reduced_624(&mut b, &r_w, &mut y, &mut k_w, &mut sign_mut, true);

    // 5.3e: Compute sign_mut = [k_w == 0] (= is_rp1), reconstruct Q_r = 2*q_h + q_0 in y, uncompute aux0 -> 0!
    {
        let pool_s = disjoint_pool(&all_wires, &[&k_w, &[sign_mut]]);
        b.zero_test(&[], &k_w, sign_mut, &pool_s);
        b.x(sign_mut);
        let pool_y = disjoint_pool(&all_wires, &[&y, &[sign_mut]]);
        b.rot_left(&[sign_mut], &y, 1, &pool_y);
        b.ccx(sign_mut, aux0, y[0]);
        b.ccx(sign_mut, y[0], aux0);
        b.x(sign_mut);
        b.zero_test(&[], &k_w, sign_mut, &pool_s);
    }

    // 5.3f: Restore y[255] = sign_mut (= 0), pack 256-bit Z_k!
    y.push(sign_mut);
    assert_eq!(y.len(), 256);
    pack_reduced_624(&mut b, &r_w, &mut y, &mut k_w, &mut aux0, &all_wires);
    mark_stage("S5_Swap_Hmr_Zk", &mut b.rows, &mut prev_len);

    // ---- STAGE 6a: Compute R_r = (-P * Z_k) mod r (4-Horner using ONLY aux0!) ----
    let h4 = |b: &mut Builder, k_reg: &[u16], y_reg: &[u16], a0: u16| {
        horner_with_wrap(b, None, k_reg, y_reg, &r_w, &prime, a0, &all_wires, None);
    };
    horner_with_wrap_impl(&mut b,None,&k_w,&y,&r_w,&prime,aux0,&all_wires,None,false,false,true);
    mark_stage("S6a_Rr_OvUncomp", &mut b.rows, &mut prev_len);

    // ---- STAGE 6b: signed relay and compressed phase product ----
    {
        let sign_s6 = y[0];
        b.hmr(sign_s6, m_ov);
        // Measure the second bit in place. The same classical slot
        // repays its phase after reconstruction, and both walks borrow
        // the reset wire. The third measurement still uses a copy.
        b.hmr(y[1], m_s6b_sp);
        b.cx(y[2], aux0);
        b.hmr(aux0, m_s6b_sp2);

        let mut r3 = Vec::with_capacity(n + 1);
        r3.extend_from_slice(&k_w);
        r3.push(aux0);
        let loan = disjoint_pool(&all_wires, &[&r_w, &r3, &[sign_s6, y[1]]]);
        let cfg_fwd = crate::point_add::ymask::relay::Relay2n1Cfg {
            n,
            l: r_w.iter().map(|&q| q as i32).collect(),
            r: r3.iter().map(|&q| q as i32).collect(),
            loan: loan.iter().map(|&q| q as i32).collect(),
            sign: Some(sign_s6 as i32),
            back: false,
            all_gcd: true,
            no_prelude: false,
        };
        crate::point_add::ymask::relay::emit_2n1_canonical(&cfg_fwd, &[y[1] as i32], |kind, a, b_ctl, t| match kind {
            0 => b.x(t),
            1 => b.cx(b_ctl, t),
            2 => b.ccx(a, b_ctl, t),
            _ => unreachable!(),
        })
        .expect("S6b_Walk3 emit_2n1_stream");
        mark_stage("S6b_Walk3", &mut b.rows, &mut prev_len);

        if !omit_ms1_mutant {
            b.z_cond(sign_s6, m_s1);
        }
        phase_product_624(&mut b, &r_w, &r3, &m_gu, &all_wires, y[1]);
        mark_stage("S6b_DetailB", &mut b.rows, &mut prev_len);

        let cfg_back = crate::point_add::ymask::relay::Relay2n1Cfg {
            n,
            l: r_w.iter().map(|&q| q as i32).collect(),
            r: r3.iter().map(|&q| q as i32).collect(),
            loan: loan.iter().map(|&q| q as i32).collect(),
            sign: Some(sign_s6 as i32),
            back: true,
            all_gcd: true,
            no_prelude: false,
        };
        crate::point_add::ymask::relay::emit_2n1_canonical(&cfg_back, &[y[1] as i32], |kind, a, b_ctl, t| match kind {
            0 => b.x(t),
            1 => b.cx(b_ctl, t),
            2 => b.ccx(a, b_ctl, t),
            _ => unreachable!(),
        })
        .expect("S6b_Walk4 emit_2n1_stream");
        mark_stage("S6b_Walk4", &mut b.rows, &mut prev_len);

        // For r = 2^t s, s odd, -P = 1 mod 4. Recover the low
        // min(t,2) bits directly before running the inverse Horner.
        let pool = disjoint_pool(&all_wires, &[&k_w, &r_w[..2], &y[..2]]);
        b.x(r_w[0]);
        b.ccx(r_w[0], k_w[0], y[0]);
        b.x(r_w[1]);
        b.mcx_dirty(&[r_w[0], r_w[1], k_w[1]], y[1], &pool);
        b.x(r_w[1]);
        b.x(r_w[0]);
        b.reverse(|b| h4(b, &k_w, &y, aux0));
        repair_pair_624(&mut b, &k_w, &r_w, &y, aux0, &all_wires);

        // Step 5: H_4 forward restores k_w = R_r from k_w === 0; repay ALL 3 phase bits!
        horner_with_wrap_impl(&mut b,None,&k_w,&y,&r_w,&prime,aux0,&all_wires,None,false,false,true);
        if !omit_s6b_phase_mutant {
            b.z_cond(y[0], m_ov);
        }
        if !omit_s6b_sp_phase_mutant {
            b.z_cond(y[1], m_s6b_sp);
        }
        if !omit_s6b_sp2_phase_mutant {
            b.z_cond(y[2], m_s6b_sp2);
        }
        mark_stage("S6b_restore_012", &mut b.rows, &mut prev_len);
    }

    // ---- STAGE 7: Single-clean-wire fused 3-step swap -> 0-fire P2 long-div -> Restore physical lanes (0..624) ----
    {
        three_step_swap_s7a_fused_624(&mut b, &r_w, &k_w, &y, aux0, &all_wires);
        mark_stage("S7a_OvRecomp_Swap", &mut b.rows, &mut prev_len);

        p2_long_div_exact_624(&mut b, &r_w, &mut y, &mut k_w, &mut aux0, &prime, &all_wires);
        mark_stage("S7b_P2_LongDiv", &mut b.rows, &mut prev_len);

        let mut cur_phys = Vec::with_capacity(b_bits + 2 * n + 1);
        cur_phys.extend_from_slice(&r_w);
        cur_phys.extend_from_slice(&y);
        cur_phys.extend_from_slice(&k_w);
        cur_phys.push(aux0);

        let mut tgt_phys = Vec::with_capacity(b_bits + 2 * n + 1);
        tgt_phys.extend_from_slice(r);
        tgt_phys.extend_from_slice(y_in);
        tgt_phys.extend_from_slice(clean);

        emit_perm_swaps(&mut b, &cur_phys, &tgt_phys);
        mark_stage("S7c_PermRestore", &mut b.rows, &mut prev_len);
    }

    (b, sc)
}

/// Clean-room `Q = 625` `Sym-(128, 128)` DIV core (`n = 128`, `B = 256`, `495 Q` live + `130 Q` clean = `625 Q` exact, `max_q <= 624`!).
/// `r`: 128 qubits, `y`: 256 qubits, `clean`: 130 clean `|0>` qubits (`C = 130`), `pass`: 111 dirty passengers (`v_lo[110]` + `sigma[1]`).
/// Uses `131` private classical bits (`bit0..bit0+131`; exact same Hmr count as `emit_div_626`, ZERO extra Hmr!).
/// Domain: `r >= 4` (or `r >= 8` when `s2_y253_spare = true`, exact analytical `P(fail) < 2^{-123}`).
pub fn emit_div_625(r: &[u16], y: &[u16], clean: &[u16], pass: &[u16], bit0: u16) -> (Builder, StageCounts) {
    emit_div_625_impl(r, y, clean, pass, bit0, false, false, false, false, false)
}

pub fn emit_div_625_s2spare(r: &[u16], y: &[u16], clean: &[u16], pass: &[u16], bit0: u16) -> (Builder, StageCounts) {
    emit_div_625_impl(r, y, clean, pass, bit0, true, false, false, false, false)
}

#[allow(clippy::too_many_arguments)]
fn emit_div_625_impl(
    r: &[u16],
    y_in: &[u16],
    clean: &[u16],
    pass: &[u16],
    bit0: u16,
    s2_y253_spare: bool,
    omit_ms1_mutant: bool,
    omit_s6b_phase_mutant: bool,
    omit_s6b_sp_phase_mutant: bool,
    omit_s6b_sp2_phase_mutant: bool,
) -> (Builder, StageCounts) {
    let n = 128usize;
    let b_bits = 256usize;
    assert_eq!(r.len(), n);
    assert_eq!(y_in.len(), b_bits);
    assert_eq!(clean.len(), n + 2); // C = 130!
    assert_eq!(pass.len(), 111);
    let mut lanes = clean.iter().chain(pass).chain(y_in).chain(r).copied().collect::<Vec<_>>();
    lanes.sort_unstable();
    assert!(lanes.iter().copied().eq(0..625u16), "emit_div_625 requires exact bijection onto 0..625");

    let prime = PrimeSpec::secp256k1();
    let mut b = Builder::new();
    b.spare = false;
    b.opt627 = true;
    let mut sc = StageCounts::default();
    let mut mark_stage = |name: &'static str, rows: &[Row], prev: &mut usize| {
        let slice = &rows[*prev..];
        sc.stages.push((name, slice.len(), count_ccx(slice)));
        *prev = rows.len();
    };
    let mut prev_len = 0usize;

    let mut all_wires: Vec<u16> = Vec::with_capacity(625);
    all_wires.extend_from_slice(pass);
    all_wires.extend_from_slice(r);
    all_wires.extend_from_slice(y_in);
    all_wires.extend_from_slice(clean);

    // 131 private classical bits (132 when `s2_y253_spare = true`, domain r >= 8):
    // m_s1 = bit0, m_gu = bit0+1..bit0+129, m_ov = bit0+129, m_s6b_sp = bit0+130, m_s6b_sp2 = bit0+131
    let m_s1: u16 = bit0;
    let m_gu: Vec<u16> = (0..n).map(|j| bit0 + 1 + j as u16).collect();
    let m_ov: u16 = bit0 + 1 + n as u16;
    let m_s6b_sp: u16 = m_ov + 1;
    let m_s6b_sp2: u16 = m_s6b_sp + 1;

    let mut y: Vec<u16> = y_in.to_vec();
    let l_lo: Vec<u16> = r.to_vec();
    let mut r_lo: Vec<u16> = clean[0..n].to_vec();
    let mut l_top: u16 = clean[n];
    let r_top: u16 = clean[n + 1];

    // ---- STAGE 1 (P0a): Y -> (Q_r, R_r) using clean[128] as rotated clean1 -> l_top ----
    p0a_div_in_place(&mut b, &l_lo, &mut y, &mut r_lo, &mut l_top, &all_wires);
    mark_stage("S1_P0a", &b.rows, &mut prev_len);

    // Pop logical y[255] (clean |0> for r >= 2) as `sign` across S2..S5.3e.
    let sign: u16 = y.pop().unwrap();
    assert_eq!(y.len(), 255);

    let mut l: Vec<u16> = Vec::with_capacity(n + 1);
    l.extend_from_slice(&l_lo);
    l.push(l_top);
    let mut r_reg: Vec<u16> = Vec::with_capacity(n + 1);
    r_reg.extend_from_slice(&r_lo);
    r_reg.push(r_top);

    // ---- STAGE 2 (Walk #1): y[254] clean |0> (r >= 4) serves as `fire`; optional y[253] (r >= 8) as `spare` ----
    {
        let fire_s2 = y[254];
        let sp_s2 = if s2_y253_spare { Some(y[253]) } else { None };
        let loan = if let Some(sp) = sp_s2 {
            disjoint_pool(&all_wires, &[&l, &r_reg, &[fire_s2, sign, sp]])
        } else {
            disjoint_pool(&all_wires, &[&l, &r_reg, &[fire_s2, sign]])
        };
        let wcfg = SignedRelayCfg {
            n, l: l.clone(), r: r_reg.clone(), loan, fire: fire_s2, sign,
            back: false, all_gcd: true, no_prelude: false,
            spare_wire: sp_s2,
        };
        relay_walk::emit(&wcfg, &mut b);
    }
    mark_stage("S2_Walk1", &b.rows, &mut prev_len);

    let r_rev: Vec<u16> = (0..=n).map(|i| r_reg[n - i]).collect();
    let l_rev: Vec<u16> = (0..=n).map(|i| l[n - i]).collect();

    let toggle_rp_eq1 = |b: &mut Builder, tgt: u16| {
        let pool = disjoint_pool(&all_wires, &[&r_rev[0..n], &[tgt]]);
        b.zero_test(&[r_rev[0]], &r_rev[1..n], tgt, &pool);
    };
    let toggle_rp_eq2 = |b: &mut Builder, tgt: u16| {
        let mut z = Vec::with_capacity(n - 1);
        z.push(r_rev[0]);
        z.extend_from_slice(&r_rev[2..n]);
        let pool = disjoint_pool(&all_wires, &[&r_rev[0..n], &[tgt]]);
        b.zero_test(&[r_rev[1]], &z, tgt, &pool);
    };
    let toggle_rp_ge3 = |b: &mut Builder, tgt: u16| {
        b.x(tgt);
        toggle_rp_eq1(b, tgt);
        toggle_rp_eq2(b, tgt);
    };
    let negate_lrev_mod_rp_noscratch = |b: &mut Builder, en: u16| {
        for kv in 2..=n {
            let pool_d = disjoint_pool(&all_wires, &[&r_rev[kv - 1..n], &l_rev[kv..=n], &[en]]);
            b.xs(&r_rev[kv..n]);
            let mut cc = Vec::with_capacity(n - kv + 2);
            cc.push(en);
            cc.push(r_rev[kv - 1]);
            cc.extend_from_slice(&r_rev[kv..n]);
            b.dec_dirty(&cc, &l_rev[kv..=n], None, &pool_d);
            b.xs(&r_rev[kv..n]);
        }
        for i in 0..n {
            let pool_s = disjoint_pool(&all_wires, &[&r_rev[i..n], &[en, l_rev[i]]]);
            b.cx(en, l_rev[i]);
            b.zero_test(&[en], &r_rev[i..n], l_rev[i], &pool_s);
        }
        let pool_a = disjoint_pool(&all_wires, &[&r_rev[0..n], &l_rev, &[en]]);
        b.ttk_ctrl_add(&[en], &r_rev[0..n], &l_rev[0..n], Some(l_rev[n]), &pool_a);
        b.inc_dirty(&[en], &l_rev, None, &pool_a);
    };
    let xor_gt_half_rp_noscratch = |b: &mut Builder, en: u16, tgt: u16| {
        let xor_lrev_kfin = |b: &mut Builder| {
            for kv in 2..=n {
                let pool_s = disjoint_pool(&all_wires, &[&r_rev[kv - 1..n], &[en, l_rev[kv], tgt]]);
                b.xs(&r_rev[kv..n]);
                let mut cc = Vec::with_capacity(n - kv + 3);
                cc.push(en);
                cc.push(r_rev[kv - 1]);
                cc.extend_from_slice(&r_rev[kv..n]);
                cc.push(l_rev[kv]);
                b.mcx_dirty(&cc, tgt, &pool_s);
                b.xs(&r_rev[kv..n]);
            }
        };
        b.cx(en, tgt);
        xor_lrev_kfin(b);
        // Subtract floor(r'/2) = r_rev[1..n] (n-1 bits) from l_rev[0..=n] using 1 dirty pad bit d_pad
        // (avoids aliasing en = r_rev[n]): (B - (A + d*2^{n-1})) + d*2^{n-1} === B - A (mod 2^{n+1})!
        let pool_sub = disjoint_pool(&all_wires, &[&r_rev[1..n], &l_rev[0..=n], &[en, tgt]]);
        let d_pad = pool_sub[0];
        let pool_s2 = &pool_sub[1..];
        let mut half_r_pad = Vec::with_capacity(n);
        half_r_pad.extend_from_slice(&r_rev[1..n]);
        half_r_pad.push(d_pad);
        b.ttk_ctrl_sub(&[en], &half_r_pad, &l_rev[0..n], Some(l_rev[n]), pool_s2);
        b.inc_dirty(&[en, d_pad], &l_rev[n - 1..=n], None, pool_s2);
        b.dec_dirty(&[en], &l_rev[0..=n], None, pool_s2);
        xor_lrev_kfin(b);
        b.inc_dirty(&[en], &l_rev[0..=n], None, pool_s2);
        b.dec_dirty(&[en, d_pad], &l_rev[n - 1..=n], None, pool_s2);
        b.ttk_ctrl_add(&[en], &half_r_pad, &l_rev[0..n], Some(l_rev[n]), pool_s2);
    };

    // ---- STAGE 3a: Pack Z_exact = q_h * r' + u_mix into `y[0..255]`, clearing L_rev[0..k_fin] -> 0 ----
    {
        let fire_s3a = y[254]; // clean |0> (Q_r < 2^254 for r >= 4)!
        toggle_rp_ge3(&mut b, fire_s3a);
        b.ccx(fire_s3a, y[0], sign);
        let en_neg = r_rev[n];
        b.ccx(fire_s3a, y[0], en_neg);
        toggle_rp_ge3(&mut b, fire_s3a);
        negate_lrev_mod_rp_noscratch(&mut b, en_neg);
        toggle_rp_ge3(&mut b, fire_s3a);
        b.ccx(fire_s3a, y[0], en_neg);
        xor_gt_half_rp_noscratch(&mut b, fire_s3a, y[0]);
        toggle_rp_ge3(&mut b, fire_s3a);
    }
    {
        let fire_s3a = y[254];
        toggle_rp_eq2(&mut b, fire_s3a);
        b.cx(fire_s3a, l_rev[0]);
        b.ccx(fire_s3a, y[0], l_rev[0]);
        b.ccx(fire_s3a, l_rev[0], y[0]);
        toggle_rp_eq2(&mut b, fire_s3a);
    }
    {
        let fire_s3a = y[254];
        b.x(fire_s3a);
        toggle_rp_eq1(&mut b, fire_s3a);
        // Rotate y[0..254] right by 1 (y[0]==0 when r'>=2 moves to y[253]; y[254]==fire_s3a stays clean!)
        let pool_y = disjoint_pool(&all_wires, &[&y[0..254], &[fire_s3a]]);
        b.rot_right(&[fire_s3a], &y[0..254], 1, &pool_y);
        toggle_rp_eq1(&mut b, fire_s3a);
        b.x(fire_s3a);
    }
    {
        let en = r_rev[n];
        for kv in 1..=9usize {
            let pool_e = disjoint_pool(&all_wires, &[&r_rev[kv - 1..n], &[en]]);
            b.zero_test(&[r_rev[kv - 1]], &r_rev[kv..n], en, &pool_e);
            // r_rev[n-1] === 0 whenever en == 1 (kv <= 9) and every gate on top_clean is en-controlled!
            pack_z_exact_fixed_k(&mut b, en, &r_rev, &l_rev, &y, kv, r_rev[n - 1], &all_wires);
            b.zero_test(&[r_rev[kv - 1]], &r_rev[kv..n], en, &pool_e);
        }
        {
            let pool_e = disjoint_pool(&all_wires, &[&r_rev[9..n], &[en]]);
            b.x(en);
            b.zero_test(&[], &r_rev[9..n], en, &pool_e);
            // y[246] (y[b_bits - 9]) === 0 whenever en == 1 (k_fin >= 10), disjoint from sh_reg[248..255], scratch_c[245], j<245!
            pack_z_exact_dyn_ge10(&mut b, en, &r_rev, &l_rev, &y, y[y.len() - 9], &all_wires);
            b.zero_test(&[], &r_rev[9..n], en, &pool_e);
            b.x(en);
        }
    }
    mark_stage("S3a_Zexact", &b.rows, &mut prev_len);

    // ---- STAGE 3b: Compute W_pos in L_rev[0..k_fin], Hmr(sign_eff -> m_s1), w_flip -> sign, compress l[m_fin]->l[128] ----
    {
        // If r' == 2: l_rev[0] ^= 1 directly (zero fire needed!)
        let mut z2 = Vec::with_capacity(n - 1);
        z2.push(r_rev[0]);
        z2.extend_from_slice(&r_rev[2..n]);
        let pool_eq2 = disjoint_pool(&all_wires, &[&r_rev[0..n], &[l_rev[0]]]);
        b.zero_test(&[r_rev[1]], &z2, l_rev[0], &pool_eq2);

        stage3b_horner_w_preserving_g_625(&mut b, &r_rev, &l_rev, &y, &prime, &all_wires);
    }
    {
        let en_neg = r_rev[n];
        let toggle_en_neg_sign = |b: &mut Builder| {
            b.cx(sign, en_neg);
            let pool1 = disjoint_pool(&all_wires, &[&r_rev[0..n], &[sign, en_neg]]);
            b.zero_test(&[sign, r_rev[0]], &r_rev[1..n], en_neg, &pool1);
            let mut z2 = Vec::with_capacity(n - 1);
            z2.push(r_rev[0]);
            z2.extend_from_slice(&r_rev[2..n]);
            b.zero_test(&[sign, r_rev[1]], &z2, en_neg, &pool1);
        };
        toggle_en_neg_sign(&mut b);
        negate_lrev_mod_rp_noscratch(&mut b, en_neg);
        toggle_en_neg_sign(&mut b);
        b.hmr(sign, m_s1);
    }
    {
        let en_ge3 = r_rev[n];
        toggle_rp_ge3(&mut b, en_ge3);
        xor_gt_half_rp_noscratch(&mut b, en_ge3, sign);
        toggle_rp_ge3(&mut b, en_ge3);
        negate_lrev_mod_rp_noscratch(&mut b, sign);
    }
    // Compress l[m_fin] === 0 out to l[n] (= l[128] === 0 globally clean!) using flag = r_reg[0] (=== 0)!
    {
        let flag = r_reg[0];
        for i in 1..n {
            if i == 1 {
                b.cx(r_reg[1], flag);
            } else {
                let pool_f = disjoint_pool(&all_wires, &[&r_reg[1..=i], &[flag]]);
                b.zero_test(&[r_reg[i]], &r_reg[1..i], flag, &pool_f);
            }
            b.cswap(flag, l[i], l[i + 1]);
        }
        let pool_end = disjoint_pool(&all_wires, &[&r_reg[1..n], &[flag]]);
        b.x(flag);
        b.zero_test(&[], &r_reg[1..n], flag, &pool_end);
    }
    mark_stage("S3b_Wpos", &b.rows, &mut prev_len);

    // Now l[0..n] = [g (0..m_fin) | rev(W_pos) (m_fin..n)], and l[n] === 0 IS GLOBALLY CLEAN `fire`!
    let fire_s34 = l[n];

    // ---- STAGE 3c (`Detail A`): y = Z_exact -> Z_scaled = g * Z_exact ----
    stage3c_g_scale_y_625(&mut b, &l[0..n], &r_reg, &y, fire_s34, &all_wires);
    mark_stage("S3c_DetailA", &b.rows, &mut prev_len);

    // ---- STAGE 4 (Walk #2): 2n+3 = 259-wire Sectored Graded-Relay adjoint (max_q <= 624 EXACT!) ----
    {
        let loan = disjoint_pool(&all_wires, &[&l[0..n], &r_reg, &[fire_s34, sign]]);
        let cfg_2n2 = crate::point_add::ymask::relay::Relay2n2Cfg {
            n,
            l: l[0..n].iter().map(|&q| q as i32).collect(),
            r: r_reg.iter().map(|&q| q as i32).collect(),
            loan: loan.iter().map(|&q| q as i32).collect(),
            fire: fire_s34 as i32,
            sign: Some(sign as i32),
            back: true,
            all_gcd: true,
            no_prelude: true,
        };
        crate::point_add::ymask::relay::emit_2n2_stream(&cfg_2n2, |kind, a, b_ctl, t| match kind {
            0 => b.x(t),
            1 => b.cx(b_ctl, t),
            2 => b.ccx(a, b_ctl, t),
            _ => unreachable!(),
        })
        .expect("S4_Walk2 emit_2n2_stream");
        // Clear initial v_0 = 1 at r_reg[n] (no_prelude = true skips X(r[n]) in relay_2n2).
        b.x(r_reg[n]);
    }
    mark_stage("S4_Walk2", &b.rows, &mut prev_len);

    // Split walk registers for Stages 5–7: r_w = r, k_w = k_pos, aux0 = l[n] = 0, aux1 = r_reg[n] = 0, sign = sign_2!
    let r_w: Vec<u16> = l[0..n].to_vec();
    let mut k_w: Vec<u16> = r_reg[0..n].to_vec();
    let mut aux0: u16 = l[n];
    let mut aux1: u16 = r_reg[n];

    let toggle_2x_eq_r_ctrl = |b: &mut Builder, en: &[u16], reg: &[u16], tgt: u16| {
        let pool = disjoint_pool(&all_wires, &[&r_w, reg, &[tgt], en]);
        for i in 0..n - 1 { b.cx(r_w[i + 1], reg[i]); }
        let mut z = Vec::with_capacity(n + 1);
        z.push(r_w[0]);
        z.extend_from_slice(reg);
        b.zero_test(en, &z, tgt, &pool);
        for i in 0..n - 1 { b.cx(r_w[i + 1], reg[i]); }
    };
    let toggle_2x_gt_r_ctrls = |b: &mut Builder, en: &[u16], reg: &[u16], tgt: u16| {
        let pool = disjoint_pool(&all_wires, &[&r_w, reg, &[tgt], en]);
        let mut cc = Vec::with_capacity(en.len() + 1);
        cc.extend_from_slice(en);
        cc.push(reg[n - 1]);
        b.mcx_dirty(&cc, tgt, &pool);
        b.x(reg[n - 1]);
        b.ttk_gt(&cc, &reg[0..n - 1], &r_w[1..n], tgt, &pool);
        b.x(reg[n - 1]);
    };

    // ---- STAGE 5: Norm k, 3-step swap (saving ONLY is_rp1), recompute is_rp2, Hmr(g*u_pos), P0a, pack Z_k ----
    // 5.1: Normalize k_pos -> k using `aux1` as scratch fire; uncompute sign_2 -> 0!
    {
        let pool = disjoint_pool(&all_wires, &[&r_w, &k_w, &[aux1, aux0, sign]]);
        b.x(aux1);
        b.zero_test(&[], &k_w, aux1, &pool);
        toggle_2x_eq_r_ctrl(&mut b, &[], &k_w, aux1);
        b.ccx(aux1, sign, aux0);
        for &q in &k_w { b.cx(aux0, q); }
        b.ttk_ctrl_add(&[aux0], &r_w, &k_w, None, &pool);
        b.inc_dirty(&[aux0], &k_w, None, &pool);
        b.ccx(aux1, sign, aux0);
        toggle_2x_eq_r_ctrl(&mut b, &[], &k_w, aux1);
        b.zero_test(&[], &k_w, aux1, &pool);
        b.x(aux1);
        toggle_2x_gt_r_ctrls(&mut b, &[], &k_w, sign);
        b.zero_test(&[], &k_w, sign, &pool);
        // Now `sign === 0`, `aux0 === 0`, `aux1 === 0`!
    }

    // 5.2: Save ONLY `sign = is_rp1 = [k == 0]`, run 3-step swap with clean (aux0, aux1),
    //      then recompute `aux1 = is_rp2 = (!sign) & ([k_w == 0] ^ [2*k_w == r])`!
    {
        let pool_k = disjoint_pool(&all_wires, &[&k_w, &[sign]]);
        b.zero_test(&[], &k_w, sign, &pool_k);
        three_step_swap_mod_r(&mut b, &r_w, &k_w, &y, aux0, aux1, &all_wires);
        b.x(sign);
        let pool_z = disjoint_pool(&all_wires, &[&k_w, &[sign, aux1]]);
        b.zero_test(&[sign], &k_w, aux1, &pool_z);
        toggle_2x_eq_r_ctrl(&mut b, &[sign], &k_w, aux1);
        b.x(sign);
    }

    // 5.3a: r' >= 3 (!sign & !aux1) -> aux0 = [r' >= 3] & q_0, Z(aux0, m_s1), negate k_w on aux0
    {
        b.x(sign); b.x(aux1);
        toggle_2x_gt_r_ctrls(&mut b, &[sign, aux1], &k_w, aux0);
        b.x(aux1); b.x(sign);
        if !omit_ms1_mutant {
            b.z_cond(aux0, m_s1);
        }
        let pool_neg = disjoint_pool(&all_wires, &[&r_w, &k_w, &[aux0]]);
        for &q in &k_w { b.cx(aux0, q); }
        b.ttk_ctrl_add(&[aux0], &r_w, &k_w, None, &pool_neg);
        b.inc_dirty(&[aux0], &k_w, None, &pool_neg);
    }

    // 5.3b: r' == 2 (aux1 == 1) -> aux0 ^= aux1 & [k_w != 0], set k_w = r/2 if q_0 == 0,
    //       THEN IMMEDIATELY uncompute `aux1 = [2*k_w == r] -> 0` before Hmr(k_w)!
    {
        let pool_z = disjoint_pool(&all_wires, &[&k_w, &[aux0, aux1]]);
        b.cx(aux1, aux0);
        b.zero_test(&[aux1], &k_w, aux0, &pool_z);
        b.x(aux0);
        for i in 0..n - 1 {
            let pool_m = disjoint_pool(&all_wires, &[&[aux1, aux0, r_w[i + 1], k_w[i]]]);
            b.mcx_dirty(&[aux1, aux0, r_w[i + 1]], k_w[i], &pool_m);
        }
        b.x(aux0);
        // Exact at S5.3b exit: k_w == g*u_pos, so 2*k_w == r <=> r' == 2 === aux1!
        toggle_2x_eq_r_ctrl(&mut b, &[], &k_w, aux1);
        // Now `aux1 === 0` CLEAN!
    }

    // 5.3c: Hmr(k_w = g * u_pos -> m_gu[0..128]), freeing k_w === 0^128 CLEAN!
    for j in 0..n {
        b.hmr(k_w[j], m_gu[j]);
    }

    // 5.3d: P0a splits y = Z_half_k into (y = q_h [or Q_r if r'=1], k_w = k, aux1 = 0)!
    p0a_div_in_place(&mut b, &r_w, &mut y, &mut k_w, &mut aux1, &all_wires);

    // 5.3e: Reconstruct Q_r = 2*q_h + q_0 in `y` when !sign, uncomputing aux0 = q_0 -> 0!
    {
        b.x(sign);
        let pool_y = disjoint_pool(&all_wires, &[&y, &[sign]]);
        b.rot_left(&[sign], &y, 1, &pool_y);
        b.ccx(sign, aux0, y[0]);
        b.ccx(sign, y[0], aux0);
        b.x(sign);
    }

    // 5.3f: Uncompute sign = [k_w == 0] -> 0, restore y[255] = sign, pack 256-bit Z_k!
    {
        let pool_s = disjoint_pool(&all_wires, &[&k_w, &[sign]]);
        b.zero_test(&[], &k_w, sign, &pool_s);
        y.push(sign);
        assert_eq!(y.len(), 256);
        p0a_pack_in_place(&mut b, &r_w, &mut y, &mut k_w, &mut aux0, &all_wires);
    }
    mark_stage("S5_Swap_Hmr_Zk", &b.rows, &mut prev_len);

    // ---- STAGE 6a: Compute R_r = (-P * Z_k) mod r (5-Horner fast path using clean aux0, aux1!) ----
    let wrap_s6a = if five_horner_on() && is_secp_c_naf(&prime) { Some(aux1) } else { None };
    horner_with_wrap(&mut b, None, &k_w, &y, &r_w, &prime, aux0, &all_wires, wrap_s6a);
    mark_stage("S6a_Rr_OvUncomp", &b.rows, &mut prev_len);

    // ---- STAGE 6b: Borrow (y[0], y[1]) [+ y[2] spare when s2_y253_spare (r>=8)] -> Walk #3 + Z(m_s1) + Detail B + Walk #4 ----
    {
        let fire_s6 = y[0];
        let sign_s6 = y[1];
        let spare_s6 = if s2_y253_spare { Some(y[2]) } else { None };
        b.hmr(fire_s6, m_ov);
        b.hmr(sign_s6, m_s6b_sp);
        if let Some(sp) = spare_s6 {
            b.hmr(sp, m_s6b_sp2);
        }

        let mut l3 = Vec::with_capacity(n + 1);
        l3.extend_from_slice(&r_w);
        l3.push(aux0);
        let mut r3 = Vec::with_capacity(n + 1);
        r3.extend_from_slice(&k_w);
        r3.push(aux1);
        let mut excl_s6 = vec![fire_s6, sign_s6];
        if let Some(sp) = spare_s6 { excl_s6.push(sp); }
        let loan = disjoint_pool(&all_wires, &[&l3, &r3, &excl_s6]);
        let wcfg_fwd = SignedRelayCfg {
            n, l: l3.clone(), r: r3.clone(), loan: loan.clone(), fire: fire_s6, sign: sign_s6,
            back: false, all_gcd: true, no_prelude: false,
            spare_wire: spare_s6,
        };
        relay_walk::emit(&wcfg_fwd, &mut b);
        mark_stage("S6b_Walk3", &b.rows, &mut prev_len);

        if !omit_ms1_mutant {
            b.z_cond(sign_s6, m_s1);
        }
        if let Some(sp) = spare_s6 {
            stage6_detail_b_phase_w3(&mut b, &l3, &r3, fire_s6, sp, &m_gu, &all_wires);
        } else {
            stage6_detail_b_phase(&mut b, &l3, &r3, fire_s6, &m_gu, &all_wires);
        }
        mark_stage("S6b_DetailB", &b.rows, &mut prev_len);

        let wcfg_back = SignedRelayCfg {
            n, l: l3, r: r3, loan, fire: fire_s6, sign: sign_s6,
            back: true, all_gcd: true, no_prelude: false,
            spare_wire: spare_s6,
        };
        relay_walk::emit(&wcfg_back, &mut b);
        mark_stage("S6b_Walk4", &b.rows, &mut prev_len);

        let h = |b: &mut Builder| horner_with_wrap(b, None, &k_w, &y, &r_w, &prime, aux0, &all_wires, Some(aux1));

        if s2_y253_spare {
            // S6b_restore_012 (domain-exact: r >= 8) using 5-Horner H_5 (`wrap = Some(aux1)`):
            // (-P) mod 8 === +1 => 2|r: b0 = k_w[0]; 4|r: b1 = k_w[1]; 8|r: b2 = k_w[2]!
            // Step 1: Immediate even-bit restore (5 Toffolis)
            b.x(r_w[0]);
            b.ccx(r_w[0], k_w[0], y[0]);
            b.x(r_w[1]);
            b.ccx(r_w[0], r_w[1], aux0);
            b.ccx(aux0, k_w[1], y[1]);
            b.x(r_w[2]);
            b.ccx(aux0, r_w[2], aux1);
            b.ccx(aux1, k_w[2], y[2]);
            b.ccx(aux0, r_w[2], aux1);
            b.x(r_w[2]);
            b.ccx(r_w[0], r_w[1], aux0);
            b.x(r_w[1]);
            b.x(r_w[0]);

            // Step 2: H_5^-1 leaves:
            //   - 8|r       => k_w === 0
            //   - r=4*m_odd => k_w[0..2] === 0, k_w[2..n] == 2^{-510} * P * b2 mod m_odd (m_odd >= 3)
            //   - r=2*m_odd => k_w[0]    === 0, k_w[1..n] == 2^{-511} * P * (b1 + 2*b2) mod m_odd (m_odd >= 5)
            //   - r odd     => k_w[0..n] == 2^{-512} * P * (b0 + 2*b1 + 4*b2) mod r (r >= 9)
            b.reverse(h);

            // Step 3a: r = 4 * m_odd (!r_w[0] && !r_w[1] && r_w[2]): recover y[2] = b2 & clear k_w[2..n] -> 0
            // Uses `double_mod_odd_clean_fire` (1-ctrl add-back since aux0 is globally clean 0!).
            // After Step 3a, 100% of all `4 | r` states have `k_w === 0` and `(y[0], y[1], y[2]) === (b0, b1, b2)`!
            {
                let pool_y2 = disjoint_pool(&all_wires, &[&k_w[2..n], &[r_w[0], r_w[1], r_w[2], y[2]]]);
                let pool_a1 = disjoint_pool(&all_wires, &[&[r_w[0], r_w[1], r_w[2], y[2], aux1]]);
                b.x(r_w[0]);
                b.x(r_w[1]);
                b.mcx_dirty(&[r_w[0], r_w[1], r_w[2]], y[2], &pool_y2);
                b.zero_test(&[r_w[0], r_w[1], r_w[2]], &k_w[2..n], y[2], &pool_y2);
                b.mcx_dirty(&[r_w[0], r_w[1], r_w[2], y[2]], aux1, &pool_a1);
                b.x(r_w[1]);
                b.x(r_w[0]);
                for _ in 0..254 {
                    double_mod_odd_clean_fire(&mut b, &[aux1], &k_w[2..n], &r_w[2..n], aux0, &all_wires);
                }
                b.reverse(|b| inc_mod_m_ctrl_slice(b, &[aux1], &k_w[2..n], &r_w[2..n], aux0, &all_wires));
                for j in (0..256usize).rev() {
                    double_mod_odd_clean_fire(&mut b, &[aux1], &k_w[2..n], &r_w[2..n], aux0, &all_wires);
                    if matches!(j, 32 | 10 | 4 | 0) {
                        inc_mod_m_ctrl_slice(&mut b, &[aux1], &k_w[2..n], &r_w[2..n], aux0, &all_wires);
                    } else if j == 6 {
                        b.reverse(|b| inc_mod_m_ctrl_slice(b, &[aux1], &k_w[2..n], &r_w[2..n], aux0, &all_wires));
                    }
                }
                b.x(r_w[0]);
                b.x(r_w[1]);
                b.mcx_dirty(&[r_w[0], r_w[1], r_w[2], y[2]], aux1, &pool_a1);
                b.x(r_w[1]);
                b.x(r_w[0]);
            }

            // Step 3b + Step 4 UNIFIED (r = 2*m_odd AND odd r in ONE zero-swap uncontrolled 8-pass ping-pong!):
            //   - aux1 = [!r_w[0] && r_w[1]] (`1` iff r = 2*m_odd, `0` iff odd r or 4|r)
            //   - Right-rotate (r_w, k_w) by 1 on aux1 -> NOW r_w[0] == 1 iff active (odd r OR 2*m_odd),
            //     r_w[0] == 0 iff 4|r (where k_w === 0 is preserved by uncontrolled double_mod_odd_unctrl_step!).
            {
                b.x(r_w[0]);
                b.ccx(r_w[0], r_w[1], aux1);
                b.x(r_w[0]);
                {
                    let pool_rr = disjoint_pool(&all_wires, &[&r_w, &[aux1]]);
                    let pool_rk = disjoint_pool(&all_wires, &[&k_w, &[aux1]]);
                    b.rot_right(&[aux1], &r_w, 1, &pool_rr);
                    b.rot_right(&[aux1], &k_w, 1, &pool_rk);
                }
                let en_act = r_w[0]; // 1 for odd r (aux1=0) AND 2*m_odd (aux1=1); 0 for 4|r!
                // Align odd r from 2^{-512}*P*u -> 2^{-511}*P*u (1 single double on [en_act, !aux1]!)
                b.x(aux1);
                double_mod_odd_clean_fire(&mut b, &[en_act, aux1], &k_w, &r_w, aux0, &all_wires);
                b.x(aux1);

                // Default bits: odd r -> (1, 1, 1) [u=7]; 2*m_odd -> (b0, 1, 1) [u=3]; 4|r -> unchanged!
                b.x(aux1);
                b.ccx(en_act, aux1, y[0]);
                b.x(aux1);
                b.cx(en_act, y[1]);
                b.cx(en_act, y[2]);

                // Track logical wire permutation of (k_cur, fire_cur) — ZERO swap gates inside all 2,047 steps!
                let mut k_cur: Vec<u16> = k_w.clone();
                let mut fire_cur: u16 = aux0;

                let step_fwd_unctrl = |b: &mut Builder, k_c: &mut [u16], f_c: &mut u16| {
                    b.reverse(|b| inc_mod_m_ctrl_slice(b, &[en_act], k_c, &r_w, *f_c, &all_wires));
                    for j in (0..256usize).rev() {
                        double_mod_odd_unctrl_step(b, k_c, &r_w, f_c, &all_wires);
                        if matches!(j, 32 | 10 | 4 | 0) {
                            inc_mod_m_ctrl_slice(b, &[en_act], k_c, &r_w, *f_c, &all_wires);
                        } else if j == 6 {
                            b.reverse(|b| inc_mod_m_ctrl_slice(b, &[en_act], k_c, &r_w, *f_c, &all_wires));
                        }
                    }
                };
                let step_rev_unctrl = |b: &mut Builder, k_c: &mut [u16], f_c: &mut u16| {
                    for j in 0..256usize {
                        if matches!(j, 0 | 4 | 10 | 32) {
                            inc_mod_m_ctrl_slice(b, &[en_act], k_c, &r_w, *f_c, &all_wires);
                        } else if j == 6 {
                            b.reverse(|b| inc_mod_m_ctrl_slice(b, &[en_act], k_c, &r_w, *f_c, &all_wires));
                        }
                        double_mod_odd_unctrl_rev_step(b, k_c, &r_w, f_c, &all_wires);
                    }
                    b.reverse(|b| inc_mod_m_ctrl_slice(b, &[en_act], k_c, &r_w, *f_c, &all_wires));
                };
                let zt_act = |b: &mut Builder, k_c: &[u16], tgt: u16| {
                    let p = disjoint_pool(&all_wires, &[k_c, &[en_act, tgt]]);
                    b.zero_test(&[en_act], k_c, tgt, &p);
                };
                let zt_odd = |b: &mut Builder, k_c: &[u16], tgt: u16| {
                    let p = disjoint_pool(&all_wires, &[k_c, &[en_act, aux1, tgt]]);
                    b.x(aux1);
                    b.zero_test(&[en_act, aux1], k_c, tgt, &p);
                    b.x(aux1);
                };
                let zt_2m = |b: &mut Builder, k_c: &[u16], tgt: u16| {
                    let p = disjoint_pool(&all_wires, &[k_c, &[aux1, tgt]]);
                    b.zero_test(&[aux1], k_c, tgt, &p);
                };

                // Pass 1 (255 uncontrolled doubles): k_cur = 2^{-256}*P*u -> test u == 0
                for _ in 0..255 {
                    double_mod_odd_unctrl_step(&mut b, &mut k_cur, &r_w, &mut fire_cur, &all_wires);
                }
                zt_odd(&mut b, &k_cur, y[0]);
                zt_act(&mut b, &k_cur, y[1]);
                zt_act(&mut b, &k_cur, y[2]);

                // Pass 2: P*(u - 1) -> test u == 1
                step_fwd_unctrl(&mut b, &mut k_cur, &mut fire_cur);
                zt_odd(&mut b, &k_cur, y[1]);
                zt_act(&mut b, &k_cur, y[2]);

                // Pass 3: 2^{-256}*P*(u - 2) -> test u == 2 (completes all 2*m_odd recovery!)
                step_rev_unctrl(&mut b, &mut k_cur, &mut fire_cur);
                zt_odd(&mut b, &k_cur, y[0]);
                zt_2m(&mut b, &k_cur, y[1]);
                zt_odd(&mut b, &k_cur, y[2]);

                // Passes 4..7: ONLY odd r tests u == 3, 4, 5, 6 (2*m_odd ignores -> zero mod-5 collision!)
                step_fwd_unctrl(&mut b, &mut k_cur, &mut fire_cur);
                zt_odd(&mut b, &k_cur, y[2]);

                step_rev_unctrl(&mut b, &mut k_cur, &mut fire_cur);
                zt_odd(&mut b, &k_cur, y[0]);
                zt_odd(&mut b, &k_cur, y[1]);

                step_fwd_unctrl(&mut b, &mut k_cur, &mut fire_cur);
                zt_odd(&mut b, &k_cur, y[1]);

                step_rev_unctrl(&mut b, &mut k_cur, &mut fire_cur);
                zt_odd(&mut b, &k_cur, y[0]);

                // Pass 8: clear 2^{-256}*P*(u - 6) -> 0 for BOTH odd r AND 2*m_odd!
                //   odd r   (en_act & !aux1): u - 6 = +y[0] - 2*(!y[1]) - 4*(!y[2])
                //   2*m_odd (aux1):           u - 6 = +y[1] - 2*(!y[2]) - 4
                let add_um6_uni = |b: &mut Builder, k_c: &[u16], f_c: u16| {
                    // Odd r branch:
                    b.x(aux1);
                    inc_mod_m_ctrl_slice(b, &[en_act, aux1, y[0]], k_c, &r_w, f_c, &all_wires);
                    b.x(y[1]);
                    b.reverse(|b| inc_mod_m_ctrl_slice(b, &[en_act, aux1, y[1]], k_c, &r_w, f_c, &all_wires));
                    b.reverse(|b| inc_mod_m_ctrl_slice(b, &[en_act, aux1, y[1]], k_c, &r_w, f_c, &all_wires));
                    b.x(y[1]);
                    b.x(y[2]);
                    for _ in 0..4 {
                        b.reverse(|b| inc_mod_m_ctrl_slice(b, &[en_act, aux1, y[2]], k_c, &r_w, f_c, &all_wires));
                    }
                    b.x(y[2]);
                    b.x(aux1);
                    // 2*m_odd branch:
                    inc_mod_m_ctrl_slice(b, &[aux1, y[1]], k_c, &r_w, f_c, &all_wires);
                    b.x(y[2]);
                    b.reverse(|b| inc_mod_m_ctrl_slice(b, &[aux1, y[2]], k_c, &r_w, f_c, &all_wires));
                    b.reverse(|b| inc_mod_m_ctrl_slice(b, &[aux1, y[2]], k_c, &r_w, f_c, &all_wires));
                    b.x(y[2]);
                    for _ in 0..4 {
                        b.reverse(|b| inc_mod_m_ctrl_slice(b, &[aux1], k_c, &r_w, f_c, &all_wires));
                    }
                };
                b.reverse(|b| add_um6_uni(b, &k_cur, fire_cur));
                for j in (0..256usize).rev() {
                    double_mod_odd_unctrl_step(&mut b, &mut k_cur, &r_w, &mut fire_cur, &all_wires);
                    if matches!(j, 32 | 10 | 4 | 0) {
                        add_um6_uni(&mut b, &k_cur, fire_cur);
                    } else if j == 6 {
                        b.reverse(|b| add_um6_uni(b, &k_cur, fire_cur));
                    }
                }
                // All 129 wires in (k_w, aux0) are now GUARANTEED |0> on 100% of all r >= 8 ->
                // ZERO un-permute swaps AND ZERO k_w un-rotation needed! Only un-rotate r_w and clear aux1!
                {
                    let pool_rr = disjoint_pool(&all_wires, &[&r_w, &[aux1]]);
                    b.rot_left(&[aux1], &r_w, 1, &pool_rr);
                }
                b.x(r_w[0]);
                b.ccx(r_w[0], r_w[1], aux1);
                b.x(r_w[0]);
            }

            // Step 5: H_5 forward restores k_w = R_r from k_w === 0 on 100% of all r >= 8; repay ALL 3 phase bits!
            h(&mut b);
            if !omit_s6b_phase_mutant {
                b.z_cond(y[0], m_ov);
            }
            if !omit_s6b_sp_phase_mutant {
                b.z_cond(y[1], m_s6b_sp);
            }
            if !omit_s6b_sp2_phase_mutant {
                b.z_cond(y[2], m_s6b_sp2);
            }
            mark_stage("S6b_restore_012", &b.rows, &mut prev_len);
        } else {
            // S6b_restore_01 (domain-exact: r >= 4) using 5-Horner H_5 (`wrap = Some(aux1)`)!
            // Step 1: Even r immediate restore: 2|r => b0 = k_w[0]; 4|r => b1 = k_w[1].
            b.x(r_w[0]);
            b.ccx(r_w[0], k_w[0], y[0]);
            b.x(r_w[1]);
            b.ccx(r_w[0], r_w[1], aux0);
            b.ccx(aux0, k_w[1], y[1]);
            b.ccx(r_w[0], r_w[1], aux0);
            b.x(r_w[1]);
            b.x(r_w[0]);

            // Step 2: H_5^-1 (5-Horner with monotonic 1-ctrl Step 3 & wrap = Some(aux1)):
            //   - 4|r      => k_w == 0, aux0 == 0, aux1 == 0
            //   - r=2*m_od => k_w[0] == 0, k_w[1..n] == 2^{-511} * P * b1 mod m_odd, aux0 == 0, aux1 == 0!
            //   - r odd    => k_w == 2^{-512} * P * (b0 + 2*b1) mod r, aux0 == 0, aux1 == 0!
            b.reverse(h);

            // Step 3: r = 2*m_odd (!r_w[0] && r_w[1]): recover b1 directly into y[1] & clear k_w[1..n] -> 0
            // so k_w === 0, aux0 === 0, aux1 === 0 on 100% of even r before Step 4/5!
            {
                let pool_t = disjoint_pool(&all_wires, &[&k_w, &[r_w[0], r_w[1], y[1]]]);
                b.x(r_w[0]);
                b.ccx(r_w[0], r_w[1], y[1]);
                b.zero_test(&[r_w[0], r_w[1]], &k_w, y[1], &pool_t);
                let pool_a1 = disjoint_pool(&all_wires, &[&[r_w[0], r_w[1], y[1], aux1]]);
                b.mcx_dirty(&[r_w[0], r_w[1], y[1]], aux1, &pool_a1);
                b.x(r_w[0]);
                for _ in 0..255 {
                    double_mod_odd_clean_fire(&mut b, &[aux1], &k_w[1..n], &r_w[1..n], aux0, &all_wires);
                }
                b.reverse(|b| inc_mod_m_ctrl_slice(b, &[aux1], &k_w[1..n], &r_w[1..n], aux0, &all_wires));
                for j in (0..256usize).rev() {
                    double_mod_odd_clean_fire(&mut b, &[aux1], &k_w[1..n], &r_w[1..n], aux0, &all_wires);
                    if matches!(j, 32 | 10 | 4 | 0) {
                        inc_mod_m_ctrl_slice(&mut b, &[aux1], &k_w[1..n], &r_w[1..n], aux0, &all_wires);
                    } else if j == 6 {
                        b.reverse(|b| inc_mod_m_ctrl_slice(b, &[aux1], &k_w[1..n], &r_w[1..n], aux0, &all_wires));
                    }
                }
                b.x(r_w[0]);
                b.mcx_dirty(&[r_w[0], r_w[1], y[1]], aux1, &pool_a1);
                b.x(r_w[0]);
            }

            // Step 4: Odd r (en = r_w[0], even r has k_w === 0!): zero-swap uncontrolled logical-relabel 4-way ping-pong!
            {
                let en = r_w[0];
                let mut k_cur: Vec<u16> = k_w.clone();
                let mut fire_cur: u16 = aux0;
                b.cx(en, y[0]);
                b.cx(en, y[1]);
                for _ in 0..256 {
                    double_mod_odd_unctrl_step(&mut b, &mut k_cur, &r_w, &mut fire_cur, &all_wires);
                }
                {
                    let py0 = disjoint_pool(&all_wires, &[&k_cur, &[en, y[0]]]);
                    let py1 = disjoint_pool(&all_wires, &[&k_cur, &[en, y[1]]]);
                    b.zero_test(&[en], &k_cur, y[0], &py0);
                    b.zero_test(&[en], &k_cur, y[1], &py1);
                }
                b.reverse(|b| inc_mod_m_ctrl_slice(b, &[en], &k_cur, &r_w, fire_cur, &all_wires));
                for j in (0..256usize).rev() {
                    double_mod_odd_unctrl_step(&mut b, &mut k_cur, &r_w, &mut fire_cur, &all_wires);
                    if matches!(j, 32 | 10 | 4 | 0) {
                        inc_mod_m_ctrl_slice(&mut b, &[en], &k_cur, &r_w, fire_cur, &all_wires);
                    } else if j == 6 {
                        b.reverse(|b| inc_mod_m_ctrl_slice(b, &[en], &k_cur, &r_w, fire_cur, &all_wires));
                    }
                }
                {
                    let py1 = disjoint_pool(&all_wires, &[&k_cur, &[en, y[1]]]);
                    b.zero_test(&[en], &k_cur, y[1], &py1);
                }
                for j in 0..256usize {
                    if matches!(j, 0 | 4 | 10 | 32) {
                        inc_mod_m_ctrl_slice(&mut b, &[en], &k_cur, &r_w, fire_cur, &all_wires);
                    } else if j == 6 {
                        b.reverse(|b| inc_mod_m_ctrl_slice(b, &[en], &k_cur, &r_w, fire_cur, &all_wires));
                    }
                    double_mod_odd_unctrl_rev_step(&mut b, &mut k_cur, &r_w, &mut fire_cur, &all_wires);
                }
                b.reverse(|b| inc_mod_m_ctrl_slice(b, &[en], &k_cur, &r_w, fire_cur, &all_wires));
                {
                    let py0 = disjoint_pool(&all_wires, &[&k_cur, &[en, y[0]]]);
                    b.zero_test(&[en], &k_cur, y[0], &py0);
                }
                let add_um2 = |b: &mut Builder, k_c: &[u16], f_c: u16| {
                    inc_mod_m_ctrl_slice(b, &[en, y[0]], k_c, &r_w, f_c, &all_wires);
                    b.x(y[1]);
                    b.reverse(|b| inc_mod_m_ctrl_slice(b, &[en, y[1]], k_c, &r_w, f_c, &all_wires));
                    b.reverse(|b| inc_mod_m_ctrl_slice(b, &[en, y[1]], k_c, &r_w, f_c, &all_wires));
                    b.x(y[1]);
                };
                b.reverse(|b| add_um2(b, &k_cur, fire_cur));
                for j in (0..256usize).rev() {
                    double_mod_odd_unctrl_step(&mut b, &mut k_cur, &r_w, &mut fire_cur, &all_wires);
                    if matches!(j, 32 | 10 | 4 | 0) {
                        add_um2(&mut b, &k_cur, fire_cur);
                    } else if j == 6 {
                        b.reverse(|b| add_um2(b, &k_cur, fire_cur));
                    }
                }
                // All 129 wires in (k_w, aux0) are now GUARANTEED |0> -> 0 un-permute swaps needed!
            }

            // Step 5: H_5 forward restores k_w = R_r from k_w === 0 on 100% of all r >= 4; repay BOTH phase bits!
            h(&mut b);
            if !omit_s6b_phase_mutant {
                b.z_cond(y[0], m_ov);
            }
            if !omit_s6b_sp_phase_mutant {
                b.z_cond(y[1], m_s6b_sp);
            }
            mark_stage("S6b_restore_01", &b.rows, &mut prev_len);
        }
    }

    // ---- STAGE 7: Fused 3-step swap -> P2 long-div -> Restore physical lanes (0..625) ----
    {
        if B4_09_FUSED_CTZ_SWAP {
            three_step_swap_s7a_fused(&mut b, &r_w, &k_w, &y, aux0, aux1, &prime, &all_wires);
        } else {
            three_step_swap_mod_r(&mut b, &r_w, &k_w, &y, aux0, aux1, &all_wires);
        }
        mark_stage("S7a_OvRecomp_Swap", &b.rows, &mut prev_len);

        p2_long_div_exact(&mut b, &r_w, &mut y, &mut k_w, &mut aux0, aux1, &prime, &all_wires);
        mark_stage("S7b_P2_LongDiv", &b.rows, &mut prev_len);

        let mut cur_phys = Vec::with_capacity(b_bits + 2 * n + 2);
        cur_phys.extend_from_slice(&r_w);
        cur_phys.extend_from_slice(&y);
        cur_phys.extend_from_slice(&k_w);
        cur_phys.push(aux0);
        cur_phys.push(aux1);

        let mut tgt_phys = Vec::with_capacity(b_bits + 2 * n + 2);
        tgt_phys.extend_from_slice(r);
        tgt_phys.extend_from_slice(y_in);
        tgt_phys.extend_from_slice(clean);

        emit_perm_swaps(&mut b, &cur_phys, &tgt_phys);
        mark_stage("S7c_PermRestore", &b.rows, &mut prev_len);
    }

    (b, sc)
}

/// Clean-room `ITEM 4` DIV core (`n = 129`, `B = 256`, `495 Q` live + `133 Q` clean = `628 Q` exact!).
/// `r`: 129 qubits, `y`: 256 qubits, `clean`: 133 clean `|0>` qubits, `pass`: 110 dirty passengers (v_pass[109] + sigma[1]).
pub fn emit_item4(r: &[u16], y: &[u16], clean: &[u16], pass: &[u16], bit0: u16) -> (Builder, StageCounts) {
    assert_eq!(r.len(), 129);
    assert_eq!(y.len(), 256);
    assert!(matches!(clean.len(), 132 | 133));
    let cfg = DivCoreCfg {
        n: 129,
        prime: PrimeSpec::secp256k1(),
        r: r.to_vec(),
        y: y.to_vec(),
        clean: clean.to_vec(),
        pass: pass.to_vec(),
        bit0,
        op0_hmr: None,
    };
    emit_div_core(&cfg)
}

/// Clean-room `ITEM 12` DIV core (`n = 127`, `B = 256`, op-0 `Hmr(q112 -> b=11869)` reduces live `497 -> 496 Q` + `131 Q` clean = `627 Q` exact!).
/// `q112` MUST be `clean[0]` (enters holding arbitrary bit `x_112`, reset to `|0>` by op-0 `Hmr(q112 -> b=11869)`, exits at `|0>`!).
/// `clean[1..131]` enter clean `|0>` and exit clean `|0>`.
pub fn emit_item12(r: &[u16], y: &[u16], clean: &[u16], pass: &[u16], q112: u16, bit0: u16) -> (Builder, StageCounts) {
    item12_impl(r, y, clean, pass, q112, bit0, false)
}
/// With spare=true, q627 must be clean and independent on entry. Restored before exit.
pub(crate) fn item12_impl(r: &[u16], y: &[u16], clean: &[u16], pass: &[u16], q112: u16, bit0: u16, spare: bool) -> (Builder, StageCounts) {
    assert_eq!(r.len(), 127);
    assert_eq!(y.len(), 256);
    assert_eq!(clean.len(), 131);
    assert!(clean.contains(&q112), "ITEM 12 requires q112 ({}) to be one of the 131 clean wires after op-0 Hmr", q112);
    let cfg = DivCoreCfg {
        n: 127,
        prime: PrimeSpec::secp256k1(),
        r: r.to_vec(),
        y: y.to_vec(),
        clean: clean.to_vec(),
        pass: pass.to_vec(),
        bit0,
        op0_hmr: Some((q112, 11869)),
    };
    div_impl(&cfg, spare)
}
/// Explicit 627Q exact-ov ITEM 12 entrypoint (enables `opt627 = true` strictly for 627Q; leaves all 628Q calls unchanged).
pub(crate) fn item12_impl_627(r: &[u16], y: &[u16], clean: &[u16], pass: &[u16], q112: u16, bit0: u16) -> (Builder, StageCounts) {
    assert_eq!(r.len(), 127);
    assert_eq!(y.len(), 256);
    assert_eq!(clean.len(), 131);
    assert!(clean.contains(&q112), "ITEM 12 627Q requires q112 ({}) in clean", q112);
    let cfg = DivCoreCfg {
        n: 127,
        prime: PrimeSpec::secp256k1(),
        r: r.to_vec(),
        y: y.to_vec(),
        clean: clean.to_vec(),
        pass: pass.to_vec(),
        bit0,
        op0_hmr: Some((q112, 11869)),
    };
    div_impl_inner(&cfg, false, true, false, false)
}
#[cfg(test)]
pub(crate) fn item12_impl_627_s6b_sp_mutant(r: &[u16], y: &[u16], clean: &[u16], pass: &[u16], q112: u16, bit0: u16) -> (Builder, StageCounts) {
    assert_eq!(r.len(), 127);
    assert_eq!(y.len(), 256);
    assert_eq!(clean.len(), 131);
    assert!(clean.contains(&q112));
    let cfg = DivCoreCfg {
        n: 127,
        prime: PrimeSpec::secp256k1(),
        r: r.to_vec(),
        y: y.to_vec(),
        clean: clean.to_vec(),
        pass: pass.to_vec(),
        bit0,
        op0_hmr: Some((q112, 11869)),
    };
    div_impl_inner(&cfg, false, true, false, true)
}

// =========================================================================
// 8. STOCK SIMULATOR VERIFICATION SUITE (UNIT + SMALL EXHAUSTIVE + PROD I4/I12)
// =========================================================================

#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    use crate::point_add::{post_pass, row_to_op};
    use crate::sim::Simulator;
    use ruint::aliases::U256;
    use sha3::digest::{ExtendableOutput, Update, XofReader};
    use sha3::Shake256;

    const SECP_P: U256 = U256::from_limbs([
        0xFFFFFFFEFFFFFC2Fu64,
        0xFFFFFFFFFFFFFFFFu64,
        0xFFFFFFFFFFFFFFFFu64,
        0xFFFFFFFFFFFFFFFFu64,
    ]);

    fn make_xof(seed: u64) -> impl XofReader {
        let mut h = Shake256::default();
        h.update(b"t125-q628-p0b-sim-");
        h.update(&seed.to_le_bytes());
        h.finalize_xof()
    }

    fn splitmix64(state: &mut u64) -> u64 {
        *state = state.wrapping_add(0x9E3779B97F4A7C15);
        let mut z = *state;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58476D1CE4E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D049BB133111EB);
        z ^ (z >> 31)
    }

    fn mod_pow_u128(mut base: u128, mut exp: u128, m: u128) -> u128 {
        let mut res = 1u128;
        base %= m;
        while exp > 0 {
            if exp & 1 == 1 { res = (res * base) % m; }
            base = (base * base) % m;
            exp >>= 1;
        }
        res
    }

    fn secp_mul(a: U256, b: U256) -> U256 {
        a.mul_mod(b, SECP_P)
    }

    fn secp_inv(a: U256) -> U256 {
        // a^{p - 2} mod p
        let exp = SECP_P - U256::from(2u64);
        let mut res = U256::from(1u64);
        let mut base = a % SECP_P;
        for bit in 0..256 {
            if exp.bit(bit) {
                res = secp_mul(res, base);
            }
            base = secp_mul(base, base);
        }
        res
    }

    fn max_phys_q(rows: &[Row]) -> usize {
        let mut mq = 0usize;
        for &r in rows {
            let nq = match r[0] { 13 => 3, 8 | 9 => 2, 6 | 7 | 12 => 1, _ => 0 };
            for i in 1..=nq {
                mq = mq.max(r[i] as usize + 1);
            }
        }
        mq
    }

    fn run_rows_batch(
        rows: &[Row],
        width: usize,
        num_bits: usize,
        init_qubits: &[u64],
        coin_seed: u64,
    ) -> (Vec<u64>, Vec<u64>, u64, u64, u64) {
        let mut xof = make_xof(coin_seed);
        let mut sim = Simulator::new(width, num_bits, &mut xof);
        for (q, &v) in init_qubits.iter().enumerate() {
            sim.qubits[q] = v;
        }
        let mut buf: Vec<crate::circuit::Op> = Vec::with_capacity(65536);
        for chunk in rows.chunks(65536) {
            buf.clear();
            for &r in chunk {
                buf.push(row_to_op(r));
            }
            sim.apply_iter(buf.iter());
        }
        (sim.qubits, sim.bits, sim.phase, sim.stats.toffoli_gates, sim.stats.clifford_gates)
    }

    /// Run `post_pass::RECIPE` chunk-by-chunk (20-25M rows per chunk, matching `build_final`) at an explicit width,
    /// parallelized cleanly across up to `max_threads` worker threads (preserving exact deterministic chunk order).
    pub(crate) fn run_post_pass_width(rows: &[Row], width: usize) -> Vec<Row> {
        let r8: Vec<post_pass::R8> = rows.iter().map(|&r| post_pass::R8(r)).collect();
        let cut = post_pass::cuts(&r8);
        drop(r8);
        let nc = cut.len() - 1;
        if nc <= 1 {
            return post_pass::run_chunk_width(rows.to_vec(), post_pass::RECIPE, width);
        }
        let threads = std::thread::available_parallelism().map(|n| n.get()).unwrap_or(1).min(6).min(nc);
        let outs: Vec<std::sync::Mutex<Option<Vec<Row>>>> = (0..nc).map(|_| std::sync::Mutex::new(None)).collect();
        let next = std::sync::atomic::AtomicUsize::new(0);
        let work = || loop {
            let i = next.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
            if i >= nc { break; }
            let chunk: Vec<Row> = rows[cut[i]..cut[i + 1]].to_vec();
            let o = post_pass::run_chunk_width(chunk, post_pass::RECIPE, width);
            *outs[i].lock().unwrap() = Some(o);
        };
        std::thread::scope(|sc| {
            for _ in 1..threads {
                let _ = std::thread::Builder::new().stack_size(64 << 20).spawn_scoped(sc, &work);
            }
            work();
        });
        let total: usize = outs.iter().map(|m| m.lock().unwrap().as_ref().unwrap().len()).sum();
        let mut out = Vec::with_capacity(total);
        for m in outs {
            out.extend_from_slice(&m.into_inner().unwrap().unwrap());
        }
        out
    }

    fn check_literal_gate_set(rows: &[Row]) {
        for (idx, &r) in rows.iter().enumerate() {
            assert!(
                matches!(r[0], 6 | 7 | 8 | 12 | 13),
                "RAW row {} has disallowed kind {} (must be in {{6=X, 7=Z, 8=CX, 12=Hmr, 13=CCX}})",
                idx, r[0]
            );
        }
    }

    #[test]
    fn test_primitives_small() {
        // 1. Test p0a_div_in_place + p0a_pack_in_place exact round-trip (n=6, B=12)
        let n = 6usize;
        let b_bits = 12usize;
        let width = 36usize;
        let all_wires: Vec<u16> = (0..width as u16).collect();
        let div: Vec<u16> = (0..n as u16).collect();
        let lo0: Vec<u16> = (n as u16..(n + b_bits) as u16).collect();
        let hi0: Vec<u16> = ((n + b_bits) as u16..(2 * n + b_bits) as u16).collect();
        let clean0: u16 = (2 * n + b_bits) as u16;
        let dirty0: Vec<u16> = ((2 * n + b_bits + 1) as u16..width as u16).collect();

        let mut b = Builder::new();
        let mut lo = lo0.clone();
        let mut hi = hi0.clone();
        let mut cl = clean0;
        p0a_div_in_place(&mut b, &div, &mut lo, &mut hi, &mut cl, &all_wires);
        let lo_mid = lo.clone();
        let hi_mid = hi.clone();
        let cl_mid = cl;
        // Pack back!
        p0a_pack_in_place(&mut b, &div, &mut lo, &mut hi, &mut cl, &all_wires);
        assert_eq!(lo, lo0);
        assert_eq!(hi, hi0);
        assert_eq!(cl, clean0);
        check_literal_gate_set(&b.rows);

        // Verify div+pack roundtrip on 64 inputs (including r=1, r=63, Y=0, Y=4092)
        let mut init = vec![0u64; width];
        let mut rng = 0x1234_5678_9ABC_DEF0u64;
        for lane in 0..64usize {
            let r_val = if lane == 0 { 1 } else if lane == 1 { 63 } else { (splitmix64(&mut rng) % 63 + 1) as u64 };
            let y_val = if lane == 0 { 0 } else if lane == 1 { 4092 } else { (splitmix64(&mut rng) % 4093) as u64 };
            for i in 0..n { if (r_val >> i) & 1 != 0 { init[div[i] as usize] |= 1u64 << lane; } }
            for i in 0..b_bits { if (y_val >> i) & 1 != 0 { init[lo0[i] as usize] |= 1u64 << lane; } }
            for &d in &dirty0 { if splitmix64(&mut rng) & 1 != 0 { init[d as usize] |= 1u64 << lane; } }
        }
        let (out_q, _, phase, _, _) = run_rows_batch(&b.rows, width, 16, &init, 1);
        assert_eq!(phase, 0);
        assert_eq!(out_q, init, "p0a_div + p0a_pack roundtrip failed!");
        let _ = (lo_mid, hi_mid, cl_mid);

        // 2. Test horner_neg_p_mod_m_clean_acc for ALL odd AND even M in 1..64 at P = 4093
        {
            let mut b = Builder::new();
            let en = (2 * n + b_bits + 1) as u16;
            let fire = clean0;
            horner_neg_p_mod_m_clean_acc(&mut b, Some(en), &hi0, &lo0, &div, &PrimeSpec::small_p4093(), fire, &all_wires);
            check_literal_gate_set(&b.rows);
            let mut init = vec![0u64; width];
            let mut exp_acc = [0u64; 64];
            for lane in 0..64usize {
                let en_v = if lane < 60 { 1 } else { 0 };
                let m_val = ((lane % 63) + 1) as u64;
                let x_val = (splitmix64(&mut rng) % 4096) as u64;
                if en_v == 1 { init[en as usize] |= 1u64 << lane; }
                for i in 0..n { if (m_val >> i) & 1 != 0 { init[div[i] as usize] |= 1u64 << lane; } }
                for i in 0..b_bits { if (x_val >> i) & 1 != 0 { init[lo0[i] as usize] |= 1u64 << lane; } }
                // Poison hi0 when en == 0 to verify Iron Law!
                let acc_in = if en_v == 0 { splitmix64(&mut rng) & 63 } else { 0 };
                for i in 0..n { if (acc_in >> i) & 1 != 0 { init[hi0[i] as usize] |= 1u64 << lane; } }
                exp_acc[lane] = if en_v == 1 {
                    let v = ((-4093i64 * (x_val as i64)).rem_euclid(m_val as i64)) as u64;
                    v
                } else {
                    acc_in
                };
            }
            let (out_q, _, phase, _, _) = run_rows_batch(&b.rows, width, 16, &init, 2);
            assert_eq!(phase, 0);
            assert_eq!(out_q[fire as usize], 0, "horner fire dirty");
            for lane in 0..64usize {
                let mut got = 0u64;
                for i in 0..n { if (out_q[hi0[i] as usize] >> lane) & 1 != 0 { got |= 1 << i; } }
                assert_eq!(got, exp_acc[lane], "horner mismatch on lane {}", lane);
            }
        }

        // 3. Test three_step_swap_mod_r across ALL ctz(r) in 0..6 (odd, 2, 4, 8, 16, 32, 63, ...)
        {
            let mut b = Builder::new();
            let aux0 = clean0;
            let fire = (2 * n + b_bits + 1) as u16;
            three_step_swap_mod_r(&mut b, &div, &hi0, &lo0, aux0, fire, &all_wires);
            check_literal_gate_set(&b.rows);
            let mut init = vec![0u64; width];
            let mut exp_a = [0u64; 64];
            let mut exp_y = [0u64; 64];
            for lane in 0..64usize {
                let r_val = ((lane % 63) + 1) as u64;
                let a_val = splitmix64(&mut rng) % r_val;
                let b_val = splitmix64(&mut rng) % r_val;
                let q_max = (4095 - 2 * r_val) / r_val;
                let q_val = splitmix64(&mut rng) % (q_max + 1);
                let y_in = q_val * r_val + a_val;
                for i in 0..n { if (r_val >> i) & 1 != 0 { init[div[i] as usize] |= 1u64 << lane; } }
                for i in 0..n { if (b_val >> i) & 1 != 0 { init[hi0[i] as usize] |= 1u64 << lane; } }
                for i in 0..b_bits { if (y_in >> i) & 1 != 0 { init[lo0[i] as usize] |= 1u64 << lane; } }
                exp_a[lane] = a_val;
                exp_y[lane] = q_val * r_val + b_val;
            }
            let (out_q, _, phase, _, _) = run_rows_batch(&b.rows, width, 16, &init, 3);
            assert_eq!(phase, 0);
            assert_eq!(out_q[aux0 as usize], 0);
            assert_eq!(out_q[fire as usize], 0);
            for lane in 0..64usize {
                let mut got_a = 0u64;
                let mut got_y = 0u64;
                for i in 0..n { if (out_q[hi0[i] as usize] >> lane) & 1 != 0 { got_a |= 1 << i; } }
                for i in 0..b_bits { if (out_q[lo0[i] as usize] >> lane) & 1 != 0 { got_y |= 1 << i; } }
                assert_eq!((got_a, got_y), (exp_a[lane], exp_y[lane]), "3-step swap mismatch lane {}", lane);
            }
        }

        // 4. Test toggle_ov_predicate BOTH Branch 1 (B=12, n=6) AND Branch 2 (B=10, n=6 -> B - n = n - 2, mirror of ITEM 4!)
        for (b_ov, p_ov, c_naf_ov) in [
            (12usize, 4093u64, vec![(0usize, false), (1usize, false)]),
            (10usize, 1021u64, vec![(0usize, false), (1usize, false)]),
        ] {
            let spec = PrimeSpec { b_bits: b_ov, c_naf: c_naf_ov };
            let r_w: Vec<u16> = (0..n as u16).collect();
            let y_w: Vec<u16> = (n as u16..(n + b_ov) as u16).collect();
            let k_w: Vec<u16> = ((n + b_ov) as u16..(2 * n + b_ov) as u16).collect();
            let base = (2 * n + b_ov) as u16;
            let (ov_tgt, aux0, aux1, sign) = (base, base + 1, base + 2, base + 3);
            let w_ov = (base + 20) as usize;
            let all_ov: Vec<u16> = (0..w_ov as u16).collect();
            let mut b = Builder::new();
            toggle_ov_predicate(&mut b, &r_w, &k_w, &y_w, ov_tgt, aux0, aux1, sign, &spec, &all_ov);
            check_literal_gate_set(&b.rows);

            let mut init = vec![0u64; w_ov];
            let mut exp_ov = 0u64;
            for lane in 0..64usize {
                // Force mix of ov=0 and ov=1 including Z_k >= 2^{n-1} (bit 5 == 1) and Z_k < 2^{n-1}!
                let r_val = if lane < 16 { 63 - (lane as u64 % 8) } else { ((lane % 63) + 1) as u64 };
                let y_orig = if lane < 32 { p_ov - 1 - (lane as u64 % 5) } else { splitmix64(&mut rng) % p_ov };
                let q_r = y_orig / r_val;
                let r_r = y_orig % r_val;
                let k_val = ((-(y_orig as i64)) * (mod_pow_u128(p_ov as u128, 1, r_val as u128) as i64)).rem_euclid(r_val as i64);
                // Compute true k = (-Y * P^-1) mod r
                let mut k_true = 0u64;
                for cand in 0..r_val {
                    if (y_orig + cand * p_ov) % r_val == 0 { k_true = cand; break; }
                }
                let _ = k_val;
                let full = q_r * r_val + k_true;
                let z_k = full & ((1u64 << b_ov) - 1);
                let ov = full >> b_ov;
                assert!(ov <= 1);
                if ov == 1 { exp_ov |= 1u64 << lane; }
                for i in 0..n { if (r_val >> i) & 1 != 0 { init[r_w[i] as usize] |= 1u64 << lane; } }
                for i in 0..n { if (r_r >> i) & 1 != 0 { init[k_w[i] as usize] |= 1u64 << lane; } }
                for i in 0..b_ov { if (z_k >> i) & 1 != 0 { init[y_w[i] as usize] |= 1u64 << lane; } }
            }
            let (out_q, _, phase, _, _) = run_rows_batch(&b.rows, w_ov, 16, &init, 4);
            assert_eq!(phase, 0);
            assert_eq!(out_q[ov_tgt as usize], exp_ov, "toggle_ov_predicate B={} failed! got={:016x} exp={:016x}", b_ov, out_q[ov_tgt as usize], exp_ov);
            assert_eq!(out_q[aux0 as usize], 0);
            assert_eq!(out_q[aux1 as usize], 0);
            assert_eq!(out_q[sign as usize], 0);
            for i in 0..n { assert_eq!(out_q[r_w[i] as usize], init[r_w[i] as usize]); }
            for i in 0..n { assert_eq!(out_q[k_w[i] as usize], init[k_w[i] as usize]); }
            for i in 0..b_ov { assert_eq!(out_q[y_w[i] as usize], init[y_w[i] as usize]); }
        }
        eprintln!("test_primitives_small: ALL PASS (P0a roundtrip, Horner odd+even, 3-step swap, toggle_ov B=12 & tight B=10)!");
    }

    #[test]
    fn test_div_core_small_exhaustive() {
        // Test FULL 7-stage DIV core at n=6, B=12, P=4093 on stock Simulator (BOTH RAW AND post_pass)
        // across ALL adversarial edges + random batches x 16 coin trajectories!
        let n = 6usize;
        let b_bits = 12usize;
        let p_val = 4093u64;
        let pass_len = 16usize;
        let width = pass_len + n + b_bits + (n + 4); // 16 + 6 + 12 + 10 = 44 Q!
        let pass: Vec<u16> = (0..pass_len as u16).collect();
        let r_reg: Vec<u16> = (pass_len as u16..(pass_len + n) as u16).collect();
        let y_reg: Vec<u16> = ((pass_len + n) as u16..(pass_len + n + b_bits) as u16).collect();
        let clean: Vec<u16> = ((pass_len + n + b_bits) as u16..width as u16).collect();

        // Test BOTH without op-0 Hmr AND with op-0 Hmr on clean[0]!
        for with_op0 in [false, true] {
            let op0_bit = 100u16;
            let cfg = DivCoreCfg {
                n,
                prime: PrimeSpec::small_p4093(),
                r: r_reg.clone(),
                y: y_reg.clone(),
                clean: clean.clone(),
                pass: pass.clone(),
                bit0: 0,
                op0_hmr: if with_op0 { Some((clean[0], op0_bit)) } else { None },
            };
            let (b, sc) = emit_div_core(&cfg);
            check_literal_gate_set(&b.rows);
            let raw_q = max_phys_q(&b.rows);
            assert!(raw_q <= width, "RAW Q {} > width {}", raw_q, width);

            let post_rows = run_post_pass_width(&b.rows, width);
            let post_q = max_phys_q(&post_rows);
            assert!(post_q <= width, "POST Q {} > width {}", post_q, width);
            eprintln!(
                "n=6 (op0={}): RAW {} rows ({} CCX, Q={}) -> POST {} rows ({} CCX, Q={})",
                with_op0, b.rows.len(), count_ccx(&b.rows), raw_q,
                post_rows.len(), count_ccx(&post_rows), post_q
            );
            for (name, nr, nc) in &sc.stages {
                eprintln!("  stage {:<20} {:>8} rows  {:>8} CCX", name, nr, nc);
            }

            // Build 4 batches of 64 cases = 256 cases covering EVERY edge case:
            // r=1..63, r'=1, r'=2 (q_0=0,1), r'=3, g=1,2,3,6,r, Y=0,1,4092, ctz(r) in {0..5}, ov=0 & ov=1!
            let mut cases: Vec<(u64, u64)> = Vec::new();
            // Edge batch 1: r'=1 (r|Y), r'=2 (both q_0=0 & q_0=1!), r'=3, Y=0, Y=1, Y=P-1!
            for r in 1..=63u64 {
                cases.push((r, p_val - 1));
            }
            cases.push((1, 0));
            cases.push((1, 1));
            cases.push((63, 0));
            cases.push((63, 1));
            cases.push((62, 0));
            cases.push((62, 31));  // r'=2, q_0=0!
            cases.push((62, 93));  // r'=2, q_0=1!
            cases.push((62, 155)); // r'=2, q_0=0!
            cases.push((2, 1));    // r'=2, q_0=0!
            cases.push((2, 3));    // r'=2, q_0=1!
            cases.push((4, 2));    // r'=2, g=2, q_0=0!
            cases.push((4, 6));    // r'=2, g=2, q_0=1!
            cases.push((6, 2));    // r'=3, g=2
            cases.push((6, 4));    // r'=3, g=2
            cases.push((6, 3));    // r'=2, g=3, q_0=0!
            cases.push((6, 9));    // r'=2, g=3, q_0=1!
            cases.push((14, 7));   // r'=2, g=7, q_0=0!
            cases.push((14, 21));  // r'=2, g=7, q_0=1!
            cases.push((14, 14));  // r'=1, g=14
            cases.push((32, 16));  // r'=2, ctz=5, q_0=0
            cases.push((32, 48));  // r'=2, ctz=5, q_0=1
            cases.push((32, 1));   // ctz=5, g=1
            cases.push((48, 3));   // ctz=4, g=3
            cases.push((56, 7));   // ctz=3, g=7
            cases.push((60, 12));  // ctz=2, g=12
            cases.push((63, 63));  // r'=1, g=63
            cases.push((63, 21));  // r'=3, g=21
            let mut rng = 0xCAFE_BABE_1337_0001u64;
            while cases.len() < 256 {
                let r = (splitmix64(&mut rng) % 63) + 1;
                let y = splitmix64(&mut rng) % p_val;
                cases.push((r, y));
            }

            for (bi, batch) in cases.chunks(64).enumerate() {
                let mut init = vec![0u64; width];
                let mut exp_l = [0u64; 64];
                let mut op0_in_mask = 0u64;
                for (lane, &(r_v, y_v)) in batch.iter().enumerate() {
                    let r_inv = mod_pow_u128(r_v as u128, (p_val - 2) as u128, p_val as u128) as u64;
                    exp_l[lane] = ((y_v as u128 * r_inv as u128) % p_val as u128) as u64;
                    for i in 0..n { if (r_v >> i) & 1 != 0 { init[r_reg[i] as usize] |= 1u64 << lane; } }
                    for i in 0..b_bits { if (y_v >> i) & 1 != 0 { init[y_reg[i] as usize] |= 1u64 << lane; } }
                    // Poison ALL dirty passengers!
                    for &p in &pass { if splitmix64(&mut rng) & 1 != 0 { init[p as usize] |= 1u64 << lane; } }
                    if with_op0 && (splitmix64(&mut rng) & 1 != 0) {
                        init[clean[0] as usize] |= 1u64 << lane;
                        op0_in_mask |= 1u64 << lane;
                    }
                }
                for (stream_name, stream) in [("RAW", &b.rows), ("POST", &post_rows)] {
                    for coin in 0..16u64 {
                        let (out_q, out_b, phase, _, _) = run_rows_batch(stream, width, 65535, &init, 1000 + coin * 17 + bi as u64);
                        // Check passengers, r, clean, and value BEFORE phase so any value bug is visible!
                        for &p in &pass {
                            assert_eq!(out_q[p as usize], init[p as usize], "PASSENGER CORRUPT q={} {} b={} c={}", p, stream_name, bi, coin);
                        }
                        for &rq in &r_reg {
                            assert_eq!(out_q[rq as usize], init[rq as usize], "R CORRUPT q={} {} b={} c={}", rq, stream_name, bi, coin);
                        }
                        for &cq in &clean {
                            assert_eq!(out_q[cq as usize], 0, "CLEAN LEAK q={} {} b={} c={}", cq, stream_name, bi, coin);
                        }
                        for (lane, &(r_v, y_v)) in batch.iter().enumerate() {
                            let mut got_l = 0u64;
                            for i in 0..b_bits { if (out_q[y_reg[i] as usize] >> lane) & 1 != 0 { got_l |= 1 << i; } }
                            assert_eq!(
                                got_l, exp_l[lane],
                                "VALUE FAIL op0={} {} b={} c={} lane={} (r={}, Y={}): got={} exp={}",
                                with_op0, stream_name, bi, coin, lane, r_v, y_v, got_l, exp_l[lane]
                            );
                        }
                        // Expected phase: 0 (or b_{op0_bit} & op0_in_mask when with_op0!)
                        let exp_phase = if with_op0 { out_b[op0_bit as usize] & op0_in_mask } else { 0u64 };
                        assert_eq!(
                            phase, exp_phase,
                            "PHASE FAIL op0={} {} batch={} coin={}: got={:016x} exp={:016x}",
                            with_op0, stream_name, bi, coin, phase, exp_phase
                        );
                    }
                }
            }
        }
        eprintln!("test_div_core_small_exhaustive: 256 cases x 16 coins x RAW+POST x (no-op0 + op0) = 16,384/16,384 PASS (0 val/anc/pass/phase errors)!");
    }

    /// Medium-width test (`n=24, B=48` and tight `n=25, B=48` mirror of ITEM 4!) at prime P = 2^48 - 59.
    /// Exercises 100% of ALL production `n > 16` dynamic paths:
    ///   - `pack_z_exact_dyn_ge10` (`k_fin >= 10`)
    ///   - `horner_neg_p_preserving_g_dyn` Regime 2 (`10..=n-9`) + Regime 3 (`n-8..=n`, both `kv==n` and `kv<n`)
    ///   - `stage3c_g_scale_y` dyadic shells (Sub-shell A + Sub-shell B, `S=16`)
    ///   - `add_y_mod_r_dyn_window` (`t = 8..=n-1`)
    ///   - `toggle_ov_predicate` BOTH wide (`n=24`) AND tight (`n=25`, `B - n = n - 2`)!
    #[test]
    fn test_div_core_medium_n24_n25() {
        let b_bits = 48usize;
        let p_val: u64 = (1u64 << 48) - 59;
        let prime48 = PrimeSpec {
            b_bits,
            c_naf: vec![(0, false), (1, false), (3, false), (4, false), (5, false)], // 1+2+8+16+32 = 59
        };
        let mut rng = 0xDEAD_BEEF_CAFE_0048u64;

        for (n, with_op0) in [(24usize, true), (25usize, false)] {
            let pass_len = 32usize;
            let clean_len = n + 4;
            let width = pass_len + n + b_bits + clean_len;
            let pass: Vec<u16> = (0..pass_len as u16).collect();
            let r_reg: Vec<u16> = (pass_len as u16..(pass_len + n) as u16).collect();
            let y_reg: Vec<u16> = ((pass_len + n) as u16..(pass_len + n + b_bits) as u16).collect();
            let clean: Vec<u16> = ((pass_len + n + b_bits) as u16..width as u16).collect();
            let op0_bit = 200u16;

            let cfg = DivCoreCfg {
                n,
                prime: prime48.clone(),
                r: r_reg.clone(),
                y: y_reg.clone(),
                clean: clean.clone(),
                pass: pass.clone(),
                bit0: 0,
                op0_hmr: if with_op0 { Some((clean[0], op0_bit)) } else { None },
            };
            let (b, sc) = emit_div_core(&cfg);
            check_literal_gate_set(&b.rows);
            let raw_q = max_phys_q(&b.rows);
            assert!(raw_q <= width);
            eprintln!("n={} B=48 (op0={}): RAW {} rows ({} CCX, Q={})", n, with_op0, b.rows.len(), count_ccx(&b.rows), raw_q);
            for (name, nr, nc) in &sc.stages {
                eprintln!("  stage {:<20} {:>10} rows  {:>10} CCX", name, nr, nc);
            }

            // Build 64 edge + random cases hitting EVERY regime!
            let max_r = (1u64 << n) - 1;
            let top_bit = 1u64 << (n - 1);
            let mut cases: Vec<(u64, u64)> = vec![
                // k_fin == n (m_fin=1, g=1), Y = p-1, 0, 1
                (max_r, p_val - 1),
                (max_r - 1, p_val - 1),
                (top_bit, p_val - 1),
                (top_bit + 1, p_val - 1),
                (max_r, 0),
                (max_r, 1),
                (max_r - 1, 0),
                (max_r - 1, 1),
                // Force ov=1 with Z_k >= 2^{n-1} AND Z_k < 2^{n-1}
                (max_r - 2, p_val - 1),
                (max_r - 3, p_val - 2),
                (max_r - 5, p_val - 7),
                // Small k_fin (1..=9): r' = 1, 2 (q0=0,1), 3, 5, 17, 255, 511
                (1, p_val - 1),
                (2, 1), (2, 3), (2, p_val - 1),
                (3, 1), (3, 2), (3, p_val - 1),
                (max_r, max_r * 7), // r'=1, huge g!
                ((top_bit >> 1) * 2, top_bit >> 1), // r'=2, q0=0, huge g (Sub-shell B top!)
                ((top_bit >> 1) * 2, (top_bit >> 1) * 3), // r'=2, q0=1, huge g!
                ((top_bit / 3) * 3, top_bit / 3), // r'=3, huge g!
                ((top_bit / 3) * 3, (top_bit / 3) * 2),
                // Regime 2 (`10 <= k_fin <= n - 9`, e.g., k_fin = 10, 12, 15) with both odd & even r', g in Sub-shell A & B!
                (1025 * 3, 3 * (1025 * 99 + 7)),         // k_fin=11, g=3 (Sub-shell A!)
                (1024 * 3, 3 * (1024 * 99 + 5)),         // k_fin=11 even r', ctz=10!
                (4097 * 513, 513 * (4097 * 13 + 11)),    // k_fin=13, g=513 (bl(g)=10, m_fin=12!)
                ((1u64 << 14) * 5 + 5 * 7, 5 * 19),      // k_fin=15, g=5
                // Regime 3 (`n - 8 <= k_fin <= n - 1`, both odd & even r', g=2, 7, 19)
                (((1u64 << (n - 3)) + 5) * 3, 3 * 12345), // k_fin=n-2, g=3
                (((1u64 << (n - 4)) + 4) * 7, 7 * 54321), // k_fin=n-3, even r', g=7
                (((1u64 << (n - 7)) + 16) * 33, 33 * 99999), // k_fin=n-6, ctz=4, g=33 (bl(g)=6)
                // High ctz(r) in 8..n-1 (`add_y_mod_r_dyn_window` t >= 8!)
                (3u64 << 8, p_val - 1),
                (5u64 << 12, p_val - 1),
                (7u64 << 16, p_val - 1),
                (1u64 << (n - 1), 1),
                (3u64 << (n - 2), p_val - 1),
                // Explicit Stage 3c Case 1 / Case 2 boundary coverage (bl(g) = 15, 16, 17, 20; sh = 0, 1, mid, max_sh)!
                (((1u64 << 14) | 0x35u64) * 3, ((1u64 << 14) | 0x35u64) * 19),          // bl(g)=15, m_fin=n-1 (Case 1A!)
                (((1u64 << 14) | 0x35u64) * ((1u64 << (n - 15)) | 1), ((1u64 << 14) | 0x35u64) * 7), // bl(g)=15, m_fin=15 (Case 1B!)
                (((1u64 << 15) | 0x5Au64) * ((1u64 << (n - 16)) | 1), ((1u64 << 15) | 0x5Au64) * 7), // bl(g)=16, m_fin=16, sh=max_sh!
                (((1u64 << 15) | 0x5Au64) * 5, ((1u64 << 15) | 0x5Au64) * 23),          // bl(g)=16, m_fin=n-2, bl(g) < m_fin!
                (((1u64 << 16) | 0x71u64) * 17, ((1u64 << 16) | 0x71u64) * 31),         // bl(g)=17, m_fin=n-4!
                (((1u64 << 19) | 0xA3u64) * 9, ((1u64 << 19) | 0xA3u64) * 25),          // bl(g)=20, m_fin=n-3!
            ];
            while cases.len() < 64 {
                let rv = (splitmix64(&mut rng) % max_r) + 1;
                let yv = splitmix64(&mut rng) % p_val;
                cases.push((rv, yv));
            }
            cases.truncate(64);

            let mut init = vec![0u64; width];
            let mut exp_l = [0u64; 64];
            let mut op0_in_mask = 0u64;
            for (lane, &(r_v, y_v)) in cases.iter().enumerate() {
                assert!(r_v >= 1 && r_v <= max_r && y_v < p_val);
                let r_inv = mod_pow_u128(r_v as u128, (p_val - 2) as u128, p_val as u128);
                exp_l[lane] = ((y_v as u128 * r_inv) % p_val as u128) as u64;
                for i in 0..n { if (r_v >> i) & 1 != 0 { init[r_reg[i] as usize] |= 1u64 << lane; } }
                for i in 0..b_bits { if (y_v >> i) & 1 != 0 { init[y_reg[i] as usize] |= 1u64 << lane; } }
                for &p in &pass { if splitmix64(&mut rng) & 1 != 0 { init[p as usize] |= 1u64 << lane; } }
                if with_op0 && (splitmix64(&mut rng) & 1 != 0) {
                    init[clean[0] as usize] |= 1u64 << lane;
                    op0_in_mask |= 1u64 << lane;
                }
            }

            // Simulate RAW across 4 coins (and POST if not debug)!
            for coin in 0..4u64 {
                let (out_q, out_b, phase, _, _) = run_rows_batch(&b.rows, width, 65535, &init, 3000 + coin * 19 + n as u64);
                for &p in &pass { assert_eq!(out_q[p as usize], init[p as usize], "n={} PASS CORRUPT q={}", n, p); }
                for &rq in &r_reg { assert_eq!(out_q[rq as usize], init[rq as usize], "n={} R CORRUPT q={}", n, rq); }
                for &cq in &clean { assert_eq!(out_q[cq as usize], 0, "n={} CLEAN LEAK q={}", n, cq); }
                for (lane, &(r_v, y_v)) in cases.iter().enumerate() {
                    let mut got_l = 0u64;
                    for i in 0..b_bits { if (out_q[y_reg[i] as usize] >> lane) & 1 != 0 { got_l |= 1 << i; } }
                    assert_eq!(got_l, exp_l[lane], "n={} c={} lane={} (r={}, Y={}) VALUE FAIL: got={} exp={}", n, coin, lane, r_v, y_v, got_l, exp_l[lane]);
                }
                let exp_phase = if with_op0 { out_b[op0_bit as usize] & op0_in_mask } else { 0u64 };
                assert_eq!(phase, exp_phase, "n={} c={} PHASE FAIL: got={:016x} exp={:016x}", n, coin, phase, exp_phase);
            }
            eprintln!("n={} B=48 (op0={}): 64/64 x 4 coins RAW PASS (0 val/anc/pass/phase errors)!", n, with_op0);
        }
    }

    #[test]
    #[ignore]
    fn test_measure_prod_raw_counts() {
        for (label, n, pass_len, with_op0) in [
            ("ITEM 4", 129usize, 110usize, false),
            ("ITEM 12", 127usize, 113usize, true),
        ] {
            let t0 = std::time::Instant::now();
            let clean_len = n + 4;
            let width = pass_len + n + 256 + clean_len;
            let pass: Vec<u16> = (0..pass_len as u16).collect();
            let r_w: Vec<u16> = (pass_len as u16..(pass_len + n) as u16).collect();
            let y_w: Vec<u16> = ((pass_len + n) as u16..(pass_len + n + 256) as u16).collect();
            let clean: Vec<u16> = ((pass_len + n + 256) as u16..width as u16).collect();
            let (b, sc) = if with_op0 {
                emit_item12(&r_w, &y_w, &clean, &pass, clean[0], 0)
            } else {
                emit_item4(&r_w, &y_w, &clean, &pass, 0)
            };
            let raw_q = max_phys_q(&b.rows);
            let raw_ops = b.rows.len();
            let raw_t = count_ccx(&b.rows);
            eprintln!("=== {} (n={}, width={}, built in {:?}) ===", label, n, width, t0.elapsed());
            eprintln!("RAW:  Q={} ops={} ({:.2}M) CCX={} ({:.2}M)", raw_q, raw_ops, raw_ops as f64 / 1e6, raw_t, raw_t as f64 / 1e6);
            for (name, nr, nc) in &sc.stages {
                eprintln!("  stage {:<20} {:>11} rows ({:>6.2}M)  {:>11} CCX ({:>6.2}M)", name, nr, *nr as f64 / 1e6, nc, *nc as f64 / 1e6);
            }
            let tp = std::time::Instant::now();
            let post = run_post_pass_width(&b.rows, width);
            let post_q = max_phys_q(&post);
            let post_ops = post.len();
            let post_t = count_ccx(&post);
            eprintln!("POST: Q={} ops={} ({:.2}M) CCX={} ({:.2}M) [post in {:?}]", post_q, post_ops, post_ops as f64 / 1e6, post_t, post_t as f64 / 1e6, tp.elapsed());
            drop(post);
            drop(b);
        }
    }

    #[test]
    #[ignore]
    fn diag_div_substage() {
        for (label, n, pass_len, with_op0, spare) in [
            ("ITEM 4 (n=129, spare=false)", 129usize, 110usize, false, false),
            ("ITEM 12 R2 (n=127, spare=true)", 127usize, 113usize, true, true),
        ] {
            let clean_len = n + 4;
            let width = pass_len + n + 256 + clean_len; // 628 for I4, 627 for I12 (q627 is spare for I12 R2 -> 628!)
            let eff_width = if spare { width.max(628) } else { width };
            let pass: Vec<u16> = (0..pass_len as u16).collect();
            let r_w: Vec<u16> = (pass_len as u16..(pass_len + n) as u16).collect();
            let y_w: Vec<u16> = ((pass_len + n) as u16..(pass_len + n + 256) as u16).collect();
            let clean: Vec<u16> = ((pass_len + n + 256) as u16..width as u16).collect();
            let cfg = DivCoreCfg {
                n,
                prime: PrimeSpec::secp256k1(),
                r: r_w.clone(),
                y: y_w.clone(),
                clean: clean.clone(),
                pass: pass.clone(),
                bit0: 64400,
                op0_hmr: if with_op0 { Some((clean[0], 11869)) } else { None },
            };
            let t0 = std::time::Instant::now();
            let (b, sc) = div_impl(&cfg, spare);
            let raw_q = max_phys_q(&b.rows);
            let tot_r = b.rows.len();
            let tot_c = count_ccx(&b.rows);
            let tot_hmr = b.rows.iter().filter(|r| r[0] == 12).count();
            eprintln!("\n=== {} (built in {:?}) ===", label, t0.elapsed());
            eprintln!("RAW:  Q={} rows={} ({:.2}M) ccx={} ({:.2}M) hmr={}", raw_q, tot_r, tot_r as f64/1e6, tot_c, tot_c as f64/1e6, tot_hmr);
            for (nm, nr, nc) in &sc.stages {
                eprintln!("  {:<20} rows={:>11} ({:>6.2}M)  ccx={:>11} ({:>6.2}M)", nm, nr, *nr as f64/1e6, nc, *nc as f64/1e6);
            }
            let tp = std::time::Instant::now();
            let post_rows = run_post_pass_width(&b.rows, eff_width);
            let post_q = max_phys_q(&post_rows);
            let post_r = post_rows.len();
            let post_c = count_ccx(&post_rows);
            let post_hmr = post_rows.iter().filter(|r| r[0] == 12).count();
            eprintln!("POST: Q={} rows={} ({:.2}M) ccx={} ({:.2}M) hmr={} (post in {:?})", post_q, post_r, post_r as f64/1e6, post_c, post_c as f64/1e6, post_hmr, tp.elapsed());
            assert!(raw_q <= eff_width && post_q <= eff_width);

            // Verify 64 fresh + 64 edge shots x 4 coins on POST (and 1 coin on RAW)!
            let mut rng = 0x5431_3235_7136_3238u64 ^ (n as u64);
            let max_r = (U256::from(1u64) << n) - U256::from(1u64);
            let p_m1 = SECP_P - U256::from(1u64);
            let top_bit = U256::from(1u64) << (n - 1);
            let mut batch: Vec<(U256, U256)> = vec![
                (max_r, p_m1), (max_r - U256::from(1u64), p_m1), (top_bit, p_m1), (top_bit + U256::from(1u64), p_m1),
                (U256::from(1u64), p_m1), (U256::from(2u64), p_m1), (U256::from(3u64), p_m1),
                (max_r, U256::ZERO), (max_r, U256::from(1u64)),
                (U256::from(2u64), U256::from(1u64)), (U256::from(2u64), U256::from(3u64)),
                (U256::from(14u64), U256::from(7u64)), (U256::from(14u64), U256::from(21u64)),
                (U256::from(14u64), U256::from(14u64)),
                ((U256::from(1u64) << (n - 1 - 16)) | U256::from(0x5A5u64), p_m1),
                (((U256::from(1u64) << (n - 1 - 16)) | U256::from(0x35u64)) << 16, p_m1),
                (((U256::from(1u64) << (n - 1 - 40)) | U256::from(0x35u64)) << 40, p_m1),
                (((U256::from(1u64) << (n - 1 - 8)) | U256::from(0x35u64)) << 8, p_m1),
                (((U256::from(1u64) << (n - 1 - 14)) | U256::from(0x35u64)) << 14, p_m1),
                (((U256::from(1u64) << (n - 1 - 15)) | U256::from(0x35u64)) << 15, p_m1),
                (((U256::from(1u64) << (n - 1 - 4)) | U256::from(0x35u64)) << 4, p_m1),
                (((U256::from(1u64) << (n - 1 - 5)) | U256::from(0x35u64)) << 5, p_m1 - U256::from(1u64)),
                (((U256::from(1u64) << (n - 1 - 64)) | U256::from(0x35u64)) << 64, p_m1),
                (U256::from(3u64) << (n - 2), p_m1), // t = n - 2 boundary!
                (U256::from(3u64) << (n - 2), p_m1 - U256::from(1u64)),
                // Explicit k_fin regime coverage: [3..=n-23] (odd & even r'!), [n-22..=n-10], [n-9..=n-1], n!
                (U256::from(5u64), p_m1),                                            // k_fin = 3, odd
                (U256::from(6u64), U256::from(1u64)),                                // k_fin = 3, t = 1
                ((U256::from(1u64) << 49) | U256::from(1u64), p_m1),                 // k_fin = 50, odd
                (((U256::from(1u64) << 39) | U256::from(3u64)) << 10, U256::from(1u64)), // k_fin = 50, t = 10
                ((U256::from(1u64) << (n - 24)) | U256::from(1u64), p_m1),           // k_fin = n - 23 (boundary!)
                (((U256::from(1u64) << (n - 32)) | U256::from(5u64)) << 8, U256::from(1u64)), // k_fin = n - 23, t = 8
                ((U256::from(1u64) << (n - 23)) | U256::from(1u64), p_m1),           // k_fin = n - 22 (boundary!)
                ((U256::from(1u64) << (n - 11)) | U256::from(1u64), p_m1),           // k_fin = n - 10 (boundary!)
                ((U256::from(1u64) << (n - 10)) | U256::from(1u64), p_m1),           // k_fin = n - 9 (boundary!)
                ((U256::from(1u64) << (n - 2)) | U256::from(1u64), p_m1),            // k_fin = n - 1 (boundary!)
                // Explicit Stage 3c Case 1 / Case 2 boundary coverage (bl(g) = 15, 16, 17, 50, n-1, n; sh = 0, 1, mid, max_sh)!
                (((U256::from(1u64) << 14) | U256::from(0x35u64)) * U256::from(3u64),
                 ((U256::from(1u64) << 14) | U256::from(0x35u64)) * U256::from(19u64)), // bl(g)=15, Case 1A
                (((U256::from(1u64) << 14) | U256::from(0x35u64)) * ((U256::from(1u64) << (n - 15)) | U256::from(1u64)),
                 ((U256::from(1u64) << 14) | U256::from(0x35u64)) * U256::from(7u64)),  // bl(g)=15, m_fin=15, Case 1B
                (((U256::from(1u64) << 15) | U256::from(0x5Au64)) * ((U256::from(1u64) << (n - 16)) | U256::from(1u64)),
                 ((U256::from(1u64) << 15) | U256::from(0x5Au64)) * U256::from(7u64)),  // bl(g)=16, m_fin=16, sh=max_sh!
                (((U256::from(1u64) << 15) | U256::from(0x5Au64)) * U256::from(5u64),
                 ((U256::from(1u64) << 15) | U256::from(0x5Au64)) * U256::from(23u64)), // bl(g)=16, bl(g)<m_fin!
                (((U256::from(1u64) << 50) | U256::from(0x12345u64)) * ((U256::from(1u64) << 40) | U256::from(7u64)),
                 ((U256::from(1u64) << 50) | U256::from(0x12345u64)) * U256::from(999u64)), // bl(g)=51, mid sh!
                (max_r, max_r * U256::from(17u64)),                                     // r'=1, bl(g)=n, sh=0!
                ((top_bit >> 1) * U256::from(2u64), (top_bit >> 1) * U256::from(3u64)), // r'=2, bl(g)=n-1, sh=1!
            ];
            while batch.len() < 64 {
                let mut limbs = [splitmix64(&mut rng), splitmix64(&mut rng), splitmix64(&mut rng), 0u64];
                if n <= 128 { limbs[2] = 0; if n < 128 { limbs[1] &= (1u64 << (n - 64)) - 1; } }
                else { limbs[2] &= (1u64 << (n - 128)) - 1; }
                let rv = U256::from_limbs(limbs);
                let rv = if rv.is_zero() { U256::from(1u64) } else { rv };
                let yv = loop {
                    let v = U256::from_limbs([splitmix64(&mut rng), splitmix64(&mut rng), splitmix64(&mut rng), splitmix64(&mut rng)]);
                    if v < SECP_P { break v; }
                };
                batch.push((rv, yv));
            }
            let mut init = vec![0u64; eff_width];
            let mut exp_l = vec![U256::ZERO; 64];
            let mut op0_in_mask = 0u64;
            for (lane, &(r_v, y_v)) in batch.iter().enumerate() {
                exp_l[lane] = secp_mul(y_v, secp_inv(r_v));
                for i in 0..n { if r_v.bit(i) { init[r_w[i] as usize] |= 1u64 << lane; } }
                for i in 0..256 { if y_v.bit(i) { init[y_w[i] as usize] |= 1u64 << lane; } }
                for &p in &pass { if splitmix64(&mut rng) & 1 != 0 { init[p as usize] |= 1u64 << lane; } }
                if with_op0 && (splitmix64(&mut rng) & 1 != 0) {
                    init[clean[0] as usize] |= 1u64 << lane;
                    op0_in_mask |= 1u64 << lane;
                }
            }
            for (sname, stream, ncoins) in [("RAW", &b.rows, 1u64), ("POST", &post_rows, 4u64)] {
                let ts = std::time::Instant::now();
                for coin in 0..ncoins {
                    let (out_q, out_b, phase, _, _) = run_rows_batch(stream, eff_width, 65535, &init, 9000 + coin * 37 + n as u64);
                    let exp_phase = if with_op0 { out_b[11869] & op0_in_mask } else { 0u64 };
                    assert_eq!(phase, exp_phase, "{} {} coin={} PHASE FAIL", label, sname, coin);
                    for &p in &pass { assert_eq!(out_q[p as usize], init[p as usize], "{} {} PASS CORRUPT q={}", label, sname, p); }
                    for &rq in &r_w { assert_eq!(out_q[rq as usize], init[rq as usize], "{} {} R CORRUPT q={}", label, sname, rq); }
                    for &cq in &clean { assert_eq!(out_q[cq as usize], 0, "{} {} CLEAN LEAK q={}", label, sname, cq); }
                    if spare { assert_eq!(out_q[627], 0, "{} {} SPARE q627 LEAK", label, sname); }
                    for (lane, &(r_v, y_v)) in batch.iter().enumerate() {
                        let mut limbs = [0u64; 4];
                        for i in 0..256 { if (out_q[y_w[i] as usize] >> lane) & 1 != 0 { limbs[i / 64] |= 1u64 << (i % 64); } }
                        assert_eq!(U256::from_limbs(limbs), exp_l[lane], "{} {} lane={} VAL FAIL ({:#x},{:#x})", label, sname, lane, r_v, y_v);
                    }
                }
                eprintln!("  VERIFY {} {}: 64/64 x {} coins PASS (0 val/anc/pass/phase/q627 err) in {:?}", label, sname, ncoins, ts.elapsed());
            }
            drop(post_rows);
            drop(b);

            // Sub-profile S3b_Wpos pieces + toggle_ov_predicate + horner_neg_p_mod_m_clean_acc + three_step_swap!
            let mut all_wires: Vec<u16> = Vec::new();
            all_wires.extend_from_slice(&pass);
            all_wires.extend_from_slice(&r_w);
            all_wires.extend_from_slice(&y_w);
            all_wires.extend_from_slice(&clean);
            let mut l = r_w.clone(); l.push(clean[n]);
            let mut r_reg = clean[0..n].to_vec(); r_reg.push(clean[n+1]);
            let fire = clean[n+2];
            let sign = clean[n+3];
            let r_rev: Vec<u16> = (0..=n).map(|i| r_reg[n - i]).collect();
            let l_rev: Vec<u16> = (0..=n).map(|i| l[n - i]).collect();
            let prime = PrimeSpec::secp256k1();

            let measure = |name: &str, f: &dyn Fn(&mut Builder)| {
                let mut bb = Builder::new();
                bb.spare = spare;
                f(&mut bb);
                eprintln!("    sub {:<28} rows={:>10} ({:>5.2}M)  ccx={:>10} ({:>5.2}M)",
                    name, bb.rows.len(), bb.rows.len() as f64/1e6, count_ccx(&bb.rows), count_ccx(&bb.rows) as f64/1e6);
            };
            measure("S3b: rotated [3..=n-23]", &|bb| horner_neg_p_preserving_g_rotated(bb, 3, n - 23, &r_rev, &l_rev, &y_w, &prime, fire, &all_wires));
            measure("S3b: rotated [n-22..=n-10]", &|bb| horner_neg_p_preserving_g_rotated(bb, n - 22, n - 10, &r_rev, &l_rev, &y_w, &prime, fire, &all_wires));
            measure("S3b: dyn [n-9..=n-1]", &|bb| horner_neg_p_preserving_g_dyn(bb, n - 9, n - 1, false, &r_rev, &l_rev, &y_w, &prime, fire, &all_wires));
            measure("S3b: k_fin==n horner", &|bb| horner_neg_p_mod_m_clean_acc(bb, Some(r_rev[n]), &l_rev[..n], &y_w, &r_rev[..n], &prime, fire, &all_wires));
            measure("S6a: horner_neg_p(B+1)", &|bb| {
                let mut ye = y_w.clone(); ye.push(fire);
                horner_neg_p_mod_m_clean_acc(bb, None, &clean[0..n], &ye, &r_w, &prime, clean[n], &all_wires);
            });
            measure("S7a: toggle_ov_predicate", &|bb| {
                toggle_ov_predicate(bb, &r_w, &clean[0..n], &y_w, fire, clean[n], clean[n+1], sign, &prime, &all_wires);
            });
            measure("S7a: three_step_swap(B+1)", &|bb| {
                let mut ye = y_w.clone(); ye.push(fire);
                three_step_swap_mod_r(bb, &r_w, &clean[0..n], &ye, clean[n], sign, &all_wires);
            });
        }
    }

    /// Production verification for BOTH `ITEM 4` (n=129, 628 Q) AND `ITEM 12` (n=127, 627 Q, op-0 Hmr(q112->11869))
    /// across 64 fresh non-gate secp256k1 shots + ALL mandatory TASK.md §3.3 adversarial edges x 16 coin seeds, RAW + POST!
    #[test]
    #[ignore] // Run via Nomad nrun (`cargo test --release -- --ignored test_div_core_production_item4_and_item12 --nocapture`)
    fn test_div_core_production_item4_and_item12() {
        let mut rng = 0x5431_3235_7136_3238u64; // "T125q628" — strictly non-gate!

        let build_prod_batches = |n: usize, rng: &mut u64| -> Vec<(&'static str, Vec<(U256, U256)>)> {
            let max_r = (U256::from(1u64) << n) - U256::from(1u64);
            let rand_u256_below = |lim: U256, rng: &mut u64| -> U256 {
                loop {
                    let v = U256::from_limbs([
                        splitmix64(rng), splitmix64(rng), splitmix64(rng), splitmix64(rng),
                    ]);
                    if v < lim { return v; }
                }
            };
            let rand_r = |rng: &mut u64| -> U256 {
                let mut limbs = [splitmix64(rng), splitmix64(rng), splitmix64(rng), 0u64];
                if n <= 128 {
                    limbs[2] = 0;
                    if n < 128 { limbs[1] &= (1u64 << (n - 64)) - 1; }
                } else {
                    limbs[2] &= (1u64 << (n - 128)) - 1;
                }
                let v = U256::from_limbs(limbs);
                if v.is_zero() { U256::from(1u64) } else { v }
            };

            // Batch 1: 64 fresh non-gate random secp256k1 shots
            let mut fresh = Vec::with_capacity(64);
            for _ in 0..64 {
                fresh.push((rand_r(rng), rand_u256_below(SECP_P, rng)));
            }

            // Batch 2: 64 mandatory TASK.md §3.3 adversarial edge cases!
            let mut edges: Vec<(U256, U256)> = Vec::with_capacity(64);
            let p_m1 = SECP_P - U256::from(1u64);
            let top_bit = U256::from(1u64) << (n - 1);
            let r_bl_n_odd = max_r;                 // bl(r) = n, odd (2^n - 1)
            let r_bl_n_even = max_r - U256::from(1u64); // bl(r) = n, even (2^n - 2)
            // Y = p - 1, 0, 1 on extreme r
            edges.push((r_bl_n_odd, p_m1));
            edges.push((r_bl_n_even, p_m1));
            edges.push((top_bit, p_m1));
            edges.push((top_bit + U256::from(1u64), p_m1));
            edges.push((U256::from(1u64), p_m1));
            edges.push((U256::from(2u64), p_m1));
            edges.push((U256::from(3u64), p_m1));
            edges.push((r_bl_n_odd, U256::ZERO));
            edges.push((r_bl_n_odd, U256::from(1u64)));
            edges.push((r_bl_n_even, U256::ZERO));
            edges.push((r_bl_n_even, U256::from(1u64)));
            edges.push((U256::from(1u64), U256::ZERO));
            edges.push((U256::from(1u64), U256::from(1u64)));
            // g = 1, 2, 3, 14, 63, r (r' = 1), r' = 2 (q_0=0 & q_0=1), r' = 3!
            for &g in &[1u64, 2, 3, 14, 63] {
                let g_u = U256::from(g);
                // r = g * rp with rp >= 3
                let rp = (top_bit / g_u) | U256::from(1u64);
                let r_v = g_u * rp;
                if r_v <= max_r {
                    edges.push((r_v, g_u * (U256::from(123456789u64) * rp + U256::from(5u64)))); // exact gcd = g!
                    edges.push((r_v, g_u * ((p_m1 / g_u) - U256::from(1u64)))); // large Y with g | Y
                }
            }
            // r' = 1 (r | Y) for small, mid, max r
            edges.push((r_bl_n_odd, r_bl_n_odd * U256::from(17u64)));
            edges.push((r_bl_n_even, r_bl_n_even * U256::from(42u64)));
            edges.push((U256::from(14u64), U256::from(14u64) * U256::from(999u64)));
            edges.push((U256::from(63u64), U256::from(63u64) * U256::from(1000001u64)));
            // r' = 2 (BOTH q_0 = 0 AND q_0 = 1!)
            for &g in &[1u64, 2, 7, 63] {
                let g_u = U256::from(g);
                let r_v = g_u * U256::from(2u64);
                edges.push((r_v, g_u));                    // q_0 = 0 (Q_r = 0)
                edges.push((r_v, g_u * U256::from(3u64))); // q_0 = 1 (Q_r = 1)
                edges.push((r_v, g_u * U256::from(5u64))); // q_0 = 0 (Q_r = 2)
            }
            let g_big = top_bit >> 1; // bl(g_big) = n - 1 -> r = 2*g_big has bl(r) = n!
            edges.push((g_big * U256::from(2u64), g_big));
            edges.push((g_big * U256::from(2u64), g_big * U256::from(3u64)));
            // r' = 3 (both q_0 = 0 & 1, small and huge g!)
            let g_big3 = top_bit / U256::from(3u64);
            edges.push((g_big3 * U256::from(3u64), g_big3 * U256::from(1u64)));
            edges.push((g_big3 * U256::from(3u64), g_big3 * U256::from(2u64)));
            edges.push((g_big3 * U256::from(3u64), g_big3 * U256::from(4u64)));
            edges.push((g_big3 * U256::from(3u64), g_big3 * U256::from(5u64)));
            // clz(r) in {0, 1, 6, 16} (with Y near p - 1 and random Y!)
            for &clz in &[0usize, 1, 6, 16] {
                let r_clz = (U256::from(1u64) << (n - 1 - clz)) | U256::from(0x5A5A5u64);
                edges.push((r_clz, p_m1));
                edges.push((r_clz, rand_u256_below(SECP_P, rng)));
            }
            // ctz(r') in {0, 1, 2, 8} + high ctz (e.g. 16, 40)
            for &ctz in &[0usize, 1, 2, 8, 16, 40] {
                let r_ctz = ((U256::from(1u64) << (n - 1 - ctz)) | U256::from(0x35u64)) << ctz;
                if r_ctz <= max_r && !r_ctz.is_zero() {
                    edges.push((r_ctz, p_m1));
                    edges.push((r_ctz, U256::from(1u64)));
                }
            }
            // Force ov = 1 with Z_k >= 2^{n-1} AND ov = 1 with Z_k < 2^{n-1}!
            for delta in 0..8u64 {
                let r_v = max_r - U256::from(delta);
                edges.push((r_v, p_m1 - U256::from(delta * 3)));
            }
            while edges.len() < 64 {
                edges.push((rand_r(rng), p_m1 - U256::from(splitmix64(rng) & 0xFFFF)));
            }
            edges.truncate(64);
            vec![("fresh64", fresh), ("edges64", edges)]
        };

        let verify_item = |label: &str, n: usize, pass_len: usize, with_op0: bool, rng: &mut u64| {
            let t0 = std::time::Instant::now();
            let clean_len = n + 4;
            let width = pass_len + n + 256 + clean_len;
            let pass: Vec<u16> = (0..pass_len as u16).collect();
            let r_w: Vec<u16> = (pass_len as u16..(pass_len + n) as u16).collect();
            let y_w: Vec<u16> = ((pass_len + n) as u16..(pass_len + n + 256) as u16).collect();
            let clean: Vec<u16> = ((pass_len + n + 256) as u16..width as u16).collect();

            let (b, sc) = if with_op0 {
                emit_item12(&r_w, &y_w, &clean, &pass, clean[0], 0)
            } else {
                emit_item4(&r_w, &y_w, &clean, &pass, 0)
            };
            check_literal_gate_set(&b.rows);
            if with_op0 {
                assert_eq!(b.rows[0], [12, clean[0], 11869, u16::MAX], "ITEM 12 op-0 must be Hmr(q_hmr -> b=11869)");
            }
            let raw_q = max_phys_q(&b.rows);
            let raw_ops = b.rows.len();
            let raw_t = count_ccx(&b.rows);
            let raw_hmr = b.rows.iter().filter(|r| r[0] == 12).count();
            eprintln!("=== {} (n={}, width={}, elapsed={:?}) ===", label, n, width, t0.elapsed());
            eprintln!("RAW:  Q={} ops={} CCX={} Hmr={}", raw_q, raw_ops, raw_t, raw_hmr);
            for (name, nr, nc) in &sc.stages {
                eprintln!("  stage {:<20} {:>10} rows  {:>10} CCX", name, nr, nc);
            }
            assert!(raw_q <= width, "{} RAW Q {} > {}", label, raw_q, width);

            let t_post = std::time::Instant::now();
            let post_rows = run_post_pass_width(&b.rows, width);
            let post_q = max_phys_q(&post_rows);
            let post_ops = post_rows.len();
            let post_t = count_ccx(&post_rows);
            let post_hmr = post_rows.iter().filter(|r| r[0] == 12).count();
            eprintln!("POST: Q={} ops={} CCX={} Hmr={} (post elapsed={:?})", post_q, post_ops, post_t, post_hmr, t_post.elapsed());
            assert!(post_q <= width, "{} POST Q {} > {}", label, post_q, width);

            let batches = build_prod_batches(n, rng);
            for (bname, batch) in &batches {
                let mut init = vec![0u64; width];
                let mut exp_l = vec![U256::ZERO; 64];
                let mut op0_in_mask = 0u64;
                for (lane, &(r_v, y_v)) in batch.iter().enumerate() {
                    exp_l[lane] = secp_mul(y_v, secp_inv(r_v));
                    for i in 0..n { if r_v.bit(i) { init[r_w[i] as usize] |= 1u64 << lane; } }
                    for i in 0..256 { if y_v.bit(i) { init[y_w[i] as usize] |= 1u64 << lane; } }
                    for &p in &pass { if splitmix64(rng) & 1 != 0 { init[p as usize] |= 1u64 << lane; } }
                    if with_op0 && (splitmix64(rng) & 1 != 0) {
                        init[clean[0] as usize] |= 1u64 << lane;
                        op0_in_mask |= 1u64 << lane;
                    }
                }
                for (sname, stream) in [("RAW", &b.rows), ("POST", &post_rows)] {
                    let t_sim = std::time::Instant::now();
                    // Run 16 independent random Hmr coin trajectories in parallel across 8 worker threads!
                    std::thread::scope(|s| {
                        for chunk_id in 0..8usize {
                            let c_start = (chunk_id * 2) as u64;
                            let c_end = c_start + 2;
                            let init_ref = &init;
                            let exp_ref = &exp_l;
                            let batch_ref = batch;
                            let pass_ref = &pass;
                            let r_ref = &r_w;
                            let y_ref = &y_w;
                            let clean_ref = &clean;
                            s.spawn(move || {
                                for coin in c_start..c_end {
                                    let (out_q, out_b, phase, _, _) =
                                        run_rows_batch(stream, width, 65535, init_ref, 5000 + coin * 31 + (n as u64));
                                    let exp_phase = if with_op0 { out_b[11869] & op0_in_mask } else { 0u64 };
                                    assert_eq!(
                                        phase, exp_phase,
                                        "{} {} {} coin={} PHASE FAIL: got={:016x} exp={:016x}",
                                        label, bname, sname, coin, phase, exp_phase
                                    );
                                    // Verify seg27_glue Z(q_orig_copy, cc=11869) cancels ITEM 12 op-0 phase to 0!
                                    if with_op0 {
                                        let net_after_seg27 = phase ^ (out_b[11869] & op0_in_mask);
                                        assert_eq!(net_after_seg27, 0);
                                    }
                                    for &p in pass_ref {
                                        assert_eq!(out_q[p as usize], init_ref[p as usize], "{} {} {} c={} PASS CORRUPT q={}", label, bname, sname, coin, p);
                                    }
                                    for &rq in r_ref {
                                        assert_eq!(out_q[rq as usize], init_ref[rq as usize], "{} {} {} c={} R CORRUPT q={}", label, bname, sname, coin, rq);
                                    }
                                    for &cq in clean_ref {
                                        assert_eq!(out_q[cq as usize], 0, "{} {} {} c={} CLEAN LEAK q={}", label, bname, sname, coin, cq);
                                    }
                                    for (lane, &(r_v, y_v)) in batch_ref.iter().enumerate() {
                                        let mut limbs = [0u64; 4];
                                        for i in 0..256 {
                                            if (out_q[y_ref[i] as usize] >> lane) & 1 != 0 {
                                                limbs[i / 64] |= 1u64 << (i % 64);
                                            }
                                        }
                                        let got = U256::from_limbs(limbs);
                                        assert_eq!(
                                            got, exp_ref[lane],
                                            "{} {} {} c={} lane={} VALUE FAIL (r={:#x}, Y={:#x})",
                                            label, bname, sname, coin, lane, r_v, y_v
                                        );
                                    }
                                }
                            });
                        }
                    });
                    eprintln!("  {} {} {}: 64/64 x 16 coins = 1,024/1,024 PASS (0 val/anc/pass/phase errors) in {:?}!", label, bname, sname, t_sim.elapsed());
                }
            }
            (raw_q, raw_ops, raw_t, post_q, post_ops, post_t)
        };

        let i4 = verify_item("ITEM 4", 129, 110, false, &mut rng);
        let i12 = verify_item("ITEM 12", 127, 113, true, &mut rng);
        eprintln!(
            "SUMMARY: ITEM4=(Q={}, post_ops={}, post_T={}) ITEM12=(Q={}, post_ops={}, post_T={}) COMBINED_POST_OPS={}",
            i4.3, i4.4, i4.5, i12.3, i12.4, i12.5, i4.4 + i12.4
        );
    }

    #[test]
    fn test_div_625_full_cert() {
        let width = 625usize;
        let r_w: Vec<u16> = (0..128).collect();
        let y_w: Vec<u16> = (256..512).collect();
        let mut clean: Vec<u16> = (128..256).collect();
        clean.extend_from_slice(&[623, 624]);
        let pass: Vec<u16> = (512..623).collect();
        let bit0: u16 = 64_400;
        let p_secp = SECP_P;

        // Build 64 adversarial + random pairs covering ALL S3b k_fin regimes, S3c bl(g) regimes, r'=1,2,3, odd/2*odd/4|r!
        let mut rng = 0x6250_0004_c0de_cafeu64;
        let rand_u256_lt_p = |rng: &mut u64| -> U256 {
            loop {
                let v = U256::from_limbs([splitmix64(rng), splitmix64(rng), splitmix64(rng), splitmix64(rng)]);
                if v < p_secp { return v; }
            }
        };
        let rand_r = |rng: &mut u64| -> U256 {
            loop {
                let v = U256::from_limbs([splitmix64(rng), splitmix64(rng), 0, 0]);
                if v >= U256::from(8u64) { return v; }
            }
        };
        let mut batch_ge4: Vec<(U256, U256)> = Vec::with_capacity(64);
        // Special adversarial cases (covering r=4,5,6,7,8,9,12,16, r'=1/2/3, all k_fin buckets, bl(g) 2..16 & 17..127, Y=0/1/P-1)
        let specials: Vec<(U256, U256)> = vec![
            (U256::from(4u64), U256::ZERO),
            (U256::from(4u64), U256::from(1u64)),
            (U256::from(5u64), p_secp - U256::from(1u64)),
            (U256::from(6u64), U256::from(3u64)),                     // r'=2, R_r=3
            (U256::from(6u64), U256::from(9u64)),                     // r'=2, q_0=1
            (U256::from(7u64), U256::from(14u64)),                    // r'=1 (R_r=0)
            (U256::from(8u64), U256::from(12u64)),                    // r'=2, 4|r
            (U256::from(9u64), U256::from(12u64)),                    // r'=3 (g=3, R_r=3)
            (U256::from(12u64), U256::from(16u64)),                   // r'=3 (g=4, R_r=4)
            (U256::from(15u64), U256::from(5u64)),                    // r'=3 (g=5, R_r=5)
            (U256::from(1u64) << 127, U256::from(1u64) << 126),       // r'=2, bl(g)=127 (S3c ge17 max!)
            (U256::from(1u64) << 127, U256::from(1u64) << 127),       // r'=1, bl(g)=128 (R_r=0)
            (U256::from(1u64) << 127, U256::from(1u64)),              // k_fin=128, r'=2^127 (m_lo==0 boundary!)
            ((U256::from(1u64) << 127) + U256::from(1u64), p_secp - (U256::from(1u64) << 128) - U256::from(3u64)), // k_fin=128, odd r, Y < 2^256 - 2*r
            ((U256::from(1u64) << 127) + U256::from(2u64), p_secp - (U256::from(1u64) << 128) - U256::from(5u64)), // k_fin=128, 2*odd, Y < 2^256 - 2*r
            ((U256::from(1u64) << 127) + U256::from(4u64), U256::from(1u64)),          // k_fin=128, 4|r
            ((U256::from(1u64) << 128) - U256::from(1u64), U256::ZERO),                // max odd r, Y=0
            ((U256::from(1u64) << 128) - U256::from(2u64), p_secp - (U256::from(1u64) << 129) - U256::from(5u64)), // max 2*odd r, Y < 2^256 - 2*r
            ((U256::from(1u64) << 128) - U256::from(4u64), U256::from(1234567u64)),    // max 4|r
            // Exact S3b k_fin boundary buckets: k_fin = 3, 104, 105, 117, 118, 127, 128 + S3c bl(g) = 2, 16, 17, 64!
            (U256::from(3u64) * (U256::from(1u64) << 20), U256::from(1u64) << 20),     // r'=3, bl(g)=21 (S3c ge17!)
            (U256::from(7u64) * (U256::from(1u64) << 16), U256::from(3u64) * (U256::from(1u64) << 16)), // k_fin=3, bl(g)=17 (S3c ge17!)
            (U256::from(7u64) * (U256::from(1u64) << 15), U256::from(5u64) * (U256::from(1u64) << 15)), // k_fin=3, bl(g)=16 (S3c 1B!)
            ((U256::from(1u64) << 103) + U256::from(5u64), rand_u256_lt_p(&mut rng)),  // k_fin=104 (Regime 2 hi)
            ((U256::from(1u64) << 104) + U256::from(3u64), rand_u256_lt_p(&mut rng)),  // k_fin=105 (Regime 2b lo)
            ((U256::from(1u64) << 116) + U256::from(7u64), rand_u256_lt_p(&mut rng)),  // k_fin=117 (Regime 2b hi)
            ((U256::from(1u64) << 117) + U256::from(9u64), rand_u256_lt_p(&mut rng)),  // k_fin=118 (Regime 3 lo)
            ((U256::from(1u64) << 126) + U256::from(11u64), rand_u256_lt_p(&mut rng)), // k_fin=127 (Regime 3 hi)
            (((U256::from(1u64) << 103) + U256::from(1u64)) * U256::from(3u64),
             ((U256::from(1u64) << 102) + U256::from(7u64)) * U256::from(3u64)),       // k_fin=104, bl(g)=2 (S3c 1A!)
            (((U256::from(1u64) << 111) + U256::from(1u64)) * ((U256::from(1u64) << 15) + U256::from(1u64)),
             ((U256::from(1u64) << 110) + U256::from(3u64)) * ((U256::from(1u64) << 15) + U256::from(1u64))), // k_fin=112, bl(g)=16 (S3c 1B!)
            (((U256::from(1u64) << 110) + U256::from(1u64)) * ((U256::from(1u64) << 16) + U256::from(1u64)),
             ((U256::from(1u64) << 109) + U256::from(5u64)) * ((U256::from(1u64) << 16) + U256::from(1u64))), // k_fin=111, bl(g)=17 (S3c ge17!)
            (((U256::from(1u64) << 63) + U256::from(1u64)) * ((U256::from(1u64) << 63) + U256::from(3u64)),
             ((U256::from(1u64) << 62) + U256::from(9u64)) * ((U256::from(1u64) << 63) + U256::from(3u64))), // k_fin=64, bl(g)=64 (S3c ge17!)
        ];
        batch_ge4.extend(specials);
        while batch_ge4.len() < 64 {
            batch_ge4.push((rand_r(&mut rng), rand_u256_lt_p(&mut rng)));
        }

        let run_verify = |label: &str, s2_spare: bool, batch: &[(U256, U256)], rng: &mut u64| {
            let t0 = std::time::Instant::now();
            let (b, sc) = emit_div_625_impl(&r_w, &y_w, &clean, &pass, bit0, s2_spare, false, false, false, false);
            for (idx, &row) in b.rows.iter().enumerate() {
                assert!(
                    matches!(row[0], 6 | 7 | 8 | 9 | 12 | 13),
                    "RAW row {} has disallowed kind {}",
                    idx, row[0]
                );
                match row[0] {
                    8 | 9 => assert_ne!(row[1], row[2], "RAW row {} kind {} alias ({},{})", idx, row[0], row[1], row[2]),
                    13 => assert!(
                        row[1] != row[2] && row[1] != row[3] && row[2] != row[3],
                        "RAW row {} CCX alias ({},{},{})", idx, row[1], row[2], row[3]
                    ),
                    _ => {}
                }
            }
            let raw_q = max_phys_q(&b.rows);
            let raw_ops = b.rows.len();
            let raw_t = count_ccx(&b.rows);
            let raw_hmr = b.rows.iter().filter(|r| r[0] == 12).count();
            eprintln!("=== {} (Q=625, s2_spare={}, elapsed={:?}) ===", label, s2_spare, t0.elapsed());
            eprintln!("RAW:  Q={} (max_q={}) ops={} CCX={} Hmr={}", raw_q, raw_q - 1, raw_ops, raw_t, raw_hmr);
            for (name, nr, nc) in &sc.stages {
                eprintln!("  stage {:<20} {:>10} rows  {:>10} CCX", name, nr, nc);
            }
            assert!(raw_q <= 625, "{} RAW Q={} > 625", label, raw_q);

            let mut init = vec![0u64; width];
            let mut exp_l = vec![U256::ZERO; 64];
            for (lane, &(r_v, y_v)) in batch.iter().enumerate() {
                exp_l[lane] = secp_mul(y_v, secp_inv(r_v));
                for i in 0..128 { if r_v.bit(i) { init[r_w[i] as usize] |= 1u64 << lane; } }
                for i in 0..256 { if y_v.bit(i) { init[y_w[i] as usize] |= 1u64 << lane; } }
                for &p in &pass { if splitmix64(rng) & 1 != 0 { init[p as usize] |= 1u64 << lane; } }
            }

            let t_post = std::time::Instant::now();
            let post_rows = run_post_pass_width(&b.rows, width);
            let post_q = max_phys_q(&post_rows);
            let post_ops = post_rows.len();
            let post_t = count_ccx(&post_rows);
            let post_hmr = post_rows.iter().filter(|r| r[0] == 12).count();
            eprintln!("POST: Q={} (max_q={}) ops={} CCX={} Hmr={} (post={:?})", post_q, post_q - 1, post_ops, post_t, post_hmr, t_post.elapsed());
            assert!(post_q <= 625, "{} POST Q={} > 625", label, post_q);
            for (sname, stream) in [("RAW", &b.rows), ("POST", &post_rows)] {
                for coin in 0..4u64 {
                    let (out_q, _out_b, phase, _, _) =
                        run_rows_batch(stream, width, 65535, &init, 7000 + coin * 37);
                    let mut pass_bad = 0u64;
                    for &p in &pass { pass_bad |= out_q[p as usize] ^ init[p as usize]; }
                    let mut r_bad = 0u64;
                    for &rq in &r_w { r_bad |= out_q[rq as usize] ^ init[rq as usize]; }
                    let mut clean_bad = 0u64;
                    for &cq in &clean { clean_bad |= out_q[cq as usize]; }
                    let mut val_bad = 0u64;
                    for (lane, &(r_v, y_v)) in batch.iter().enumerate() {
                        let mut limbs = [0u64; 4];
                        for i in 0..256 {
                            if (out_q[y_w[i] as usize] >> lane) & 1 != 0 {
                                limbs[i / 64] |= 1u64 << (i % 64);
                            }
                        }
                        let got = U256::from_limbs(limbs);
                        if got != exp_l[lane] {
                            val_bad |= 1u64 << lane;
                            if val_bad.count_ones() <= 6 {
                                eprintln!("    VAL_MISMATCH {} {} c={} lane={} r={:#x} Y={:#x} got={:#x} exp={:#x}",
                                    label, sname, coin, lane, r_v, y_v, got, exp_l[lane]);
                            }
                        }
                    }
                    if (phase | pass_bad | r_bad | clean_bad | val_bad) != 0 {
                        eprintln!("  DIAG {} {} c={}: phase={:#018x} val={:#018x} clean={:#018x} r={:#018x} pass={:#018x}",
                            label, sname, coin, phase, val_bad, clean_bad, r_bad, pass_bad);
                        for lane in 0..64usize {
                            if ((phase | val_bad | clean_bad) >> lane) & 1 != 0 {
                                let (rv, yv) = batch[lane];
                                eprintln!("    BAD_LANE {:>2}: ph={} val={} cln={} r={:#x} Y={:#x}",
                                    lane, (phase >> lane) & 1, (val_bad >> lane) & 1, (clean_bad >> lane) & 1, rv, yv);
                            }
                        }
                    }
                    assert_eq!(phase, 0, "{} {} coin={} PHASE FAIL: {:016x}", label, sname, coin, phase);
                    assert_eq!(pass_bad, 0, "{} {} coin={} PASS CORRUPT: {:016x}", label, sname, coin, pass_bad);
                    assert_eq!(r_bad, 0, "{} {} coin={} R CORRUPT: {:016x}", label, sname, coin, r_bad);
                    assert_eq!(clean_bad, 0, "{} {} coin={} CLEAN LEAK: {:016x}", label, sname, coin, clean_bad);
                    assert_eq!(val_bad, 0, "{} {} coin={} VALUE FAIL: {:016x}", label, sname, coin, val_bad);
                }
                eprintln!("  {} {}: PASS 64/64 x 4 coins (256/256, 0 val/anc/pass/phase errors)!", label, sname);
            }
            init
        };

        let init_ge4 = run_verify("I4_625 (r>=4)", false, &batch_ge4, &mut rng);

        // Positive-control mutants: omitting m_s1, m_ov, or m_s6b_sp repayment MUST yield nonzero phase!
        for (mname, om1, omo, oms) in [
            ("omit_ms1", true, false, false),
            ("omit_s6b_ov", false, true, false),
            ("omit_s6b_sp", false, false, true),
        ] {
            let (bm, _) = emit_div_625_impl(&r_w, &y_w, &clean, &pass, bit0, false, om1, omo, oms, false);
            let (_, _, ph_m, _, _) = run_rows_batch(&bm.rows, width, 65535, &init_ge4, 7123);
            assert_ne!(ph_m, 0, "I4_625 mutant {} MUST trigger nonzero phase!", mname);
            eprintln!("  I4_625 mutant {}: CAUGHT phase={:#018x}", mname, ph_m);
        }

        // Also test & price s2_y253_spare = true (domain r >= 8, analytical P < 2^{-124}, S2+S6b spare)!
        let batch_ge8: Vec<(U256, U256)> = batch_ge4.iter().map(|&(r, y)| {
            if r < U256::from(8u64) { (r + U256::from(8u64), y) } else { (r, y) }
        }).collect();
        let init_ge8 = run_verify("I4_625_S2SPARE (r>=8)", true, &batch_ge8, &mut rng);
        {
            let (bm, _) = emit_div_625_impl(&r_w, &y_w, &clean, &pass, bit0, true, false, false, false, true);
            let (_, _, ph_m, _, _) = run_rows_batch(&bm.rows, width, 65535, &init_ge8, 7123);
            assert_ne!(ph_m, 0, "I4_625_S2SPARE mutant omit_s6b_sp2 MUST trigger nonzero phase!");
            eprintln!("  I4_625_S2SPARE mutant omit_s6b_sp2: CAUGHT phase={:#018x}", ph_m);
        }
    }

    #[test]
    fn test_div_624_full_cert() {
        let width = 624usize;
        let r_w: Vec<u16> = (0..128).collect();
        let y_w: Vec<u16> = (256..512).collect();
        let mut clean: Vec<u16> = (128..256).collect();
        clean.push(623); // C = 129 exact!
        let pass: Vec<u16> = (512..623).collect();
        let bit0: u16 = 64_400;
        let p_secp = SECP_P;

        let mut rng = 0x6240_0004_c0de_cafeu64;
        let rand_u256_lt_p = |rng: &mut u64| -> U256 {
            loop {
                let v = U256::from_limbs([splitmix64(rng), splitmix64(rng), splitmix64(rng), splitmix64(rng)]);
                if v < p_secp - (U256::from(1u64) << 130) { return v; }
            }
        };
        let rand_r = |rng: &mut u64| -> U256 {
            loop {
                let v = U256::from_limbs([splitmix64(rng), splitmix64(rng), 0, 0]);
                if v >= U256::from(8u64) { return v; }
            }
        };
        let y_hi = p_secp - (U256::from(1u64) << 130) - U256::from(7u64); // guarantees Z_exact[254] == 1 whenever g == 1!

        // Batch 1: 64 adversarial cases covering EVERY Q=624 regime:
        //   - r = 8, 9, 10, 11, 12, 13, 14, 15, 16 (all r mod 8 classes, small k_fin = 4..=5)
        //   - r' = 1 (R_r = 0), r' = 2 (q_0 = 0 & 1, small & huge g), r' = 3 (g >= 3)
        //   - g = 1 with Z_exact[254] == 1 across ALL k_fin buckets: 4, 5, 10, 11, 50, 103, 104, 116, 117, 126, 127, 128!
        //   - g = 2, g = 3 (special S3c paths!), g = 4 (bl(g)=3), bl(g) = 17, 18, 64, 127, 128!
        //   - odd, 2*m_odd, 4*m_odd, 8|r, ctz(r) = 127!
        let mut batch_adv: Vec<(U256, U256)> = vec![
            (U256::from(8u64), U256::ZERO),
            (U256::from(8u64), U256::from(1u64)),
            (U256::from(8u64), U256::from(4u64)),                      // r'=2, q0=0, 8|r
            (U256::from(8u64), U256::from(12u64)),                     // r'=2, q0=1, 8|r
            (U256::from(8u64), y_hi - U256::from(1u64)),               // k_fin=4, g=1, Z_exact[254]=1 (y_hi % 8 == 0, so -1 -> % 8 == 7!)
            (U256::from(8u64), (U256::from(1u64) << 255) - U256::from(8u64)), // r'=1, g=8, exact max domain Y = 2^255 - 8!
            (U256::from(9u64), y_hi),                                  // odd r=9 (tightest mod 9 for restore_012!), Z_exact[254]=1
            (U256::from(9u64), U256::from(12u64)),                     // r'=3, g=3
            (U256::from(10u64), y_hi),                                 // 2*5 (tightest 2*m_odd for restore_012!)
            (U256::from(10u64), U256::from(5u64)),                     // r'=2, q0=0, 2*5
            (U256::from(10u64), U256::from(15u64)),                    // r'=2, q0=1, 2*5
            (U256::from(11u64), y_hi - U256::from(2u64)),              // odd r=11, Z_exact[254]=1
            (U256::from(12u64), y_hi),                                 // 4*3 (tightest 4*m_odd for restore_012!)
            (U256::from(12u64), U256::from(16u64)),                    // r'=3, g=4
            (U256::from(14u64), U256::from(14u64)),                    // r'=1
            (U256::from(15u64), U256::from(5u64)),                     // r'=3, g=5
            (U256::from(16u64), y_hi - U256::from(1u64)),              // k_fin=5, g=1, Z_exact[254]=1
            // Exact k_fin boundary buckets with Z_exact[254] == 1 (g == 1)!
            (U256::from(1023u64), y_hi),                               // k_fin=10 (fixed_k hi!), Z254=1
            (U256::from(1024u64), y_hi - U256::from(3u64)),            // k_fin=11 (dyn_ge11 lo!), Z254=1
            (U256::from(1025u64), y_hi),                               // k_fin=11 odd, Z254=1
            ((U256::from(1u64) << 49) + U256::from(13u64), y_hi),      // k_fin=50, Z254=1
            ((U256::from(1u64) << 102) + U256::from(5u64), y_hi),      // k_fin=103 (Case 2 hi!), Z254=1
            ((U256::from(1u64) << 103) + U256::from(3u64), y_hi),      // k_fin=104 (Case 3 lo!), Z254=1
            ((U256::from(1u64) << 115) + U256::from(7u64), y_hi),      // k_fin=116 (Case 3 hi!), Z254=1
            ((U256::from(1u64) << 116) + U256::from(9u64), y_hi),      // k_fin=117 (Case 4 lo!), Z254=1
            ((U256::from(1u64) << 125) + U256::from(11u64), y_hi),     // k_fin=126 (Case 4 hi!), Z254=1
            ((U256::from(1u64) << 126) + U256::from(13u64), y_hi),     // k_fin=127 (Case 4b odd!), Z254=1
            ((U256::from(1u64) << 126) + U256::from(14u64), y_hi - U256::from(5u64)), // k_fin=127 (Case 4b even!), Z254=1
            ((U256::from(1u64) << 126) + U256::from(13u64), U256::from(12345u64)),    // k_fin=127, g=1, Z254=0
            ((U256::from(1u64) << 127) + U256::from(1u64), y_hi),      // k_fin=128 (Case 5 odd!), Z254=1
            ((U256::from(1u64) << 127) + U256::from(2u64), y_hi - U256::from(5u64)),  // k_fin=128 (Case 5 2*odd!), Z254=1
            ((U256::from(1u64) << 127) + U256::from(4u64), y_hi - U256::from(9u64)),  // k_fin=128 (Case 5 4*odd!), Z254=1
            ((U256::from(1u64) << 127), U256::from(1u64)),             // k_fin=128, r=2^127, Z254=0
            ((U256::from(1u64) << 128) - U256::from(1u64), U256::ZERO),               // max odd r, Y=0
            ((U256::from(1u64) << 128) - U256::from(2u64), y_hi - U256::from(3u64)),  // max 2*odd r, Z254=1
            ((U256::from(1u64) << 128) - U256::from(4u64), U256::from(1234567u64)),   // max 4|r
            // Explicit S3c g == 2, g == 3 (both small & k_fin=127!), bl(g) = 3, 17, 18, 64, 127, 128!
            (((U256::from(1u64) << 126) + U256::from(5u64)) * U256::from(2u64),
             ((U256::from(1u64) << 125) + U256::from(3u64)) * U256::from(2u64)),      // k_fin=127, g=2 (S3c g==2!)
            (((U256::from(1u64) << 125) + U256::from(5u64)) * U256::from(3u64),
             ((U256::from(1u64) << 124) + U256::from(7u64)) * U256::from(3u64)),      // k_fin=126, g=3 (S3c g==3!)
            (((U256::from(1u64) << 126) + U256::from(5u64)) * U256::from(2u64),
             y_hi & !U256::from(1u64)),                                               // k_fin=127, g=2, large Y (3*Z near 2^255!)
            (U256::from(3u64) * ((U256::from(1u64) << 125) + U256::from(1u64)),
             U256::from(3u64) * (y_hi / U256::from(3u64) - U256::from(1u64))),        // g=3, max possible Z_exact!
            (((U256::from(1u64) << 102) + U256::from(1u64)) * U256::from(4u64),
             ((U256::from(1u64) << 101) + U256::from(7u64)) * U256::from(4u64)),      // k_fin=103, g=4 (bl(g)=3, Sub-shell 1B!)
            (((U256::from(1u64) << 110) + U256::from(1u64)) * ((U256::from(1u64) << 16) + U256::from(1u64)),
             ((U256::from(1u64) << 109) + U256::from(5u64)) * ((U256::from(1u64) << 16) + U256::from(1u64))), // k_fin=111, bl(g)=17 (1B hi!)
            (((U256::from(1u64) << 109) + U256::from(1u64)) * ((U256::from(1u64) << 17) + U256::from(1u64)),
             ((U256::from(1u64) << 108) + U256::from(3u64)) * ((U256::from(1u64) << 17) + U256::from(1u64))), // k_fin=110, bl(g)=18 (Case 2 lo!)
            (U256::from(7u64) * ((U256::from(1u64) << 16) + U256::from(3u64)),
             U256::from(5u64) * ((U256::from(1u64) << 16) + U256::from(3u64))),       // m_fin=126>=18, bl(g)=17 (Sub-shell 1A!)
            (U256::from(7u64) * ((U256::from(1u64) << 17) + U256::from(5u64)),
             U256::from(3u64) * ((U256::from(1u64) << 17) + U256::from(5u64))),       // m_fin=126>=18, bl(g)=18 (Case 2!)
            (((U256::from(1u64) << 63) + U256::from(1u64)) * ((U256::from(1u64) << 63) + U256::from(3u64)),
             ((U256::from(1u64) << 62) + U256::from(9u64)) * ((U256::from(1u64) << 63) + U256::from(3u64))), // k_fin=64, bl(g)=64
            (U256::from(1u64) << 127, U256::from(1u64) << 126),                       // r'=2, bl(g)=127
            (U256::from(1u64) << 127, (U256::from(1u64) << 126) * U256::from(3u64)),  // r'=2, q0=1, bl(g)=127
            (U256::from(1u64) << 127, U256::from(1u64) << 127),                       // r'=1, bl(g)=128
        ];
        while batch_adv.len() < 64 {
            batch_adv.push((rand_r(&mut rng), rand_u256_lt_p(&mut rng)));
        }
        let mut batch_fresh: Vec<(U256, U256)> = Vec::with_capacity(64);
        for _ in 0..64 {
            batch_fresh.push((rand_r(&mut rng), rand_u256_lt_p(&mut rng)));
        }

        let t0 = std::time::Instant::now();
        let (b, sc) = emit_div_624(&r_w, &y_w, &clean, &pass, bit0);
        for (idx, &row) in b.rows.iter().enumerate() {
            assert!(
                matches!(row[0], 6 | 7 | 8 | 9 | 12 | 13),
                "RAW row {} has disallowed kind {}",
                idx, row[0]
            );
            match row[0] {
                8 | 9 => assert_ne!(row[1], row[2], "RAW row {} kind {} alias ({},{})", idx, row[0], row[1], row[2]),
                13 => assert!(
                    row[1] != row[2] && row[1] != row[3] && row[2] != row[3],
                    "RAW row {} CCX alias ({},{},{})", idx, row[1], row[2], row[3]
                ),
                _ => {}
            }
        }
        let raw_q = max_phys_q(&b.rows);
        let raw_ops = b.rows.len();
        let raw_t = count_ccx(&b.rows);
        let raw_hmr = b.rows.iter().filter(|r| r[0] == 12).count();
        eprintln!("=== I4_624 / I12_624 (Q=624, C=129, built in {:?}) ===", t0.elapsed());
        eprintln!("RAW:  Q={} (max_q={}) ops={} CCX={} Hmr={}", raw_q, raw_q - 1, raw_ops, raw_t, raw_hmr);
        for (name, nr, nc) in &sc.stages {
            eprintln!("  stage {:<20} {:>10} rows  {:>10} CCX", name, nr, nc);
        }
        assert!(raw_q <= 624, "I4_624 RAW Q={} > 624", raw_q);
        assert_eq!(raw_hmr, 132, "I4_624 Hmr count must be exact 132 (0 extra Hmr vs Q625-RC2)");

        let t_post = std::time::Instant::now();
        post_pass::set_pp_ops_clean(true);
        let post_rows = run_post_pass_width(&b.rows, width);
        post_pass::set_pp_ops_clean(false);
        let post_q = max_phys_q(&post_rows);
        let post_ops = post_rows.len();
        let post_t = count_ccx(&post_rows);
        let post_hmr = post_rows.iter().filter(|r| r[0] == 12).count();
        eprintln!("POST624: Q={} (max_q={}) ops={} CCX={} Hmr={} (post={:?})", post_q, post_q - 1, post_ops, post_t, post_hmr, t_post.elapsed());
        assert!(post_q <= 624, "I4_624 POST624 Q={} > 624", post_q);
        assert_eq!(post_hmr, 132, "I4_624 POST624 0-MBU Hmr must be exact 132");

        let verify_batch = |bname: &str, batch: &[(U256, U256)], rng: &mut u64| -> Vec<u64> {
            let mut init = vec![0u64; width];
            let mut exp_l = vec![U256::ZERO; 64];
            for (lane, &(r_v, y_v)) in batch.iter().enumerate() {
                exp_l[lane] = secp_mul(y_v, secp_inv(r_v));
                for i in 0..128 { if r_v.bit(i) { init[r_w[i] as usize] |= 1u64 << lane; } }
                for i in 0..256 { if y_v.bit(i) { init[y_w[i] as usize] |= 1u64 << lane; } }
                for &p in &pass { if splitmix64(rng) & 1 != 0 { init[p as usize] |= 1u64 << lane; } }
            }
            for (sname, stream) in [("RAW", &b.rows), ("POST624", &post_rows)] {
                for coin in 0..4u64 {
                    let (out_q, _out_b, phase, _, _) =
                        run_rows_batch(stream, width, 65535, &init, 6240 + coin * 37);
                    let mut pass_bad = 0u64;
                    for &p in &pass { pass_bad |= out_q[p as usize] ^ init[p as usize]; }
                    let mut r_bad = 0u64;
                    for &rq in &r_w { r_bad |= out_q[rq as usize] ^ init[rq as usize]; }
                    let mut clean_bad = 0u64;
                    for &cq in &clean { clean_bad |= out_q[cq as usize]; }
                    let mut val_bad = 0u64;
                    for (lane, &(r_v, y_v)) in batch.iter().enumerate() {
                        let mut limbs = [0u64; 4];
                        for i in 0..256 {
                            if (out_q[y_w[i] as usize] >> lane) & 1 != 0 {
                                limbs[i / 64] |= 1u64 << (i % 64);
                            }
                        }
                        let got = U256::from_limbs(limbs);
                        if got != exp_l[lane] {
                            val_bad |= 1u64 << lane;
                            if val_bad.count_ones() <= 8 {
                                eprintln!("    VAL_MISMATCH {} {} c={} lane={} r={:#x} Y={:#x} got={:#x} exp={:#x}",
                                    bname, sname, coin, lane, r_v, y_v, got, exp_l[lane]);
                            }
                        }
                    }
                    if (phase | pass_bad | r_bad | clean_bad | val_bad) != 0 {
                        eprintln!("  DIAG {} {} c={}: phase={:#018x} val={:#018x} clean={:#018x} r={:#018x} pass={:#018x}",
                            bname, sname, coin, phase, val_bad, clean_bad, r_bad, pass_bad);
                        for lane in 0..64usize {
                            if ((phase | val_bad | clean_bad) >> lane) & 1 != 0 {
                                let (rv, yv) = batch[lane];
                                eprintln!("    BAD_LANE {:>2}: ph={} val={} cln={} r={:#x} Y={:#x}",
                                    lane, (phase >> lane) & 1, (val_bad >> lane) & 1, (clean_bad >> lane) & 1, rv, yv);
                            }
                        }
                    }
                    assert_eq!(phase, 0, "{} {} coin={} PHASE FAIL: {:016x}", bname, sname, coin, phase);
                    assert_eq!(pass_bad, 0, "{} {} coin={} PASS CORRUPT: {:016x}", bname, sname, coin, pass_bad);
                    assert_eq!(r_bad, 0, "{} {} coin={} R CORRUPT: {:016x}", bname, sname, coin, r_bad);
                    assert_eq!(clean_bad, 0, "{} {} coin={} CLEAN LEAK: {:016x}", bname, sname, coin, clean_bad);
                    assert_eq!(val_bad, 0, "{} {} coin={} VALUE FAIL: {:016x}", bname, sname, coin, val_bad);
                }
                eprintln!("  I4_624 {} {}: PASS 64/64 x 4 coins (256/256, 0 val/anc/pass/phase errors)!", bname, sname);
            }
            init
        };

        let init_adv = verify_batch("adv64", &batch_adv, &mut rng);
        let _init_fresh = verify_batch("fresh64", &batch_fresh, &mut rng);
        drop(post_rows);
        drop(b);

        // Positive-control mutants: omitting ANY of the 4 phase repayments MUST trigger nonzero phase!
        for (mname, om1, omo, oms, oms2) in [
            ("omit_ms1", true, false, false, false),
            ("omit_s6b_ov", false, true, false, false),
            ("omit_s6b_sp", false, false, true, false),
            ("omit_s6b_sp2", false, false, false, true),
        ] {
            let (bm, _) = emit_div_624_impl(&r_w, &y_w, &clean, &pass, bit0, om1, omo, oms, oms2);
            let (_, _, ph_m, _, _) = run_rows_batch(&bm.rows, width, 65535, &init_adv, 7123);
            assert_ne!(ph_m, 0, "I4_624 mutant {} MUST trigger nonzero phase!", mname);
            eprintln!("  I4_624 mutant {}: CAUGHT phase={:#018x}", mname, ph_m);
        }
        eprintln!("Q624_DIV_624_FULL_CERT_PASS (max_q<=623, 512/512 RAW+POST624, 4/4 mutants caught)");
    }
}


