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
    mbu_sc: Option<u16>,
    pub rows: Vec<Row>,
    pub max_q: u16,
}

impl Builder {
    pub fn new() -> Self {
        Self { spare: false, opt627: false, mbu_sc: None, rows: Vec::new(), max_q: 0 }
    }
    pub fn with_capacity(cap: usize) -> Self {
        Self { spare: false, opt627: false, mbu_sc: None, rows: Vec::with_capacity(cap), max_q: 0 }
    }
    #[inline] pub fn bstore0(&mut self, bit: u16) { self.rows.push([4, bit, NONE, NONE]); }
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
        let old_mbu = self.mbu_sc.take();
        let p = self.rows.len();
        f(self);
        self.mbu_sc = old_mbu;
        debug_assert!(self.rows[p..].iter().all(|r| matches!(r[0], 6 | 8 | 13)), "reverse on non-unitary op");
        self.rows[p..].reverse();
    }

    /// Measurement-based phase uncomputation of a globally clean wire `clean_q` (returning to `|0>` on 100% of basis states).
    /// Automatically degrades to exact pure-NCT when `self.mbu_sc` is `None` (e.g., inside `reverse()` or non-624Q paths).
    pub fn mbu_uncompute<F: FnOnce(&mut Self)>(&mut self, clean_q: u16, dirty_pool: &[u16], min_ccx: usize, f: F) {
        let Some(sc_bit) = self.mbu_sc else {
            f(self);
            return;
        };
        let old_mbu = self.mbu_sc.take();
        let p = self.rows.len();
        f(self);
        self.mbu_sc = old_mbu;
        let body = self.rows.split_off(p);
        crate::point_add::ymask::relay::phase_uncompute_nct_rows(
            clean_q, sc_bit, dirty_pool, min_ccx, &body, &mut self.rows,
        );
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
    fused_shift_624(b,ctrls,acc,m_reg,bit_in,fire,all_wires,false);
}

fn fused_shift_624(
    b: &mut Builder,
    ctrls: &[u16],
    acc: &[u16],
    m_reg: &[u16],
    bit_in: Option<u16>,
    fire: u16,
    all_wires: &[u16],
    clear_input: bool,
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
    if clear_input && ctrls.len() >= 2 && m_len>=16 {
        // Cache the enable in the incoming zero for the circular
        // part. Restore it before exchanging the outgoing high bit.
        b.mcx_dirty(ctrls,fire,pool_rest);
        b.rot_left(&[fire],acc,1,pool_rest);
        b.mbu_uncompute(fire, pool_rest, 2, |b| b.mcx_dirty(ctrls, fire, pool_rest));
        b.cx(fire,acc[0]);
        b.mcx_dirty(&[ctrls,&acc[..1]].concat(),fire,pool_rest);
        b.cx(fire,acc[0]);
    } else if ctrls.len() >= 2 {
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
    b.mbu_uncompute(fire, pool_rest, 2, |b| {
        b.mcx_dirty(ctrls, fire, pool_rest);
        if bit_in.is_some() {
            b.mcx_dirty(&cc_b, fire, pool_rest);
        }
        first_bit_624(b, m_reg, acc, false, ctrls, fire, pool_rest);
    });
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
    short_naf_624_dir(b, a, x, r, _p, f, all, _negate, stream, empty, false);
}

fn short_naf_624_dir(
    b: &mut Builder, a: &[u16], x: &[u16], r: &[u16], _p: &PrimeSpec,
    f: u16, all: &[u16], _negate: impl Fn(&mut Builder), stream: Option<bool>, empty:bool, rev_mode: bool,
) {
    let pool = disjoint_pool(all,&[a,r,&[f]]);
    let tag = &a[1..8];
    let enter = |b: &mut Builder| {
        let steps: Vec<_> = r[9..].iter().enumerate().map(|(i,&q)| {
            let out = (0..7).filter(|j| (i>>j)&1 != 0).map(|j| tag[j]).collect();
            (q,None,out)
        }).collect();
        first_match_624(b,all,&[],&r[..9],&steps);
        b.zero_test(&[],&r[..9],a[0],&pool);
        // a[0] may hold payload for odd r. Gate the rotations
        // separately so that no odd payload is used as an enable.
        b.zero_test(&[],&r[..9],f,&pool);
        b.barrel_rot_right(&[f],&r[9..],tag,&pool);
        b.barrel_rot_right(&[f],&a[9..],tag,&pool);
        b.mbu_uncompute(f, &pool, 2, |b| b.zero_test(&[],&r[..9],f,&pool));
    };
    let digit = |b: &mut Builder, bit: Option<u16>| {
        // When r is odd the first swap deposits the clean input
        // in a[0]. Otherwise a[0] holds the persistent skip flag.
        b.cswap(r[0],f,a[0]);
        b.x(a[0]);
        for &q in &a[1..9] { b.cswap(a[0],f,q); }
        b.x(a[0]);
        for &q in &a[9..] { b.swap(f,q); }
        if let Some(q) = bit { first_bit_624(b,&r[..10],&a[..10],true,&[q],f,&pool); }
        reduce_624(b,r,a,f);
        b.mbu_uncompute(f, &pool, 2, |b| {
            b.x(f);
            if let Some(q) = bit { b.cx(q,f); }
            first_bit_624(b,&r[..10],&a[..10],false,&[],f,&pool);
        });
    };
    // For t=ctz(r), use the position below the arithmetic
    // word as a half unit. On odd words that position is virtual.
    let pad=|b:&mut Builder,j:Option<u16>,invert:bool| {
        if j.is_none() && !invert {return;}
        let mut ctrl=vec![r[0]];
        if let Some(q)=j {ctrl.push(q);if invert {b.x(q);}}
        b.x(r[0]);
        first_bit_624(b,&r[1..10],&a[..9],true,&ctrl,f,&pool);
        b.x(r[0]);
        if let Some(q)=j {if invert {b.x(q);}}
    };
    // For M=2A+1 and next digit j keep S=X-A-1+j.
    // The decision for 2X+j is S>=0. With following digit h,
    // S' = 2S+h-A-j + [S<0]M. In complemented coordinates
    // this is one plain addition with carry j XOR [S<0].
    let word=|b:&mut Builder,bits:&[u16],len:usize| {
        let bit=|i:usize|bits.get(i).copied();
        let center=|b:&mut Builder,j:Option<u16>| {
            pad(b,j,false);
            if let Some(q)=j {b.cx(q,f);}
            let x=[&[f][..],&a[..127]].concat();
            b.ttk_sub(r,&x,Some(a[127]));
            b.cx(r[0],f);
            if let Some(q)=j {b.cx(q,f);}
            pad(b,j,true);
        };
        center(b,bit(0));
        for i in 0..len {
            let j=bit(i);let h=bit(i+1);
            b.cswap(r[0],f,a[0]);
            b.x(a[0]);
            for &q in &a[1..9] {b.cswap(a[0],f,q);}
            b.x(a[0]);
            for &q in &a[9..] {b.swap(f,q);}
            if let Some(q)=h {first_bit_624(b,&r[..10],&a[..10],true,&[q],f,&pool);}
            pad(b,j,true);
            b.x(f);for &q in a {b.cx(f,q);}b.x(f);
            if let Some(q)=j {b.cx(q,f);}
            b.ttk_add(r,&[&[f][..],&a[..127]].concat(),Some(a[127]));
            b.cx(r[0],f);
            if let Some(q)=j {b.cx(q,f);}
            b.x(f);for &q in a {b.cx(f,q);}b.x(f);
            pad(b,j,false);
            b.mbu_uncompute(f, &pool, 2, |b| {
                if let Some(q)=j {b.cx(q,f);}
                if let Some(q)=h {b.cx(q,f);}
                for i in 0..10 {b.cx(r[i+1],a[i]);}
                first_bit_624(b,&r[..10],&a[..10],false,&[],f,&pool);
                for i in 0..10 {b.cx(r[i+1],a[i]);}
            });
        }
        b.reverse(|b|center(b,None));
    };
    let input:Vec<_>=x.iter().rev().copied().collect();
    let ext=disjoint_pool(all,&[x,r,a,&[f]]);
    let z=&ext[..33];
    let d=ext[33];
    let carry_block = |b: &mut Builder| {
        b.cswap(r[0],f,a[0]);
        b.x(a[0]);
        for &q in &a[1..9] { b.cswap(a[0],f,q); }
        b.x(a[0]);
        for &q in &a[9..] { b.swap(f,q); }
        let inject=|b:&mut Builder| first_bit_624(b,&r[..10],&a[..10],true,&[d],f,&pool);
        inject(b);
        extend_c_624(b,x,z,Some(d),all);
        inject(b);
        reduce_624(b,r,a,f);
        b.x(f);
        first_bit_624(b,&r[..10],&a[..10],false,&[],f,&pool);
        // d ^= carry and f ^= carry, with (x,z) still multiplied.
        b.reverse(|b| extend_c_624(b,x,z,Some(d),all));
        extend_c_624(b,x,z,Some(f),all);
    };
    let zx_vec: Vec<u16> = z.iter().rev().chain(x.iter().rev()).copied().collect();
    if rev_mode {
        assert!(!empty && stream.is_none());
        enter(b);
        extend_c_624(b,x,z,None,all);
        b.reverse(|b| word(b,&zx_vec,zx_vec.len()));
        b.reverse(carry_block);
        digit(b,None);
        for &q in z.iter().rev() { digit(b,Some(q)); }
        b.reverse(|b| word(b,&[],x.len()));
        word(b,&input,x.len());
        b.reverse(enter);
        return;
    }
    enter(b);
    if let Some(inverse) = stream {
        // S7a also starts and ends with multiples of 2^ctz(r).
        if inverse {
            b.reverse(|b| { word(b,&[],x.len()); });
        } else {
            word(b,&input,x.len());
        }
        b.reverse(enter);
        return;
    }
    // Accumulate -X with the normal low-zero alignment.
    if empty {
        // From zero a forward Horner pass followed by one modular
        // negation produces -X. Remove the low tag for the negation.
        word(b,&input,x.len());
        b.reverse(enter);
        b.zero_test(&[],a,f,&pool);b.x(f);
        b.xs(r);b.ttk_ctrl_add(&[f],r,a,None,&pool);b.xs(r);
        for &bit in a {b.cx(f,bit);}
        b.mbu_uncompute(f, &pool, 2, |b| { b.x(f); b.zero_test(&[],a,f,&pool); });
        enter(b);
    } else {
        b.reverse(|b|word(b,&input,x.len()));
        word(b,&[],x.len());
    }
    for &q in z { b.reverse(|b| digit(b,Some(q))); }
    b.reverse(|b| digit(b,None));
    // Inject the 34th bit of z+floor(C*X/2^256) into the
    // first shifted unit. Recover this carry in f after reduction.
    carry_block(b);
    word(b,&zx_vec,zx_vec.len());
    b.reverse(|b| extend_c_624(b,x,z,None,all));
    b.reverse(enter);
}

/// Explicit reverse of `horner_with_wrap_impl(b, None, acc, x_reg, m_reg, prime, fire, all_wires, None, false, false, false)`
/// for `Q = 624` (`S6b_restore_012`), enabling forward MBU on `fused_shift_624` (127×) and `short_naf_624` (`word`/`digit`/`enter`)!
fn rev_horner_624(
    b: &mut Builder,
    acc: &[u16],
    x_reg: &[u16],
    m_reg: &[u16],
    prime: &PrimeSpec,
    fire: u16,
    all_wires: &[u16],
) {
    let m_len = m_reg.len();
    let x_len = x_reg.len();
    assert!(b.opt627 && m_len == 128 && x_len == 256 && acc.len() == 128 && is_secp_c_naf(prime));
    let w_lo = m_len - 1;
    let x_lo = &x_reg[..w_lo];
    let pool_x = disjoint_pool(all_wires, &[x_lo]);

    // Rev(Step 5): forward mul_c_inplace_mod2m
    mul_c_inplace_mod2m(b, x_lo, &prime.c_naf, &pool_x);

    // Rev(Step 4): reverse copy_mask / dec / copy_mask / inc
    b.reverse(|b| {
        let pool_cp = disjoint_pool(all_wires, &[acc, m_reg, x_lo]);
        let copy_mask = |b: &mut Builder| {
            for i in 0..w_lo {
                b.mcx_dirty(&[m_reg[i + 1], x_lo[i]], acc[i], &pool_cp);
            }
        };
        copy_mask(b);
        b.dec_dirty(&[], m_reg, None, &pool_cp);
        copy_mask(b);
        b.inc_dirty(&[], m_reg, None, &pool_cp);
    });

    // Rev(Step 3): exact reverse of lines 3758-3784 -> forward fused_shift_624 WITH MBU!
    {
        let (r, reg, n) = (m_reg, acc, m_len);
        let step_fwd = |b: &mut Builder, j: usize, c: &[u16]| {
            let k = (j + 1).min(n - 8);
            fused_shift_624(b, c, &reg[k..], &r[k..], Some(x_lo[j]), fire, all_wires, true);
        };
        b.x(r[0]);
        for j in (n - 8..=w_lo).rev() {
            if j < w_lo {
                step_fwd(b, j, &[r[0], reg[0]]);
            }
            b.prefix_zero_624(&[r[0], r[j]], &r[1..j], reg[0], fire);
        }
        let mut blocks = Vec::new();
        let mut start = 8usize;
        while start < n - 8 {
            let end = (2 * start).min(n - 8);
            blocks.push((start, end));
            start = end;
        }
        for &(start, end) in blocks.iter().rev() {
            let node = |i: usize| if i == start { r[start] } else { r[i - start] };
            let build = |b: &mut Builder, i: usize| b.ccx(node(i - 1), r[i], node(i));
            for i in [end, start] {
                b.prefix_zero_624(&[r[0]], &r[1..i], reg[0], fire);
            }
            b.xs(&r[start..end]);
            for i in start + 1..end {
                build(b, i);
            }
            for i in (start..end).rev() {
                step_fwd(b, i, &[r[0], reg[0], node(i)]);
                if i > start {
                    build(b, i);
                }
                b.x(r[i]);
            }
        }
        for j in (0..8).rev() {
            step_fwd(b, j, &[r[0], reg[0]]);
            if j > 0 {
                b.prefix_zero_624(&[r[0], r[j]], &r[1..j], reg[0], fire);
            }
        }
        b.cx(r[0], reg[0]);
        b.x(r[0]);
    }

    // Rev(Step 2): reverse mul_c_inplace_mod2m
    b.reverse(|b| mul_c_inplace_mod2m(b, x_lo, &prime.c_naf, &pool_x));

    // Rev(Step 1): explicit reverse short_naf_624 WITH MBU!
    short_naf_624_dir(b, acc, x_reg, m_reg, prime, fire, all_wires, |_| unreachable!(), None, false, true);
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
        b.barrel_rot_right(&[en,r[0],a[0]],&word,tag,&pool);
        b.barrel_rot_right(&[en,r[0],a[0]],&a[8..],tag,&pool);
        b.x(r[0]);
    };
    // A clean fire survives the conditional barrel even off band.
    // For a compressed modulus the missing top bit is identified
    // by an even low word and the alignment marker in a[0].
    let shift=|b:&mut Builder| {
        let swap=|b:&mut Builder,c,v| {
            b.cx(f,v);b.mcx_dirty(&[en,c,v],f,&pool);b.cx(f,v);
        };
        swap(b,r[0],a[0]);
        b.x(a[0]);
        for &v in tag {swap(b,a[0],v);}
        b.x(a[0]);
        for &v in &a[8..] {b.cswap(en,f,v);}
    };
    let reduce=|b:&mut Builder| {
        let top=a[127];
        let k=126;
        let marker=|b:&mut Builder,extra:&[u16],target| {
            b.x(r[0]);
            let mut c=vec![r[0],a[0]];c.extend_from_slice(extra);
            b.mcx_dirty(&c,target,&pool);
            b.x(r[0]);
        };
        // Change the top coordinate so that the ordinary implicit-one
        // carry tap fires on equal leading bits in either convention.
        marker(b,&[],top);
        for &v in a {b.cx(en,v);}
        for i in 1..=k {b.cx(r[i],a[i]);}
        b.ccx(en,top,f);
        b.x(a[0]);marker(b,&[en,top],f);b.x(a[0]);
        b.x(top);
        b.mcx_dirty(&[en,top,r[k]],f,&pool);
        for i in (1..k).rev(){b.cx(r[i],r[i+1]);}
        for i in 0..k {b.ccx(a[i],r[i],r[i+1]);}
        b.mcx_dirty(&[en,top,a[k],r[k]],f,&pool);
        b.x(top);
        b.cx(en,f);
        b.mcx_dirty(&[f,a[k],r[k]],top,&pool);
        b.ccx(f,r[k],a[k]);
        for i in (0..k).rev(){
            b.ccx(a[i],r[i],r[i+1]);b.ccx(f,r[i],a[i]);
        }
        for i in 1..k {b.cx(r[i],r[i+1]);}
        b.ccx(f,r[k],top);
        b.cx(f,top);
        for i in 1..=k {b.cx(r[i],a[i]);}
        for &v in a {b.cx(en,v);}
        marker(b,&[f],top);
        marker(b,&[],top);
    };
    let bit=|b:&mut Builder,q:u16| {
        shift(b);
        first_bit_624(b,&r[..9],&a[..9],true,&[en,q],f,&pool);
        reduce(b);
        b.mbu_uncompute(f, &pool, 2, |b| {
            b.ccx(en,q,f);
            first_bit_624(b,&r[..9],&a[..9],false,&[en],f,&pool);
        });
    };
    let ext=disjoint_pool(all,&[r,a,x,&[f]]);
    let z=&ext[..33];
    let d=ext[33];
    // From zero, -2*X needs one forward word and one blank.
    enter(b);
    for &q in x.iter().rev(){bit(b,q);}
    shift(b);reduce(b);
    b.mbu_uncompute(f, &pool, 2, |b| first_bit_624(b,&r[..9],&a[..9],false,&[en],f,&pool));
    b.reverse(enter);
    _negate(b);
    enter(b);
    for &q in z {b.reverse(|b|bit(b,q));}
    let carry_digit=|b:&mut Builder,high:bool| {
        shift(b);
        if high {
            let inject=|b:&mut Builder|first_bit_624(b,&r[..9],&a[..9],true,&[en,d],f,&pool);
            inject(b);
            extend_c_624(b,x,z,Some(d),all);
            inject(b);
        }
        reduce(b);
        if high {
            b.ccx(en,d,f);
            b.reverse(|b| extend_c_624(b,x,z,Some(d),all));
            b.ccx(en,d,f);
            extend_c_624(b,x,z,None,all);
        }
        b.mbu_uncompute(f, &pool, 2, |b| first_bit_624(b,&r[..9],&a[..9],false,&[en],f,&pool));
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
        b.mbu_uncompute(fire, &pool_n, 2, |b| {
            b.zero_test(&en_v, acc, fire, &pool_n);
            b.mcx_dirty(&en_v, fire, &pool_n);
        });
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
        } else if b.opt627 && m_len==128 && (terminal || en.is_none()) {
            // The cleared low positions hold the prefix conjunction
            // in blocks. Every digit is guarded by the block entry.
            let (r,reg,n)=(m_reg,acc,m_len);
            let step=|b:&mut Builder,j:usize,c:&[u16]| {
                let k=(j+1).min(n-8);
                let mut ctrl=en_v.clone();ctrl.extend_from_slice(c);
                b.reverse(|b| fused_shift_624(b,&ctrl,&reg[k..],&r[k..],Some(x_lo[j]),fire,all_wires,true));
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
    let merged = n == 128 && k_lo == 3 && m == 117 && paired_624;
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
            if let Some(q)=input {b.ccx(en,q,fire);}
            for &v in l_rot {b.cswap(en,fire,v);}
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
            b.cx(l_rot[0], l_rot[1]);
            b.mcx_dirty(&[en, r_rot[0], l_rot[1]], l_rot[0], &pool);
            b.cx(l_rot[0], l_rot[1]);
            b.x(r_rot[0]);
            b.reverse(route);
            signed_reduce_624(b,r_rot,l_rot,fire,en,&pool);
            b.cx(en,fire);
            if let Some(q)=input {b.ccx(en,q,fire);}
            first_bit_624(b,r_rot,l_rot,false,&[en],fire,&pool);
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
        // Disabled digits add fire*R modulo 2^m. The flag is
        // unchanged. Each group advances by 256 net digits.
        let settle=|b:&mut Builder| {
            b.x(en);
            b.ttk_ctrl_sub(&[en,fire],&r_rot[..m-8],&l_rot[8..],None,&pool);
            b.x(en);
            restore(b,256);
        };
        let spare=disjoint_pool(all_wires,&[r_rev,l_rev,y_step4]);
        let z=&spare[..33];
        for &q in y_step4.iter().rev(){step(b,Some(q));}
        step(b,None);
        settle(b);
        negate_rot(b);
        for &q in z.iter().chain([&en_j]) { b.reverse(|b| step(b,Some(q))); }
        extend_c_624(b,y_step4,z,Some(en_j),all_wires);
        for &q in [&en_j].into_iter().chain(z.iter().rev()).chain(y_step4.iter().rev()) {
            step(b,Some(q));
        }
        b.reverse(|b| extend_c_624(b,y_step4,z,Some(en_j),all_wires));
        // The second sweep advanced by 255, so credit one
        // extra idle add before repaying 256.
        b.x(en);
        b.ttk_ctrl_add(&[en,fire],r_rot,l_rot,None,&pool);
        b.ttk_ctrl_sub(&[en,fire],&r_rot[..m-8],&l_rot[8..],None,&pool);
        b.x(en);
        restore(b,255);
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
                signed_many_624(b,r_rot,l_rot,fire,ctrl,&loans);
                b.ccx(en,en_j,fire);
                b.mcx_dirty(&[en,en_j,q],fire,&loans);
                first_bit_624(b,r_rot,l_rot,false,ctrl,fire,&loans);
            });
        }
        // Off band the inverse sweeps subtracted (m-1)*fire*R.
        // On band the fire bit is clear at this boundary.
        for j in 0..7 {
            if (m-1)>>j&1!=0 {
                b.ttk_ctrl_add(&[fire],&r_rot[..m-j],&l_rot[j..],None,&pool);
            }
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
    b.mbu_uncompute(en, all_wires, 2, toggle_en);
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
    // In a matched sweep with t>=30, store the shift, marker
    // and up to ten g bits below bit 18. The modulus and remainder
    // now have a zero at bit 126. Use a temporary one there for
    // the length queries, selecting the full 127-bit arithmetic.
    let enter = |b: &mut Builder| {
        let a = l_ext;
        let r = r_ext;
        let pool = disjoint_pool(all_wires, &[r, a, &[fire, en]]);
        let steps: Vec<_> = (30..127).map(|i| {
            let out = (0..7).filter(|j| ((i-18)>>j)&1 != 0).map(|j| a[1+j]).collect();
            (r[i], None, out)
        }).collect();
        first_match_624(b, all_wires, &[], &r[..30], &steps);
        b.zero_test(&[], &r[..30], a[0], &pool);
        b.zero_test(&[en], &r[..30], fire, &pool);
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
        b.mcx_dirty(&[en,r[0],a[0]],fire,&pool);
        b.x(r[0]);
    };
    let shift_left_kfin = |b: &mut Builder, ctrls: &[u16], compact: bool| {
        if compact && !ctrls.is_empty() {
            let pool=disjoint_pool(all_wires,&[r_ext,l_ext,&[fire,en]]);
            let swap=|b:&mut Builder,h,v| {
                b.cx(fire,v);b.mcx_dirty(&[en,h,v],fire,&pool);b.cx(fire,v);
            };
            swap(b,r_ext[0],l_ext[0]);
            b.x(l_ext[0]);
            for &q in &l_ext[1..18]{swap(b,l_ext[0],q);}
            b.x(l_ext[0]);
        } else if compact {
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
        let guarded = virtual_high && ctrls == [en] && bit_in.is_some_and(|q| y.contains(&q));
        let paired = !guarded && virtual_high && fire_cond_on_en && is_secp_c_naf(prime)
            && ctrls == [en] && bit_in.is_some() && bit_in!=Some(high) && bit_in!=Some(ext[36]) && bit_in!=Some(ext[38]);
        let core: &[u16] = if paired { &[] } else { ctrls };
        let compact = (paired || guarded) && bit_in != Some(en);
        let limit = if compact {30} else {k_hi};
        let marker = |b: &mut Builder| {
            if compact {
                b.x(r_ext[0]);
                b.ccx(r_ext[0], l_ext[0], r_ext[126]);
                b.x(r_ext[0]);
            }
        };
        marker(b);
        shift_left_kfin(b, core, compact);
        let high_step = virtual_high && (bit_in == Some(high) || bit_in == Some(ext[36]) || bit_in == Some(ext[38]));
        let read_high=|b:&mut Builder,tgt:u16| {
            if bit_in==Some(ext[38]) {return;}
            if bit_in==Some(high) {toggle_high(b,tgt);return;}
            let d=ext[37];
            let pool=disjoint_pool(all_wires,&[z,&[d,tgt]]);
            for _ in 0..2 {
                b.lt_const(&[d],z,0x1000003d1,tgt,&pool);
                toggle_high(b,d);
            }
        };
        let wrap=virtual_high && bit_in==Some(carry);
        let blank=virtual_high && bit_in==Some(zero);
        if high_step {
            assert_eq!(ctrls, &[en]);
            // A dirty input tap avoids reading r[k_hi], now occupied by
            // the carry. Each injection touches only the low k_fin bits.
            let tap = y[0];
            let pool = disjoint_pool(all_wires, &[r_ext, l_ext, &[fire, en, tap]]);
            for _ in 0..2 {
                read_high(b, tap);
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
        } else if virtual_high && (bit_in.is_none() || guarded) && ctrls==[en] {
            // A blank digit leaves x[0]=0 on the selected branch.
            // Use it to seed the borrow into column one. Disabled
            // words may have either seed and all writes cancel there.
            add_leading_inner_624(b,&[en,fire],&r_ext[k_lo-1..],&l_ext[k_lo..],pool_rest,false);
            xor_l_at_kfin_half(b,&[en],fire,h_k,pool_rest);
            let x=l_ext;
            let a=r_ext;
            let prev=|i:usize|if i==1 {x[0]}else{a[i-1]};
            let maj=|b:&mut Builder,i:usize| {
                b.cx(a[i],x[i]);
                b.cx(a[i],prev(i));
                b.ccx(prev(i),x[i],a[i]);
            };
            let undo=|b:&mut Builder,i:usize,q:u16| {
                b.ccx(prev(i),x[i],a[i]);
                b.ccx(q,prev(i),x[i]);
                b.cx(a[i],x[i]);
                b.cx(a[i],prev(i));
            };
            marker(b);
            let clear_marker=|b:&mut Builder| {
                if guarded {
                    b.zero_test(&[en],&a[k_lo-1..],x[0],pool_rest);
                }
            };
            clear_marker(b);
            b.cx(a[0],x[0]);
            b.xs(&x[1..k_hi]);
            for i in 1..k_lo-1 {maj(b,i);}
            let upper=|b:&mut Builder,back:bool| {
                for i in k_lo-1..k_hi {maj(b,i);}
                if back {
                    b.ccx(fire,a[k_hi-1],x[k_hi]);
                    for i in (k_lo-1..k_hi).rev() {undo(b,i,fire);}
                } else {
                    b.ccx(en,a[k_hi-1],x[k_hi]);
                    for i in (k_lo-1..k_hi).rev() {undo(b,i,en);}
                }
            };
            upper(b,false);
            b.xs(&x[k_lo..k_hi]);
            if guarded {
                // Compression puts every modulus bit below the
                // selector. The zero window denotes the full width.
                xor_l_at_kfin_half(b,&[en],fire,h_k,pool_rest);
                b.cx(x[k_hi],x[k_lo]);
                b.zero_test(&[en,x[k_lo]],&a[k_lo-1..],fire,pool_rest);
                b.cx(x[k_hi],x[k_lo]);
            } else {xor_l_at_kfin_half(b,&[en],fire,h_k,pool_rest);}
            b.xs(&x[k_lo..k_hi]);
            b.reverse(|b|upper(b,true));
            b.cx(en,fire);
            for i in (1..k_lo-1).rev(){undo(b,i,fire);}
            b.cx(a[0],x[0]);
            b.ccx(fire,a[0],x[0]);
            b.cx(en,fire);
            b.xs(&x[1..k_hi]);
            clear_marker(b);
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
        let fire_global_clean = virtual_high && fire_cond_on_en && is_secp_c_naf(prime);
        if fire_global_clean && !paired && !wrap && !high_step {
            b.mbu_uncompute(fire, pool_rest, 2, |b| {
                b.mcx_dirty(ctrls, fire, pool_rest);
                if bit_in.is_some() && !blank {
                    b.mcx_dirty(&cc_b, fire, pool_rest);
                }
                first_bit_624(b, &r_ext[..limit], &l_ext[..limit], false, ctrls, fire, pool_rest);
            });
        } else {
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
            if high_step { read_high(b, fire); }
        }
    };

    let negate_dyn = |b: &mut Builder| {
        let pool_m = disjoint_pool(all_wires, &[r_ext, l_ext, &[en, fire]]);
        let h_k = &pool_m[..span];
        let pool_rest = &pool_m[span..];
        let fire_global_clean = virtual_high && fire_cond_on_en && is_secp_c_naf(prime);
        let toggle_nonzero = |b: &mut Builder| {
            b.cx(en, fire);
            xor_l_at_kfin_half(b, &[en], fire, h_k, pool_rest);
            b.dec_dirty(&[en], l_ext, None, pool_rest);
            xor_l_at_kfin_half(b, &[en], fire, h_k, pool_rest);
            b.inc_dirty(&[en], l_ext, None, pool_rest);
        };
        toggle_nonzero(b);
        if fire_cond_on_en && !fire_global_clean {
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
        if fire_global_clean {
            b.mbu_uncompute(fire, pool_rest, 2, toggle_nonzero);
        } else {
            toggle_nonzero(b);
        }
    };

    // 1. NAF Horner -> l_ext[0..k_fin] = 2^t * ((-P * Z_exact) mod r'_odd)
    if virtual_high && fire_cond_on_en && is_secp_c_naf(prime) {
        let step=|b:&mut Builder,q| double_preserving_g_fused(b,&[en],q);
        // Before the short arms, l[0] is clear. Park the
        // inactive high bit there while the dynamic arm runs.
        let borrow=|b:&mut Builder|{b.x(en);b.cswap(en,fire,l_ext[0]);b.x(en);};
        borrow(b);
        step(b,Some(high));
        enter(b);
        for &q in y.iter().rev() {step(b,Some(q));}
        b.reverse(enter);
        negate_dyn(b);
        // Fold C*Z[254] into the inverse 33-bit prefix. The
        // wrapped subtraction needs one positive unit afterwards.
        step(b,None);
        step(b,None);
        let offset=|b:&mut Builder, fire_clean:bool| {
            toggle_high(b,fire);
            let pool=disjoint_pool(all_wires,&[z,&[en,fire]]);
            for (i,minus) in [(0,false),(4,false),(6,true),(10,false),(32,false)] {
                if fire_clean {
                    if minus {b.inc_dirty(&[fire],&z[i..],None,&pool);}
                    else {b.dec_dirty(&[fire],&z[i..],None,&pool);}
                } else {
                    if minus {b.inc_dirty(&[en,fire],&z[i..],None,&pool);}
                    else {b.dec_dirty(&[en,fire],&z[i..],None,&pool);}
                }
            }
            if fire_clean {
                b.mbu_uncompute(fire, &pool, 2, |b| toggle_high(b, fire));
            } else {
                toggle_high(b,fire);
            }
        };
        offset(b, true);
        enter(b);
        for &q in z {b.reverse(|b|step(b,Some(q)));}
        b.reverse(enter);
        // After the unpaired `for &q in z` sweep, `fire` is dirty on `en == 0`, so guard on `&[en, fire]`.
        b.reverse(|b| offset(b, false));
        b.reverse(|b|step(b,Some(ext[38])));
        step(b,Some(ext[36]));
        enter(b);
        b.reverse(|b|step(b,Some(zero)));
        step(b,Some(carry));
        for &q in z.iter().rev().chain(y.iter().rev()) {step(b,Some(q));}
        b.reverse(|b|extend_c_624(b,y,z,None,all_wires));
        b.reverse(enter);
        borrow(b);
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
    b.mbu_uncompute(en, all_wires, 2, toggle_en);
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
        b.mbu_uncompute(fire, &pool, 2, |b| {
            b.zero_test(&[], reg, fire, &pool);
            b.x(fire);
        });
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
            b.mbu_uncompute(fire, &pool, 2, |b| b.zero_test(&[],&r[..start],fire,&pool));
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
        b.mbu_uncompute(fire, &pool[n..], 2, |b| {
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
        });
        b.mbu_uncompute(aux0, &pool, 2, carry);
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
            b.mbu_uncompute(fire, &pool, 2, |b| {
                b.x(fire);tap(b);
                first_bit_624(b,r,reg,false,&[],fire,&pool);
            });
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










// =========================================================================
// 5. STAGE 7 (`P2` LONG-DIV WITH EXACT BORROW-INTO-k FOR Y = 0, 1!)
// =========================================================================


// =========================================================================
// 6. COMPLETE 7-STAGE G-SCALED REVERSE-WALK DIV CORE
// =========================================================================




#[derive(Clone, Copy)]
enum XModMode<'a> {
    LtFull,                            // x.len() == m_odd.len() and x < m_odd
    LtXTop(bool),                      // x.len() == m_odd.len() - 1 and x + (top<<m-1) < m_odd
    WindowT(usize, &'a [u16]),         // x = x[0..t_hi] + 2^{t_hi} * x_hi_pad, where x_hi_pad.len() == m_odd.len() and x_hi_pad < m_odd!
}



/// Default-on lever switch for Stage 7a `toggle_ov_predicate` 3-even-window collapse (`(1,1)+(2,3)+(4..=n-2)`).
const DIV_S7A_OV_3WIN: bool = true;

/// Default-on lever switch for Stage 2 (`Walk #1`) clean `y[B-1]` spare lease on `spare == false` cores (`ITEM 4`).
const DIV_WALK1_YTOP_SPARE: bool = true;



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


// =========================================================================
// 7. PRODUCTION ENTRY POINTS (`ITEM 4` <= 628 Q, `ITEM 12` <= 627 Q)
// =========================================================================


// Remove the first arithmetic bit at a variable boundary. On the
// selected branch only the low field rotates. All other inputs see
// the route immediately undone.
fn split_out_624(b:&mut Builder, x:&[u16], sh:&[u16], max:usize,
                 en:u16, hi:u16, out:u16, flag:u16, pool:&[u16], flag_clean:bool) {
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
    if flag_clean {
        b.ccx(flag,out,x[0]);
    } else {
        b.mcx_dirty(&[en,flag,out],x[0],pool);
    }
    b.cx(x[0],out);
    if flag_clean {
        b.mbu_uncompute(flag, pool, 2, |b| b.zero_test(&[en],sh,flag,pool));
    } else {
        b.zero_test(&[en],sh,flag,pool);
    }
    b.reverse(gather);
    for &q in x.iter().rev() { b.cswap(en,hi,q); }
    b.cswap(en,hi,out);
}

fn unsplit_624(b:&mut Builder, x:&[u16], sh:&[u16], max:usize,
               en:u16, flag:u16, count:usize, pool:&[u16], flag_clean:bool) {
    for i in 2..=max {
        if count%i==0 {continue;}
        if flag_clean {
            b.eq_const(&[],sh,i,flag,pool);
            b.rot_left(&[flag],&x[..i],count%i,pool);
            b.mbu_uncompute(flag, pool, 2, |b| b.eq_const(&[],sh,i,flag,pool));
        } else {
            b.eq_const(&[en],sh,i,flag,pool);
            b.rot_left(&[en,flag],&x[..i],count%i,pool);
            b.eq_const(&[en],sh,i,flag,pool);
        }
    }
}


/// Dynamic `K >= 11` on `254`-bit `y` (`Q = 624`): packs `Z_exact = q_h * r' + u_mix` (`< 2^255`)
/// into `y[0..254]` + `l_rev[0]` (`Z_exact[254]`), clearing `l_rev[1..k_fin] -> 0`!
/// When `k_fin >= 11`: `r' >= 1024 => q_h < 2^245`, so `y[245..254]` (`9` bits) are ALL `|0>` when `en == 1`!
/// When `en == 0` (`k_fin <= 10`): `r_rev[10..128] === 0^{118}`, so parking `y[245..254] <-> r_rev[10..19]` on `!en`
/// makes all 9 wires `y[245..254]` (`scratch_c`, `top_clean`, `sh_reg[0..7]`) GLOBALLY clean `|0>`!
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
    let k_lo_step = 245usize; // 256 - 11 = 245
    let scratch_c = y[245];
    let top_clean = y[246];
    let sh_reg = &y[247..254]; // 7 bits, globally clean 0 after parking!

    // Complementary-zero parking: when en == 0 (k_fin <= 10), r_rev[10..19] === 0^9;
    // when en == 1 (k_fin >= 11), y[245..254] === 0^9. Swapping on !en makes y[245..254] globally clean |0>!
    let park = |b: &mut Builder| {
        b.x(en);
        for i in 0..9 {
            b.cswap(en, y[245 + i], r_rev[10 + i]);
        }
        b.x(en);
    };
    park(b);

    let toggle_sh_reg = |b: &mut Builder| {
        let word: Vec<_> = r_rev[k_lo-1..n].iter().rev().copied().collect();
        address_624(b, all_wires, en, top_clean, sh_reg, true, &word, |i| i);
    };
    toggle_sh_reg(b);

    let r_rot = &r_rev[0..n];
    let l_rot = &l_rev[0..n];
    {
        let pool_r = disjoint_pool(all_wires, &[r_rot, sh_reg, &[en]]);
        b.barrel_rot_left(&[], r_rot, sh_reg, &pool_r);
        let pool_l = disjoint_pool(all_wires, &[l_rot, sh_reg, &[en]]);
        b.barrel_rot_left(&[], l_rot, sh_reg, &pool_l);
    }

    for j in 0..k_lo_step {
        let yj = y[j];
        let pool = disjoint_pool(all_wires, &[r_rot, l_rot, &[en, top_clean, yj, scratch_c]]);
        b.ccx(en, yj, scratch_c);
        b.ttk_ctrl_add(&[scratch_c], r_rot, l_rot, Some(top_clean), &pool);
        b.mbu_uncompute(scratch_c, &pool, 1, |b| b.ccx(en, yj, scratch_c));
        b.cx(en, yj);
        b.cx(top_clean, yj);
        b.ttk_lt(&[en], l_rot, r_rot, yj, &pool);
        let loans = disjoint_pool(all_wires,&[l_rot,sh_reg,&[en,top_clean,yj,scratch_c]]);
        split_out_624(b,l_rot,sh_reg,max_sh,en,top_clean,yj,scratch_c,&loans,true);
    }
    let loans = disjoint_pool(all_wires,&[l_rot,sh_reg,&[en,scratch_c]]);
    unsplit_624(b,l_rot,sh_reg,max_sh,en,scratch_c,k_lo_step,&loans,true);

    {
        let pool_r = disjoint_pool(all_wires, &[r_rot, sh_reg, &[en]]);
        b.barrel_rot_right(&[], r_rot, sh_reg, &pool_r);
        let pool_l = disjoint_pool(all_wires, &[l_rot, sh_reg, &[en]]);
        b.barrel_rot_right(&[], l_rot, sh_reg, &pool_l);
    }
    toggle_sh_reg(b);
    park(b);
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

    // Case 4: 118..=127. Fire is zero on the band. Z[254] is virtual.
    horner_neg_p_preserving_g_dyn_opt627_impl(b, 118, 127, r_rev, l_rev, y, prime, r_rev[127], all_wires, true, None);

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
        b.mbu_uncompute(en_clean, &pool_e, 2, |b| b.zero_test(&[r_rev[0], r_rev[1]], &r_rev[2..n], en_clean, &pool_e));
    }

    // Case 2: merged 3..117. The shift address takes seven wires.
    horner_neg_p_preserving_g_rotated_impl(b, 3, 117, r_rev, l_rev, y, prime, r_rev[119], all_wires, true, Some(r_rev[120]));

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
    b.mbu_uncompute(en, all_wires, 2, toggle_en);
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
        b.mbu_uncompute(en, all_wires, 2, toggle_g2);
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
        b.mbu_uncompute(en, all_wires, 2, toggle_g3);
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
        b.mbu_uncompute(en, all_wires, 2, toggle_a);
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
        b.mbu_uncompute(en, all_wires, 2, toggle_b);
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
        b.mbu_uncompute(fire, &pool, 2, |b| {
            b.zero_test(&[], reg, fire, &pool);
            b.x(fire);
        });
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
            let digit=|b:&mut Builder|fused_shift_624(
                b,c,&reg[k..],&r[k..],if inverse {Some(y_ext[j])}else{None},
                fire,all_wires,true);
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
    b.mbu_uncompute(*aux0, &d_pool, 2, |b| {
        let pool_k = disjoint_pool(all_wires, &[k]);
        b.inc_dirty(&[], k, None, &pool_k);
        for &sh in &c_bits {
            asym_0fire(b, k, y, sh, false, Some(*aux0));
        }
        for &sh in &c_bits {
            asym_0fire(b, k, y, sh, true, None);
        }
        b.dec_dirty(&[], k, None, &pool_k);
    });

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
    b.mbu_uncompute(fire, pool, 2, |b| enable(b, false));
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
    b.mbu_uncompute(fire, pool, 2, |b| { enable(b, false); enable(b, true); });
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
    b.mbu_uncompute(fire, pool, 2, |b| { enable(b, false); enable(b, true); });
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
        b.mbu_uncompute(fire, &pool, 2, enable);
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
    let pool = disjoint_pool(all, &[k, r, &y[..2], &[f]]);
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
        b.mbu_uncompute(f, &pool, 2, |b| {
            b.x(f);
            b.cx(k[1],f); b.ccx(odd,k[1],f); b.ccx(odd,k[0],f);
            inject(b,f,f);
        });
    };
    // For a run of a single digit j use S=X-A-1+j, M=2A+1.
    // Both j=0 and j=1 use the same signed doubling circuit.
    let ones=|b:&mut Builder,second:bool| {
        let align=|b:&mut Builder| {
            b.x(odd);
            for word in [&r[1..],k] {
                for i in 1..word.len(){b.cswap(odd,word[i-1],word[i]);}
            }
            b.cx(odd,r[127]);
            b.x(odd);
        };
        align(b);
        let a=&r[1..];
        let center=|b:&mut Builder| {
            b.ttk_sub(a,&k[..127],Some(k[127]));
            // j=1 for odd inputs except B=2 in the final sweep. It is
            // also one on 2 mod 4 inputs with a missing high bit.
            b.x(odd);
            if second {
                b.x(odd);b.x(y[0]);b.mcx_dirty(&[odd,y[0],y[1]],f,&pool);b.x(y[0]);b.x(odd);
                b.cx(odd,f);
                b.x(r[127]);b.mcx_dirty(&[odd,r[127],y[1]],f,&pool);b.x(r[127]);
                b.dec_dirty(&[f],k,None,&pool);
                b.mbu_uncompute(f, &pool, 2, |b| {
                    b.x(odd);b.x(y[0]);b.mcx_dirty(&[odd,y[0],y[1]],f,&pool);b.x(y[0]);b.x(odd);
                    b.cx(odd,f);
                    b.x(r[127]);b.mcx_dirty(&[odd,r[127],y[1]],f,&pool);b.x(r[127]);
                });
            }else{b.dec_dirty(&[odd],k,None,&pool);}
            b.x(odd);
        };
        center(b);
        for _ in 0..222 {
            for &q in k {b.swap(f,q);}
            b.cx(f,k[0]);b.x(f);
            for &q in k {b.cx(f,q);}
            b.ttk_add(a,&k[..127],Some(k[127]));
            for &q in k {b.cx(f,q);}
            b.x(f);b.cx(k[0],f);b.cx(a[0],f);
        }
        b.reverse(center);
        b.reverse(align);
    };
    let sweep=|b:&mut Builder,mode:usize| {
        // P has ones from bit 33 through 255. 2P has ones
        // from bit 34 through 256.
        if mode==2 {digit(b,2,256);}
        ones(b,mode==2);
        for j in (0..34).rev(){digit(b,mode,j);}
    };
    let negate=|b:&mut Builder,ctl:&[u16]| {
        // Called only on nonzero selected words.
        b.mcx_dirty(ctl,f,&pool);
        b.xs(r); b.ttk_ctrl_add(&[f],r,k,None,&pool); b.xs(r);
        for &q in k {b.cx(f,q);}
        b.mbu_uncompute(f, &pool, 2, |b| b.mcx_dirty(ctl, f, &pool));
    };
    // For odd r, scale and add P to obtain P*(1-B).
    sweep(b,1);
    b.zero_test(&[odd],k,y[1],&pool);
    // Negate the nonzero odd lanes and invert the same sweep.
    // This gives P*(B-2)/2^256. Even lanes have simply unwound.
    // Here y0=[B!=0] and y1=[B>=2]. Negate for B=0,2,3.
    b.x(y[0]); b.cx(y[0],y[1]); b.x(y[0]);
    negate(b,&[odd,y[1]]);
    b.x(y[0]); b.cx(y[0],y[1]); b.x(y[0]);
    b.reverse(|b|sweep(b,1));
    b.zero_test(&[odd],k,y[0],&pool);
    negate(b,&[odd,y[0],y[1]]);
    // One inverse double admits the 257th constant bit.
    b.reverse(|b|digit(b,0,0));
    sweep(b,2);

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
    const BIG4_RELAY_SC: u16 = 65032;
    const BIG4_MBU_SC: u16 = 65033;
    b.mbu_sc = Some(BIG4_MBU_SC);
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
        crate::point_add::ymask::relay::emit_2n1_canonical_mbu(&cfg_2n1, &cache, BIG4_RELAY_SC, |r| {
            b.rows.push(r);
        })
        .expect("S2_Walk1 emit_2n1_canonical_mbu");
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
        b.mbu_uncompute(fire_s3a, &all_wires, 2, |b| toggle_rp_ge3(b, fire_s3a));
        negate_lrev_mod_rp_noscratch(&mut b, en_neg);
        toggle_rp_ge3(&mut b, fire_s3a);
        b.ccx(fire_s3a, y[0], en_neg);
        xor_gt_half_rp_noscratch(&mut b, fire_s3a, y[0]);
        b.mbu_uncompute(fire_s3a, &all_wires, 2, |b| toggle_rp_ge3(b, fire_s3a));
    }
    {
        let fire_s3a = y[253];
        toggle_rp_eq2(&mut b, fire_s3a);
        b.cx(fire_s3a, l_rev[0]);
        b.ccx(fire_s3a, y[0], l_rev[0]);
        b.ccx(fire_s3a, l_rev[0], y[0]);
        b.mbu_uncompute(fire_s3a, &all_wires, 2, |b| toggle_rp_eq2(b, fire_s3a));
    }
    {
        let fire_s3a = y[253];
        b.x(fire_s3a);
        toggle_rp_eq1(&mut b, fire_s3a);
        let pool_y = disjoint_pool(&all_wires, &[&y[0..253], &[fire_s3a]]);
        b.rot_right(&[fire_s3a], &y[0..253], 1, &pool_y);
        b.mbu_uncompute(fire_s3a, &all_wires, 2, |b| {
            toggle_rp_eq1(b, fire_s3a);
            b.x(fire_s3a);
        });
    }
    {
        let en = r_rev[n];
        for kv in 1..=10usize {
            let pool_e = disjoint_pool(&all_wires, &[&r_rev[kv - 1..n], &[en]]);
            b.zero_test(&[r_rev[kv - 1]], &r_rev[kv..n], en, &pool_e);
            pack_z_exact_fixed_k(&mut b, en, &r_rev, &l_rev, &y, kv, r_rev[n - 1], &all_wires);
            b.mbu_uncompute(en, &pool_e, 2, |b| b.zero_test(&[r_rev[kv - 1]], &r_rev[kv..n], en, &pool_e));
        }
        {
            let pool_e = disjoint_pool(&all_wires, &[&r_rev[10..n], &[en]]);
            b.x(en);
            b.zero_test(&[], &r_rev[10..n], en, &pool_e);
            pack_z_exact_dyn_ge11_254(&mut b, en, &r_rev, &l_rev, &y, &all_wires);
            b.mbu_uncompute(en, &pool_e, 2, |b| {
                b.zero_test(&[], &r_rev[10..n], en, &pool_e);
                b.x(en);
            });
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
        stage3b_horner_w_preserving_g_624(&mut b, &r_rev, &l_rev, &y, &prime, &all_wires);
        b.zero_test(&[r_rev[1]], &z2, l_rev[0], &pool_eq2);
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
        b.mbu_uncompute(en_neg, &all_wires, 2, toggle_en_neg_sign);
        b.hmr(sign, m_s1);
    }
    {
        let en_ge3 = r_rev[n];
        toggle_rp_ge3(&mut b, en_ge3);
        xor_gt_half_rp_noscratch(&mut b, en_ge3, sign);
        b.mbu_uncompute(en_ge3, &all_wires, 2, |b| toggle_rp_ge3(b, en_ge3));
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
        crate::point_add::ymask::relay::emit_scaled_mbu(&cfg_2n1, BIG4_RELAY_SC, |r| {
            b.rows.push(r);
        })
        .expect("S4_Walk2 emit_scaled_mbu");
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
        b.mbu_uncompute(aux0, &pool, 2, |b| {
            toggle_2x_eq_r_ctrl(b, &[sign], &k_w, aux0);
            b.zero_test(&[sign], &k_w, aux0, &pool);
            b.cx(sign, aux0);
        });
        b.mbu_uncompute(sign, &pool, 2, |b| {
            toggle_2x_gt_r_ctrls(b, &[], &k_w, sign);
            b.zero_test(&[], &k_w, sign, &pool);
        });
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
        b.mbu_uncompute(sign, &pool_s, 2, |b| {
            toggle_2x_eq_r_ctrl(b, &[], &k_w, sign);
            b.zero_test(&[], &k_w, sign, &pool_s);
            b.x(sign);
        });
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
        b.mbu_uncompute(sign, &pool_k, 2, |b| {
            b.zero_test(&[], &k_w, sign, &pool_k);
            b.x(aux0);
            toggle_2x_eq_r_ctrl(b, &[aux0], &k_w, sign);
            b.x(aux0);
        });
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
        b.mbu_uncompute(sign_mut, &pool_s, 2, |b| b.zero_test(&[], &k_w, sign_mut, &pool_s));
    }

    // 5.3f: Restore y[255] = sign_mut (= 0), pack 256-bit Z_k!
    y.push(sign_mut);
    assert_eq!(y.len(), 256);
    pack_reduced_624(&mut b, &r_w, &mut y, &mut k_w, &mut aux0, &all_wires);
    mark_stage("S5_Swap_Hmr_Zk", &mut b.rows, &mut prev_len);

    // ---- STAGE 6a: Compute R_r = (-P * Z_k) mod r (4-Horner using ONLY aux0!) ----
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
        crate::point_add::ymask::relay::emit_2n1_canonical_mbu(&cfg_fwd, &[y[1] as i32], BIG4_RELAY_SC, |r| {
            b.rows.push(r);
        })
        .expect("S6b_Walk3 emit_2n1_canonical_mbu");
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
        crate::point_add::ymask::relay::emit_2n1_canonical_mbu(&cfg_back, &[y[1] as i32], BIG4_RELAY_SC, |r| {
            b.rows.push(r);
        })
        .expect("S6b_Walk4 emit_2n1_canonical_mbu");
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
        rev_horner_624(&mut b, &k_w, &y, &r_w, &prime, aux0, &all_wires);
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
        b.bstore0(BIG4_MBU_SC);
        mark_stage("S7c_PermRestore", &mut b.rows, &mut prev_len);
    }

    (b, sc)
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
        let mut st = crate::sim::SimExecState::new();
        let mut buf: Vec<crate::circuit::Op> = Vec::with_capacity(65536);
        for chunk in rows.chunks(65536) {
            buf.clear();
            for &r in chunk {
                buf.push(row_to_op(r));
            }
            sim.apply_chunk(&mut st, buf.iter());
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
                matches!(row[0], 4 | 6 | 7 | 8 | 9 | 12 | 13 | 15 | 16),
                "RAW row {} has disallowed kind {}",
                idx, row[0]
            );
            let check_bit = |bt: u16| {
                if bt != NONE {
                    assert!(
                        (bt >= bit0 && bt < bit0 + 132) || (65032..=65199).contains(&bt),
                        "RAW row {} kind {} bit {} outside allowed [{}..{}, 65032..=65199]",
                        idx, row[0], bt, bit0, bit0 + 132
                    );
                }
            };
            match row[0] {
                4 | 15 => check_bit(row[1]),
                7 => check_bit(row[2]),
                9 => {
                    assert_ne!(row[1], row[2], "RAW row {} kind 9 alias ({},{})", idx, row[1], row[2]);
                    check_bit(row[3]);
                }
                12 => check_bit(row[2]),
                8 => assert_ne!(row[1], row[2], "RAW row {} kind 8 alias ({},{})", idx, row[1], row[2]),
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
                let mut exec_t_sum = 0.0f64;
                for coin in 0..4u64 {
                    let (out_q, out_b, phase, toff_exec, _) =
                        run_rows_batch(stream, width, 65535, &init, 6240 + coin * 37);
                    exec_t_sum += toff_exec as f64 / 64.0;
                    let mut sc_leak = 0u64;
                    for bi in 65032..=65199 { sc_leak |= out_b[bi]; }
                    assert_eq!(sc_leak, 0, "{} {} coin={} SCRATCH BIT LEAK: {:016x}", bname, sname, coin, sc_leak);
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
                    }
                    assert_eq!(phase, 0, "{} {} coin={} PHASE FAIL: {:016x}", bname, sname, coin, phase);
                    assert_eq!(pass_bad, 0, "{} {} coin={} PASS CORRUPT: {:016x}", bname, sname, coin, pass_bad);
                    assert_eq!(r_bad, 0, "{} {} coin={} R CORRUPT: {:016x}", bname, sname, coin, r_bad);
                    assert_eq!(clean_bad, 0, "{} {} coin={} CLEAN LEAK: {:016x}", bname, sname, coin, clean_bad);
                    assert_eq!(val_bad, 0, "{} {} coin={} VALUE FAIL: {:016x}", bname, sname, coin, val_bad);
                }
                eprintln!("  I4_624 {} {}: PASS 64/64 x 4 coins (256/256, avg_exec_T={:.1}, 0 val/anc/pass/phase/bit errors)!", bname, sname, exec_t_sum / 4.0);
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

    #[test]
    #[ignore]
    fn bench_big4_prod_post624_and_profile() {
        use crate::point_add::cuts_624_wire::{layout_canonical_624, wired_i10_624, wired_i12_624, wired_i2_624, wired_i4_624};
        use crate::point_add::ymask::relay::relay_2n1_tests::run_prod_post624_rows;

        let clean_entry: Vec<i32> = (128..256).chain(std::iter::once(623)).collect();
        let eval_seg = |label: &str, rows: &[Row], ci: &[i32]| {
            let (ops, ccx, ccz, hmr, maxq, maxb, out_ops) = run_prod_post624_rows(rows, ci);
            let mut rs = 0x1234_5678_9abc_def0u64;
            let mut iq = vec![0u64; 624];
            for q in 0..128 { iq[q] = splitmix64(&mut rs); }
            iq[3] = u64::MAX;
            for q in 256..511 { iq[q] = splitmix64(&mut rs); }
            for q in 512..623 { iq[q] = splitmix64(&mut rs); }
            let mut sx = make_xof(0x9e37_79b9_7f4a_7c15);
            let mut sim = crate::sim::Simulator::new(624, 65_536, &mut sx);
            sim.qubits.copy_from_slice(&iq); sim.bits[768] = u64::MAX;
            let mut st = crate::sim::SimExecState::new();
            sim.apply_chunk(&mut st, out_ops.iter());
            assert_eq!((65032..=65199).fold(0u64, |a, b| a | sim.bits[b]), 0, "{label} sc leak");
            let exec_t = sim.stats.toffoli_gates as f64 / 64.0;
            eprintln!("[{label}] RAW ops={} T={} hmr={} | PROD_BODY ops={ops} static_T={} (ccx={ccx} ccz={ccz}) exec_T={exec_t:.1} hmr={hmr} max_q={maxq} max_bit={maxb}",
                rows.len(), count_ccx(rows), rows.iter().filter(|r| r[0] == 12).count(), ccx + ccz);
            (ops, ccx + ccz, hmr, exec_t, out_ops)
        };
        let ((i2, _), (i4, _), (i10, _), (i12, _)) = (wired_i2_624(), wired_i4_624(), wired_i10_624(), wired_i12_624());
        let r_i2 = eval_seg("I2_624 real_entry", &i2, &[]);
        let r_i2c = eval_seg("I2_624 clean_entry", &i2, &clean_entry);
        let r_i10 = eval_seg("I10_624 real_entry", &i10, &[]);
        let r_i4 = eval_seg("I4_624 real_entry", &i4, &[]);
        let r_i4c = eval_seg("I4_624 clean_entry", &i4, &clean_entry);
        let r_i12 = eval_seg("I12_624 real_entry", &i12, &[]);

        // 3-Sim verify I4_624 PROD_BODY (ALL1 / ZERO / AAAA)
        let lay = layout_canonical_624();
        let (mut rv, mut iq, mut exp_l) = (0x55aa_55aa_1234_5678u64, vec![0u64; 624], vec![U256::ZERO; 64]);
        for lane in 0..64 {
            let r_val = loop { let v = U256::from_limbs([splitmix64(&mut rv), splitmix64(&mut rv), 0, 0]); if v >= U256::from(8u64) { break v; } };
            let y_val = U256::from_limbs([splitmix64(&mut rv), splitmix64(&mut rv), splitmix64(&mut rv), splitmix64(&mut rv) & ((1u64 << 63) - 1)]);
            exp_l[lane] = secp_mul(y_val, secp_inv(r_val));
            for i in 0..128 { if r_val.bit(i) { iq[lay.r[i] as usize] |= 1 << lane; } }
            for i in 0..256 { if y_val.bit(i) { iq[lay.y[i] as usize] |= 1 << lane; } }
            for &p in &lay.pass { if splitmix64(&mut rv) & 1 != 0 { iq[p as usize] |= 1 << lane; } }
        }
        for (tag, m768) in [("ALL1", u64::MAX), ("ZERO", 0u64), ("AAAA", 0xaaaa_aaaa_aaaa_aaaa)] {
            let mut sx = make_xof(0xdead_beef_cafe_0000 ^ m768);
            let mut sim = crate::sim::Simulator::new(624, 65_536, &mut sx);
            sim.qubits.copy_from_slice(&iq); sim.bits[768] = m768;
            let mut st = crate::sim::SimExecState::new(); sim.apply_chunk(&mut st, r_i4c.4.iter());
            assert_eq!((65032..=65199).fold(0u64, |a, b| a | sim.bits[b]), 0, "I4 {tag} sc leak");
            assert_eq!(sim.phase, 0, "I4 {tag} phase");
            for &q in lay.pass.iter().chain(&lay.r) { assert_eq!(sim.qubits[q as usize], iq[q as usize], "I4 {tag} spec"); }
            for &q in &lay.clean { assert_eq!(sim.qubits[q as usize], 0, "I4 {tag} clean"); }
            for lane in 0..64 {
                let mut l_got = [0u64; 4]; let mut l_in = [0u64; 4];
                for i in 0..256 {
                    if (sim.qubits[lay.y[i] as usize] >> lane) & 1 != 0 { l_got[i / 64] |= 1 << (i % 64); }
                    if (iq[lay.y[i] as usize] >> lane) & 1 != 0 { l_in[i / 64] |= 1 << (i % 64); }
                }
                assert_eq!(U256::from_limbs(l_got), if (m768 >> lane) & 1 != 0 { exp_l[lane] } else { U256::from_limbs(l_in) });
            }
        }
        eprintln!("I4_624 FULL PROD_POST624 3-SIM (ALL1 / ZERO / AAAA): PASS!");
        let (to, ts, te, th) = (r_i2.0 + r_i10.0 + r_i4.0 + r_i12.0, r_i2.1 + r_i10.1 + r_i4.1 + r_i12.1, r_i2.3 + r_i10.3 + r_i4.3 + r_i12.3, r_i2.2 + r_i10.2 + r_i4.2 + r_i12.2);
        let (toc, tsc, tec, thc) = (2 * (r_i2c.0 + r_i4c.0), 2 * (r_i2c.1 + r_i4c.1), 2.0 * (r_i2c.3 + r_i4c.3), 2 * (r_i2c.2 + r_i4c.2));
        eprintln!("=== BIG-4 TOTAL (real_entry)  ops={to} static_T={ts} exec_T={te:.1} Hmr={th} (dT_exec={:+.1}, dOps={:+}, dHmr={:+}, T_exec/Hmr={:.2})",
            te - 79_836_100.0, to as i64 - 196_145_040, th as i64 - 2876, (79_836_100.0 - te) / (th as f64 - 2876.0).max(1.0));
        eprintln!("=== BIG-4 TOTAL (clean_entry) ops={toc} static_T={tsc} exec_T={tec:.1} Hmr={thc} (dT_exec={:+.1}, dOps={:+}, dHmr={:+}, T_exec/Hmr={:.2})",
            tec - 79_836_100.0, toc as i64 - 196_145_040, thc as i64 - 2876, (79_836_100.0 - tec) / (thc as f64 - 2876.0).max(1.0));
    }
}


