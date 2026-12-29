//! Classical layer (`cl.rs` v2 — Track A Pillar A2.1 `LEVER_CL_BITSTORE_OPT`):
//! Run-time classical values (functions of the second point) as little-endian vectors of classical bit ids,
//! computed with the benchmark's classical ops (`BitInvert` / `BitStore0` / `BitStore1` with an optional
//! condition bit, `Push` / `Pop` condition).
//!
//! When `LEVER_CL_BITSTORE_OPT` is active (default `true`, inert `DEV_CL_BITSTORE_OPT=0` override restores
//! parent ops bit-for-bit):
//!   - `add`:       5 ops/bit zero-scratch `BitStore0` full adder (down from 8 ops/bit = -37.5%, 0 Push/Pop)
//!   - `sub`:       6 ops/bit zero-scratch direct borrow subtractor (down from 10 ops/bit = -40%, 0 Push/Pop)
//!   - `add_const`: 2 ops (`k=0`) / 3 ops (`k=1`) zero-scratch `BitStore0/1` (down from 5/8 ops = -60%)
//!   - `ge_const`:  1 op (`add=1`) / 3 ops (`add=0`) complemented carry `nc=!c` (down from 8/4 ops = -60%)
//!   - `canon`:     in-place `Push(f); add_const; Pop` (eliminates copy + assign_if; 1 pass for `addp`/`add_constp`/`negp`)
//!   - `dbl_p`:     1-bit shift + single `canon_once` (1,537 ops vs 8,573 `addp(a,a)` = -82.1%; auto-dispatched when `a == b`!)
//!   - `halve_p`:   conditional `+p` + 1-bit right shift (~1,200 ops vs ~170k+ `mul_constp(a, 2^{-1})`; auto-dispatched!)
//!   - `sum_columns`: 7-op FA / 4-op HA (0 Push/Pop)
//!   - `inverse`:   direct borrow `sub` + 2/3-op `add_const` (3.57M vs 5.69M = -37.2%, -2.11M ops/call!)
//!
//! All identities work identically outside and inside active `PushCondition` scopes.

use super::Row;
use std::collections::VecDeque;
use std::sync::atomic::{AtomicBool, AtomicU8, Ordering};

const NONE: u16 = u16::MAX;
pub type V = Vec<u16>;

/// Compile-time default-on switch for Pillar A2.1 (`cl.rs` BitStore0/1 engine).
pub const LEVER_CL_BITSTORE_OPT: bool = true;

/// Global enable flag (set to `lever_enabled(LEVER_CL_BITSTORE_OPT, "DEV_CL_BITSTORE_OPT")` by ops-first builds;
/// defaults to `LEVER_CL_BITSTORE_OPT` unless explicitly overridden via `DEV_CL_BITSTORE_OPT=0` or `set_cl_bitstore_opt`).
pub static CL_BITSTORE_OPT_OVERRIDE: AtomicU8 = AtomicU8::new(0); // 0 = follow compile/env default, 1 = force OFF, 2 = force ON
pub static DEV_CL_BITSTORE_OPT_BREAK: AtomicU8 = AtomicU8::new(0);
pub static CL_FORCE_OFF_LEGACY: AtomicBool = AtomicBool::new(false);

thread_local! {
    /// Thread-local guard forcing legacy `cl.rs` op lengths inside `data/scans.trc` unpacking
    /// (`mod.rs::scans` / `decode_patch0_and_patch15_626`) without racing parallel threads.
    pub static CL_BITSTORE_OPT_TLS_OFF: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// Execute `f` with `LEVER_CL_BITSTORE_OPT` disabled on the current thread (panic- & thread-safe).
pub fn with_cl_bitstore_opt_disabled<T>(f: impl FnOnce() -> T) -> T {
    struct Guard(bool);
    impl Drop for Guard {
        fn drop(&mut self) {
            CL_BITSTORE_OPT_TLS_OFF.with(|c| c.set(self.0));
        }
    }
    let prev = CL_BITSTORE_OPT_TLS_OFF.with(|c| c.replace(true));
    let _g = Guard(prev);
    f()
}

#[inline]
pub fn cl_bitstore_opt_enabled() -> bool {
    if CL_BITSTORE_OPT_TLS_OFF.with(|c| c.get()) {
        return false;
    }
    if CL_FORCE_OFF_LEGACY.load(Ordering::Relaxed) {
        return false;
    }
    match CL_BITSTORE_OPT_OVERRIDE.load(Ordering::Relaxed) {
        1 => return false,
        2 => return true,
        _ => {}
    }
    match std::env::var("DEV_CL_BITSTORE_OPT").as_deref() {
        Ok("0") => false,
        Ok("1") => true,
        _ => LEVER_CL_BITSTORE_OPT,
    }
}

#[inline]
pub fn cl_bitstore_break_code() -> u8 {
    let r = DEV_CL_BITSTORE_OPT_BREAK.load(Ordering::Relaxed);
    if r != 0 {
        return r;
    }
    match std::env::var("DEV_CL_BITSTORE_OPT_BREAK") {
        Ok(s) => s.trim().parse::<u8>().unwrap_or(0),
        Err(_) => 0,
    }
}

// ---- small unsigned big integers (64-bit limbs, little-endian) for the build-time constants
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Big(pub Vec<u64>);
impl Big {
    pub fn from_u64(x: u64) -> Big { Big(vec![x]) }
    pub fn from_le_bytes(b: &[u8]) -> Big { let mut v = vec![0u64; (b.len() + 7) / 8 + 1]; for (i, &x) in b.iter().enumerate() { v[i / 8] |= (x as u64) << (8 * (i % 8)); } Big(v) }
    pub fn bit(&self, i: usize) -> bool { let w = i / 64; w < self.0.len() && (self.0[w] >> (i % 64)) & 1 == 1 }
    pub fn bitlen(&self) -> usize { for w in (0..self.0.len()).rev() { if self.0[w] != 0 { return 64 * w + 64 - self.0[w].leading_zeros() as usize; } } 0 }
    pub fn is_zero(&self) -> bool { self.0.iter().all(|&x| x == 0) }
    pub fn pow2(n: usize) -> Big { let mut v = vec![0u64; n / 64 + 1]; v[n / 64] = 1 << (n % 64); Big(v) }
    pub fn add(&self, o: &Big) -> Big { let n = self.0.len().max(o.0.len()) + 1; let mut v = vec![0u64; n]; let mut c = 0u128; for i in 0..n { let s = *self.0.get(i).unwrap_or(&0) as u128 + *o.0.get(i).unwrap_or(&0) as u128 + c; v[i] = s as u64; c = s >> 64; } Big(v) }
    /// self - o (self >= o)
    pub fn sub(&self, o: &Big) -> Big { let n = self.0.len().max(o.0.len()); let mut v = vec![0u64; n]; let mut br = 0i128; for i in 0..n { let d = *self.0.get(i).unwrap_or(&0) as i128 - *o.0.get(i).unwrap_or(&0) as i128 - br; if d < 0 { v[i] = (d + (1i128 << 64)) as u64; br = 1; } else { v[i] = d as u64; br = 0; } } assert!(br == 0, "big subtraction"); Big(v) }
    pub fn shl(&self, k: usize) -> Big { let mut v = vec![0u64; self.0.len() + k / 64 + 1]; for (i, &x) in self.0.iter().enumerate() { v[i + k / 64] |= x << (k % 64); if k % 64 != 0 { v[i + k / 64 + 1] |= x >> (64 - k % 64); } } Big(v) }
    pub fn lt(&self, o: &Big) -> bool { let n = self.0.len().max(o.0.len()); for i in (0..n).rev() { let a = *self.0.get(i).unwrap_or(&0); let b = *o.0.get(i).unwrap_or(&0); if a != b { return a < b; } } false }
    pub fn to_u64(&self) -> u64 { assert!(self.bitlen() <= 64, "constant too large"); self.0[0] }
    pub fn eq_val(&self, o: &Big) -> bool {
        let n = self.0.len().max(o.0.len());
        for i in 0..n {
            if *self.0.get(i).unwrap_or(&0) != *o.0.get(i).unwrap_or(&0) {
                return false;
            }
        }
        true
    }
}
/// p = 2^256 - 2^32 - 977 and c = 2^32 + 977
pub fn p256() -> Big { Big::pow2(256).sub(&Big::from_u64((1u64 << 32) + 977)) }
fn cp() -> Big { Big::from_u64((1u64 << 32) + 977) }
/// 2^{-1} mod p = (p + 1) / 2 = 2^255 - 2^31 - 488
fn inv2_mod_p() -> Big {
    // p = 0xFFFF_FFFF_FFFF_FFFF_FFFF_FFFF_FFFF_FFFF_FFFF_FFFF_FFFF_FFFF_FFFF_FFFE_FFFF_FC2F
    // (p + 1) / 2 = 0x7FFF_FFFF_FFFF_FFFF_FFFF_FFFF_FFFF_FFFF_FFFF_FFFF_FFFF_FFFF_FFFF_FFFF_7FFF_FE18
    Big(vec![
        0xFFFF_FFFF_7FFF_FE18,
        0xFFFF_FFFF_FFFF_FFFF,
        0xFFFF_FFFF_FFFF_FFFF,
        0x7FFF_FFFF_FFFF_FFFF,
    ])
}

pub struct Cl { pub next: usize, limit: usize, depth: usize, carry: V }
impl Cl {
    pub fn new(first: usize, limit: usize) -> Cl { let mut c = Cl { next: first, limit, depth: 0, carry: Vec::new() }; c.carry = c.vec(1400); c }
    // ---- primitives
    #[inline] fn xor(&mut self, e: &mut dyn FnMut(Row), t: u16, a: u16) { e([3, t, a, NONE]); }
    #[inline] fn not(&mut self, e: &mut dyn FnMut(Row), t: u16) { e([3, t, NONE, NONE]); }
    #[inline] fn clr(&mut self, e: &mut dyn FnMut(Row), t: u16) { e([4, t, NONE, NONE]); }
    #[inline] fn set(&mut self, e: &mut dyn FnMut(Row), t: u16) { e([5, t, NONE, NONE]); }
    #[inline] fn store0(&mut self, e: &mut dyn FnMut(Row), t: u16, cond: u16) { e([4, t, cond, NONE]); }
    #[inline] fn store1(&mut self, e: &mut dyn FnMut(Row), t: u16, cond: u16) { e([5, t, cond, NONE]); }
    #[inline] fn push(&mut self, e: &mut dyn FnMut(Row), c: u16) { self.depth += 1; e([15, c, NONE, NONE]); }
    #[inline] fn pop(&mut self, e: &mut dyn FnMut(Row)) { self.depth -= 1; e([16, NONE, NONE, NONE]); }
    fn bit(&mut self) -> u16 { assert!(self.next < self.limit, "classical bits exhausted"); self.next += 1; (self.next - 1) as u16 }
    pub fn vec(&mut self, n: usize) -> V { (0..n).map(|_| self.bit()).collect() }
    pub fn release(&mut self, e: &mut dyn FnMut(Row), m: usize) { assert!(self.depth == 0, "release inside a conditional block"); for t in (m..self.next).rev() { e([4, t as u16, NONE, NONE]); } self.next = m; }
    pub fn keep(&mut self, e: &mut dyn FnMut(Row), m: usize, v: &[u16]) -> V {
        if v.iter().enumerate().any(|(i, &t)| (t as usize) < m + v.len() && t as usize != m + i) { let c = self.vec(v.len()); for i in 0..v.len() { self.xor(e, c[i], v[i]); } return self.keep(e, m, &c); }
        for i in 0..v.len() { if v[i] as usize != m + i { self.clr(e, (m + i) as u16); self.xor(e, (m + i) as u16, v[i]); } }
        for t in (m + v.len()..self.next).rev() { e([4, t as u16, NONE, NONE]); } self.next = m + v.len(); (m..m + v.len()).map(|x| x as u16).collect() }
    // ---- values
    fn const_vec(&mut self, e: &mut dyn FnMut(Row), k: &Big, n: usize) -> V { let v = self.vec(n); for i in 0..n { if k.bit(i) { self.set(e, v[i]); } } v }
    fn copy(&mut self, e: &mut dyn FnMut(Row), a: &[u16]) -> V { let v = self.vec(a.len()); for i in 0..a.len() { self.xor(e, v[i], a[i]); } v }
    fn copy_into(&mut self, e: &mut dyn FnMut(Row), t: &[u16], a: &[u16]) { for i in 0..t.len() { self.clr(e, t[i]); if i < a.len() { self.xor(e, t[i], a[i]); } } }

    /// B += A (+ cin) mod 2^|B|; returns the last carry bit (or NONE)
    pub fn add(&mut self, e: &mut dyn FnMut(Row), b: &[u16], a: &[u16], cin: u16, cout: u16) -> u16 {
        let n = b.len();
        if !cl_bitstore_opt_enabled() {
            let mut c = cin;
            for i in 0..n {
                let bb = b[i]; let c2 = self.carry[i]; self.clr(e, c2);
                if i < a.len() {
                    let aa = a[i]; self.xor(e, bb, aa); self.xor(e, c2, aa);
                    self.push(e, bb); self.xor(e, c2, aa); if c != NONE { self.xor(e, c2, c); } self.pop(e);
                    if c != NONE { self.xor(e, bb, c); }
                } else if c != NONE {
                    self.push(e, bb); self.xor(e, c2, c); self.pop(e); self.xor(e, bb, c);
                } else { break; }
                c = c2;
            }
            if cout != NONE && c != NONE { self.xor(e, cout, c); }
            return c;
        }
        let brk = cl_bitstore_break_code();
        let cr = self.carry[0];
        let mut has_c = false;
        if cin != NONE {
            self.clr(e, cr);
            self.xor(e, cr, cin);
            has_c = true;
        }
        for i in 0..n {
            let bb = b[i];
            let need_c = (i + 1 < n) || (cout != NONE);
            if i < a.len() {
                let aa = a[i];
                if !need_c {
                    self.xor(e, bb, aa);
                    if has_c { self.xor(e, bb, cr); }
                    has_c = false;
                    break;
                }
                if !has_c {
                    self.xor(e, bb, aa);
                    self.clr(e, cr);
                    self.xor(e, cr, aa);
                    if brk != 1 { self.store0(e, cr, bb); }
                    has_c = true;
                } else {
                    self.xor(e, bb, cr);
                    self.xor(e, cr, aa);
                    if brk != 1 { self.store0(e, cr, bb); }
                    self.xor(e, cr, aa);
                    self.xor(e, bb, aa);
                }
            } else if has_c {
                if !need_c {
                    self.xor(e, bb, cr);
                    has_c = false;
                    break;
                }
                self.xor(e, bb, cr);
                self.store0(e, cr, bb);
            } else { break; }
        }
        if cout != NONE && has_c { self.xor(e, cout, cr); }
        if has_c { cr } else { NONE }
    }

    /// B -= A mod 2^|B|; if `bout != NONE`, `bout ^= [B_old < A]`.
    pub fn sub_borrow(&mut self, e: &mut dyn FnMut(Row), b: &[u16], a: &[u16], bout: u16) -> u16 {
        if !cl_bitstore_opt_enabled() {
            for &x in b { self.not(e, x); }
            let c = self.add(e, b, a, NONE, bout);
            for &x in b { self.not(e, x); }
            return c;
        }
        let brk = cl_bitstore_break_code();
        let n = b.len();
        let nbr = self.carry[0];
        let mut has_nbr = false;
        for i in 0..n {
            let bb = b[i];
            let need_br = (i + 1 < n) || (bout != NONE);
            if i < a.len() {
                let aa = a[i];
                if !need_br {
                    self.xor(e, bb, aa);
                    if has_nbr { self.not(e, bb); self.xor(e, bb, nbr); }
                    has_nbr = false;
                    break;
                }
                if !has_nbr {
                    self.set(e, nbr);
                    self.store0(e, nbr, aa);
                    self.store1(e, nbr, bb);
                    self.xor(e, bb, aa);
                    has_nbr = true;
                } else {
                    self.xor(e, bb, nbr);
                    self.xor(e, nbr, aa);
                    if brk != 2 { self.store1(e, nbr, bb); }
                    self.xor(e, nbr, aa);
                    self.xor(e, bb, aa);
                    self.not(e, bb);
                }
            } else if has_nbr {
                if !need_br {
                    self.not(e, bb);
                    self.xor(e, bb, nbr);
                    has_nbr = false;
                    break;
                }
                self.xor(e, bb, nbr);
                self.store1(e, nbr, bb);
                self.not(e, bb);
            } else { break; }
        }
        if bout != NONE && has_nbr {
            self.not(e, bout);
            self.xor(e, bout, nbr);
        }
        if has_nbr { nbr } else { NONE }
    }

    /// B += k mod 2^|B| (k >= 0, taken mod 2^|B|)
    pub fn add_const(&mut self, e: &mut dyn FnMut(Row), b: &[u16], k: &Big, cout: u16) -> u16 {
        let n = b.len();
        if !cl_bitstore_opt_enabled() {
            let mut c = NONE;
            for i in 0..n {
                let bb = b[i]; let c2 = self.carry[i];
                if k.bit(i) {
                    self.not(e, bb);
                    if c != NONE { self.clr(e, c2); self.set(e, c2); self.xor(e, c2, bb); self.push(e, bb); self.xor(e, c2, c); self.pop(e); self.xor(e, bb, c); c = c2; }
                    else { self.clr(e, c2); self.set(e, c2); self.xor(e, c2, bb); c = c2; }
                } else if c != NONE {
                    self.clr(e, c2); self.push(e, bb); self.xor(e, c2, c); self.pop(e); self.xor(e, bb, c); c = c2;
                }
            }
            if cout != NONE && c != NONE { self.xor(e, cout, c); }
            return c;
        }
        let brk = cl_bitstore_break_code();
        let cr = self.carry[0];
        let mut has_c = false;
        for i in 0..n {
            let bb = b[i];
            let need_c = (i + 1 < n) || (cout != NONE);
            if k.bit(i) {
                if !need_c {
                    self.not(e, bb);
                    if has_c { self.xor(e, bb, cr); }
                    has_c = false;
                    break;
                }
                if !has_c {
                    self.not(e, bb);
                    self.set(e, cr);
                    self.store0(e, cr, bb);
                    has_c = true;
                } else {
                    self.xor(e, bb, cr);
                    if brk != 3 { self.store1(e, cr, bb); }
                    self.not(e, bb);
                }
            } else if has_c {
                if !need_c {
                    self.xor(e, bb, cr);
                    has_c = false;
                    break;
                }
                self.xor(e, bb, cr);
                self.store0(e, cr, bb);
            }
        }
        if cout != NONE && has_c { self.xor(e, cout, cr); }
        if has_c { cr } else { NONE }
    }

    fn neg(&mut self, e: &mut dyn FnMut(Row), b: &[u16]) { for &x in b { self.not(e, x); } self.add_const(e, b, &Big::from_u64(1), NONE); }
    fn sub(&mut self, e: &mut dyn FnMut(Row), b: &[u16], a: &[u16]) { self.sub_borrow(e, b, a, NONE); }

    /// t ^= [A >= k]
    fn ge_const(&mut self, e: &mut dyn FnMut(Row), a: &[u16], k: &Big, t: u16) {
        let n = a.len();
        if k.is_zero() { self.not(e, t); return; }
        if !k.lt(&Big::pow2(n)) { return; }
        let add = Big::pow2(n).sub(k);
        if !cl_bitstore_opt_enabled() {
            let mut c = NONE;
            for i in 0..n {
                let aa = a[i]; let c2 = self.carry[i];
                if add.bit(i) {
                    self.clr(e, c2);
                    if c != NONE { self.set(e, c2); self.not(e, aa); self.xor(e, c2, aa); self.push(e, aa); self.xor(e, c2, c); self.pop(e); self.not(e, aa); }
                    else { self.xor(e, c2, aa); }
                    c = c2;
                } else if c != NONE {
                    self.clr(e, c2); self.push(e, aa); self.xor(e, c2, c); self.pop(e); c = c2;
                }
            }
            if c != NONE { self.xor(e, t, c); }
            return;
        }
        let brk = cl_bitstore_break_code();
        let mut nc = NONE;
        let mut slot_toggle = 0usize;
        for i in 0..n {
            let aa = a[i];
            if add.bit(i) {
                if nc == NONE {
                    nc = self.carry[0];
                    self.set(e, nc);
                    self.store0(e, nc, aa);
                } else if brk != 4 {
                    self.store0(e, nc, aa);
                }
            } else if nc != NONE {
                slot_toggle ^= 1;
                let c2 = self.carry[slot_toggle];
                self.set(e, c2);
                self.store0(e, c2, aa);
                self.store1(e, c2, nc);
                nc = c2;
            }
        }
        if nc != NONE {
            self.not(e, t);
            self.xor(e, t, nc);
        }
    }

    fn assign_if(&mut self, e: &mut dyn FnMut(Row), sel: u16, t: &[u16], a: &[u16]) { self.push(e, sel); for i in 0..t.len() { self.clr(e, t[i]); self.xor(e, t[i], a[i]); } self.pop(e); }

    // ---- arithmetic mod p
    fn canon_once(&mut self, e: &mut dyn FnMut(Row), cur: &[u16]) {
        let p = p256();
        let f = self.bit();
        self.ge_const(e, cur, &p, f);
        self.push(e, f);
        if cur.len() > 256 {
            self.add_const(e, cur, &Big::pow2(256).add(&cp()), NONE);
        } else {
            self.add_const(e, cur, &cp(), NONE);
        }
        self.pop(e);
    }

    fn canon(&mut self, e: &mut dyn FnMut(Row), v: &[u16]) -> V {
        let cur: V = v.to_vec();
        if !cl_bitstore_opt_enabled() {
            let p = p256();
            for _ in 0..(if v.len() > 256 { 2 } else { 1 }) {
                let n = cur.len(); let t = self.copy(e, &cur); let f = self.bit();
                if n > 256 { self.add_const(e, &t, &Big::pow2(256).add(&cp()), NONE); } else { self.add_const(e, &t, &cp(), NONE); }
                self.ge_const(e, &cur, &p, f); self.assign_if(e, f, &cur, &t);
            }
            return cur[..256].to_vec();
        }
        for _ in 0..(if v.len() > 256 { 2 } else { 1 }) {
            self.canon_once(e, &cur);
        }
        cur[..256].to_vec()
    }

    /// Exact `2 * a mod p` (for `a < p`) in ~1,537 ops (-82.1% vs `addp(a, a)`!).
    pub fn dbl_p(&mut self, e: &mut dyn FnMut(Row), a: &[u16]) -> V {
        let mut s = self.vec(257);
        for i in 0..256 { self.xor(e, s[i + 1], a[i]); }
        self.canon_once(e, &s);
        s.truncate(256);
        s
    }

    /// Exact `a / 2 mod p` (for `a < p`) in ~1,200 ops (-99.3% vs `mul_constp(a, 2^{-1})`!).
    pub fn halve_p(&mut self, e: &mut dyn FnMut(Row), a: &[u16]) -> V {
        let s = self.vec(257);
        for i in 0..256 { self.xor(e, s[i], a[i]); }
        let p = p256();
        self.push(e, s[0]);
        self.add_const(e, &s, &p, NONE);
        self.pop(e);
        s[1..257].to_vec()
    }

    pub fn addp(&mut self, e: &mut dyn FnMut(Row), a: &[u16], b: &[u16]) -> V {
        if cl_bitstore_opt_enabled() {
            if a == b {
                return self.dbl_p(e, a);
            }
            let s = self.vec(257);
            for i in 0..256 { self.xor(e, s[i], a[i]); }
            self.add(e, &s, b, NONE, NONE);
            self.canon_once(e, &s);
            return s[..256].to_vec();
        }
        let s = self.vec(257);
        for i in 0..256 { self.xor(e, s[i], a[i]); }
        self.add(e, &s, b, NONE, NONE);
        self.canon(e, &s)
    }

    pub fn negp(&mut self, e: &mut dyn FnMut(Row), a: &[u16]) -> V {
        let t = self.vec(256);
        for i in 0..256 { self.xor(e, t[i], a[i]); self.not(e, t[i]); }
        self.add_const(e, &t, &p256().add(&Big::from_u64(1)), NONE);
        self.canon(e, &t)
    }

    pub fn add_constp(&mut self, e: &mut dyn FnMut(Row), a: &[u16], k: &Big) -> V {
        assert!(k.lt(&p256()), "constant not reduced");
        let t = self.vec(257);
        for i in 0..256 { self.xor(e, t[i], a[i]); }
        self.add_const(e, &t, k, NONE);
        if cl_bitstore_opt_enabled() {
            self.canon_once(e, &t);
            t[..256].to_vec()
        } else {
            self.canon(e, &t)
        }
    }

    pub fn mul_small(&mut self, e: &mut dyn FnMut(Row), a: &[u16], k: &Big) -> V {
        if cl_bitstore_opt_enabled() && a.len() == 256 {
            if k.eq_val(&Big::from_u64(2)) {
                return self.dbl_p(e, a);
            }
            if k.eq_val(&Big::from_u64(3)) {
                let d = self.dbl_p(e, a);
                return self.addp(e, &d, a);
            }
        }
        let kb = k.bitlen().max(1);
        let acc = self.vec(a.len() + kb + 1);
        let mut first = true;
        for i in 0..kb {
            if k.bit(i) {
                if first {
                    for j in 0..a.len() { self.xor(e, acc[i + j], a[j]); }
                    first = false;
                } else {
                    self.add(e, &acc[i..], a, NONE, NONE);
                }
            }
        }
        self.reduce(e, &acc)
    }

    fn reduce(&mut self, e: &mut dyn FnMut(Row), v: &[u16]) -> V {
        let opt = cl_bitstore_opt_enabled();
        let mut cur: V = v.to_vec();
        while cur.len() > 257 {
            let hi: V = cur[256..].to_vec();
            let acc = self.vec(257.max(hi.len() + 34));
            for i in 0..256 { self.xor(e, acc[i], cur[i]); }
            if opt {
                // 5-term NAF of C = 2^32 + 2^10 - 2^6 + 2^4 + 1 (2^10 > 2^6 -> zero underflow!)
                for sh in [32usize, 10, 4, 0] { self.add(e, &acc[sh..], &hi, NONE, NONE); }
                self.sub(e, &acc[6..], &hi);
            } else {
                for sh in [32usize, 9, 8, 7, 6, 4, 0] { self.add(e, &acc[sh..], &hi, NONE, NONE); }
            }
            cur = acc;
        }
        if cur.len() < 257 { let ext = self.vec(257 - cur.len()); cur.extend(ext); }
        self.canon(e, &cur)
    }

    /// Raw unsigned multiplication without mod-p reduction; uses Karatsuba recursion when opt & headroom allow.
    fn mul_raw_karatsuba(&mut self, e: &mut dyn FnMut(Row), a: &[u16], b: &[u16]) -> V {
        let n = a.len();
        if n != b.len() || n < 96 || self.limit.saturating_sub(self.next) < 4000 {
            let acc = self.vec(a.len() + b.len() + 1);
            for i in 0..b.len() {
                self.push(e, b[i]);
                let hi = acc.len().min(i + a.len() + 2);
                self.add(e, &acc[i..hi], a, NONE, NONE);
                self.pop(e);
            }
            return acc;
        }
        let m = n / 2;
        let m_hi = n - m;
        let a0 = &a[..m];
        let a1 = &a[m..];
        let b0 = &b[..m];
        let b1 = &b[m..];
        let mark = self.next;
        let z0 = self.mul_raw_karatsuba(e, a0, b0);
        let z2 = self.mul_raw_karatsuba(e, a1, b1);
        let sa = self.vec(m_hi + 1);
        for i in 0..m { self.xor(e, sa[i], a0[i]); }
        self.add(e, &sa, a1, NONE, NONE);
        let sb = self.vec(m_hi + 1);
        for i in 0..m { self.xor(e, sb[i], b0[i]); }
        self.add(e, &sb, b1, NONE, NONE);
        let z1 = self.mul_raw_karatsuba(e, &sa, &sb);
        // Exact unsigned: (a0+a1)(b0+b1) >= a0*b0 + a1*b1 -> z1 - z0 - z2 >= 0!
        self.sub(e, &z1, &z0);
        self.sub(e, &z1, &z2);
        let acc = self.vec(2 * n + 1);
        for i in 0..z0.len().min(acc.len()) { self.xor(e, acc[i], z0[i]); }
        self.add(e, &acc[2 * m..], &z2[..z2.len().min(acc.len() - 2 * m)], NONE, NONE);
        self.add(e, &acc[m..], &z1[..z1.len().min(acc.len() - m)], NONE, NONE);
        self.keep(e, mark, &acc)
    }

    pub fn sqrp(&mut self, e: &mut dyn FnMut(Row), a: &[u16]) -> V {
        if !cl_bitstore_opt_enabled() || a.len() != 256 || self.limit.saturating_sub(self.next) < 1200 {
            return self.mulp(e, a, a);
        }
        let mark = self.next;
        let acc = self.vec(513);
        // Strictly upper triangle: 2 * sum_{0 <= i < j < 256} a[i]*a[j]*2^{i+j}.
        // After step i, acc < 2*(2^{i+1}-1)*2^256 < 2^{258+i} -> hi = (258+i).min(513) never overflows!
        for i in 0..255usize {
            self.push(e, a[i]);
            let hi = (258 + i).min(acc.len());
            self.add(e, &acc[2 * i + 2..hi], &a[i + 1..256], NONE, NONE);
            self.pop(e);
        }
        // Add diagonal sum_{i=0..255} a[i] * 2^{2i} cleanly in one pass (0 carry collision!):
        let diag = self.vec(511);
        for i in 0..256usize { self.xor(e, diag[2 * i], a[i]); }
        self.add(e, &acc, &diag, NONE, NONE);
        let r = self.reduce(e, &acc);
        self.keep(e, mark, &r)
    }

    pub fn mulp(&mut self, e: &mut dyn FnMut(Row), a: &[u16], b: &[u16]) -> V {
        if cl_bitstore_opt_enabled() && a.len() == 256 && b.len() == 256 && self.limit.saturating_sub(self.next) >= 4000 {
            let mark = self.next;
            let acc = self.mul_raw_karatsuba(e, a, b);
            let r = self.reduce(e, &acc);
            return self.keep(e, mark, &r);
        }
        let acc = self.vec(a.len() + b.len() + 1);
        for i in 0..b.len() {
            self.push(e, b[i]);
            let hi = acc.len().min(i + a.len() + 2);
            self.add(e, &acc[i..hi], a, NONE, NONE);
            self.pop(e);
        }
        self.reduce(e, &acc)
    }

    pub fn mul_constp(&mut self, e: &mut dyn FnMut(Row), a: &[u16], k: &Big) -> V {
        assert!(k.lt(&p256()), "constant not reduced");
        if cl_bitstore_opt_enabled() && a.len() == 256 {
            if k.eq_val(&inv2_mod_p()) {
                return self.halve_p(e, a);
            }
            if k.eq_val(&Big::from_u64(2)) {
                return self.dbl_p(e, a);
            }
            if k.eq_val(&Big::from_u64(3)) {
                let d = self.dbl_p(e, a);
                return self.addp(e, &d, a);
            }
        }
        let kb = k.bitlen().max(1);
        let acc = self.vec(a.len() + kb + 1);
        let mut any = false;
        for i in 0..kb {
            if k.bit(i) {
                if !any {
                    for j in 0..a.len() { self.xor(e, acc[i + j], a[j]); }
                    any = true;
                } else {
                    let hi = acc.len().min(i + a.len() + 2 + 8);
                    self.add(e, &acc[i..hi], a, NONE, NONE);
                }
            }
        }
        self.reduce(e, &acc)
    }

    /// n bits of the binary expansion of C / p
    pub fn expansion(&mut self, e: &mut dyn FnMut(Row), c: &[u16], n: usize) -> V {
        let q = self.vec(n + 1); let mut r: V = c.to_vec(); let mut j = 0i64; let n_i = n as i64;
        loop {
            let sh = n_i - 256 * (j + 1); if r.len() as i64 + sh <= 0 { break; }
            let src: &[u16] = if sh >= 0 { &r } else { &r[(-sh) as usize..] }; let off = sh.max(0) as usize;
            if j == 0 {
                let mut i = 0; while i < src.len() && off + i < q.len() { self.xor(e, q[off + i], src[i]); i += 1; }
            } else {
                let take = src.len().min(q.len() - off); let s2: V = src[..take].to_vec();
                self.add(e, &q[off..], &s2, NONE, NONE);
            }
            j += 1; if r.len() as i64 + n_i - 256 * (j + 1) + 33 <= 0 { break; }
            let nx = self.vec(r.len() + 33); for i in 0..r.len() { self.xor(e, nx[32 + i], r[i]); }
            for s2 in [9usize, 8, 7, 6, 4, 0] { self.add(e, &nx[s2..], &r, NONE, NONE); } r = nx;
        }
        q[..n].to_vec()
    }

    /// inverse mod p: 512 iterations of the binary extended Euclid with signed cofactors.
    /// Exact invariant when opt enabled: for all k in 0..512, whenever av_k > 0, av_k * b_k < 2^{512 - k},
    /// so both av_k and b_k strictly fit in w_k = (512 - k).min(256) bits! (And when av_k == 0, odd == 0.)
    pub fn inverse(&mut self, e: &mut dyn FnMut(Row), x: &[u16]) -> V {
        const W: usize = 260; let p = p256();
        let opt = cl_bitstore_opt_enabled();
        let a = self.copy(e, x); let b = self.const_vec(e, &p, 256); let d = self.vec(256);
        let lt = self.bit(); let sw = self.bit(); let odd = self.bit();
        let mut u = self.const_vec(e, &Big::from_u64(1), W); let v = self.vec(W); let mut av = a.clone();
        for step in 0..512usize {
            let wk = if opt { (512 - step).min(256) } else { 256 };
            self.clr(e, odd); self.xor(e, odd, av[0]);
            self.copy_into(e, &d[..wk], &av[..wk]);
            self.clr(e, lt);
            self.sub_borrow(e, &d[..wk], &b[..wk], lt);
            self.clr(e, sw); self.push(e, odd); self.xor(e, sw, lt); self.pop(e);
            self.assign_if(e, sw, &b[..wk], &av[..wk]);
            self.assign_if(e, odd, &av[..wk], &d[..wk]);
            self.push(e, sw); self.neg(e, &av[..wk]); self.pop(e);
            self.push(e, sw); for i in 0..W { self.xor(e, u[i], v[i]); self.xor(e, v[i], u[i]); self.xor(e, u[i], v[i]); } self.pop(e);
            self.push(e, odd); self.sub(e, &u, &v); self.pop(e);
            self.push(e, u[0]); self.add_const(e, &u, &p, NONE); self.pop(e);
            av[..wk].rotate_left(1);
            let lo = u[0]; u.rotate_left(1); self.xor(e, lo, u[W - 2]);
        }
        self.add_const(e, &v, &p.shl(2), NONE); self.reduce(e, &v)
    }

    // ---- small moduli
    fn sum_columns(&mut self, e: &mut dyn FnMut(Row), cols: &mut Vec<VecDeque<u16>>) -> V {
        let opt = cl_bitstore_opt_enabled();
        let mut out = Vec::new(); let mut w = 0;
        while w < cols.len() {
            while cols[w].len() >= 3 {
                let x = cols[w].pop_back().unwrap(); let y = cols[w].pop_back().unwrap(); let z = cols[w].pop_back().unwrap();
                let s2 = self.bit(); let c = self.bit();
                if !opt {
                    self.xor(e, s2, x); self.xor(e, s2, y); self.xor(e, c, x);
                    self.push(e, s2); self.xor(e, c, x); self.xor(e, c, z); self.pop(e);
                    self.xor(e, s2, z);
                } else {
                    self.xor(e, s2, x); self.xor(e, s2, y);
                    self.xor(e, c, x); self.xor(e, c, z);
                    self.store0(e, c, s2);
                    self.xor(e, c, z);
                    self.xor(e, s2, z);
                }
                cols[w].push_front(s2); if w + 1 >= cols.len() { cols.push(VecDeque::new()); } cols[w + 1].push_back(c);
            }
            if cols[w].len() == 2 {
                let x = cols[w].pop_back().unwrap(); let y = cols[w].pop_back().unwrap();
                let s2 = self.bit(); let c = self.bit();
                if !opt {
                    self.xor(e, s2, x); self.xor(e, s2, y); self.push(e, x); self.xor(e, c, y); self.pop(e);
                } else {
                    self.xor(e, s2, x); self.xor(e, s2, y); self.xor(e, c, y); self.store0(e, c, s2);
                }
                cols[w].push_back(s2); if w + 1 >= cols.len() { cols.push(VecDeque::new()); } cols[w + 1].push_back(c);
            }
            let o = if cols[w].is_empty() { self.bit() } else { cols[w][0] }; out.push(o); w += 1;
        }
        out
    }

    /// V (< bound) -> V mod l: restoring division from the top; returns the low k bits
    pub fn reduce_small(&mut self, e: &mut dyn FnMut(Row), v: &[u16], l: u64, k: usize, bound: u64) -> V {
        let f = self.bit(); let neg = Big::from_u64((1u64 << (k + 1)) - l);
        let mut jmax = 0usize; while (l << (jmax + 1)) < bound { jmax += 1; }
        let mut v: V = v[..v.len().min(jmax + k + 1)].to_vec();
        while v.len() < jmax + k + 1 { let b = self.bit(); v.push(b); }
        let lb = Big::from_u64(l);
        for j in (0..=jmax).rev() {
            let win: V = v[j..j + k + 1].to_vec();
            self.clr(e, f); self.ge_const(e, &win, &lb, f);
            self.push(e, f); self.add_const(e, &win, &neg, NONE); self.pop(e);
        }
        v[..k].to_vec()
    }

    pub fn residue(&mut self, e: &mut dyn FnMut(Row), x: &[u16], l: u64, k: usize) -> V {
        const G: usize = 3; let m = self.next;
        let mut cols: Vec<VecDeque<u16>> = (0..k + G).map(|_| VecDeque::new()).collect();
        let mut c = 1 % l; let mut bound = 0u64;
        for i in 0..x.len() {
            let mut best = c; let mut bp = c.count_ones(); let mut v = c + l;
            while v < (1u64 << (k + G)) { let q = v.count_ones(); if q < bp { best = v; bp = q; } v += l; }
            for j in 0..k + G { if (best >> j) & 1 == 1 { cols[j].push_back(x[i]); } }
            bound += best; c = (2 * c) % l;
        }
        let w = self.sum_columns(e, &mut cols); let r = self.reduce_small(e, &w, l, k, bound + 1); self.keep(e, m, &r)
    }

    pub fn mul_const_small(&mut self, e: &mut dyn FnMut(Row), r: &[u16], kc: u64, l: u64, k: usize) -> V {
        let m = self.next; let mut cols: Vec<VecDeque<u16>> = (0..2 * k).map(|_| VecDeque::new()).collect(); let kc = kc % l;
        for i in 0..k { if (kc >> i) & 1 == 1 { for j in 0..r.len() { cols[i + j].push_back(r[j]); } } }
        let w = self.sum_columns(e, &mut cols); let o = self.reduce_small(e, &w, l, k, l * l); self.keep(e, m, &o)
    }

    pub fn expansion_small(&mut self, e: &mut dyn FnMut(Row), r: &[u16], l: u64, k: usize, n: usize) -> V {
        let m = self.next; let out = self.vec(n); let mut v = self.vec(k + 1);
        let neg = Big::from_u64((1u64 << (k + 1)) - l); let lb = Big::from_u64(l);
        for i in 0..k { self.xor(e, v[i + 1], r[i]); }
        for t in 0..n {
            let q = out[n - 1 - t];
            self.ge_const(e, &v, &lb, q);
            self.push(e, q); self.add_const(e, &v, &neg, NONE); self.pop(e);
            v.rotate_right(1);
        }
        self.keep(e, m, &out)
    }

    pub fn xor_pub(&mut self, e: &mut dyn FnMut(Row), t: u16, a: u16) { self.xor(e, t, a); }

    /// Exact `2 * r mod l` on a `k`-bit small residue `r < l < 2^k` in ~110 ops (27x cheaper than `mul_const_small`!).
    pub fn dbl_small(&mut self, e: &mut dyn FnMut(Row), r: &[u16], l: u64, k: usize) -> V {
        let m = self.next;
        let v = self.vec(k + 1);
        for i in 0..k { self.xor(e, v[i + 1], r[i]); }
        let f = self.bit();
        let lb = Big::from_u64(l);
        let neg = Big::from_u64((1u64 << (k + 1)) - l);
        self.ge_const(e, &v, &lb, f);
        self.push(e, f);
        self.add_const(e, &v, &neg, NONE);
        self.pop(e);
        self.keep(e, m, &v[..k])
    }
}

// ============================================================================
// Pillar A2.2 — Cross-Scan Shared Classical Cache (`52,000..56,350`, Virgin Bits)
// Strictly disjoint from `Cl[0..=2]` (`0..51,700`) and Walk/Big-4/Post (`63,230..65,534`).
// Only active when `CL_SHARED_CACHE_INTEGRATED == true` (integrated whole-circuit builds).
// ============================================================================

/// Compile-time default-on switch for Pillar A2.2 (cross-scan shared classical cache + ScanIp `Cl[0]` reuse).
pub const LEVER_CL_SHARED_CACHE: bool = true;

/// Set `true` ONLY inside integrated whole-circuit builds (`stream_circuit_620_pp`); standalone
/// single-scan tests keep this `false` so they remain 100% self-contained.
pub static CL_SHARED_CACHE_INTEGRATED: AtomicBool = AtomicBool::new(false);

/// Fault-injection break control for `LEVER_CL_SHARED_CACHE` (`0` = exact, `1` = omit `a^2` store,
/// `2` = corrupt `inv_2b` bit 0, `3` = offset `ScanIp` `Cl[0]` prime index).
pub static DEV_CL_SHARED_CACHE_BREAK: AtomicU8 = AtomicU8::new(0);

#[inline]
pub fn cl_shared_cache_enabled() -> bool {
    if !CL_SHARED_CACHE_INTEGRATED.load(Ordering::Relaxed) {
        return false;
    }
    match std::env::var("DEV_CL_SHARED_CACHE").as_deref() {
        Ok("0") => false,
        Ok("1") => true,
        _ => LEVER_CL_SHARED_CACHE,
    }
}

#[inline]
pub fn cl_shared_cache_break_code() -> u8 {
    let r = DEV_CL_SHARED_CACHE_BREAK.load(Ordering::Relaxed);
    if r != 0 {
        return r;
    }
    match std::env::var("DEV_CL_SHARED_CACHE_BREAK") {
        Ok(s) => s.trim().parse::<u8>().unwrap_or(0),
        Err(_) => 0,
    }
}

pub const CL_CACHE_BASE: u16 = 52_000;
pub const CL_CACHE_A2: u16 = 52_000;        // 256 bits: a^2 mod p (prod: E1 fwd; cons: E1 rev, F18, Fp17)
pub const CL_CACHE_C1: u16 = 52_256;        // 256 bits: 3a mod p (prod: F18; cons: ScanI, ScanBp, E5)
pub const CL_CACHE_C2: u16 = 52_512;        // 256 bits: 2b mod p (prod: F18; cons: ScanI, ScanBp, E5)
pub const CL_CACHE_C3: u16 = 52_768;        // 256 bits: 3a^2 mod p (prod: F18; cons: ScanI, ScanBp, E5)
pub const CL_CACHE_INV2B: u16 = 53_024;     // 256 bits: (2b)^{-1} mod p (prod: F18; cons: E5)
pub const CL_CACHE_NEG_SHIFT: u16 = 53_280; // 256 bits: -(3a^2 / 2b) mod p (prod: F18; cons: E5)
pub const CL_CACHE_INV4B: u16 = 53_536;     // 256 bits: (4b)^{-1} mod p (prod: F18; cons: E5)
pub const CL_CACHE_R123: u16 = 53_800;      // 85 * 30 = 2,550 bits: (r1, r2, r3) for top 85 primes (prod: F18; cons: ScanI, ScanBp, E5)
pub const CL_CACHE_END: u16 = 56_350;       // exclusive end (all cleared back to 0 at end of ScanIp!)

#[inline]
pub fn cl_cache_vec(base: u16, len: usize) -> V {
    (base..base + len as u16).collect()
}

#[inline]
pub fn cl_cache_store(e: &mut dyn FnMut(Row), base: u16, src: &[u16]) {
    for (i, &s) in src.iter().enumerate() {
        let dst = base + i as u16;
        e([4, dst, NONE, NONE]);
        e([3, dst, s, NONE]);
    }
}

#[inline]
pub fn cl_cache_clear_all(e: &mut dyn FnMut(Row)) {
    for b in CL_CACHE_BASE..CL_CACHE_END {
        e([4, b, NONE, NONE]);
    }
}

#[inline]
pub fn cl_cache_r123_slice(idx: usize, which: usize, k_bits: usize) -> V {
    debug_assert!(idx < 85 && which < 3 && k_bits <= 10);
    let base = CL_CACHE_R123 + (idx as u16) * 30 + (which as u16) * 10;
    (base..base + k_bits as u16).collect()
}

