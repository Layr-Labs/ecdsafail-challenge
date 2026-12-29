#![allow(dead_code)]
//! Core gate builder, exact 64-shot bit-sliced NCT+Z/CZ/CCZ simulator,
//! arbitrary-dirty-state restoration harness, and negative-control test helpers.
//!
//! Row wire format matches `src/point_add/mod.rs::Row = [u16; 4]` verbatim:
//! - `[6, q, NONE, NONE]`      = `X(q)`
//! - `[7, q, NONE, NONE]`      = `Z(q)`
//! - `[8, c, t, NONE]`         = `CX(c, t)`
//! - `[9, a, b, NONE]`         = `CZ(a, b)`  (`a < b`)
//! - `[13, c1, c2, t]`         = `CCX(c1, c2, t)` (`c1 < c2`)
//! - `[14, a, b, c]`           = `CCZ(a, b, c)` (`a < b < c`)

pub type Row = [u16; 4];
pub const NONE: u16 = u16::MAX;

/// Minimal sink trait so all exported primitives work identically on `DirtyBuilder`,
/// `div_p0b_628::Builder`, or any custom row emitter.
pub trait GateEmitter {
    fn emit_row(&mut self, r: Row);
    fn len(&self) -> usize;
    fn reverse_from(&mut self, start: usize);
}

#[derive(Clone, Debug, Default)]
pub struct DirtyBuilder {
    pub rows: Vec<Row>,
    pub max_q: u16,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct OpCounts {
    pub ops: usize,
    pub x: usize,
    pub z: usize,
    pub cx: usize,
    pub cz: usize,
    pub ccx: usize,
    pub ccz: usize,
    pub max_q: u16,
}

impl DirtyBuilder {
    pub fn new() -> Self {
        Self { rows: Vec::new(), max_q: 0 }
    }

    pub fn with_capacity(cap: usize) -> Self {
        Self { rows: Vec::with_capacity(cap), max_q: 0 }
    }

    #[inline]
    fn touch(&mut self, q: u16) {
        if q >= self.max_q {
            self.max_q = q + 1;
        }
    }

    #[inline]
    pub fn x(&mut self, q: u16) {
        self.touch(q);
        self.rows.push([6, q, NONE, NONE]);
    }

    #[inline]
    pub fn xs(&mut self, qs: &[u16]) {
        for &q in qs {
            self.x(q);
        }
    }

    #[inline]
    pub fn z(&mut self, q: u16) {
        self.touch(q);
        self.rows.push([7, q, NONE, NONE]);
    }

    #[inline]
    pub fn cx(&mut self, c: u16, t: u16) {
        assert_ne!(c, t, "CX alias on q{}", c);
        self.touch(c);
        self.touch(t);
        self.rows.push([8, c, t, NONE]);
    }

    #[inline]
    pub fn cz(&mut self, a: u16, b: u16) {
        assert_ne!(a, b, "CZ alias on q{}", a);
        self.touch(a);
        self.touch(b);
        let (x, y) = if a < b { (a, b) } else { (b, a) };
        self.rows.push([9, x, y, NONE]);
    }

    #[inline]
    pub fn ccx(&mut self, c1: u16, c2: u16, t: u16) {
        assert!(c1 != c2 && c1 != t && c2 != t, "CCX alias ({},{},{})", c1, c2, t);
        self.touch(c1);
        self.touch(c2);
        self.touch(t);
        let (a, b) = if c1 < c2 { (c1, c2) } else { (c2, c1) };
        self.rows.push([13, a, b, t]);
    }

    #[inline]
    pub fn ccz(&mut self, a: u16, b: u16, c: u16) {
        assert!(a != b && a != c && b != c, "CCZ alias ({},{},{})", a, b, c);
        self.touch(a);
        self.touch(b);
        self.touch(c);
        let mut t = [a, b, c];
        t.sort_unstable();
        self.rows.push([14, t[0], t[1], t[2]]);
    }

    #[inline]
    pub fn swap(&mut self, a: u16, b: u16) {
        if a == b {
            return;
        }
        self.cx(a, b);
        self.cx(b, a);
        self.cx(a, b);
    }

    #[inline]
    pub fn cswap(&mut self, ctrl: u16, a: u16, b: u16) {
        if a == b {
            return;
        }
        self.cx(a, b);
        self.ccx(ctrl, b, a);
        self.cx(a, b);
    }

    /// Reverse a pure self-inverse `{X, Z, CX, CZ, CCX, CCZ}` block appended by `f`.
    pub fn reverse<F: FnOnce(&mut Self)>(&mut self, f: F) {
        let p = self.rows.len();
        f(self);
        debug_assert!(
            self.rows[p..].iter().all(|r| matches!(r[0], 6 | 7 | 8 | 9 | 13 | 14)),
            "reverse on non-self-inverse op"
        );
        self.rows[p..].reverse();
    }

    pub fn counts(&self) -> OpCounts {
        count_rows(&self.rows)
    }
}

impl GateEmitter for DirtyBuilder {
    #[inline]
    fn emit_row(&mut self, r: Row) {
        match r[0] {
            6 => self.x(r[1]),
            7 => self.z(r[1]),
            8 => self.cx(r[1], r[2]),
            9 => self.cz(r[1], r[2]),
            13 => self.ccx(r[1], r[2], r[3]),
            14 => self.ccz(r[1], r[2], r[3]),
            k => panic!("unsupported row kind {}", k),
        }
    }

    #[inline]
    fn len(&self) -> usize {
        self.rows.len()
    }

    #[inline]
    fn reverse_from(&mut self, start: usize) {
        self.rows[start..].reverse();
    }
}

pub fn count_rows(rows: &[Row]) -> OpCounts {
    let mut c = OpCounts::default();
    let mut mq: Option<u16> = None;
    let mut upd = |q: u16| {
        mq = Some(mq.map_or(q, |m| m.max(q)));
    };
    for &r in rows {
        c.ops += 1;
        match r[0] {
            6 => { c.x += 1; upd(r[1]); }
            7 => { c.z += 1; upd(r[1]); }
            8 => { c.cx += 1; upd(r[1]); upd(r[2]); }
            9 => { c.cz += 1; upd(r[1]); upd(r[2]); }
            13 => { c.ccx += 1; upd(r[1]); upd(r[2]); upd(r[3]); }
            14 => { c.ccz += 1; upd(r[1]); upd(r[2]); upd(r[3]); }
            _ => {}
        }
    }
    c.max_q = mq.unwrap_or(0);
    c
}

/// Filter `pool` to qubits disjoint from every slice in `exclude`.
pub fn disjoint_pool(pool: &[u16], exclude: &[&[u16]]) -> Vec<u16> {
    let mut out = Vec::with_capacity(pool.len());
    for &q in pool {
        if !exclude.iter().any(|ex| ex.contains(&q)) && !out.contains(&q) {
            out.push(q);
        }
    }
    out
}

/// Exact 64-shot bit-sliced simulator matching `quantum_ecc::sim::Simulator` semantics
/// on `{X, Z, CX, CZ, CCX, CCZ}` with full phase tracking and aliasing assertions.
#[derive(Clone, Debug)]
pub struct BitSim64 {
    pub qubits: Vec<u64>,
    pub phase: u64,
}

impl BitSim64 {
    pub fn new(num_qubits: usize) -> Self {
        Self { qubits: vec![0u64; num_qubits], phase: 0 }
    }

    #[inline]
    pub fn apply_rows(&mut self, rows: &[Row]) {
        for &[k, a, b, c] in rows {
            match k {
                6 => {
                    self.qubits[a as usize] ^= u64::MAX;
                }
                7 => {
                    self.phase ^= self.qubits[a as usize];
                }
                8 => {
                    debug_assert_ne!(a, b);
                    let v = self.qubits[a as usize];
                    self.qubits[b as usize] ^= v;
                }
                9 => {
                    debug_assert_ne!(a, b);
                    self.phase ^= self.qubits[a as usize] & self.qubits[b as usize];
                }
                13 => {
                    debug_assert!(a != b && a != c && b != c);
                    let v = self.qubits[a as usize] & self.qubits[b as usize];
                    self.qubits[c as usize] ^= v;
                }
                14 => {
                    debug_assert!(a != b && a != c && b != c);
                    self.phase ^= self.qubits[a as usize] & self.qubits[b as usize] & self.qubits[c as usize];
                }
                _ => panic!("BitSim64: unsupported op kind {}", k),
            }
        }
    }
}

/// Deterministic SplitMix64 PRNG for zero-dependency 4,096-shot verification.
#[derive(Clone, Debug)]
pub struct Rng64(u64);

impl Rng64 {
    pub fn new(seed: u64) -> Self {
        Self(seed ^ 0x9E37_79B9_7F4A_7C15)
    }

    #[inline]
    pub fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    pub fn next_words(&mut self, bits: usize) -> [u64; 4] {
        let mut w = [0u64; 4];
        for i in 0..4 {
            let lo = i * 64;
            if lo >= bits {
                break;
            }
            let take = (bits - lo).min(64);
            let mask = if take == 64 { u64::MAX } else { (1u64 << take) - 1 };
            w[i] = self.next_u64() & mask;
        }
        w
    }
}

/// Exact 256-bit unsigned integer utilities (zero external dependencies).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord)]
pub struct U256(pub [u64; 4]); // little-endian limbs

impl U256 {
    pub const ZERO: Self = Self([0, 0, 0, 0]);
    pub const ONE: Self = Self([1, 0, 0, 0]);

    #[inline]
    pub fn from_u64(v: u64) -> Self {
        Self([v, 0, 0, 0])
    }

    #[inline]
    pub fn bit(&self, i: usize) -> bool {
        if i >= 256 {
            return false;
        }
        ((self.0[i / 64] >> (i % 64)) & 1) != 0
    }

    #[inline]
    pub fn set_bit(&mut self, i: usize, v: bool) {
        if i >= 256 {
            return;
        }
        if v {
            self.0[i / 64] |= 1u64 << (i % 64);
        } else {
            self.0[i / 64] &= !(1u64 << (i % 64));
        }
    }

    pub fn mask_bits(&self, n: usize) -> Self {
        let mut r = *self;
        for i in 0..4 {
            let lo = i * 64;
            if lo >= n {
                r.0[i] = 0;
            } else if n - lo < 64 {
                r.0[i] &= (1u64 << (n - lo)) - 1;
            }
        }
        r
    }

    pub fn cmp_val(&self, other: &Self) -> std::cmp::Ordering {
        for i in (0..4).rev() {
            if self.0[i] != other.0[i] {
                return self.0[i].cmp(&other.0[i]);
            }
        }
        std::cmp::Ordering::Equal
    }

    pub fn add_mod_2n(&self, other: &Self, n: usize) -> (Self, bool) {
        let mut out = [0u64; 4];
        let mut carry = 0u128;
        for i in 0..4 {
            let s = (self.0[i] as u128) + (other.0[i] as u128) + carry;
            out[i] = s as u64;
            carry = s >> 64;
        }
        let mut res = Self(out);
        let cout = if n == 256 {
            carry != 0
        } else {
            res.bit(n)
        };
        res = res.mask_bits(n);
        (res, cout)
    }

    pub fn sub_mod_2n(&self, other: &Self, n: usize) -> (Self, bool) {
        let mut out = [0u64; 4];
        let mut borrow = 0u128;
        for i in 0..4 {
            let a = self.0[i] as u128;
            let b = (other.0[i] as u128) + borrow;
            if a >= b {
                out[i] = (a - b) as u64;
                borrow = 0;
            } else {
                out[i] = ((1u128 << 64) + a - b) as u64;
                borrow = 1;
            }
        }
        let bout = self.cmp_val(other) == std::cmp::Ordering::Less;
        (Self(out).mask_bits(n), bout)
    }

    pub fn shl1_mod_r(&self, bit_in: bool, r: &Self, n: usize) -> Self {
        // Compute (2*self + bit_in) mod r assuming 0 <= self < r < 2^n.
        let mut doubled = [0u64; 4];
        let mut c = if bit_in { 1u64 } else { 0u64 };
        for i in 0..4 {
            let hi = self.0[i] >> 63;
            doubled[i] = (self.0[i] << 1) | c;
            c = hi;
        }
        let mut ov = c != 0;
        let d = Self(doubled);
        if n < 256 && d.bit(n) {
            ov = true;
        }
        if ov || d.cmp_val(r) != std::cmp::Ordering::Less {
            d.sub_mod_2n(r, n).0
        } else {
            d.mask_bits(n)
        }
    }

    pub fn add_mod_r(&self, other: &Self, r: &Self, n: usize) -> Self {
        let (sum, ov) = self.add_mod_2n(other, n);
        if ov || sum.cmp_val(r) != std::cmp::Ordering::Less {
            sum.sub_mod_2n(r, n).0
        } else {
            sum
        }
    }
}

/// Pack 64 values of width `lanes.len()` into `sim.qubits`.
pub fn pack_reg_64(vals: &[U256; 64], lanes: &[u16], qubits: &mut [u64]) {
    for (i, &q) in lanes.iter().enumerate() {
        let mut m = 0u64;
        for s in 0..64 {
            if vals[s].bit(i) {
                m |= 1u64 << s;
            }
        }
        qubits[q as usize] = m;
    }
}

/// Unpack 64 values of width `lanes.len()` from `sim.qubits`.
pub fn unpack_reg_64(lanes: &[u16], qubits: &[u64]) -> [U256; 64] {
    let mut out = [U256::ZERO; 64];
    for (i, &q) in lanes.iter().enumerate() {
        let m = qubits[q as usize];
        for s in 0..64 {
            if ((m >> s) & 1) != 0 {
                out[s].set_bit(i, true);
            }
        }
    }
    out
}

pub mod dirty_mcx;
pub mod dirty_arith;
pub mod dirty_mod_arith;
