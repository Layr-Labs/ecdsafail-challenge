//! Clean-room `Q = 626 Option B` (`e = 18`, `max_q <= 625`, `0` Hmr) Big Scan `E5ScanDp`:
//! - `pub fn emit_e5_scan_dp_626(out: &mut dyn FnMut(Row))`
//! - Reconstructs `p_hi[0..18] = |v_3|[110..128]` into `128..146` after `I10_626` on
//!   `layout_canonical_626()`, leaves `r_full`, `y_full`, `p_lo`, `sig` unchanged and all other
//!   clean qubits `(146..256) U [623, 624, 625] = |0>`, releases `Cl[2]` back to `25200`, and
//!   repays (`Z_c`) & `BitStore0`-clears `E5_ERASE_BITS_626 = 11354..=11371` with `phase = 0`.
//!
//! First-principles algebraic construction (`0` Hmr, pure-NCT):
//! - Relation: `v_3 = (-1)^sig3 * (v_0 + k * 2^110)`, `r_3 = v_3 * (x_3 - a)`, `y_10 = r_3 * lam mod p`.
//! - Polynomial: `v_3^2 * (2b * y_10 - 3a^2 * r_3) + v_3 * (y_10^2 - 3a * r_3^2) - r_3^3 = 0 mod p`.
//! - Scaling `K = (4b * 2^220)^(-1) mod p`:
//!   - Second difference `A = 2 * g_2 = y_10 - (3a^2 / (2b)) * r_3 mod p` computed in-place on
//!     `y_10[168..256]` (`424..512`, `88` bits -> top `80` bits `432..512`, `0` clean qubits!).
//!   - Constant term `Y_0 = K * C_0 mod p` computed into `y_clean` (`44` bits) via `85`-prime
//!     pure-NCT RNS (`457 <= l <= 1021`, `log2(M_85) = 806.03 > 732 + 70`) with runtime
//!     `mul_c mod l` scaling by `c_l = (d_l * ((K * M_85 mod p) mod l)) mod l`.
//!   - Linear velocity `V_0 = g_1 + g_2` computed into `v_clean` (`62` bits, plus `v_dirty` `18` bits)
//!     with ZERO RNS via pure diagonal popcount on `y*v_0`, `r*v_0`, `y^2`, `r^2` + `g_2`.
//!   - `80`-bit blocked centered quadratic sweep (`8,192` blocks x `M = 32` = `2^18` steps,
//!     `B_in = 42`, `sh_in = 38`, `top = 34`, `0` Hmr), telescoping `ctr_lo` (`128..133`) +
//!     mod-32 `y_top13` decrement (`133..146`), and exact 4-step mod-2^80 unwind.

#![allow(dead_code)]

use std::collections::HashMap;

use super::cl::{p256, Big, Cl};
use super::walkscan_vm::Vm;
use super::{Row, NONE};

/// Disjoint 18-bit `E5ScanDp` erasure/repay classical bit slice (`Q = 626`).
pub const E5_ERASE_BITS_626: [u16; 18] = [
    11354, 11355, 11356, 11357, 11358, 11359, 11360, 11361, 11362,
    11363, 11364, 11365, 11366, 11367, 11368, 11369, 11370, 11371,
];

/// Mean floor-bias centering constants for `cl.expansion`-sliced KRT terms (verified on 131,072 adds).
const E5_BIAS_V2: u64 = 281;
const E5_BIAS_V34: u64 = 867;
const E5_BIAS_G2: u64 = 32;
const E5_BIAS_A88: u64 = 32;

/// Sweep parameters (`BS_E5_e18_M32_B42_t34`).
const E5_B_IN: usize = 42;
const E5_SH_IN: usize = 80 - E5_B_IN; // 38
const E5_TOP_W: usize = 34;

// ---------------------------------------------------------------------------
// Build-time arithmetic mod p (clean-room)
// ---------------------------------------------------------------------------

fn mod_add_big(a: &Big, b: &Big, p: &Big) -> Big {
    let mut s = a.add(b);
    if !s.lt(p) {
        s = s.sub(p);
    }
    s.0.truncate(4);
    s
}

fn mod_halve_big(a: &Big, p: &Big) -> Big {
    let mut r = a.clone();
    if r.bit(0) {
        r = r.add(p);
    }
    let mut c = 0u64;
    for x in r.0.iter_mut().rev() {
        let n = *x << 63;
        *x = (*x >> 1) | c;
        c = n;
    }
    r.0.truncate(4);
    r
}

fn mod_mul_u64_big(a: &Big, m: u64, p: &Big) -> Big {
    let mut acc = Big::from_u64(0);
    let mut cur = a.clone();
    for j in 0..64 {
        if (m >> j) & 1 != 0 {
            acc = mod_add_big(&acc, &cur, p);
        }
        cur = mod_add_big(&cur, &cur, p);
    }
    acc
}

fn pow2_neg_mod_p(neg_exp: usize) -> Big {
    let p = p256();
    let mut r = Big::from_u64(1);
    for _ in 0..neg_exp {
        r = mod_halve_big(&r, &p);
    }
    r
}

fn round_div_p_u64(val: &Big, br: usize) -> u64 {
    let p = p256();
    let mut rem = val.clone();
    let mut q = 0u64;
    for _ in 0..br {
        rem = rem.shl(1);
        q <<= 1;
        if !rem.lt(&p) {
            rem = rem.sub(&p);
            q |= 1;
        }
    }
    rem = rem.shl(1);
    if !rem.lt(&p) {
        q = q.wrapping_add(1);
    }
    q & ((1u64 << br) - 1)
}

/// Build-time `85`-prime RNS tables:
/// returns `(M_85 mod p, Vec<(l, k_bits, d_l, w_44[0..10])>)` where
/// `d_l * p * (M_85 / l) + 1 ≡ 0 (mod l)` and `w_44[j] = round(((2^j mod l) / l) * 2^44)`.
fn e5_rns_tables(br: usize) -> (Big, Vec<(u32, usize, u64, [u64; 10])>) {
    let ps: Vec<u32> = (3..=1021u32)
        .rev()
        .filter(|&x| (2..x).all(|d| x % d != 0))
        .take(85)
        .collect();
    assert_eq!(ps.len(), 85);
    let p = p256();
    let mut m85_mod_p = Big::from_u64(1);
    for &q in &ps {
        m85_mod_p = mod_mul_u64_big(&m85_mod_p, q as u64, &p);
    }
    let md = |z: &Big, m: u64| -> u64 {
        (0..z.bitlen())
            .rev()
            .fold(0u64, |s, j| (s * 2 + z.bit(j) as u64) % m)
    };
    let entries = ps
        .iter()
        .map(|&l| {
            let k_bits = (u32::BITS - l.leading_zeros()) as usize;
            let m = l as u64;
            let den = ps
                .iter()
                .filter(|&&x| x != l)
                .fold(md(&p, m), |s, &x| (s * (x as u64)) % m);
            let d_l = (0..m).find(|&a| (a * den + 1) % m == 0).unwrap();
            let w: [u64; 10] = std::array::from_fn(|j| {
                if j < k_bits {
                    let cj = (1u128 << j) % (m as u128);
                    (((cj << br) + (m as u128) / 2) / (m as u128)) as u64
                } else {
                    0
                }
            });
            (l, k_bits, d_l, w)
        })
        .collect();
    (m85_mod_p, entries)
}

/// Build-time `62`-bit rounded weights for `V1` diagonals `d = 0..110` (`d + b in 0..118`):
/// `round(((2^{m - 110} mod p) / p) * 2^62)`.
fn e5_v1_weights() -> Vec<u64> {
    e5_v1_weights_for(110)
}

fn e5_v1_weights_for(p_lo_len: usize) -> Vec<u64> {
    assert!((110..=114).contains(&p_lo_len));
    let p = p256();
    let mut cur = pow2_neg_mod_p(p_lo_len);
    let mut out = Vec::with_capacity(p_lo_len + 8);
    for _ in 0..(p_lo_len + 8) {
        out.push(round_div_p_u64(&cur, 62));
        cur = mod_add_big(&cur, &cur, &p);
    }
    out
}

// ---------------------------------------------------------------------------
// Pure-NCT (`0` Hmr) adder, shift, KRT, and injection helpers
// ---------------------------------------------------------------------------

fn add_shifted(vm: &mut Vm, dst: &[u16], src: &[u16], sh: usize, pad: &[u16], z: u16) {
    if sh >= dst.len() {
        return;
    }
    let w = dst.len() - sh;
    if src.len() >= w {
        vm.add_z0(&src[..w], &dst[sh..], z);
        return;
    }
    let p = w - src.len();
    let mut a = Vec::with_capacity(w);
    a.extend_from_slice(src);
    a.extend_from_slice(&pad[..p]);
    vm.add_z0(&a, &dst[sh..], z);
    vm.sub_z0(&pad[..p], &dst[sh + src.len()..], z);
}

fn sub_shifted(vm: &mut Vm, dst: &[u16], src: &[u16], sh: usize, pad: &[u16], z: u16) {
    if sh >= dst.len() {
        return;
    }
    let w = dst.len() - sh;
    if src.len() >= w {
        vm.sub_z0(&src[..w], &dst[sh..], z);
        return;
    }
    let p = w - src.len();
    let mut a = Vec::with_capacity(w);
    a.extend_from_slice(src);
    a.extend_from_slice(&pad[..p]);
    vm.sub_z0(&a, &dst[sh..], z);
    vm.add_z0(&pad[..p], &dst[sh + src.len()..], z);
}

fn add_shifted_clean_pad(
    vm: &mut Vm,
    dst: &[u16],
    src: &[u16],
    sh: usize,
    clean_zero: &[u16],
    pad: &[u16],
    z: u16,
) {
    if sh >= dst.len() {
        return;
    }
    let w = dst.len() - sh;
    if src.len() >= w {
        vm.add(&src[..w], &dst[sh..], z, -1, -1);
        return;
    }
    let p = w - src.len();
    let kc = p.min(clean_zero.len());
    let pd = p - kc;
    let mut a = Vec::with_capacity(w);
    a.extend_from_slice(src);
    a.extend_from_slice(&clean_zero[..kc]);
    a.extend_from_slice(&pad[..pd]);
    if kc > 0 && !src.is_empty() {
        vm.cuccaro_zero_slice_add(&a, &dst[sh..], z, src.len(), src.len() + kc);
    } else {
        vm.add_z0(&a, &dst[sh..], z);
    }
    if pd > 0 {
        vm.sub_z0(&pad[..pd], &dst[sh + src.len() + kc..], z);
    }
}

fn sub_shifted_clean_pad(
    vm: &mut Vm,
    dst: &[u16],
    src: &[u16],
    sh: usize,
    clean_zero: &[u16],
    pad: &[u16],
    z: u16,
) {
    if sh >= dst.len() {
        return;
    }
    let w = dst.len() - sh;
    if src.len() >= w {
        vm.sub_z0(&src[..w], &dst[sh..], z);
        return;
    }
    let p = w - src.len();
    let kc = p.min(clean_zero.len());
    let pd = p - kc;
    let mut a = Vec::with_capacity(w);
    a.extend_from_slice(src);
    a.extend_from_slice(&clean_zero[..kc]);
    a.extend_from_slice(&pad[..pd]);
    if kc > 0 && !src.is_empty() {
        vm.cuccaro_zero_slice_sub(&a, &dst[sh..], z, src.len(), src.len() + kc);
    } else {
        vm.sub_z0(&a, &dst[sh..], z);
    }
    if pd > 0 {
        vm.add_z0(&pad[..pd], &dst[sh + src.len() + kc..], z);
    }
}

/// Chunked constant injection `acc += q * value` (`len <= 64`, `t.len() >= acc.len() - acc.len()/2 + 2`).
fn inject_const(vm: &mut Vm, acc: &[u16], q: u16, value: u64, t: &[u16]) {
    vm.inject_fixed(acc, q, value, &t[..t.len().min((acc.len() + 1) / 2 + 2)]);
}

/// Chunked constant injection `acc += q * value` using small clean `tmp`, dirty `pad`, clean `z`.
fn inject_chunked(
    vm: &mut Vm,
    acc: &[u16],
    q: u16,
    value: u64,
    tmp: &[u16],
    pad: &[u16],
    z: u16,
) {
    let bits: Vec<u32> = (0..acc.len()).map(|i| if (value >> i) & 1 == 0 { 1 } else { 0 }).collect();
    vm.scan_weight(acc, &bits, q as i32, tmp, pad, z);
}

/// Controlled chunked KRT add: `if ctl: acc += ids` mod `2^acc.len()`.
fn add_krt_ctl_chunked(
    vm: &mut Vm,
    acc: &[u16],
    ids: &[u32],
    ctl: u16,
    tmp: &[u16],
    pad: &[u16],
    z: u16,
) {
    vm.scan_weight(acc, ids, ctl as i32, tmp, pad, z);
}

/// Uncontrolled constant addition/subtraction `dst +/-= val` mod `2^dst.len()` using clean `tmp`.
fn add_const_u64(
    vm: &mut Vm,
    dst: &[u16],
    val: u64,
    tmp: &[u16],
    pad: &[u16],
    z: u16,
    rev: bool,
) {
    if val == 0 {
        return;
    }
    let bl = (64 - val.leading_zeros()) as usize;
    assert!(bl <= tmp.len(), "add_const_u64: val bits {bl} > tmp {}", tmp.len());
    for j in 0..bl {
        if (val >> j) & 1 != 0 {
            vm.x(tmp[j]);
        }
    }
    if !rev {
        add_shifted(vm, dst, &tmp[..bl], 0, pad, z);
    } else {
        sub_shifted(vm, dst, &tmp[..bl], 0, pad, z);
    }
    for j in 0..bl {
        if (val >> j) & 1 != 0 {
            vm.x(tmp[j]);
        }
    }
}

/// Two's complement conditional negation: `if sig: reg <- -reg mod 2^reg.len()`.
fn cond_neg_reg(vm: &mut Vm, reg: &[u16], sig: u16, pad: &[u16], z: u16) {
    vm.fan(sig, reg);
    vm.add(&pad[..reg.len()], reg, sig, -1, -1);
    vm.sub(&pad[..reg.len()], reg, z, -1, -1);
}

// ---------------------------------------------------------------------------
// Self-contained pure-NCT (`0` Hmr) RNS engine for `E5ScanDp` `85p Y (mul_c mod l)`
// ---------------------------------------------------------------------------

struct E5Rns {
    k: usize,
    l: u32,
    c0: u16,
    f: u16,
    ext: u16,
    sigma: u16,
    scr: Vec<u16>,
    scrx: Vec<u16>,
    lk: Vec<u16>,
    free: Vec<u16>,
    gar: HashMap<u16, Vec<u16>>,
}

impl E5Rns {
    fn alloc(&mut self) -> Vec<u16> {
        assert!(self.free.len() >= self.k, "E5Rns: out of free lanes");
        self.free.drain(0..self.k).collect()
    }

    fn release(&mut self, r: &[u16]) {
        if let Some(g) = self.gar.remove(&r[0]) {
            self.free.splice(0..0, g);
        }
        self.free.splice(0..0, r.iter().copied());
    }

    fn load_c(&self, vm: &mut Vm, c: u32, ctl: i32) {
        for j in 0..=self.k {
            if (c >> j) & 1 == 1 {
                if ctl >= 0 {
                    vm.cx(ctl as u16, self.scr[j]);
                } else {
                    vm.x(self.scr[j]);
                }
            }
        }
    }

    fn load_rt(&self, vm: &mut Vm, ids: &[u32], ctl: i32) {
        let mut full = Vec::with_capacity(self.k + 1);
        for i in 0..=self.k {
            full.push(if i < ids.len() { ids[i] } else { 1 });
        }
        vm.krt(&self.scr, &full, ctl);
    }

    fn te(&self, t: &[u16]) -> Vec<u16> {
        let mut v = Vec::with_capacity(self.k + 1);
        v.extend_from_slice(t);
        v.push(self.ext);
        v
    }

    /// `[te] < 2*l`: subtract `l` if `>= l`; leaves `f = [subtracted]`, `te[k] = 0`.
    fn reduce_te(&self, vm: &mut Vm, te: &[u16]) {
        if !self.scrx.is_empty() && self.k >= 2 && self.k < 31 && self.l & 1 == 1 && self.l < 1 << self.k {
            vm.reduce_odd(te, self.l, self.f, &self.scr);
            return;
        }
        self.load_c(vm, self.l, -1);
        vm.sub(&self.scr, te, self.c0, -1, -1);
        vm.x(self.f);
        vm.cx(te[self.k], self.f);
        self.load_c(vm, self.l, self.f as i32);
        vm.add(&self.scr, te, self.c0, -1, -1);
        self.load_c(vm, self.l, self.f as i32);
        self.load_c(vm, self.l, -1);
    }

    fn reduce(&self, vm: &mut Vm, t: &[u16]) {
        let te = self.te(t);
        self.reduce_te(vm, &te);
    }

    fn add_reg(&self, vm: &mut Vm, t: &[u16], y: &[u16], ctl: i32) {
        if ctl >= 0 {
            vm.ttk_ctrl_add(ctl as u16, y, t, self.c0, self.ext as i32);
        } else {
            vm.add(y, t, self.c0, -1, self.ext as i32);
        }
        self.reduce(vm, t);
        vm.gt(y, t, self.c0, self.f, ctl);
    }

    fn add_rt(&self, vm: &mut Vm, t: &[u16], ids: &[u32], ctl: i32) {
        let sk = &self.scr[..self.k];
        self.load_rt(vm, ids, ctl);
        vm.add(sk, t, self.c0, -1, self.ext as i32);
        self.load_rt(vm, ids, ctl);
        self.reduce(vm, t);
        self.load_rt(vm, ids, ctl);
        vm.gt(sk, t, self.c0, self.f, -1);
        self.load_rt(vm, ids, ctl);
    }

    fn acc_aff_rt(&self, vm: &mut Vm, t: &[u16], x: &[u16], shifts: &[Vec<u32>]) {
        assert_eq!(shifts.len(), self.k);
        for j in 0..self.k {
            self.add_rt(vm, t, &shifts[j], x[j] as i32);
        }
    }

    // Zero destination, canonical first residue. Copy directly.
    fn load_aff_rt(&self, vm: &mut Vm, t: &[u16], x: &[u16], shifts: &[Vec<u32>]) {
        vm.krt(t, &shifts[0], x[0] as i32);
        for j in 1..self.k { self.add_rt(vm, t, &shifts[j], x[j] as i32); }
    }

    fn cond_neg_sig(&self, vm: &mut Vm, t: &[u16], sig: u16) {
        vm.prime_neg(t,sig,self.l,&self.scr,self.c0);
    }

    fn dbl(&self, vm: &mut Vm, t: &[u16]) {
        vm.rot1_up(&self.te(t));
        self.reduce(vm, t);
        vm.cx(t[0], self.f);
    }

    fn mul_to(&self, vm: &mut Vm, t: &[u16], x: &[u16], y: &[u16]) {
        let k = self.k;
        for j in 0..k {
            vm.ccx(x[k - 1], y[j], t[j]);
        }
        for i in (0..k - 1).rev() {
            self.dbl(vm, t);
            self.add_reg(vm, t, y, x[i] as i32);
        }
    }

    fn mul_acc(&self, vm: &mut Vm, z: &[u16], x: &[u16], y: &[u16]) {
        let mut gd = Vec::with_capacity(self.k);
        for i in 0..self.k {
            self.add_reg(vm, z, y, x[i] as i32);
            if i < self.k - 1 {
                vm.cap_begin();
                self.dbl(vm, y);
                let g = vm.cap_end();
                vm.play(&g, false);
                gd.push(g);
            }
        }
        for g in gd.iter().rev() {
            vm.play(g, true);
        }
    }

    fn sq_fold(&self, vm: &mut Vm, x: &[u16]) {
        let parity = x[0];
        let upper = &x[1..];
        let add = (self.l + 1) / 2;
        for &q in upper {
            vm.cx(parity, q);
        }
        for j in 0..upper.len() {
            if (add >> j) & 1 != 0 {
                vm.cx(parity, self.scr[j]);
            }
        }
        let first=add.trailing_zeros() as usize;
        if first<upper.len() {
            vm.add_z0(&self.scr[first..upper.len()],&upper[first..],self.c0);
        }
        for j in 0..upper.len() {
            if (add >> j) & 1 != 0 {
                vm.cx(parity, self.scr[j]);
            }
        }
    }

    fn emit_rom_leaf_3basis(
        vm: &mut Vm,
        sel: u16,
        a: u16,
        b: u16,
        low_ab: u16,
        target: &[u16],
        values: [u32; 4],
    ) {
        vm.scan_leaf(sel, a, b, low_ab, target, values);
    }

    #[allow(clippy::too_many_arguments)]
    fn cube_rom_tree(
        vm: &mut Vm,
        hi: &[u16],
        work: &[u16],
        a: u16,
        b: u16,
        low_ab: u16,
        target: &[u16],
        modulus: u32,
        limit: usize,
        prefix: usize,
        selector: Option<u16>,
        factor: u32,
    ) {
        if prefix >= limit {
            return;
        }
        if hi.is_empty() {
            let sel = selector.expect("cube_rom_tree: selector");
            let m = modulus as u64;
            let fac = factor as u64;
            let values = [0u64, 1, 2, 3].map(|i| {
                let h = prefix as u64 + i;
                (((((h * h) % m) * h) % m) * fac % m) as u32
            });
            Self::emit_rom_leaf_3basis(vm, sel, a, b, low_ab, target, values);
            return;
        }
        let (&bit, rest) = hi.split_last().unwrap();
        let one = prefix + (4usize << rest.len());
        match selector {
            None => {
                vm.x(bit);
                Self::cube_rom_tree(
                    vm, rest, work, a, b, low_ab, target, modulus, limit, prefix, Some(bit), factor,
                );
                vm.x(bit);
                Self::cube_rom_tree(
                    vm, rest, work, a, b, low_ab, target, modulus, limit, one, Some(bit), factor,
                );
            }
            Some(s) => {
                let (&anc, tail) = work.split_first().expect("cube_rom_tree: clean work");
                vm.ccx(s, bit, anc);
                vm.cx(s, anc);
                Self::cube_rom_tree(
                    vm, rest, tail, a, b, low_ab, target, modulus, limit, prefix, Some(anc), factor,
                );
                vm.cx(s, anc);
                Self::cube_rom_tree(
                    vm, rest, tail, a, b, low_ab, target, modulus, limit, one, Some(anc), factor,
                );
                vm.ccx(s, bit, anc);
            }
        }
    }

    /// Computes `t = -x^3 mod l` into clean `t == |0>` (`0` Hmr, uses only `self.scr`).
    /// NOTE: NOT self-inverse (ends with `cond_neg_sig`) — always capture and replay in reverse!
    fn cube_rom_neg(&self, vm: &mut Vm, t: &[u16], x: &[u16], bank:&[u16]) {
        assert!(self.k >= 5 && (self.l & 1) == 1);
        self.sq_fold(vm, x);
        let addr = &x[1..];
        let (a, b) = (addr[0], addr[1]);
        let limit = (self.l as usize + 1) / 2;
        let factor = self.l - (8 % self.l);
        if (9..=10).contains(&self.k) && self.scr.len()>=self.k+1 {
            let work=[&self.scr[..], &[self.c0,self.ext,self.f],bank].concat();
            vm.scan_poly(addr,t,&work,self.l,true, factor, 0);
        } else {
            let low_ab = self.scr[0];
            let work = &self.scr[1..];
            vm.ccx(a, b, low_ab);
            Self::cube_rom_tree(
                vm, &addr[2..], work, a, b, low_ab, t, self.l, limit, 0, None, factor,
            );
            vm.ccx(a, b, low_ab);
        }
        if bank.is_empty(){self.sq_fold(vm,x);}
        // For canonical x at an odd prime, odd x implies x^3 != 0.
        // In that branch l-t is already canonical. The constant l+1
        // is even, so its low zero bit needs no carry ladder.
        let k=self.k;
        if (3..=1021).contains(&self.l) && (2..=self.l.isqrt()).all(|d|self.l%d!=0) {
            vm.fan(x[0],t);
            for i in 1..k {if (self.l+1)>>i&1!=0 {vm.cx(x[0],self.scr[i]);}}
            let first=(self.l+1).trailing_zeros() as usize;
            if first<k {vm.add_z0(&self.scr[first..k],&t[first..],self.c0);}
            for i in 1..k {if (self.l+1)>>i&1!=0 {vm.cx(x[0],self.scr[i]);}}
        }else{self.cond_neg_sig(vm,t,x[0]);}
    }

    fn with_anf<F: FnOnce(&mut Vm, &[u16])>(&self, vm: &mut Vm, addr: &[u16], body: F) -> bool {
        let w = addr.len();
        if w == 0 || w > 4 {
            return false;
        }
        let need = (1usize << w) - w - 1;
        let mut anc: Vec<u16> = Vec::with_capacity(self.lk.len() + self.free.len());
        anc.extend_from_slice(&self.lk);
        anc.extend_from_slice(&self.free);
        if anc.len() < need {
            return false;
        }
        let mut wires = [0u16; 16];
        let mut ops: Vec<(u16, u16, u16)> = Vec::with_capacity(need);
        let mut used = 0usize;
        for mask in 1usize..(1usize << w) {
            let tz = mask.trailing_zeros() as usize;
            if mask.count_ones() == 1 {
                wires[mask] = addr[tz];
            } else {
                let prev = mask & (mask - 1);
                let a = anc[used];
                used += 1;
                vm.ccx(wires[prev], addr[tz], a);
                ops.push((wires[prev], addr[tz], a));
                wires[mask] = a;
            }
        }
        body(vm, &wires[..(1usize << w)]);
        for &(x, y, z) in ops.iter().rev() {
            vm.ccx(x, y, z);
        }
        true
    }

    fn xor_anf_into(&self, vm: &mut Vm, w: usize, wires: &[u16], table: &[u32], dst: &[u16]) {
        let mut anf = table.to_vec();
        for bit in 0..w {
            let step = 1usize << bit;
            for mask in 0..(1usize << w) {
                if (mask & step) != 0 {
                    anf[mask] ^= anf[mask ^ step];
                }
            }
        }
        if anf[0] != 0 {
            for j in 0..dst.len() {
                if (anf[0] >> j) & 1 == 1 {
                    vm.x(dst[j]);
                }
            }
        }
        for mask in 1..(1usize << w) {
            let v = anf[mask];
            if v == 0 {
                continue;
            }
            let src = wires[mask];
            for j in 0..dst.len() {
                if (v >> j) & 1 == 1 {
                    vm.cx(src, dst[j]);
                }
            }
        }
    }

    fn sel_into(
        &self,
        vm: &mut Vm,
        anc: &mut Vec<u16>,
        table: &[u32],
        ctl: i32,
        bits: &[u16],
        base: usize,
        dst: &[u16],
    ) {
        if bits.is_empty() {
            let v = table[base];
            for j in 0..dst.len() {
                if (v >> j) & 1 == 1 {
                    if ctl >= 0 {
                        vm.cx(ctl as u16, dst[j]);
                    } else {
                        vm.x(dst[j]);
                    }
                }
            }
            return;
        }
        let b = bits[bits.len() - 1];
        let rest = &bits[..bits.len() - 1];
        let wt = 1usize << (bits.len() - 1);
        if ctl < 0 {
            vm.x(b);
            self.sel_into(vm, anc, table, b as i32, rest, base, dst);
            vm.x(b);
            self.sel_into(vm, anc, table, b as i32, rest, base + wt, dst);
        } else {
            let a = anc.pop().expect("E5Rns: lookup no clean lane");
            let c = ctl as u16;
            vm.ccx(c, b, a);
            vm.cx(c, a);
            self.sel_into(vm, anc, table, a as i32, rest, base, dst);
            vm.cx(c, a);
            self.sel_into(vm, anc, table, a as i32, rest, base + wt, dst);
            vm.ccx(c, b, a);
            anc.push(a);
        }
    }

    fn lookup_into(&self, vm: &mut Vm, addr: &[u16], table: &[u32], dst: &[u16]) {
        let mut anc = self.lk.clone();
        self.sel_into(vm, &mut anc, table, -1, addr, 0, dst);
    }

    fn consts(&self, n: usize) -> Vec<u32> {
        let mut c = 1u32 % self.l;
        (0..n)
            .map(|_| {
                let v = c;
                c = (2 * c) % self.l;
                v
            })
            .collect()
    }

    fn table(&self, cs: &[u32]) -> Vec<u32> {
        (0..1usize << cs.len())
            .map(|a| {
                let mut v = 0u32;
                for j in 0..cs.len() {
                    if (a >> j) & 1 == 1 {
                        v = (v + cs[j]) % self.l;
                    }
                }
                v
            })
            .collect()
    }

    fn add_sel(&self, vm: &mut Vm, t: &[u16], addr: &[u16], table: &[u32]) {
        let te = self.te(t);
        let sk = &self.scr[..self.k];
        let top = 2u32 << self.k;
        let l = self.l;
        let tm: Vec<u32> = table.iter().map(|&c| c + top - l).collect();
        let tc: Vec<u32> = table.iter().map(|&c| (1u32 << self.k) - c).collect();
        let w = addr.len();
        if self.with_anf(vm, addr, |vm, wires| {
            self.xor_anf_into(vm, w, wires, &tm, &self.scr[..=self.k]);
            vm.add(&self.scr, &te, self.c0, -1, -1);
            self.xor_anf_into(vm, w, wires, &tm, &self.scr[..=self.k]);
            vm.cx(self.ext, self.f);
            self.load_c(vm, l, self.f as i32);
            vm.add(&self.scr, &te, self.c0, -1, -1);
            self.load_c(vm, l, self.f as i32);
            self.xor_anf_into(vm, w, wires, &tc, &self.scr[..=self.k]);
            vm.carry(sk, t, self.c0, self.f, -1);
            vm.cx(self.scr[self.k], self.f);
            self.xor_anf_into(vm, w, wires, &tc, &self.scr[..=self.k]);
        }) {
            return;
        }
        self.lookup_into(vm, addr, &tm, &self.scr[..=self.k]);
        vm.add(&self.scr, &te, self.c0, -1, -1);
        self.lookup_into(vm, addr, &tm, &self.scr[..=self.k]);
        vm.cx(self.ext, self.f);
        self.load_c(vm, l, self.f as i32);
        vm.add(&self.scr, &te, self.c0, -1, -1);
        self.load_c(vm, l, self.f as i32);
        self.lookup_into(vm, addr, &tc, &self.scr[..=self.k]);
        vm.carry(sk, t, self.c0, self.f, -1);
        vm.cx(self.scr[self.k], self.f);
        self.lookup_into(vm, addr, &tc, &self.scr[..=self.k]);
    }

    /// Non-lazy residue of unsigned register `reg` mod `l` (uses ONLY `k` lanes, `0` gar!).
    fn lin_nonlazy(&mut self, vm: &mut Vm, reg: &[u16]) -> Vec<u16> {
        let t = self.alloc();
        let cs = self.consts(reg.len());
        let mut i = 0usize;
        while i < reg.len() {
            let w = 4usize.min(reg.len() - i);
            let addr = &reg[i..i + w];
            let table = self.table(&cs[i..i + w]);
            self.add_sel(vm, &t, addr, &table);
            i += w;
        }
        t
    }

    /// Lazily reduced residue of register `reg` (optionally signed by `self.sigma`) mod `l`.
    fn lin_lazy(&mut self, vm: &mut Vm, reg: &[u16], signed: bool) -> Vec<u16> {
        let k = self.k;
        let nn = (reg.len() + 3) / 4;
        let mut g_n = 1usize;
        while (1usize << g_n) < nn {
            g_n += 1;
        }
        assert!(g_n <= self.scrx.len(), "E5Rns::lin_lazy: g_n {g_n} > scrx");
        let t = self.alloc();
        assert!(self.free.len() >= g_n, "E5Rns::lin_lazy: out of free lanes");
        let g: Vec<u16> = self.free.drain(0..g_n).collect();
        self.gar.insert(t[0], g.clone());
        let mut acc = t.clone();
        acc.extend_from_slice(&g);
        let mut wide: Vec<u16> = self.scr[..k].to_vec();
        wide.extend_from_slice(&self.scrx[..g_n]);

        let cs = self.consts(reg.len());
        let chunks: Vec<_> = reg.chunks(4).zip(cs.chunks(4))
            .map(|(a, c)| (a.to_vec(), self.table(c), 0u64)).collect();
        let anc = [&self.lk[..], &self.free[..], &self.scr[k..=k]].concat();
        if vm.folded_lazy(&chunks, k, self.l, &acc, &wide, self.c0, &anc, 0).is_none() {
            let mut cur_max = 0u64;
            let mut first = true;
            let mut i = 0usize;
            while i < reg.len() {
                let w = 4usize.min(reg.len() - i);
                let addr = &reg[i..i + w];
                let table = self.table(&cs[i..i + w]);
                let tmax = *table.iter().max().unwrap() as u64;
                cur_max += tmax;
                if first {
                    if !self.with_anf(vm, addr, |vm, wires| {
                        self.xor_anf_into(vm, w, wires, &table, &acc[..k]);
                    }) {
                        self.lookup_into(vm, addr, &table, &acc[..k]);
                    }
                    first = false;
                } else {
                    let bits = if cur_max == 0 {
                        1
                    } else {
                        (u64::BITS - cur_max.leading_zeros()) as usize
                    };
                    let cur_w = bits.max(k).min(k + g_n);
                    if !self.with_anf(vm, addr, |vm, wires| {
                        self.xor_anf_into(vm, w, wires, &table, &self.scr[..k]);
                        vm.add(&wide[..cur_w], &acc[..cur_w], self.c0, -1, -1);
                        self.xor_anf_into(vm, w, wires, &table, &self.scr[..k]);
                    }) {
                        self.lookup_into(vm, addr, &table, &self.scr[..k]);
                        vm.add(&wide[..cur_w], &acc[..cur_w], self.c0, -1, -1);
                        self.lookup_into(vm, addr, &table, &self.scr[..k]);
                    }
                }
                i += w;
            }
        }
        // Restoring division from top: leaves `t < l` and exact quotient in `g[0..g_n]`.
        vm.scan_divide(&acc,k,self.l,&self.scr,self.c0);
        if signed {
            self.cond_neg_sig(vm, &t, self.sigma);
        }
        t
    }

    /// Evaluates `h_raw = C_0 mod l = nu * y * (y + c_2 * nu) - rho^3 - rho * nu * (c_1 * rho + c_3 * nu) mod l`
    /// into clean h_raw. Retain the second product until the enclosing inverse
    /// when the multiplier and injection can use the prefix alone.
    #[allow(clippy::too_many_arguments)]
    fn eval_c0_mod_l(
        &mut self,
        vm: &mut Vm,
        h_raw: &[u16],
        r_full: &[u16],
        y_full: &[u16],
        p_lo: &[u16],
        c1_sh: &[Vec<u32>],
        c2_sh: &[Vec<u32>],
        c3_sh: &[Vec<u32>],
    ) {
        if (9..=10).contains(&self.k) && self.l>=456 && self.free.len()>=50 && self.scrx.len()==6
            && y_full.len()==256 && p_lo.len()==110 && r_full.len()==128 {
            // Factor out nu. Retain all three input residues through injection.
            let (k,l)=(self.k,self.l);
            let wide_guards=k==9 && self.free.len()>=52;
            for raw in [p_lo,y_full,r_full] {
                let guards=if wide_guards{if raw.len()==110{3}else{6}}else{match raw.len(){256=>5,128=>3,_=>2}};
                let top=self.free.drain(..guards).collect::<Vec<_>>();
                let pool=[h_raw,&self.scr[..],&[self.c0,self.f,self.ext]].concat();
                vm.scan_seeded(raw,k,l,&top,&pool);
            }
            let (nu,y,rho)=(&p_lo[..k],&y_full[..k],&r_full[..k]);
            vm.negate_factor(nu,self.sigma,l,&self.scr,self.c0);
            let mut affine=|vm:&mut Vm,a:&[u16],p:Option<&[Vec<u32>]>,b:&[u16],q:&[Vec<u32>]|{
                let mut acc=self.alloc();
                let n=k+if p.is_some(){5}else{4};
                acc.extend(self.free.drain(..n-k));
                let wide=[&self.scr[..k],&self.scrx[..n-k]].concat();
                if p.is_none(){for j in 0..k{vm.cx(a[j],acc[j]);}}
                let mut mass=if p.is_none(){l-1}else{0};
                for (x,coeff) in [(a,p),(b,Some(q))]{
                    if let Some(weights)=coeff{
                        for j in 0..k{
                            if mass==0 {vm.krt(&acc[..k],&weights[j],x[j] as i32);}
                            else{
                                let w=(mass+l-1).ilog2() as usize+1;
                                self.load_rt(vm,&weights[j],x[j] as i32);
                                vm.cuccaro_zero_slice_add(&wide[..w],&acc[..w],self.c0,k,w);
                                self.load_rt(vm,&weights[j],x[j] as i32);
                            }
                            mass+=l-1;
                        }
                    }
                }
                // For the second dot operand, complement the shifted result
                // to get l - v, allowing l as the image of zero.
                let origin=if p.is_some(){(1<<k)-1-l}else{0};
                let half=1u32<<(k-1);
                let shift=if p.is_some(){l-half%l}else{half};
                vm.finish_divide(&acc,k,l,&wide,self.c0,false,origin,(1u64<<n)-shift as u64);
                acc
            };
            vm.cap_begin();
            let v=affine(vm,rho,Some(c1_sh),nu,c3_sh);
            let release=vm.cap_end();
            vm.play(&release,false);
            vm.cap_begin();
            let u=affine(vm,y,None,nu,c2_sh);
            let keep=vm.cap_end();
            vm.play(&keep,false);
            // The complemented selector can be l. Each factor is at most
            // l. Reclaim u after the shared division.
            vm.xs(&v[..k]);
            // Four new guard digits. Use H for the high quotient
            // through the two affine inverses, then relocate it to V.
            let pool=[&self.free[..],&self.lk[..],&self.scrx[4..],&h_raw[..5]].concat();
            let acc=&pool[..2*k+1];
            vm.offset_dot(acc,&u[..k],y,&v[..k],rho,l,&self.scr,self.c0);
            vm.play(&keep,true);
            // scrx[4] is borrowed only by the first affine inverse.
            vm.xs(&v[..k]);
            vm.swap(self.scrx[4],u[0]);
            vm.play(&release,true);
            vm.swap(self.scrx[4],u[0]);
            assert!(!acc[..k].iter().any(|q|h_raw.contains(q)));
            for j in 0..5{if acc.contains(&h_raw[j]){vm.swap(h_raw[j],v[k+j]);}}
            self.cube_rom_neg(vm,h_raw,rho,&[&u[..],&self.scrx[..1]].concat());
            let wide=[h_raw,&v[..k]].concat();
            vm.signed_product(&wide,&acc[..k],nu,l,&self.scr,self.c0);
            self.free=u;
            self.lk.clear();
            self.scrx.truncate(4);
            return;
        }
        // 1. `nu = (-1)^sig * v_0 mod l` (`k + 5 <= 15` lanes; remains allocated until outer `prog` reverse).
        let nu = self.lin_lazy(vm, p_lo, true);

        // 2. Half 1: `h_raw = (nu * y) * (y + c_2 * nu) mod l` (peak `15 + 10 + 16 = 41 <= 49`!).
        let t1 = self.alloc();
        vm.cap_begin();
        let y_mod = self.lin_lazy(vm, y_full, false);
        self.mul_to(vm, &t1, &nu, &y_mod);
        self.acc_aff_rt(vm, &y_mod, &nu, c2_sh);
        let g_h1 = vm.cap_end();
        vm.play(&g_h1, false);
        self.mul_to(vm, h_raw, &t1, &y_mod);
        vm.play(&g_h1, true);
        self.release(&y_mod);
        self.release(&t1);

        // 3. Half 2: `h_raw -= rho^3 + (rho * nu) * (c_1 * rho + c_3 * nu) mod l`
        // Keep the quotient only until g_rho is reversed. Both
        // temporaries must still fit while rho and nu are live.
        vm.cap_begin();
        let rho = if r_full.len() == 128 && self.scrx.len() >= 5
            && self.free.len() >= 3 * self.k + 5 {
            self.lin_lazy(vm, r_full, false)
        } else {
            self.lin_nonlazy(vm, r_full)
        };
        let g_rho = vm.cap_end();
        vm.play(&g_rho, false);

        let t1 = self.alloc();
        // 3a. `h_raw += (-rho^3) mod l`:
        vm.cap_begin();
        self.cube_rom_neg(vm, &t1, &rho,&[]);
        let g_cube = vm.cap_end();
        vm.play(&g_cube, false);
        self.add_reg(vm, h_raw, &t1, -1);
        vm.play(&g_cube, true);

        // 3b. `h_raw -= (rho * nu) * (c_1 * rho + c_3 * nu) mod l`:
        let t2 = self.alloc();
        vm.cap_begin();
        self.mul_to(vm, &t1, &rho, &nu);
        self.load_aff_rt(vm, &t2, &rho, c1_sh);
        self.acc_aff_rt(vm, &t2, &nu, c3_sh);
        let g_h2 = vm.cap_end();
        vm.play(&g_h2, false);
        if self.free.len() < self.k && self.k <= 10 && self.scrx.len() == 6 {
            // Subtract each partial product independently. The final
            // doubled factor may stay scaled until inverse playback.
            for i in 0..self.k {
                vm.cap_begin();
                self.add_reg(vm, h_raw, &t2, t1[i] as i32);
                let partial = vm.cap_end();
                vm.play(&partial, true);
                if i+1 < self.k { self.dbl(vm, &t2); }
            }
            return;
        }
        vm.cap_begin();
        self.mul_acc(vm, h_raw, &t1, &t2);
        let g_ma = vm.cap_end();
        vm.play(&g_ma, true);
        vm.play(&g_h2, true);

        self.release(&t2);
        self.release(&t1);
        vm.play(&g_rho, true);
        self.release(&rho);
    }
}

/// Classical helper: compute `[c, 2*c, ..., 2^{k-1}*c] mod l` as `k` KRT bit-id vectors
/// via chained 1-step `reduce_small(..., 2 * l)` doubling (exact `0`-lambda).
fn build_cl_shifts(
    cl: &mut Cl,
    vm: &mut Vm,
    base: &[u16],
    l: u64,
    k_bits: usize,
) -> Vec<Vec<u32>> {
    let mut out = Vec::with_capacity(k_bits);
    let mut cur = base.to_vec();
    out.push(cur.iter().map(|&x| x as u32 + 2).collect());
    for _ in 1..k_bits {
        let m = cl.next;
        let v = cl.vec(k_bits + 1);
        for i in 0..k_bits {
            cl.xor_pub(&mut |g| vm.rec(g), v[i + 1], cur[i]);
        }
        let nxt = cl.reduce_small(&mut |g| vm.rec(g), &v, l, k_bits, 2 * l);
        cur = cl.keep(&mut |g| vm.rec(g), m, &nxt);
        out.push(cur.iter().map(|&x| x as u32 + 2).collect());
    }
    out
}

// ---------------------------------------------------------------------------
// 1. `85p Y (mul_c mod l)` RNS evaluator (`y_clean`: `44` bits, `sp_y`: `82` bits)
// ---------------------------------------------------------------------------

#[allow(clippy::too_many_arguments)]
fn emit_e5_rns_y(
    vm: &mut Vm,
    cl: &mut Cl,
    tables: &[(u32, usize, u64, [u64; 10])],
    cl_res: &[(Vec<u16>, Vec<u16>, Vec<u16>, Vec<u16>)],
    y_clean: &[u16],
    sp_y: &[u16],
    r_full: &[u16],
    y_full: &[u16],
    p_lo: &[u16],
    sig: u16,
    rev: bool,
) {
    assert!((40..=44).contains(&y_clean.len()), "y_clean len {}", y_clean.len());
    assert!(sp_y.len() >= 81, "sp_y len {} < 81", sp_y.len());
    assert_eq!(tables.len(), cl_res.len());
    let cl_mark = cl.next;

    for (idx,peer,end) in Vm::seed_order(&tables.iter().map(|x|x.0).collect::<Vec<_>>(),rev) {
        let (l, k_bits, _d_l, w) = tables[idx];
        let l64 = l as u64;
        let (ref rc1, ref rc2, ref rc3, ref rcl) = cl_res[idx];

        let c1_sh = build_cl_shifts(cl, vm, rc1, l64, k_bits);
        let c2_sh = build_cl_shifts(cl, vm, rc2, l64, k_bits);
        let c3_sh = build_cl_shifts(cl, vm, rc3, l64, k_bits);
        let cl_sh = build_cl_shifts(cl, vm, rcl, l64, k_bits);

        let scr_end = 3 + (k_bits + 1);
        let scrx_end = scr_end + 6;
        let lk_end = scrx_end + 3;
        let h_end = lk_end + k_bits;
        let h_raw = &sp_y[lk_end..h_end];

        let mut r = E5Rns {
            k: k_bits,
            l,
            c0: sp_y[0],
            f: sp_y[1],
            ext: sp_y[2],
            sigma: sig,
            scr: sp_y[3..scr_end].to_vec(),
            scrx: sp_y[scr_end..scrx_end].to_vec(),
            lk: sp_y[scrx_end..lk_end].to_vec(),
            free: sp_y[h_end..].to_vec(),
            gar: HashMap::new(),
        };

        vm.prime_begin(peer);
        vm.cap_begin();
        r.eval_c0_mod_l(vm, h_raw, r_full, y_full, p_lo, &c1_sh, &c2_sh, &c3_sh);
        let prog = vm.cap_end();
        vm.prime_play(&prog,end,false);

        let (t_out, inj_scr) = if r.lk.is_empty() {
            // The four high digits of the returned affine word
            // hold the runtime product quotient across injection.
            (r.free[..k_bits].to_vec(),sp_y[..3+k_bits].to_vec())
        } else if r.free.len() < k_bits+23 {
            // The runtime shifts have exactly k digits. load_rt skips
            // scr[k], add_rt uses scr[..k] and reduce_odd uses k-1
            // digits. Reuse that untouched top digit with scrx and lk.
            assert!(cl_sh.iter().all(|v| v.len() == k_bits));
            let mut spare = [r.free.as_slice(), &r.lk, &r.scrx, &r.scr[k_bits..]].concat();
            let inj = spare.split_off(k_bits);
            let prefix = [&sp_y[..3+k_bits], &inj[..]].concat();
            (spare, prefix)
        } else {
            assert!(r.free.len() >= k_bits + 23);
            let mut inj = r.free[k_bits..].to_vec();
            inj.push(r.lk[0]);
            (r.free[..k_bits].to_vec(), inj)
        };

        vm.cap_begin();
        if r.lk.is_empty(){
            let k=k_bits;
            let wide=[&r.scr[..k],&r.scrx[..4]].concat();
            let acc=&r.free;
            vm.krt(&acc[..k],&cl_sh[0],h_raw[0] as i32);
            for i in 1..k{
                let w=(((i+1)*(l as usize-1)).ilog2()as usize+1).max(k);
                vm.krt(&r.scr[..k],&cl_sh[i],h_raw[i] as i32);
                vm.cuccaro_zero_slice_add(&wide[..w],&acc[..w],r.c0,k,w);
                vm.krt(&r.scr[..k],&cl_sh[i],h_raw[i] as i32);
            }
            vm.scan_divide(acc,k,l,&r.scr,r.c0);
        }else{r.load_aff_rt(vm, &t_out, h_raw, &cl_sh);}
        let mul_cl = vm.cap_end();
        vm.play(&mul_cl, false);

        vm.cap_begin();
        let free=inj_scr.len().min(23);
        let weights=w[..k_bits].iter().map(|&x|x as u128).collect::<Vec<_>>();
        vm.scan_fixed_groups(y_clean,&t_out[..k_bits],&weights,&inj_scr[..free],&[]);
        let inj = vm.cap_end();
        vm.play(&inj, rev);

        vm.play(&mul_cl, true);
        vm.prime_play(&prog,end,true);
        cl.release(&mut |g| vm.rec(g), cl_mark);
    }
}

// ---------------------------------------------------------------------------
// 2. ZERO-RNS pure diag-popcount `V` (`v_clean`: `62` bits, `sp_v`: `20` bits)
// ---------------------------------------------------------------------------

#[allow(clippy::too_many_arguments)]
fn emit_e5_v62(
    vm: &mut Vm, cl:&mut Cl,
    v1_w62: &[u64],
    ids_v2: &[u32],
    ids_v3: &[u32],
    ids_v4: &[u32],
    v_clean: &[u16],
    r_full: &[u16],
    y_full: &[u16],
    p_lo: &[u16],
    sig: u16,
    sp_v: &[u16],
    pad: &[u16],
    rev: bool,
) {
    assert_eq!(v_clean.len(), 62);
    let p_lo_len = p_lo.len();
    assert!((110..=114).contains(&p_lo_len));
    assert!(sp_v.len() >= 19);
    let cnt_all = &sp_v[0..8]; // max popcount 128 -> 8 bits
    let tmp_bias = &sp_v[0..sp_v.len()-1];
    let z_inj = sp_v[sp_v.len()-1];
    let z_neg = sp_v[0];

    // Pass A (unsigned): V1 (`2^-L * y * v0`) + V2 (`neg_c_v2 * r * v0`) + `E5_BIAS_V2`.
    let pass_unsigned = |vm: &mut Vm, cl:&mut Cl, is_rev: bool| {
        // V1: d = 0..L (compile-time rounded) + d = (cut-6)..cut (exact shift) + triangle(cut):
        let do_v1 = |vm: &mut Vm, is_rev: bool| {
            let mut d_lo: Vec<usize> = (0..p_lo_len).collect();
            if is_rev {
                d_lo.reverse();
            }
            for d in d_lo {
                let np = d + 1;
                let w_d = (usize::BITS - np.leading_zeros()) as usize;
                let cnt = &cnt_all[..w_d];
                let pairs: Vec<_> = (0..=d).map(|j| { let i = d - j; (y_full[i],p_lo[j]) }).collect();
                vm.cap_begin();
                vm.diagonal_count(cnt, &sp_v[cnt.len()..], None, &pairs);
                let pop = vm.cap_end();
                vm.play(&pop, false);
                vm.cap_begin();
                let weights=v1_w62[d..d+w_d].iter().map(|&x|x as u128).collect::<Vec<_>>();
                vm.scan_fixed_groups(v_clean,cnt,&weights,&sp_v[w_d..],pad);
                let add = vm.cap_end();
                vm.play(&add, is_rev);
                vm.play(&pop, true);
            }
            let cut = p_lo_len + 194; // 304 for L=110, 308 for L=114
            vm.scan_triangle(v_clean,p_lo,y_full,cut,sp_v,is_rev);
            let mut d_hi: Vec<usize> = (cut - 6..cut).collect();
            if is_rev {
                d_hi.reverse();
            }
            for d in d_hi {
                let j0 = d.saturating_sub(255);
                let j1 = d.min(p_lo_len - 1);
                let np = j1 - j0 + 1;
                let w_d = (usize::BITS - np.leading_zeros()) as usize;
                let cnt = &cnt_all[..w_d];
                let clean_d = &sp_v[w_d..sp_v.len()-1];
                let pairs: Vec<_> = (j0..=j1).map(|j| { let i = d - j; (y_full[i],p_lo[j]) }).collect();
                vm.cap_begin();
                vm.diagonal_count(cnt, &sp_v[cnt.len()..], None, &pairs);
                let pop = vm.cap_end();
                vm.play(&pop, false);
                vm.cap_begin();
                let drop = cut - d;
                if drop < w_d {
                    add_shifted_clean_pad(vm, v_clean, &cnt[drop..w_d], 0, clean_d, pad, z_inj);
                }
                let add = vm.cap_end();
                vm.play(&add, is_rev);
                vm.play(&pop, true);
            }
        };

        // V2: `neg_c_v2 * r * v_0` (`127+L` diagonals):
        let do_v2 = |vm: &mut Vm, cl:&mut Cl, is_rev: bool| {
            let max_m = 135 + p_lo_len;
            let mut diags: Vec<usize> = (0..(127 + p_lo_len)).collect();
            if is_rev {
                diags.reverse();
            }
            for d in diags {
                let j0 = d.saturating_sub(127);
                let j1 = d.min(p_lo_len - 1);
                let np = j1 - j0 + 1;
                let w_d = (usize::BITS - np.leading_zeros()) as usize;
                let cnt = &cnt_all[..w_d];
                let pairs: Vec<_> = (j0..=j1).map(|j| { let i = d - j; (r_full[i],p_lo[j]) }).collect();
                vm.cap_begin();
                vm.diagonal_count(cnt, &sp_v[cnt.len()..], None, &pairs);
                let pop = vm.cap_end();
                vm.play(&pop, false);
                let rows:Vec<_>=(0..w_d).map(|b|{
                    let lo=max_m+8-d-b;
                    ids_v2[lo..lo+62].to_vec()
                }).collect();
                vm.scan_public(cl,v_clean,cnt,&rows,&sp_v[w_d..],pad,is_rev,false);
                vm.play(&pop, true);
            }
        };

        if !is_rev {
            do_v1(vm, false);
            do_v2(vm, cl, false);
            add_const_u64(vm, v_clean, E5_BIAS_V2, tmp_bias, pad, z_inj, false);
        } else {
            add_const_u64(vm, v_clean, E5_BIAS_V2, tmp_bias, pad, z_inj, true);
            do_v2(vm, cl, true);
            do_v1(vm, true);
        }
    };

    // Pass B (signed): V3 (`c_v3 * y^2`) + V4 (`neg_c_v4 * r^2`) + `E5_BIAS_V34`.
    let pass_signed = |vm: &mut Vm, cl:&mut Cl, is_rev: bool| {
        // V3: `c_v3 * y^2` (`511` diagonals, max `d + b = 517`):
        let do_v3 = |vm: &mut Vm, cl:&mut Cl, is_rev: bool| {
            let max_m = 519usize;
            let mut diags: Vec<usize> = (0..=510).collect();
            if is_rev {
                diags.reverse();
            }
            for d in diags {
                let has_sq = (d & 1) == 0;
                let (i0, i1, has_pairs) = if d >= 2 {
                    let sm = d - 1;
                    let a = sm.saturating_sub(255);
                    let b = ((sm - 1) / 2).min(255);
                    (a, b, a <= b)
                } else {
                    (0, 0, false)
                };
                let np = (has_sq as usize) + if has_pairs { i1 - i0 + 1 } else { 0 };
                if np == 0 {
                    continue;
                }
                let w_d = (usize::BITS - np.leading_zeros()) as usize;
                let cnt = &cnt_all[..w_d];
                let square = has_sq.then(|| y_full[d / 2]);
                let pairs: Vec<_> = if has_pairs {
                    (i0..=i1).map(|i| { let j = d - 1 - i; (y_full[i],y_full[j]) }).collect()
                } else { Vec::new() };
                vm.cap_begin();
                vm.diagonal_count(cnt, &sp_v[cnt.len()..], square, &pairs);
                let pop = vm.cap_end();
                vm.play(&pop, false);
                let rows:Vec<_>=(0..w_d).map(|b|{
                    let lo=max_m+8-d-b;
                    ids_v3[lo..lo+62].to_vec()
                }).collect();
                vm.scan_public(cl,v_clean,cnt,&rows,&sp_v[w_d..],pad,is_rev,false);
                vm.play(&pop, true);
            }
        };

        // V4: `neg_c_v4 * r^2` (`255` diagonals, max `d + b = 261`):
        let do_v4 = |vm: &mut Vm, cl:&mut Cl, is_rev: bool| {
            let max_m = 263usize;
            let mut diags: Vec<usize> = (0..=254).collect();
            if is_rev {
                diags.reverse();
            }
            for d in diags {
                let has_sq = (d & 1) == 0;
                let (i0, i1, has_pairs) = if d >= 2 {
                    let sm = d - 1;
                    let a = sm.saturating_sub(127);
                    let b = ((sm - 1) / 2).min(127);
                    (a, b, a <= b)
                } else {
                    (0, 0, false)
                };
                let np = (has_sq as usize) + if has_pairs { i1 - i0 + 1 } else { 0 };
                if np == 0 {
                    continue;
                }
                let w_d = (usize::BITS - np.leading_zeros()) as usize;
                let cnt = &cnt_all[..w_d];
                let square = has_sq.then(|| r_full[d / 2]);
                let pairs: Vec<_> = if has_pairs {
                    (i0..=i1).map(|i| { let j = d - 1 - i; (r_full[i],r_full[j]) }).collect()
                } else { Vec::new() };
                vm.cap_begin();
                vm.diagonal_count(cnt, &sp_v[cnt.len()..], square, &pairs);
                let pop = vm.cap_end();
                vm.play(&pop, false);
                let rows:Vec<_>=(0..w_d).map(|b|{
                    let lo=max_m+8-d-b;
                    ids_v4[lo..lo+62].to_vec()
                }).collect();
                vm.scan_public(cl,v_clean,cnt,&rows,&sp_v[w_d..],pad,is_rev,false);
                vm.play(&pop, true);
            }
        };

        if !is_rev {
            do_v3(vm, cl, false);
            do_v4(vm, cl, false);
            add_const_u64(vm, v_clean, E5_BIAS_V34, tmp_bias, pad, z_inj, false);
        } else {
            add_const_u64(vm, v_clean, E5_BIAS_V34, tmp_bias, pad, z_inj, true);
            do_v4(vm, cl, true);
            do_v3(vm, cl, true);
        }
    };

    if !rev {
        pass_unsigned(vm, cl, false);
        cond_neg_reg(vm, v_clean, sig, pad, z_neg);
        pass_signed(vm, cl, false);
        cond_neg_reg(vm, v_clean, sig, pad, z_neg);
    } else {
        cond_neg_reg(vm, v_clean, sig, pad, z_neg);
        pass_signed(vm, cl, true);
        cond_neg_reg(vm, v_clean, sig, pad, z_neg);
        pass_unsigned(vm, cl, true);
    }
}

// ---------------------------------------------------------------------------
// 3. `g_2` into `v_reg` & in-place `A_88` on `y_10[168..256]`
// ---------------------------------------------------------------------------

#[allow(clippy::too_many_arguments)]
fn emit_e5_g2(
    vm: &mut Vm, cl:&mut Cl,
    ids_g2: &[u32],
    v_reg: &[u16],
    v_clean: &[u16],
    r_full: &[u16],
    y_full: &[u16],
    sp_v: &[u16],
    pad: &[u16],
    rev: bool,
) {
    assert_eq!(v_reg.len(), 80);
    assert_eq!(v_clean.len(), 62);
    assert!(sp_v.len() >= 19);
    let tmp = &sp_v[0..sp_v.len()-1]; // 18 clean lanes -> ceil(62/18) = 4 chunks!
    let z = sp_v[sp_v.len()-1];
    let max_m = 130usize;

    let rows:Vec<_>=(0..128).map(|i|{
        let lo=max_m+8-i;
        ids_g2[lo..lo+62].to_vec()
    }).collect();
    if !rev {vm.scan_public(cl,v_clean,r_full,&rows,sp_v,pad,false,false);}
    vm.cap_begin();
    add_const_u64(vm, v_clean, E5_BIAS_G2, tmp, pad, z, false);
    vm.add(&y_full[177..256], &v_reg[0..79], z, -1, v_reg[79] as i32);
    vm.cx(y_full[0], v_reg[79]);
    let blk = vm.cap_end();
    vm.play(&blk, rev);
    if rev {vm.scan_public(cl,v_clean,r_full,&rows,sp_v,pad,true,false);}
}

#[allow(clippy::too_many_arguments)]
fn emit_e5_a88(
    vm: &mut Vm, cl:&mut Cl,
    ids_a88: &[u32],
    a_88: &[u16],
    r_full: &[u16],
    sp_v: &[u16],
    pad: &[u16],
    rev: bool,
) {
    assert_eq!(a_88.len(), 88);
    assert!(sp_v.len() >= 19);
    let tmp = &sp_v[0..sp_v.len()-1]; // 18 clean lanes -> ceil(88/18) = 5 chunks!
    let z = sp_v[sp_v.len()-1];
    let max_m = 130usize;

    let rows:Vec<_>=(0..128).map(|i|{
        let lo=max_m+8-i;
        ids_a88[lo..lo+88].to_vec()
    }).collect();
    if !rev {vm.scan_public(cl,a_88,r_full,&rows,sp_v,pad,false,false);}
    vm.cap_begin();
    add_const_u64(vm, a_88, E5_BIAS_A88, tmp, pad, z, false);
    let blk = vm.cap_end();
    vm.play(&blk, rev);
    if rev {vm.scan_public(cl,a_88,r_full,&rows,sp_v,pad,true,false);}
}

// ---------------------------------------------------------------------------
// Top-level clean-room entry point: `emit_e5_scan_dp_626`
// ---------------------------------------------------------------------------

/// Clean-room `Q = 626 Option B` (`e = 18`, `max_q <= 625`, `0` Hmr) `E5ScanDp`.
///
/// Entry (`layout_canonical_626()`):
/// - `r_full = 0..128` (`r_3`), `y_full = 256..512` (`y_10 = r_3 * lam mod p`),
/// - `p_lo = 512..622` (`|v_3|[0..110]`), `sig = 622` (`sig_3`),
/// - `clean = (128..256) U [623, 624, 625]` (`131` clean qubits),
/// - classical inputs: `a = b0..256`, `b = b256..512`.
///
/// Exit:
/// - `r_full / y_full / p_lo / sig` UNCHANGED,
/// - `p_hi[0..18]` output into `128..146`,
/// - ALL other clean `(146..256) U [623, 624, 625] = |0>`,
/// - `Cl[2]` (`25200..51700`) released back to `25200`,
/// - `E5_ERASE_BITS_626 = 11354..=11371` repaid (`Z_c`) & `BitStore0`-cleared, `phase = 0`.
pub fn emit_e5_scan_dp_626(out: &mut dyn FnMut(Row)) {
    emit_e5_scan_dp_626_ex(out, 44, 32, E5_B_IN, E5_TOP_W, 0, 0, 0, 0);
}

/// Exchange-capable `Q = 625` `E5ScanDp` (`max_q <= 624`; supports 131k-certified `y_cl = 41` `+3` clean anc -> `clean_pad = 20`,
/// plus `m_in: 32|64`, `b_in`, `top_w`, `mcx_mbu`, `add_mbu_bit0`/`add_mbu_gidney` on `SCAN_MBU_BIT`).
#[allow(clippy::too_many_arguments)]
pub fn emit_e5_scan_dp_626_ex(
    out: &mut dyn FnMut(Row),
    y_cl: usize,
    m_in: usize,
    b_in: usize,
    top_w: usize,
    mcx_mbu_cap: usize,
    mcx_mbu_slices: usize,
    add_gidney_levels: usize,
    add_mbu_slices: usize,
) {
    emit_e5_scan_dp_ex_inner(
        out, y_cl, m_in, b_in, top_w, mcx_mbu_cap, mcx_mbu_slices, add_gidney_levels, add_mbu_slices, false,
    );
}

/// Exchange-capable `Q = 624` `E5ScanDp` (`max_q <= 623`, `pool = 111`, `y41/v62` -> `sp_v = 21`, `clean_pad = 19`).
#[allow(clippy::too_many_arguments)]
pub fn emit_e5_scan_dp_624_ex(
    out: &mut dyn FnMut(Row),
    y_cl: usize,
    m_in: usize,
    b_in: usize,
    top_w: usize,
    mcx_mbu_cap: usize,
    mcx_mbu_slices: usize,
    add_gidney_levels: usize,
    add_mbu_slices: usize,
) {
    emit_e5_scan_dp_ex_inner(
        out, y_cl, m_in, b_in, top_w, mcx_mbu_cap, mcx_mbu_slices, add_gidney_levels, add_mbu_slices, true,
    );
}

/// Exchange-capable `Q = 624 + (18 - e_big)` `E5ScanDp` (`e_big in 14..=18`, `max_q <= 623 + (18 - e_big)`).
#[allow(clippy::too_many_arguments)]
pub fn emit_e5_scan_dp_ebig_ex(
    out: &mut dyn FnMut(Row),
    e_big: usize,
    y_cl: usize,
    m_in: usize,
    b_in: usize,
    top_w: usize,
    mcx_mbu_cap: usize,
    mcx_mbu_slices: usize,
    add_gidney_levels: usize,
    add_mbu_slices: usize,
) {
    emit_e5_scan_dp_ebig_inner(
        out, y_cl, m_in, b_in, top_w, mcx_mbu_cap, mcx_mbu_slices, add_gidney_levels, add_mbu_slices, true, e_big,
    );
}

#[allow(clippy::too_many_arguments)]
fn emit_e5_scan_dp_ex_inner(
    out: &mut dyn FnMut(Row),
    y_cl: usize,
    m_in: usize,
    b_in: usize,
    top_w: usize,
    mcx_mbu_cap: usize,
    mcx_mbu_slices: usize,
    add_gidney_levels: usize,
    add_mbu_slices: usize,
    pool_624: bool,
) {
    emit_e5_scan_dp_ebig_inner(
        out, y_cl, m_in, b_in, top_w, mcx_mbu_cap, mcx_mbu_slices, add_gidney_levels, add_mbu_slices, pool_624, 18,
    );
}

#[allow(clippy::too_many_arguments)]
fn emit_e5_scan_dp_ebig_inner(
    out: &mut dyn FnMut(Row),
    y_cl: usize,
    m_in: usize,
    b_in: usize,
    top_w: usize,
    mcx_mbu_cap: usize,
    mcx_mbu_slices: usize,
    add_gidney_levels: usize,
    add_mbu_slices: usize,
    pool_624: bool,
    e_big: usize,
) {
    assert!((14..=18).contains(&e_big));
    assert!((41..=44).contains(&y_cl) && (m_in == 32 || m_in == 64) && (38..=44).contains(&b_in) && (30..=36).contains(&top_w));
    let mut vm = Vm::new(out, 0);
    let p_lo_len = 128 - e_big;
    let extra_p = 18 - e_big;
    let r_full: Vec<u16> = (0..128).collect();
    let y_full: Vec<u16> = (256..512).collect();
    let p_lo: Vec<u16> = (512..622).chain(624u16..624u16 + extra_p as u16).collect();
    assert_eq!(p_lo.len(), p_lo_len);
    let sig: u16 = 622;

    let y_top_n = e_big - 5;
    let ctr_lo: Vec<u16> = (128..133).collect();
    let ctr_hi: Vec<u16> = (133..128 + e_big as u16).collect();
    let y_pool_n = y_cl - y_top_n;
    let y_pool_start = 128u16 + e_big as u16;
    let y_pool_end = y_pool_start + y_pool_n as u16;
    let v_end = y_pool_end + 62u16;
    let mut y_clean: Vec<u16> = Vec::with_capacity(y_cl);
    y_clean.extend(y_pool_start..y_pool_end);
    y_clean.extend_from_slice(&ctr_hi);
    let v_clean: Vec<u16> = (y_pool_end..v_end).collect();
    let mut sp_v: Vec<u16> = (v_end..256u16).collect();
    if pool_624 || e_big < 18 {
        sp_v.push(623);
    } else {
        sp_v.extend_from_slice(&[623, 624]);
    }
    assert!(sp_v.len() >= 19, "sp_v={} < 19", sp_v.len());
    let mut sp_y: Vec<u16> = Vec::with_capacity(v_clean.len() + sp_v.len());
    sp_y.extend_from_slice(&v_clean);
    sp_y.extend_from_slice(&sp_v);
    assert!(sp_y.len() >= 81);

    let y_dirty = 80 - y_cl;
    let y_d_end = 256u16 + y_dirty as u16;
    let v_d_end = y_d_end + 18u16;
    let y_reg: Vec<u16> = (256u16..y_d_end).chain(y_clean.iter().copied()).collect();
    let v_reg: Vec<u16> = (y_d_end..v_d_end).chain(v_clean.iter().copied()).collect();
    let pad: Vec<u16> = (v_d_end..424u16).collect();
    let a_88 = &y_full[168..256];
    let a_80 = &y_full[176..256];
    assert_eq!(y_reg.len(), 80);
    assert_eq!(v_reg.len(), 80);
    assert_eq!(a_80.len(), 80);
    assert!(pad.len() >= 88);

    // Build-time tables:
    let (m85_mod_p, rns_tables) = e5_rns_tables(y_cl);
    let v1_w62 = e5_v1_weights_for(p_lo_len);

    // Classical precomputation in Cl[2] (25200..51700):
    let mut cl = Cl::new(25200, 51700);
    let a_cl: Vec<u16> = (0..256).collect();
    let b_cl: Vec<u16> = (256..512).collect();
    let m0 = cl.next;
    let c1 = cl.mul_small(&mut |g| vm.rec(g), &a_cl, &Big::from_u64(3));
    let c1 = cl.keep(&mut |g| vm.rec(g), m0, &c1);
    let m1 = cl.next;
    let c2 = cl.mul_small(&mut |g| vm.rec(g), &b_cl, &Big::from_u64(2));
    let c2 = cl.keep(&mut |g| vm.rec(g), m1, &c2);
    let m2 = cl.next;
    let c3 = cl.mulp(&mut |g| vm.rec(g), &c1, &a_cl);
    let c3 = cl.keep(&mut |g| vm.rec(g), m2, &c3);
    let m3 = cl.next;
    let inv_2b = cl.inverse(&mut |g| vm.rec(g), &c2);
    let inv_2b = cl.keep(&mut |g| vm.rec(g), m3, &inv_2b);
    let m4 = cl.next;
    let inv_4b = cl.mul_constp(&mut |g| vm.rec(g), &inv_2b, &pow2_neg_mod_p(1));
    let inv_4b = cl.keep(&mut |g| vm.rec(g), m4, &inv_4b);
    let m5 = cl.next;
    let c_r = cl.mulp(&mut |g| vm.rec(g), &c3, &inv_2b);
    let neg_c_r = cl.negp(&mut |g| vm.rec(g), &c_r);
    let neg_c_r = cl.keep(&mut |g| vm.rec(g), m5, &neg_c_r);
    let m6 = cl.next;
    let neg_c_r2 = cl.mul_constp(&mut |g| vm.rec(g), &neg_c_r, &pow2_neg_mod_p(1));
    let neg_c_r2 = cl.keep(&mut |g| vm.rec(g), m6, &neg_c_r2);
    let m7 = cl.next;
    let inv2_l = pow2_neg_mod_p(p_lo_len);
    let neg_c_v2 = cl.mul_constp(&mut |g| vm.rec(g), &neg_c_r, &inv2_l);
    let neg_c_v2 = cl.keep(&mut |g| vm.rec(g), m7, &neg_c_v2);
    let m8 = cl.next;
    let c_v3 = cl.mul_constp(&mut |g| vm.rec(g), &inv_4b, &inv2_l);
    let c_v3 = cl.keep(&mut |g| vm.rec(g), m8, &c_v3);
    let m9 = cl.next;
    let c_v4 = cl.mulp(&mut |g| vm.rec(g), &c1, &c_v3);
    let neg_c_v4 = cl.negp(&mut |g| vm.rec(g), &c_v4);
    let neg_c_v4 = cl.keep(&mut |g| vm.rec(g), m9, &neg_c_v4);
    let m10 = cl.next;
    let k_rns = cl.mul_constp(&mut |g| vm.rec(g), &inv_4b, &pow2_neg_mod_p(2 * p_lo_len));
    let r_rns = cl.mul_constp(&mut |g| vm.rec(g), &k_rns, &m85_mod_p);
    let r_rns = cl.keep(&mut |g| vm.rec(g), m10, &r_rns);

    let mut cl_res: Vec<(Vec<u16>, Vec<u16>, Vec<u16>, Vec<u16>)> = Vec::with_capacity(rns_tables.len());
    for &(l, k_bits, d_l, _) in &rns_tables {
        let l64 = l as u64;
        let m = cl.next;
        let rc1 = cl.residue(&mut |g| vm.rec(g), &c1, l64, k_bits);
        let rc1 = cl.keep(&mut |g| vm.rec(g), m, &rc1);
        let m = cl.next;
        let rc2 = cl.residue(&mut |g| vm.rec(g), &c2, l64, k_bits);
        let rc2 = cl.keep(&mut |g| vm.rec(g), m, &rc2);
        let m = cl.next;
        let rc3 = cl.residue(&mut |g| vm.rec(g), &c3, l64, k_bits);
        let rc3 = cl.keep(&mut |g| vm.rec(g), m, &rc3);
        let m = cl.next;
        let rr = cl.residue(&mut |g| vm.rec(g), &r_rns, l64, k_bits);
        let rcl = cl.mul_const_small(&mut |g| vm.rec(g), &rr, d_l, l64, k_bits);
        let rcl = cl.keep(&mut |g| vm.rec(g), m, &rcl);
        cl_res.push((rc1, rc2, rc3, rcl));
    }

    let mut cache_exp = |c_val: &[u16], len: usize| -> Vec<u32> {
        let m = cl.next;
        let exp = cl.expansion(&mut |g| vm.rec(g), c_val, len);
        let exp_k = cl.keep(&mut |g| vm.rec(g), m, &exp);
        exp_k.iter().map(|&b| b as u32 + 2).collect()
    };
    let ids_v2 = cache_exp(&neg_c_v2, (135 + p_lo_len) + 62 + 8);
    let ids_v3 = cache_exp(&c_v3, 519 + 62 + 8);
    let ids_v4 = cache_exp(&neg_c_v4, 263 + 62 + 8);
    let ids_g2 = cache_exp(&neg_c_r2, 130 + 62 + 8);
    let ids_a88 = cache_exp(&neg_c_r, 130 + 88 + 8);

    // 1. Constant term `Y_0` via 85-prime pure-NCT RNS (`mul_c mod l`) into `y_clean`:
    emit_e5_rns_y(
        &mut vm, &mut cl, &rns_tables, &cl_res,
        &y_clean, &sp_y, &r_full, &y_full, &p_lo, sig, false,
    );

    // 2. Linear velocity `g_1` via ZERO-RNS pure diag-popcount into `v_clean` (`62` bits):
    let forward=[&sp_v[..],&ctr_lo[..]].concat();
    emit_e5_v62(
        &mut vm, &mut cl, &v1_w62, &ids_v2, &ids_v3, &ids_v4,
        &v_clean, &r_full, &y_full, &p_lo, sig, &forward, &pad, false,
    );

    // 3. Add `g_2` into `v_reg`:
    emit_e5_g2(
        &mut vm, &mut cl, &ids_g2, &v_reg, &v_clean, &r_full, &y_full, &forward, &pad, false,
    );

    // 4. Compute second difference `A_88` in-place on `y_full[168..256]`:
    emit_e5_a88(&mut vm, &mut cl, &ids_a88, a_88, &r_full, &forward, &pad, false);

    // 5. Window & dirty-tail centering:
    let hw_exp = 79 - top_w;
    let yc_exp = y_dirty - 1;
    let y_diff = hw_exp - yc_exp;
    assert!(y_diff + 2 <= sp_v.len());
    vm.cap_begin();
    {
        let tmp = &sp_v[0..y_diff + 1];
        let zk = sp_v[y_diff + 1];
        vm.x(tmp[0]);
        vm.x(tmp[y_diff]);
        sub_shifted(&mut vm, &y_reg, tmp, yc_exp, &pad, zk);
        vm.x(tmp[0]);
        vm.x(tmp[y_diff]);
        vm.x(tmp[0]);
        sub_shifted(&mut vm, &v_reg, &tmp[..1], 17, &pad, zk);
        vm.x(tmp[0]);
    }
    let center_blk = vm.cap_end();
    vm.play(&center_blk, false);

    // 6. Blocked centered `80`-bit quadratic sweep (`(2^e_big / m_in)` blocks x `m_in` steps):
    let z = sp_v[0];
    let hit = sp_v[1];
    let clean_pad = &sp_v[2..];
    let sh_in = 80 - b_in;
    let y_hi = &y_reg[sh_in..80];
    let v_hi = &v_reg[sh_in..80];
    let a_hi = &a_80[sh_in..80];
    let v_lo = &v_reg[0..sh_in];
    let a_lo = &a_80[0..sh_in];
    let top = &y_reg[80 - top_w..80];
    let y_top = &y_clean[y_pool_n..y_cl];

    let sb = super::cuts_scans::SCAN_MBU_BIT;
    let mbu_n = mcx_mbu_cap.min(clean_pad.len());
    let hmr_anc = &clean_pad[..mbu_n];
    let ccx_anc = &clean_pad[mbu_n..];
    let mut add_anc: Vec<u16> = Vec::with_capacity(1 + clean_pad.len());
    add_anc.push(z);
    add_anc.extend_from_slice(clean_pad);
    let add_lvl = add_gidney_levels.min(add_anc.len());

    let n_blocks = (1usize << e_big) / m_in;
    let (sh_m, sh_hm, sh_yoff) = if m_in == 32 { (5, 4, 6) } else { (6, 5, 8) };

    add_shifted_clean_pad(&mut vm, &v_reg, a_lo, sh_hm, clean_pad, &pad, z);
    sub_shifted_clean_pad(&mut vm, &y_reg, a_lo, sh_yoff, clean_pad, &pad, z);

    for g in 0usize..n_blocks {
        let (h_anc, c_anc) = if g < mcx_mbu_slices && mbu_n > 0 {
            (hmr_anc, ccx_anc)
        } else {
            (&[][..], clean_pad)
        };
        let use_add = g < add_mbu_slices && add_lvl > 0;
        let joint = m_in == 32 && !use_add && add_lvl==0 && h_anc.is_empty()
            && c_anc.len()==19 && y_hi.len()==42 && y_hi.len()>=top.len()+3;
        let stable=joint && (mbu_n==0 || mcx_mbu_slices==0) && add_lvl==0;
        if stable && g==0 {vm.stable_start(v_lo,a_lo,clean_pad[0],false);}
        for j in 0usize..m_in {
            let k = g * m_in + j;
            let quad = !use_add && add_lvl < 2 && h_anc.is_empty()
                && c_anc.len() >= 15 && y_hi.len() > top.len() && m_in % 4 == 0;
            let pair = quad && c_anc.len() >= 19 && y_hi.len() >= top.len() + 2 && m_in % 8 == 0;
            let roll = pair && y_hi.len() >= top.len() + 3;
            let used = if joint && j>0 && j+1<m_in { c_anc.len() } else if roll { 11 } else if pair { 10 } else { 2 };
            let mcx_pad = if quad && j != 0 { &c_anc[..c_anc.len() - used] } else { c_anc };
            let mcx_pad=if stable && !mcx_pad.is_empty(){&mcx_pad[1..]}else{mcx_pad};
            let count = (k & 31) == 31;
            if count && h_anc.is_empty() && mcx_pad.len() >= 7 && top.len() > y_top_n {
                vm.hit_dec(top, y_top_n, hit, z, mcx_pad, sb);
            } else {
                vm.mcx_clean_hybrid(top, hit, z, h_anc, mcx_pad, sb);
                if count {
                    if pair && mcx_pad.len() < y_top_n - 2 {
                        vm.quad_dec2(hit, y_top, mcx_pad, z);
                    } else {
                        vm.cdec_clean(hit, y_top, &clean_pad[..y_top_n - 1]);
                    }
                }
            }
            vm.ctr_xor_step(hit, &ctr_lo, k);
            if roll {
                vm.rolling_v3(y_hi, v_hi, a_hi, if stable{&c_anc[1..]}else{c_anc}, j, m_in, joint, z);
            } else if pair {
                vm.quad_step2(y_hi, v_hi, a_hi, c_anc, j, m_in);
            } else if quad {
                vm.quad_step(y_hi, v_hi, a_hi, c_anc, j, m_in);
            } else if use_add {
                if add_lvl == 1 {
                    vm.add_mbu_bit0(v_hi, y_hi, z, sb);
                    vm.add_mbu_bit0(a_hi, v_hi, z, sb);
                } else {
                    vm.add_mbu_gidney(v_hi, y_hi, &add_anc[..add_lvl], sb);
                    vm.add_mbu_gidney(a_hi, v_hi, &add_anc[..add_lvl], sb);
                }
            } else if add_lvl >= 2 {
                vm.add_mbu_bit0(v_hi, y_hi, z, sb);
                vm.add_mbu_bit0(a_hi, v_hi, z, sb);
            } else {
                vm.cuccaro_zero_slice_add(v_hi, y_hi, z, 1, 1);
                vm.cuccaro_zero_slice_add(a_hi, v_hi, z, 1, 1);
            }
        }
        if stable {
            vm.stable_more(&y_reg,&v_reg,a_lo,a_hi,sh_m,3,clean_pad,z);
        }else if joint {
            vm.scan_joint_end(&y_reg,&v_reg,a_lo,a_hi,sh_m,3,clean_pad,z);
        } else {
            vm.reload_y_pair(&y_reg, v_lo, a_lo, sh_m, clean_pad, &pad, z);
            add_shifted_clean_pad(&mut vm, &v_reg, a_lo, sh_m, clean_pad, &pad, z);
        }
        if stable && g+1==n_blocks {vm.stable_start(v_lo,a_lo,clean_pad[0],true);}
    }
    vm.ctr_xor_finish(&ctr_lo);

    sub_shifted_clean_pad(&mut vm, &v_reg, a_lo, sh_hm, clean_pad, &pad, z);
    add_shifted_clean_pad(&mut vm, &y_reg, a_lo, sh_yoff, clean_pad, &pad, z);

    // 7. Exact 4-step mod-2^80 unwind over `N = 2^e_big` steps + restore `hit = 0`:
    vm.x(hit);
    vm.sub(&a_80[..80 - e_big], &v_reg[e_big..80], z, -1, -1);
    vm.sub(&v_reg[..80 - e_big], &y_reg[e_big..80], z, -1, -1);
    vm.sub(&a_80[..80 - (2 * e_big - 1)], &y_reg[2 * e_big - 1..80], z, -1, -1);
    vm.add(&a_80[..80 - (e_big - 1)], &y_reg[e_big - 1..80], z, -1, -1);

    // 8. Reverse centering, `A_88`, `g_2`, `V`, and `85p Y`:
    vm.play(&center_blk, true);
    emit_e5_a88(&mut vm, &mut cl, &ids_a88, a_88, &r_full, &sp_v, &pad, true);
    emit_e5_g2(
        &mut vm, &mut cl, &ids_g2, &v_reg, &v_clean, &r_full, &y_full, &sp_v, &pad, true,
    );
    emit_e5_v62(
        &mut vm, &mut cl, &v1_w62, &ids_v2, &ids_v3, &ids_v4,
        &v_clean, &r_full, &y_full, &p_lo, sig, &sp_v, &pad, true,
    );
    emit_e5_rns_y(
        &mut vm, &mut cl, &rns_tables, &cl_res,
        &y_clean, &sp_y, &r_full, &y_full, &p_lo, sig, true,
    );

    // 9. Release ALL `Cl[2]` classical bits back to `25200` and repay + clear `E5_ERASE_BITS_626[18-e_big..18]`!
    cl.release(&mut |g| vm.rec(g), 25200);
    if (mbu_n > 0 && mcx_mbu_slices > 0) || add_lvl >= 2 || (add_lvl == 1 && add_mbu_slices > 0) {
        vm.rec([4, sb, NONE, NONE]);
    }
    for (j, &b) in E5_ERASE_BITS_626[18 - e_big..18].iter().enumerate() {
        vm.rec([7, 128 + j as u16, b, NONE]);
        vm.rec([4, b, NONE, NONE]);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::point_add::{cuts, post_pass, row_to_op};
    use crate::sim::{SimExecState, Simulator};
    use crate::weierstrass_elliptic_curve::WeierstrassEllipticCurve;
    use alloy_primitives::U256;
    use sha3::{
        digest::{ExtendableOutput, Update, XofReader},
        Shake256,
    };

    fn secp256k1_p() -> U256 {
        U256::from_str_radix(
            "FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F",
            16,
        )
        .unwrap()
    }

    fn mod_sub(a: U256, b: U256, p: U256) -> U256 {
        if a >= b { a - b } else { p - (b - a) }
    }

    fn mod_inv(a: U256, p: U256) -> U256 {
        let mut r = U256::from(1);
        let mut base = a % p;
        let mut e = p - U256::from(2);
        while !e.is_zero() {
            if e.bit(0) {
                r = r.mul_mod(base, p);
            }
            base = base.mul_mod(base, p);
            e >>= 1;
        }
        r
    }

    fn half_gcd_128(x: U256, p: U256) -> (U256, U256, bool) {
        let lim = U256::from(1u64) << 128;
        let (mut r0, mut r1) = (p, x % p);
        let (mut t0, mut t0n) = (U256::ZERO, false);
        let (mut t1, mut t1n) = (U256::from(1u64), false);
        while r1 >= lim {
            let (q, r2) = r0.div_rem(r1);
            let qt = q * t1;
            let (nt, ntn) = if t0n != t1n {
                (t0 + qt, t0n)
            } else if t0 >= qt {
                (t0 - qt, t0n)
            } else {
                (qt - t0, !t1n)
            };
            r0 = r1;
            r1 = r2;
            t0 = t1;
            t0n = t1n;
            t1 = nt;
            t1n = ntn;
        }
        (r1, t1, t1n)
    }

    fn xof_seeded(tag: &[u8]) -> sha3::Shake256Reader {
        let mut h = Shake256::default();
        h.update(tag);
        h.finalize_xof()
    }

    fn sim_rows<R: XofReader>(s: &mut Simulator<'_, R>, st: &mut SimExecState, rows: &[Row]) {
        let mut buf = Vec::with_capacity(65_536);
        for chunk in rows.chunks(65_536) {
            buf.clear();
            for &r in chunk {
                buf.push(row_to_op(r));
            }
            s.apply_chunk(st, buf.iter());
        }
    }

    fn pack_u256(vals: &[U256; 64], lanes: &[u16], dst: &mut [u64]) {
        for (bi, &q) in lanes.iter().enumerate() {
            let mut w = 0u64;
            for s in 0..64 {
                if vals[s].bit(bi) {
                    w |= 1u64 << s;
                }
            }
            dst[q as usize] = w;
        }
    }

    fn unpack_u256(lanes: &[u16], src: &[u64]) -> [U256; 64] {
        let mut out = [U256::ZERO; 64];
        for s in 0..64 {
            let mut v = U256::ZERO;
            for (bi, &q) in lanes.iter().enumerate() {
                if (src[q as usize] >> s) & 1 != 0 {
                    v.set_bit(bi, true);
                }
            }
            out[s] = v;
        }
        out
    }

    fn stats_and_check(tag: &str, rows: &[Row]) -> (usize, usize, usize, u16, u16) {
        let (mut ccx, mut hmr, mut mq, mut mb) = (0usize, 0usize, 0u16, 0u16);
        for &r in rows {
            if r[0] == 13 {
                ccx += 1;
            } else if r[0] == 12 {
                hmr += 1;
            }
            if let Some(q) = cuts::row_max_qubit(r) {
                assert!(q < 628, "{tag}: q={q} >= 628");
                if q > mq {
                    mq = q;
                }
            }
            if let Some(b) = post_pass::row_max_bit(r) {
                assert_ne!(b, 65_532, "{tag}: touched reserved bit 65532!");
                assert_ne!(b, 62_550, "{tag}: touched WS bit 62550!");
                assert!(b <= 65_534, "{tag}: bit={b} > 65534");
                if b > mb {
                    mb = b;
                }
            }
            match r[0] {
                3 | 4 | 5 => {
                    for b in [r[1], r[2]] {
                        assert_ne!(b, 65_532, "{tag}: classical touch 65532");
                        assert_ne!(b, 62_550, "{tag}: classical touch 62550");
                    }
                }
                6 | 7 | 12 => {
                    assert_ne!(r[2], 65_532, "{tag}: ctrl touch 65532");
                    assert_ne!(r[2], 62_550, "{tag}: ctrl touch 62550");
                }
                8 | 9 => {
                    assert_ne!(r[3], 65_532, "{tag}: ctrl touch 65532");
                    assert_ne!(r[3], 62_550, "{tag}: ctrl touch 62550");
                }
                _ => {}
            }
        }
        assert_eq!(hmr, 0, "{tag}: expected 0 Hmr, got {hmr}");
        (rows.len(), ccx, hmr, mq, mb)
    }

    fn post626_pp_tail(rows: &[Row]) -> Vec<Row> {
        post_pass::set_pp_ops_clean(true);
        let mut out = Vec::new();
        let mut tail_sink = post_pass::TailSchnSwpSink::new_default(|sl: &[Row]| {
            out.extend_from_slice(sl);
        });
        let mut cur = Vec::with_capacity(16_000_000);
        let mut depth = 0i32;
        for &r in rows {
            if r[0] == 15 {
                depth += 1;
            } else if r[0] == 16 {
                depth -= 1;
            }
            cur.push(r);
            if cur.len() >= 16_000_000 && depth == 0 {
                let c = post_pass::run_chunk_width(std::mem::take(&mut cur), post_pass::RECIPE, 626);
                tail_sink.push_slice(&c);
            }
        }
        if !cur.is_empty() {
            let c = post_pass::run_chunk_width(cur, post_pass::RECIPE, 626);
            tail_sink.push_slice(&c);
        }
        let _ = tail_sink.finish();
        post_pass::set_pp_ops_clean(false);
        out
    }

    fn post626_stock(rows: &[Row]) -> Vec<Row> {
        let mut out = Vec::new();
        let mut cur = Vec::with_capacity(16_000_000);
        let mut depth = 0i32;
        for &r in rows {
            if r[0] == 15 {
                depth += 1;
            } else if r[0] == 16 {
                depth -= 1;
            }
            cur.push(r);
            if cur.len() >= 16_000_000 && depth == 0 {
                let c = post_pass::run_chunk_width(std::mem::take(&mut cur), post_pass::RECIPE, 626);
                out.extend_from_slice(&c);
            }
        }
        if !cur.is_empty() {
            let c = post_pass::run_chunk_width(cur, post_pass::RECIPE, 626);
            out.extend_from_slice(&c);
        }
        out
    }

    #[test]
    #[ignore]
    fn verify_e5_scan_dp_626_full() {
        let p = secp256k1_p();
        let curve = WeierstrassEllipticCurve {
            modulus: p,
            a: U256::ZERO,
            b: U256::from(7),
            gx: U256::from_str_radix(
                "79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798",
                16,
            )
            .unwrap(),
            gy: U256::from_str_radix(
                "483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8",
                16,
            )
            .unwrap(),
            order: U256::from_str_radix(
                "FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141",
                16,
            )
            .unwrap(),
        };

        let mut xof = xof_seeded(b"q626-e5-scan-dp-64-v1");
        let mut xs = [U256::ZERO; 64];
        let mut ys = [U256::ZERO; 64];
        let mut a_s = [U256::ZERO; 64];
        let mut b_s = [U256::ZERO; 64];
        let mut rxs = [U256::ZERO; 64];
        let mut n = 0usize;
        while n < 64 {
            let (mut b1, mut b2) = ([0u8; 32], [0u8; 32]);
            xof.read(&mut b1);
            xof.read(&mut b2);
            let k1 = U256::from_le_bytes(b1) % curve.order;
            let k2 = U256::from_le_bytes(b2) % curve.order;
            if k1.is_zero() || k2.is_zero() {
                continue;
            }
            let p1 = curve.mul(curve.gx, curve.gy, k1);
            let p2 = curve.mul(curve.gx, curve.gy, k2);
            if p1.0 == p2.0 {
                continue;
            }
            let p3 = curve.add(p1.0, p1.1, p2.0, p2.1);
            xs[n] = p1.0;
            ys[n] = p1.1;
            a_s[n] = p2.0;
            b_s[n] = p2.1;
            rxs[n] = p3.0;
            n += 1;
        }

        let mut r3 = [U256::ZERO; 64];
        let mut v3 = [U256::ZERO; 64];
        let mut sig3 = [false; 64];
        let mut y10 = [U256::ZERO; 64];
        for s in 0..64 {
            let u1 = mod_sub(xs[s], a_s[s], p);
            let w = mod_sub(ys[s], b_s[s], p);
            let lam = w.mul_mod(mod_inv(u1, p), p);
            let z_diff = mod_sub(rxs[s], a_s[s], p);
            let (rr3, vv3, ss3) = half_gcd_128(z_diff, p);
            r3[s] = rr3;
            v3[s] = vv3;
            sig3[s] = ss3;
            y10[s] = lam.mul_mod(rr3, p);
        }

        let mut raw_rows = Vec::new();
        emit_e5_scan_dp_626(&mut |r| raw_rows.push(r));
        let (ro, rccx, rhmr, rmq, rmb) = stats_and_check("E5_626_RAW", &raw_rows);
        let post_stock = post626_stock(&raw_rows);
        let (so, sccx, shmr, smq, smb) = stats_and_check("E5_626_POST626_STOCK", &post_stock);
        let post_tail = post626_pp_tail(&raw_rows);
        let (to, tccx, thmr, tmq, tmb) = stats_and_check("E5_626_POST626_TAIL", &post_tail);

        eprintln!(
            "[M] E5ScanDp_626 RAW          : ops={ro:>11} ccx={rccx:>10} hmr={rhmr} mq={rmq} mb={rmb}"
        );
        eprintln!(
            "[M] E5ScanDp_626 POST626_STOCK: ops={so:>11} ccx={sccx:>10} hmr={shmr} mq={smq} mb={smb}"
        );
        eprintln!(
            "[M] E5ScanDp_626 POST626_TAIL : ops={to:>11} ccx={tccx:>10} hmr={thmr} mq={tmq} mb={tmb}"
        );

        let q0_128: Vec<u16> = (0..128).collect();
        let q0_256: Vec<u16> = (0..256).collect();
        let q256_512: Vec<u16> = (256..512).collect();
        let p_lo_lanes: Vec<u16> = (512..622).collect();

        let run_sim = |tag: &str, rows: &[Row]| -> (usize, usize, usize, u64) {
            let mut sxof = xof_seeded(format!("sim-e5-{tag}").as_bytes());
            let mut sim = Simulator::new(626, 65536, &mut sxof);
            pack_u256(&a_s, &q0_256, &mut sim.bits);
            pack_u256(&b_s, &q256_512, &mut sim.bits);
            pack_u256(&r3, &q0_128, &mut sim.qubits);
            pack_u256(&y10, &q256_512, &mut sim.qubits);
            pack_u256(&v3, &p_lo_lanes, &mut sim.qubits);
            let mut sm = 0u64;
            for s in 0..64 {
                if sig3[s] {
                    sm |= 1u64 << s;
                }
            }
            sim.qubits[622] = sm;
            let mut hmr_prep = Vec::new();
            for (j, &b) in E5_ERASE_BITS_626.iter().enumerate() {
                let mut m = 0u64;
                for s in 0..64 {
                    if v3[s].bit(110 + j) {
                        m |= 1u64 << s;
                    }
                }
                sim.qubits[128 + j] = m;
                hmr_prep.push([12, 128 + j as u16, b, NONE]);
            }
            let mut st = SimExecState::new();
            sim_rows(&mut sim, &mut st, &hmr_prep);
            sim_rows(&mut sim, &mut st, rows);

            let mut p_lanes = p_lo_lanes.clone();
            p_lanes.extend(128..146u16);
            let gp = unpack_u256(&p_lanes, &sim.qubits);
            let gr = unpack_u256(&q0_128, &sim.qubits);
            let gy = unpack_u256(&q256_512, &sim.qubits);
            let mut val_err = 0usize;
            for s in 0..64 {
                if gp[s] != v3[s] || gr[s] != r3[s] || gy[s] != y10[s] {
                    val_err += 1;
                }
            }
            if sim.qubits[622] != sm {
                val_err += 1;
            }
            let mut anc_err = 0usize;
            for q in (146..256).chain([623, 624, 625]) {
                if sim.qubits[q] != 0 {
                    anc_err += 1;
                }
            }
            let mut bit_err = 0usize;
            for b in 512..65536 {
                if sim.bits[b] != 0 {
                    bit_err += 1;
                }
            }
            (val_err, anc_err, bit_err, sim.phase)
        };

        for (tag, rows) in [
            ("RAW", raw_rows.as_slice()),
            ("POST626_STOCK", post_stock.as_slice()),
            ("POST626_TAIL", post_tail.as_slice()),
        ] {
            let (ve, ae, be, ph) = run_sim(tag, rows);
            eprintln!("[M] E5ScanDp_626 {tag:<14}: 64/64 val_err={ve} anc_err={ae} bit_err={be} phase={ph:#x}");
            assert_eq!(ve, 0, "{tag}: val_err={ve}");
            assert_eq!(ae, 0, "{tag}: anc_err={ae}");
            assert_eq!(be, 0, "{tag}: bit_err={be}");
            assert_eq!(ph, 0, "{tag}: phase={ph:#x}");
        }

        // Deliberate mutant check: drop 1 erase-bit Z_c repay (must produce non-zero phase leak!)
        // AND perturb 1 bit of output (must produce non-zero val_err!).
        {
            let mut mut1 = raw_rows.clone();
            let pos = mut1
                .iter()
                .rposition(|r| r[0] == 7 && r[2] == E5_ERASE_BITS_626[0])
                .expect("find Z_c repay");
            mut1.remove(pos);
            let (_, _, _, ph_m1) = run_sim("MUTANT_DROP_ZC", &mut1);
            assert_ne!(ph_m1, 0, "Mutant 1 (dropped Z_c) MUST be caught by phase check!");
            eprintln!("[M] MUTANT_1 (drop Z_c repay) CAUGHT: phase={ph_m1:#x} != 0");

            let mut mut2 = raw_rows.clone();
            mut2.push([6, 128, NONE, NONE]); // X on p_hi[0]
            let (ve_m2, _, _, _) = run_sim("MUTANT_FLIP_PHI0", &mut2);
            assert_eq!(ve_m2, 64, "Mutant 2 (flip p_hi[0]) MUST fail 64/64 shots!");
            eprintln!("[M] MUTANT_2 (flip p_hi[0])  CAUGHT: val_err={ve_m2}/64");
        }

        eprintln!("VERIFY_E5_SCAN_DP_626_FULL_PASS");
    }

    /// Certifies 131k-certified `0-lam` `E5` `y41/v62` (`+3` clean ancillas -> `20` mcx / `21` add_lvl!)
    /// across `DIET`, `T1`, and `T3` (`64/64` real EC PASS, `max_q <= 624`, `phase=0`, `0` bit/anc leaks) + POST625 `[M]` pricing!
    #[test]
    #[ignore]
    fn verify_e5_y41_v62_exchange_64shot() {
        let p = secp256k1_p();
        let curve = WeierstrassEllipticCurve {
            modulus: p,
            a: U256::ZERO,
            b: U256::from(7),
            gx: U256::from_str_radix("79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798", 16).unwrap(),
            gy: U256::from_str_radix("483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8", 16).unwrap(),
            order: U256::from_str_radix("FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141", 16).unwrap(),
        };
        let mut xof = xof_seeded(b"q625-e5-y41v62-64-v1");
        let (mut xs, mut ys, mut a_s, mut b_s, mut rxs) = ([U256::ZERO; 64], [U256::ZERO; 64], [U256::ZERO; 64], [U256::ZERO; 64], [U256::ZERO; 64]);
        let mut n = 0usize;
        while n < 64 {
            let (mut b1, mut b2) = ([0u8; 32], [0u8; 32]);
            xof.read(&mut b1); xof.read(&mut b2);
            let k1 = U256::from_le_bytes(b1) % curve.order;
            let k2 = U256::from_le_bytes(b2) % curve.order;
            if k1.is_zero() || k2.is_zero() { continue; }
            let p1 = curve.mul(curve.gx, curve.gy, k1);
            let p2 = curve.mul(curve.gx, curve.gy, k2);
            if p1.0 == p2.0 { continue; }
            let p3 = curve.add(p1.0, p1.1, p2.0, p2.1);
            xs[n] = p1.0; ys[n] = p1.1; a_s[n] = p2.0; b_s[n] = p2.1; rxs[n] = p3.0;
            n += 1;
        }
        let (mut r3, mut v3, mut sig3, mut y10) = ([U256::ZERO; 64], [U256::ZERO; 64], [false; 64], [U256::ZERO; 64]);
        for s in 0..64 {
            let u1 = mod_sub(xs[s], a_s[s], p);
            let w = mod_sub(ys[s], b_s[s], p);
            let lam = w.mul_mod(mod_inv(u1, p), p);
            let z_diff = mod_sub(rxs[s], a_s[s], p);
            let (rr3, vv3, ss3) = half_gcd_128(z_diff, p);
            r3[s] = rr3; v3[s] = vv3; sig3[s] = ss3;
            y10[s] = lam.mul_mod(rr3, p);
        }
        let q0_128: Vec<u16> = (0..128).collect();
        let q0_256: Vec<u16> = (0..256).collect();
        let q256_512: Vec<u16> = (256..512).collect();
        let p_lo_lanes: Vec<u16> = (512..622).collect();

        let post625 = |raw: &[Row]| -> (Vec<Row>, usize, usize, u16, u16) {
            post_pass::set_pp_ops_clean(true);
            let cfg = post_pass::StreamPostConfig {
                max_width: 625, cut_lo: 10_000_000, cut_hi: 12_000_000, threads: 4,
                run_pre_peephole: true, tight_chunk_width: true, ..post_pass::StreamPostConfig::default()
            };
            let mut out = Vec::with_capacity(raw.len());
            let mut sp = post_pass::StreamPostPass::new(cfg, |ch: &[Row]| out.extend_from_slice(ch));
            sp.set_piece_width_cap(625);
            sp.push_slice(raw);
            let rep = sp.finish();
            post_pass::set_pp_ops_clean(false);
            (out, rep.post_ccx, rep.post_hmr, rep.max_q, rep.max_bit)
        };

        for &(tag, y_cl, mcx, msl, alvl, asl, do_sim) in &[
            ("E5_y44v62_BASE", 44usize, 0usize, 0usize, 0usize, 0usize, false),
            ("E5_y41v62_DIET", 41, 0, 0, 0, 0, true),
            ("E5_y41v62_T1_20m_b0", 41, 20, 8192, 1, 8192, true),
            ("E5_y41v62_T3_21g_4096", 41, 20, 8192, 21, 4096, true),
            ("E5_y41v62_T3_21g_8192", 41, 20, 8192, 21, 8192, false),
        ] {
            let mut raw = Vec::new();
            emit_e5_scan_dp_626_ex(&mut |r| raw.push(r), y_cl, 32, 42, 34, mcx, msl, alvl, asl);
            let (post, pccx, phmr, pmq, pmb) = post625(&raw);
            assert!(pmq <= 624, "{tag}: max_q={pmq} > 624");
            assert!(pmb <= 65534, "{tag}: max_bit={pmb} > 65534");
            if do_sim {
                let mut sxof = xof_seeded(format!("sim625-{tag}").as_bytes());
                let mut sim = Simulator::new(625, 65536, &mut sxof);
                pack_u256(&a_s, &q0_256, &mut sim.bits);
                pack_u256(&b_s, &q256_512, &mut sim.bits);
                pack_u256(&r3, &q0_128, &mut sim.qubits);
                pack_u256(&y10, &q256_512, &mut sim.qubits);
                pack_u256(&v3, &p_lo_lanes, &mut sim.qubits);
                let mut sm = 0u64;
                for s in 0..64 { if sig3[s] { sm |= 1u64 << s; } }
                sim.qubits[622] = sm;
                let mut hmr_prep = Vec::new();
                for (j, &b) in E5_ERASE_BITS_626.iter().enumerate() {
                    let mut m = 0u64;
                    for s in 0..64 { if v3[s].bit(110 + j) { m |= 1u64 << s; } }
                    sim.qubits[128 + j] = m;
                    hmr_prep.push([12, 128 + j as u16, b, NONE]);
                }
                let mut st = SimExecState::new();
                sim_rows(&mut sim, &mut st, &hmr_prep);
                sim_rows(&mut sim, &mut st, &post);
                let mut p_lanes = p_lo_lanes.clone();
                p_lanes.extend(128..146u16);
                let gp = unpack_u256(&p_lanes, &sim.qubits);
                let gr = unpack_u256(&q0_128, &sim.qubits);
                let gy = unpack_u256(&q256_512, &sim.qubits);
                for s in 0..64 {
                    assert_eq!(gp[s], v3[s], "{tag}: v3 mismatch shot {s}");
                    assert_eq!(gr[s], r3[s], "{tag}: r3 changed shot {s}");
                    assert_eq!(gy[s], y10[s], "{tag}: y10 changed shot {s}");
                }
                assert_eq!(sim.qubits[622], sm, "{tag}: sig3 changed");
                for q in (146..256).chain([623, 624]) {
                    assert_eq!(sim.qubits[q], 0, "{tag}: clean q{q} dirty");
                }
                assert_eq!(sim.phase, 0, "{tag}: phase leak {:#x}", sim.phase);
                for b in 512..65536 {
                    assert_eq!(sim.bits[b], 0, "{tag}: classical bit {b} leaked");
                }
            }
            eprintln!(
                "[M] {:<24} raw={:>11} post={:>11} ccx={:>10} hmr={:>9} mq={} mb={} sim={}",
                tag, raw.len(), post.len(), pccx, phmr, pmq, pmb, if do_sim { "64/64_PASS" } else { "count_only" }
            );
        }
        eprintln!("VERIFY_E5_Y41_V62_EXCHANGE_64SHOT_PASS");
    }

    #[test]
    fn verify_e5_ebig_unit() {
        let p = secp256k1_p();
        let curve = WeierstrassEllipticCurve {
            modulus: p,
            a: U256::ZERO,
            b: U256::from(7),
            gx: U256::from_str_radix("79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798", 16).unwrap(),
            gy: U256::from_str_radix("483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8", 16).unwrap(),
            order: U256::from_str_radix("FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141", 16).unwrap(),
        };
        let mut xof = xof_seeded(b"q628-e5-unit-64");
        let (mut xs, mut ys, mut a_s, mut b_s, mut rxs) = ([U256::ZERO; 64], [U256::ZERO; 64], [U256::ZERO; 64], [U256::ZERO; 64], [U256::ZERO; 64]);
        let mut n = 0usize;
        while n < 64 {
            let (mut b1, mut b2) = ([0u8; 32], [0u8; 32]);
            xof.read(&mut b1); xof.read(&mut b2);
            let k1 = U256::from_le_bytes(b1) % curve.order;
            let k2 = U256::from_le_bytes(b2) % curve.order;
            if k1.is_zero() || k2.is_zero() { continue; }
            let p1 = curve.mul(curve.gx, curve.gy, k1);
            let p2 = curve.mul(curve.gx, curve.gy, k2);
            if p1.0 == p2.0 { continue; }
            let p3 = curve.add(p1.0, p1.1, p2.0, p2.1);
            xs[n] = p1.0; ys[n] = p1.1; a_s[n] = p2.0; b_s[n] = p2.1; rxs[n] = p3.0;
            n += 1;
        }
        let mut r3 = [U256::ZERO; 64]; let mut v3 = [U256::ZERO; 64]; let mut sig3 = [false; 64]; let mut y10 = [U256::ZERO; 64];
        for s in 0..64 {
            let u1 = mod_sub(xs[s], a_s[s], p);
            let w = mod_sub(ys[s], b_s[s], p);
            let lam = w.mul_mod(mod_inv(u1, p), p);
            let z_diff = mod_sub(rxs[s], a_s[s], p);
            let (rr3, vv3, ss3) = half_gcd_128(z_diff, p);
            r3[s] = rr3; v3[s] = vv3; sig3[s] = ss3;
            y10[s] = lam.mul_mod(rr3, p);
        }
        let q0_128: Vec<u16> = (0..128).collect();
        let q0_256: Vec<u16> = (0..256).collect();
        let q256_512: Vec<u16> = (256..512).collect();
        let mut sm = 0u64;
        for s in 0..64 { if sig3[s] { sm |= 1u64 << s; } }

        for &e_big in &[14usize, 15usize] {
            let q_tot = 624 + (18 - e_big);
            let p_lo_len = 128 - e_big;
            let p_lo: Vec<u16> = (512..622).chain(624u16..624u16 + (18 - e_big) as u16).collect();
            let eb = &E5_ERASE_BITS_626[18 - e_big..18];
            let mut rows = Vec::new();
            emit_e5_scan_dp_ebig_ex(&mut |r| rows.push(r), e_big, 41, 32, 42, 34, 0, 0, 0, 0);
            let (ro, rccx, rhmr, rmq, rmb) = stats_and_check(&format!("E5_e{e_big}"), &rows);
            assert!((rmq as usize) < q_tot, "E5_e{e_big}: max_q={rmq} >= {q_tot}");

            let mut sx = xof_seeded(format!("sim-e5-e{e_big}").as_bytes());
            let mut sim = Simulator::new(q_tot, 65536, &mut sx);
            pack_u256(&a_s, &q0_256, &mut sim.bits);
            pack_u256(&b_s, &q256_512, &mut sim.bits);
            pack_u256(&r3, &q0_128, &mut sim.qubits);
            pack_u256(&y10, &q256_512, &mut sim.qubits);
            pack_u256(&v3, &p_lo, &mut sim.qubits);
            sim.qubits[622] = sm;
            let mut hmr_prep = Vec::new();
            for (j, &b) in eb.iter().enumerate() {
                let mut m = 0u64;
                for s in 0..64 { if v3[s].bit(p_lo_len + j) { m |= 1u64 << s; } }
                sim.qubits[128 + j] = m;
                hmr_prep.push([12, 128 + j as u16, b, NONE]);
            }
            let mut st = SimExecState::new();
            sim_rows(&mut sim, &mut st, &hmr_prep);
            sim_rows(&mut sim, &mut st, &rows);
            let mut p_lanes = p_lo.clone();
            p_lanes.extend(128..128 + e_big as u16);
            let gp = unpack_u256(&p_lanes, &sim.qubits);
            let gr = unpack_u256(&q0_128, &sim.qubits);
            let gy = unpack_u256(&q256_512, &sim.qubits);
            for s in 0..64 {
                assert_eq!(gp[s], v3[s], "E5_e{e_big}: v3 mismatch shot {s}");
                assert_eq!(gr[s], r3[s], "E5_e{e_big}: r3 changed shot {s}");
                assert_eq!(gy[s], y10[s], "E5_e{e_big}: y10 changed shot {s}");
            }
            assert_eq!(sim.qubits[622], sm);
            for q in ((128 + e_big)..256).chain([623]) {
                assert_eq!(sim.qubits[q], 0, "E5_e{e_big}: clean q{q} dirty");
            }
            assert_eq!(sim.phase, 0, "E5_e{e_big}: phase leak {:#x}", sim.phase);
            for b in 512..65536 {
                assert_eq!(sim.bits[b], 0, "E5_e{e_big}: bit {b} leaked");
            }
            if e_big == 14 {
                let mut bad = rows.clone();
                let idx = bad.iter().rposition(|r| r[0] == 7).expect("no Z_c repay");
                bad.remove(idx);
                let mut sxp = xof_seeded(b"sim-e5-poison");
                let mut simp = Simulator::new(q_tot, 65536, &mut sxp);
                pack_u256(&a_s, &q0_256, &mut simp.bits);
                pack_u256(&b_s, &q256_512, &mut simp.bits);
                pack_u256(&r3, &q0_128, &mut simp.qubits);
                pack_u256(&y10, &q256_512, &mut simp.qubits);
                pack_u256(&v3, &p_lo, &mut simp.qubits);
                simp.qubits[622] = sm;
                for (j, _) in eb.iter().enumerate() {
                    let mut m = 0u64;
                    for s in 0..64 { if v3[s].bit(p_lo_len + j) { m |= 1u64 << s; } }
                    simp.qubits[128 + j] = m;
                }
                let mut stp = SimExecState::new();
                sim_rows(&mut simp, &mut stp, &hmr_prep);
                sim_rows(&mut simp, &mut stp, &bad);
                assert_ne!(simp.phase, 0, "E5_e14 phase poison NOT caught!");
            }
            eprintln!("[M] E5_Q{q_tot}_e{e_big}: 64/64 PASS (phase=0, poison_caught) ops={ro:>10} ccx={rccx:>9} hmr={rhmr} mq={rmq} mb={rmb}");
        }
    }
}
