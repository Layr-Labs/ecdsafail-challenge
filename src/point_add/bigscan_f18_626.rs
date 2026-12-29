//! Clean-room `Q = 626` (`e = 18`, `max_q <= 625`, `0` Hmr) Big Scan `F18_626`.
//!
//! Entry (`layout_canonical_626()`):
//! - `r_full = 0..128` (`r_1`, `0 < r_1 < 2^128`)
//! - `y_full = 256..512` (`lam = (y_1 - b) / (x_1 - a) mod p`, `0 <= lam < p`)
//! - `p_lo   = 512..622` (`110` bits: `v_0 = |v_1|[0..110]`, `|v_1| = v_0 + k * 2^110`, `0 <= k < 2^18`)
//! - `sig    = 622` (`sig_1`: `v_1 = (-1)^sig_1 * (v_0 + k * 2^110)`)
//! - `clean  = (128..256) U [623, 624, 625]` (`131` clean `|0>` qubits)
//! - Classical inputs: `a = b0..256`, `b = b256..512` (`b^2 = a^3 + 7 mod p`), `Cl[2] = 25200..51700` free.
//!
//! Exit:
//! - `r_full`, `y_full`, `p_lo`, `sig` UNCHANGED
//! - `p_hi[0..18] = |v_1|[110..128]` output into `128..146`
//! - All other clean lanes `(146..256) U [623, 624, 625] == |0>`
//! - All `Cl[2]` scratch (`25200..51700`) cleared back to `25200`
//! - Repays (`Z_c`) and `BitStore0`-clears `F18_ERASE_BITS_626 = 11138..=11155`, `phase = 0`, `0` Hmr.
//!
//! Algebraic construction:
//! - Curve relation: `v_1^2 (2b * lam - 3a^2) + r_1 (v_1 (lam^2 - 3a) - r_1) = 0 mod p`
//! - Scale `K = (4b * 2^220)^(-1) mod p`:
//!   - Second difference `A = (lam - 3a^2 / (2b)) mod p` computed in-place on `y_full = 256..512`
//!     (`a_80 = y_full[176..256]`, `a_half80 = y_full[177..256] ++ [y_full[0]]`).
//!   - Constant term `Y_0 = K * F(v_0) mod p` via 85-prime RNS (`kind = 2`) into `y_clean`
//!     with classical `expansion_small` + 1-bit rounding.
//!   - Velocity `V_0 = (2^-110 v_0 A) + (1/2) A + (-1)^sig r_1 (lam^2 - 3a) / (4b * 2^110) mod p`:
//!     78-prime tight-pool RNS into `v_clean` + exact diagonal popcount `v_0 * A` into `[guard(12b), v_clean]`.
//!   - 80-bit blocked centered quadratic sweep (`8,192` blocks x `M = 32`, `B_in = 42`, `top_w = 34`, `0` Hmr,
//!     `ctr_lo = 4` + shared `y_top14`) followed by exact 4-step mod-2^80 unwind and full reverse uncomputation.

#![allow(dead_code)]

use super::cl::{p256, Big, Cl};
use super::walkscan_rns::{Cst, Form, Prog, Rns, Rtk, Term};
use super::walkscan_vm::Vm;
use super::{Row, NONE};
use std::collections::VecDeque;

/// Default-on Option B Wave 2 lever for `F18` outer-setup clean-wire recovery:
/// forward `sp_y_fwd = sp_y ++ ctr_lo` loan + `emit_f18_rns_y` `inj_n = 19/18` (`w=3`) + `diag_v` `&sp_v[w_d..]`:
/// `0` = stock, `1` = default-on.
pub static DEV_F18_RNSY_W2: std::sync::atomic::AtomicU8 = std::sync::atomic::AtomicU8::new(0);

/// Classical erasure/repay bit IDs for `F18_626` (`|v_1|[110..128]` on lanes `128..146`).
pub const F18_ERASE_BITS_626: [u16; 18] = [
    11138, 11139, 11140, 11141, 11142, 11143, 11144, 11145, 11146,
    11147, 11148, 11149, 11150, 11151, 11152, 11153, 11154, 11155,
];

/// Disjoint 19-bit `Q = 623` Route 3 (`e_big = 19`) erasure/repay classical bit slice (`64033` = bit `109`).
pub const F18_ERASE_BITS_623: [u16; 19] = [
    64033,
    11138, 11139, 11140, 11141, 11142, 11143, 11144, 11145, 11146,
    11147, 11148, 11149, 11150, 11151, 11152, 11153, 11154, 11155,
];

/// Default sweep & accumulator configuration (verified over 262,144 real secp256k1 adds:
/// `F18_Q625_v58g13_M32_B42_t34`: `sp_v=26`, `g_cap=13`, `-7.45M` raw / `-6.36M` POST_TAIL at `-0.034` d_lam vs `v59`).
pub const F18_Y_CL: usize = 42;
pub const F18_V_CL: usize = 58;
pub const F18_G_DIAG: usize = 13;
pub const F18_M_IN: usize = 32;
pub const F18_B_IN: usize = 42;
pub const F18_TOP_W: usize = 34;
pub const F18_CTR_LO: usize = 4;

// ---------------------------------------------------------------------------
// Build-time arithmetic mod p & RNS metadata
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

fn round_div_p_u128(val: &Big, br: usize) -> u128 {
    let p = p256();
    let mut rem = val.clone();
    let mut q = 0u128;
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
    q & ((1u128 << br) - 1)
}

/// Build-time metadata for `count` largest odd primes `<= 1021`:
/// returns `((P * 2^{-neg_exp}) mod p, Vec<(l, k_bits, g_l)>)`,
/// where `g_l = -(p * P / l)^(-1) mod l`.
fn rns_prime_meta(count: usize, neg_exp: usize) -> (Big, Vec<(u32, usize, u64)>) {
    let ps: Vec<u32> = (3..=1021u32)
        .rev()
        .filter(|&x| (2..x).all(|d| x % d != 0))
        .take(count)
        .collect();
    let p = p256();
    let mut prod = Big::from_u64(1);
    for &q in &ps {
        prod = mod_mul_u64_big(&prod, q as u64, &p);
    }
    for _ in 0..neg_exp {
        prod = mod_halve_big(&prod, &p);
    }
    let meta = ps
        .iter()
        .map(|&l| {
            let k_bits = (u32::BITS - l.leading_zeros()) as usize;
            let m = l as u64;
            let p_mod_l = (0..p.bitlen())
                .rev()
                .fold(0u64, |s, j| (s * 2 + p.bit(j) as u64) % m);
            let den = ps
                .iter()
                .filter(|&&x| x != l)
                .fold(p_mod_l, |s, &x| (s * (x as u64 % m)) % m);
            let g_l = (0..m).find(|&a| (a * den + 1) % m == 0).unwrap();
            (l, k_bits, g_l)
        })
        .collect();
    (prod, meta)
}

// ---------------------------------------------------------------------------
// Clean-room pure-NCT adder & injection primitives (0 Hmr)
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
    if p == 1 {
        vm.cx(pad[0], dst[sh + src.len()]);
    } else {
        vm.sub_z0(&pad[..p], &dst[sh + src.len()..], z);
    }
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
    if p == 1 {
        vm.cx(pad[0], dst[sh + src.len()]);
    } else {
        vm.add_z0(&pad[..p], &dst[sh + src.len()..], z);
    }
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
        vm.cuccaro_zero_slice_add(&a, &dst[sh..], z, src.len(), src.len()+kc);
    } else {
        vm.add(&a, &dst[sh..], z, -1, -1);
    }
    if pd == 1 {
        vm.cx(pad[0], dst[sh + src.len() + kc]);
    } else if pd > 1 {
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
        vm.cuccaro_zero_slice_sub(&a, &dst[sh..], z, src.len(), src.len()+kc);
    } else {
        vm.sub_z0(&a, &dst[sh..], z);
    }
    if pd == 1 {
        vm.cx(pad[0], dst[sh + src.len() + kc]);
    } else if pd > 1 {
        vm.add_z0(&pad[..pd], &dst[sh + src.len() + kc..], z);
    }
}

/// 2-way split controlled runtime-classical addition: `acc += q * ids mod 2^|acc|`.
/// Requires `t.len() >= (acc.len() + 1) / 2 + 2` clean `|0>` qubits disjoint from `acc` and `q`.
fn inject_krt_split(vm: &mut Vm, acc: &[u16], q: u16, ids: &[u32], t: &[u16]) {
    // Keep both quotients beyond the thirteen injection slots.
    if t.len() >= 83 {
        vm.scan_weight(acc, ids, q as i32, &t[..12], &[], t[12]);
        return;
    }
    let n1 = acc.len() / 2;
    let n2 = acc.len() - n1;
    let (a, b) = acc.split_at(n1);
    let tmp1 = &t[..n1];
    let tmp2 = &t[..n2];
    let z = t[n2];
    let f = t[n2 + 1];
    let qi = q as i32;
    vm.krt(tmp1, &ids[..n1], qi);
    vm.carry(tmp1, a, z, f, -1);
    vm.krt(tmp1, &ids[..n1], qi);
    vm.krt(tmp2, &ids[n1..], qi);
    vm.add(tmp2, b, f, -1, -1);
    vm.krt(tmp2, &ids[n1..], qi);
    vm.krt(tmp1, &ids[..n1], qi);
    // Clear the saved carry as part of the low addition.
    vm.add(tmp1, a, z, -1, f as i32);
    vm.krt(tmp1, &ids[..n1], qi);
}

/// Chunked controlled runtime-classical addition: `if ctl: acc += ids mod 2^|acc|`.
fn add_krt_ctl_chunked(
    vm: &mut Vm,
    acc: &[u16],
    ids: &[u32],
    ctl: i32,
    tmp: &[u16],
    pad: &[u16],
    z: u16,
    is_sub: bool,
) {
    if ctl >= 0 && !is_sub && ids.len() == acc.len() {
        vm.scan_weight(acc, ids, ctl, tmp, pad, z);
        return;
    }
    let cw = tmp.len();
    let mut sh = 0usize;
    let lim = acc.len().min(ids.len());
    while sh < lim {
        let n = (lim - sh).min(cw);
        vm.krt(&tmp[..n], &ids[sh..sh + n], ctl);
        if is_sub {
            sub_shifted(vm, acc, &tmp[..n], sh, pad, z);
        } else {
            add_shifted(vm, acc, &tmp[..n], sh, pad, z);
        }
        vm.krt(&tmp[..n], &ids[sh..sh + n], ctl);
        sh += cw;
    }
}

/// Chunked controlled build-time u128 constant addition: `if q: acc += val mod 2^|acc|`.
fn inject_chunked_u128(
    vm: &mut Vm,
    acc: &[u16],
    q: u16,
    val: u128,
    tmp: &[u16],
    pad: &[u16],
    z: u16,
) {
    let bits: Vec<u32> = (0..acc.len()).map(|i| if (val >> i) & 1 == 0 { 1 } else { 0 }).collect();
    vm.scan_weight(acc, &bits, q as i32, tmp, pad, z);
}

/// Cached per-prime classical residues & binary expansions in `Cl[2]` (computed ONCE, reused fwd+rev!).
/// `primes_v` is the exact 78-prime prefix of `primes_y` (85 primes), so `r1 = 3a mod l` is shared 4x -> 1x!
struct PrimeCache {
    r1: Vec<u16>,
    r2: Vec<u16>,
    r3: Vec<u16>,
    exp_y: Vec<u16>,
    exp_v: Vec<u16>,
}

/// Build `k_bits` exact rounded `br`-bit KRT slices from cached `exp` (`len = br + k_bits`) in `Cl`:
/// `w_j = round(2^br * ((2^j * c_l) mod l) / l) mod 2^br` for `j = 0..k_bits`.
fn slices_from_exp(
    vm: &mut Vm,
    cl: &mut Cl,
    exp: &[u16],
    k_bits: usize,
    br: usize,
) -> Vec<Vec<u32>> {
    assert_eq!(exp.len(), br + k_bits);
    let mut out = Vec::with_capacity(k_bits);
    for j in 0..k_bits {
        let sh = k_bits - j;
        let rnd = exp[sh - 1];
        let wj = cl.vec(br);
        for i in 0..br {
            cl.xor_pub(&mut |g| vm.rec(g), wj[i], exp[sh + i]);
        }
        cl.add(&mut |g| vm.rec(g), &wj, &[], rnd, NONE);
        out.push(wj.iter().map(|&b| b as u32 + 2).collect());
    }
    out
}

/// Build `k_bits` exact rounded `br`-bit KRT slices directly from `r_val` (used by unit tests).
fn build_rounded_rns_slices(
    vm: &mut Vm,
    cl: &mut Cl,
    r_val: &[u16],
    l: u32,
    k_bits: usize,
    g_l: u64,
    br: usize,
) -> Vec<Vec<u32>> {
    let u_l = cl.residue(&mut |g| vm.rec(g), r_val, l as u64, k_bits);
    let c_l = cl.mul_const_small(&mut |g| vm.rec(g), &u_l, g_l, l as u64, k_bits);
    let exp = cl.expansion_small(&mut |g| vm.rec(g), &c_l, l as u64, k_bits, br + k_bits);
    slices_from_exp(vm, cl, &exp, k_bits, br)
}

// ---------------------------------------------------------------------------
// 1. In-place `y_full <- (y_full + c_ids) mod p` (256-bit modular constant add)
// ---------------------------------------------------------------------------

fn emit_add_const_mod_p_256(
    vm: &mut Vm,
    y_full: &[u16],
    c_ids: &[u32],
    sp_a: &[u16],
    pad_256: &[u16],
) {
    assert_eq!(y_full.len(), 256);
    assert_eq!(c_ids.len(), 256);
    assert!(sp_a.len() >= 20);
    assert!(pad_256.len() >= 241);

    let z = sp_a[0];
    let ext = sp_a[1];
    let flg = sp_a[2];
    let cbit = sp_a[3];
    let tmp16 = &sp_a[4..20];

    let mut b257 = Vec::with_capacity(257);
    b257.extend_from_slice(y_full);
    b257.push(ext);

    vm.cap_begin();
    for off in (0..256usize).step_by(16) {
        vm.krt(tmp16, &c_ids[off..off + 16], -1);
        add_shifted(vm, &b257, tmp16, off, pad_256, z);
        vm.krt(tmp16, &c_ids[off..off + 16], -1);
    }
    let add_c_blk = vm.cap_end();

    // `c_p = 2^32 + 977` (`977 = 0x3d1` in bits 0..10, plus bit 32):
    let add_or_sub_cp = |vm: &mut Vm, target: &[u16], ctl: i32, is_sub: bool| {
        const CP_LO: u64 = 977;
        for j in 0..10usize {
            if (CP_LO >> j) & 1 != 0 {
                if ctl >= 0 { vm.cx(ctl as u16, tmp16[j]); } else { vm.x(tmp16[j]); }
            }
        }
        if is_sub {
            sub_shifted(vm, target, &tmp16[..10], 0, pad_256, z);
        } else {
            add_shifted(vm, target, &tmp16[..10], 0, pad_256, z);
        }
        for j in 0..10usize {
            if (CP_LO >> j) & 1 != 0 {
                if ctl >= 0 { vm.cx(ctl as u16, tmp16[j]); } else { vm.x(tmp16[j]); }
            }
        }
        if ctl >= 0 { vm.cx(ctl as u16, tmp16[0]); } else { vm.x(tmp16[0]); }
        if is_sub {
            sub_shifted(vm, target, &tmp16[..1], 32, pad_256, z);
        } else {
            add_shifted(vm, target, &tmp16[..1], 32, pad_256, z);
        }
        if ctl >= 0 { vm.cx(ctl as u16, tmp16[0]); } else { vm.x(tmp16[0]); }
    };

    // 1. b257 <- y_full + c + c_p; ext = [y_full + c >= p]
    vm.play(&add_c_blk, false);
    add_or_sub_cp(vm, &b257, -1, false);
    // 2. If ext == 0 (no reduction needed), subtract c_p back from y_full:
    vm.cx(ext, flg);
    vm.x(flg);
    add_or_sub_cp(vm, y_full, flg as i32, true);
    vm.x(flg);
    vm.cx(ext, flg);
    // 3. Uncompute ext (= [y_final < c]) via reverse/forward add_c_blk:
    vm.swap(ext, cbit);
    vm.play(&add_c_blk, true);
    vm.cx(ext, cbit);
    vm.play(&add_c_blk, false);
}

// ---------------------------------------------------------------------------
// 2. 85-prime `kind = 2` RNS `Y_0 = K * F(v_0) mod p` into `y_clean`
// ---------------------------------------------------------------------------

fn pow2_mod_u32_f18(exp: usize, l: u32) -> u32 {
    let mut r = 1u64;
    let mut b = 2u64 % l as u64;
    let mut e = exp;
    while e > 0 {
        if e & 1 != 0 { r = (r * b) % l as u64; }
        b = (b * b) % l as u64;
        e >>= 1;
    }
    r as u32
}

#[allow(clippy::too_many_arguments)]
fn emit_f18_rns_y(
    vm: &mut Vm,
    cl: &mut Cl,
    cl_mark: usize,
    primes: &[(u32, usize, u64)],
    cache: &[PrimeCache],
    y_clean: &[u16],
    sp_y: &[u16],
    r_full: &[u16],
    y_full: &[u16],
    p_lo: &[u16],
    sig: u16,
    rev: bool,
    kcenter_exp: Option<usize>,
) {
    assert!(sp_y.len() >= 81);
    assert!(y_clean.len() <= 42);
    assert_eq!(primes.len(), cache.len());

    for (idx,peer,end) in Vm::prime_order(&primes.iter().map(|x|x.0).collect::<Vec<_>>(),rev) {
        let (l, k_bits, _g_l) = primes[idx];
        let pc = &cache[idx];
        let mut rtq = VecDeque::new();
        let r1 = &pc.r1;
        let r2 = &pc.r2;
        let r3 = &pc.r3;
        let mut ks_ids: Vec<Vec<u32>> = Vec::with_capacity(k_bits);
        ks_ids.push(r2.iter().map(|&x| x as u32 + 2).collect());
        for j in 1..k_bits {
            let cp = cl.vec(k_bits);
            for i in 0..k_bits {
                cl.xor_pub(&mut |g| vm.rec(g), cp[i], r2[i]);
            }
            let rj = cl.mul_const_small(&mut |g| vm.rec(g), &cp, 1u64 << j, l as u64, k_bits);
            ks_ids.push(rj.iter().map(|&x| x as u32 + 2).collect());
        }
        let mk_c2 = || {
            ks_ids
                .iter()
                .map(|ids| Rtk { ids: ids.clone(), neg: false })
                .collect::<Vec<_>>()
        };
        let mk_c3 = || vec![Rtk { ids: r3.iter().map(|&x| x as u32 + 2).collect(), neg: true }];
        let mk_c1 = || vec![Rtk { ids: r1.iter().map(|&x| x as u32 + 2).collect(), neg: true }];
        // `kind = 2` pops: c2, c3 (mk t2), c2, c3 (un t2), c1 (mk_sq_fast t1; un_blk replays captured block).
        rtq.push_back(mk_c2());
        rtq.push_back(mk_c3());
        rtq.push_back(mk_c2());
        rtq.push_back(mk_c3());
        rtq.push_back(mk_c1());

        // Precompute exact rounded runtime weights from cached `exp_y` BEFORE capturing quantum blocks:
        let w_ids = slices_from_exp(vm, cl, &pc.exp_y, k_bits, y_clean.len());

        // Fixed `h` start at offset 23 so `inject_krt_split` (`t = sp_y[0..23]` for `y_clean.len() <= 42`) NEVER overlaps `h`!
        let scr_end = 3 + (k_bits + 1);
        let scrx_end = scr_end + 6;
        let lk_end = scrx_end + 3;
        assert!(lk_end <= 23);
        let h_start = 23usize;
        let h = &sp_y[h_start..h_start + k_bits];
        let mut r = Rns {
            k: k_bits,
            c0: sp_y[0],
            f: sp_y[1],
            ext: sp_y[2],
            sigma: sig as i32,
            scr: sp_y[3..scr_end].to_vec(),
            scrx: sp_y[scr_end..scrx_end].to_vec(),
            lk: sp_y[scrx_end..lk_end].to_vec(),
            m: 4,
            l,
            free: sp_y[h_start + k_bits..].to_vec(),
            gar: Default::default(),
            rtq,
        };

        let f_lam = Form {
            terms: vec![Term { r: y_full.to_vec(), coef: 1, sig: false }],
            k0: Cst::None,
            lazy: true,
        };
        let f_nu = Form {
            terms: vec![Term { r: p_lo.to_vec(), coef: 1, sig: true }],
            k0: match kcenter_exp {
                Some(exp) => Cst::PreAdd(pow2_mod_u32_f18(exp, l)),
                None => Cst::None,
            },
            lazy: true,
        };
        // `rho` fits `lazy = false` cleanly in `free >= 51` (`16 + 15 + 10 + 10 = 51 <= 52`!).
        let f_rho = Form {
            terms: vec![Term { r: r_full.to_vec(), coef: 1, sig: false }],
            k0: Cst::None,
            lazy: false,
        };

        vm.cap_begin();
        // Same kind-2 relation and runtime entries as B-prime.
        vm.prime_begin(peer);
        r.prog_tail(
            vm,
            h,
            &Prog {
                kind: 2,
                forms: vec![f_lam, f_nu, f_rho],
                c: vec![Cst::Rt, Cst::Rt, Cst::Rt],
                raw: vec![],
                sig: false,
            },
            true,
        );
        let prog = vm.cap_end();
        vm.prime_play(&prog,end,false);

        let w2_on = DEV_F18_RNSY_W2.load(std::sync::atomic::Ordering::Relaxed) != 0;
        let q618_cliffs = super::walkscan_rns::DEV_RNS_Q618_CLIFFS.load(std::sync::atomic::Ordering::Relaxed) != 0;
        let min_free_2 = if q618_cliffs { 4 * k_bits + 6 } else { 49usize };
        let fast_k2 = super::walkscan_rns::m6b_wl_on() && (9..=10).contains(&k_bits) && l >= 456
            && sp_y.len().saturating_sub(h_start + k_bits) >= min_free_2;
        let inj_n = if w2_on {
            if fast_k2 { scr_end + 5 } else { scr_end }
        } else {
            13usize
        };
        vm.scan_public(cl,y_clean,h,&w_ids,&sp_y[..inj_n],&[],rev,false);
        vm.prime_play(&prog,end,true);
        cl.release(&mut |g| vm.rec(g), cl_mark);
    }
}

// ---------------------------------------------------------------------------
// 3. Tight-pool 78-prime `kind = 6` RNS `V` (`(-1)^sig r_1 (lam^2 - 3a) / (4b * 2^110)`)
// ---------------------------------------------------------------------------

fn const_add_ccx(val: u32, dst_len: usize, cw: usize) -> usize {
    let mut ccx = 0usize;
    let mut sh = 0usize;
    while sh < dst_len {
        let rem = val.checked_shr(sh as u32).unwrap_or(0);
        if rem == 0 {
            break;
        }
        if (rem & 1) == 0 {
            sh += 1;
            continue;
        }
        let w = dst_len - sh;
        let n = w.min(cw);
        let p = w - n;
        ccx += 2 * w + if p <= 1 { 0 } else { 2 * p };
        sh += cw;
    }
    ccx
}

fn add_const_tmp(
    vm: &mut Vm,
    dst: &[u16],
    val: u32,
    ctl: i32,
    tmp: &[u16],
    pad: &[u16],
    c0: u16,
    is_sub: bool,
) {
    let cw = tmp.len();
    let mut sh = 0usize;
    while sh < dst.len() {
        let rem = val.checked_shr(sh as u32).unwrap_or(0);
        if rem == 0 {
            break;
        }
        if (rem & 1) == 0 {
            sh += 1;
            continue;
        }
        let n = (dst.len() - sh).min(cw);
        for j in 0..n {
            if (rem >> j) & 1 != 0 {
                if ctl >= 0 { vm.cx(ctl as u16, tmp[j]); } else { vm.x(tmp[j]); }
            }
        }
        if is_sub {
            sub_shifted(vm, dst, &tmp[..n], sh, pad, c0);
        } else {
            add_shifted(vm, dst, &tmp[..n], sh, pad, c0);
        }
        for j in 0..n {
            if (rem >> j) & 1 != 0 {
                if ctl >= 0 { vm.cx(ctl as u16, tmp[j]); } else { vm.x(tmp[j]); }
            }
        }
        sh += cw;
    }
}

/// Compute `f ^= [te >= l]` (`0 <= te < 2l`, `2^{k-1} < l < 2^k`, `l` odd) via exact identity
/// `[te >= l] == te[k] ^ carry_out(te[0..k] + d_l)` (`d_l = 2^k - l`, always odd and `< 2^{k-1}`).
/// Uses `[c0] ++ tmp` as clean carry wires and `pad` for any remaining carries via affine-MAJ dirty toggle:
/// `17` CCX when `1 + tmp.len() >= k - 2` (all clean, forward pass) or `24` CCX when `tmp.len() = 3` (reverse pass),
/// leaving `te`, `c0`, `tmp`, and `pad` completely restored!
fn cmp_ge_l_hybrid(
    vm: &mut Vm,
    te: &[u16],
    l: u32,
    c0: u16,
    f: u16,
    tmp: &[u16],
    pad: &[u16],
) {
    let k = te.len() - 1;
    let d_l = (1u32 << k) - l;
    debug_assert!(k >= 3 && (d_l & 1) == 1 && ((d_l >> (k - 1)) & 1) == 0);
    let n_c = k - 2; // carry wires for C[2..=k-1] (C[1] == te[0])
    let mut clean = Vec::with_capacity(1 + tmp.len());
    clean.push(c0);
    clean.extend_from_slice(tmp);
    let n_cl = n_c.min(clean.len());
    let d0 = 2 + n_cl;

    let wire = |m: usize| -> u16 {
        if m == 1 {
            te[0]
        } else if m < d0 {
            clean[m - 2]
        } else {
            pad[m - d0]
        }
    };
    let step_xor = |vm: &mut Vm, m: usize, dst: u16| {
        let wm = wire(m);
        if ((d_l >> m) & 1) == 0 {
            vm.ccx(wm, te[m], dst);
        } else {
            vm.x(te[m]);
            vm.ccx(wm, te[m], dst);
            vm.x(te[m]);
        }
    };
    let const_xor = |vm: &mut Vm, m: usize, dst: u16| {
        if ((d_l >> m) & 1) == 1 {
            vm.cx(te[m], dst);
        }
    };

    if n_cl == n_c {
        // All carries C[2..=k-1] on clean `|0>` wires: 2*(k-2) + 1 CCX (`17` for k=10)!
        vm.cap_begin();
        for m in 1..=k - 2 {
            let dst = wire(m + 1);
            step_xor(vm, m, dst);
            const_xor(vm, m, dst);
        }
        let fwd = vm.cap_end();
        vm.play(&fwd, false);
        vm.ccx(wire(k - 1), te[k - 1], f);
        vm.cx(te[k], f);
        vm.play(&fwd, true);
    } else {
        // Hybrid: C[2..d0] on clean wires, C[d0..=k-1] on dirty `pad[..]` via self-inverting `u_dirty`!
        let w_last = wire(k - 1);
        vm.ccx(w_last, te[k - 1], f);
        vm.cap_begin();
        for m in (d0..=k - 2).rev() {
            step_xor(vm, m, wire(m + 1));
        }
        for m in 1..=d0 - 1 {
            let dst = wire(m + 1);
            step_xor(vm, m, dst);
            const_xor(vm, m, dst);
        }
        for m in d0..=k - 2 {
            let dst = wire(m + 1);
            step_xor(vm, m, dst);
            const_xor(vm, m, dst);
        }
        let u_dirty = vm.cap_end();
        vm.play(&u_dirty, false);
        vm.ccx(w_last, te[k - 1], f);
        vm.cx(te[k], f);
        vm.play(&u_dirty, true);
    }
}

// Retain a subset of the carries of te + (2^(k+1)-l). Each entry
// toggles one carry slot. During reverse playback commit the sum bit
// when undoing the first calculation that crossed that digit.
fn f18_carry_path(vm: &mut Vm, te: &[u16], l: u32, c0: u16, f: u16,
                  tmp: &[u16], pad: &[u16]) -> bool {
    let k = te.len()-1;
    let work = [&[c0][..], tmp, &[f][..]].concat();
    if work.len() >= k-2 {
        vm.reduce_odd(te, l, f, &work[..k-2]);
        return true;
    }
    let path: &[usize] = match (k, work.len()) {
        (9, 4) => &[2, 3, 4, 5, 4, 3, 6, 7, 6, 8],
        (9, 5) => &[2, 3, 4, 5, 4, 6, 7, 6, 8],
        (9, 6) => &[2, 3, 4, 5, 6, 7, 6, 8],
        (10, 3) => &[2, 3, 4, 3, 2, 5, 7, 5, 9],
        (10, 4) => &[2, 3, 2, 4, 5, 6, 5, 4, 7, 8, 7, 9],
        (10, 5) => &[2, 3, 4, 5, 6, 5, 4, 7, 8, 7, 9],
        (10, 6) => &[2, 3, 4, 5, 6, 5, 7, 8, 7, 9],
        (10, 7) => &[2, 3, 4, 5, 6, 7, 8, 7, 9],
        _ => return false,
    };
    let d = (2u32 << k) - l;
    let bit = |j: usize| (d >> j) & 1 != 0;
    let mut live = [None; 11];
    live[1] = Some(te[0]);
    let mut free = work;
    let mut high = 1;
    let mut trace = Vec::new();
    for &j in path {
        let q = if let Some(q) = live[j].take() { free.push(q); q }
                else { let q = free.pop().unwrap(); live[j] = Some(q); q };
        let i = if live[j-1].is_some() { j-1 } else { j-2 };
        let x = live[i].unwrap();
        trace.push((i, x, q, j, j > high));
        high = high.max(j);
    }
    // T_i = carry_i XOR d_i. Complement the corresponding input
    // digit once, and restore it only after the ladder is erased.
    if bit(1) { vm.x(te[0]); }
    for i in 1..k { if bit(i) { vm.x(te[i]); } }
    let toggle = |vm: &mut Vm, i: usize, x: u16, q: u16, j: usize, commit: bool| {
        if i+1 == j {
            vm.ccx(x, te[i], q);
        } else {
            // Borrow a dirty intermediate. Its two identical contributions
            // cancel in both the upper carry and the optional sum.
            let t = pad[0];
            vm.ccx(t, te[i+1], q);
            vm.ccx(x, te[i], t);
            if bit(i) != bit(i+1) { vm.x(t); }
            vm.ccx(t, te[i+1], q);
            if commit { vm.ccx(te[k], t, te[i+1]); }
            if bit(i) != bit(i+1) { vm.x(t); }
            vm.ccx(x, te[i], t);
            if commit { vm.ccx(te[k], t, te[i+1]); }
        }
        if bit(j-1) != bit(j) { vm.x(q); }
        if commit { vm.ccx(te[k], x, te[i]); }
    };
    for &(i,x,q,j,_) in &trace { toggle(vm,i,x,q,j,false); }
    // te[k] takes the flag so f remains available to erase the path.
    let last = live[k-1].unwrap();
    vm.ccx(last,te[k-1],te[k]);
    if bit(k-1) { vm.x(te[k]); }
    vm.ccx(te[k],last,te[k-1]);
    for &(i,x,q,j,first) in trace.iter().rev() { toggle(vm,i,x,q,j,first); }
    for i in 1..k { if bit(i) { vm.x(te[i]); } }
    if bit(1) { vm.x(te[0]); }
    vm.cx(te[k], te[0]);
    vm.cx(te[k], f);
    vm.cx(f, te[k]);
    true
}


/// Reduce `te = [t[0..k], ext]` (`< 2l`) mod `l` using only `tmp` (`len >= 2`) clean qubits + dirty `pad`.
/// Sets `f ^= [te_orig >= l]` (`f == 0` on entry) and restores `ext = 0`, `c0 = 0`, `tmp = 0`.
/// Uses `cmp_ge_l_hybrid` (`17`/`24` CCX) + ONE conditional `add_const_tmp` (picking cheaper of `d_l` vs `l`)!
fn reduce_te_tmp(
    vm: &mut Vm,
    te: &[u16],
    l: u32,
    c0: u16,
    f: u16,
    tmp: &[u16],
    pad: &[u16],
) {
    if f18_carry_path(vm, te, l, c0, f, tmp, pad) { return; }
    let k = te.len() - 1;
    let d_l = (1u32 << k) - l;
    cmp_ge_l_hybrid(vm, te, l, c0, f, tmp, pad);
    if const_add_ccx(d_l, k + 1, tmp.len()) <= const_add_ccx(l, k + 1, tmp.len()) {
        add_const_tmp(vm, te, d_l, f as i32, tmp, pad, c0, false);
        vm.cx(f, te[k]);
    } else {
        add_const_tmp(vm, te, l, f as i32, tmp, pad, c0, true);
    }
}

fn add_reg_tmp(
    vm: &mut Vm,
    t: &[u16],
    y: &[u16],
    ctl: i32,
    l: u32,
    c0: u16,
    f: u16,
    ext: u16,
    tmp: &[u16],
    pad: &[u16],
) {
    if ctl >= 0 {
        vm.ttk_ctrl_add(ctl as u16, y, t, c0, ext as i32);
    } else {
        vm.add(y, t, c0, -1, ext as i32);
    }
    let mut te = Vec::with_capacity(t.len() + 1);
    te.extend_from_slice(t);
    te.push(ext);
    reduce_te_tmp(vm, &te, l, c0, f, tmp, pad);
    vm.gt(y, t, c0, f, ctl);
}

fn dbl_tmp(
    vm: &mut Vm,
    t: &[u16],
    l: u32,
    c0: u16,
    f: u16,
    ext: u16,
    tmp: &[u16],
    pad: &[u16],
) {
    let mut te = Vec::with_capacity(t.len() + 1);
    te.extend_from_slice(t);
    te.push(ext);
    vm.rot1_up(&te);
    reduce_te_tmp(vm, &te, l, c0, f, tmp, pad);
    vm.cx(t[0], f);
}

fn sq_to_tmp(
    vm: &mut Vm,
    t: &[u16],
    x: &[u16],
    l: u32,
    c0: u16,
    f: u16,
    ext: u16,
    g: u16,
    tmp_rest: &[u16],
    pad: &[u16],
) {
    let k = x.len();
    vm.cx(x[k - 1], t[k - 1]);
    for j in 0..k - 1 {
        vm.ccx(x[k - 1], x[j], t[j]);
    }
    for i in (0..k - 1).rev() {
        dbl_tmp(vm, t, l, c0, f, ext, tmp_rest, pad);
        vm.cx(x[i], g);
        add_reg_tmp(vm, t, x, g as i32, l, c0, f, ext, tmp_rest, pad);
        vm.cx(x[i], g);
    }
}

fn sub_rt_tmp(
    vm: &mut Vm,
    t: &[u16],
    r_ids: &[u32],
    l: u32,
    c0: u16,
    f: u16,
    ext: u16,
    tmp: &[u16],
    pad: &[u16],
) {
    let mut te = Vec::with_capacity(t.len() + 1);
    te.extend_from_slice(t);
    te.push(ext);
    vm.cap_begin();
    add_krt_ctl_chunked(vm, &te, r_ids, -1, tmp, pad, c0, false);
    reduce_te_tmp(vm, &te, l, c0, f, tmp, pad);
    add_krt_ctl_chunked(vm, &te, r_ids, -1, tmp, pad, c0, true);
    vm.cx(ext, f);
    add_krt_ctl_chunked(vm, &te, r_ids, -1, tmp, pad, c0, false);
    let blk = vm.cap_end();
    vm.play(&blk, true);
}

fn cond_neg_tmp(
    vm: &mut Vm,
    h: &[u16],
    sig: u16,
    l: u32,
    c0: u16,
    f: u16,
    ext: u16,
    tmp: &[u16],
    pad: &[u16],
) {
    if tmp.len()+2>=h.len()-1{
        vm.prime_neg(h,sig,l,&[tmp,&[f,ext]].concat(),c0);
        return;
    }
    let mut te = Vec::with_capacity(h.len() + 1);
    te.extend_from_slice(h);
    te.push(ext);
    for &q in &te {
        vm.cx(sig, q);
    }
    add_const_tmp(vm, &te, l + 1, sig as i32, tmp, pad, c0, false);
    reduce_te_tmp(vm, &te, l, c0, f, tmp, pad);
    vm.xs(h);
    let mut ctrl = Vec::with_capacity(h.len() + 1);
    ctrl.push(sig);
    ctrl.extend_from_slice(h);
    vm.mcx_kg(&ctrl, f, c0);
    vm.xs(h);
}

/// Fast forward-only `h <- lam mod l` while `t` is clean `|0>` (`t_and_tmp` has `scr (k+1) ++ anc (>= 1)`):
/// Uses kept-alive `w = 3` ANF (`4` ancillas) or `w = 2` ANF (`1` ancilla), `4.4x–6.4x` cheaper than Horner!
/// Used ONLY before `sq_to_tmp` (when `t == |0>`) and automatically replayed in reverse after `sq_to_tmp` returns `t` to `|0>`.
fn lin_lam_into_h_fast(
    vm: &mut Vm,
    h: &[u16],
    y_full: &[u16],
    l: u32,
    c0: u16,
    _f: u16,
    ext: u16,
    t_and_tmp: &[u16],
) {
    let k = h.len();
    assert!(t_and_tmp.len() >= k + 2, "lin_lam_into_h_fast needs k+2 clean lanes");
    // Begin with a canonical low prefix. Only k table wires are
    // needed since the negative addend has a constant sign bit.
    let (scr,anc)=t_and_tmp.split_at(k);
    let max_w=if anc.len()>=7 {4} else if anc.len()>=3 {3} else {2};
    let mut i=(k-1).min(y_full.len());
    for j in 0..i { vm.cx(y_full[j],h[j]); }
    let mut scale=(1u32<<i)%l;
    while i<y_full.len() {
        let w=max_w.min(y_full.len()-i);
        let addr=&y_full[i..i+w];
        let mut wire=[None;16];
        for j in 0..w { wire[1<<j]=Some(addr[j]); }
        // Keep the pairs across all four loads. Higher products
        // without a slot are XORed directly into a fanout pivot.
        let mut ops=Vec::new();
        for &mask in &[3usize,5,6,9,10,12,7] {
            if mask>=1<<w || ops.len()>=anc.len() { continue; }
            let a=wire[mask & (mask-1)].unwrap();
            let b=addr[mask.trailing_zeros() as usize];
            let q=anc[ops.len()];
            vm.ccx(a,b,q);
            ops.push((a,b,q));
            wire[mask]=Some(q);
        }
        let table=|vm:&mut Vm,neg:bool| {
            let mut anf=[0u32;16];
            for a in 0..1<<w {
                anf[a]=(scale*a as u32)%l + if neg { (1<<k)-l } else { 0 };
            }
            for j in 0..w {
                for a in 0..1<<w { if a>>j&1!=0 { anf[a]^=anf[a^(1<<j)]; } }
            }
            for a in 0..1usize<<w {
                let v=anf[a];
                if v==0 { continue; }
                if a==0 {
                    for j in 0..k { if v>>j&1!=0 { vm.x(scr[j]); } }
                } else if let Some(q)=wire[a] {
                    for j in 0..k { if v>>j&1!=0 { vm.cx(q,scr[j]); } }
                } else {
                    let p=v.trailing_zeros() as usize;
                    let fan=|vm:&mut Vm| {
                        for j in p+1..k { if v>>j&1!=0 { vm.cx(scr[p],scr[j]); } }
                    };
                    let left=if a==15 {3} else {1<<a.trailing_zeros()};
                    fan(vm);
                    vm.ccx(wire[left].unwrap(),wire[a^left].unwrap(),scr[p]);
                    fan(vm);
                }
            }
        };
        table(vm,true);
        vm.add(scr,h,c0,-1,ext as i32);
        table(vm,true);
        // The carry says h_old+v >= l. Without that carry we
        // must restore l, and h_new >= v exactly on this branch.
        vm.x(ext);
        for j in 0..k { if l>>j&1!=0 { vm.cx(ext,scr[j]); } }
        vm.add_z0(scr,h,c0);
        for j in 0..k { if l>>j&1!=0 { vm.cx(ext,scr[j]); } }
        vm.x(ext);
        table(vm,false);
        vm.gt(scr,h,c0,ext,-1);
        table(vm,false);
        for &(a,b,q) in ops.iter().rev() { vm.ccx(a,b,q); }
        scale=(scale<<w)%l;
        i+=w;
    }
}

/// Compute `h <- lam mod l` strictly WITHOUT touching `t` (so `gl` replays cleanly in reverse while `t` is live!):
/// MSB-to-LSB Horner recurrence `h <- (2*h + lam[i]) mod l`:
/// - First `k - 1` MSBs satisfy `val < 2^{k-1} < l` (`0` CCX, direct `CX`!).
/// - Remaining bits: `rot1_up([h, ext])`, `cx(lam[i], h[0])`, `reduce_te_tmp`, and `f ^= h[0] ^ lam[i]` (`0` CCX, since `l` is odd!).
fn lin_lam_into_h_horner(
    vm: &mut Vm,
    h: &[u16],
    y_full: &[u16],
    l: u32,
    c0: u16,
    f: u16,
    ext: u16,
    tmp: &[u16],
    pad_p: &[u16],
) {
    let k = h.len();
    let n = y_full.len();
    assert!(n >= k && (l & 1) == 1 && l > (1u32 << (k - 1)));
    let mut te = Vec::with_capacity(k + 1);
    te.extend_from_slice(h);
    te.push(ext);
    // Load top `k - 1` MSBs of `y_full` directly into `h[0..k - 1]` (value < 2^{k-1} < l, 0 reductions!).
    let init_bits = k - 1;
    for j in 0..init_bits {
        vm.cx(y_full[n - init_bits + j], h[j]);
    }
    // Horner loop for remaining bits `i = n - init_bits - 1` down to `0`:
    for i in (0..n - init_bits).rev() {
        vm.rot1_up(&te);
        vm.cx(y_full[i], h[0]);
        reduce_te_tmp(vm, &te, l, c0, f, tmp, pad_p);
        vm.cx(h[0], f);
        vm.cx(y_full[i], f);
    }
}

#[allow(clippy::too_many_arguments)]
// XOR a k-bit table entry. Four fixed high bits may be used
// as clean slots conditional on their selector. Every effect on
// the target is guarded by the same selector.
fn f18_lookup(vm: &mut Vm, x: &[u16], dst: &[u16], values: &[u32], work: &[u16]) {
    let k=x.len();
    assert!((8..=10).contains(&k) && work.len()>=5);
    let (a,b,ab)=(x[0],x[1],work[4]);
    let upper=&x[k-4..];
    let mid=&x[2..k-4];
    vm.ccx(a,b,ab);
    for page in 0..16 {
        let start=page<<(k-4);
        if start>=values.len() { break; }
        for i in 0..4 { if page>>i&1==0 { vm.x(upper[i]); } }
        vm.ccx(upper[0],upper[1],work[0]);
        vm.ccx(work[0],upper[2],work[1]);
        vm.ccx(work[1],upper[3],work[2]);
        vm.xs(upper);
        f18_page(vm,mid,upper,work[2],work[3],None,a,b,ab,dst,values,start);
        vm.xs(upper);
        vm.ccx(work[1],upper[3],work[2]);
        vm.ccx(work[0],upper[2],work[1]);
        vm.ccx(upper[0],upper[1],work[0]);
        for i in 0..4 { if page>>i&1==0 { vm.x(upper[i]); } }
    }
    vm.ccx(a,b,ab);
}

fn f18_page(vm: &mut Vm, bits: &[u16], spare: &[u16], en: u16, join: u16,
            sel: Option<u16>, a: u16, b: u16, ab: u16, dst: &[u16], tab: &[u32], off: usize) {
    if off>=tab.len() || tab[off..(off+(4<<bits.len())).min(tab.len())].iter().all(|&v|v==0) {
        return;
    }
    if let Some((&bit,rest))=bits.split_last() {
        let one=off+(4<<rest.len());
        if let Some(s)=sel {
            let q=spare[0];
            vm.ccx(s,bit,q);
            vm.cx(s,q);
            f18_page(vm,rest,&spare[1..],en,join,Some(q),a,b,ab,dst,tab,off);
            vm.cx(s,q);
            f18_page(vm,rest,&spare[1..],en,join,Some(q),a,b,ab,dst,tab,one);
            vm.ccx(s,bit,q);
        } else {
            vm.x(bit);
            f18_page(vm,rest,spare,en,join,Some(bit),a,b,ab,dst,tab,off);
            vm.x(bit);
            f18_page(vm,rest,spare,en,join,Some(bit),a,b,ab,dst,tab,one);
        }
    } else {
        let s=sel.unwrap();
        let v=std::array::from_fn(|j|tab.get(off+j).copied().unwrap_or(0));
        vm.ccx(en,s,join);
        vm.scan_leaf(join,a,b,ab,dst,v);
        vm.ccx(en,s,join);
    }
}

// A nonzero square has two roots of opposite parity modulo an
// odd prime. Save parity and fold h to the even root.
fn f18_square_clear(vm: &mut Vm, h: &[u16], t: &[u16], l: u32, work: &[u16], pad: &[u16]) {
    let sign=work[work.len()-1];
    let free=&work[..work.len()-1];
    let mut roots=vec![0;l as usize];
    for x in (0..l).step_by(2) { roots[(x*x%l) as usize]=x; }
    vm.cx(h[0],sign);
    vm.fan(sign,h);
    add_const_tmp(vm,h,l+1,sign as i32,&free[1..],pad,free[0],false);
    let square=(0..l).step_by(2).map(|x|x*x%l).collect::<Vec<_>>();
    f18_lookup(vm,&h[1..],t,&square,free);
    f18_lookup(vm,t,h,&roots,free);
}



/// Default-on lever switch for `F18` `sp_v >= 25` (`k=10`) / `sp_v >= 23` (`k=9`) reverse `RNS_V` fast path
/// (rescues all 78 reverse `RNS_V` primes at `sp_v == 25`, saving `-12.75M` raw / `-4.47M` CCX / `~-10.5M` `FINAL`, `0` Q, `0` `LAM`):
/// `0` = stock (`sp_v.len() >= 26`), `1` = fast path (default-on), `2` = deliberate break control (drops `cx(src[0], sign)` at `sp_v == 25`).
pub static DEV_F18_SPV25_FAST: std::sync::atomic::AtomicU8 = std::sync::atomic::AtomicU8::new(1);

fn emit_f18_rns_v(
    vm: &mut Vm,
    cl: &mut Cl,
    cl_mark: usize,
    primes: &[(u32, usize, u64)],
    cache: &[PrimeCache],
    v_clean: &[u16],
    sp_v: &[u16],
    r_full: &[u16],
    y_full: &[u16],
    sig: u16,
    pad_p: &[u16],
    rev: bool,
) {
    assert!(sp_v.len() >= 25);
    assert!(pad_p.len() >= v_clean.len());
    assert!(cache.len() >= primes.len());
    let mut idxs: Vec<usize> = (0..primes.len()).collect();
    if rev {
        idxs.reverse();
    }

    for idx in idxs {
        let (l, k_bits, _g_l) = primes[idx];
        let pc = &cache[idx];
        let r1_ids: Vec<u32> = pc.r1.iter().map(|&x| x as u32 + 2).collect();
        let w_ids = slices_from_exp(vm, cl, &pc.exp_v, k_bits, v_clean.len());

        let h = &sp_v[0..k_bits];
        let t = &sp_v[k_bits..2 * k_bits];
        let c0 = sp_v[2 * k_bits];
        let f = sp_v[2 * k_bits + 1];
        let ext = sp_v[2 * k_bits + 2];
        let tmp = &sp_v[2 * k_bits + 3..]; // len >= 3 for k=10, >= 5 for k=9 (at sp_v = 26)
        let mut t_and_tmp = Vec::with_capacity(k_bits + tmp.len());
        t_and_tmp.extend_from_slice(t);
        t_and_tmp.extend_from_slice(tmp);

        let spv25_mode = DEV_F18_SPV25_FAST.load(std::sync::atomic::Ordering::Relaxed);
        let fast_sp_min = if spv25_mode != 0 {
            if k_bits == 10 { 25usize } else { 23usize }
        } else {
            26usize
        };
        // At `k=10, sp_v=25` (`count=1, spare=1`), `scan_seeded(y_full[256])` satisfies `2^19-1 + 61*(l-1) < l*2^10`
        // for all `l >= 547` (72 of 75 `k=10` primes + all 3 `k=9` primes = 75/78 primes rescued!).
        let l_min = if spv25_mode != 0 && k_bits == 10 && sp_v.len() == 25 {
            547u32
        } else {
            1u32 << (k_bits - 1)
        };
        if (9..=10).contains(&k_bits) && sp_v.len()>=fast_sp_min && l>=l_min
            && y_full.len()>=k_bits && r_full.len()>=k_bits {
            // Retain both quotients in the input words. Recover the
            // first remainder's lanes by an even-root lookup, keeping
            // its parity until reverse playback.
            let k=k_bits;
            let end=sp_v.len();
            let src=&y_full[..k];

            // Preserve the existing public injection group sizes; at `end == 25, k == 10` (or `end <= 24, k == 9`),
            // `count = 1` keeps `end_y = 24, sign = 23, end_r = 21` and `bank.len() = 14 == k + 4` identical to `end == 26`!
            let count=if end==30 && k==10 {4}
                else if (k==10 && end==25) || (k==9 && end<=24) {1}
                else {2};
            let end_y=end-count;
            let sign=sp_v[end_y-1];
            let end_r=end_y-3;
            vm.cap_begin();
            vm.scan_seeded(y_full,k,l,&sp_v[end_y..],&sp_v[..end_y]);
            let bank=[h,&sp_v[2*k..end_y-1],&src[..1]].concat();
            if !(spv25_mode == 2 && end == 25) {
                vm.cx(src[0],sign);
            }
            vm.fan(sign,src);
            add_const_tmp(vm,src,l+1,sign as i32,&bank[1..bank.len()-1],pad_p,bank[0],false);
            vm.scan_poly(&src[1..],t,&bank,l,false,4,0);
            let mut roots=vec![0u32;l as usize];
            for x in (0..l).step_by(2){roots[(x*x%l) as usize]=x/2;}
            let table_work=bank;
            vm.scan_roots(t,&src[1..],&table_work,&mut roots);
            sub_rt_tmp(vm,t,&r1_ids,l,c0,f,ext,src,pad_p);
            let rr=r_full;
            let avail=[h,src,&sp_v[2*k..end_r]].concat();
            vm.scan_seeded(rr,k,l,&sp_v[end_r..end_y-1],&avail);
            // Quotient digits can occupy the old flag and extension
            // sites. Borrow both from the cleared root instead.
            let (f,ext)=(src[k-2],src[k-1]);
            let tmp=&src[..k-2];
            for i in 0..k{
                if i==0{for j in 0..k{vm.ccx(rr[0],t[j],h[j]);}}
                else{add_reg_tmp(vm,h,t,rr[i] as i32,l,c0,f,ext,tmp,pad_p);}
                if i+1<k{dbl_tmp(vm,t,l,c0,f,ext,tmp,pad_p);}
            }
            cond_neg_tmp(vm,h,sig,l,c0,f,ext,tmp,pad_p);
            let prog=vm.cap_end();
            vm.play(&prog,false);
            let pool=[src,&sp_v[2*k..end_r]].concat();
            vm.scan_public(cl,v_clean,h,&w_ids,&pool,pad_p,rev,false);
            vm.play(&prog,true);
            cl.release(&mut |g|vm.rec(g),cl_mark);
            continue;
        }
        // Capture `prog`: computes `h = (-1)^sig * r_1 * (lam^2 - 3a) mod l` (`t` left live until reverse!).
        vm.cap_begin();
        lin_lam_into_h_fast(vm, h, y_full, l, c0, f, ext, &t_and_tmp);
        let save_root = (9..=10).contains(&k_bits) && tmp.len() >= 3;
        let tmp = if save_root {
            f18_square_clear(vm,h,t,l,&sp_v[2*k_bits..],pad_p);
            let free=&tmp[..tmp.len()-1];
            sub_rt_tmp(vm,t,&r1_ids,l,c0,f,ext,free,pad_p);
            free
        } else {
            sq_to_tmp(vm,t,h,l,c0,f,ext,tmp[0],&tmp[1..],pad_p);
            sub_rt_tmp(vm,t,&r1_ids,l,c0,f,ext,tmp,pad_p);
            vm.cap_begin();
            lin_lam_into_h_horner(vm,h,y_full,l,c0,f,ext,tmp,pad_p);
            let gh=vm.cap_end();
            vm.play(&gh,true);
            tmp
        };
        // Divide r in place. Each high digit holds one quotient bit
        // until inverse playback, leaving only k multiplication steps.
        let divide=save_root && r_full.len()>=k_bits;
        let mut reg=r_full.to_vec();
        let (digits,free)=if divide {
            reg.push(tmp[tmp.len()-1]);
            vm.scan_divide(&reg,k_bits,l,h,c0);
            (&reg[..k_bits],&tmp[..tmp.len()-1])
        } else { (r_full,tmp) };
        for m in 0..digits.len() {
            if m == 0 {
                // On `m == 0`, `h == |0>` and `t < l`: direct controlled copy avoids reduction & `gt`!
                for j in 0..k_bits {
                    vm.ccx(digits[0], t[j], h[j]);
                }
            } else {
                add_reg_tmp(vm, h, t, digits[m] as i32, l, c0, f, ext, free, pad_p);
            }
            if m + 1 < digits.len() {
                dbl_tmp(vm, t, l, c0, f, ext, free, pad_p);
            }
        }
        cond_neg_tmp(vm, h, sig, l, c0, f, ext, free, pad_p);
        let prog = vm.cap_end();
        vm.play(&prog, false);

        // Leave the saved parity and quotient outside the injection scratch.
        let inj_clean = &sp_v[2 * k_bits..sp_v.len()-usize::from(save_root)-usize::from(divide)];
        let inj_tmp = &inj_clean[..inj_clean.len() - 1];
        let inj_z = inj_clean[inj_clean.len() - 1];
        vm.cap_begin();
        // Two neighboring injections share a borrowed high word.
        let n = if inj_clean.len() >= 4 { k_bits & !1 } else { 0 };
        for j in (0..n).step_by(2) {
            vm.scan_weight_pair(v_clean, &w_ids[j..j+2], &h[j..j+2], inj_clean, pad_p);
        }
        for j in n..k_bits {
            add_krt_ctl_chunked(vm, v_clean, &w_ids[j], h[j] as i32, inj_tmp, pad_p, inj_z, false);
        }
        let add = vm.cap_end();
        vm.play(&add, rev);
        vm.play(&prog, true);
        cl.release(&mut |g| vm.rec(g), cl_mark);
    }
}

// ---------------------------------------------------------------------------
// 4. Exact diagonal popcount `diag V = 2^{-110} * v_0 * A / p`
// ---------------------------------------------------------------------------

fn emit_f18_diag_v(
    vm: &mut Vm,
    v_acc_diag: &[u16],
    p_lo: &[u16],
    a_full: &[u16],
    sp_v: &[u16],
    pad_diag: &[u16],
    rev: bool,
) {
    let n_lo = p_lo.len();
    assert!((104..=114).contains(&n_lo));
    assert_eq!(a_full.len(), 256);
    assert!(sp_v.len() >= 24);
    let vw = v_acc_diag.len();
    let p = p256();
    let mut cur = pow2_neg_mod_p(n_lo);
    let mut w_pow = Vec::with_capacity(375);
    for _ in 0..375 {
        w_pow.push(round_div_p_u128(&cur, vw));
        cur = mod_add_big(&cur, &cur, &p);
    }

    // Max popcount per diagonal is `<= 110 < 128` -> `cnt` has at most `7` bits!
    let cnt_all = &sp_v[0..7];

    let cut = 256 + n_lo - vw;
    for m in cut..(255 + n_lo) {assert_eq!(w_pow[m] as u128,1u128<<(m-cut));}
    vm.scan_triangle(v_acc_diag,p_lo,a_full,cut,sp_v,rev);
    let mut diags: Vec<usize> = (0..cut).collect();
    if rev {
        diags.reverse();
    }
    for d in diags {
        let i0 = d.saturating_sub(255);
        let i1 = d.min(n_lo - 1);
        let n_pairs = i1 - i0 + 1;
        let w_d = (usize::BITS - n_pairs.leading_zeros()) as usize;
        // A zero coefficient at every count bit makes the
        // full compute, translate and uncompute an identity.
        if w_pow[d..d+w_d].iter().all(|&w|w==0) {continue;}
        let cnt = &cnt_all[..w_d];
        let pairs: Vec<_> = (i0..=i1).map(|i| { let j = d - i; (p_lo[i],a_full[j]) }).collect();
        vm.cap_begin();
        vm.diagonal_count(cnt, &sp_v[cnt.len()..], None, &pairs);
        let pop = vm.cap_end();
        vm.play(&pop, false);

        vm.cap_begin();
        let weights=w_pow[d..d+w_d].iter().map(|&x|x as u128).collect::<Vec<_>>();
        let diag_sp = if DEV_F18_RNSY_W2.load(std::sync::atomic::Ordering::Relaxed) != 0 {
            &sp_v[w_d..]
        } else {
            &sp_v[7..]
        };
        vm.scan_fixed_groups(v_acc_diag,cnt,&weights,diag_sp,pad_diag);
        let add = vm.cap_end();
        vm.play(&add, rev);
        vm.play(&pop, true);
    }
}

// ---------------------------------------------------------------------------
// 5. Top-level clean-room `emit_f18_626` (`Q = 626`, `max_q <= 625`, `0` Hmr)
// ---------------------------------------------------------------------------

pub fn emit_f18_626_cfg(
    out: &mut dyn FnMut(Row),
    y_cl: usize,
    v_cl: usize,
    g_diag: usize,
    m_in: usize,
    b_in: usize,
    top_w: usize,
) {
    emit_f18_626_ex(out, y_cl, v_cl, g_diag, m_in, b_in, top_w, 0, 0, 0, 0);
}

/// Exchange-capable `Q = 625` `F18_626` (`max_q <= 624`) with continuous per-block/per-wire `mcx_mbu` (`+1` raw op/CCX),
/// `add_mbu_bit0` (`add_gidney_levels == 1`, `+1` raw op/CCX vs zslice), and `add_mbu_gidney` (`>= 2`) on `SCAN_MBU_BIT`.
#[allow(clippy::too_many_arguments)]
pub fn emit_f18_626_ex(
    out: &mut dyn FnMut(Row),
    y_cl: usize,
    v_cl: usize,
    g_diag: usize,
    m_in: usize,
    b_in: usize,
    top_w: usize,
    mcx_mbu_cap: usize,
    mcx_mbu_slices: usize,
    add_gidney_levels: usize,
    add_mbu_slices: usize,
) {
    emit_f18_ex_inner(
        out, y_cl, v_cl, g_diag, m_in, b_in, top_w,
        mcx_mbu_cap, mcx_mbu_slices, add_gidney_levels, add_mbu_slices, 625,
    );
}

/// Exchange-capable `Q = 624` `F18_624` (`max_q <= 623`, `pool = 111`, `y41/v58/g13` -> `sp_y = 84`, `sp_v = 26`).
#[allow(clippy::too_many_arguments)]
pub fn emit_f18_624_ex(
    out: &mut dyn FnMut(Row),
    y_cl: usize,
    v_cl: usize,
    g_diag: usize,
    m_in: usize,
    b_in: usize,
    top_w: usize,
    mcx_mbu_cap: usize,
    mcx_mbu_slices: usize,
    add_gidney_levels: usize,
    add_mbu_slices: usize,
) {
    emit_f18_ex_inner(
        out, y_cl, v_cl, g_diag, m_in, b_in, top_w,
        mcx_mbu_cap, mcx_mbu_slices, add_gidney_levels, add_mbu_slices, 624,
    );
}

/// `Q = 623` Route 3 (`max_q <= 622`, `e_big = 19`, `p_lo = 512..621`, `sig = 621`, `out_19 = 128..147`, `0` scratch lost!) `F18_623`.
#[allow(clippy::too_many_arguments)]
pub fn emit_f18_623_ex(
    out: &mut dyn FnMut(Row),
    y_cl: usize,
    v_cl: usize,
    g_diag: usize,
    m_in: usize,
    b_in: usize,
    top_w: usize,
    mcx_mbu_cap: usize,
    mcx_mbu_slices: usize,
    add_gidney_levels: usize,
    add_mbu_slices: usize,
) {
    emit_f18_ex_inner(
        out, y_cl, v_cl, g_diag, m_in, b_in, top_w,
        mcx_mbu_cap, mcx_mbu_slices, add_gidney_levels, add_mbu_slices, 623,
    );
}

#[allow(clippy::too_many_arguments)]
pub fn emit_f18_621_ex(
    out: &mut dyn FnMut(Row),
    y_cl: usize,
    v_cl: usize,
    g_diag: usize,
    m_in: usize,
    b_in: usize,
    top_w: usize,
    mcx_mbu_cap: usize,
    mcx_mbu_slices: usize,
    add_gidney_levels: usize,
    add_mbu_slices: usize,
) {
    emit_f18_ex_inner(
        out, y_cl, v_cl, g_diag, m_in, b_in, top_w,
        mcx_mbu_cap, mcx_mbu_slices, add_gidney_levels, add_mbu_slices, 621,
    );
}

#[allow(clippy::too_many_arguments)]
pub fn emit_f18_620_ex(
    out: &mut dyn FnMut(Row),
    y_cl: usize,
    v_cl: usize,
    g_diag: usize,
    m_in: usize,
    b_in: usize,
    top_w: usize,
    mcx_mbu_cap: usize,
    mcx_mbu_slices: usize,
    add_gidney_levels: usize,
    add_mbu_slices: usize,
) {
    emit_f18_ex_inner(
        out, y_cl, v_cl, g_diag, m_in, b_in, top_w,
        mcx_mbu_cap, mcx_mbu_slices, add_gidney_levels, add_mbu_slices, 620,
    );
}

#[allow(clippy::too_many_arguments)]
pub fn emit_f18_619_ex(
    out: &mut dyn FnMut(Row),
    y_cl: usize,
    v_cl: usize,
    g_diag: usize,
    m_in: usize,
    b_in: usize,
    top_w: usize,
    mcx_mbu_cap: usize,
    mcx_mbu_slices: usize,
    add_gidney_levels: usize,
    add_mbu_slices: usize,
) {
    emit_f18_ex_inner(
        out, y_cl, v_cl, g_diag, m_in, b_in, top_w,
        mcx_mbu_cap, mcx_mbu_slices, add_gidney_levels, add_mbu_slices, 619,
    );
}

/// Default-on lever switch for `LEVER_SCAN_ASYM_BY_BV` on `F18`:
/// `0` = stock `rolling_v4`, `1` = `ASYM By=40 Bv=42 unsgn+Yctr` (default-on, `0/20k` `LAM=0.00`),
/// `2` = `ASYM By=39 Bv=41 SGN+Yctr` (`3/20k` `LAM=1.35`), `3` = `ASYM By=38 Bv=40 unsgn+Yctr` (`m=32`),
/// `4` = Pillar A3 `quad_step_pair` (`By=42 Bv=42`, A/B baseline).
pub static DEV_F18_ASYM_MODE: std::sync::atomic::AtomicU8 = std::sync::atomic::AtomicU8::new(1);

/// Wave 6 lever switch for exact reversible `k`-centering (`t = k - 2^{e_big-1}`) on `F18`:
/// `0` = uncentered (`Y_0`), `1` = centered (`Y(2^{e-1})` via zero-gate RNS `PreAdd` + 3-op `k_cent_blk`),
/// `2` = deliberate break control (shifts RNS `Y` to `k = 2^{e-1}` WITHOUT `k_cent_blk` — must fail value!).
pub static DEV_F18_KCENTER: std::sync::atomic::AtomicU8 = std::sync::atomic::AtomicU8::new(1);

#[allow(clippy::too_many_arguments)]
fn emit_f18_ex_inner(
    out: &mut dyn FnMut(Row),
    y_cl: usize,
    v_cl: usize,
    g_diag: usize,
    m_in: usize,
    b_in: usize,
    top_w: usize,
    mcx_mbu_cap: usize,
    mcx_mbu_slices: usize,
    add_gidney_levels: usize,
    add_mbu_slices: usize,
    width: usize,
) {
    let q623 = width == 623;
    let e_big = super::bigscan_e1_fp17_626::m6_e_big(if q623 { 19usize } else { 18usize });
    let n_lo = 128 - e_big;
    assert!(m_in == 32 || m_in == 64, "m_in must be 32 or 64");
    // `M6_F18_CTR=5` keeps the validated 15-bit `y_top` counter geometry at e=20 (count every 32 steps).
    let ctr_ov = M6_F18_CTR_TLS.with(|c| c.get());
    let ctr_lo_n: usize = if ctr_ov != 0 {
        ctr_ov
    } else {
        std::env::var("M6_F18_CTR").ok().and_then(|x| x.parse().ok()).unwrap_or(F18_CTR_LO)
    };
    assert!((4..=5).contains(&ctr_lo_n));
    let y_top_n = e_big - ctr_lo_n; // 15 (Q=623) or 14 (Q=624/625)
    let y_pool_n = y_cl - y_top_n;
    let y_dirty = 80 - y_cl;
    let v_dirty = 80 - v_cl;
    assert!(g_diag <= v_dirty, "g_diag exceeds v_dirty");

    let mut vm = Vm::new(out, 0);
    // `M6B_STOP=k` returns right after phase k (diagnostics only; unset = full emission).
    let m6b_stop: usize = std::env::var("M6B_STOP").ok().and_then(|x| x.parse().ok()).unwrap_or(99);
    // Asym r_full width (`M6B_RW`), see bigscan_e1_fp17_626::m6b_rw.
    let r_w = super::bigscan_e1_fp17_626::m6b_rw();
    let max_dirty = if r_w == 128 { 64usize } else { r_w.saturating_sub(64) };
    assert!(y_dirty + v_dirty <= max_dirty, "dirty registers {} exceed r_full headroom {}", y_dirty + v_dirty, max_dirty);
    let pool_w = if width == 619 { 106 } else if width == 620 { 107 } else if width == 621 { 108 } else { 109 };
    let sig_asym: u16 = if width == 619 { 618 } else if width == 620 { 619 } else if width == 621 { 620 } else { 621 };
    let lower: u16 = if r_w == 128 { 256 } else { (r_w + e_big + pool_w) as u16 };
    let n_lo = if r_w == 128 { n_lo } else { sig_asym as usize - lower as usize - 256 };
    let r_full: Vec<u16> = (0..r_w as u16).collect();
    let y_full: Vec<u16> = (lower..lower + 256).collect();
    let p_lo: Vec<u16> = (lower + 256..lower + 256 + n_lo as u16).collect();
    let sig: u16 = if r_w != 128 { sig_asym } else if q623 { 621 } else { 622 };
    let rb = r_w as u16;

    let ctr_lo: Vec<u16> = (rb..rb + ctr_lo_n as u16).collect();
    let y_top: Vec<u16> = (rb + ctr_lo_n as u16..rb + e_big as u16).collect();
    let pool: Vec<u16> = if r_w != 128 { (rb + e_big as u16..lower).collect() } else { match width {
        623 => (128 + e_big as u16..256).chain([622u16]).collect(),
        624 => (128 + e_big as u16..256).chain([623u16]).collect(),
        _ => (128 + e_big as u16..256).chain([623u16, 624]).collect(),
    } };
    assert_eq!(pool.len(), if r_w != 128 { pool_w } else { (match width { 623 => 129, 624 => 129, _ => 130 }) - e_big });

    let mut y_clean = Vec::with_capacity(y_cl);
    y_clean.extend_from_slice(&pool[0..y_pool_n]);
    y_clean.extend_from_slice(&y_top);
    let sp_y = &pool[y_pool_n..];
    let v_clean = &pool[y_pool_n..y_pool_n + v_cl];
    let sp_v = &pool[y_pool_n + v_cl..];
    assert!(sp_v.len() >= 25, "sp_v={} < 25", sp_v.len());

    let y_reg: Vec<u16> = (0..y_dirty as u16)
        .chain(y_clean.iter().copied())
        .collect();
    let v_reg: Vec<u16> = (y_dirty as u16..(y_dirty + v_dirty) as u16)
        .chain(v_clean.iter().copied())
        .collect();
    let v_acc_diag: Vec<u16> = ((y_dirty + v_dirty - g_diag) as u16..(y_dirty + v_dirty) as u16)
        .chain(v_clean.iter().copied())
        .collect();
    assert_eq!(y_reg.len(), 80);
    assert_eq!(v_reg.len(), 80);
    assert_eq!(v_acc_diag.len(), g_diag + v_cl);

    let a_80 = &y_full[176..256]; // 432..512
    let mut a_half80 = Vec::with_capacity(80);
    a_half80.extend_from_slice(&y_full[177..256]);
    a_half80.push(y_full[0]); // 256

    // Phase-specific strictly disjoint dirty pads:
    let pad_p = &p_lo[0..80]; // 512..592 (untouched by RNS V!)
    let mut pad_a256 = Vec::with_capacity(247);
    pad_a256.extend_from_slice(&r_full); // 128
    pad_a256.extend_from_slice(&p_lo); // 109 (Q=623) or 110 (Q=624)
    pad_a256.push(sig); // 1
    pad_a256.extend_from_slice(&v_clean[0..118 - n_lo]); // -> 247 >= 241
    let pad_diag: Vec<u16> = if r_w == 128 { (64..128).collect() } else { ((y_dirty + v_dirty) as u16..rb).collect() }; // production: 64..128 (byte-identical); asym: >= 64 bits (r_w - 60) disjoint from y_dirty, v_dirty, p_lo, y_full, clean
    let pad_sweep: Vec<u16> = (lower + 1..lower + 129).collect(); // 128 bits inside y_full[1..129], disjoint from a_80 & a_half80!

    // Build-time RNS prime metadata (`primes_v` is exact 78-prime prefix of `primes_y`!):
    let (p85_scaled, primes_y) = rns_prime_meta(85, 2 * n_lo);
    let (p78_scaled, primes_v) = rns_prime_meta(78, n_lo);

    // Classical setup in `Cl[2]` (`25200..51700`), caching ALL per-prime residues & expansions ONCE!
    let mut cl = Cl::new(25200, 51700);
    let cl_start = cl.next;
    let a_cl: Vec<u16> = (0..256).collect();
    let b_cl: Vec<u16> = (256..512).collect();

    let use_cache = super::cl::cl_shared_cache_enabled();
    let (c1, c2, c3, _inv_2b, neg_shift, inv_4b) = if use_cache {
        let a2_c = super::cl::cl_cache_vec(super::cl::CL_CACHE_A2, 256);
        let c1_t = cl.mul_small(&mut |g| vm.rec(g), &a_cl, &Big::from_u64(3));
        super::cl::cl_cache_store(&mut |g| vm.rec(g), super::cl::CL_CACHE_C1, &c1_t);
        cl.release(&mut |g| vm.rec(g), cl_start);
        let c1 = super::cl::cl_cache_vec(super::cl::CL_CACHE_C1, 256);

        let c2_t = cl.mul_small(&mut |g| vm.rec(g), &b_cl, &Big::from_u64(2));
        super::cl::cl_cache_store(&mut |g| vm.rec(g), super::cl::CL_CACHE_C2, &c2_t);
        cl.release(&mut |g| vm.rec(g), cl_start);
        let c2 = super::cl::cl_cache_vec(super::cl::CL_CACHE_C2, 256);

        let c3_t = cl.mul_small(&mut |g| vm.rec(g), &a2_c, &Big::from_u64(3));
        super::cl::cl_cache_store(&mut |g| vm.rec(g), super::cl::CL_CACHE_C3, &c3_t);
        cl.release(&mut |g| vm.rec(g), cl_start);
        let c3 = super::cl::cl_cache_vec(super::cl::CL_CACHE_C3, 256);

        let inv_t = cl.inverse(&mut |g| vm.rec(g), &c2);
        super::cl::cl_cache_store(&mut |g| vm.rec(g), super::cl::CL_CACHE_INV2B, &inv_t);
        if super::cl::cl_shared_cache_break_code() == 2 {
            vm.rec([3, super::cl::CL_CACHE_INV2B, NONE, NONE]);
        }
        cl.release(&mut |g| vm.rec(g), cl_start);
        let inv_2b = super::cl::cl_cache_vec(super::cl::CL_CACHE_INV2B, 256);

        let sh_t = cl.mulp(&mut |g| vm.rec(g), &c3, &inv_2b);
        let nsh_t = cl.negp(&mut |g| vm.rec(g), &sh_t);
        super::cl::cl_cache_store(&mut |g| vm.rec(g), super::cl::CL_CACHE_NEG_SHIFT, &nsh_t);
        cl.release(&mut |g| vm.rec(g), cl_start);
        let neg_shift = super::cl::cl_cache_vec(super::cl::CL_CACHE_NEG_SHIFT, 256);

        let inv4_t = cl.halve_p(&mut |g| vm.rec(g), &inv_2b);
        super::cl::cl_cache_store(&mut |g| vm.rec(g), super::cl::CL_CACHE_INV4B, &inv4_t);
        cl.release(&mut |g| vm.rec(g), cl_start);
        let inv_4b = super::cl::cl_cache_vec(super::cl::CL_CACHE_INV4B, 256);
        (c1, c2, c3, inv_2b, neg_shift, inv_4b)
    } else {
        let c1 = cl.mul_small(&mut |g| vm.rec(g), &a_cl, &Big::from_u64(3));
        let c1 = cl.keep(&mut |g| vm.rec(g), cl_start, &c1);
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
        let shift = cl.mulp(&mut |g| vm.rec(g), &c3, &inv_2b);
        let neg_shift = cl.negp(&mut |g| vm.rec(g), &shift);
        let neg_shift = cl.keep(&mut |g| vm.rec(g), m4, &neg_shift);
        let m5 = cl.next;
        let inv_4b = cl.mul_constp(&mut |g| vm.rec(g), &inv_2b, &pow2_neg_mod_p(1));
        let inv_4b = cl.keep(&mut |g| vm.rec(g), m5, &inv_4b);
        (c1, c2, c3, inv_2b, neg_shift, inv_4b)
    };
    let m6 = cl.next;
    let r_ky = cl.mul_constp(&mut |g| vm.rec(g), &inv_4b, &p85_scaled);
    let r_ky = cl.keep(&mut |g| vm.rec(g), m6, &r_ky);
    let m7 = cl.next;
    let r_kv = cl.mul_constp(&mut |g| vm.rec(g), &inv_4b, &p78_scaled);
    let r_kv = cl.keep(&mut |g| vm.rec(g), m7, &r_kv);

    // Cache `r1, r2, r3, exp_y` (all 85 primes) and `exp_v` (first 78 primes) ONCE in `Cl[2]`!
    let mut cache: Vec<PrimeCache> = Vec::with_capacity(primes_y.len());
    for (idx, &(l, k_bits, g_y)) in primes_y.iter().enumerate() {
        let (r1, r2, r3) = if use_cache {
            let mr = cl.next;
            let cbase = super::cl::CL_CACHE_R123 + (idx as u16) * 30;
            let r1_t = cl.residue(&mut |g| vm.rec(g), &c1, l as u64, k_bits);
            super::cl::cl_cache_store(&mut |g| vm.rec(g), cbase, &r1_t);
            if k_bits < 10 { vm.rec([4, cbase + 9, NONE, NONE]); }
            cl.release(&mut |g| vm.rec(g), mr);
            let r2_t = cl.residue(&mut |g| vm.rec(g), &c2, l as u64, k_bits);
            super::cl::cl_cache_store(&mut |g| vm.rec(g), cbase + 10, &r2_t);
            if k_bits < 10 { vm.rec([4, cbase + 19, NONE, NONE]); }
            cl.release(&mut |g| vm.rec(g), mr);
            let r3_t = cl.residue(&mut |g| vm.rec(g), &c3, l as u64, k_bits);
            super::cl::cl_cache_store(&mut |g| vm.rec(g), cbase + 20, &r3_t);
            if k_bits < 10 { vm.rec([4, cbase + 29, NONE, NONE]); }
            cl.release(&mut |g| vm.rec(g), mr);
            (
                super::cl::cl_cache_r123_slice(idx, 0, k_bits),
                super::cl::cl_cache_r123_slice(idx, 1, k_bits),
                super::cl::cl_cache_r123_slice(idx, 2, k_bits),
            )
        } else {
            let mr1 = cl.next;
            let r1 = cl.residue(&mut |g| vm.rec(g), &c1, l as u64, k_bits);
            let r1 = cl.keep(&mut |g| vm.rec(g), mr1, &r1);
            let mr2 = cl.next;
            let r2 = cl.residue(&mut |g| vm.rec(g), &c2, l as u64, k_bits);
            let r2 = cl.keep(&mut |g| vm.rec(g), mr2, &r2);
            let mr3 = cl.next;
            let r3 = cl.residue(&mut |g| vm.rec(g), &c3, l as u64, k_bits);
            let r3 = cl.keep(&mut |g| vm.rec(g), mr3, &r3);
            (r1, r2, r3)
        };
        let mey = cl.next;
        let uy = cl.residue(&mut |g| vm.rec(g), &r_ky, l as u64, k_bits);
        let cy = cl.mul_const_small(&mut |g| vm.rec(g), &uy, g_y, l as u64, k_bits);
        let exp_y = cl.expansion_small(&mut |g| vm.rec(g), &cy, l as u64, k_bits, y_cl + k_bits);
        let exp_y = cl.keep(&mut |g| vm.rec(g), mey, &exp_y);
        let exp_v = if idx < primes_v.len() {
            let (lv, kv, g_v) = primes_v[idx];
            assert_eq!((lv, kv), (l, k_bits));
            let mev = cl.next;
            let uv = cl.residue(&mut |g| vm.rec(g), &r_kv, l as u64, k_bits);
            let cv = cl.mul_const_small(&mut |g| vm.rec(g), &uv, g_v, l as u64, k_bits);
            let ev = cl.expansion_small(&mut |g| vm.rec(g), &cv, l as u64, k_bits, v_cl + k_bits);
            cl.keep(&mut |g| vm.rec(g), mev, &ev)
        } else {
            Vec::new()
        };
        cache.push(PrimeCache { r1, r2, r3, exp_y, exp_v });
    }
    let cl_mark = cl.next;

    let neg_shift_ids: Vec<u32> = neg_shift.iter().map(|&b| b as u32 + 2).collect();

    // 1. 85-prime RNS Y (`kind = 2`) into `y_clean` (forward loans idle `ctr_lo` when `DEV_F18_RNSY_W2 != 0`):
    let kcent_mode = DEV_F18_KCENTER.load(std::sync::atomic::Ordering::Relaxed);
    let kcent_exp = if kcent_mode != 0 { Some(n_lo + e_big - 1) } else { None };
    let sp_y_fwd_vec: Vec<u16>;
    let sp_y_use: &[u16] = if DEV_F18_RNSY_W2.load(std::sync::atomic::Ordering::Relaxed) != 0 {
        sp_y_fwd_vec = [sp_y, &ctr_lo[..]].concat();
        &sp_y_fwd_vec
    } else {
        sp_y
    };
    emit_f18_rns_y(
        &mut vm, &mut cl, cl_mark, &primes_y, &cache,
        &y_clean, sp_y_use, &r_full, &y_full, &p_lo, sig, false, kcent_exp,
    );
    if m6b_stop <= 1 { return; }

    // Forward-only widened scratch pool (`sp_v ++ ctr_lo` = 30 clean `|0>` qubits before the sweep!):
    // `ctr_lo` (`128..132`) is clean `|0>` during forward RNS_V & diag_V (and untouched by `v_clean`, `v_acc_diag`, `r_full`, `y_full`, `p_lo`, `sig`, `pad_p`, `pad_diag`),
    // returning cleanly to `|0>` before the sweep writes output bits `|v_1|[110..114]` into `ctr_lo`.
    let mut sp_v_fwd = Vec::with_capacity(sp_v.len() + ctr_lo.len());
    sp_v_fwd.extend_from_slice(sp_v);
    sp_v_fwd.extend_from_slice(&ctr_lo);

    // 2. 78-prime tight-pool Half-Horner RNS V (`kind = 6`) into `v_clean` (forward uses 30 clean lanes!):
    emit_f18_rns_v(
        &mut vm, &mut cl, cl_mark, &primes_v, &cache,
        v_clean, &sp_v_fwd, &r_full, &y_full, sig, pad_p, false,
    );
    if m6b_stop <= 2 { return; }

    // 3. In-place `y_full <- A = (lam - 3a^2 / (2b)) mod p`:
    vm.cap_begin();
    emit_add_const_mod_p_256(&mut vm, &y_full, &neg_shift_ids, sp_v, &pad_a256);
    let lam_to_a_blk = vm.cap_end();
    vm.play(&lam_to_a_blk, false);
    if m6b_stop <= 3 { return; }

    // 4. Exact diagonal popcount `diag V = 2^{-110} v_0 A` into `[guard(g_diag), v_clean]` (forward uses 30 clean lanes!):
    emit_f18_diag_v(&mut vm, &v_acc_diag, &p_lo, &y_full, &sp_v_fwd, &pad_diag, false);
    if m6b_stop <= 4 { return; }

    // 5. Centering (`y_reg -= hw + 2^{y_dirty-1}`, `v_reg -= 2^{v_dirty-1}`, `v_reg += a_half80`):
    let z = sp_v[0];
    let hit = sp_v[1];
    let clean_pad = &sp_v[2..]; // len >= 24 (26 for y41/v58)
    let hw_exp = 80 - top_w - 1;
    let yc_exp = y_dirty - 1;
    let y_diff = hw_exp - yc_exp;
    assert!(y_diff + 2 <= clean_pad.len());

    vm.cap_begin();
    {
        let tmp = &clean_pad[0..y_diff + 1];
        let zk = clean_pad[y_diff + 1];
        vm.x(tmp[0]);
        vm.x(tmp[y_diff]);
        sub_shifted(&mut vm, &y_reg, tmp, yc_exp, &pad_sweep, zk);
        vm.x(tmp[0]);
        vm.x(tmp[y_diff]);
        vm.x(tmp[0]);
        sub_shifted(&mut vm, &v_reg, &tmp[..1], v_dirty - 1, &pad_sweep, zk);
        vm.x(tmp[0]);
        vm.add(&a_half80, &v_reg, zk, -1, -1);
    }
    let center_blk = vm.cap_end();
    vm.play(&center_blk, false);
    if m6b_stop <= 5 { return; }

    // 5b. Exact reversible `k`-centering (`t = k - 2^{e_big-1}`): unwinds `y_reg` from `k = H` back to `k = 0`!
    vm.cap_begin();
    if kcent_mode == 1 {
        let h_sh = e_big - 1;
        vm.sub(&v_reg[..80 - h_sh], &y_reg[h_sh..80], z, -1, -1);
        vm.sub(&a_80[..80 - (2 * h_sh - 1)], &y_reg[2 * h_sh - 1..80], z, -1, -1);
        vm.add(&a_80[..80 - (h_sh - 1)], &y_reg[h_sh - 1..80], z, -1, -1);
    }
    let k_cent_blk = vm.cap_end();
    vm.play(&k_cent_blk, false);

    // 6. 80-bit blocked centered quadratic sweep (`(2^18 / m_in)` blocks x `m_in` steps, `0` Hmr):
    let sh_in = 80 - b_in;
    let y_hi = &y_reg[sh_in..80];
    let v_hi = &v_reg[sh_in..80];
    let a_hi = &a_80[sh_in..80];
    let v_lo = &v_reg[0..sh_in];
    let a_lo = &a_80[0..sh_in];
    let top = &y_reg[80 - top_w..80];
    let n_blocks = (1usize << e_big) / m_in;
    let (sh_m, sh_hm, sh_yoff) = if m_in == 32 { (5, 4, 6) } else { (6, 5, 8) };

    let sb = super::cuts_scans::SCAN_MBU_BIT;
    let mbu_n = mcx_mbu_cap.min(clean_pad.len());
    let hmr_anc = &clean_pad[..mbu_n];
    let ccx_anc = &clean_pad[mbu_n..];
    let mut add_anc: Vec<u16> = Vec::with_capacity(1 + clean_pad.len());
    add_anc.push(z);
    add_anc.extend_from_slice(clean_pad);
    let add_lvl = add_gidney_levels.min(add_anc.len());

    let asym_mode = if add_mbu_slices == 0 && add_gidney_levels == 0 && (42..=44).contains(&b_in) && clean_pad.len() >= 18 {
        DEV_F18_ASYM_MODE.load(std::sync::atomic::Ordering::Relaxed)
    } else {
        0
    };
    let (use_asym, base_bv, base_by, base_sgn, use_qsp) = match asym_mode {
        1 => (true, b_in, b_in - 2, false, false),
        2 => (true, b_in - 1, b_in - 3, true, false),
        3 => (true, b_in - 2, b_in - 4, false, false),
        4 => (false, b_in, b_in, false, true),
        _ => (false, b_in, b_in, false, false),
    };
    let (use_asym_v2, asym_bv, asym_by, asym_sgn, asym_p5) = if use_asym && asym_mode == 1 {
        super::scan_compress_lab::resolve_asym_v2_margin(base_bv, base_by, base_sgn, y_cl.saturating_sub(top_w))
    } else {
        (false, base_bv, base_by, base_sgn, false)
    };
    let asym_dv = asym_bv.saturating_sub(asym_by);

    if use_asym {
        let mut cb = |r: Row| match r[0] {
            6 => vm.x(r[1]),
            8 => vm.cx(r[1], r[2]),
            13 => vm.ccx(r[1], r[2], r[3]),
            _ => unreachable!(),
        };
        let mut lvm = super::scan_compress_lab::LabVm::new(&mut cb);
        if use_asym_v2 {
            super::scan_compress_lab::emit_asym_pre_shift_dv(
                &mut lvm, &y_reg, &v_reg, a_80, asym_bv, asym_dv, sh_m, clean_pad, &pad_sweep, z, asym_sgn, true, false,
            );
        } else {
            super::scan_compress_lab::emit_asym_pre_shift(
                &mut lvm, &y_reg, &v_reg, a_80, asym_bv, sh_m, clean_pad, &pad_sweep, z, asym_sgn, true, false,
            );
        }
    } else {
        add_shifted_clean_pad(&mut vm, &v_reg, a_lo, sh_hm, clean_pad, &pad_sweep, z);
        sub_shifted_clean_pad(&mut vm, &y_reg, a_lo, sh_yoff, clean_pad, &pad_sweep, z);
    }

    for g in 0usize..n_blocks {
        let (h_anc, c_anc) = if g < mcx_mbu_slices && mbu_n > 0 {
            (hmr_anc, ccx_anc)
        } else {
            (&[][..], clean_pad)
        };
        if use_asym {
            let use_mcx_mbu = g < mcx_mbu_slices && mbu_n > 0;
            let (use_roll, reserve, roll_km, roll_brw) = super::scan_compress_lab::resolve_asym_rolling_cfg(
                use_asym_v2, asym_p5, use_mcx_mbu, asym_bv, asym_dv, m_in, clean_pad.len(),
            );
            let p_asym = clean_pad[clean_pad.len() - 1];
            let d0_asym = clean_pad[clean_pad.len() - 2];
            let roll_work = &clean_pad[clean_pad.len() - reserve..];
            let cmask = (1usize << ctr_lo_n) - 1;
            let y_hi_a = &y_reg[80 - asym_by..80];
            let v_hi_a = &v_reg[80 - asym_bv..80];
            let a_hi_a = &a_80[80 - asym_bv..80];
            for j in 0usize..m_in {
                let k = g * m_in + j;
                let avail = if j != 0 { &clean_pad[..clean_pad.len() - reserve] } else { clean_pad };
                let count = (k & cmask) == cmask;
                if count && use_roll && roll_brw > 0 && j != 0 && top.len() > y_top_n {
                    assert!((j & 3) == 3);
                    let brw_d = roll_brw >= 2;
                    {
                        let mut cb = |r: Row| match r[0] { 6 => vm.x(r[1]), 8 => vm.cx(r[1], r[2]), 13 => vm.ccx(r[1], r[2], r[3]), _ => unreachable!() };
                        let mut lvm = super::scan_compress_lab::LabVm::new(&mut cb);
                        super::scan_compress_lab::asym_rolling_borrow_e5(&mut lvm, v_hi_a, a_hi_a, z, roll_work, brw_d, false);
                    }
                    let mut hc = Vec::with_capacity(avail.len() + roll_brw);
                    hc.extend_from_slice(avail);
                    hc.push(a_hi_a[2]);
                    if brw_d { hc.push(roll_work[6]); }
                    vm.hit_dec(top, y_top_n, hit, z, &hc, sb);
                    {
                        let mut cb = |r: Row| match r[0] { 6 => vm.x(r[1]), 8 => vm.cx(r[1], r[2]), 13 => vm.ccx(r[1], r[2], r[3]), _ => unreachable!() };
                        let mut lvm = super::scan_compress_lab::LabVm::new(&mut cb);
                        super::scan_compress_lab::asym_rolling_borrow_e5(&mut lvm, v_hi_a, a_hi_a, z, roll_work, brw_d, true);
                    }
                } else if count && avail.len() >= 4 && top.len() > y_top_n {
                    vm.hit_dec(top, y_top_n, hit, z, avail, sb);
                } else {
                    let (mcx_h, mcx_c) = if use_mcx_mbu {
                        let hn = mbu_n.min(avail.len());
                        (&avail[..hn], &avail[hn..])
                    } else {
                        (&[][..], avail)
                    };
                    vm.mcx_clean_hybrid(top, hit, z, mcx_h, mcx_c, sb);
                    if count {
                        vm.cdec_clean(hit, &y_top, &avail[..y_top_n - 1]);
                    }
                }
                vm.ctr_xor_step(hit, &ctr_lo, k);
                let mut cb = |r: Row| match r[0] {
                    6 => vm.x(r[1]),
                    8 => vm.cx(r[1], r[2]),
                    13 => vm.ccx(r[1], r[2], r[3]),
                    _ => unreachable!(),
                };
                let mut lvm = super::scan_compress_lab::LabVm::new(&mut cb);
                if use_roll {
                    super::scan_compress_lab::scan_step_asym_rolling_v4(
                        &mut lvm, y_hi_a, v_hi_a, a_hi_a, z, roll_work, j, m_in, roll_km,
                    );
                } else if use_asym_v2 {
                    super::scan_compress_lab::scan_step_asym_v2(
                        &mut lvm, y_hi_a, v_hi_a, a_hi_a, z, d0_asym, p_asym, j, m_in, asym_p5,
                    );
                } else {
                    super::scan_compress_lab::scan_step_asym(&mut lvm, y_hi_a, v_hi_a, a_hi_a, z, p_asym, j, m_in);
                }
            }
            let mut cb = |r: Row| match r[0] {
                6 => vm.x(r[1]),
                8 => vm.cx(r[1], r[2]),
                13 => vm.ccx(r[1], r[2], r[3]),
                _ => unreachable!(),
            };
            let mut lvm = super::scan_compress_lab::LabVm::new(&mut cb);
            if use_asym_v2 {
                super::scan_compress_lab::reload_block_asym_v2_frac(
                    &mut lvm, &y_reg, &v_reg, a_80, &[], asym_bv, asym_dv, sh_m, clean_pad, &pad_sweep, z, asym_sgn, asym_p5,
                );
            } else {
                super::scan_compress_lab::reload_block_asym_dv2(
                    &mut lvm, &y_reg, &v_reg, a_80, asym_bv, sh_m, clean_pad, &pad_sweep, z, asym_sgn,
                );
            }
            continue;
        }
        if use_qsp {
            let p = c_anc[c_anc.len() - 2];
            let e = c_anc[c_anc.len() - 1];
            let cmask = (1usize << ctr_lo_n) - 1;
            for j in 0usize..m_in {
                let k = g * m_in + j;
                let mcx_pad = if j != 0 { &c_anc[..c_anc.len() - 2] } else { c_anc };
                let count = (k & cmask) == cmask;
                if count && mcx_pad.len() >= 4 && top.len() > y_top_n {
                    vm.hit_dec(top, y_top_n, hit, z, mcx_pad, sb);
                } else {
                    vm.mcx_clean_hybrid(top, hit, z, &[], mcx_pad, sb);
                    if count {
                        vm.cdec_clean(hit, &y_top, &clean_pad[..y_top_n - 1]);
                    }
                }
                vm.ctr_xor_step(hit, &ctr_lo, k);
                if j == 0 {
                    vm.ccx(a_hi[0], v_hi[0], p);
                    vm.ccx(y_hi[0], v_hi[0], e);
                    vm.cx(e, v_hi[0]);
                    vm.cx(p, v_hi[0]);
                    vm.ccx(a_hi[0], y_hi[0], v_hi[0]);
                    vm.cx(p, a_hi[0]);
                }
                let (cy, cv) = if j & 1 == 0 { (e, p) } else { (v_hi[0], a_hi[0]) };
                vm.scan_pair_top(&y_hi[1..], &v_hi[1..], &a_hi[1..], cy, cv, false, j, m_in);
                vm.cx(cv, cy);
                if j + 1 == m_in {
                    vm.cx(p, a_hi[0]);
                    vm.ccx(a_hi[0], y_hi[0], v_hi[0]);
                    vm.cx(p, v_hi[0]);
                    vm.cx(e, v_hi[0]);
                    vm.ccx(y_hi[0], v_hi[0], e);
                    vm.ccx(a_hi[0], v_hi[0], p);
                }
            }
            vm.reload_y_pair(&y_reg, v_lo, a_lo, sh_m, clean_pad, &pad_sweep, z);
            add_shifted_clean_pad(&mut vm, &v_reg, a_lo, sh_m, clean_pad, &pad_sweep, z);
            continue;
        }
        let use_add = g < add_mbu_slices && add_lvl > 0;
        let opsf = super::walkscan_vm::scan_opsf_kernel_enabled()
            && !use_add && add_lvl < 2 && h_anc.is_empty() && m_in % 4 == 0 && y_hi.len() > top.len();
        let joint = !opsf && m_in == 32 && !use_add && add_lvl==0 && h_anc.is_empty()
            && (23..=24).contains(&c_anc.len()) && y_hi.len()==42 && y_hi.len()>=top.len()+4;
        let stable=joint && c_anc.len()==24 && (mbu_n==0 || mcx_mbu_slices==0) && add_lvl==0;
        if stable && g==0 {vm.stable_start(v_lo,a_lo,clean_pad[0],false);}
        let c_anc=if stable{&c_anc[1..]}else{c_anc};
        for j in 0usize..m_in {
            let k = g * m_in + j;
            // The two-bit cache uses ten tail slots. Keep the counter prefix disjoint.
            let quad = !opsf && !use_add && add_lvl < 2 && h_anc.is_empty()
                && c_anc.len() >= 15 && y_hi.len() > top.len() && m_in % 4 == 0;
            let pair = quad && c_anc.len() >= 20 && y_hi.len() >= top.len() + 2 && m_in % 8 == 0;
            let triple = pair && c_anc.len() >= 20 && y_hi.len() >= top.len() + 3;
            let used = if opsf { if c_anc.len() >= 2 { 2 } else { 0 } } else if triple { 16 } else if pair { 10 } else { 2 };
            let cmask = (1usize << ctr_lo_n) - 1;
            let cstep = (j & cmask) == cmask; // count step (j%16==15 at ctr 4, j%32==31 at ctr 5)
            let mcx_pad = if opsf {
                if j != 0 && used > 0 { &c_anc[..c_anc.len() - used] } else { c_anc }
            } else if joint && j!=0 {
                if c_anc.len()==20 {
                    if j%32==31 { &c_anc[..4] } else { &c_anc[..0] }
                } else if cstep {
                    &c_anc[..c_anc.len()-19]
                } else { &c_anc[..c_anc.len()-22] }
            } else if quad && j!=0 { &c_anc[..c_anc.len()-used] } else { c_anc };
            let enlarged;
            let mcx_pad=if stable && c_anc.len()==23 && cstep {
                // The first cached position product is clear on the counter step.
                enlarged=[mcx_pad,&v_hi[..1]].concat();
                &enlarged[..]
            }else{mcx_pad};
            let count = (k & cmask) == cmask;
            if count && h_anc.is_empty() && mcx_pad.len() >= 4 && top.len() > y_top_n {
                vm.hit_dec(top, y_top_n, hit, z, mcx_pad, sb);
            } else {
                vm.mcx_clean_hybrid(top, hit, z, h_anc, mcx_pad, sb);
                if count {
                    if (pair || opsf) && mcx_pad.len() < y_top_n - 2 {
                        vm.quad_dec2(hit, &y_top, mcx_pad, z);
                    } else {
                        vm.cdec_clean(hit, &y_top, &clean_pad[..y_top_n - 1]);
                    }
                }
            }
            vm.ctr_xor_step(hit, &ctr_lo, k);
            if opsf {
                if c_anc.len() >= 2 {
                    vm.quad_step_pair(y_hi, v_hi, a_hi, c_anc, j, m_in);
                } else {
                    vm.scan_pair_b(y_hi, v_hi, a_hi, z, j, m_in);
                }
            } else if triple && y_hi.len() >= top.len() + 4 {
                vm.rolling_v4(y_hi, v_hi, a_hi, c_anc, j, m_in, joint);
            } else if triple {
                vm.vel_step3(y_hi, v_hi, a_hi, c_anc, j, m_in);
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
            vm.stable_end(&y_reg,&v_reg,a_lo,a_hi,clean_pad,z);
        }else if joint {
            vm.scan_joint_end(&y_reg,&v_reg,a_lo,a_hi,sh_m,4,clean_pad,z);
        } else {
            vm.reload_y_pair(&y_reg, v_lo, a_lo, sh_m, clean_pad, &pad_sweep, z);
            add_shifted_clean_pad(&mut vm, &v_reg, a_lo, sh_m, clean_pad, &pad_sweep, z);
        }
        if stable && g+1==n_blocks {vm.stable_start(v_lo,a_lo,clean_pad[0],true);}
    }
    vm.ctr_xor_finish(&ctr_lo);

    if use_asym {
        let mut cb = |r: Row| match r[0] {
            6 => vm.x(r[1]),
            8 => vm.cx(r[1], r[2]),
            13 => vm.ccx(r[1], r[2], r[3]),
            _ => unreachable!(),
        };
        let mut lvm = super::scan_compress_lab::LabVm::new(&mut cb);
        if use_asym_v2 {
            super::scan_compress_lab::emit_asym_pre_shift_dv(
                &mut lvm, &y_reg, &v_reg, a_80, asym_bv, asym_dv, sh_m, clean_pad, &pad_sweep, z, asym_sgn, true, true,
            );
        } else {
            super::scan_compress_lab::emit_asym_pre_shift(
                &mut lvm, &y_reg, &v_reg, a_80, asym_bv, sh_m, clean_pad, &pad_sweep, z, asym_sgn, true, true,
            );
        }
    } else {
        sub_shifted_clean_pad(&mut vm, &v_reg, a_lo, sh_hm, clean_pad, &pad_sweep, z);
        add_shifted_clean_pad(&mut vm, &y_reg, a_lo, sh_yoff, clean_pad, &pad_sweep, z);
    }
    if m6b_stop <= 6 { return; }

    // 7. Exact 4-step mod-2^80 unwind (`N = 2^e_big`):
    vm.x(hit);
    vm.sub(&a_80[..80 - e_big], &v_reg[e_big..80], z, -1, -1);
    vm.sub(&v_reg[..80 - e_big], &y_reg[e_big..80], z, -1, -1);
    vm.sub(&a_80[..80 - (2 * e_big - 1)], &y_reg[2 * e_big - 1..80], z, -1, -1);
    vm.add(&a_80[..80 - (e_big - 1)], &y_reg[e_big - 1..80], z, -1, -1);
    if m6b_stop <= 7 { return; }

    // 8. Reverse uncomputation (`k_cent -> center -> diag V -> A->lam -> RNS V -> RNS Y`):
    vm.play(&k_cent_blk, true);
    vm.play(&center_blk, true);
    emit_f18_diag_v(&mut vm, &v_acc_diag, &p_lo, &y_full, sp_v, &pad_diag, true);
    vm.play(&lam_to_a_blk, true);
    emit_f18_rns_v(
        &mut vm, &mut cl, cl_mark, &primes_v, &cache,
        v_clean, sp_v, &r_full, &y_full, sig, pad_p, true,
    );
    emit_f18_rns_y(
        &mut vm, &mut cl, cl_mark, &primes_y, &cache,
        &y_clean, sp_y, &r_full, &y_full, &p_lo, sig, true, kcent_exp,
    );
    if m6b_stop <= 8 { return; }

    // 9. Release ALL `Cl[2]` bits back to `25200` and repay + clear `e_big` erase bits:
    cl.release(&mut |g| vm.rec(g), 25200);
    if (mbu_n > 0 && mcx_mbu_slices > 0) || add_lvl >= 2 || (add_lvl == 1 && add_mbu_slices > 0) {
        vm.rec([4, sb, NONE, NONE]);
    }
    let m6_bits = m6_erase_bits_f18(e_big);
    let erase_bits: &[u16] = if super::bigscan_e1_fp17_626::m6_e_big_overridden() { &m6_bits } else if q623 { &F18_ERASE_BITS_623 } else { &F18_ERASE_BITS_626 };
    for (j, &b) in erase_bits.iter().enumerate() {
        vm.rec([7, rb + j as u16, b, NONE]);
        vm.rec([4, b, NONE, NONE]);
    }
}

thread_local! {
    static M6_F18_CTR_TLS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// Thread-local override for F18 low counter width (`0` = fall back to `M6_F18_CTR` / default 4).
pub fn set_m6_f18_ctr_tls(v: usize) {
    M6_F18_CTR_TLS.with(|c| c.set(v));
}

/// Public entry point for clean-room `Q = 626` `F18_626` (`max_q <= 625`, `0` Hmr).
pub fn emit_f18_626(out: &mut dyn FnMut(Row)) {
    emit_f18_626_cfg(out, F18_Y_CL, F18_V_CL, F18_G_DIAG, F18_M_IN, F18_B_IN, F18_TOP_W);
}

/// Erase-bit slots for `e_big` in 18..=20 (e=20 adds free gap bit 64037).
pub fn m6_erase_bits_f18(e_big: usize) -> Vec<u16> {
    match e_big {
        18 => F18_ERASE_BITS_626.to_vec(),
        19 => F18_ERASE_BITS_623.to_vec(),
        20 => { let mut v = vec![64037u16]; v.extend_from_slice(&F18_ERASE_BITS_623); v }
        _ => panic!("e_big"),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::point_add::{cuts, cuts_628_wire, post_pass, row_a_post, row_to_op};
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
        a.add_mod(p - b, p)
    }

    fn mod_mul(a: U256, b: U256, p: U256) -> U256 {
        a.mul_mod(b, p)
    }

    fn mod_inv(a: U256, p: U256) -> U256 {
        let mut r = U256::from(1);
        let mut base = a;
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

    fn half_gcd_128(x: U256, p: U256) -> (U256, U256, bool) { half_gcd_lim(x, p, 128) }
    fn half_gcd_lim(x: U256, p: U256, lim_bits: usize) -> (U256, U256, bool) {
        let lim = U256::from(1) << lim_bits;
        let (mut r0, mut r1) = (p, x % p);
        let (mut t0, mut t0n) = (U256::ZERO, false);
        let (mut t1, mut t1n) = (U256::from(1), false);
        while r1 >= lim {
            let q = r0 / r1;
            let r2 = r0 - q * r1;
            let (nt, ntn) = if t0n == t1n {
                let qt = q * t1;
                if t0 >= qt { (t0 - qt, t0n) } else { (qt - t0, !t0n) }
            } else {
                (t0 + q * t1, t0n)
            };
            r0 = r1; r1 = r2;
            t0 = t1; t0n = t1n;
            t1 = nt; t1n = ntn;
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
                if vals[s].bit(bi) { w |= 1u64 << s; }
            }
            dst[q as usize] = w;
        }
    }

    fn unpack_u256(lanes: &[u16], src: &[u64]) -> [U256; 64] {
        let mut out = [U256::ZERO; 64];
        for s in 0..64 {
            let mut v = U256::ZERO;
            for (bi, &q) in lanes.iter().enumerate() {
                if (src[q as usize] >> s) & 1 != 0 { v.set_bit(bi, true); }
            }
            out[s] = v;
        }
        out
    }

    fn stats_and_check(
        tag: &str,
        rows: &[Row],
        require_zero_hmr: bool,
        forbid_65532: bool,
    ) -> (usize, usize, usize, u16, u16) {
        let (mut ccx, mut hmr, mut mq, mut mb) = (0usize, 0usize, 0u16, 0u16);
        for &r in rows {
            if r[0] == 13 { ccx += 1; } else if r[0] == 12 { hmr += 1; }
            if let Some(q) = cuts::row_max_qubit(r) {
                assert!(q < 626, "{tag}: q={q} >= 626");
                if q > mq { mq = q; }
            }
            if let Some(b) = post_pass::row_max_bit(r) {
                if forbid_65532 {
                    assert_ne!(b, 65_532, "{tag}: touched reserved bit 65532!");
                }
                assert_ne!(b, 62_550, "{tag}: touched WS bit 62550!");
                assert_ne!(b, 62_551, "{tag}: touched BS MBU bit 62551!");
                assert!(b <= 65_534, "{tag}: bit={b} > 65534");
                if b > mb { mb = b; }
            }
        }
        if require_zero_hmr {
            assert_eq!(hmr, 0, "{tag}: expected 0 Hmr, got {hmr}");
        }
        (rows.len(), ccx, hmr, mq, mb)
    }

    /// Streaming `POST626` (`StreamPostPass(626) -> AlgebraSink(626)` + optional `RowAChainSink(627)`).
    fn run_post626_pipeline(rows: &[Row], recipe: &'static [post_pass::Step], with_rowa: bool) -> Vec<Row> {
        let mut out = Vec::new();
        let pp_cfg = post_pass::StreamPostConfig {
            recipe,
            max_width: 626,
            cut_lo: 16_000_000,
            cut_hi: 20_000_000,
            threads: 8,
            run_pre_peephole: true,
            tight_chunk_width: true,
            ..post_pass::StreamPostConfig::default()
        };
        let mut prefix: Vec<Row> = Vec::with_capacity(514);
        prefix.push([1, 0, NONE, NONE]);
        prefix.push([1, 1, NONE, NONE]);
        for (idx, q) in (0..145u16).chain(256..623u16).enumerate() {
            prefix.push([2, (idx / 256) as u16, q, NONE]);
        }
        if with_rowa {
            let mut chain = row_a_post::RowAChainSink::new(627, |sl: &[Row]| {
                for &r in sl {
                    if r[0] == 1 || r[0] == 2 { continue; }
                    out.push(r);
                }
            });
            {
                let mut alg = cuts_628_wire::AlgebraSink::new(626, |sl: &[Row]| {
                    chain.push_slice(sl);
                });
                alg.push_slice(&prefix);
                {
                    let mut pp = post_pass::StreamPostPass::new(pp_cfg, |sl: &[Row]| {
                        alg.push_slice(sl);
                    });
                    pp.set_piece_width_cap(626);
                    for chunk in rows.chunks(1_000_000) {
                        pp.push_slice(chunk);
                    }
                    let _ = pp.finish();
                }
                let _ = alg.finish();
            }
            let _ = chain.finish();
        } else {
            let mut alg = cuts_628_wire::AlgebraSink::new(626, |sl: &[Row]| {
                for &r in sl {
                    if r[0] == 1 || r[0] == 2 { continue; }
                    out.push(r);
                }
            });
            alg.push_slice(&prefix);
            {
                let mut pp = post_pass::StreamPostPass::new(pp_cfg, |sl: &[Row]| {
                    alg.push_slice(sl);
                });
                pp.set_piece_width_cap(626);
                for chunk in rows.chunks(1_000_000) {
                    pp.push_slice(chunk);
                }
                let _ = pp.finish();
            }
            let _ = alg.finish();
        }
        out
    }

    fn gen_64_f18_inputs(tag: &[u8]) -> ([U256; 64], [U256; 64], [U256; 64], [U256; 64], [U256; 64], [bool; 64]) { gen_64_f18_inputs_lim(tag, 128) }
    fn gen_64_f18_inputs_lim(tag: &[u8], lim_bits: usize) -> ([U256; 64], [U256; 64], [U256; 64], [U256; 64], [U256; 64], [bool; 64]) {
        let p = secp256k1_p();
        let curve = WeierstrassEllipticCurve {
            modulus: p,
            a: U256::ZERO,
            b: U256::from(7),
            gx: U256::from_str_radix("79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798", 16).unwrap(),
            gy: U256::from_str_radix("483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8", 16).unwrap(),
            order: U256::from_str_radix("FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141", 16).unwrap(),
        };
        let mut xof = xof_seeded(tag);
        let (mut a_s, mut b_s, mut r1_s, mut lam_s, mut v1_s, mut sig_s) = (
            [U256::ZERO; 64], [U256::ZERO; 64], [U256::ZERO; 64],
            [U256::ZERO; 64], [U256::ZERO; 64], [false; 64],
        );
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
            let u1 = mod_sub(p1.0, p2.0, p);
            let w1 = mod_sub(p1.1, p2.1, p);
            let lam = mod_mul(w1, mod_inv(u1, p), p);
            let (r1, v1, s1) = half_gcd_lim(u1, p, lim_bits);
            a_s[n] = p2.0; b_s[n] = p2.1;
            r1_s[n] = r1; lam_s[n] = lam; v1_s[n] = v1; sig_s[n] = s1;
            n += 1;
        }
        (a_s, b_s, r1_s, lam_s, v1_s, sig_s)
    }

    #[test]
    #[ignore]
    fn verify_f18_626_subcomponents() {
        let p = secp256k1_p();
        let (a_s, b_s, r1_s, lam_s, v1_s, sig_s) = gen_64_f18_inputs(b"q626-f18-sub-64-v1");
        let q0_128: Vec<u16> = (0..128).collect();
        let q0_256: Vec<u16> = (0..256).collect();
        let q256_512: Vec<u16> = (256..512).collect();
        let p_lo: Vec<u16> = (512..622).collect();

        // 1. Test in-place `lam -> A = (lam - 3a^2/(2b)) mod p` forward + reverse!
        {
            let mut rows = Vec::new();
            {
                let mut push = |r: Row| rows.push(r);
                let mut vm = Vm::new(&mut push, 0);
                let mut cl = Cl::new(25200, 51700);
                let a_cl: Vec<u16> = (0..256).collect();
                let b_cl: Vec<u16> = (256..512).collect();
                let c1 = cl.mul_small(&mut |g| vm.rec(g), &a_cl, &Big::from_u64(3));
                let c2 = cl.mul_small(&mut |g| vm.rec(g), &b_cl, &Big::from_u64(2));
                let c3 = cl.mulp(&mut |g| vm.rec(g), &c1, &a_cl);
                let inv_2b = cl.inverse(&mut |g| vm.rec(g), &c2);
                let shift = cl.mulp(&mut |g| vm.rec(g), &c3, &inv_2b);
                let neg_shift = cl.negp(&mut |g| vm.rec(g), &shift);
                let neg_ids: Vec<u32> = neg_shift.iter().map(|&b| b as u32 + 2).collect();
                let sp_a: Vec<u16> = (200..220).collect();
                let mut pad_a256: Vec<u16> = (0..128).chain(512..622).collect();
                pad_a256.push(622);
                pad_a256.extend(150..158);
                emit_add_const_mod_p_256(&mut vm, &q256_512, &neg_ids, &sp_a, &pad_a256);
                cl.release(&mut |g| vm.rec(g), 25200);
            }
            let mut sx = xof_seeded(b"sub-lam-a");
            let mut sim = Simulator::new(626, 65536, &mut sx);
            pack_u256(&a_s, &q0_256, &mut sim.bits);
            pack_u256(&b_s, &q256_512, &mut sim.bits);
            pack_u256(&r1_s, &q0_128, &mut sim.qubits);
            pack_u256(&lam_s, &q256_512, &mut sim.qubits);
            pack_u256(&v1_s, &p_lo, &mut sim.qubits);
            let mut st = SimExecState::new();
            sim_rows(&mut sim, &mut st, &rows);
            let got_a = unpack_u256(&q256_512, &sim.qubits);
            for s in 0..64 {
                let two_b = b_s[s].add_mod(b_s[s], p);
                let three_a = a_s[s].add_mod(a_s[s], p).add_mod(a_s[s], p);
                let three_a2 = mod_mul(three_a, a_s[s], p);
                let shift = mod_mul(three_a2, mod_inv(two_b, p), p);
                let exp_a = mod_sub(lam_s[s], shift, p);
                assert_eq!(got_a[s], exp_a, "lam->A mismatch shot {s}");
            }
            for q in 200..220 { assert_eq!(sim.qubits[q], 0, "sp_a q{q} dirty"); }
            for b in 25200..51700 { assert_eq!(sim.bits[b], 0, "cl bit {b} dirty"); }
            assert_eq!(sim.phase, 0);
            eprintln!("[M] SUB1 lam->A in-place 64/64 PASS (ops={}, phase=0)", rows.len());
        }

        // 2. Test single-prime `RNS V` (`emit_f18_rns_v` on first 3 primes) + full cleanup!
        {
            let (p78_scaled, primes_v) = rns_prime_meta(78, 110);
            let sub_primes = &primes_v[..3];
            let mut rows = Vec::new();
            let v_clean: Vec<u16> = (146..146 + F18_V_CL as u16).collect();
            let sp_v: Vec<u16> = (146 + F18_V_CL as u16..146 + F18_V_CL as u16 + 26).collect();
            {
                let mut push = |r: Row| rows.push(r);
                let mut vm = Vm::new(&mut push, 0);
                let mut cl = Cl::new(25200, 51700);
                let cl_s = cl.next;
                let a_cl: Vec<u16> = (0..256).collect();
                let b_cl: Vec<u16> = (256..512).collect();
                let c1 = cl.mul_small(&mut |g| vm.rec(g), &a_cl, &Big::from_u64(3));
                let c1 = cl.keep(&mut |g| vm.rec(g), cl_s, &c1);
                let m1 = cl.next;
                let c2 = cl.mul_small(&mut |g| vm.rec(g), &b_cl, &Big::from_u64(2));
                let inv_2b = cl.inverse(&mut |g| vm.rec(g), &c2);
                let inv_4b = cl.mul_constp(&mut |g| vm.rec(g), &inv_2b, &pow2_neg_mod_p(1));
                let r_kv = cl.mul_constp(&mut |g| vm.rec(g), &inv_4b, &p78_scaled);
                let r_kv = cl.keep(&mut |g| vm.rec(g), m1, &r_kv);
                let mut cache_sub = Vec::with_capacity(sub_primes.len());
                for &(l, k_bits, g_v) in sub_primes {
                    let mr1 = cl.next;
                    let r1 = cl.residue(&mut |g| vm.rec(g), &c1, l as u64, k_bits);
                    let r1 = cl.keep(&mut |g| vm.rec(g), mr1, &r1);
                    let mev = cl.next;
                    let uv = cl.residue(&mut |g| vm.rec(g), &r_kv, l as u64, k_bits);
                    let cv = cl.mul_const_small(&mut |g| vm.rec(g), &uv, g_v, l as u64, k_bits);
                    let ev = cl.expansion_small(&mut |g| vm.rec(g), &cv, l as u64, k_bits, v_clean.len() + k_bits);
                    let exp_v = cl.keep(&mut |g| vm.rec(g), mev, &ev);
                    cache_sub.push(PrimeCache { r1, r2: Vec::new(), r3: Vec::new(), exp_y: Vec::new(), exp_v });
                }
                let cl_m = cl.next;
                emit_f18_rns_v(&mut vm, &mut cl, cl_m, sub_primes, &cache_sub, &v_clean, &sp_v, &q0_128, &q256_512, 622, &p_lo[..80], false);
                emit_f18_rns_v(&mut vm, &mut cl, cl_m, sub_primes, &cache_sub, &v_clean, &sp_v, &q0_128, &q256_512, 622, &p_lo[..80], true);
                cl.release(&mut |g| vm.rec(g), 25200);
            }
            let mut sx = xof_seeded(b"sub-rns-v");
            let mut sim = Simulator::new(626, 65536, &mut sx);
            pack_u256(&a_s, &q0_256, &mut sim.bits);
            pack_u256(&b_s, &q256_512, &mut sim.bits);
            pack_u256(&r1_s, &q0_128, &mut sim.qubits);
            pack_u256(&lam_s, &q256_512, &mut sim.qubits);
            pack_u256(&v1_s, &p_lo, &mut sim.qubits);
            let mut sm = 0u64;
            for s in 0..64 { if sig_s[s] { sm |= 1u64 << s; } }
            sim.qubits[622] = sm;
            let mut st = SimExecState::new();
            sim_rows(&mut sim, &mut st, &rows);
            for &q in v_clean.iter().chain(sp_v.iter()) {
                assert_eq!(sim.qubits[q as usize], 0, "RNS V fwd+rev q{q} dirty");
            }
            assert_eq!(sim.phase, 0);
            for b in 25200..51700 { assert_eq!(sim.bits[b], 0, "RNS V cl bit {b} dirty"); }
            eprintln!("[M] SUB2 RNS_V(3p fwd+rev) 64/64 PASS (ops={}, phase=0)", rows.len());
        }

        // 3. Exact shot-0 value comparison against reference for RNS Y, RNS V, diag V!
        {
            let s0 = 0usize;
            let a = a_s[s0];
            let b = b_s[s0];
            let r1 = r1_s[s0];
            let lam = lam_s[s0];
            let v1 = v1_s[s0];
            let sig1 = sig_s[s0];
            let v0_u128 = ((v1.as_limbs()[0] as u128) | ((v1.as_limbs()[1] as u128) << 64)) & ((1u128 << 110) - 1);
            let two_b = b.add_mod(b, p);
            let inv_2b = mod_inv(two_b, p);
            let inv_4b = mod_mul(inv_2b, mod_inv(U256::from(2), p), p);
            let three_a = a.add_mod(a, p).add_mod(a, p);
            let three_a2 = mod_mul(three_a, a, p);
            let shift = mod_mul(three_a2, inv_2b, p);
            let a_full = mod_sub(lam, shift, p);

            let u256_mod = |x: U256, m: u64| -> u64 {
                let mut acc = 0u128;
                let ls = x.as_limbs();
                for i in (0..4).rev() { acc = ((acc << 64) | (ls[i] as u128)) % (m as u128); }
                acc as u64
            };
            let exp_small = |c_l: u64, l: u64, n: usize| -> u128 {
                let mut v = c_l << 1;
                let mut out = 0u128;
                for _ in 0..n {
                    out <<= 1;
                    if v >= l { v -= l; out |= 1; }
                    v <<= 1;
                }
                out
            };

            let (p85_scaled, primes_y) = rns_prime_meta(85, 220);
            let (p78_scaled, primes_v) = rns_prime_meta(78, 110);
            let big_to_u256 = |bg: &Big| -> U256 {
                let mut l = [0u64; 4];
                for i in 0..4 { l[i] = *bg.0.get(i).unwrap_or(&0); }
                U256::from_limbs(l)
            };
            let r_ky_ref = mod_mul(inv_4b, big_to_u256(&p85_scaled), p);
            let r_kv_ref = mod_mul(inv_4b, big_to_u256(&p78_scaled), p);

            // Reference Y_clean (42b) and V_clean (59b):
            let mut y_ref = 0u128;
            let mask_y = (1u128 << F18_Y_CL) - 1;
            for &(l32, kb, g_l) in &primes_y {
                let l = l32 as u64;
                let lm = u256_mod(lam, l);
                let v0m = (v0_u128 % l as u128) as u64;
                let vm = if sig1 && v0m != 0 { l - v0m } else { v0m };
                let rm = u256_mod(r1, l);
                let c1m = u256_mod(three_a, l);
                let c2m = u256_mod(two_b, l);
                let c3m = u256_mod(three_a2, l);
                let t2 = ((c2m * lm) % l + l - c3m) % l;
                let term1 = (((vm * vm) % l) * t2) % l;
                let t1 = ((lm * lm) % l + l - c1m) % l;
                let p1m = ((vm * t1) % l + l - rm) % l;
                let h = (term1 + (rm * p1m) % l) % l;
                let c_l = (u256_mod(r_ky_ref, l) * g_l) % l;
                let ex = exp_small(c_l, l, F18_Y_CL + kb);
                for j in 0..kb {
                    if (h >> j) & 1 != 0 {
                        let sh = kb - j;
                        let wj = ((ex >> sh) + ((ex >> (sh - 1)) & 1)) & mask_y;
                        y_ref = (y_ref + wj) & mask_y;
                    }
                }
            }
            let mut v_ref = 0u128;
            let mask_v = (1u128 << F18_V_CL) - 1;
            for &(l32, kb, g_l) in &primes_v {
                let l = l32 as u64;
                let lm = u256_mod(lam, l);
                let rm = u256_mod(r1, l);
                let c1m = u256_mod(three_a, l);
                let t1 = ((lm * lm) % l + l - c1m) % l;
                let mut h = (rm * t1) % l;
                if sig1 && h != 0 { h = l - h; }
                let c_l = (u256_mod(r_kv_ref, l) * g_l) % l;
                let ex = exp_small(c_l, l, F18_V_CL + kb);
                for j in 0..kb {
                    if (h >> j) & 1 != 0 {
                        let sh = kb - j;
                        let wj = ((ex >> sh) + ((ex >> (sh - 1)) & 1)) & mask_v;
                        v_ref = (v_ref + wj) & mask_v;
                    }
                }
            }

            // Simulate just setup (RNS Y, RNS V, lam->A, diag V) on our circuit!
            let pool: Vec<u16> = (146..256).chain([623u16, 624, 625]).collect();
            let y_pool_n = F18_Y_CL - 14;
            let mut y_clean = pool[0..y_pool_n].to_vec();
            y_clean.extend(132..146u16);
            let sp_y = &pool[y_pool_n..113];
            let v_clean = &pool[y_pool_n..y_pool_n + F18_V_CL];
            let sp_v = &pool[y_pool_n + F18_V_CL..113];

            let mut sx = xof_seeded(b"sub3-val");
            let mut sim = Simulator::new(626, 65536, &mut sx);
            pack_u256(&a_s, &q0_256, &mut sim.bits);
            pack_u256(&b_s, &q256_512, &mut sim.bits);
            pack_u256(&r1_s, &q0_128, &mut sim.qubits);
            pack_u256(&lam_s, &q256_512, &mut sim.qubits);
            pack_u256(&v1_s, &p_lo, &mut sim.qubits);
            let mut sm = 0u64;
            for s in 0..64 { if sig_s[s] { sm |= 1u64 << s; } }
            sim.qubits[622] = sm;
            let mut st = SimExecState::new();

            let mut rows_cl = Vec::new();
            let mut rows_y = Vec::new();
            let mut rows_v = Vec::new();
            let mut cl = Cl::new(25200, 51700);
            let cl_start = cl.next;
            let (c1, c2, c3, r_ky, r_kv, cache, cl_mark);
            {
                let mut push = |r: Row| rows_cl.push(r);
                let mut vm = Vm::new(&mut push, 0);
                let a_cl: Vec<u16> = (0..256).collect();
                let b_cl: Vec<u16> = (256..512).collect();
                let x1 = cl.mul_small(&mut |g| vm.rec(g), &a_cl, &Big::from_u64(3));
                c1 = cl.keep(&mut |g| vm.rec(g), cl_start, &x1);
                let m1 = cl.next;
                let x2 = cl.mul_small(&mut |g| vm.rec(g), &b_cl, &Big::from_u64(2));
                c2 = cl.keep(&mut |g| vm.rec(g), m1, &x2);
                let m2 = cl.next;
                let x3 = cl.mulp(&mut |g| vm.rec(g), &c1, &a_cl);
                c3 = cl.keep(&mut |g| vm.rec(g), m2, &x3);
                let m3 = cl.next;
                let inv_2b_c = cl.inverse(&mut |g| vm.rec(g), &c2);
                let inv_2b_c = cl.keep(&mut |g| vm.rec(g), m3, &inv_2b_c);
                let m4 = cl.next;
                let inv_4b_c = cl.mul_constp(&mut |g| vm.rec(g), &inv_2b_c, &pow2_neg_mod_p(1));
                let inv_4b_c = cl.keep(&mut |g| vm.rec(g), m4, &inv_4b_c);
                let m5 = cl.next;
                let rky = cl.mul_constp(&mut |g| vm.rec(g), &inv_4b_c, &p85_scaled);
                r_ky = cl.keep(&mut |g| vm.rec(g), m5, &rky);
                let m6 = cl.next;
                let rkv = cl.mul_constp(&mut |g| vm.rec(g), &inv_4b_c, &p78_scaled);
                r_kv = cl.keep(&mut |g| vm.rec(g), m6, &rkv);
                let mut cache_vec: Vec<PrimeCache> = Vec::with_capacity(primes_y.len());
                for (idx, &(l, k_bits, g_y)) in primes_y.iter().enumerate() {
                    let mr1 = cl.next;
                    let r1c = cl.residue(&mut |g| vm.rec(g), &c1, l as u64, k_bits);
                    let r1c = cl.keep(&mut |g| vm.rec(g), mr1, &r1c);
                    let mr2 = cl.next;
                    let r2c = cl.residue(&mut |g| vm.rec(g), &c2, l as u64, k_bits);
                    let r2c = cl.keep(&mut |g| vm.rec(g), mr2, &r2c);
                    let mr3 = cl.next;
                    let r3c = cl.residue(&mut |g| vm.rec(g), &c3, l as u64, k_bits);
                    let r3c = cl.keep(&mut |g| vm.rec(g), mr3, &r3c);
                    let mey = cl.next;
                    let uy = cl.residue(&mut |g| vm.rec(g), &r_ky, l as u64, k_bits);
                    let cy = cl.mul_const_small(&mut |g| vm.rec(g), &uy, g_y, l as u64, k_bits);
                    let exp_y = cl.expansion_small(&mut |g| vm.rec(g), &cy, l as u64, k_bits, y_clean.len() + k_bits);
                    let exp_y = cl.keep(&mut |g| vm.rec(g), mey, &exp_y);
                    let exp_v = if idx < primes_v.len() {
                        let (_, _, g_v) = primes_v[idx];
                        let mev = cl.next;
                        let uv = cl.residue(&mut |g| vm.rec(g), &r_kv, l as u64, k_bits);
                        let cv = cl.mul_const_small(&mut |g| vm.rec(g), &uv, g_v, l as u64, k_bits);
                        let ev = cl.expansion_small(&mut |g| vm.rec(g), &cv, l as u64, k_bits, v_clean.len() + k_bits);
                        cl.keep(&mut |g| vm.rec(g), mev, &ev)
                    } else {
                        Vec::new()
                    };
                    cache_vec.push(PrimeCache { r1: r1c, r2: r2c, r3: r3c, exp_y, exp_v });
                }
                cache = cache_vec;
                cl_mark = cl.next;
            }
            sim_rows(&mut sim, &mut st, &rows_cl);
            let got_rky = unpack_u256(&r_ky, &sim.bits)[0];
            let got_rkv = unpack_u256(&r_kv, &sim.bits)[0];
            eprintln!("[DIAG] r_ky eq={} | r_kv eq={} | cl_mark={cl_mark}", got_rky == r_ky_ref, got_rkv == r_kv_ref);

            {
                let mut push = |r: Row| rows_y.push(r);
                let mut vm = Vm::new(&mut push, 0);
                emit_f18_rns_y(&mut vm, &mut cl, cl_mark, &primes_y, &cache, &y_clean, sp_y, &q0_128, &q256_512, &p_lo, 622, false, None);
            }
            sim_rows(&mut sim, &mut st, &rows_y);
            let mut y_got = 0u128;
            for (bi, &q) in y_clean.iter().enumerate() { if (sim.qubits[q as usize] & 1) != 0 { y_got |= 1u128 << bi; } }
            eprintln!("[DIAG] RNS_Y shot0 got={y_got:#x} ref={y_ref:#x} eq={}", y_got == y_ref);
            assert_eq!(y_got, y_ref, "RNS_Y shot0 mismatch!");

            {
                // Step-by-step trace of prime 0 (l = 1021) in RNS_V on shot 0 (using Half-Horner `lin_lam_into_h_fast`)!
                let (l, k_bits, g_l) = primes_v[0];
                let mut rows_p0 = Vec::new();
                let w_p0;
                {
                    let mut push = |r: Row| rows_p0.push(r);
                    let mut vm = Vm::new(&mut push, 0);
                    w_p0 = slices_from_exp(&mut vm, &mut cl, &cache[0].exp_v, k_bits, F18_V_CL);
                }
                let r1_ids: Vec<u32> = cache[0].r1.iter().map(|&x| x as u32 + 2).collect();
                let h = &sp_v[0..k_bits];
                let t = &sp_v[k_bits..2 * k_bits];
                let c0 = sp_v[2 * k_bits];
                let f = sp_v[2 * k_bits + 1];
                let ext = sp_v[2 * k_bits + 2];
                let tmp = &sp_v[2 * k_bits + 3..];
                let mut t_and_tmp = Vec::with_capacity(k_bits + tmp.len());
                t_and_tmp.extend_from_slice(t);
                t_and_tmp.extend_from_slice(tmp);

                let read_reg = |sim: &Simulator<'_, sha3::Shake256Reader>, reg: &[u16]| -> u128 {
                    let mut v = 0u128;
                    for (i, &q) in reg.iter().enumerate() { if (sim.qubits[q as usize] & 1) != 0 { v |= 1u128 << i; } }
                    v
                };
                let mut xof_p0 = xof_seeded(b"p0-step");
                let mut sim_p = Simulator::new(626, 65536, &mut xof_p0);
                sim_p.qubits.copy_from_slice(&sim.qubits);
                sim_p.bits.copy_from_slice(&sim.bits);
                let mut st_p = SimExecState::new();
                sim_rows(&mut sim_p, &mut st_p, &rows_p0);

                let l64 = l as u64;
                let lm_ref = u256_mod(lam, l64);
                let c1_ref = u256_mod(three_a, l64);
                let rm_ref = u256_mod(r1, l64);
                let t1_ref = ((lm_ref * lm_ref) % l64 + l64 - c1_ref) % l64;
                let h4_ref = (rm_ref * t1_ref) % l64;
                let h5_ref = if sig1 && h4_ref != 0 { l64 - h4_ref } else { h4_ref };
                let r1_got: u64 = (0..k_bits).fold(0u64, |acc, i| acc | (((sim_p.bits[cache[0].r1[i] as usize] & 1) as u64) << i));
                eprintln!("[P0] l={l} sig1={sig1} r1_got={r1_got} c1_ref={c1_ref} lm_ref={lm_ref} sq_ref={} t1_ref={t1_ref} h4_ref={h4_ref} h5_ref={h5_ref}", (lm_ref*lm_ref)%l64);

                let mut step_run = |name: &str, f_emit: &mut dyn FnMut(&mut Vm)| {
                    let mut rs = Vec::new();
                    {
                        let mut push = |r: Row| rs.push(r);
                        let mut vm = Vm::new(&mut push, 0);
                        f_emit(&mut vm);
                    }
                    sim_rows(&mut sim_p, &mut st_p, &rs);
                    eprintln!("[P0] after {name:<10}: h={} t={} c0={} f={} ext={} tmp={}",
                        read_reg(&sim_p, h), read_reg(&sim_p, t),
                        sim_p.qubits[c0 as usize] & 1, sim_p.qubits[f as usize] & 1,
                        sim_p.qubits[ext as usize] & 1, read_reg(&sim_p, tmp));
                };
                step_run("lin_fast", &mut |vm| lin_lam_into_h_fast(vm, h, &q256_512, l, c0, f, ext, &t_and_tmp));
                step_run("sq_to", &mut |vm| sq_to_tmp(vm, t, h, l, c0, f, ext, tmp[0], &tmp[1..], &p_lo[..80]));
                step_run("sub_rt", &mut |vm| sub_rt_tmp(vm, t, &r1_ids, l, c0, f, ext, tmp, &p_lo[..80]));
                step_run("un_lin", &mut |vm| {
                    vm.cap_begin();
                    lin_lam_into_h_horner(vm, h, &q256_512, l, c0, f, ext, tmp, &p_lo[..80]);
                    let g = vm.cap_end();
                    vm.play(&g, true);
                });
                step_run("mul_r1", &mut |vm| {
                    for m in 0..q0_128.len() {
                        add_reg_tmp(vm, h, t, q0_128[m] as i32, l, c0, f, ext, tmp, &p_lo[..80]);
                        if m + 1 < q0_128.len() { dbl_tmp(vm, t, l, c0, f, ext, tmp, &p_lo[..80]); }
                    }
                });
                step_run("cond_neg", &mut |vm| cond_neg_tmp(vm, h, 622, l, c0, f, ext, tmp, &p_lo[..80]));
                let mut rows_inj = Vec::new();
                {
                    let mut push = |r: Row| rows_inj.push(r);
                    let mut vm = Vm::new(&mut push, 0);
                    let inj_clean = &sp_v[2 * k_bits..];
                    let inj_tmp = &inj_clean[..inj_clean.len() - 1];
                    let inj_z = inj_clean[inj_clean.len() - 1];
                    for j in 0..k_bits {
                        add_krt_ctl_chunked(&mut vm, v_clean, &w_p0[j], h[j] as i32, inj_tmp, &p_lo[..80], inj_z, false);
                    }
                }
                sim_rows(&mut sim_p, &mut st_p, &rows_inj);
                let v0_got = read_reg(&sim_p, v_clean);
                let c_l_ref = (u256_mod(r_kv_ref, l64) * g_l) % l64;
                let ex_ref = exp_small(c_l_ref, l64, F18_V_CL + k_bits);
                let mut v0_ref = 0u128;
                for j in 0..k_bits {
                    if (h5_ref >> j) & 1 != 0 {
                        let sh = k_bits - j;
                        let wj = ((ex_ref >> sh) + ((ex_ref >> (sh - 1)) & 1)) & mask_v;
                        v0_ref = (v0_ref + wj) & mask_v;
                    }
                }
                eprintln!("[P0] after inject    : v_got={v0_got:#x} v_ref={v0_ref:#x} eq={}", v0_got == v0_ref);
                assert_eq!(v0_got, v0_ref, "P0 inject mismatch!");
                {
                    let mut push = |r: Row| rows_v.push(r);
                    let mut vm = Vm::new(&mut push, 0);
                    cl.release(&mut |g| vm.rec(g), cl_mark);
                }
            }
            rows_v.clear();
            {
                let mut push = |r: Row| rows_v.push(r);
                let mut vm = Vm::new(&mut push, 0);
                emit_f18_rns_v(&mut vm, &mut cl, cl_mark, &primes_v, &cache, v_clean, sp_v, &q0_128, &q256_512, 622, &p_lo[..80], false);
            }
            sim_rows(&mut sim, &mut st, &rows_v);
            let mut v_got = 0u128;
            for (bi, &q) in v_clean.iter().enumerate() { if (sim.qubits[q as usize] & 1) != 0 { v_got |= 1u128 << bi; } }
            eprintln!("[DIAG] RNS_V shot0 got={v_got:#x} ref={v_ref:#x} eq={}", v_got == v_ref);
            assert_eq!(v_got, v_ref, "RNS_V shot0 mismatch!");
            let _ = a_full;
        }
    }


    /// Phase-by-phase bisect of `emit_f18_623_ex` at `M6_E_BIG` (19 control / 20 under test).
    /// Stops 1..4 compare registers with independent references; stop 7 compares the whole register file
    /// with the stop-4 snapshot (sweep + unwind must be an identity outside the counter lanes) and checks
    /// `y_top ++ ctr_lo` against `v_1 >> n_lo`; stop 8 counts dirty lanes after full uncompute.
    #[test]
    #[ignore]
    fn m6b_f18_phases() {
        let child = std::thread::Builder::new().stack_size(64 << 20).spawn(|| {
        let p = secp256k1_p();
        let e_big = super::super::bigscan_e1_fp17_626::m6_e_big(19);
        let n_lo = 128 - e_big;
        let envn = |k: &str, d: usize| std::env::var(k).ok().and_then(|x| x.parse().ok()).unwrap_or(d);
        let (y_cl, v_cl, g_diag, m_in, b_in, top_w) = (envn("M6_F18_Y", 41), envn("M6_F18_V", 59), envn("M6_F18_G", 13), envn("M6_F18_M", 32), envn("M6_F18_B", 42), envn("M6_F18_T", 34));
        let stops: Vec<usize> = std::env::var("M6B_STOPS").unwrap_or("1,2,3,4,7,8".into()).split(',').map(|x| x.parse().unwrap()).collect();
        eprintln!("[M] M6B_F18 e={e_big} n_lo={n_lo} y{y_cl}/v{v_cl}/g{g_diag}/m{m_in}/b{b_in}/t{top_w} stops={stops:?}");
        // layout (mirrors emit_f18_ex_inner at width 623)
        let r_w = super::super::bigscan_e1_fp17_626::m6b_rw();
        let rb = r_w as u16;
        let lower: u16 = if r_w == 128 { 256 } else { (r_w + e_big + 109) as u16 };
        let n_lo = if r_w == 128 { n_lo } else { 621 - lower as usize - 256 };
        let width = if r_w == 128 { 623usize } else { 622 };
        let ctr_n = envn("M6_F18_CTR", 4);
        let ctr_lo: Vec<u16> = (rb..rb + ctr_n as u16).collect();
        let y_top: Vec<u16> = (rb + ctr_n as u16..rb + e_big as u16).collect();
        let y_top_n = e_big - ctr_n;
        let y_pool_n = y_cl - y_top_n;
        let pool: Vec<u16> = if r_w == 128 { (128 + e_big as u16..256).chain([622u16]).collect() } else { (rb + e_big as u16..lower).collect() };
        let mut y_clean = pool[0..y_pool_n].to_vec(); y_clean.extend_from_slice(&y_top);
        let v_clean: Vec<u16> = pool[y_pool_n..y_pool_n + v_cl].to_vec();
        let y_dirty = 80 - y_cl; let v_dirty = 80 - v_cl;
        let vw = g_diag + v_cl;
        let guard: Vec<u16> = ((y_dirty + v_dirty - g_diag) as u16..(y_dirty + v_dirty) as u16).collect();
        let mut v_acc: Vec<u16> = guard.clone(); v_acc.extend_from_slice(&v_clean);
        let q0_128: Vec<u16> = (0..rb).collect();
        let q0_256: Vec<u16> = (0..256).collect();
        let q256_512: Vec<u16> = (lower..lower + 256).collect();
        let p_lo: Vec<u16> = (lower + 256..lower + 256 + n_lo as u16).collect();
        let (a_s, b_s, r1_s, lam_s, v1_s, sig_s) = gen_64_f18_inputs_lim(b"q626-f18-cert-64-v1", if r_w == 128 { 128 } else { 129 });
        let erase = m6_erase_bits_f18(e_big);
        let mut sm = 0u64; for s in 0..64 { if sig_s[s] { sm |= 1u64 << s; } }
        let reg = |sim: &Simulator<'_, sha3::Shake256Reader>, lanes: &[u16]| -> [u128; 64] {
            let mut out = [0u128; 64];
            for (i, &q) in lanes.iter().enumerate() { let m = sim.qubits[q as usize]; for s in 0..64 { if (m >> s) & 1 != 0 { out[s] |= 1u128 << i; } } }
            out
        };
        let u256_mod = |x: U256, m: u64| -> u64 { let mut acc = 0u128; let ls = x.as_limbs(); for i in (0..4).rev() { acc = ((acc << 64) | (ls[i] as u128)) % (m as u128); } acc as u64 };
        let exp_small = |c_l: u64, l: u64, n: usize| -> u128 { let mut v = c_l << 1; let mut out = 0u128; for _ in 0..n { out <<= 1; if v >= l { v -= l; out |= 1; } v <<= 1; } out };
        let (p85_scaled, primes_y) = rns_prime_meta(85, 2 * n_lo);
        let (p78_scaled, primes_v) = rns_prime_meta(78, n_lo);
        let big_to_u256 = |bg: &Big| -> U256 { let mut l = [0u64; 4]; for i in 0..4 { l[i] = *bg.0.get(i).unwrap_or(&0); } U256::from_limbs(l) };
        let mask = |n: usize| -> u128 { if n >= 128 { u128::MAX } else { (1u128 << n) - 1 } };
        // per-shot references
        let mut y_ref = [0u128; 64]; let mut v_ref = [0u128; 64]; let mut a_ref = [U256::ZERO; 64]; let mut diag_ref = [0u128; 64];
        let mut w_pow: Vec<u128> = Vec::with_capacity(375);
        { let pb = p256(); let mut cur = pow2_neg_mod_p(n_lo); for _ in 0..375 { w_pow.push(round_div_p_u128(&cur, vw)); cur = mod_add_big(&cur, &cur, &pb); } }
        let cut = 256 + n_lo - vw;
        for s in 0..64 {
            let (a, b, r1, lam, v1, sig1) = (a_s[s], b_s[s], r1_s[s], lam_s[s], v1_s[s], sig_s[s]);
            let v0_u128 = ((v1.as_limbs()[0] as u128) | ((v1.as_limbs()[1] as u128) << 64)) & mask(n_lo);
            let two_b = b.add_mod(b, p);
            let inv_2b = mod_inv(two_b, p);
            let inv_4b = mod_mul(inv_2b, mod_inv(U256::from(2), p), p);
            let three_a = a.add_mod(a, p).add_mod(a, p);
            let three_a2 = mod_mul(three_a, a, p);
            let shift = mod_mul(three_a2, inv_2b, p);
            a_ref[s] = mod_sub(lam, shift, p);
            let r_ky = mod_mul(inv_4b, big_to_u256(&p85_scaled), p);
            let r_kv = mod_mul(inv_4b, big_to_u256(&p78_scaled), p);
            let mask_y = mask(y_cl); let mask_v = mask(v_cl);
            for &(l32, kb, g_l) in &primes_y {
                let l = l32 as u64; let lm = u256_mod(lam, l); let v0m = (v0_u128 % l as u128) as u64;
                let vm_ = if sig1 && v0m != 0 { l - v0m } else { v0m };
                let rm = u256_mod(r1, l); let c1m = u256_mod(three_a, l); let c2m = u256_mod(two_b, l); let c3m = u256_mod(three_a2, l);
                let t2 = ((c2m * lm) % l + l - c3m) % l; let term1 = (((vm_ * vm_) % l) * t2) % l;
                let t1 = ((lm * lm) % l + l - c1m) % l; let p1m = ((vm_ * t1) % l + l - rm) % l;
                let h = (term1 + (rm * p1m) % l) % l;
                let c_l = (u256_mod(r_ky, l) * g_l) % l; let ex = exp_small(c_l, l, y_cl + kb);
                for j in 0..kb { if (h >> j) & 1 != 0 { let sh = kb - j; let wj = ((ex >> sh) + ((ex >> (sh - 1)) & 1)) & mask_y; y_ref[s] = (y_ref[s] + wj) & mask_y; } }
            }
            for &(l32, kb, g_l) in &primes_v {
                let l = l32 as u64; let lm = u256_mod(lam, l); let rm = u256_mod(r1, l); let c1m = u256_mod(three_a, l);
                let t1 = ((lm * lm) % l + l - c1m) % l; let mut h = (rm * t1) % l; if sig1 && h != 0 { h = l - h; }
                let c_l = (u256_mod(r_kv, l) * g_l) % l; let ex = exp_small(c_l, l, v_cl + kb);
                for j in 0..kb { if (h >> j) & 1 != 0 { let sh = kb - j; let wj = ((ex >> sh) + ((ex >> (sh - 1)) & 1)) & mask_v; v_ref[s] = (v_ref[s] + wj) & mask_v; } }
            }
            // diag V: accumulator starts as (V << g_diag) | guard bits (r1 lanes), adds triangle (d >= cut, exact 2^(d-cut)) and rounded diagonals (d < cut)
            let mut guard_bits = 0u128; for (i, &q) in guard.iter().enumerate() { if r1.bit(q as usize) { guard_bits |= 1u128 << i; } }
            let mut acc: u128 = ((v_ref[s] << g_diag) | guard_bits) & mask(vw);
            for d in 0..(255 + n_lo) {
                let i0 = d.saturating_sub(255); let i1 = d.min(n_lo - 1);
                let mut cnt = 0u128;
                for i in i0..=i1 { let j = d - i; if v0_u128 >> i & 1 != 0 && a_ref[s].bit(j) { cnt += 1; } }
                if d >= cut { acc = (acc + ((cnt << (d - cut)) & mask(vw))) & mask(vw); }
                else { let w_d = (usize::BITS - (i1 - i0 + 1).leading_zeros()) as usize; for bt in 0..w_d { if (cnt >> bt) & 1 != 0 { acc = (acc + w_pow[d + bt]) & mask(vw); } } }
            }
            diag_ref[s] = acc;
        }
        let run_stop = |stop: usize| -> (Simulator<'static, sha3::Shake256Reader>, Vec<u64>) {
            std::env::set_var("M6B_STOP", stop.to_string());
            let mut rows: Vec<Row> = Vec::with_capacity(1 << 20);
            { let mut out = |r: Row| rows.push(r); emit_f18_623_ex(&mut out, y_cl, v_cl, g_diag, m_in, b_in, top_w, 0, 0, 0, 0); }
            let sx: &'static mut sha3::Shake256Reader = Box::leak(Box::new(xof_seeded(format!("m6b-{stop}").as_bytes())));
            let mut sim = Simulator::new(width, 65536, sx);
            pack_u256(&a_s, &q0_256, &mut sim.bits); pack_u256(&b_s, &(256..512).collect::<Vec<u16>>(), &mut sim.bits);
            pack_u256(&r1_s, &q0_128, &mut sim.qubits); pack_u256(&lam_s, &q256_512, &mut sim.qubits); pack_u256(&v1_s, &p_lo, &mut sim.qubits);
            sim.qubits[621] = sm;
            let mut prep = Vec::new();
            for (j, &b) in erase.iter().enumerate() { let mut m = 0u64; for s in 0..64 { if v1_s[s].bit(n_lo + j) { m |= 1u64 << s; } } sim.qubits[rb as usize + j] = m; prep.push([12, rb + j as u16, b, NONE]); }
            let init = sim.qubits.clone();
            let mut st = SimExecState::new();
            sim_rows(&mut sim, &mut st, &prep); sim_rows(&mut sim, &mut st, &rows);
            eprintln!("[M] M6B stop={stop} rows={} phase_bits={}", rows.len(), sim.phase.count_ones());
            (sim, init)
        };
        let cmp = |name: &str, got: &[u128; 64], exp: &[u128; 64]| { let bad = (0..64).filter(|&s| got[s] != exp[s]).count(); eprintln!("[M] M6B {name}: mismatch {bad}/64 | shot0 got={:#x} exp={:#x}", got[0], exp[0]); bad };
        let mut snap4: Option<Vec<u64>> = None;
        for &stop in &stops {
            let (sim, init) = run_stop(stop);
            match stop {
                1 => { cmp("RNS_Y y_clean", &reg(&sim, &y_clean), &y_ref); }
                2 => { cmp("RNS_V v_clean", &reg(&sim, &v_clean), &v_ref); cmp("RNS_Y y_clean (still)", &reg(&sim, &y_clean), &y_ref); }
                3 => { let got = unpack_u256(&q256_512, &sim.qubits); let bad = (0..64).filter(|&s| got[s] != a_ref[s]).count(); eprintln!("[M] M6B lam->A y_full: mismatch {bad}/64"); }
                4 => { cmp("diag_V v_acc", &reg(&sim, &v_acc), &diag_ref); snap4 = Some(sim.qubits.clone()); }
                5 | 6 | 7 => {
                    let hi: Vec<u16> = ctr_lo.iter().chain(y_top.iter()).copied().collect();
                    let got = reg(&sim, &hi);
                    let mut exp = [0u128; 64]; for s in 0..64 { exp[s] = (v1_s[s] >> n_lo).as_limbs()[0] as u128 & mask(e_big); }
                    cmp(&format!("stop{stop} ctr_lo++y_top vs v1>>n_lo"), &got, &exp);
                    let mut exp2 = [0u128; 64]; for s in 0..64 { exp2[s] = (!exp[s]) & mask(e_big); }
                    cmp(&format!("stop{stop} ctr_lo++y_top vs !(v1>>n_lo)"), &got, &exp2);
                    if let Some(s4) = &snap4 {
                        let skip: Vec<usize> = hi.iter().map(|&q| q as usize).collect();
                        let diff: Vec<usize> = (0..width).filter(|q| !skip.contains(q) && sim.qubits[*q] != s4[*q]).collect();
                        eprintln!("[M] M6B stop{stop} vs stop4 snapshot: {} lanes differ: {:?}", diff.len(), &diff[..diff.len().min(60)]);
                    }
                }
                8 => {
                    let diff: Vec<usize> = (0..width).filter(|&q| sim.qubits[q] != init[q]).filter(|&q| !(q >= rb as usize && q < rb as usize + e_big) ).collect();
                    eprintln!("[M] M6B stop8 (after full uncompute, before repay): {} lanes differ from input state: {:?}", diff.len(), &diff[..diff.len().min(60)]);
                    let hi: Vec<u16> = (rb..rb + e_big as u16).collect();
                    let got = reg(&sim, &hi); let mut exp = [0u128; 64]; for s in 0..64 { exp[s] = (v1_s[s] >> n_lo).as_limbs()[0] as u128 & mask(e_big); }
                    cmp("stop8 erase lanes vs v1>>n_lo", &got, &exp);
                    for s in 0..64 { if got[s] != exp[s] { eprintln!("[M] M6B stop8 BAD shot {s}: got={:#x} exp={:#x} xor={:#x} exp&15={} exp&31={} r1_top_bits={:#x}", got[s], exp[s], got[s] ^ exp[s], exp[s] & 15, exp[s] & 31, (r1_s[s] >> 120usize).as_limbs()[0]); } }
                }
                _ => {}
            }
        }
        std::env::remove_var("M6B_STOP");
        eprintln!("[M] M6B_DONE");
        }).unwrap();
        child.join().unwrap();
    }
    /// Full standalone certification of `emit_f18_626`:
    /// - 64/64 real secp256k1 adds RAW + full 3-stage POST626
    /// - 5 distinct random Hmr coins on `F18_ERASE_BITS_626` (`phase = 0` on all 5)
    /// - Mixed `PushCondition(768)` (`0x5555_5555_5555_5555`) disabled-shot zero-leak check
    /// - 2 deliberate mutants caught (dropped `Z_c` phase mutant + flipped output value mutant).
    #[test]
    #[ignore]
    fn verify_f18_626_full_cert() {
        let (a_s, b_s, r1_s, lam_s, v1_s, sig_s) = gen_64_f18_inputs(b"q626-f18-cert-64-v1");
        let q0_128: Vec<u16> = (0..128).collect();
        let q0_256: Vec<u16> = (0..256).collect();
        let q256_512: Vec<u16> = (256..512).collect();
        let p_lo: Vec<u16> = (512..622).collect();

        let mut sm = 0u64;
        for s in 0..64 { if sig_s[s] { sm |= 1u64 << s; } }

        let run_one = |tag: &str, rows: &[Row], seed: &[u8]| {
            let mut sx = xof_seeded(seed);
            let mut sim = Simulator::new(626, 65536, &mut sx);
            pack_u256(&a_s, &q0_256, &mut sim.bits);
            pack_u256(&b_s, &q256_512, &mut sim.bits);
            pack_u256(&r1_s, &q0_128, &mut sim.qubits);
            pack_u256(&lam_s, &q256_512, &mut sim.qubits);
            pack_u256(&v1_s, &p_lo, &mut sim.qubits);
            sim.qubits[622] = sm;
            let mut hmr_prep = Vec::with_capacity(18);
            for (j, &b) in F18_ERASE_BITS_626.iter().enumerate() {
                let mut m = 0u64;
                for s in 0..64 { if v1_s[s].bit(110 + j) { m |= 1u64 << s; } }
                sim.qubits[128 + j] = m;
                hmr_prep.push([12, 128 + j as u16, b, NONE]);
            }
            let mut st = SimExecState::new();
            sim_rows(&mut sim, &mut st, &hmr_prep);
            sim_rows(&mut sim, &mut st, rows);

            let mut p_lanes = p_lo.clone();
            p_lanes.extend(128..146u16);
            let gv = unpack_u256(&p_lanes, &sim.qubits);
            let gr = unpack_u256(&q0_128, &sim.qubits);
            let gl = unpack_u256(&q256_512, &sim.qubits);
            for s in 0..64 {
                assert_eq!(gv[s], v1_s[s], "{tag}: |v1| mismatch shot {s}");
                assert_eq!(gr[s], r1_s[s], "{tag}: r1 changed shot {s}");
                assert_eq!(gl[s], lam_s[s], "{tag}: lam changed shot {s}");
            }
            assert_eq!(sim.qubits[622], sm, "{tag}: sig changed");
            for q in (146..256).chain([623, 624, 625]) {
                assert_eq!(sim.qubits[q], 0, "{tag}: clean q{q} dirty ({:#x})", sim.qubits[q]);
            }
            assert_eq!(sim.phase, 0, "{tag}: phase leak {:#x}", sim.phase);
            for b in 512..65536 {
                assert_eq!(sim.bits[b], 0, "{tag}: classical bit {b} leaked ({:#x})", sim.bits[b]);
            }
        };

        // 1a. RAW 64/64 across 5 random Hmr coins!
        let mut raw_rows = Vec::new();
        emit_f18_626(&mut |r| raw_rows.push(r));
        let (ro, rccx, rhmr, rmq, rmb) = stats_and_check("F18_626_RAW", &raw_rows, true, true);
        eprintln!(
            "[M] F18_626 RAW          : ops={ro:>11} ({:.2}M) | ccx={rccx:>11} ({:.2}M) | hmr={rhmr} | max_q={rmq} | max_bit={rmb}",
            ro as f64 / 1e6, rccx as f64 / 1e6
        );
        for coin in 0..5usize {
            let s_raw = format!("f18-raw-coin-{coin}");
            run_one(&s_raw, &raw_rows, s_raw.as_bytes());
        }
        eprintln!("[M] F18_626 RAW 64/64 PASS across 5/5 random Hmr coins (val=0, anc=0, bit=0, phase=0)");

        // 1b. POST626_0HMR (`StreamPostPass(Rgp+Schn+Swp) -> AlgebraSink(626)`, strictly 0 Hmr & b65532=0):
        {
            const RECIPE_0HMR: &[post_pass::Step] = &[post_pass::Step::Rgp, post_pass::Step::Schn, post_pass::Step::Swp];
            let post0_rows = run_post626_pipeline(&raw_rows, RECIPE_0HMR, false);
            let (p0o, p0ccx, p0hmr, p0mq, p0mb) = stats_and_check("F18_626_POST626_0HMR", &post0_rows, true, true);
            eprintln!(
                "[M] F18_626 POST626_0HMR : ops={p0o:>11} ({:.2}M) | ccx={p0ccx:>11} ({:.2}M) | hmr={p0hmr} | max_q={p0mq} | max_bit={p0mb}",
                p0o as f64 / 1e6, p0ccx as f64 / 1e6
            );
            for coin in 0..5usize {
                let s_p0 = format!("f18-post0-coin-{coin}");
                run_one(&s_p0, &post0_rows, s_p0.as_bytes());
            }
            eprintln!("[M] F18_626 POST626_0HMR 64/64 PASS across 5/5 random Hmr coins (val=0, anc=0, bit=0, phase=0)");
        }

        // 1c. Full 3-stage POST626 (`StreamPostPass(RECIPE) -> AlgebraSink(626) -> RowAChainSink(627)`) + Mixed b768:
        {
            let post_rows = run_post626_pipeline(&raw_rows, post_pass::RECIPE, true);
            let (po, pccx, phmr, pmq, pmb) = stats_and_check("F18_626_POST626_3STG", &post_rows, false, false);
            eprintln!(
                "[M] F18_626 POST626_3STG : ops={po:>11} ({:.2}M) | ccx={pccx:>11} ({:.2}M) | hmr={phmr} | max_q={pmq} | max_bit={pmb}",
                po as f64 / 1e6, pccx as f64 / 1e6
            );
            for coin in 0..5usize {
                let s_post = format!("f18-post-coin-{coin}");
                run_one(&s_post, &post_rows, s_post.as_bytes());
            }
            eprintln!("[M] F18_626 POST626_3STG 64/64 PASS across 5/5 random Hmr coins (val=0, anc=0, bit=0, phase=0)");

            let en_mask: u64 = 0x5555_5555_5555_5555;
            let dis_mask: u64 = !en_mask;
            let mut sx = xof_seeded(b"f18-mixed-b768");
            let mut sim = Simulator::new(626, 65536, &mut sx);
            pack_u256(&a_s, &q0_256, &mut sim.bits);
            pack_u256(&b_s, &q256_512, &mut sim.bits);
            pack_u256(&r1_s, &q0_128, &mut sim.qubits);
            pack_u256(&lam_s, &q256_512, &mut sim.qubits);
            pack_u256(&v1_s, &p_lo, &mut sim.qubits);
            sim.qubits[622] = sm;
            sim.bits[768] = en_mask;
            let mut st = SimExecState::new();
            sim_rows(&mut sim, &mut st, &[[15, 768, NONE, NONE]]);
            let mut hmr_prep = Vec::with_capacity(18);
            for (j, &b) in F18_ERASE_BITS_626.iter().enumerate() {
                let mut m = 0u64;
                for s in 0..64 { if v1_s[s].bit(110 + j) { m |= 1u64 << s; } }
                sim.qubits[128 + j] = m & en_mask;
                hmr_prep.push([12, 128 + j as u16, b, NONE]);
            }
            sim_rows(&mut sim, &mut st, &hmr_prep);
            let snap_q = sim.qubits.clone();
            let snap_ph = sim.phase;
            sim_rows(&mut sim, &mut st, &post_rows);
            sim_rows(&mut sim, &mut st, &[[16, NONE, NONE, NONE]]);

            let mut dis_q_leak = 0u64;
            for q in 0..626 {
                dis_q_leak |= (sim.qubits[q] ^ snap_q[q]) & dis_mask;
            }
            let dis_ph_leak = (sim.phase ^ snap_ph) & dis_mask;
            assert_eq!(dis_q_leak | dis_ph_leak, 0, "mixed b768 disabled leak!");
            assert_eq!(sim.phase & en_mask, 0, "mixed b768 enabled phase leak!");
            let mut p_lanes = p_lo.clone();
            p_lanes.extend(128..146u16);
            let gv = unpack_u256(&p_lanes, &sim.qubits);
            for s in (0..64).step_by(2) {
                assert_eq!(gv[s], v1_s[s], "mixed b768 enabled |v1| mismatch shot {s}");
            }
            for b in 512..65536 {
                if b == 768 { continue; }
                assert_eq!(sim.bits[b], 0, "mixed b768 bit {b} leaked");
            }
            eprintln!("[M] F18_626 MIXED_B768 POST626_3STG PASS (enabled 32/32 exact, disabled 32/32 0-leak)");
        }

        // 2. Two deliberate mutants caught! (Mutate raw_rows in-place to keep RSS low.)
        {
            let mut hmr_prep = Vec::with_capacity(18);
            for (j, &b) in F18_ERASE_BITS_626.iter().enumerate() {
                hmr_prep.push([12, 128 + j as u16, b, NONE]);
            }
            // Mutant 1: drop Z_c repayment on F18_ERASE_BITS_626[0] -> must fail phase != 0!
            let idx = raw_rows.iter().rposition(|&r| r == [7, 128, F18_ERASE_BITS_626[0], NONE]).expect("Z_c row");
            let saved = raw_rows.remove(idx);
            let mut sx = xof_seeded(b"f18-mut1");
            let mut sim = Simulator::new(626, 65536, &mut sx);
            pack_u256(&a_s, &q0_256, &mut sim.bits);
            pack_u256(&b_s, &q256_512, &mut sim.bits);
            pack_u256(&r1_s, &q0_128, &mut sim.qubits);
            pack_u256(&lam_s, &q256_512, &mut sim.qubits);
            pack_u256(&v1_s, &p_lo, &mut sim.qubits);
            sim.qubits[622] = sm;
            for j in 0..18 {
                let mut m = 0u64;
                for s in 0..64 { if v1_s[s].bit(110 + j) { m |= 1u64 << s; } }
                sim.qubits[128 + j] = m;
            }
            let mut st = SimExecState::new();
            sim_rows(&mut sim, &mut st, &hmr_prep);
            sim_rows(&mut sim, &mut st, &raw_rows);
            assert_ne!(sim.phase, 0, "MUT1_DROP_ZC was NOT caught!");
            eprintln!("[M] MUT1_DROP_ZC CAUGHT: phase={:#018x}", sim.phase);
            raw_rows.insert(idx, saved);

            // Mutant 2: flip output bit q128 -> must fail value check on all 64 shots!
            raw_rows.push([6, 128, NONE, NONE]);
            let mut sx2 = xof_seeded(b"f18-mut2");
            let mut sim2 = Simulator::new(626, 65536, &mut sx2);
            pack_u256(&a_s, &q0_256, &mut sim2.bits);
            pack_u256(&b_s, &q256_512, &mut sim2.bits);
            pack_u256(&r1_s, &q0_128, &mut sim2.qubits);
            pack_u256(&lam_s, &q256_512, &mut sim2.qubits);
            pack_u256(&v1_s, &p_lo, &mut sim2.qubits);
            sim2.qubits[622] = sm;
            for j in 0..18 {
                let mut m = 0u64;
                for s in 0..64 { if v1_s[s].bit(110 + j) { m |= 1u64 << s; } }
                sim2.qubits[128 + j] = m;
            }
            let mut st2 = SimExecState::new();
            sim_rows(&mut sim2, &mut st2, &hmr_prep);
            sim_rows(&mut sim2, &mut st2, &raw_rows);
            let mut p_lanes = p_lo.clone();
            p_lanes.extend(128..146u16);
            let gv2 = unpack_u256(&p_lanes, &sim2.qubits);
            let mism = (0..64).filter(|&s| gv2[s] != v1_s[s]).count();
            assert_eq!(mism, 64, "MUT2_VAL_FLIP was NOT caught!");
            eprintln!("[M] MUT2_VAL_FLIP CAUGHT: val_mismatch={mism}/64");
        }
        eprintln!("VERIFY_F18_626_FULL_CERT_PASS");
    }
}
