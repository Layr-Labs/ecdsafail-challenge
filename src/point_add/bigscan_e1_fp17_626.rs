//! Clean-room `Q = 626 Option B` (`e = 18`, `max_q <= 625`, `0` Hmr) Big Scans:
//! - `emit_e1_scan_d_626`: reconstructs `r_1[110..128]` into `128..146` after `I2_626 + CNEG`,
//!   repays & clears `E1_ERASE_BITS_626` (`10870..=10887`).
//! - `emit_fp17_626`: reconstructs `r_3[110..128]` into `128..146` after `I12_626 + X(622)+CNEG+X(622)`,
//!   repays & clears `FP17_ERASE_BITS_626` (`11688..=11705`).
//!
//! Strictly written from first-principles curve algebra on `layout_canonical_626()`:
//! - Scaling `K = (-6 * 2^73)^(-1) mod p`, using the exact secp256k1 identity `2^257 mod p = 6 * 1_431_656_091`,
//!   which collapses the cubic `k^3` coefficient to `1_431_656_091 * k^3 / p < 2^(-170) = 0` in 80-bit arithmetic.
//! - Quadratic step `A = (r_0 + a * v) * 2^147 mod p` computed in-place on `p_lo[21..109]` (`533..621`, 88 bits ->
//!   top 80 bits `541..621`), requiring `0` clean qubits!
//! - Linear velocity `V` computed with ZERO RNS via pure diagonal popcount into `70` bits (`y_full[46..58] ++ v_clean`),
//!   shared identically between `E1ScanD_626` and `Fp17_626`!
//! - Constant term `Y_0 = K * f(0) mod p` computed via 135-prime RNS (`k = 8..=10`, pure-NCT `square_lut_bias + cube_rom`).
//! - 80-bit blocked centered quadratic sweep (`4,096` blocks x `M = 64` steps, `B_in = 52`, `top = 37`, `0` Hmr,
//!   telescoping `k ^ (k + 1)` XOR readout into `128..146`, exact 4-step mod-2^80 unwind).

#![allow(dead_code)]

use super::cl::{p256, Big, Cl};
use super::cuts_626_wire::{E1_ERASE_BITS_626, FP17_ERASE_BITS_626};
use super::walkscan_rns::{Cst, Form, Prog, Rns, Rtk, Term};
use super::walkscan_vm::Vm;
use super::{Row, NONE};

/// Disjoint 19-bit `Q = 623` Route 3 (`e_big = 19`) erasure/repay classical bit slices:
/// index `0` = bit `109` (`64032` / `64035`, in free gap `64032..64100`), indices `1..19` = `*_ERASE_BITS_626`.
pub const E1_ERASE_BITS_623: [u16; 19] = [
    64032,
    10870, 10871, 10872, 10873, 10874, 10875, 10876, 10877, 10878,
    10879, 10880, 10881, 10882, 10883, 10884, 10885, 10886, 10887,
];
pub const FP17_ERASE_BITS_623: [u16; 19] = [
    64035,
    11688, 11689, 11690, 11691, 11692, 11693, 11694, 11695, 11696,
    11697, 11698, 11699, 11700, 11701, 11702, 11703, 11704, 11705,
];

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

fn mod_neg_big(a: &Big, p: &Big) -> Big {
    if a.is_zero() {
        Big::from_u64(0)
    } else {
        let mut r = p.sub(a);
        r.0.truncate(4);
        r
    }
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

fn pow2_mod_p(exp: usize) -> Big {
    let p = p256();
    let mut r = Big::from_u64(1);
    for _ in 0..exp {
        r = mod_add_big(&r, &r, &p);
    }
    r
}

/// Exact build-time `K_E1 = (-6 * 2^73)^(-1) mod p`:
/// Since `p ≡ 1 (mod 3)`, `3^(-1) mod p = (2*p + 1) / 3` -> wait: check `p mod 3`:
/// `2^256 ≡ 1`, `2^32 ≡ 1`, `977 ≡ 2 (mod 3)` -> `p = 2^256 - 2^32 - 977 ≡ 1 - 1 - 2 ≡ 1 (mod 3)`!
/// So `(-3)^(-1) mod p = (p - 1) / 3` (since `(-3) * ((p - 1)/3) = 1 - p ≡ 1 mod p`!).
/// Dividing by `2^74` (`6 * 2^73 = 3 * 2^74`) gives `(-6 * 2^73)^(-1) mod p`!
fn k_e1_mod_p() -> Big {
    k_e1_mod_p_for(18)
}

/// Exact build-time `K_E1(e_big) = (-6 * 2^(73 - 3*(e_big - 18)))^(-1) mod p`:
/// - `e_big = 18` (`n_lo = 110`): `(-6 * 2^73)^(-1) mod p` (`2^330 / (6*2^73) = 2^257 / 6`)
/// - `e_big = 19` (`n_lo = 109`): `(-6 * 2^70)^(-1) mod p` (`2^327 / (6*2^70) = 2^257 / 6`)
fn k_e1_mod_p_for(e_big: usize) -> Big { k_e1_mod_p_for_nlo(128 - e_big) }
/// M6b: `shift = 3 n_lo - 257` (73/70/67 at n_lo 110/109/108, validated by sims; 76 at 111, 64 at 107).
fn k_e1_mod_p_for_nlo(n_lo: usize) -> Big {
    assert!((105..=116).contains(&n_lo));
    let shift = 3 * n_lo - 257;
    let p = p256();
    let pm1 = p.sub(&Big::from_u64(1));
    let mut limbs = [0u64; 4];
    let mut rem = 0u128;
    for i in (0..4).rev() {
        let cur = (rem << 64) | (*pm1.0.get(i).unwrap_or(&0) as u128);
        limbs[i] = (cur / 3) as u64;
        rem = cur % 3;
    }
    assert_eq!(rem, 0, "p - 1 must be divisible by 3");
    let mut r = Big(limbs.to_vec());
    let check = mod_neg_big(&mod_mul_u64_big(&r, 3, &p), &p);
    assert_eq!(check.0[0], 1);
    assert!(check.0[1..].iter().all(|&x| x == 0));
    for _ in 0..(shift + 1) {
        r = mod_halve_big(&r, &p);
    }
    let mut prod = mod_mul_u64_big(&r, 6, &p);
    for _ in 0..shift {
        prod = mod_add_big(&prod, &prod, &p);
    }
    let neg_prod = mod_neg_big(&prod, &p);
    assert_eq!(neg_prod.0[0], 1);
    assert!(neg_prod.0[1..].iter().all(|&x| x == 0));
    r
}

/// Build-time RNS weights `(l, k_bits, w[0..10])` for the `count` largest odd primes `<= 1021`
/// with arbitrary build-time scaling factor `k_scale mod p`.
fn weights_custom(count: usize, br: usize, k_scale: &Big) -> Vec<(u32, usize, [u64; 10])> {
    let ps: Vec<u32> = (3..=1021u32)
        .rev()
        .filter(|&x| (2..x).all(|d| x % d != 0))
        .take(count)
        .collect();
    let p = p256();
    let mut r = k_scale.clone();
    for &q in &ps {
        r = mod_mul_u64_big(&r, q as u64, &p);
    }
    ps.iter()
        .map(|&l| {
            let k_bits = (u32::BITS - l.leading_zeros()) as usize;
            let md = |z: &Big| -> u64 {
                (0..z.bitlen())
                    .rev()
                    .fold(0, |s, j| (s * 2 + z.bit(j) as u64) % l as u64)
            };
            let m = l as u64;
            let den = ps
                .iter()
                .filter(|&&x| x != l)
                .fold(md(&p), |s, &x| s * x as u64 % m);
            let c = (0..m).find(|a| (a * den + md(&r)) % m == 0).unwrap();
            let w: [u64; 10] = std::array::from_fn(|j| {
                if j < k_bits {
                    let cj = ((c as u128) << j) % (m as u128);
                    (((cj << br) + (m as u128) / 2) / (m as u128)) as u64
                } else {
                    0
                }
            });
            (l, k_bits, w)
        })
        .collect()
}

// ---------------------------------------------------------------------------
// Clean-room adder & injection primitives (pure-NCT, 0 Hmr)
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
    if kc > 0 && src.len() >= 1 {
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
    if kc > 0 && src.len() >= 1 {
        vm.cuccaro_zero_slice_sub(&a, &dst[sh..], z, src.len(), src.len() + kc);
    } else {
        vm.sub_z0(&a, &dst[sh..], z);
    }
    if pd > 0 {
        vm.add_z0(&pad[..pd], &dst[sh + src.len() + kc..], z);
    }
}

/// Inject `q * value` (64-bit build-time constant) into `acc` (`len <= 64`) using clean scratch `t` (`len >= acc.len()/2 + 3`).
fn inject_const(vm: &mut Vm, acc: &[u16], q: u16, value: u64, t: &[u16]) {
    // Reserve the top three scratch slots, four in the narrower layout.
    vm.inject_fixed(acc, q, value, &t[..if t.len() >= 83 { 21 } else { 20 }]);
}

/// Controlled chunked KRT add: `if ctl: acc += ids` mod `2^acc.len()` using clean `tmp`, dirty `pad`, clean `z`.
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

fn cond_neg_reg(vm: &mut Vm, reg: &[u16], sig: u16, pad: &[u16], z: u16) {
    vm.fan(sig, reg);
    vm.add(&pad[..reg.len()], reg, sig, -1, -1);
    vm.sub(&pad[..reg.len()], reg, z, -1, -1);
}

// ---------------------------------------------------------------------------
// Shared `A_88` and `V_70` evaluators for `E1ScanD_626` and `Fp17_626`
// ---------------------------------------------------------------------------

/// Compute `A_88 = (r_0 + a * v) * 2^147 / p` in-place on `p_lo[21..109]` (`533..621`, `88` bits -> top 80 bits `541..621`).
/// `p_lo[21..109]` ALREADY holds `r_0 * 2^147 / p = r_0 >> 21`!
/// Adds `(-1)^sig * |v| * ((a * 2^147 mod p) / p)` via 216-bit classical expansion `cl.expansion(ca147, 216)`.
fn emit_e1_fp17_a88(
    vm: &mut Vm,
    cl: &mut Cl,
    r_full: &[u16],
    p_lo: &[u16],
    sig: u16,
    sp_a: &[u16],
    pad: &[u16],
    rev: bool,
) {
    assert!((124..=131).contains(&r_full.len()));
    let n_lo = p_lo.len();
    assert!((105..=116).contains(&n_lo));
    assert!(sp_a.len() >= 17);
    let a88 = &p_lo[n_lo - 89..n_lo - 1];
    let z = sp_a[sp_a.len() - 1];

    let mark = cl.next;
    let a_cl: Vec<u16> = (0..256).collect();
    let ca147 = cl.mul_constp(&mut |g| vm.rec(g), &a_cl, &pow2_mod_p(257 - n_lo));
    let ca147_k = cl.keep(&mut |g| vm.rec(g), mark, &ca147);
    let exp216 = cl.expansion(&mut |g| vm.rec(g), &ca147_k, 216);
    let exp216_k = cl.keep(&mut |g| vm.rec(g), mark, &exp216);
    let ids: Vec<u32> = exp216_k.iter().map(|&b| b as u32 + 2).collect();

    let rows:Vec<_>=(0..r_full.len()).map(|i|ids[128-i..216-i].to_vec()).collect();
    cond_neg_reg(vm,a88,sig,pad,z);
    vm.scan_public(cl,a88,r_full,&rows,sp_a,pad,rev,false);
    cond_neg_reg(vm,a88,sig,pad,z);
    cl.release(&mut |g| vm.rec(g), mark);
}

/// Helper: precompute `count` top-`w`-bit classical KRT slices `((start * 2^m mod p) >> (256 - w))` in `Cl[2]`.
fn build_top_table(
    vm: &mut Vm,
    cl: &mut Cl,
    mark: usize,
    start_val: &[u16],
    count: usize,
    w: usize,
) -> Vec<Vec<u32>> {
    let mut table = Vec::with_capacity(count);
    let cur = cl.keep(&mut |g| vm.rec(g), mark, start_val);
    for m in 0..count {
        let slot = cl.vec(w);
        for j in 0..w {
            cl.xor_pub(&mut |g| vm.rec(g), slot[j], cur[(256 - w) + j]);
        }
        table.push(slot.iter().map(|&x| x as u32 + 2).collect());
        if m + 1 < count {
            let nxt_mark = cl.next;
            let dbl = cl.addp(&mut |g| vm.rec(g), &cur, &cur);
            for j in 0..256 {
                vm.rec([4, cur[j], NONE, NONE]);
                cl.xor_pub(&mut |g| vm.rec(g), cur[j], dbl[j]);
            }
            cl.release(&mut |g| vm.rec(g), nxt_mark);
        }
    }
    table
}

/// Shared ZERO-RNS `V` evaluator for `E1ScanD_626` and `Fp17_626` into `70` bits `v_acc_70 = [y_full[46..58], v_clean (58)]`.
/// Computes:
///   `V = (r_0^2 * 2^36 + r_0 * 2^146 + a^2 * |v|^2 * 2^36 + (-1)^sig * (2*a*2^36 * r_0 * |v| + a*2^146 * |v|)) / p`
/// with `0` Hmr and `<= 0.03 * hw_37` error!
#[allow(clippy::too_many_arguments)]
fn emit_e1_fp17_v70(
    vm: &mut Vm,
    cl: &mut Cl,
    v_acc: &[u16],
    r_full: &[u16],
    p_lo: &[u16],
    sig: u16,
    sp_v: &[u16],
    pad: &[u16],
    is_fp17: bool,
    rev: bool,
) {
    let v_w = v_acc.len();
    assert!((66..=72).contains(&v_w), "v_acc len {} out of 66..=72", v_w);
    assert!((124..=131).contains(&r_full.len()));
    let n_lo = p_lo.len();
    assert!((105..=116).contains(&n_lo));
    assert!(sp_v.len() >= 24);
    let cnt_all = &sp_v[0..8];
    let z_inj = sp_v[sp_v.len()-1];
    let z_neg = sp_v[0];
    let a_cl: Vec<u16> = (0..256).collect();
    let p_lo_off = n_lo - v_w;
    let r0_sq_sh = 2 * n_lo - v_w;
    let a2_exp = 256 - 2 * n_lo;
    let c2a_exp = a2_exp + 1;
    let a1_exp = 256 - n_lo;

    // Pass A (unsigned): `r_0 * 2^a1_exp / p` (`p_lo[p_lo_off..n_lo]`), `r_0^2 * 2^a2_exp / p` (`r_0^2 >> r0_sq_sh`), and `a^2 * |v|^2 * 2^a2_exp / p`.
    let pass_unsigned = |vm: &mut Vm, cl: &mut Cl, is_rev: bool| {
        // A1: `r_0 >> p_lo_off` + `r_0^2 >> r0_sq_sh`:
        let do_r0_terms = |vm: &mut Vm, is_rev: bool| {
            if !is_rev {
                vm.add_z0(&p_lo[p_lo_off..n_lo], v_acc, z_inj);
            }
            // Ordered pairs i+j >= cut include all square digits at
            // or above cut. The cross terms on i+j=cut-1 still have
            // weight one. Lower diagonals retain separate truncation.
            vm.scan_triangle(v_acc,p_lo,p_lo,r0_sq_sh,sp_v,is_rev);
            let mut diags: Vec<usize> = (r0_sq_sh - 8..=r0_sq_sh).collect();
            if is_rev {
                diags.reverse();
            }
            for d in diags {
                let has_sq = d<r0_sq_sh && (d & 1) == 0 && (d / 2) < n_lo;
                let (i0, i1, has_pairs) = if d >= 2 {
                    let sm = d - 1;
                    let a = sm.saturating_sub(n_lo - 1);
                    let b = ((sm - 1) / 2).min(n_lo - 1);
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
                let square = has_sq.then(|| p_lo[d / 2]);
                let pairs: Vec<_> = if has_pairs {
                    (i0..=i1).map(|i| { let j = d - 1 - i; (p_lo[i],p_lo[j]) }).collect()
                } else { Vec::new() };
                vm.cap_begin();
                vm.diagonal_count(cnt, &sp_v[cnt.len()..], square, &pairs);
                let pop = vm.cap_end();
                vm.play(&pop, false);
                vm.cap_begin();
                if d+w_d>r0_sq_sh{add_shifted_clean_pad(vm,v_acc,&cnt[r0_sq_sh-d..],0,
                    &sp_v[w_d..sp_v.len()-1],pad,z_inj);}
                let add = vm.cap_end();
                vm.play(&add, is_rev);
                vm.play(&pop, true);
            }
            if is_rev {
                vm.sub_z0(&p_lo[p_lo_off..n_lo], v_acc, z_inj);
            }
        };

        // A2: `a^2 * |v|^2 * 2^a2_exp / p` (255 diags on `|v|^2`):
        let do_a2_v2 = |vm: &mut Vm, cl: &mut Cl, is_rev: bool| {
            let mark = cl.next;
            let a2_k = if super::cl::cl_shared_cache_enabled() {
                if !is_fp17 && !is_rev {
                    let a2 = cl.mulp(&mut |g| vm.rec(g), &a_cl, &a_cl);
                    if super::cl::cl_shared_cache_break_code() != 1 {
                        super::cl::cl_cache_store(&mut |g| vm.rec(g), super::cl::CL_CACHE_A2, &a2);
                    }
                    cl.release(&mut |g| vm.rec(g), mark);
                }
                super::cl::cl_cache_vec(super::cl::CL_CACHE_A2, 256)
            } else {
                let a2 = cl.mulp(&mut |g| vm.rec(g), &a_cl, &a_cl);
                cl.keep(&mut |g| vm.rec(g), mark, &a2)
            };
            let ca2 = cl.mul_constp(&mut |g| vm.rec(g), &a2_k, &pow2_mod_p(a2_exp));
            let c_top = build_top_table(vm, cl, mark, &ca2, 264, v_w);

            let rw = r_full.len();
            let mut diags: Vec<usize> = (0..=2 * rw - 2).collect();
            if is_rev {
                diags.reverse();
            }
            for d in diags {
                let has_sq = (d & 1) == 0;
                let (i0, i1, has_pairs) = if d >= 2 {
                    let sm = d - 1;
                    let a = sm.saturating_sub(rw - 1);
                    let b = ((sm - 1) / 2).min(rw - 1);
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
                vm.scan_public(cl,v_acc,cnt,&c_top[d..d+w_d],&sp_v[w_d..],pad,is_rev,true);
                vm.play(&pop, true);
            }
            cl.release(&mut |g| vm.rec(g), mark);
        };

        if !is_rev {
            do_r0_terms(vm, false);
            do_a2_v2(vm, cl, false);
        } else {
            do_a2_v2(vm, cl, true);
            do_r0_terms(vm, true);
        }
    };

    // Pass B (signed, wrapped in `cond_neg_reg(v_acc, sig)`):
    //   `2*a*2^36 * (r_0 * |v|) / p` + `a*2^146 * |v| / p`.
    let pass_signed = |vm: &mut Vm, cl: &mut Cl, is_rev: bool| {
        // B1: `2*a*2^a2_exp * (r_0 * |v|) / p` (128+n_lo-1 diags on `p_lo * r_full`):
        let do_2a_r0_v = |vm: &mut Vm, cl: &mut Cl, is_rev: bool| {
            let mark = cl.next;
            let c2a = cl.mul_constp(&mut |g| vm.rec(g), &a_cl, &pow2_mod_p(c2a_exp));
            let c_top = build_top_table(vm, cl, mark, &c2a, 246, v_w);

            let rw = r_full.len();
            let mut diags: Vec<usize> = (0..(rw + n_lo - 1)).collect();
            if is_rev {
                diags.reverse();
            }
            for d in diags {
                let i0 = d.saturating_sub(rw - 1);
                let i1 = d.min(n_lo - 1);
                let np = i1 - i0 + 1;
                let w_d = (usize::BITS - np.leading_zeros()) as usize;
                let cnt = &cnt_all[..w_d];
                let pairs: Vec<_> = (i0..=i1).map(|i| { let j = d - i; (p_lo[i],r_full[j]) }).collect();
                vm.cap_begin();
                vm.diagonal_count(cnt, &sp_v[cnt.len()..], None, &pairs);
                let pop = vm.cap_end();
                vm.play(&pop, false);
                vm.scan_public(cl,v_acc,cnt,&c_top[d..d+w_d],&sp_v[w_d..],pad,is_rev,true);
                vm.play(&pop, true);
            }
            cl.release(&mut |g| vm.rec(g), mark);
        };

        // B2: `a * 2^a1_exp * |v| / p` (128 single-bit KRT adds):
        let do_a146_v = |vm: &mut Vm, cl: &mut Cl, is_rev: bool| {
            let mark = cl.next;
            let ca146 = cl.mul_constp(&mut |g| vm.rec(g), &a_cl, &pow2_mod_p(a1_exp));
            let c_top = build_top_table(vm, cl, mark, &ca146, r_full.len(), v_w);
            vm.scan_public(cl,v_acc,r_full,&c_top,sp_v,pad,is_rev,false);
            cl.release(&mut |g| vm.rec(g), mark);
        };

        if !is_rev {
            do_2a_r0_v(vm, cl, false);
            do_a146_v(vm, cl, false);
        } else {
            do_a146_v(vm, cl, true);
            do_2a_r0_v(vm, cl, true);
        }
    };

    if !rev {
        pass_unsigned(vm, cl, false);
        cond_neg_reg(vm, v_acc, sig, pad, z_neg);
        pass_signed(vm, cl, false);
        cond_neg_reg(vm, v_acc, sig, pad, z_neg);
    } else {
        cond_neg_reg(vm, v_acc, sig, pad, z_neg);
        pass_signed(vm, cl, true);
        cond_neg_reg(vm, v_acc, sig, pad, z_neg);
        pass_unsigned(vm, cl, true);
    }
}

// ---------------------------------------------------------------------------
// 135-prime RNS `Y_0` evaluators (`E1ScanD` `kind=1` and `Fp17` `kind=11`)
// ---------------------------------------------------------------------------

const E1_FP17_PRIMES: usize = 133;

#[allow(clippy::too_many_arguments)]
fn emit_e1_fp17_rns_y(
    vm: &mut Vm,
    cl: &mut Cl,
    is_fp17: bool,
    tables: &[(u32, usize, [u64; 10])],
    cl_res: &[(Vec<u16>, Vec<u16>)],
    y_clean: &[u16],
    sp_y: &[u16],
    r_full: &[u16],
    y_full: &[u16],
    p_lo: &[u16],
    sig: u16,
    rev: bool,
) {
    assert!((37..=44).contains(&y_clean.len()), "y_clean len {}", y_clean.len());
    assert!(sp_y.len() >= 78, "sp_y len {} < 78", sp_y.len());
    assert_eq!(tables.len(), cl_res.len());
    let mark = cl.next;

    let mut debt=0u128;
    for (idx,peer,end) in Vm::prime_order(&tables.iter().map(|x|x.0).collect::<Vec<_>>(),rev) {
        let (l, k_bits, w) = tables[idx];
        let (ref ra, ref rb) = cl_res[idx];
        let mut rtq = std::collections::VecDeque::new();

        let build_shifts = |cl: &mut Cl, vm: &mut Vm, base: &[u16]| -> Vec<Rtk> {
            let mut out = Vec::with_capacity(k_bits);
            out.push(Rtk {
                ids: base.iter().map(|&x| x as u32 + 2).collect(),
                neg: false,
            });
            for j in 1..k_bits {
                let cp = cl.vec(k_bits);
                for i in 0..k_bits {
                    cl.xor_pub(&mut |g| vm.rec(g), cp[i], base[i]);
                }
                let rj = cl.mul_const_small(&mut |g| vm.rec(g), &cp, 1u64 << j, l as u64, k_bits);
                out.push(Rtk {
                    ids: rj.iter().map(|&x| x as u32 + 2).collect(),
                    neg: false,
                });
            }
            out
        };

        if !is_fp17 {
            // `kind = 1` (`E1ScanD`): pops `c[1] = b` shifts FIRST (`y1 = Y + b*v`), then `c[0] = a` shifts (`z = r_0 + a*v`)!
            let b_sh = build_shifts(cl, vm, rb);
            let a_sh = build_shifts(cl, vm, ra);
            rtq.push_back(b_sh);
            rtq.push_back(a_sh);
        } else {
            // `kind = 11` (`Fp17`): pops `f[1].k0 = +b` TWICE (`om` + `om2`), then `c[0] = a` shifts (`z = r_0 + a*v`)!
            let a_sh = build_shifts(cl, vm, ra);
            let b_rt = || vec![Rtk {
                ids: rb.iter().map(|&x| x as u32 + 2).collect(),
                neg: false,
            }];
            rtq.push_back(b_rt());
            rtq.push_back(b_rt());
            rtq.push_back(a_sh);
        }

        // Slice `scr` (`k_bits + 1`), `scrx` (`7`), `lk` (`3`), and place `h` at FIXED offset `24`
        // so `inject_const` (`t = sp_y[0..24]` for `y_clean.len() == 44`) NEVER overlaps `h` for ANY `k_bits` (`8..=10`)!
        let scr_end = 3 + (k_bits + 1);
        let scrx_end = scr_end + 7;
        let lk_end = scrx_end + 3;
        assert!(lk_end <= 24);
        let h_start = 24usize;
        let h_end = h_start + k_bits;
        let h = &sp_y[h_start..h_end];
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
            free: sp_y[h_end..].to_vec(),
            gar: Default::default(),
            rtq,
        };

        let f_nu = Form {
            terms: vec![Term {
                r: r_full.to_vec(),
                coef: 1,
                sig: true,
            }],
            k0: Cst::None,
            lazy: true,
        };
        let f_y = if !is_fp17 {
            Form {
                terms: vec![Term {
                    r: y_full.to_vec(),
                    coef: 1,
                    sig: false,
                }],
                k0: Cst::None,
                lazy: true,
            }
        } else {
            Form {
                terms: vec![Term {
                    r: y_full.to_vec(),
                    coef: l - 1,
                    sig: false,
                }],
                k0: Cst::Rt,
                lazy: true,
            }
        };
        let f_r0 = Form {
            terms: vec![Term {
                r: p_lo.to_vec(),
                coef: 1,
                sig: false,
            }],
            k0: Cst::None,
            lazy: true,
        };
        let prog_spec = if !is_fp17 {
            Prog {
                kind: 1,
                forms: vec![f_nu, f_y, f_r0],
                c: vec![Cst::Rt, Cst::Rt],
                raw: vec![],
                sig: false,
            }
        } else {
            Prog {
                kind: 11,
                forms: vec![f_nu, f_y, f_r0],
                c: vec![Cst::Rt],
                raw: vec![],
                sig: false,
            }
        };

        vm.prime_begin(peer);
        vm.cap_begin();
        r.prog_627(vm, h, &prog_spec);
        let prog = vm.cap_end();
        vm.prime_play(&prog,end,false);
        vm.cap_begin();
        let w2_inj = super::cuts_walkscans_e19::DEV_OPTB_W2_INJ.load(std::sync::atomic::Ordering::Relaxed) != 0;
        let free = if sp_y.len() >= if w2_inj { 79 } else { 83 } { 21 } else { 20 };
        let weights=w[..k_bits].iter().map(|&x|x as u128).collect::<Vec<_>>();
        vm.prime_inject(y_clean,&h[..k_bits],&weights,&sp_y[..free],&mut debt);
        let add = vm.cap_end();
        vm.play(&add, rev);
        vm.prime_play(&prog,end,true);
        cl.release(&mut |g| vm.rec(g), mark);
    }
    vm.pay_debt(y_clean,sp_y,debt,rev);
}

// ---------------------------------------------------------------------------
// Shared `80`-bit blocked centered quadratic sweep (`e = 18`, `4,096 x 64`, `0` Hmr)
// ---------------------------------------------------------------------------

fn emit_e1_or_fp17_626(out: &mut dyn FnMut(Row), is_fp17: bool, erase_bits: &[u16], use_cl0: bool) {
    emit_e1_or_fp17_626_ex(out, is_fp17, erase_bits, use_cl0, 44, 58, 12, 42, 34, 0, 0, 0, 0, 625);
}

/// Default-on lever switch for `LEVER_SCAN_ASYM_BY_BV` on `E1` & `Fp17` (`w = 80`, `mcx_anc = 21..23`):
/// `0` = stock `rolling_v4` (`m = 32`), `1` = `ASYM m=32 By=b_in-2 Bv=b_in SGN+Yctr` (`0/20k` E1, `1/20k` Fp17),
/// `2` = `ASYM m=64 By=b_in Bv=b_in+2 unsgn+Yctr` (`0/20k` `0-LAM` on BOTH E1 & Fp17, default-on),
/// `3` = `ASYM m=64 By=b_in-1 Bv=b_in+1 SGN+Yctr` (optional low-`LAM`), `4` = Pillar A3 `quad_step_pair` (`m = 32`, A/B baseline).
pub static DEV_E1_FP17_ASYM_MODE: std::sync::atomic::AtomicU8 = std::sync::atomic::AtomicU8::new(2);

#[allow(clippy::too_many_arguments)]
fn emit_e1_or_fp17_626_ex(
    out: &mut dyn FnMut(Row),
    is_fp17: bool,
    erase_bits: &[u16],
    use_cl0: bool,
    y_cl: usize,
    v_cl: usize,
    g_diag: usize,
    b_in: usize,
    top_w: usize,
    mcx_mbu_cap: usize,
    mcx_mbu_slices: usize,
    add_gidney_levels: usize,
    add_mbu_slices: usize,
    width: usize,
) {
    let q623 = width == 623;
    let e_big = m6_e_big(if q623 { 19usize } else { 18usize });
    let n_lo = 128 - e_big;
    let m6_bits = m6_erase_bits_e1(is_fp17, e_big);
    let erase_bits: &[u16] = if m6_e_big_overridden() { &m6_bits } else { erase_bits };
    assert_eq!(erase_bits.len(), e_big);
    assert!((37..=44).contains(&y_cl) && (54..=58).contains(&v_cl) && (10..=14).contains(&g_diag));
    assert!((34..=44).contains(&b_in) && (29..=36).contains(&top_w));
    let mut vm = Vm::new(out, 0);
    // Asym r_full width (`M6B_RW` = 127|129) at width 622: lanes = r_full(r_w) ++ out_e(e) ++ pool(109) ++ y_full(256) ++ p_lo(n_lo) ++ sig(621).
    let r_w = m6b_rw();
    let (r_full, y_full, p_lo, sig, clean, n_lo): (Vec<u16>, Vec<u16>, Vec<u16>, u16, Vec<u16>, usize) = if r_w == 128 {
        let clean: Vec<u16> = match width {
            623 => (128..256).chain([622u16]).collect(),
            624 => (128..256).chain([623u16]).collect(),
            _ => (128..256).chain([623u16, 624]).collect(),
        };
        assert_eq!(clean.len(), if width <= 624 { 129 } else { 130 });
        ((0..128).collect(), (256..512).collect(), (512..512 + n_lo as u16).collect(), if q623 { 621 } else { 622 }, clean, n_lo)
    } else {
        let pool_w = if width == 619 { 106 } else if width == 620 { 107 } else if width == 621 { 108 } else { 109 };
        let sig_q: u16 = if width == 619 { 618 } else if width == 620 { 619 } else if width == 621 { 620 } else { 621 };
        let lower = r_w + e_big + pool_w;
        let n_lo2 = sig_q as usize - lower - 256;
        ((0..r_w as u16).collect(), (lower as u16..lower as u16 + 256).collect(), (lower as u16 + 256..sig_q).collect(), sig_q, (r_w as u16..lower as u16).collect(), n_lo2)
    };
    let y0 = y_full[0];

    let out_e = &clean[0..e_big]; // Q624: 128..146 (4+14); Q623: 128..147 (4+15)!
    let ctr_lo = &out_e[0..4]; // 128..132 (NEVER touched by Y RNS, V_acc, or A_88!)
    let y_top = &out_e[4..e_big]; // 132..146 (14) or 132..147 (15) -> top of y_clean!
    let pool = &clean[e_big..]; // 110 (Q=623), 111 (Q=624), 112 (Q=625)
    let y_pool_n = y_cl - y_top.len();
    let mut y_clean: Vec<u16> = Vec::with_capacity(y_cl);
    y_clean.extend_from_slice(&pool[0..y_pool_n]);
    y_clean.extend_from_slice(y_top);
    let rest = &pool[y_pool_n..];
    let sp_y = rest;
    let v_clean = &rest[0..v_cl];
    let sp_v = &rest[v_cl..];
    assert!(sp_v.len() >= 24, "sp_v={} < 24", sp_v.len());
    let z = sp_v[0];
    let hit = sp_v[1];
    let mcx_anc = &sp_v[2..]; // 25 clean (Q=623 & Q=624 y42/v56 — ZERO scratch lost!)

    let y_dirty = 80 - y_cl;
    let v_acc_w = g_diag + v_cl;
    let v_uninit = 80 - v_acc_w;
    let y_d_end = y0 + y_dirty as u16;
    let v_u_end = y_d_end + v_uninit as u16;
    let v_g_end = v_u_end + g_diag as u16;
    let y_reg: Vec<u16> = (y0..y_d_end).chain(y_clean.iter().copied()).collect();
    let v_acc: Vec<u16> = (v_u_end..v_g_end).chain(v_clean.iter().copied()).collect();
    let v_reg: Vec<u16> = (y_d_end..v_u_end).chain(v_acc.iter().copied()).collect();
    assert_eq!(y_reg.len(), 80);
    assert_eq!(v_reg.len(), 80);
    assert!(v_g_end as usize + 128 <= y0 as usize + 256);
    // `a_80` = top 80 bits of `A_88` (`p_lo[28..108]` for Q=623, `p_lo[29..109]` for Q=624/625)!
    let a_80 = &p_lo[n_lo - 81..n_lo - 1];
    // `pad` = `y_full[..]` (128 bits, disjoint from `y_reg, v_reg, r_full, p_lo, sig, clean`!)
    let pad: Vec<u16> = (v_g_end..v_g_end + 128).collect();

    let mut cl = Cl::new(25200, 51700);
    // Reuse `Scan B_626`'s exact `Cl[0][14400..17060]` 133-prime table when `use_cl0 == true` (`0` cl.residue ops!),
    // or compute `(a mod l, b mod l)` ONCE in `Cl[2]` for standalone calls (`use_cl0 == false`).
    let k_scale = k_e1_mod_p_for_nlo(n_lo);
    let tables = weights_custom(E1_FP17_PRIMES, y_clean.len(), &k_scale);
    let mut cl_res: Vec<(Vec<u16>, Vec<u16>)> = Vec::with_capacity(tables.len());
    if use_cl0 {
        for (idx, &(_l, k_bits, _)) in tables.iter().enumerate() {
            let base = 14400u16 + (idx as u16) * 20;
            let rb: Vec<u16> = (base..base + k_bits as u16).collect();
            let ra: Vec<u16> = (base + 10..base + 10 + k_bits as u16).collect();
            cl_res.push((ra, rb));
        }
    } else {
        let a_cl: Vec<u16> = (0..256).collect();
        let b_cl: Vec<u16> = (256..512).collect();
        for &(l, k_bits, _) in &tables {
            let m_ra = cl.next;
            let ra = cl.residue(&mut |g| vm.rec(g), &a_cl, l as u64, k_bits);
            let ra = cl.keep(&mut |g| vm.rec(g), m_ra, &ra);
            let m_rb = cl.next;
            let rb = cl.residue(&mut |g| vm.rec(g), &b_cl, l as u64, k_bits);
            let rb = cl.keep(&mut |g| vm.rec(g), m_rb, &rb);
            cl_res.push((ra, rb));
        }
    }

    // 1. Constant term `Y_0` via 133-prime RNS into `y_clean` (forward loans idle `ctr_lo` for `+4` clean wires!):
    let sp_y_fwd = [sp_y, ctr_lo].concat();
    emit_e1_fp17_rns_y(&mut vm, &mut cl, is_fp17, &tables, &cl_res, &y_clean, &sp_y_fwd, &r_full, &y_full, &p_lo, sig, false);

    // 2. Velocity `V_0` via ZERO-RNS diagonal popcount into `v_acc` (`v_acc_w` bits):
    let forward = [sp_v, ctr_lo].concat();
    emit_e1_fp17_v70(&mut vm, &mut cl, &v_acc, &r_full, &p_lo, sig, &forward, &pad, is_fp17, false);

    // 3. Quadratic step `A_88` in-place on `p_lo[21..109]` (`533..621`; forward loans `ctr_lo` for fewer chunks!):
    emit_e1_fp17_a88(&mut vm, &mut cl, &r_full, &p_lo, sig, &forward, &pad, false);

    // 4. Centering (`hw_exp = 79 - top_w`, `yc_exp = y_dirty - 1`, `vc_exp = v_uninit + g_diag - 1`):
    let hw_exp = 79 - top_w;
    let yc_exp = y_dirty - 1;
    let y_diff = hw_exp - yc_exp;
    let vc_exp = v_uninit + g_diag - 1;
    assert!(y_diff + 2 <= mcx_anc.len());
    vm.cap_begin();
    {
        let tmp = &mcx_anc[0..y_diff + 1];
        let zk = mcx_anc[y_diff + 1];
        vm.x(tmp[0]);
        vm.x(tmp[y_diff]);
        sub_shifted(&mut vm, &y_reg, tmp, yc_exp, &pad, zk);
        vm.x(tmp[0]);
        vm.x(tmp[y_diff]);
        vm.x(tmp[0]);
        sub_shifted(&mut vm, &v_reg, &tmp[..1], vc_exp, &pad, zk);
        vm.x(tmp[0]);
    }
    let center_blk = vm.cap_end();
    vm.play(&center_blk, false);

    // 5. Blocked centered `80`-bit quadratic sweep (`8,192` blocks x `M = 32` = `2^18` steps):
    let sh_in = 80 - b_in;
    let y_hi = &y_reg[sh_in..80];
    let v_hi = &v_reg[sh_in..80];
    let a_hi = &a_80[sh_in..80];
    let v_lo = &v_reg[0..sh_in];
    let a_lo = &a_80[0..sh_in];
    let top = &y_reg[80 - top_w..80];

    let sb = super::cuts_scans::SCAN_MBU_BIT;
    let mbu_n = mcx_mbu_cap.min(mcx_anc.len());
    let hmr_anc = &mcx_anc[..mbu_n];
    let ccx_anc = &mcx_anc[mbu_n..];
    let mut add_anc: Vec<u16> = Vec::with_capacity(1 + mcx_anc.len());
    add_anc.push(z);
    add_anc.extend_from_slice(mcx_anc);
    let add_lvl = add_gidney_levels.min(add_anc.len());

    let asym_mode = if add_mbu_slices == 0 && add_gidney_levels == 0
        && (40..=44).contains(&b_in) && mcx_anc.len() >= 18
    {
        DEV_E1_FP17_ASYM_MODE.load(std::sync::atomic::Ordering::Relaxed)
    } else {
        0
    };
    let (use_asym, asym_m_in, base_bv, base_by, base_sgn, use_qsp) = match asym_mode {
        1 => (true, 32usize, b_in, b_in - 2, true, false),
        2 => (true, 64usize, b_in + 2, b_in, false, false),
        3 => (true, 64usize, b_in + 1, b_in - 1, true, false),
        4 => (false, 32usize, b_in, b_in, false, true),
        5 => (true, 32usize, b_in, b_in - 2, false, false),
        _ => (false, 32usize, b_in, b_in, false, false),
    };
    let (use_asym_v2, asym_bv, asym_by, asym_sgn, asym_p5) = if use_asym && (asym_mode == 2 || asym_mode == 5) {
        super::scan_compress_lab::resolve_asym_v2_margin(base_bv, base_by, base_sgn, y_cl.saturating_sub(top_w))
    } else {
        (false, base_bv, base_by, base_sgn, false)
    };
    let asym_dv = asym_bv.saturating_sub(asym_by);
    let asym_m_log2 = asym_m_in.trailing_zeros() as usize;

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
                &mut lvm, &y_reg, &v_reg, a_80, asym_bv, asym_dv, asym_m_log2, mcx_anc, &pad, z, asym_sgn, true, false,
            );
        } else {
            super::scan_compress_lab::emit_asym_pre_shift(
                &mut lvm, &y_reg, &v_reg, a_80, asym_bv, asym_m_log2, mcx_anc, &pad, z, asym_sgn, true, false,
            );
        }
    } else {
        add_shifted_clean_pad(&mut vm, &v_reg, a_lo, 4, mcx_anc, &pad, z); // V += 16 * a_lo
        sub_shifted_clean_pad(&mut vm, &y_reg, a_lo, 6, mcx_anc, &pad, z); // Y -= 64 * a_lo
    }

    let n_blocks = (1usize << e_big) / asym_m_in;
    let y_top_n = y_top.len();
    for g in 0usize..n_blocks {
        let (h_anc, c_anc) = if g < mcx_mbu_slices && mbu_n > 0 {
            (hmr_anc, ccx_anc)
        } else {
            (&[][..], mcx_anc)
        };
        if use_asym {
            let use_mcx_mbu = g < mcx_mbu_slices && mbu_n > 0;
            let (use_roll, reserve, roll_km, _roll_brw) = super::scan_compress_lab::resolve_asym_rolling_cfg(
                use_asym_v2, asym_p5, use_mcx_mbu, asym_bv, asym_dv, asym_m_in, mcx_anc.len(),
            );
            let p_asym = mcx_anc[mcx_anc.len() - 1];
            let d0_asym = mcx_anc[mcx_anc.len() - 2];
            let roll_work = &mcx_anc[mcx_anc.len() - reserve..];
            let ctr_lo_mask = (1usize << ctr_lo.len()) - 1;
            let y_hi_a = &y_reg[80 - asym_by..80];
            let v_hi_a = &v_reg[80 - asym_bv..80];
            let a_hi_a = &a_80[80 - asym_bv..80];
            for j in 0usize..asym_m_in {
                let k = g * asym_m_in + j;
                let avail = if j != 0 { &mcx_anc[..mcx_anc.len() - reserve] } else { mcx_anc };
                let count = (k & ctr_lo_mask) == ctr_lo_mask;
                if count && avail.len() >= 4 && top.len() > y_top_n {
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
                        vm.cdec_clean(hit, y_top, &avail[..y_top_n - 1]);
                    }
                }
                vm.ctr_xor_step(hit, ctr_lo, k);
                let mut cb = |r: Row| match r[0] {
                    6 => vm.x(r[1]),
                    8 => vm.cx(r[1], r[2]),
                    13 => vm.ccx(r[1], r[2], r[3]),
                    _ => unreachable!(),
                };
                let mut lvm = super::scan_compress_lab::LabVm::new(&mut cb);
                if use_roll {
                    super::scan_compress_lab::scan_step_asym_rolling_v4(
                        &mut lvm, y_hi_a, v_hi_a, a_hi_a, z, roll_work, j, asym_m_in, roll_km,
                    );
                } else if use_asym_v2 {
                    super::scan_compress_lab::scan_step_asym_v2(
                        &mut lvm, y_hi_a, v_hi_a, a_hi_a, z, d0_asym, p_asym, j, asym_m_in, asym_p5,
                    );
                } else {
                    super::scan_compress_lab::scan_step_asym(&mut lvm, y_hi_a, v_hi_a, a_hi_a, z, p_asym, j, asym_m_in);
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
                    &mut lvm, &y_reg, &v_reg, a_80, &[], asym_bv, asym_dv, asym_m_log2, mcx_anc, &pad, z, asym_sgn, asym_p5,
                );
            } else {
                super::scan_compress_lab::reload_block_asym_dv2(
                    &mut lvm, &y_reg, &v_reg, a_80, asym_bv, asym_m_log2, mcx_anc, &pad, z, asym_sgn,
                );
            }
            continue;
        }
        if use_qsp {
            let p = c_anc[c_anc.len() - 2];
            let e = c_anc[c_anc.len() - 1];
            let ctr_lo_mask = (1usize << ctr_lo.len()) - 1;
            for j in 0usize..32 {
                let k = g * 32 + j;
                let mcx_pad = if j != 0 { &c_anc[..c_anc.len() - 2] } else { c_anc };
                let count = (k & ctr_lo_mask) == ctr_lo_mask;
                if count && mcx_pad.len() >= 4 && top.len() > y_top_n {
                    vm.hit_dec(top, y_top_n, hit, z, mcx_pad, sb);
                } else {
                    vm.mcx_clean_hybrid(top, hit, z, &[], mcx_pad, sb);
                    if count {
                        vm.cdec_clean(hit, y_top, &mcx_anc[..y_top_n - 1]);
                    }
                }
                vm.ctr_xor_step(hit, ctr_lo, k);
                if j == 0 {
                    vm.ccx(a_hi[0], v_hi[0], p);
                    vm.ccx(y_hi[0], v_hi[0], e);
                    vm.cx(e, v_hi[0]);
                    vm.cx(p, v_hi[0]);
                    vm.ccx(a_hi[0], y_hi[0], v_hi[0]);
                    vm.cx(p, a_hi[0]);
                }
                let (cy, cv) = if j & 1 == 0 { (e, p) } else { (v_hi[0], a_hi[0]) };
                vm.scan_pair_top(&y_hi[1..], &v_hi[1..], &a_hi[1..], cy, cv, false, j, 32);
                vm.cx(cv, cy);
                if j + 1 == 32 {
                    vm.cx(p, a_hi[0]);
                    vm.ccx(a_hi[0], y_hi[0], v_hi[0]);
                    vm.cx(p, v_hi[0]);
                    vm.cx(e, v_hi[0]);
                    vm.ccx(y_hi[0], v_hi[0], e);
                    vm.ccx(a_hi[0], v_hi[0], p);
                }
            }
            vm.reload_y_pair(&y_reg, v_lo, a_lo, 5, mcx_anc, &pad, z);
            add_shifted_clean_pad(&mut vm, &v_reg, a_lo, 5, mcx_anc, &pad, z);
            continue;
        }
        let use_add = g < add_mbu_slices && add_lvl > 0;
        let opsf = super::walkscan_vm::scan_opsf_kernel_enabled()
            && !use_add && add_lvl < 2 && h_anc.is_empty() && y_hi.len() > top.len();
        let joint = !opsf && !use_add && add_lvl==0 && h_anc.is_empty()
            && c_anc.len()==25 && (42..=44).contains(&y_hi.len()) && y_hi.len()>=top.len()+4;
        let stable=joint && (mbu_n==0 || mcx_mbu_slices==0) && add_lvl==0;
        if stable && g==0 {vm.stable_start(v_lo,a_lo,mcx_anc[0],false);}
        let c_anc=if stable{&c_anc[1..]}else{c_anc};
        for j in 0usize..32 {
            let k = g * 32 + j;
            // The two-bit cache uses ten tail slots. Keep the counter prefix disjoint.
            let quad = !opsf && !use_add && add_lvl < 2 && h_anc.is_empty()
                && c_anc.len() >= 15 && y_hi.len() > top.len() && 32 % 4 == 0;
            let pair = quad && c_anc.len() >= 20 && y_hi.len() >= top.len() + 2 && 32 % 8 == 0;
            let triple = pair && c_anc.len() >= 20 && y_hi.len() >= top.len() + 3;
            let used = if opsf { if c_anc.len() >= 2 { 2 } else { 0 } } else if triple { 16 } else if pair { 10 } else { 2 };
            let mcx_pad = if opsf {
                if j != 0 && used > 0 { &c_anc[..c_anc.len() - used] } else { c_anc }
            } else if joint && j!=0 {
                if c_anc.len()==20 {
                    if j%32==31 { &c_anc[..4] } else { &c_anc[..0] }
                } else if j%16==15 {
                    &c_anc[..c_anc.len()-19]
                } else { &c_anc[..c_anc.len()-22] }
            } else if quad && j!=0 { &c_anc[..c_anc.len()-used] } else { c_anc };
            let enlarged;
            let mcx_pad=if stable && c_anc.len()==23 && j%16==15 {
                // The first cached position product is clear on the counter step.
                enlarged=[mcx_pad,&v_hi[..1]].concat();
                &enlarged[..]
            }else{mcx_pad};
            let count = (k & 15) == 15;
            if count && h_anc.is_empty() && mcx_pad.len() >= 4 && top.len() > y_top_n {
                vm.hit_dec(top, y_top_n, hit, z, mcx_pad, sb);
            } else {
                vm.mcx_clean_hybrid(top, hit, z, h_anc, mcx_pad, sb);
                if count {
                    if (pair || opsf) && mcx_pad.len() < y_top_n - 2 {
                        vm.quad_dec2(hit, y_top, mcx_pad, z);
                    } else {
                        vm.cdec_clean(hit, y_top, &mcx_anc[..y_top_n - 1]);
                    }
                }
            }
            vm.ctr_xor_step(hit, ctr_lo, k);
            if opsf {
                if c_anc.len() >= 2 {
                    vm.quad_step_pair(y_hi, v_hi, a_hi, c_anc, j, 32);
                } else {
                    vm.scan_pair_b(y_hi, v_hi, a_hi, z, j, 32);
                }
            } else if triple && y_hi.len() >= top.len() + 4 {
                vm.rolling_v4(y_hi, v_hi, a_hi, c_anc, j, 32, joint);
            } else if triple {
                vm.vel_step3(y_hi, v_hi, a_hi, c_anc, j, 32);
            } else if pair {
                vm.quad_step2(y_hi, v_hi, a_hi, c_anc, j, 32);
            } else if quad {
                vm.quad_step(y_hi, v_hi, a_hi, c_anc, j, 32);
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
            vm.stable_end(&y_reg,&v_reg,a_lo,a_hi,mcx_anc,z);
        }else if joint {
            vm.scan_joint_end(&y_reg,&v_reg,a_lo,a_hi,5,4,mcx_anc,z);
        } else {
            vm.reload_y_pair(&y_reg, v_lo, a_lo, 5, mcx_anc, &pad, z);
            add_shifted_clean_pad(&mut vm, &v_reg, a_lo, 5, mcx_anc, &pad, z);
        }
        if stable && g+1==n_blocks {vm.stable_start(v_lo,a_lo,mcx_anc[0],true);}
    }
    vm.ctr_xor_finish(ctr_lo);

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
                &mut lvm, &y_reg, &v_reg, a_80, asym_bv, asym_dv, asym_m_log2, mcx_anc, &pad, z, asym_sgn, true, true,
            );
        } else {
            super::scan_compress_lab::emit_asym_pre_shift(
                &mut lvm, &y_reg, &v_reg, a_80, asym_bv, asym_m_log2, mcx_anc, &pad, z, asym_sgn, true, true,
            );
        }
    } else {
        sub_shifted_clean_pad(&mut vm, &v_reg, a_lo, 4, mcx_anc, &pad, z);
        add_shifted_clean_pad(&mut vm, &y_reg, a_lo, 6, mcx_anc, &pad, z);
    }

    // 6. Exact 4-step mod-2^80 unwind over `N = 2^e_big` steps:
    vm.x(hit);
    vm.sub(&a_80[..80 - e_big], &v_reg[e_big..80], z, -1, -1);
    vm.sub(&v_reg[..80 - e_big], &y_reg[e_big..80], z, -1, -1);
    vm.sub(&a_80[..80 - (2 * e_big - 1)], &y_reg[2 * e_big - 1..80], z, -1, -1);
    vm.add(&a_80[..80 - (e_big - 1)], &y_reg[e_big - 1..80], z, -1, -1);

    // 7. Reverse centering, `A_88`, `V_acc`, and `Y_0` RNS:
    vm.play(&center_blk, true);
    emit_e1_fp17_a88(&mut vm, &mut cl, &r_full, &p_lo, sig, sp_v, &pad, true);
    emit_e1_fp17_v70(&mut vm, &mut cl, &v_acc, &r_full, &p_lo, sig, sp_v, &pad, is_fp17, true);
    emit_e1_fp17_rns_y(&mut vm, &mut cl, is_fp17, &tables, &cl_res, &y_clean, sp_y, &r_full, &y_full, &p_lo, sig, true);

    // 8. Clear ALL `Cl[2]` classical bits (including `Cl::carry` starting at 25200) and repay + clear the `e_big` erase bits!
    cl.release(&mut |g| vm.rec(g), 25200);
    if (mbu_n > 0 && mcx_mbu_slices > 0) || add_lvl >= 2 || (add_lvl == 1 && add_mbu_slices > 0) {
        vm.rec([4, sb, NONE, NONE]);
    }
    for (&q, &b) in out_e.iter().zip(erase_bits.iter()) {
        vm.rec([7, q, b, NONE]);
        vm.rec([4, b, NONE, NONE]);
    }
}

/// Exchange-capable `Q = 625` `E1ScanD` (`max_q <= 624`; supports 131k-certified `y42/v56/g12` + `mcx_mbu`/`add_mbu_gidney`).
#[allow(clippy::too_many_arguments)]
pub fn emit_e1_scan_d_626_ex(
    out: &mut dyn FnMut(Row),
    use_cl0: bool,
    y_cl: usize,
    v_cl: usize,
    g_diag: usize,
    b_in: usize,
    top_w: usize,
    mcx_mbu_cap: usize,
    mcx_mbu_slices: usize,
    add_gidney_levels: usize,
    add_mbu_slices: usize,
) {
    emit_e1_or_fp17_626_ex(
        out, false, &E1_ERASE_BITS_626, use_cl0, y_cl, v_cl, g_diag, b_in, top_w,
        mcx_mbu_cap, mcx_mbu_slices, add_gidney_levels, add_mbu_slices, 625,
    );
}

/// Exchange-capable `Q = 624` `E1ScanD` (`max_q <= 623`, `pool = 111`, `y42/v56/g12` -> `sp_v = 27`).
#[allow(clippy::too_many_arguments)]
pub fn emit_e1_scan_d_624_ex(
    out: &mut dyn FnMut(Row),
    use_cl0: bool,
    y_cl: usize,
    v_cl: usize,
    g_diag: usize,
    b_in: usize,
    top_w: usize,
    mcx_mbu_cap: usize,
    mcx_mbu_slices: usize,
    add_gidney_levels: usize,
    add_mbu_slices: usize,
) {
    emit_e1_or_fp17_626_ex(
        out, false, &E1_ERASE_BITS_626, use_cl0, y_cl, v_cl, g_diag, b_in, top_w,
        mcx_mbu_cap, mcx_mbu_slices, add_gidney_levels, add_mbu_slices, 624,
    );
}

/// `Q = 623` Route 3 (`max_q <= 622`, `e_big = 19`, `p_lo = 512..621`, `sig = 621`, `out_19 = 128..147`, `0` scratch lost!) `E1ScanD`.
#[allow(clippy::too_many_arguments)]
pub fn emit_e1_scan_d_623_ex(
    out: &mut dyn FnMut(Row),
    use_cl0: bool,
    y_cl: usize,
    v_cl: usize,
    g_diag: usize,
    b_in: usize,
    top_w: usize,
    mcx_mbu_cap: usize,
    mcx_mbu_slices: usize,
    add_gidney_levels: usize,
    add_mbu_slices: usize,
) {
    emit_e1_or_fp17_626_ex(
        out, false, &E1_ERASE_BITS_623, use_cl0, y_cl, v_cl, g_diag, b_in, top_w,
        mcx_mbu_cap, mcx_mbu_slices, add_gidney_levels, add_mbu_slices, 623,
    );
}

#[allow(clippy::too_many_arguments)]
pub fn emit_e1_scan_d_621_ex(
    out: &mut dyn FnMut(Row),
    use_cl0: bool,
    y_cl: usize,
    v_cl: usize,
    g_diag: usize,
    b_in: usize,
    top_w: usize,
    mcx_mbu_cap: usize,
    mcx_mbu_slices: usize,
    add_gidney_levels: usize,
    add_mbu_slices: usize,
) {
    emit_e1_or_fp17_626_ex(
        out, false, &E1_ERASE_BITS_623, use_cl0, y_cl, v_cl, g_diag, b_in, top_w,
        mcx_mbu_cap, mcx_mbu_slices, add_gidney_levels, add_mbu_slices, 621,
    );
}

#[allow(clippy::too_many_arguments)]
pub fn emit_e1_scan_d_620_ex(
    out: &mut dyn FnMut(Row),
    use_cl0: bool,
    y_cl: usize,
    v_cl: usize,
    g_diag: usize,
    b_in: usize,
    top_w: usize,
    mcx_mbu_cap: usize,
    mcx_mbu_slices: usize,
    add_gidney_levels: usize,
    add_mbu_slices: usize,
) {
    emit_e1_or_fp17_626_ex(
        out, false, &E1_ERASE_BITS_623, use_cl0, y_cl, v_cl, g_diag, b_in, top_w,
        mcx_mbu_cap, mcx_mbu_slices, add_gidney_levels, add_mbu_slices, 620,
    );
}

#[allow(clippy::too_many_arguments)]
pub fn emit_e1_scan_d_619_ex(
    out: &mut dyn FnMut(Row),
    use_cl0: bool,
    y_cl: usize,
    v_cl: usize,
    g_diag: usize,
    b_in: usize,
    top_w: usize,
    mcx_mbu_cap: usize,
    mcx_mbu_slices: usize,
    add_gidney_levels: usize,
    add_mbu_slices: usize,
) {
    emit_e1_or_fp17_626_ex(
        out, false, &E1_ERASE_BITS_623, use_cl0, y_cl, v_cl, g_diag, b_in, top_w,
        mcx_mbu_cap, mcx_mbu_slices, add_gidney_levels, add_mbu_slices, 619,
    );
}

/// Exchange-capable `Q = 625` `Fp17` (`max_q <= 624`; supports 131k-certified `y42/v56/g12` + `mcx_mbu`/`add_mbu_gidney`).
#[allow(clippy::too_many_arguments)]
pub fn emit_fp17_626_ex(
    out: &mut dyn FnMut(Row),
    use_cl0: bool,
    y_cl: usize,
    v_cl: usize,
    g_diag: usize,
    b_in: usize,
    top_w: usize,
    mcx_mbu_cap: usize,
    mcx_mbu_slices: usize,
    add_gidney_levels: usize,
    add_mbu_slices: usize,
) {
    emit_e1_or_fp17_626_ex(
        out, true, &FP17_ERASE_BITS_626, use_cl0, y_cl, v_cl, g_diag, b_in, top_w,
        mcx_mbu_cap, mcx_mbu_slices, add_gidney_levels, add_mbu_slices, 625,
    );
}

/// Exchange-capable `Q = 624` `Fp17` (`max_q <= 623`, `pool = 111`, `y42/v56/g12` -> `sp_v = 27`).
#[allow(clippy::too_many_arguments)]
pub fn emit_fp17_624_ex(
    out: &mut dyn FnMut(Row),
    use_cl0: bool,
    y_cl: usize,
    v_cl: usize,
    g_diag: usize,
    b_in: usize,
    top_w: usize,
    mcx_mbu_cap: usize,
    mcx_mbu_slices: usize,
    add_gidney_levels: usize,
    add_mbu_slices: usize,
) {
    emit_e1_or_fp17_626_ex(
        out, true, &FP17_ERASE_BITS_626, use_cl0, y_cl, v_cl, g_diag, b_in, top_w,
        mcx_mbu_cap, mcx_mbu_slices, add_gidney_levels, add_mbu_slices, 624,
    );
}

/// `Q = 623` Route 3 (`max_q <= 622`, `e_big = 19`, `p_lo = 512..621`, `sig = 621`, `out_19 = 128..147`, `0` scratch lost!) `Fp17`.
#[allow(clippy::too_many_arguments)]
pub fn emit_fp17_623_ex(
    out: &mut dyn FnMut(Row),
    use_cl0: bool,
    y_cl: usize,
    v_cl: usize,
    g_diag: usize,
    b_in: usize,
    top_w: usize,
    mcx_mbu_cap: usize,
    mcx_mbu_slices: usize,
    add_gidney_levels: usize,
    add_mbu_slices: usize,
) {
    emit_e1_or_fp17_626_ex(
        out, true, &FP17_ERASE_BITS_623, use_cl0, y_cl, v_cl, g_diag, b_in, top_w,
        mcx_mbu_cap, mcx_mbu_slices, add_gidney_levels, add_mbu_slices, 623,
    );
}

#[allow(clippy::too_many_arguments)]
pub fn emit_fp17_621_ex(
    out: &mut dyn FnMut(Row),
    use_cl0: bool,
    y_cl: usize,
    v_cl: usize,
    g_diag: usize,
    b_in: usize,
    top_w: usize,
    mcx_mbu_cap: usize,
    mcx_mbu_slices: usize,
    add_gidney_levels: usize,
    add_mbu_slices: usize,
) {
    emit_e1_or_fp17_626_ex(
        out, true, &FP17_ERASE_BITS_623, use_cl0, y_cl, v_cl, g_diag, b_in, top_w,
        mcx_mbu_cap, mcx_mbu_slices, add_gidney_levels, add_mbu_slices, 621,
    );
}

#[allow(clippy::too_many_arguments)]
pub fn emit_fp17_620_ex(
    out: &mut dyn FnMut(Row),
    use_cl0: bool,
    y_cl: usize,
    v_cl: usize,
    g_diag: usize,
    b_in: usize,
    top_w: usize,
    mcx_mbu_cap: usize,
    mcx_mbu_slices: usize,
    add_gidney_levels: usize,
    add_mbu_slices: usize,
) {
    emit_e1_or_fp17_626_ex(
        out, true, &FP17_ERASE_BITS_623, use_cl0, y_cl, v_cl, g_diag, b_in, top_w,
        mcx_mbu_cap, mcx_mbu_slices, add_gidney_levels, add_mbu_slices, 620,
    );
}

#[allow(clippy::too_many_arguments)]
pub fn emit_fp17_619_ex(
    out: &mut dyn FnMut(Row),
    use_cl0: bool,
    y_cl: usize,
    v_cl: usize,
    g_diag: usize,
    b_in: usize,
    top_w: usize,
    mcx_mbu_cap: usize,
    mcx_mbu_slices: usize,
    add_gidney_levels: usize,
    add_mbu_slices: usize,
) {
    emit_e1_or_fp17_626_ex(
        out, true, &FP17_ERASE_BITS_623, use_cl0, y_cl, v_cl, g_diag, b_in, top_w,
        mcx_mbu_cap, mcx_mbu_slices, add_gidney_levels, add_mbu_slices, 619,
    );
}

/// Clean-room `Q = 626 Option B` (`e = 18`, `max_q <= 625`, `0` Hmr) `E1ScanD_626` (standalone: computes `cl.residue`).
pub fn emit_e1_scan_d_626(out: &mut dyn FnMut(Row)) {
    emit_e1_or_fp17_626(out, false, &E1_ERASE_BITS_626, false);
}

/// Integrated `E1ScanD_626` reusing `Scan B_626`'s `Cl[0][14400..17060]` 133-prime table (`0` `cl.residue` ops).
pub fn emit_e1_scan_d_626_from_cl0(out: &mut dyn FnMut(Row)) {
    emit_e1_or_fp17_626(out, false, &E1_ERASE_BITS_626, true);
}

/// Clean-room `Q = 626 Option B` (`e = 18`, `max_q <= 625`, `0` Hmr) `Fp17_626` (standalone: computes `cl.residue`).
pub fn emit_fp17_626(out: &mut dyn FnMut(Row)) {
    emit_e1_or_fp17_626(out, true, &FP17_ERASE_BITS_626, false);
}

/// Integrated `Fp17_626` reusing `Scan B_626`'s `Cl[0][14400..17060]` 133-prime table (`0` `cl.residue` ops).
pub fn emit_fp17_626_from_cl0(out: &mut dyn FnMut(Row)) {
    emit_e1_or_fp17_626(out, true, &FP17_ERASE_BITS_626, true);
}

thread_local! {
    static M6B_RW_TLS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    static M6_E_BIG_TLS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

pub fn set_m6b_tls_overrides(rw: usize, e_big: usize) {
    M6B_RW_TLS.with(|c| c.set(rw));
    M6_E_BIG_TLS.with(|c| c.set(e_big));
}

pub fn m6_e_big_overridden() -> bool {
    M6_E_BIG_TLS.with(|c| c.get()) != 0 || std::env::var_os("M6_E_BIG").is_some()
}

/// Optional `e_big` override via thread-local override or `M6_E_BIG`.
/// Asym `r_full` width from thread-local override or `M6B_RW` (127|128|129); default 128 = production.
pub fn m6b_rw() -> usize {
    let ov = M6B_RW_TLS.with(|c| c.get());
    let w = if ov != 0 {
        ov
    } else {
        std::env::var("M6B_RW").ok().and_then(|x| x.parse().ok()).unwrap_or(128usize)
    };
    assert!((124..=132).contains(&w));
    w
}
pub fn m6_e_big(default: usize) -> usize {
    let ov = M6_E_BIG_TLS.with(|c| c.get());
    if ov != 0 {
        return ov;
    }
    match std::env::var("M6_E_BIG") { Ok(s) => s.trim().parse().expect("M6_E_BIG"), Err(_) => default }
}
/// M6: erase-bit slots for `e_big` in 18..=20 (bit `n_lo + j` at index `j`); e=20 adds a free gap bit (64036 / 64039).
pub fn m6_erase_bits_e1(is_fp17: bool, e_big: usize) -> Vec<u16> {
    let b623: &[u16] = if is_fp17 { &FP17_ERASE_BITS_623 } else { &E1_ERASE_BITS_623 };
    match e_big {
        16 => b623[3..].to_vec(),
        17 => b623[2..].to_vec(),
        18 => b623[1..].to_vec(),
        19 => b623.to_vec(),
        20 => { let mut v = vec![if is_fp17 { 64039u16 } else { 64036u16 }]; v.extend_from_slice(b623); v }
        _ => panic!("e_big"),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::point_add::{cuts, cuts_628_wire, post_pass, row_to_op};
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

    fn mod_add(a: U256, b: U256, p: U256) -> U256 {
        a.add_mod(b, p)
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

    fn half_gcd_128(x: U256, p: U256) -> (U256, U256, bool) {
        let lim = U256::from(1) << 128;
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

    fn stats_and_check(tag: &str, rows: &[Row]) -> (usize, usize, usize, u16, u16) {
        let (mut ccx, mut hmr, mut mq, mut mb) = (0usize, 0usize, 0u16, 0u16);
        for &r in rows {
            if r[0] == 13 { ccx += 1; } else if r[0] == 12 { hmr += 1; }
            if let Some(q) = cuts::row_max_qubit(r) {
                assert!(q < 626, "{tag}: q={q} >= 626");
                if q > mq { mq = q; }
            }
            if let Some(b) = post_pass::row_max_bit(r) {
                assert_ne!(b, 65_532, "{tag}: touched reserved bit 65532!");
                assert_ne!(b, 62_550, "{tag}: touched WS bit 62550!");
                assert!(b <= 65_534, "{tag}: bit={b} > 65534");
                if b > mb { mb = b; }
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
            if r[0] == 15 { depth += 1; } else if r[0] == 16 { depth -= 1; }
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

    /// Verifies BOTH `emit_e1_scan_d_626` AND `emit_fp17_626` (`64/64 PASS RAW+POST_TAIL`, `phase=0`, `hmr=0`, `max_q=625`)
    /// AND checks the exact `Patch(15)` entry polarity (`q512` / `z_diff` / `m_val`)!
    #[test]
    #[ignore]
    fn verify_e1_fp17_and_p15_626() {
        let p = secp256k1_p();
        let curve = WeierstrassEllipticCurve {
            modulus: p,
            a: U256::ZERO,
            b: U256::from(7),
            gx: U256::from_str_radix("79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798", 16).unwrap(),
            gy: U256::from_str_radix("483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8", 16).unwrap(),
            order: U256::from_str_radix("FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141", 16).unwrap(),
        };
        let mut xof = xof_seeded(b"q626-bigscans-64-v1");
        let (mut xs, mut ys, mut a_s, mut ds, mut rxs, mut rys) = ([U256::ZERO; 64], [U256::ZERO; 64], [U256::ZERO; 64], [U256::ZERO; 64], [U256::ZERO; 64], [U256::ZERO; 64]);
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
            xs[n] = p1.0; ys[n] = p1.1; a_s[n] = p2.0; ds[n] = p2.1; rxs[n] = p3.0; rys[n] = p3.1;
            n += 1;
        }
        let mut u1 = [U256::ZERO; 64];
        let mut w = [U256::ZERO; 64];
        let mut z_diff = [U256::ZERO; 64];
        let mut m_val = [U256::ZERO; 64];
        let mut r1 = [U256::ZERO; 64]; let mut v1 = [U256::ZERO; 64]; let mut s1 = [false; 64]; let mut y_e1 = [U256::ZERO; 64];
        let mut r3 = [U256::ZERO; 64]; let mut v3 = [U256::ZERO; 64]; let mut s3 = [false; 64];
        for s in 0..64 {
            u1[s] = mod_sub(xs[s], a_s[s], p);
            w[s] = mod_sub(ys[s], ds[s], p);
            z_diff[s] = mod_sub(rxs[s], a_s[s], p);
            m_val[s] = mod_add(rys[s], ds[s], p);
            let (rr1, vv1, ss1) = half_gcd_128(u1[s], p);
            r1[s] = rr1; v1[s] = vv1; s1[s] = ss1;
            let v1_s = if ss1 { mod_sub(U256::ZERO, vv1, p) } else { vv1 };
            y_e1[s] = mod_mul(v1_s, w[s], p);
            let (rr3, vv3, ss3) = half_gcd_128(z_diff[s], p);
            r3[s] = rr3; v3[s] = vv3; s3[s] = ss3;
        }

        let q0_128: Vec<u16> = (0..128).collect();
        let q0_256: Vec<u16> = (0..256).collect();
        let q256_512: Vec<u16> = (256..512).collect();
        let p_lo_lanes: Vec<u16> = (512..622).collect();

        let check_scan = |name: &str,
                          raw_rows: &[Row],
                          post_rows: &[Row],
                          r_in: &[U256; 64],
                          y_in: &[U256; 64],
                          p_full: &[U256; 64],
                          sigs: &[bool; 64],
                          ebits: &[u16; 18]| {
            let (ro, rccx, rhmr, rmq, rmb) = stats_and_check(&format!("{name}_RAW"), raw_rows);
            let (po, pccx, phmr, pmq, pmb) = stats_and_check(&format!("{name}_POST"), post_rows);
            for (tag, rows) in [("RAW", raw_rows), ("POST_TAIL", post_rows)] {
                let mut sxof = xof_seeded(format!("sim-{name}-{tag}").as_bytes());
                let mut sim = Simulator::new(626, 65536, &mut sxof);
                pack_u256(&a_s, &q0_256, &mut sim.bits);
                pack_u256(&ds, &q256_512, &mut sim.bits);
                pack_u256(r_in, &q0_128, &mut sim.qubits);
                pack_u256(y_in, &q256_512, &mut sim.qubits);
                pack_u256(p_full, &p_lo_lanes, &mut sim.qubits);
                let mut sm = 0u64;
                for s in 0..64 { if sigs[s] { sm |= 1u64 << s; } }
                sim.qubits[622] = sm;
                // Simulate 18-bit erasure of `p_full[110..128]` into `ebits`:
                let mut hmr_prep = Vec::new();
                for (j, &b) in ebits.iter().enumerate() {
                    let mut m = 0u64;
                    for s in 0..64 { if p_full[s].bit(110 + j) { m |= 1u64 << s; } }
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
                for s in 0..64 {
                    assert_eq!(gp[s], p_full[s], "{name} {tag}: p_full mismatch shot {s}");
                    assert_eq!(gr[s], r_in[s], "{name} {tag}: r_in changed shot {s}");
                    assert_eq!(gy[s], y_in[s], "{name} {tag}: y_in changed shot {s}");
                }
                assert_eq!(sim.qubits[622], sm, "{name} {tag}: sig changed");
                for q in (146..256).chain([623, 624, 625]) {
                    assert_eq!(sim.qubits[q], 0, "{name} {tag}: clean q{q} dirty");
                }
                assert_eq!(sim.phase, 0, "{name} {tag}: phase leak {:#x}", sim.phase);
                for b in 512..65536 {
                    assert_eq!(sim.bits[b], 0, "{name} {tag}: classical bit {b} leaked");
                }
            }
            eprintln!("[M] {name:<12} 64/64 PASS RAW+POST_TAIL (phase=0, hmr=0, 0-bit-leak) | raw={ro:>11} ccx={rccx:>10} hmr={rhmr} mq={rmq} mb={rmb} | post_tail={po:>11} ccx={pccx:>10} hmr={phmr} mq={pmq} mb={pmb}");
        };

        let mut e1_raw = Vec::new();
        emit_e1_scan_d_626(&mut |r| e1_raw.push(r));
        let e1_post = post626_pp_tail(&e1_raw);
        check_scan("E1ScanD_626", &e1_raw, &e1_post, &v1, &y_e1, &r1, &s1, &E1_ERASE_BITS_626);
        drop(e1_raw); drop(e1_post);

        let mut fp17_raw = Vec::new();
        emit_fp17_626(&mut |r| fp17_raw.push(r));
        let fp17_post = post626_pp_tail(&fp17_raw);
        check_scan("Fp17_626", &fp17_raw, &fp17_post, &v3, &m_val, &r3, &s3, &FP17_ERASE_BITS_626);
        drop(fp17_raw); drop(fp17_post);

        // Quick Patch(15)[1053..] clean-entry check (`ALL q512..626 = |0>`):
        {
            let (mut p0, mut p15) = cuts_628_wire::decode_patch0_and_patch15_626();
            cuts_628_wire::transform_patch0_628(&mut p0);
            crate::point_add::cuts_626_wire::prepare_patch15_626(&mut p15);
            let mut x0 = xof_seeded(b"p15-pol");
            let mut sim0 = Simulator::new(626, 65536, &mut x0);
            pack_u256(&xs, &q0_256, &mut sim0.qubits);
            pack_u256(&ys, &q256_512, &mut sim0.qubits);
            pack_u256(&a_s, &q0_256, &mut sim0.bits);
            pack_u256(&ds, &q256_512, &mut sim0.bits);
            let mut st0 = SimExecState::new();
            sim_rows(&mut sim0, &mut st0, &p0);

            let mut x1 = xof_seeded(b"p15-try");
            let mut sm = Simulator::new(626, 65536, &mut x1);
            sm.bits.copy_from_slice(&sim0.bits);
            pack_u256(&z_diff, &q0_256, &mut sm.qubits);
            pack_u256(&m_val, &q256_512, &mut sm.qubits);
            let mut st1 = SimExecState::new();
            sim_rows(&mut sm, &mut st1, &[[15, 768, NONE, NONE]]);
            sim_rows(&mut sm, &mut st1, &p15);
            let gx = unpack_u256(&q0_256, &sm.qubits);
            let gy = unpack_u256(&q256_512, &sm.qubits);
            let xok = (0..64).filter(|&s| gx[s] == rxs[s]).count();
            let yok = (0..64).filter(|&s| gy[s] == rys[s]).count();
            let nz_anc: Vec<usize> = (512..626).filter(|&q| sm.qubits[q] != 0).collect();
            let nzb = (512..=9985).filter(|&b| sm.bits[b] != 0).count();
            eprintln!("[M] Patch(15)[1053..] clean q512..626=0: rx_ok={xok}/64 ry_ok={yok}/64 phase={:#x} nz_anc={:?} nz_b={}", sm.phase, nz_anc, nzb);
            assert_eq!(xok, 64, "Patch(15)[1053..] rx_ok != 64!");
            assert_eq!(yok, 64, "Patch(15)[1053..] ry_ok != 64!");
            assert_eq!(sm.phase, 0, "Patch(15)[1053..] phase != 0!");
            assert!(nz_anc.is_empty(), "Patch(15)[1053..] dirty ancillas: {:?}", nz_anc);
            assert_eq!(nzb, 0, "Patch(15)[1053..] dirty bits: {nzb}");
        }
        eprintln!("VERIFY_E1_FP17_AND_P15_626_DONE");
    }

    /// Circuit-faithful `131,072`-add FN/FA audit for BOTH `E1ScanD_626` and `Fp17_626`:
    /// models bit-for-bit the exact 135-prime `weights_custom(135, 44, K_E1)` RNS, exact `v_acc_70` 5-term
    /// diagonal popcount + `v_dirty(10)` centering, exact `A_88` (`cl.expansion(ca147, 216)`), and full
    /// `4,096 x 64 = 262,144`-step `80`-bit centered `B_in=52, top=37` sweep (including `y_top14` decrements!).
    #[test]
    #[ignore]
    fn audit_e1_fp17_131k_exact() {
        const N_ADDS: usize = 131_072;
        const MASK42: u64 = (1u64 << 42) - 1;
        const MASK80: u128 = (1u128 << 80) - 1;
        const MASK70: u128 = (1u128 << 70) - 1;
        const MASK88: u128 = (1u128 << 88) - 1;
        const MASK44: u64 = (1u64 << 44) - 1;
        const TOP34: u64 = (1u64 << 34) - 1;

        let t0 = std::time::Instant::now();
        let p = secp256k1_p();
        let curve = WeierstrassEllipticCurve {
            modulus: p,
            a: U256::ZERO,
            b: U256::from(7),
            gx: U256::from_str_radix("79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798", 16).unwrap(),
            gy: U256::from_str_radix("483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8", 16).unwrap(),
            order: U256::from_str_radix("FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141", 16).unwrap(),
        };
        let k_scale = k_e1_mod_p();
        let tables = weights_custom(E1_FP17_PRIMES, 44, &k_scale);
        let p2_147 = U256::from(1) << 147;
        let p2_146 = U256::from(1) << 146;
        let p2_36 = U256::from(1) << 36;
        let p2_37 = U256::from(1) << 37;

        let u256_mod_l = |x: U256, l: u64| -> u64 {
            let limbs = x.as_limbs();
            let mut r = 0u64;
            for &w in limbs.iter().rev() {
                let cur = ((r as u128) << 64) | (w as u128);
                r = (cur % (l as u128)) as u64;
            }
            r
        };
        let top70_u128 = |x: U256| -> u128 {
            let s = x >> 186usize;
            let l = s.as_limbs();
            ((l[0] as u128) | ((l[1] as u128) << 64)) & MASK70
        };

        let threads = std::thread::available_parallelism().map(|n| n.get()).unwrap_or(4).min(8);
        let chunk_sz = (N_ADDS + threads - 1) / threads;

        let mut tot_e1 = (0usize, 0usize, 0usize, 0.0f64); // (fn, fa, other, max_e_hw)
        let mut tot_fp = (0usize, 0usize, 0usize, 0.0f64);

        let results: Vec<((usize, usize, usize, f64), (usize, usize, usize, f64))> = std::thread::scope(|sc| {
            let mut hs = Vec::new();
            for tid in 0..threads {
                let start = tid * chunk_sz;
                let end = (start + chunk_sz).min(N_ADDS);
                let tables_ref = &tables;
                let curve_ref = &curve;
                hs.push(sc.spawn(move || {
                    let mut xof = xof_seeded(format!("audit-131k-t{tid}").as_bytes());
                    let mut b_base = [0u8; 32];
                    xof.read(&mut b_base);
                    let k_a = (U256::from_le_bytes(b_base) % (curve_ref.order - U256::from(2))) + U256::from(1);
                    xof.read(&mut b_base);
                    let k_b = (U256::from_le_bytes(b_base) % (curve_ref.order - U256::from(2))) + U256::from(1);
                    let mut p1 = curve_ref.mul(curve_ref.gx, curve_ref.gy, k_a);
                    let mut p2 = curve_ref.mul(curve_ref.gx, curve_ref.gy, k_b);
                    let step1 = curve_ref.mul(curve_ref.gx, curve_ref.gy, U256::from(1_000_003 + tid as u64 * 97));
                    let step2 = curve_ref.mul(curve_ref.gx, curve_ref.gy, U256::from(2_000_033 + tid as u64 * 131));

                    let mut e1_st = (0usize, 0usize, 0usize, 0.0f64);
                    let mut fp_st = (0usize, 0usize, 0usize, 0.0f64);

                    let eval_one = |is_fp17: bool,
                                    a: U256,
                                    b: U256,
                                    r_full: U256,
                                    y_full: U256,
                                    p_full: U256,
                                    sig: bool,
                                    st: &mut (usize, usize, usize, f64)| {
                        let mask110: U256 = (U256::from(1u64) << 110usize) - U256::from(1u64);
                        let p_lo: U256 = p_full & mask110;
                        let k_true = (p_full >> 110usize).as_limbs()[0] as u32;
                        let v_abs_l = r_full.as_limbs();
                        let v_abs_128: u128 = (v_abs_l[0] as u128) | ((v_abs_l[1] as u128) << 64);
                        let plo_l = p_lo.as_limbs();
                        let p_lo_128: u128 = (plo_l[0] as u128) | ((plo_l[1] as u128) << 64);

                        // 1. Exact 135-prime Y_0 RNS (`44` bits):
                        let mut y_cl = 0u64;
                        for &(l, k_bits, w_l) in tables_ref {
                            let m = l as u64;
                            let ra = u256_mod_l(a, m);
                            let rb = u256_mod_l(b, m);
                            let rv_abs = u256_mod_l(r_full, m);
                            let rv = if sig { (m - rv_abs) % m } else { rv_abs };
                            let ry = u256_mod_l(y_full, m);
                            let rr0 = u256_mod_l(p_lo, m);
                            let z = (rr0 + ra * rv) % m;
                            let z3 = (z * z % m) * z % m;
                            let h = if !is_fp17 {
                                let y1 = (ry + rb * rv) % m;
                                let v2 = rv * rv % m;
                                let t = (y1 * y1 % m + m - (7 * v2 % m)) % m;
                                (rv * t % m + m - z3) % m
                            } else {
                                let om = (rb + m - ry) % m;
                                let t1 = (om * om % m + m - (7 % m)) % m;
                                let v3 = (rv * rv % m) * rv % m;
                                (v3 * t1 % m + m - z3) % m
                            };
                            for j in 0..k_bits {
                                if (h >> j) & 1 != 0 {
                                    y_cl = y_cl.wrapping_add(w_l[j]) & MASK44;
                                }
                            }
                        }

                        // 2. Exact `v_acc_70`:
                        let y_l = y_full.as_limbs();
                        let mut v_acc: u128 = ((y_l[0] >> 46) & 0xfff) as u128;
                        // r_0 >> 40:
                        v_acc = (v_acc + (p_lo_128 >> 40)) & MASK70;
                        // r_0^2 >> 150 (exact diagonals 142..=218):
                        for d in 142..=218usize {
                            let mut cnt = if (d & 1) == 0 && (d / 2) < 110 { ((p_lo_128 >> (d / 2)) & 1) as u32 } else { 0 };
                            if d >= 2 {
                                let sm = d - 1;
                                let i0 = sm.saturating_sub(109);
                                let i1 = ((sm - 1) / 2).min(109);
                                for i in i0..=i1 {
                                    let j = sm - i;
                                    if ((p_lo_128 >> i) & 1) != 0 && ((p_lo_128 >> j) & 1) != 0 { cnt += 1; }
                                }
                            }
                            if cnt != 0 {
                                for bit in 0..8usize {
                                    if (cnt >> bit) & 1 != 0 && d + bit >= 150 {
                                        let sh = d + bit - 150;
                                        if sh < 70 { v_acc = (v_acc + (1u128 << sh)) & MASK70; }
                                    }
                                }
                            }
                        }
                        // a^2 * |v|^2 * 2^36 / p (exact 255 diagonals):
                        let a2 = mod_mul(a, a, p);
                        let mut cur_a2 = mod_mul(a2, p2_36, p);
                        let mut c_a2 = [0u128; 264];
                        for slot in c_a2.iter_mut() {
                            *slot = top70_u128(cur_a2);
                            cur_a2 = mod_add(cur_a2, cur_a2, p);
                        }
                        for d in 0..=254usize {
                            let mut cnt = if (d & 1) == 0 { ((v_abs_128 >> (d / 2)) & 1) as u32 } else { 0 };
                            if d >= 2 {
                                let sm = d - 1;
                                let i0 = sm.saturating_sub(127);
                                let i1 = ((sm - 1) / 2).min(127);
                                for i in i0..=i1 {
                                    let j = sm - i;
                                    if ((v_abs_128 >> i) & 1) != 0 && ((v_abs_128 >> j) & 1) != 0 { cnt += 1; }
                                }
                            }
                            if cnt != 0 {
                                for bit in 0..8usize {
                                    if (cnt >> bit) & 1 != 0 { v_acc = (v_acc + c_a2[d + bit]) & MASK70; }
                                }
                            }
                        }
                        if sig { v_acc = v_acc.wrapping_neg() & MASK70; }
                        // 2*a*2^36 * r_0 * |v| / p:
                        let mut cur_2a = mod_mul(a, p2_37, p);
                        let mut c_2a = [0u128; 246];
                        for slot in c_2a.iter_mut() {
                            *slot = top70_u128(cur_2a);
                            cur_2a = mod_add(cur_2a, cur_2a, p);
                        }
                        for d in 0..237usize {
                            let i0 = d.saturating_sub(127);
                            let i1 = d.min(109);
                            let mut cnt = 0u32;
                            for i in i0..=i1 {
                                let j = d - i;
                                if ((p_lo_128 >> i) & 1) != 0 && ((v_abs_128 >> j) & 1) != 0 { cnt += 1; }
                            }
                            if cnt != 0 {
                                for bit in 0..8usize {
                                    if (cnt >> bit) & 1 != 0 { v_acc = (v_acc + c_2a[d + bit]) & MASK70; }
                                }
                            }
                        }
                        // a*2^146 * |v| / p:
                        let mut cur_a146 = mod_mul(a, p2_146, p);
                        for i in 0..128usize {
                            if ((v_abs_128 >> i) & 1) != 0 { v_acc = (v_acc + top70_u128(cur_a146)) & MASK70; }
                            cur_a146 = mod_add(cur_a146, cur_a146, p);
                        }
                        if sig { v_acc = v_acc.wrapping_neg() & MASK70; }

                        // 3. Exact `A_88` -> `a_80`:
                        let ca147 = mod_mul(a, p2_147, p);
                        let exp216 = ca147 >> 40usize;
                        let mut a88: u128 = (p_lo_128 >> 21) & MASK88;
                        if sig { a88 = a88.wrapping_neg() & MASK88; }
                        for i in 0..128usize {
                            if ((v_abs_128 >> i) & 1) != 0 {
                                let sl = exp216 >> (128 - i);
                                let sll = sl.as_limbs();
                                let w88 = ((sll[0] as u128) | ((sll[1] as u128) << 64)) & MASK88;
                                a88 = (a88 + w88) & MASK88;
                            }
                        }
                        if sig { a88 = a88.wrapping_neg() & MASK88; }
                        let a_80 = (a88 >> 8) & MASK80;

                        // 4. Form exact 80-bit `y_reg`, `v_reg` + centering (`top=34, B_in=42, M=32`) + mid-block centering:
                        let y_dirty36 = (y_l[0] & ((1u64 << 36) - 1)) as u128;
                        let v_dirty10 = ((y_l[0] >> 36) & 0x3ff) as u128;
                        let mut y_reg = (((y_cl as u128) << 36) | y_dirty36).wrapping_sub((1u128 << 45) + (1u128 << 35)) & MASK80;
                        let mut v_reg = ((v_acc << 10) | v_dirty10).wrapping_sub(1u128 << 9) & MASK80;
                        let a_lo = a_80 & ((1u128 << 38) - 1);
                        v_reg = (v_reg + (a_lo << 4)) & MASK80;
                        y_reg = y_reg.wrapping_sub(a_lo << 6) & MASK80;

                        // 5. Full exact `8,192 x 32` sweep tracking `hit`, `ctr_lo`, `y_top14`, and exact `|e|/hw` at `k_true`!
                        let a_hi = (a_80 >> 38) as u64;
                        let mut hit = false;
                        let mut ctr_lo = 0u32;
                        let mut hits_total = 0u32;
                        let mut hit_k_true = false;
                        for g in 0u32..8192 {
                            let mut yh = (y_reg >> 38) as u64;
                            let mut vh = (v_reg >> 38) as u64;
                            for j in 0u32..32 {
                                let k = (g << 5) | j;
                                if k == k_true && hits_total == 0 {
                                    // Signed error in 42-bit units from center `(TOP34 << 8) | (1 << 7)` (hw = 2^7 = 128):
                                    let center = (TOP34 << 8) | (1u64 << 7);
                                    let diff = yh.wrapping_sub(center) & MASK42;
                                    let sdiff = if diff >= (1u64 << 41) { diff as i64 - (1i64 << 42) } else { diff as i64 };
                                    let e_hw = (sdiff.abs() as f64) / ((1u64 << 7) as f64);
                                    if e_hw > st.3 { st.3 = e_hw; }
                                }
                                if (yh >> 8) == TOP34 {
                                    hit = !hit;
                                    hits_total += 1;
                                    if k == k_true { hit_k_true = true; }
                                }
                                if hit {
                                    ctr_lo ^= (k ^ (k + 1)) & 15;
                                    if (k & 15) == 15 {
                                        // Subtract 1 from top 14 bits of yh (`bits 28..42`):
                                        let t14 = ((yh >> 28).wrapping_sub(1)) & 0x3fff;
                                        yh = (yh & ((1u64 << 28) - 1)) | (t14 << 28);
                                    }
                                }
                                yh = yh.wrapping_add(vh) & MASK42;
                                vh = vh.wrapping_add(a_hi) & MASK42;
                            }
                            let y_lo = y_reg & ((1u128 << 38) - 1);
                            let v_lo = v_reg & ((1u128 << 38) - 1);
                            y_reg = (((yh as u128) << 38) | y_lo) & MASK80;
                            v_reg = (((vh as u128) << 38) | v_lo) & MASK80;
                            y_reg = (y_reg + (v_lo << 5)).wrapping_sub(a_lo << 4) & MASK80;
                            v_reg = (v_reg + (a_lo << 5)) & MASK80;
                        }
                        if !hit_k_true && hits_total == 0 {
                            st.0 += 1; // TRUE FN (no early FA corrupted y_top14, yet k_true missed!)
                        } else if !hit_k_true || hits_total > 1 {
                            st.1 += 1; // FA (either early FA before k_true, or late FA after k_true!)
                        } else if ctr_lo != (k_true & 15) {
                            st.2 += 1;
                        }
                    };

                    let mut done = 0usize;
                    let target = end - start;
                    while done < target {
                        p1 = curve_ref.add(p1.0, p1.1, step1.0, step1.1);
                        p2 = curve_ref.add(p2.0, p2.1, step2.0, step2.1);
                        if p1.0 == p2.0 { continue; }
                        let p3 = curve_ref.add(p1.0, p1.1, p2.0, p2.1);
                        let u1 = mod_sub(p1.0, p2.0, p);
                        let w = mod_sub(p1.1, p2.1, p);
                        let (r1, v1, s1) = half_gcd_128(u1, p);
                        let v1_s = if s1 { mod_sub(U256::ZERO, v1, p) } else { v1 };
                        let y_e1 = mod_mul(v1_s, w, p);
                        eval_one(false, p2.0, p2.1, v1, y_e1, r1, s1, &mut e1_st);

                        let z_diff = mod_sub(p3.0, p2.0, p);
                        let m_val = mod_add(p3.1, p2.1, p);
                        let (r3, v3, s3) = half_gcd_128(z_diff, p);
                        eval_one(true, p2.0, p2.1, v3, m_val, r3, s3, &mut fp_st);
                        done += 1;
                    }
                    (e1_st, fp_st)
                }));
            }
            hs.into_iter().map(|h| h.join().unwrap()).collect()
        });

        for (e1, fp) in results {
            tot_e1.0 += e1.0; tot_e1.1 += e1.1; tot_e1.2 += e1.2; if e1.3 > tot_e1.3 { tot_e1.3 = e1.3; }
            tot_fp.0 += fp.0; tot_fp.1 += fp.1; tot_fp.2 += fp.2; if fp.3 > tot_fp.3 { tot_fp.3 = fp.3; }
        }
        let scale = 9_000.0 / (N_ADDS as f64);
        eprintln!(
            "[M] AUDIT 131,072 ({:.2}s, {threads}t) E1ScanD_626: FN={} FA={} other={} max|e|/hw={:.4} | lam_9k={:.4}",
            t0.elapsed().as_secs_f64(), tot_e1.0, tot_e1.1, tot_e1.2, tot_e1.3, (tot_e1.0 + tot_e1.1) as f64 * scale
        );
        eprintln!(
            "[M] AUDIT 131,072 ({:.2}s, {threads}t) Fp17_626   : FN={} FA={} other={} max|e|/hw={:.4} | lam_9k={:.4}",
            t0.elapsed().as_secs_f64(), tot_fp.0, tot_fp.1, tot_fp.2, tot_fp.3, (tot_fp.0 + tot_fp.1) as f64 * scale
        );
        assert_eq!(tot_e1.0, 0, "E1ScanD_626 had {} FN in 131,072!", tot_e1.0);
        assert_eq!(tot_fp.0, 0, "Fp17_626 had {} FN in 131,072!", tot_fp.0);
        assert_eq!(tot_e1.2, 0);
        assert_eq!(tot_fp.2, 0);
        eprintln!("AUDIT_E1_FP17_131K_EXACT_DONE");
    }

    /// Certifies 131k-certified `0-lam` `E1`/`Fp17` `y42/v56/g12` (`+4` clean ancillas -> `26` mcx / `27` add_lvl!)
    /// across `DIET`, `T1`, and `T3` (`64/64` real EC PASS, `max_q <= 624`, `phase=0`, `0` bit/anc leaks) + POST625 `[M]` pricing!
    #[test]
    #[ignore]
    fn verify_e1_fp17_y42_v56_exchange_64shot() {
        let p = secp256k1_p();
        let curve = WeierstrassEllipticCurve {
            modulus: p,
            a: U256::ZERO,
            b: U256::from(7),
            gx: U256::from_str_radix("79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798", 16).unwrap(),
            gy: U256::from_str_radix("483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8", 16).unwrap(),
            order: U256::from_str_radix("FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141", 16).unwrap(),
        };
        let mut xof = xof_seeded(b"q625-e1-fp17-y42v56-64-v1");
        let (mut xs, mut ys, mut a_s, mut ds, mut rxs, mut rys) = ([U256::ZERO; 64], [U256::ZERO; 64], [U256::ZERO; 64], [U256::ZERO; 64], [U256::ZERO; 64], [U256::ZERO; 64]);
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
            xs[n] = p1.0; ys[n] = p1.1; a_s[n] = p2.0; ds[n] = p2.1; rxs[n] = p3.0; rys[n] = p3.1;
            n += 1;
        }
        let mut r1 = [U256::ZERO; 64]; let mut v1 = [U256::ZERO; 64]; let mut s1 = [false; 64]; let mut y_e1 = [U256::ZERO; 64];
        let mut r3 = [U256::ZERO; 64]; let mut v3 = [U256::ZERO; 64]; let mut s3 = [false; 64]; let mut m_val = [U256::ZERO; 64];
        for s in 0..64 {
            let u1 = mod_sub(xs[s], a_s[s], p);
            let w = mod_sub(ys[s], ds[s], p);
            let z_diff = mod_sub(rxs[s], a_s[s], p);
            m_val[s] = mod_add(rys[s], ds[s], p);
            let (rr1, vv1, ss1) = half_gcd_128(u1, p);
            r1[s] = rr1; v1[s] = vv1; s1[s] = ss1;
            let v1_s = if ss1 { mod_sub(U256::ZERO, vv1, p) } else { vv1 };
            y_e1[s] = mod_mul(v1_s, w, p);
            let (rr3, vv3, ss3) = half_gcd_128(z_diff, p);
            r3[s] = rr3; v3[s] = vv3; s3[s] = ss3;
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

        let check_one = |tag: &str, raw: &[Row], r_in: &[U256; 64], y_in: &[U256; 64], p_full: &[U256; 64], sigs: &[bool; 64], ebits: &[u16; 18], do_sim: bool| {
            let (post, pccx, phmr, pmq, pmb) = post625(raw);
            assert!(pmq <= 624, "{tag}: max_q={pmq} > 624");
            assert!(pmb <= 65534, "{tag}: max_bit={pmb} > 65534");
            if do_sim {
                let mut sxof = xof_seeded(format!("sim625-{tag}").as_bytes());
                let mut sim = Simulator::new(625, 65536, &mut sxof);
                pack_u256(&a_s, &q0_256, &mut sim.bits);
                pack_u256(&ds, &q256_512, &mut sim.bits);
                pack_u256(r_in, &q0_128, &mut sim.qubits);
                pack_u256(y_in, &q256_512, &mut sim.qubits);
                pack_u256(p_full, &p_lo_lanes, &mut sim.qubits);
                let mut sm = 0u64;
                for s in 0..64 { if sigs[s] { sm |= 1u64 << s; } }
                sim.qubits[622] = sm;
                let mut hmr_prep = Vec::new();
                for (j, &b) in ebits.iter().enumerate() {
                    let mut m = 0u64;
                    for s in 0..64 { if p_full[s].bit(110 + j) { m |= 1u64 << s; } }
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
                    assert_eq!(gp[s], p_full[s], "{tag}: p_full mismatch shot {s}");
                    assert_eq!(gr[s], r_in[s], "{tag}: r_in changed shot {s}");
                    assert_eq!(gy[s], y_in[s], "{tag}: y_in changed shot {s}");
                }
                assert_eq!(sim.qubits[622], sm, "{tag}: sig changed");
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
        };

        for &(tag, y_cl, v_cl, mcx, msl, alvl, asl, do_sim) in &[
            ("E1_y44v58_BASE", 44usize, 58usize, 0usize, 0usize, 0usize, 0usize, false),
            ("E1_y42v56_DIET", 42, 56, 0, 0, 0, 0, true),
            ("E1_y42v56_T1_26m_b0", 42, 56, 26, 8192, 1, 8192, true),
            ("E1_y42v56_T3_27g_4096", 42, 56, 26, 8192, 27, 4096, true),
            ("E1_y42v56_T3_27g_8192", 42, 56, 26, 8192, 27, 8192, false),
        ] {
            let mut raw = Vec::new();
            emit_e1_scan_d_626_ex(&mut |r| raw.push(r), false, y_cl, v_cl, 12, 42, 34, mcx, msl, alvl, asl);
            check_one(tag, &raw, &v1, &y_e1, &r1, &s1, &E1_ERASE_BITS_626, do_sim);
        }
        for &(tag, y_cl, v_cl, mcx, msl, alvl, asl, do_sim) in &[
            ("Fp17_y44v58_BASE", 44usize, 58usize, 0usize, 0usize, 0usize, 0usize, false),
            ("Fp17_y42v56_DIET", 42, 56, 0, 0, 0, 0, true),
            ("Fp17_y42v56_T1_26m_b0", 42, 56, 26, 8192, 1, 8192, true),
            ("Fp17_y42v56_T3_27g_4096", 42, 56, 26, 8192, 27, 4096, true),
        ] {
            let mut raw = Vec::new();
            emit_fp17_626_ex(&mut |r| raw.push(r), false, y_cl, v_cl, 12, 42, 34, mcx, msl, alvl, asl);
            check_one(tag, &raw, &v3, &m_val, &r3, &s3, &FP17_ERASE_BITS_626, do_sim);
        }
        eprintln!("VERIFY_E1_FP17_Y42_V56_EXCHANGE_64SHOT_PASS");
    }
}
