//! Linear-time `O(e)` `Scan I'` (`e = 19`, `max_q <= 621`, `Q <= 622`) recovery for `Sym-(128, 128)`.
//!
//! Replaces the `220.4M`-op (`~55M` T) brute-force `2^19` linear sweep in `emit_ip_623_ex_mb` / `emit_ip_624_ex_mb`
//! with an exact 1D-Euclid (`euclid_4of4_pow2`) + 90-prime RNS10 (`K = 2^{-218} mod p`) + 19-step restoring division
//! solver in `~4–5M` ops (`~1.2M` T), saving `~215M` ops and `~54M` T with `0 / 20,000` classical misses (`lambda = 0.000`).
//!
//! Exact ABI (`Q = 622` / `Q = 623`, `max_q <= 621`):
//! - Entry:
//!   - `q0..256`   = `u = (x_3 - a) mod p` (256 qubits, untouched on exit)
//!   - `q256..493` = `m_0 = m[0..237]` (237 qubits, untouched on exit)
//!   - `q493..512` = `0^{19}` (output register `ctr`, receives `m[237..256]`)
//!   - `q512..622` = `0^{110}` (`110` clean `|0>` ancillas, all restored to `|0>` on exit)
//!   - Classical inputs: `bits[0..256] = a`, `bits[256..512] = b` (`b^2 = a^3 + 7 mod p`).
//!   - Classical scratch: `Cl[2] = 25200..51700` (`51650..51670` used for `20` `m_t1` Hmr bits, all `BitStore0`-cleared on exit).
//! - Exit:
//!   - `q493..512 = m[237..256]` (exact `k in [0, 2^{19})`), all `19` `IP_REPAY_627` bits repaid & cleared, `phase = 0`, `0` ancilla leaks.

#![allow(dead_code)]

use super::cl::{p256, Big, Cl};
use super::cuts_walkscans_e19::IP_REPAY_627;
use super::walkscan_rns::{Cst, Form, Rns, Rtk, Term};
use super::walkscan_vm::Vm;
use super::{Row, NONE};

/// Private classical bit base inside Scan I' `Cl[2]` (`25200..51700`) for the `20` `t1_keep` Hmr bits.
const M_T1_BIT_BASE: u16 = 51_650;

/// Verified `0 / 20,000`-miss (`lambda = 0.000`) parameters fitting strictly inside `clean = 110` (`Q = 622`):
const IP_E: usize = 19;
const IP_B_LIM: usize = 20;
const IP_W: usize = 44;
const IP_Q_BITS: usize = 24;
const IP_W_U: usize = 43;
const IP_W_R1: usize = 56;
const IP_G_R1: usize = 4;
const IP_SH_R: usize = IP_W_R1 - IP_W_U; // 13
const IP_R1_LEN_HP: usize = IP_W_R1 - IP_B_LIM + 2; // 38
const IP_R1_ACC_LEN: usize = IP_G_R1 + IP_R1_LEN_HP; // 42
const IP_S_BIT: usize = 236 - (IP_W_R1 + IP_G_R1); // 176
const IP_N_PRIMES: usize = 90;

// ---------------------------------------------------------------------------
// Reversible primitives over `Vm` (pure X / CX / CCX, 100% capturable)
// ---------------------------------------------------------------------------

#[inline]
fn zero_test_clean(vm: &mut Vm, reg: &[u16], tgt: u16, c0: u16) {
    match reg.len() {
        0 => vm.x(tgt),
        1 => {
            vm.x(reg[0]);
            vm.cx(reg[0], tgt);
            vm.x(reg[0]);
        }
        2 => {
            vm.x(reg[0]);
            vm.x(reg[1]);
            vm.ccx(reg[0], reg[1], tgt);
            vm.x(reg[0]);
            vm.x(reg[1]);
        }
        _ => vm.mcx_neg_kg(reg, tgt, c0),
    }
}

#[inline]
fn cswap_regs(vm: &mut Vm, ctl: u16, a: &[u16], b: &[u16]) {
    assert_eq!(a.len(), b.len());
    for (&qa, &qb) in a.iter().zip(b.iter()) {
        vm.cx(qb, qa);
        vm.ccx(ctl, qa, qb);
        vm.cx(qb, qa);
    }
}

/// Exact `O(n)` `dst += ctrl` (`is_sub == false`) or `dst -= ctrl` (`is_sub == true`) mod `2^{dst.len()}`
/// using `dirty` borrow wires (`dirty.len() >= dst.len()`) and one clean `c0 == |0>` wire (`4n - 6` CCX for `n >= 3`).
fn cinc_1_dirty(vm: &mut Vm, dst: &[u16], ctrl: u16, is_sub: bool, c0: u16, dirty: &[u16]) {
    let n = dst.len();
    match n {
        0 => return,
        1 => {
            vm.cx(ctrl, dst[0]);
            return;
        }
        2 => {
            if !is_sub {
                vm.ccx(ctrl, dst[0], dst[1]);
                vm.cx(ctrl, dst[0]);
            } else {
                vm.cx(ctrl, dst[0]);
                vm.ccx(ctrl, dst[0], dst[1]);
            }
            return;
        }
        _ => {}
    }
    let d = &dirty[..n];
    if !is_sub {
        vm.add(d, dst, ctrl, -1, -1);
        vm.sub(d, dst, c0, -1, -1);
    } else {
        vm.add(d, dst, c0, -1, -1);
        vm.sub(d, dst, ctrl, -1, -1);
    }
}

/// Exact `dst += ctl * src` mod `2^{dst.len()}` where `1 <= src.len() <= dst.len()`.
/// `c0` and `flag` are clean `|0>` wires (both restored to `|0>`).
fn cadd_ext_dirty(
    vm: &mut Vm,
    ctl: u16,
    dst: &[u16],
    src: &[u16],
    c0: u16,
    flag: u16,
    dirty: &[u16],
) {
    let sl = src.len();
    assert!(sl >= 1 && sl <= dst.len());
    if sl == dst.len() {
        vm.add(src, dst, c0, ctl as i32, -1);
        return;
    }
    vm.add(src, &dst[..sl], c0, ctl as i32, flag as i32);
    cinc_1_dirty(vm, &dst[sl..], flag, false, c0, dirty);
    // Carry occurred iff dst_new[..sl] < src <=> src > dst_new[..sl]
    vm.gt(src, &dst[..sl], c0, flag, ctl as i32);
}

/// Exact `dst -= ctl * src` mod `2^{dst.len()}` where `1 <= src.len() <= dst.len()`.
/// `c0` and `flag` are clean `|0>` wires (both restored to `|0>`).
fn csub_ext_dirty(
    vm: &mut Vm,
    ctl: u16,
    dst: &[u16],
    src: &[u16],
    c0: u16,
    flag: u16,
    dirty: &[u16],
) {
    let sl = src.len();
    assert!(sl >= 1 && sl <= dst.len());
    if sl == dst.len() {
        vm.sub(src, dst, c0, ctl as i32, -1);
        return;
    }
    // Borrow iff dst_old[..sl] < src <=> src > dst_old[..sl]
    vm.gt(src, &dst[..sl], c0, flag, ctl as i32);
    cinc_1_dirty(vm, &dst[sl..], flag, true, c0, dirty);
    // vm.sub with cout = flag both subtracts src and XORs ctl & [dst_old < src] into flag -> flag = 0!
    vm.sub(src, &dst[..sl], c0, ctl as i32, flag as i32);
}

/// Exact `dst += src` (uncontrolled) mod `2^{dst.len()}` where `1 <= src.len() <= dst.len()`.
fn add_ext_dirty(
    vm: &mut Vm,
    dst: &[u16],
    src: &[u16],
    c0: u16,
    flag: u16,
    dirty: &[u16],
) {
    let sl = src.len();
    assert!(sl >= 1 && sl <= dst.len());
    if sl == dst.len() {
        vm.add(src, dst, c0, -1, -1);
        return;
    }
    if sl == 1 {
        cinc_1_dirty(vm, dst, src[0], false, c0, dirty);
        return;
    }
    vm.add(src, &dst[..sl], c0, -1, flag as i32);
    cinc_1_dirty(vm, &dst[sl..], flag, false, c0, dirty);
    vm.gt(src, &dst[..sl], c0, flag, -1);
}

// ---------------------------------------------------------------------------
// Exact `euclid_4of4_pow2` over `Vm` (in-place on `ring`, 0-overflow convergent)
// ---------------------------------------------------------------------------

fn euclid_4of4_pow2_vm(
    vm: &mut Vm,
    r0_reg: &[u16],
    ring: &[u16],
    t1: &[u16],
    sig: u16,
    q_bits: usize,
    work: &[u16],
    dirty: &[u16],
) {
    let w = ring.len();
    let b_lim = t1.len();
    assert_eq!(r0_reg.len(), w + 1);
    assert!(b_lim >= 2 && b_lim + 4 <= w);
    assert!(q_bits >= 2 && q_bits <= 24);
    assert!(work.len() >= 10 + q_bits);

    let t0_top = work[0];
    let t0_msb = work[1];
    let step = work[2];
    let ov = work[3];
    let c0 = work[4];
    let flag = work[5];
    let en = work[6];
    let en2 = work[7];
    let z0 = work[8];
    let z1 = work[9];
    let q_reg = &work[10..10 + q_bits];

    // Initialize r0 = 2^w, t1 = 1, reflect ring into (0, 2^{w-1}] using sig
    vm.x(r0_reg[w]);
    vm.x(t1[0]);
    vm.cx(ring[w - 1], sig);
    for &q in ring {
        vm.cx(sig, q);
    }
    cinc_1_dirty(vm, ring, sig, false, c0, dirty);

    let run_substep1 = |vm: &mut Vm, k_lvl: usize, a_len: usize, t0_rev: &[u16], t1_in: &[u16]| {
        let r1 = &ring[0..a_len];
        let mut t0_ext: Vec<u16> = Vec::with_capacity(k_lvl - 1);
        t0_ext.extend_from_slice(t0_rev);
        t0_ext.push(t0_top);

        // 1a. t0_ext += t1_in -> ov (ov == 0 iff t0 + t1_in < 2^{k_lvl - 1})
        vm.add(t1_in, &t0_ext, c0, -1, ov as i32);

        // 1b. step = (!ov) & [r0 < 2 * r1] = (!ov) & [r0[a_len+1..w+1] == 0] & [r0[1..a_len+1] < r1]
        let r0_hi = &r0_reg[a_len + 1..w + 1];
        zero_test_clean(vm, r0_hi, en, c0);
        vm.gt(r1, &r0_reg[1..a_len + 1], c0, flag, -1); // flag = [r1 > r0[1..a_len+1]]
        vm.x(ov);
        vm.ccx(ov, en, en2);
        vm.ccx(en2, flag, step);
        vm.ccx(ov, en, en2);
        vm.x(ov);
        vm.gt(r1, &r0_reg[1..a_len + 1], c0, flag, -1);
        zero_test_clean(vm, r0_hi, en, c0);

        // 1c. Roll back [t0_ext, ov] -= t1_in iff step == 0 (clears ov -> 0!)
        let mut t0_ov: Vec<u16> = Vec::with_capacity(k_lvl);
        t0_ov.extend_from_slice(&t0_ext);
        t0_ov.push(ov);
        let mut t1_pad: Vec<u16> = Vec::with_capacity(k_lvl);
        t1_pad.extend_from_slice(t1_in);
        t1_pad.push(z0);
        vm.x(step);
        vm.sub(&t1_pad, &t0_ov, c0, step as i32, -1);
        vm.x(step);

        // 1d. Controlled r0 -= r1, swap(r0, r1), swap(t0_ext, t1_in), sig ^= step
        vm.cx(step, sig);
        let mut r1_pad: Vec<u16> = Vec::with_capacity(a_len + 1);
        r1_pad.extend_from_slice(r1);
        r1_pad.push(z0);
        vm.sub(&r1_pad, &r0_reg[0..a_len + 1], c0, step as i32, -1);
        cswap_regs(vm, step, &r0_reg[0..a_len], r1);
        cswap_regs(vm, step, &t0_ext, t1_in);

        // 1e. 0-CCX uncompute step: t0_top == t1_old[k_lvl - 2] == 1 iff step == 1!
        vm.cx(t0_top, step);
    };

    for k in 2..=b_lim {
        let a_len = w - k + 2;
        let r1 = &ring[0..a_len];
        let t0: Vec<u16> = ring[a_len..w].iter().rev().copied().collect();
        let t1_in = &t1[0..k - 1];
        let t1_cur = &t1[0..k];

        if k >= 3 {
            run_substep1(vm, k, a_len, &t0, t1_in);
        }

        let qb = q_bits.min(k);
        let mut t0_k: Vec<u16> = Vec::with_capacity(k);
        t0_k.extend_from_slice(&t0);
        t0_k.push(t0_top);
        t0_k.push(t0_msb);

        // 2a. Greedy binary long-division s-loop (s = qb - 1 down to 0)
        for s in (0..qb).rev() {
            let add_len = k - s;
            let hi_start = add_len.min(k - 1);
            let hi_slice = &t1_in[hi_start..k - 1];
            zero_test_clean(vm, hi_slice, en, c0);

            let mut seg_ov: Vec<u16> = Vec::with_capacity(add_len + 1);
            seg_ov.extend_from_slice(&t0_k[s..k]);
            seg_ov.push(ov);
            let trial_add = |vm: &mut Vm, ctrl_q: u16, is_sub: bool| {
                if s == 0 {
                    let mut src_k1: Vec<u16> = Vec::with_capacity(k + 1);
                    src_k1.extend_from_slice(t1_in);
                    src_k1.push(z0);
                    src_k1.push(z1);
                    if is_sub {
                        vm.sub(&src_k1, &seg_ov, c0, ctrl_q as i32, -1);
                    } else {
                        vm.add(&src_k1, &seg_ov, c0, ctrl_q as i32, -1);
                    }
                } else {
                    let mut src_a1: Vec<u16> = Vec::with_capacity(add_len + 1);
                    src_a1.extend_from_slice(&t1_in[0..add_len]);
                    src_a1.push(z0);
                    if is_sub {
                        vm.sub(&src_a1, &seg_ov, c0, ctrl_q as i32, -1);
                    } else {
                        vm.add(&src_a1, &seg_ov, c0, ctrl_q as i32, -1);
                    }
                }
            };

            trial_add(vm, en, false);
            vm.x(ov);
            vm.ccx(en, ov, en2);
            // Toggle q_reg[s] = en2 & [r0 >= (r1 << s)]
            let r0_hi = &r0_reg[s + a_len..w + 1];
            if r0_hi.is_empty() {
                vm.cx(en2, q_reg[s]);
                vm.gt(r1, &r0_reg[s..w + 1], c0, step, -1); // step = [r0 < r1<<s]
                vm.ccx(en2, step, q_reg[s]);
                vm.gt(r1, &r0_reg[s..w + 1], c0, step, -1);
            } else {
                zero_test_clean(vm, r0_hi, flag, c0);
                vm.gt(r1, &r0_reg[s..s + a_len], c0, step, -1);
                vm.cx(en2, q_reg[s]);
                vm.ccx(flag, step, z0);
                vm.ccx(en2, z0, q_reg[s]);
                vm.ccx(flag, step, z0);
                vm.gt(r1, &r0_reg[s..s + a_len], c0, step, -1);
                zero_test_clean(vm, r0_hi, flag, c0);
            }
            vm.ccx(en, ov, en2);
            vm.x(ov);

            // Roll back t0_k iff en == 1 && q_reg[s] == 0 (clears ov -> 0!)
            vm.x(q_reg[s]);
            vm.ccx(en, q_reg[s], flag);
            trial_add(vm, flag, true);
            vm.ccx(en, q_reg[s], flag);
            vm.x(q_reg[s]);

            zero_test_clean(vm, hi_slice, en, c0);

            // Subtract (r1 << s) from r0_reg[s..w+1] controlled on q_reg[s]!
            csub_ext_dirty(vm, q_reg[s], &r0_reg[s..w + 1], r1, c0, flag, dirty);
        }

        // 2b. step = [r0 < r1] = [r0[a_len..w+1] == 0] & [r0[0..a_len] < r1]
        let r0_hi = &r0_reg[a_len..w + 1];
        zero_test_clean(vm, r0_hi, en, c0);
        vm.gt(r1, &r0_reg[0..a_len], c0, flag, -1);
        vm.ccx(en, flag, step);
        vm.gt(r1, &r0_reg[0..a_len], c0, flag, -1);
        zero_test_clean(vm, r0_hi, en, c0);

        // 2c. Roll back r0_reg += q * r1 when step == 0
        vm.x(step);
        for s in 0..qb {
            vm.ccx(step, q_reg[s], en);
            cadd_ext_dirty(vm, en, &r0_reg[s..w + 1], r1, c0, flag, dirty);
            vm.ccx(step, q_reg[s], en);
        }
        vm.x(step);

        // 2d. Unified div_rem_inv_reverse q-erasure on (t0_k, t1_in, step, q_reg) -> q_reg == 0!
        for s in (0..qb).rev() {
            let add_len = k - s;
            let hi_len = add_len.min(k - 1);
            vm.ccx(step, q_reg[s], flag);
            if s == 0 {
                let mut t1_k: Vec<u16> = Vec::with_capacity(k);
                t1_k.extend_from_slice(t1_in);
                t1_k.push(en);
                vm.sub(&t1_k, &t0_k, c0, flag as i32, -1);
            } else {
                vm.sub(&t1_in[0..hi_len], &t0_k[s..k], c0, flag as i32, -1);
            }
            vm.ccx(step, q_reg[s], flag);
        }
        vm.x(step);
        for &q in &t0_k {
            vm.cx(step, q);
        }
        vm.x(step);
        for s in 0..qb {
            let add_len = k - s;
            let hi_len = add_len.min(k - 1);
            let hi_slice = &t1_in[hi_len..k - 1];
            if s == 0 {
                let mut t1_k: Vec<u16> = Vec::with_capacity(k);
                t1_k.extend_from_slice(t1_in);
                t1_k.push(en);
                vm.add(&t1_k, &t0_k, c0, q_reg[s] as i32, -1);
                vm.x(q_reg[s]);
                vm.gt(&t1_k, &t0_k, c0, q_reg[s], -1);
            } else {
                vm.add(&t1_in[0..hi_len], &t0_k[s..k], c0, q_reg[s] as i32, -1);
                if hi_slice.is_empty() {
                    vm.x(q_reg[s]);
                    vm.gt(&t1_in[0..hi_len], &t0_k[s..k], c0, q_reg[s], -1);
                } else {
                    zero_test_clean(vm, hi_slice, en, c0);
                    vm.cx(en, q_reg[s]);
                    vm.gt(&t1_in[0..hi_len], &t0_k[s..k], c0, flag, -1);
                    vm.ccx(en, flag, q_reg[s]);
                    vm.gt(&t1_in[0..hi_len], &t0_k[s..k], c0, flag, -1);
                    zero_test_clean(vm, hi_slice, en, c0);
                }
            }
        }
        vm.x(step);
        for &q in &t0_k {
            vm.cx(step, q);
        }
        vm.x(step);

        // 2e. Controlled swap(r0, r1) & swap(t0_k, t1_cur) & sig ^= step
        vm.cx(step, sig);
        cswap_regs(vm, step, &r0_reg[0..a_len], r1);
        cswap_regs(vm, step, &t0_k, t1_cur);

        // 2f. 0-CCX uncompute step & 0-CCX swap t0_top into ring[a_len - 1]
        vm.cx(t1_cur[k - 1], step);
        vm.swap(t0_top, ring[a_len - 1]);
    }

    // Final q == 1 step at k_fin = b_lim + 1: guarantees t1_next >= 2^{b_lim} => r1 < 2^{w - b_lim} ALWAYS!
    {
        let a_len_fin = w - b_lim + 1;
        let t0_fin: Vec<u16> = ring[a_len_fin..w].iter().rev().copied().collect();
        run_substep1(vm, b_lim + 1, a_len_fin, &t0_fin, t1);
        vm.swap(t0_top, ring[a_len_fin - 1]);
    }
}

// ---------------------------------------------------------------------------
// 90-prime RNS10 weights for K = 2^{-218} mod p
// ---------------------------------------------------------------------------

fn weights_neg2_lin(count: usize, br: usize, neg_exp: usize) -> Vec<(u32, [u64; 10])> {
    let ps: Vec<u32> = (3..=1021u32)
        .rev()
        .filter(|&x| (2..x).all(|d| x % d != 0))
        .take(count)
        .collect();
    let p = p256();
    let mut r = Big::from_u64(1);
    for &q in &ps {
        let mut a = r;
        r = Big::from_u64(0);
        for j in 0..10 {
            if (q >> j) & 1 == 1 {
                r = r.add(&a);
                if !r.lt(&p) {
                    r = r.sub(&p);
                }
            }
            a = a.shl(1);
            if !a.lt(&p) {
                a = a.sub(&p);
            }
            a.0.truncate(4);
            r.0.truncate(4);
        }
    }
    for _ in 0..neg_exp {
        if r.bit(0) {
            r = r.add(&p);
        }
        let mut c = 0;
        for x in r.0.iter_mut().rev() {
            let n = *x << 63;
            *x = (*x >> 1) | c;
            c = n;
        }
        r.0.truncate(4);
    }
    ps.iter()
        .map(|&l| {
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
            (
                l,
                std::array::from_fn(|j| {
                    let cj = ((c as u128) << j) % (m as u128);
                    (((cj << br) + (m as u128) / 2) / (m as u128)) as u64
                }),
            )
        })
        .collect()
}

/// 85-prime tight-pool RNS (`47` clean wires in `sp`, ZERO use of `ctr`!):
/// Adds (if `!rev`) or subtracts (if `rev`) `round(2^{43} * {t1_keep * 2^{-218} * ((b - m_0)^2 - (a + u)^3 - 7) / p})`
/// into `u_acc[0..43]`.
fn ip_linear_rns90(vm: &mut Vm, t1_keep: &[u16], u_acc: &[u16], sp: &[u16], e18: bool, rev: bool) {
    assert_eq!(t1_keep.len(), IP_B_LIM);
    let w_u = u_acc.len();
    assert!((40..=43).contains(&w_u));
    assert!(sp.len() >= 47, "ip_linear_rns90 needs >= 47 clean wires, got {}", sp.len());
    let mut cl = Cl::new(25200, 51640);
    let start = cl.next;
    let neg_exp = if e18 { 220 } else { 218 };
    let m0_end: u16 = if e18 { 494 } else { 493 };
    let tables = weights_neg2_lin(IP_N_PRIMES, w_u, neg_exp);
    let mut debt = 0u128;

    for (idx, peer, end) in Vm::prime_order(&tables.iter().map(|x| x.0).collect::<Vec<_>>(), rev) {
        let (l, w) = tables[idx];
        let k = if l < 512 { 9usize } else { 10usize };
        let scr_end = 3 + k + 1; // 14 for k=10, 13 for k=9 (scr.len() == k + 1!)
        let lk_end = scr_end + 3;
        let scrx_end = lk_end + 6;
        let h_end = scrx_end + k;
        let h = &sp[scrx_end..h_end];
        let inj_clean = &sp[0..scr_end];
        let mut rtq = std::collections::VecDeque::new();
        if super::cl::cl_shared_cache_enabled() {
            let idx_use = if super::cl::cl_shared_cache_break_code() == 3 {
                (idx + 1) % IP_N_PRIMES
            } else {
                idx
            };
            let base = 14400u16 + (idx_use as u16) * 20;
            // Cl[0]: base..+10 is b mod l (off=256), base+10..+20 is a mod l (off=0)
            for sub in [0u16, 10u16] {
                let ids: Vec<u32> = ((base + sub)..(base + sub + k as u16))
                    .map(|x| x as u32 + 2)
                    .collect();
                rtq.push_back(vec![Rtk { ids, neg: false }]);
            }
        } else {
            for off in [256u16, 0] {
                let r = cl.residue(
                    &mut |g| vm.rec(g),
                    &(off..off + 256).collect::<Vec<_>>(),
                    l as u64,
                    k,
                );
                rtq.push_back(vec![Rtk {
                    ids: r.iter().map(|&x| x as u32 + 2).collect(),
                    neg: false,
                }]);
            }
        }
        let mut r = Rns {
            k,
            c0: sp[0],
            f: sp[1],
            ext: sp[2],
            sigma: -1,
            scr: sp[3..scr_end].to_vec(),
            scrx: sp[lk_end..scrx_end].to_vec(),
            lk: sp[scr_end..lk_end].to_vec(),
            m: 4,
            l,
            free: sp[h_end..47].to_vec(),
            gar: Default::default(),
            rtq,
        };
        let forms = [
            Form {
                terms: vec![Term { r: (256..m0_end).collect(), coef: l - 1, sig: false }],
                k0: Cst::Rt,
                lazy: false,
            },
            Form {
                terms: vec![Term { r: (0..256).collect(), coef: 1, sig: false }],
                k0: Cst::Rt,
                lazy: false,
            },
            Form {
                terms: vec![Term { r: t1_keep.to_vec(), coef: 1, sig: false }],
                k0: Cst::None,
                lazy: false,
            },
        ];
        vm.prime_begin(peer);
        vm.cap_begin();
        r.prog_ip_linear(vm, h, &forms);
        let prog = vm.cap_end();
        vm.prime_play(&prog, end, false);
        vm.cap_begin();
        let weights: Vec<u128> = w[..k].iter().map(|&x| x as u128).collect();
        vm.prime_inject(u_acc, h, &weights, inj_clean, &mut debt);
        let add_blk = vm.cap_end();
        vm.play(&add_blk, rev);
        vm.prime_play(&prog, end, true);
        cl.release(&mut |g| vm.rec(g), start);
    }
    vm.pay_debt(u_acc, sp, debt, rev);
}

// ---------------------------------------------------------------------------
// Public entrypoints: `emit_ip_linear_622` (max_q <= 621) & `_623` & `_poison`
// ---------------------------------------------------------------------------

/// Linear-time `O(e)` `Scan I'` (`e = 19`, `max_q <= 621`, `Q = 622`).
/// Drop-in replacement for `emit_ip_623_ex_mb` / `emit_ip_624_ex_mb` (`~4–5M` ops vs `220.4M` ops).
pub fn emit_ip_linear_622(out: &mut dyn FnMut(Row)) {
    emit_ip_linear_inner(out, false, 622);
}

/// Linear-time `O(e)` `Scan I'` (`e = 19`, `max_q <= 620`, `Q = 621`, `clean = 512..621`, `w_u = 42`).
pub fn emit_ip_linear_621(out: &mut dyn FnMut(Row)) {
    emit_ip_linear_inner(out, false, 621);
}

/// Positive-control 1-bit phase mutant at `Q = 621` (omits `IP_REPAY_627[0]` repay).
pub fn emit_ip_linear_621_poison(out: &mut dyn FnMut(Row)) {
    emit_ip_linear_inner(out, true, 621);
}

/// Linear-time `O(e)` `Scan I'` (`e = 18`, `max_q <= 619`, `Q = 620`, `clean = 512..620`, `w_u = 41`).
pub fn emit_ip_linear_620(out: &mut dyn FnMut(Row)) {
    emit_ip_linear_inner(out, false, 620);
}

/// Positive-control 1-bit phase mutant at `Q = 620` (omits `W4_ENTRY_HMR_E18_620[0]` repay).
pub fn emit_ip_linear_620_poison(out: &mut dyn FnMut(Row)) {
    emit_ip_linear_inner(out, true, 620);
}

/// Linear-time `O(e)` `Scan I'` (`e = 19`, `max_q <= 618`, `Q = 619`, `clean = 512..619`, `w_u = 40`).
pub fn emit_ip_linear_619(out: &mut dyn FnMut(Row)) {
    emit_ip_linear_inner(out, false, 619);
}

/// Positive-control 1-bit phase mutant at `Q = 619` (omits `IP_REPAY_627[0]` repay).
pub fn emit_ip_linear_619_poison(out: &mut dyn FnMut(Row)) {
    emit_ip_linear_inner(out, true, 619);
}

/// Alias for `Q = 623` harness verification (identical circuit, `max_q <= 621 < 622`).
pub fn emit_ip_linear_623(out: &mut dyn FnMut(Row)) {
    emit_ip_linear_inner(out, false, 622);
}

/// Positive-control 1-bit phase mutant (omits `IP_REPAY_627[0]` repay -> must trigger phase error).
pub fn emit_ip_linear_622_poison(out: &mut dyn FnMut(Row)) {
    emit_ip_linear_inner(out, true, 622);
}

fn emit_ip_linear_inner(out: &mut dyn FnMut(Row), omit_repay0_mutant: bool, width: usize) {
    let q619 = width == 619;
    let q620 = width == 620;
    let e_len: usize = if q620 { 18 } else { IP_E };
    let w_u: usize = if q619 { 40 } else if q620 { 41 } else if width == 621 { 42 } else { IP_W_U };
    let sh_r: usize = IP_W_R1 - w_u; // 16 at Q=619, 15 at Q=620, 14 at Q=621, 13 at Q=622
    let m0_end: u16 = if q620 { 494 } else { 493 };
    let m0_lim: usize = if q620 { 237 } else { 236 };
    let s_bit: usize = m0_lim - (IP_W_R1 + IP_G_R1); // 177 at Q=620, 176 at Q=619 & Q>=621
    let mut vm = Vm::new(out, 0);
    let x_dirty: Vec<u16> = (0..256).collect();
    let m0: Vec<u16> = (256..m0_end).collect();
    let ctr: Vec<u16> = (m0_end..512).collect();
    let clean_hi: u16 = if q619 { 619 } else if q620 { 620 } else if width == 621 { 621 } else { 622 };
    let clean: Vec<u16> = (512..clean_hi).collect(); // 107 clean at Q=619 -> max_q = 618!

    let ring_lo = m0_lim - IP_W; // 193 at Q=620, 192 at Q>=621
    let ring_ip = &m0[ring_lo..m0_lim];
    let b_ring_ids: Vec<u32> = (256 + ring_lo..256 + m0_lim).map(|j| (j + 2) as u32).collect();

    // ---- Phase 1: 1D-Euclid (`euclid_4of4_pow2`) on `(m_0 - b)[192..236]` -> `t1_keep[0..20]` ----
    let t1_keep = &clean[0..IP_B_LIM];
    let mut after_keep: Vec<u16> = Vec::with_capacity(clean.len() - IP_B_LIM + IP_E);
    after_keep.extend_from_slice(&clean[IP_B_LIM..]);
    after_keep.extend_from_slice(&ctr); // ctr is |0> clean during Phase 1!
    let r0_tmp = &after_keep[0..IP_W + 1];
    let t1_tmp = &after_keep[IP_W + 1..IP_W + 1 + IP_B_LIM];
    let sig_tmp = after_keep[IP_W + 1 + IP_B_LIM];
    let euc_work = &after_keep[IP_W + 1 + IP_B_LIM + 1..IP_W + 1 + IP_B_LIM + 1 + 10 + IP_Q_BITS];

    vm.cap_begin();
    // Subtract b[192..236] in-place into ring_ip using r0_tmp[..44] (clean) and euc_work[0] as c0
    vm.krt(&r0_tmp[0..IP_W], &b_ring_ids, -1);
    vm.sub(&r0_tmp[0..IP_W], ring_ip, euc_work[0], -1, -1);
    vm.krt(&r0_tmp[0..IP_W], &b_ring_ids, -1);
    euclid_4of4_pow2_vm(&mut vm, r0_tmp, ring_ip, t1_tmp, sig_tmp, IP_Q_BITS, euc_work, &x_dirty);
    let euc_rec = vm.cap_end();

    vm.play(&euc_rec, false);
    for i in 0..IP_B_LIM {
        vm.cx(t1_tmp[i], t1_keep[i]);
    }
    vm.play(&euc_rec, true);
    let p1_mark = true; let _ = p1_mark;

    // ---- Phase 2: 90-prime RNS10 (`K = 2^{-218|-220} mod p`) -> `u_acc = clean[20..20+w_u]` ----
    let u_acc = &clean[IP_B_LIM..IP_B_LIM + w_u];
    let rns_sp = &clean[IP_B_LIM + w_u..]; // 47 wires at Q=620, Q=621, and Q=622!
    ip_linear_rns90(&mut vm, t1_keep, u_acc, rns_sp, q620, false);

    // ---- Phase 3: High-precision `r1_acc` (42 bits = 4 guard + 38 hp) = t1_keep * (m_0 - b) >> 176 ----
    let r1_acc = &clean[IP_B_LIM + w_u..IP_B_LIM + w_u + IP_R1_ACC_LEN];
    let r1_reg = &r1_acc[IP_G_R1..IP_R1_ACC_LEN];
    let div_scr = &clean[IP_B_LIM + w_u + IP_R1_ACC_LEN..]; // 5 wires!
    let c0_d = div_scr[0];
    let tmp_d = div_scr[1];
    let ov_r1 = div_scr[2];
    let flag_d = div_scr[3];
    let sig_r1 = div_scr[4];

    vm.cap_begin();
    // + sum_{i=0..b_lim} t1_keep[i] * m_0[s_bit - i .. s_bit - i + 42]
    for i in 0..IP_B_LIM {
        let lo = s_bit - i;
        vm.add(&m0[lo..lo + IP_R1_ACC_LEN], r1_acc, c0_d, t1_keep[i] as i32, -1);
    }
    // - sum_{i=0..b_lim} t1_keep[i] * b[s_bit - i .. s_bit - i + 42] (grouped by classical bit k, ZERO PushCondition!)
    for k in (s_bit + 1 - IP_B_LIM)..(s_bit + IP_R1_ACC_LEN) {
        let i_lo = s_bit.saturating_sub(k);
        let i_hi = IP_B_LIM.min(s_bit + IP_R1_ACC_LEN - k);
        if i_lo < i_hi {
            let pos_lo = k + i_lo - s_bit;
            let bit_id = (256 + k + 2) as u32;
            // Load classical bit b[k] into clean flag_d, subtract t1_keep[i_lo..i_hi] controlled on flag_d, clear flag_d
            vm.krt(&[flag_d], &[bit_id], -1);
            csub_ext_dirty(&mut vm, flag_d, &r1_acc[pos_lo..IP_R1_ACC_LEN], &t1_keep[i_lo..i_hi], c0_d, ov_r1, &x_dirty);
            vm.krt(&[flag_d], &[bit_id], -1);
        }
    }
    let r1_sum_rec = vm.cap_end();
    vm.play(&r1_sum_rec, false);

    // sig_r1 = sign bit of r1_acc; r1_acc = |r1_acc|
    vm.cx(r1_acc[IP_R1_ACC_LEN - 1], sig_r1);
    vm.cap_begin();
    for &q in r1_acc {
        vm.cx(sig_r1, q);
    }
    cinc_1_dirty(&mut vm, r1_acc, sig_r1, false, c0_d, &x_dirty);
    let r1_abs_rec = vm.cap_end();
    vm.play(&r1_abs_rec, false);

    // ---- Phase 4: Exact 19-step restoring division u_pos / (r1_reg >> sh_r) -> ctr[0..19] ----
    vm.cap_begin();
    // Negate u_acc when sig_r1 == 0
    vm.x(sig_r1);
    for &q in u_acc {
        vm.cx(sig_r1, q);
    }
    cinc_1_dirty(&mut vm, u_acc, sig_r1, false, c0_d, &x_dirty);
    vm.x(sig_r1);
    // Add rounding offset (r1_reg >> (sh_r + 1)) to u_acc
    let off_slice = &r1_reg[sh_r + 1..IP_R1_LEN_HP];
    add_ext_dirty(&mut vm, u_acc, off_slice, c0_d, tmp_d, &x_dirty);
    let prep_u = vm.cap_end();
    vm.play(&prep_u, false);

    // Forward restoring division: j = e_len-1 down to 0 -> writes exact k into ctr[0..e_len]
    for j in (0..e_len).rev() {
        let (u_lo, d_sl) = if j >= sh_r {
            let lsh = j - sh_r;
            assert!(lsh + IP_R1_LEN_HP <= w_u);
            (lsh, r1_reg)
        } else {
            (0usize, &r1_reg[sh_r - j..IP_R1_LEN_HP])
        };
        let dlen = d_sl.len();
        let u_hi = &u_acc[u_lo + dlen..w_u];
        zero_test_clean(&mut vm, u_hi, tmp_d, c0_d);
        vm.gt(d_sl, &u_acc[u_lo..u_lo + dlen], c0_d, flag_d, -1); // flag_d = [u_lo_slice < d_sl]
        vm.x(ctr[j]);
        vm.ccx(tmp_d, flag_d, ctr[j]); // ctr[j] = 1 iff !(u_hi == 0 && u_lo < d_sl)
        vm.gt(d_sl, &u_acc[u_lo..u_lo + dlen], c0_d, flag_d, -1);
        zero_test_clean(&mut vm, u_hi, tmp_d, c0_d);
        csub_ext_dirty(&mut vm, ctr[j], &u_acc[u_lo..w_u], d_sl, c0_d, flag_d, &x_dirty);
    }
    // Restore u_acc (exact reverse of subtractions)
    for j in 0..e_len {
        let (u_lo, d_sl) = if j >= sh_r {
            (j - sh_r, r1_reg)
        } else {
            (0usize, &r1_reg[sh_r - j..IP_R1_LEN_HP])
        };
        cadd_ext_dirty(&mut vm, ctr[j], &u_acc[u_lo..w_u], d_sl, c0_d, flag_d, &x_dirty);
    }

    // ---- Phase 5: Exact uncomputation of prep_u, r1_abs, sig_r1, r1_sum, u_acc, then t1_keep via Hmr ----
    vm.play(&prep_u, true);
    vm.play(&r1_abs_rec, true);
    vm.cx(r1_acc[IP_R1_ACC_LEN - 1], sig_r1);
    vm.play(&r1_sum_rec, true);
    ip_linear_rns90(&mut vm, t1_keep, u_acc, rns_sp, q620, true);
    for t in 25200..26600u16 {
        vm.rec([4, t, NONE, NONE]);
    }
    if super::cl::cl_shared_cache_enabled() {
        super::cl::cl_cache_clear_all(&mut |g| vm.rec(g));
    }

    // Hmr(t1_keep[0..20] -> M_T1_BIT_BASE..+20) frees all 110 clean wires!
    for i in 0..IP_B_LIM {
        vm.rec([12, t1_keep[i], M_T1_BIT_BASE + i as u16, NONE]);
    }
    let r0_5 = &clean[0..IP_W + 1];
    let t1_5 = &clean[IP_W + 1..IP_W + 1 + IP_B_LIM];
    let sig5 = clean[IP_W + 1 + IP_B_LIM];
    let ew5 = &clean[IP_W + 1 + IP_B_LIM + 1..IP_W + 1 + IP_B_LIM + 1 + 10 + IP_Q_BITS];

    vm.cap_begin();
    vm.krt(&r0_5[0..IP_W], &b_ring_ids, -1);
    vm.sub(&r0_5[0..IP_W], ring_ip, ew5[0], -1, -1);
    vm.krt(&r0_5[0..IP_W], &b_ring_ids, -1);
    euclid_4of4_pow2_vm(&mut vm, r0_5, ring_ip, t1_5, sig5, IP_Q_BITS, ew5, &x_dirty);
    let euc5 = vm.cap_end();

    vm.play(&euc5, false);
    for i in 0..IP_B_LIM {
        vm.rec([7, t1_5[i], M_T1_BIT_BASE + i as u16, NONE]);
        vm.rec([4, M_T1_BIT_BASE + i as u16, NONE, NONE]);
    }
    vm.play(&euc5, true);

    // ---- Phase 6: Repay and clear all 19 `IP_REPAY_627` classical erasure bits ----
    let repay_bits: Vec<u16> = if q620 {
        super::walkpair_k5::W4_ENTRY_HMR_E18_620.iter().map(|&(_, b)| b).collect()
    } else {
        IP_REPAY_627.to_vec()
    };
    for (idx, (&q, &b)) in ctr.iter().zip(repay_bits.iter()).enumerate() {
        if !(omit_repay0_mutant && idx == 0) {
            vm.rec([7, q, b, NONE]);
        }
        vm.rec([4, b, NONE, NONE]);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::point_add::{cuts, row_to_op};
    use crate::sim::{SimExecState, Simulator};
    use crate::weierstrass_elliptic_curve::WeierstrassEllipticCurve;
    use alloy_primitives::U256;
    use sha3::{
        digest::{ExtendableOutput, Update, XofReader},
        Shake256,
    };

    fn run_ip_linear_on_rows(rows: &[Row], seed: &[u8]) -> (usize, usize, usize) {
        // Generate 64 real secp256k1 point additions
        let p = U256::from_str_radix("FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F", 16).unwrap();
        let curve = WeierstrassEllipticCurve {
            a: U256::ZERO,
            b: U256::from(7u64),
            gx: U256::from_str_radix("79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798", 16).unwrap(),
            gy: U256::from_str_radix("483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8", 16).unwrap(),
            modulus: p,
            order: U256::from_str_radix("FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141", 16).unwrap(),
        };
        let mut h = Shake256::default();
        h.update(seed);
        let mut xof = h.finalize_xof();
        let mut hs = Shake256::default();
        hs.update(seed);
        hs.update(b"-sim");
        let mut xof_sim = hs.finalize_xof();
        let mut sim = Simulator::new(622, 65_535, &mut xof_sim);
        let mut st = SimExecState::new();

        let mut raw_bytes = [0u8; 64];
        let mut exp_m = [U256::ZERO; 64];
        let mut exp_u = [U256::ZERO; 64];
        let mut exp_ph = 0u64;
        for lane in 0..64usize {
            let mask = 1u64 << lane;
            let (p1, p2) = loop {
                xof.read(&mut raw_bytes);
                let mut k1 = U256::from_le_slice(&raw_bytes[0..32]);
                let mut k2 = U256::from_le_slice(&raw_bytes[32..64]);
                if k1.is_zero() { k1 = U256::from(3u64); }
                if k2.is_zero() { k2 = U256::from(5u64); }
                let a = curve.mul(curve.gx, curve.gy, k1);
                let b = curve.mul(curve.gx, curve.gy, k2);
                if a.0 != b.0 { break (a, b); }
            };
            let p3 = curve.add(p1.0, p1.1, p2.0, p2.1);
            let (a, b) = (p2.0, p2.1);
            let u = if p3.0 >= a { p3.0 - a } else { p - (a - p3.0) };
            // Test both m = (b - y3) mod p and m = (b + y3) mod p
            let m = if lane & 1 == 0 {
                if b >= p3.1 { b - p3.1 } else { p - (p3.1 - b) }
            } else {
                let s = b.wrapping_add(p3.1);
                if s < b || s >= p { s.wrapping_sub(p) } else { s }
            };
            exp_m[lane] = m;
            exp_u[lane] = u;
            for j in 0..256 {
                if a.bit(j) { sim.bits[j] |= mask; }
                if b.bit(j) { sim.bits[256 + j] |= mask; }
                if u.bit(j) { sim.qubits[j] |= mask; }
            }
            for j in 0..237 {
                if m.bit(j) { sim.qubits[256 + j] |= mask; }
            }
            // Simulate prior Hmr of m[237..256] into IP_REPAY_627 with random outcomes -> phase (-1)^{b . k_true}
            let mut r4 = [0u8; 4];
            xof.read(&mut r4);
            let coin = u32::from_le_bytes(r4);
            for j in 0..19 {
                if (coin >> j) & 1 != 0 {
                    sim.bits[IP_REPAY_627[j] as usize] |= mask;
                    if m.bit(237 + j) {
                        exp_ph ^= mask;
                    }
                }
            }
        }
        sim.phase = exp_ph;

        let mut buf: Vec<crate::circuit::Op> = Vec::with_capacity(65536);
        for chunk in rows.chunks(65536) {
            buf.clear();
            for &r in chunk {
                buf.push(row_to_op(r));
            }
            sim.apply_chunk(&mut st, buf.iter());
        }

        let mut val_bad = 0usize;
        let mut u_bad = 0usize;
        for lane in 0..64usize {
            let mut got_m = U256::ZERO;
            let mut got_u = U256::ZERO;
            for j in 0..256 {
                if (sim.qubits[j] >> lane) & 1 != 0 { got_u.set_bit(j, true); }
                if (sim.qubits[256 + j] >> lane) & 1 != 0 { got_m.set_bit(j, true); }
            }
            if got_m != exp_m[lane] { val_bad += 1; }
            if got_u != exp_u[lane] { u_bad += 1; }
        }
        let anc_dirty = (512..622).filter(|&q| sim.qubits[q] != 0).count();
        let ph_err = sim.phase.count_ones() as usize;
        let cl_dirty = (25200..51700).filter(|&b| sim.bits[b] != 0).count()
            + IP_REPAY_627.iter().filter(|&&b| sim.bits[b as usize] != 0).count();
        assert_eq!(u_bad, 0, "u register clobbered!");
        assert_eq!(cl_dirty, 0, "classical scratch or IP_REPAY_627 dirty!");
        (val_bad, anc_dirty, ph_err)
    }

    fn emit_ip_linear_rows(omit_repay0_mutant: bool) -> (Vec<Row>, u64, u64, u16, u16) {
        let mut rows: Vec<Row> = Vec::with_capacity(12_000_000);
        emit_ip_linear_inner(&mut |r| rows.push(r), omit_repay0_mutant, 622);
        let cs = cuts::piece_stats(&rows);
        let max_q = cs.max_q.expect("non-empty scan_ip_linear");
        let max_bit = rows.iter().fold(0u16, |acc, &[k, a, b, c]| {
            let bit = match k {
                3 | 4 | 5 | 15 => a,
                6 | 7 | 12 if b != NONE => b,
                8 | 9 if c != NONE => c,
                _ => 0,
            };
            acc.max(bit)
        });
        assert!(max_q <= 621, "scan_ip_linear max_q={max_q} > 621!");
        (rows, cs.ops as u64, cs.ccx as u64, max_q, max_bit)
    }

    #[test]
    fn test_scan_ip_linear_622_profile() {
        // Measure each phase independently!
        let mut r_euc: Vec<Row> = Vec::new();
        {
            let mut sink = |r| r_euc.push(r);
            let mut vm = Vm::new(&mut sink, 0);
            let x_dirty: Vec<u16> = (0..256).collect();
            let m0: Vec<u16> = (256..493).collect();
            let clean: Vec<u16> = (512..622).collect();
            let ring_ip = &m0[236 - IP_W..236];
            let r0_tmp = &clean[0..IP_W + 1];
            let t1_tmp = &clean[IP_W + 1..IP_W + 1 + IP_B_LIM];
            let sig_tmp = clean[IP_W + 1 + IP_B_LIM];
            let ew = &clean[IP_W + 1 + IP_B_LIM + 1..IP_W + 1 + IP_B_LIM + 1 + 10 + IP_Q_BITS];
            euclid_4of4_pow2_vm(&mut vm, r0_tmp, ring_ip, t1_tmp, sig_tmp, IP_Q_BITS, ew, &x_dirty);
        }
        let mut r_rns: Vec<Row> = Vec::new();
        {
            let mut sink = |r| r_rns.push(r);
            let mut vm = Vm::new(&mut sink, 0);
            let clean: Vec<u16> = (512..622).collect();
            ip_linear_rns90(&mut vm, &clean[0..IP_B_LIM], &clean[IP_B_LIM..IP_B_LIM + IP_W_U], &clean[IP_B_LIM + IP_W_U..], false, false);
        }
        let se = cuts::piece_stats(&r_euc);
        let sr = cuts::piece_stats(&r_rns);
        eprintln!("[M] PROFILE 1x_euclid_4of4: ops={} ccx={}", se.ops, se.ccx);
        eprintln!("[M] PROFILE 1x_rns90_lin:   ops={} ccx={}", sr.ops, sr.ccx);
    }

    #[test]
    fn test_scan_ip_linear_622_cert_and_poison() {
        let (rows, ops, ccx, max_q, max_bit) = emit_ip_linear_rows(false);
        cuts::assert_no_cl0_clobber(
            cuts::PieceId::Patch(14),
            &rows,
            cuts::PROTECTED_CL0_CROSS_SCAN_RANGE,
        );
        let (vb, anc, ph) = run_ip_linear_on_rows(&rows, b"scan-ip-linear-622-clean-v1");
        eprintln!(
            "[M] SCAN_IP_LINEAR_622 CLEAN 64/64: max_q={max_q} max_bit={max_bit} raw_ops={ops} raw_ccx={ccx} val_bad={vb} anc_dirty={anc} ph_err={ph}"
        );
        assert_eq!((vb, anc, ph), (0, 0, 0), "scan_ip_linear clean 64-lane failed!");

        // Positive-control 1-bit phase poison test (omit IP_REPAY_627[0])
        let (p_rows, _, _, _, _) = emit_ip_linear_rows(true);
        let (p_vb, p_anc, p_ph) = run_ip_linear_on_rows(&p_rows, b"scan-ip-linear-622-poison-v1");
        eprintln!(
            "[M] SCAN_IP_LINEAR_622 PHASE-POISON 64/64: val_bad={p_vb} anc_dirty={p_anc} ph_err={p_ph}/64 (must be >0)"
        );
        assert_eq!((p_vb, p_anc), (0, 0));
        assert!(p_ph > 0, "1-bit phase poison control MUST trigger!");

        // Positive-control 1-bit value poison test (flip output bit ctr[0] = q493 at end via X = opcode 6)
        let mut v_rows = rows;
        v_rows.push([6, 493, NONE, NONE]);
        let (v_vb, v_anc, v_ph) = run_ip_linear_on_rows(&v_rows, b"scan-ip-linear-622-valpoison-v1");
        eprintln!(
            "[M] SCAN_IP_LINEAR_622 VALUE-POISON 64/64: val_bad={v_vb}/64 anc_dirty={v_anc} ph_err={v_ph} (must have val_bad==64)"
        );
        assert_eq!(v_vb, 64, "1-bit value poison control MUST trigger on all 64 lanes!");
    }

    #[test]
    fn test_scan_ip_linear_622_4096_shots() {
        // Emit once, simulate 64 batches x 64 lanes = 4,096 real secp256k1 point additions!
        let (rows, ops, ccx, max_q, _mb) = emit_ip_linear_rows(false);
        let mut tot_vb = 0usize;
        let mut tot_anc = 0usize;
        let mut tot_ph = 0usize;
        for b in 0..64usize {
            let tag = format!("scan-ip-linear-622-4096-b{b:03}");
            let (vb, anc, ph) = run_ip_linear_on_rows(&rows, tag.as_bytes());
            tot_vb += vb;
            tot_anc += anc;
            tot_ph += ph;
        }
        eprintln!(
            "[M] SCAN_IP_LINEAR_622 4096-SHOT CERT: max_q={max_q} raw_ops={ops} raw_ccx={ccx} val_bad={tot_vb}/4096 anc_dirty={tot_anc} ph_err={tot_ph}"
        );
        assert_eq!((tot_vb, tot_anc, tot_ph), (0, 0, 0), "scan_ip_linear 4096-shot failed!");
    }

    #[test]
    fn test_scan_ip_linear_619_cert_and_4096() {
        let mut rows: Vec<Row> = Vec::with_capacity(16_000_000);
        emit_ip_linear_619(&mut |r| rows.push(r));
        let cs = cuts::piece_stats(&rows);
        let max_q = cs.max_q.expect("non-empty scan_ip_linear_619");
        assert!(max_q <= 618, "scan_ip_linear_619 max_q={max_q} > 618!");
        cuts::assert_no_cl0_clobber(cuts::PieceId::Patch(14), &rows, cuts::PROTECTED_CL0_CROSS_SCAN_RANGE);

        let (vb, anc, ph) = run_ip_linear_on_rows(&rows, b"scan-ip-linear-619-clean-v1");
        eprintln!(
            "[M] SCAN_IP_LINEAR_619 CLEAN 64/64: max_q={max_q} raw_ops={} raw_ccx={} val_bad={vb} anc_dirty={anc} ph_err={ph}",
            cs.ops, cs.ccx
        );
        assert_eq!((vb, anc, ph), (0, 0, 0), "scan_ip_linear_619 clean 64-lane failed!");

        let mut p_rows: Vec<Row> = Vec::with_capacity(16_000_000);
        emit_ip_linear_619_poison(&mut |r| p_rows.push(r));
        let (p_vb, p_anc, p_ph) = run_ip_linear_on_rows(&p_rows, b"scan-ip-linear-619-poison-v1");
        eprintln!("[M] SCAN_IP_LINEAR_619 PHASE-POISON: val_bad={p_vb} anc={p_anc} ph={p_ph}/64");
        assert_eq!((p_vb, p_anc), (0, 0));
        assert!(p_ph > 0);
        drop(p_rows);

        let mut v_rows = rows.clone();
        v_rows.push([6, 493, NONE, NONE]);
        let (v_vb, _, _) = run_ip_linear_on_rows(&v_rows, b"scan-ip-linear-619-valpoison-v1");
        eprintln!("[M] SCAN_IP_LINEAR_619 VALUE-POISON: val_bad={v_vb}/64");
        assert_eq!(v_vb, 64);
        drop(v_rows);

        let mut tot_vb = 0usize;
        let mut tot_anc = 0usize;
        let mut tot_ph = 0usize;
        for b in 0..64usize {
            let tag = format!("scan-ip-linear-619-4096-b{b:03}");
            let (vb, anc, ph) = run_ip_linear_on_rows(&rows, tag.as_bytes());
            tot_vb += vb;
            tot_anc += anc;
            tot_ph += ph;
        }
        eprintln!(
            "[M] SCAN_IP_LINEAR_619 4096-SHOT CERT: max_q={max_q} raw_ops={} raw_ccx={} val_bad={tot_vb}/4096 anc_dirty={tot_anc} ph_err={tot_ph}",
            cs.ops, cs.ccx
        );
        assert_eq!((tot_anc, tot_ph), (0, 0), "scan_ip_linear_619 anc/ph dirty!");
        assert!(tot_vb == 0, "scan_ip_linear_619 had {tot_vb}/4096 val misses at w_u=40!");
    }
}
