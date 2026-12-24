//! Reversible low-width RNS-CRT + 2D-Euclid Linear Killer + Sequential-2D-Euclid quadratic scan
//! engine for `sub100m` (`Q = 631` and `Q = 623` `< 100M T`).
//!
//! Architecture:
//!   - 10-bit Prime RNS-CRT (`l_i in [347..=1021]`, `L > 2^970`) with 8-bit `frac_acc`
//!     (ZERO integer `k` register, <= 34 LSB error, <= 53 clean scratch wires!).
//!   - Exact Power-of-Two In-Place Odd-Unit 3-of-4 Euclid (`w + B` wires, 0-CCX step uncompute).
//!   - `ScanIp` Linear Killer (`A = 1`, zero RNS for `B = 2*(N0 + oy)`, `e_w4 = 40..48`).
//!   - Unified `Seq-2D-Euclid` quadratic scan engine for all 7 quadratic scans
//!     (`ScanB, E1, F18, ScanI, ScanBp, Fp17, E5`) at any `e in 11..=20`.

#![allow(dead_code)]

use crate::circuit::{BitId, QubitId as Q, NO_BIT};
use super::arith::{cswap_regs, down_m, up_m, Dm};
use super::builder::B;
use super::frogdrop_sched::{p, N};
use super::lehmer_inv::{add_const_u64, barrel_rot, top_prod_acc_dirty_guard_g, top_prod_acc_zero_anc, v2_probe_pool};
use super::lehmer_pl::zoom_ge_cap;
use super::mask::mcx_dirty;

/// 104 largest odd 10-bit primes (1021 down to 347); product L > 2^970 bits.
pub(crate) const PRIMES_10B: [u64; 104] = [
    1021, 1019, 1013, 1009, 997, 991, 983, 977, 971, 967, 953, 947, 941, 937, 929, 919,
    911, 907, 887, 883, 881, 877, 863, 859, 857, 853, 839, 829, 827, 823, 821, 811,
    809, 797, 787, 773, 769, 761, 757, 751, 743, 739, 733, 727, 719, 709, 701, 691,
    683, 677, 673, 661, 659, 653, 647, 643, 641, 631, 619, 617, 613, 607, 601, 599,
    593, 587, 577, 571, 569, 563, 557, 547, 541, 523, 521, 509, 503, 499, 491, 487,
    479, 467, 463, 461, 457, 449, 443, 439, 433, 431, 421, 419, 409, 401, 397, 389,
    383, 379, 373, 367, 359, 353, 349, 347,
];

// =========================================================================
// 1. EXACT SMALL-WIDTH CLEAN + CUCCARO PRIMITIVES
// =========================================================================

/// Gidney ripple adder `dst <- (dst + a) mod 2^w` (`carries.len() >= w - 1` clean |0>).
/// Exact cost: `w - 1` CCX (`and_c`/`and_u`).
pub(crate) fn add_clean(b: &mut B, a: &[Q], dst: &[Q], carries: &[Q]) {
    let w = dst.len();
    assert_eq!(a.len(), w);
    if w == 0 {
        return;
    }
    if w == 1 {
        b.cx(a[0], dst[0]);
        return;
    }
    assert!(carries.len() >= w - 1);
    b.and_c(a[0], dst[0], carries[0]);
    for j in 1..w - 1 {
        let ci = carries[j - 1];
        b.cx(ci, a[j]);
        b.cx(ci, dst[j]);
        b.and_c(a[j], dst[j], carries[j]);
        b.cx(ci, carries[j]);
    }
    b.cx(carries[w - 2], dst[w - 1]);
    b.cx(a[w - 1], dst[w - 1]);
    for j in (1..w - 1).rev() {
        let ci = carries[j - 1];
        b.cx(ci, carries[j]);
        b.and_u(a[j], dst[j], carries[j]);
        b.cx(ci, a[j]);
        b.cx(a[j], dst[j]);
    }
    b.and_u(a[0], dst[0], carries[0]);
    b.cx(a[0], dst[0]);
}

/// Gidney ripple subtractor `dst <- (dst - a) mod 2^w`.
pub(crate) fn sub_clean(b: &mut B, a: &[Q], dst: &[Q], carries: &[Q]) {
    for &q in dst {
        b.x(q);
    }
    add_clean(b, a, dst, carries);
    for &q in dst {
        b.x(q);
    }
}

/// Gidney ripple adder with overflow `ov ^= carry_out(dst + a)` (`carries.len() >= w - 1`).
pub(crate) fn add_clean_ov(b: &mut B, a: &[Q], dst: &[Q], ov: Q, carries: &[Q]) {
    let w = dst.len();
    assert_eq!(a.len(), w);
    assert!(w >= 1);
    if w == 1 {
        b.ccx(a[0], dst[0], ov);
        b.cx(a[0], dst[0]);
        return;
    }
    assert!(carries.len() >= w - 1);
    b.and_c(a[0], dst[0], carries[0]);
    for j in 1..w - 1 {
        let ci = carries[j - 1];
        b.cx(ci, a[j]);
        b.cx(ci, dst[j]);
        b.and_c(a[j], dst[j], carries[j]);
        b.cx(ci, carries[j]);
    }
    {
        let ci = carries[w - 2];
        b.cx(ci, a[w - 1]);
        b.cx(ci, dst[w - 1]);
        b.ccx(a[w - 1], dst[w - 1], ov);
        b.cx(ci, ov);
        b.cx(ci, a[w - 1]);
        b.cx(a[w - 1], dst[w - 1]);
    }
    for j in (1..w - 1).rev() {
        let ci = carries[j - 1];
        b.cx(ci, carries[j]);
        b.and_u(a[j], dst[j], carries[j]);
        b.cx(ci, a[j]);
        b.cx(a[j], dst[j]);
    }
    b.and_u(a[0], dst[0], carries[0]);
    b.cx(a[0], dst[0]);
}

/// Cuccaro ripple adder `dst <- (dst + src) mod 2^w` with optional `ov ^= carry_out`.
/// Uses ONLY 1 clean wire `c0` (ZERO clean carry stack!).
pub(crate) fn add_cuccaro(b: &mut B, dst: &[Q], src: &[Q], ov: Option<Q>, c0: Q) {
    let w = dst.len();
    assert_eq!(src.len(), w);
    if w == 0 {
        return;
    }
    if w == 1 {
        if let Some(o) = ov {
            b.ccx(src[0], dst[0], o);
        }
        b.cx(src[0], dst[0]);
        return;
    }
    let u = up_m(b, dst, src, c0, false);
    b.play(&u, false);
    if let Some(o) = ov {
        b.cx(src[w - 1], o);
    }
    let d = down_m(b, dst, src, c0, Dm::Sum, false);
    b.play(&d, false);
}

/// Cuccaro ripple subtractor `dst <- (dst - src) mod 2^w`.
pub(crate) fn sub_cuccaro(b: &mut B, dst: &[Q], src: &[Q], borrow: Option<Q>, c0: Q) {
    let w = dst.len();
    assert_eq!(src.len(), w);
    if w == 0 {
        return;
    }
    if w == 1 {
        if let Some(o) = borrow {
            b.x(dst[0]);
            b.ccx(src[0], dst[0], o);
            b.x(dst[0]);
        }
        b.cx(src[0], dst[0]);
        return;
    }
    let u = up_m(b, dst, src, c0, true);
    b.play(&u, false);
    if let Some(o) = borrow {
        b.cx(src[w - 1], o);
    }
    let d = down_m(b, dst, src, c0, Dm::Sum, true);
    b.play(&d, false);
}

/// Exact Cuccaro unsigned comparison `out ^= [a < rhs]` using ONLY 1 clean wire `c0`.
pub(crate) fn cmp_lt_cuccaro(b: &mut B, a: &[Q], rhs: &[Q], out: Q, c0: Q) {
    let w = a.len();
    assert_eq!(rhs.len(), w);
    if w == 0 {
        return;
    }
    if w == 1 {
        b.x(a[0]);
        b.ccx(a[0], rhs[0], out);
        b.x(a[0]);
        return;
    }
    let u = up_m(b, a, rhs, c0, true);
    b.play(&u, false);
    b.cx(rhs[w - 1], out);
    b.play(&u, true);
}

/// Controlled Cuccaro adder `if ctrl { dst <- (dst + src) mod 2^w }`, 1 clean wire `c0`.
pub(crate) fn cadd_cuccaro(b: &mut B, ctrl: Q, dst: &[Q], src: &[Q], c0: Q) {
    let w = dst.len();
    assert_eq!(src.len(), w);
    if w == 0 {
        return;
    }
    if w == 1 {
        b.ccx(ctrl, src[0], dst[0]);
        return;
    }
    let u = up_m(b, dst, src, c0, false);
    b.play(&u, false);
    let d = down_m(b, dst, src, c0, Dm::Cond(ctrl), false);
    b.play(&d, false);
}

/// Controlled Cuccaro subtractor `if ctrl { dst <- (dst - src) mod 2^w }`, 1 clean wire `c0`.
pub(crate) fn csub_cuccaro(b: &mut B, ctrl: Q, dst: &[Q], src: &[Q], c0: Q) {
    let w = dst.len();
    assert_eq!(src.len(), w);
    if w == 0 {
        return;
    }
    if w == 1 {
        b.ccx(ctrl, src[0], dst[0]);
        return;
    }
    let u = up_m(b, dst, src, c0, true);
    b.play(&u, false);
    let d = down_m(b, dst, src, c0, Dm::Cond(ctrl), true);
    b.play(&d, false);
}

/// Add a classical u128 constant `val` into `dst` (up to 126 bits), optionally controlled on `ctrl`,
/// using `add_const_u64` in <= 2 chunks + dirty borrows (`1` clean wire `c0`).
pub(crate) fn add_const_u128_dirty(
    b: &mut B,
    dst: &[Q],
    val: u128,
    ctrl: Option<Q>,
    sub: bool,
    c0: Q,
    dirty: &[Q],
) {
    let w = dst.len();
    assert!(w <= 126);
    if w == 0 {
        return;
    }
    let mask = (1u128 << w) - 1;
    let v = val & mask;
    if v == 0 {
        return;
    }
    if w <= 64 {
        add_const_u64(b, dst, v as u64, ctrl, sub, dirty);
        return;
    }
    let v_add = if sub { (mask.wrapping_sub(v).wrapping_add(1)) & mask } else { v };
    let v_lo = (v_add & ((1u128 << 63) - 1)) as u64;
    let v_hi = (v_add >> 63) as u64;
    let mut lo_ext: Vec<Q> = Vec::with_capacity(64);
    lo_ext.extend_from_slice(&dst[..63]);
    lo_ext.push(c0);
    let mut d_lo: Vec<Q> = Vec::with_capacity(dirty.len() + 64);
    d_lo.extend_from_slice(dirty);
    d_lo.extend_from_slice(&dst[63..]);
    if v_lo != 0 {
        add_const_u64(b, &lo_ext, v_lo, ctrl, false, &d_lo);
    }
    let mut d_hi: Vec<Q> = Vec::with_capacity(dirty.len() + 64);
    d_hi.extend_from_slice(dirty);
    d_hi.extend_from_slice(&dst[..63]);
    if v_lo != 0 {
        add_const_u64(b, &dst[63..], 1, Some(c0), false, &d_hi);
    }
    if v_hi != 0 {
        add_const_u64(b, &dst[63..], v_hi, ctrl, false, &d_hi);
    }
    if v_lo != 0 {
        for &q in &dst[..63] {
            b.x(q);
        }
        add_const_u64(b, &lo_ext, v_lo, ctrl, false, &d_lo);
        add_const_u64(b, &dst[..63], v_lo, ctrl, true, &d_lo);
        for &q in &dst[..63] {
            b.x(q);
        }
    }
}

/// Exact clean Gidney `out ^= [reg >= c]` (`0 <= c <= 2^w`, `carries.len() >= w`) in `<= w - 1` CCX!
pub(crate) fn cmp_ge_const_clean(b: &mut B, reg: &[Q], c: u64, out: Q, carries: &[Q]) {
    let w = reg.len();
    assert!(w >= 1 && w <= 63 && carries.len() >= w);
    if c == 0 {
        b.x(out);
        return;
    }
    let lim = 1u64 << w;
    if c >= lim {
        return;
    }
    let a = lim - c;
    let tz = a.trailing_zeros() as usize;
    if tz == w - 1 {
        b.cx(reg[w - 1], out);
        return;
    }
    for j in (tz + 1)..(w - 1) {
        let prev = if j == tz + 1 { reg[tz] } else { carries[j - 1] };
        if (a >> j) & 1 == 0 {
            b.and_c(prev, reg[j], carries[j]);
        } else {
            b.x(prev);
            b.x(reg[j]);
            b.and_c(prev, reg[j], carries[j]);
            b.x(carries[j]);
            b.x(reg[j]);
            b.x(prev);
        }
    }
    {
        let prev = if w - 1 == tz + 1 { reg[tz] } else { carries[w - 2] };
        if (a >> (w - 1)) & 1 == 0 {
            b.ccx(prev, reg[w - 1], out);
        } else {
            b.x(prev);
            b.x(reg[w - 1]);
            b.ccx(prev, reg[w - 1], out);
            b.x(out);
            b.x(reg[w - 1]);
            b.x(prev);
        }
    }
    for j in ((tz + 1)..(w - 1)).rev() {
        let prev = if j == tz + 1 { reg[tz] } else { carries[j - 1] };
        if (a >> j) & 1 == 0 {
            b.and_u(prev, reg[j], carries[j]);
        } else {
            b.x(prev);
            b.x(reg[j]);
            b.x(carries[j]);
            b.and_u(prev, reg[j], carries[j]);
            b.x(reg[j]);
            b.x(prev);
        }
    }
}

/// Exact clean Gidney `out ^= carry_out(reg + ctrl*val + cin)` without modifying `reg` (`w <= 63`, `carries.len() >= w`).
pub(crate) fn carry_const_clean_probe(
    b: &mut B,
    ctrl_opt: Option<Q>,
    reg: &[Q],
    val: u64,
    cin_opt: Option<Q>,
    out: Q,
    c_bit: Q,
    carries: &[Q],
) {
    let w = reg.len();
    assert!(w >= 1 && w <= 63 && carries.len() >= w);
    let mask = (1u64 << w) - 1;
    let v = val & mask;
    if v == 0 && cin_opt.is_none() {
        return;
    }
    let load_c = |b: &mut B| {
        if let Some(c) = ctrl_opt { b.cx(c, c_bit); } else { b.x(c_bit); }
    };
    if w == 1 {
        match (cin_opt, v & 1 != 0) {
            (None, true) => { load_c(b); b.ccx(c_bit, reg[0], out); load_c(b); }
            (Some(ci), false) => { b.ccx(ci, reg[0], out); }
            (Some(ci), true) => {
                load_c(b);
                b.cx(ci, c_bit);
                b.cx(ci, reg[0]);
                b.ccx(c_bit, reg[0], out);
                b.cx(ci, out);
                b.cx(ci, reg[0]);
                b.cx(ci, c_bit);
                load_c(b);
            }
            (None, false) => {}
        }
        return;
    }
    let start = if cin_opt.is_some() { 0 } else { v.trailing_zeros() as usize };
    if start >= w {
        return;
    }
    if start == w - 1 {
        // Only bit w-1 is nonzero and cin is None!
        load_c(b);
        b.ccx(c_bit, reg[w - 1], out);
        load_c(b);
        return;
    }
    // Forward carry chain (reg is restored to original immediately at each bit j!)
    if let Some(ci) = cin_opt {
        if v & 1 != 0 {
            load_c(b);
            b.cx(ci, c_bit);
            b.cx(ci, reg[0]);
            b.and_c(c_bit, reg[0], carries[0]);
            b.cx(ci, carries[0]);
            b.cx(ci, reg[0]);
            b.cx(ci, c_bit);
            load_c(b);
        } else {
            b.and_c(ci, reg[0], carries[0]);
        }
    } else {
        load_c(b);
        b.and_c(c_bit, reg[start], carries[start]);
        load_c(b);
    }
    for j in (start + 1)..(w - 1) {
        let ci = carries[j - 1];
        if (v >> j) & 1 != 0 {
            load_c(b);
            b.cx(ci, c_bit);
            b.cx(ci, reg[j]);
            b.and_c(c_bit, reg[j], carries[j]);
            b.cx(ci, carries[j]);
            b.cx(ci, reg[j]);
            b.cx(ci, c_bit);
            load_c(b);
        } else {
            b.and_c(ci, reg[j], carries[j]);
        }
    }
    {
        let ci = carries[w - 2];
        if (v >> (w - 1)) & 1 != 0 {
            load_c(b);
            b.cx(ci, c_bit);
            b.cx(ci, reg[w - 1]);
            b.ccx(c_bit, reg[w - 1], out);
            b.cx(ci, out);
            b.cx(ci, reg[w - 1]);
            b.cx(ci, c_bit);
            load_c(b);
        } else {
            b.ccx(ci, reg[w - 1], out);
        }
    }
    for j in ((start + 1)..(w - 1)).rev() {
        let ci = carries[j - 1];
        if (v >> j) & 1 != 0 {
            load_c(b);
            b.cx(ci, c_bit);
            b.cx(ci, reg[j]);
            b.cx(ci, carries[j]);
            b.and_u(c_bit, reg[j], carries[j]);
            b.cx(ci, reg[j]);
            b.cx(ci, c_bit);
            load_c(b);
        } else {
            b.and_u(ci, reg[j], carries[j]);
        }
    }
    if let Some(ci) = cin_opt {
        if v & 1 != 0 {
            load_c(b);
            b.cx(ci, c_bit);
            b.cx(ci, reg[0]);
            b.cx(ci, carries[0]);
            b.and_u(c_bit, reg[0], carries[0]);
            b.cx(ci, reg[0]);
            b.cx(ci, c_bit);
            load_c(b);
        } else {
            b.and_u(ci, reg[0], carries[0]);
        }
    } else {
        load_c(b);
        b.and_u(c_bit, reg[start], carries[start]);
        load_c(b);
    }
}

/// Exact clean Gidney `dst <- (dst + ctrl*val + cin) mod 2^w` (optional `ov_opt ^= carry_out`) in `<= w` CCX!
pub(crate) fn cadd_const_clean_core(
    b: &mut B,
    ctrl_opt: Option<Q>,
    dst: &[Q],
    val: u64,
    cin_opt: Option<Q>,
    ov_opt: Option<Q>,
    c_bit: Q,
    carries: &[Q],
) {
    let w = dst.len();
    assert!(w >= 1 && w <= 63 && carries.len() >= w);
    let mask = (1u64 << w) - 1;
    let v = val & mask;
    if v == 0 && cin_opt.is_none() {
        return;
    }
    let load_c = |b: &mut B| {
        if let Some(c) = ctrl_opt { b.cx(c, c_bit); } else { b.x(c_bit); }
    };
    if w == 1 {
        match (cin_opt, v & 1 != 0) {
            (None, true) => {
                load_c(b);
                if let Some(ov) = ov_opt { b.ccx(c_bit, dst[0], ov); }
                b.cx(c_bit, dst[0]);
                load_c(b);
            }
            (Some(ci), false) => {
                if let Some(ov) = ov_opt { b.ccx(ci, dst[0], ov); }
                b.cx(ci, dst[0]);
            }
            (Some(ci), true) => {
                load_c(b);
                b.cx(ci, c_bit);
                b.cx(ci, dst[0]);
                if let Some(ov) = ov_opt {
                    b.ccx(c_bit, dst[0], ov);
                    b.cx(ci, ov);
                }
                b.cx(ci, c_bit);
                b.cx(c_bit, dst[0]);
                load_c(b);
            }
            (None, false) => {}
        }
        return;
    }
    let start = if cin_opt.is_some() { 0 } else { v.trailing_zeros() as usize };
    if start >= w {
        return;
    }
    if start == w - 1 {
        load_c(b);
        if let Some(ov) = ov_opt { b.ccx(c_bit, dst[w - 1], ov); }
        b.cx(c_bit, dst[w - 1]);
        load_c(b);
        return;
    }
    if let Some(ci) = cin_opt {
        if v & 1 != 0 {
            load_c(b);
            b.cx(ci, c_bit);
            b.cx(ci, dst[0]);
            b.and_c(c_bit, dst[0], carries[0]);
            b.cx(ci, carries[0]);
            b.cx(ci, c_bit);
            load_c(b);
        } else {
            b.and_c(ci, dst[0], carries[0]);
        }
    } else {
        load_c(b);
        b.and_c(c_bit, dst[start], carries[start]);
        load_c(b);
    }
    for j in (start + 1)..(w - 1) {
        let ci = carries[j - 1];
        if (v >> j) & 1 != 0 {
            load_c(b);
            b.cx(ci, c_bit);
            b.cx(ci, dst[j]);
            b.and_c(c_bit, dst[j], carries[j]);
            b.cx(ci, carries[j]);
            b.cx(ci, c_bit);
            load_c(b);
        } else {
            b.and_c(ci, dst[j], carries[j]);
        }
    }
    {
        let ci = carries[w - 2];
        if let Some(ov) = ov_opt {
            if (v >> (w - 1)) & 1 != 0 {
                load_c(b);
                b.cx(ci, c_bit);
                b.cx(ci, dst[w - 1]);
                b.ccx(c_bit, dst[w - 1], ov);
                b.cx(ci, ov);
                b.cx(ci, c_bit);
                b.cx(c_bit, dst[w - 1]);
                load_c(b);
            } else {
                b.ccx(ci, dst[w - 1], ov);
                b.cx(ci, dst[w - 1]);
            }
        } else {
            b.cx(ci, dst[w - 1]);
            if (v >> (w - 1)) & 1 != 0 {
                if let Some(c) = ctrl_opt { b.cx(c, dst[w - 1]); } else { b.x(dst[w - 1]); }
            }
        }
    }
    for j in ((start + 1)..(w - 1)).rev() {
        let ci = carries[j - 1];
        if (v >> j) & 1 != 0 {
            load_c(b);
            b.cx(ci, c_bit);
            b.cx(ci, carries[j]);
            b.and_u(c_bit, dst[j], carries[j]);
            b.cx(ci, c_bit);
            b.cx(c_bit, dst[j]);
            load_c(b);
        } else {
            b.and_u(ci, dst[j], carries[j]);
            b.cx(ci, dst[j]);
        }
    }
    if let Some(ci) = cin_opt {
        if v & 1 != 0 {
            load_c(b);
            b.cx(ci, c_bit);
            b.cx(ci, carries[0]);
            b.and_u(c_bit, dst[0], carries[0]);
            b.cx(ci, c_bit);
            b.cx(c_bit, dst[0]);
            load_c(b);
        } else {
            b.and_u(ci, dst[0], carries[0]);
            b.cx(ci, dst[0]);
        }
    } else {
        load_c(b);
        b.and_u(c_bit, dst[start], carries[start]);
        b.cx(c_bit, dst[start]);
        load_c(b);
    }
}

/// Chunked clean Gidney `dst <- (dst +/- ctrl*val) mod 2^w` for ANY `w <= 120` using `work.len() >= 16`!
pub(crate) fn cadd_const_u128_clean(
    b: &mut B,
    ctrl_opt: Option<Q>,
    dst: &[Q],
    val: u128,
    sub: bool,
    work: &[Q],
) {
    let w = dst.len();
    assert!(w <= 120 && work.len() >= 12);
    if w == 0 {
        return;
    }
    let mask = (1u128 << w) - 1;
    let v0 = val & mask;
    if v0 == 0 {
        return;
    }
    let v = if sub { (mask.wrapping_sub(v0).wrapping_add(1)) & mask } else { v0 };
    let c_bit = work[0];
    // Reserve up to 5 inter-chunk carry bits if needed
    let avail = work.len() - 1;
    if w <= avail.min(62) {
        cadd_const_clean_core(b, ctrl_opt, dst, v as u64, None, None, c_bit, &work[1..]);
        return;
    }
    // Chunk size ch <= 60; reserve n_chunks - 1 carry bits from end of work!
    let mut ch = (avail - 1).min(60);
    while ch >= 4 && (w + ch - 1) / ch - 1 + ch > avail {
        ch -= 1;
    }
    assert!(
        ch >= 4 && (w + ch - 1) / ch - 1 + ch <= avail,
        "cadd_const_u128_clean: work.len()={} too small for w={}",
        work.len(),
        w
    );
    let n_ch = (w + ch - 1) / ch;
    let carries = &work[1..1 + ch];
    let mids = &work[1 + ch..1 + ch + (n_ch - 1)];
    for ci in 0..n_ch {
        let lo = ci * ch;
        let hi = (lo + ch).min(w);
        let seg = &dst[lo..hi];
        let v_seg = ((v >> lo) & ((1u128 << seg.len()) - 1)) as u64;
        let cin = if ci == 0 { None } else { Some(mids[ci - 1]) };
        let ov = if ci + 1 == n_ch { None } else { Some(mids[ci]) };
        cadd_const_clean_core(b, ctrl_opt, seg, v_seg, cin, ov, c_bit, carries);
    }
    // Uncompute mids[ci] in reverse: mids[ci] == 1 iff seg_new < ctrl*v_seg + cin <=> (~seg_new) + ctrl*v_seg + cin >= 2^len!
    for ci in (0..n_ch - 1).rev() {
        let lo = ci * ch;
        let hi = lo + ch;
        let seg = &dst[lo..hi];
        let v_seg = ((v >> lo) & ((1u128 << ch) - 1)) as u64;
        let cin = if ci == 0 { None } else { Some(mids[ci - 1]) };
        for &q in seg { b.x(q); }
        carry_const_clean_probe(b, ctrl_opt, seg, v_seg, cin, mids[ci], c_bit, carries);
        for &q in seg { b.x(q); }
    }
}

/// Exact `out ^= (reg == 0)` using dirty borrowing (`0` clean scratch!).
pub(crate) fn zero_test_dirty(b: &mut B, reg: &[Q], out: Q, dirty: &[Q]) {
    for &q in reg {
        b.x(q);
    }
    mcx_dirty(b, reg, out, dirty);
    for &q in reg {
        b.x(q);
    }
}

/// Exact `out ^= [reg >= c]` (unsigned, `0 <= c <= 2^w`, `w <= 63`) using `dirty`.
pub(crate) fn cmp_ge_const_u64(b: &mut B, reg: &[Q], c: u64, out: Q, dirty: &[Q]) {
    let w = reg.len();
    assert!(w >= 1 && w <= 63);
    if c == 0 {
        b.x(out);
        return;
    }
    let lim = 1u64 << w;
    if c >= lim {
        return;
    }
    let add_v = lim - c;
    let mut ext: Vec<Q> = Vec::with_capacity(w + 1);
    ext.extend_from_slice(reg);
    ext.push(out);
    add_const_u64(b, &ext, add_v, None, false, dirty);
    add_const_u64(b, reg, add_v, None, true, dirty);
}

/// Exact in-place odd-unit multiply `z <- (z * u) mod 2^m` for ODD `u` (`u[0] == 1`).
pub(crate) fn mul_odd_inplace_mod2m(b: &mut B, z: &[Q], u: &[Q], c0: Q) {
    let m = z.len();
    let u_len = u.len();
    for i in (0..m.saturating_sub(1)).rev() {
        let len = (m - 1 - i).min(u_len.saturating_sub(1));
        if len > 0 {
            cadd_cuccaro(b, z[i], &z[i + 1..i + 1 + len], &u[1..1 + len], c0);
        }
    }
}

/// Exact in-place odd-unit divide `z <- (z * u^{-1}) mod 2^m` (exact reverse of `mul_odd_inplace_mod2m`).
pub(crate) fn div_odd_inplace_mod2m(b: &mut B, z: &[Q], u: &[Q], c0: Q) {
    let m = z.len();
    let u_len = u.len();
    for i in 0..m.saturating_sub(1) {
        let len = (m - 1 - i).min(u_len.saturating_sub(1));
        if len > 0 {
            csub_cuccaro(b, z[i], &z[i + 1..i + 1 + len], &u[1..1 + len], c0);
        }
    }
}

// =========================================================================
// 2. EXACT 10-BIT PRIME MODULAR ARITHMETIC (CLEAN GIDNEY, 16 SCRATCH WIRES!)
//    Layout of `scr` (len >= 16):
//      scr[0] = ov / new_lsb, scr[1] = ge, scr[2] = c_bit, scr[3] = tmp, scr[4] = ctl,
//      scr[5..16] = carries (11 clean carries for 10-bit & 11-bit Gidney ops!)
// =========================================================================

/// Exact clean Gidney `out ^= [a < rhs]` (`a.len() == rhs.len() == w`, `carries.len() >= w - 1`) in `w` CCX!
/// Since `a < rhs <=> (~a) + rhs >= 2^w`, compute carry-out of `(~a) + rhs` without modifying `a` or `rhs`!
pub(crate) fn cmp_lt_clean(b: &mut B, a: &[Q], rhs: &[Q], out: Q, carries: &[Q]) {
    let w = a.len();
    assert_eq!(rhs.len(), w);
    if w == 0 {
        return;
    }
    for &q in a { b.x(q); }
    if w == 1 {
        b.ccx(a[0], rhs[0], out);
        b.x(a[0]);
        return;
    }
    assert!(carries.len() >= w - 1);
    b.and_c(a[0], rhs[0], carries[0]);
    for j in 1..w - 1 {
        let ci = carries[j - 1];
        b.cx(ci, a[j]);
        b.cx(ci, rhs[j]);
        b.and_c(a[j], rhs[j], carries[j]);
        b.cx(ci, carries[j]);
        b.cx(ci, rhs[j]);
        b.cx(ci, a[j]);
    }
    {
        let ci = carries[w - 2];
        b.cx(ci, a[w - 1]);
        b.cx(ci, rhs[w - 1]);
        b.ccx(a[w - 1], rhs[w - 1], out);
        b.cx(ci, out);
        b.cx(ci, rhs[w - 1]);
        b.cx(ci, a[w - 1]);
    }
    for j in (1..w - 1).rev() {
        let ci = carries[j - 1];
        b.cx(ci, a[j]);
        b.cx(ci, rhs[j]);
        b.cx(ci, carries[j]);
        b.and_u(a[j], rhs[j], carries[j]);
        b.cx(ci, rhs[j]);
        b.cx(ci, a[j]);
    }
    b.and_u(a[0], rhs[0], carries[0]);
    for &q in a { b.x(q); }
}

/// `dst <- (dst + a) mod l` (`0 <= a, dst < l < 1024`, `scr.len() >= 16`) — ~39 CCX total!
pub(crate) fn add_mod_l10(b: &mut B, a: &[Q], dst: &[Q], l: u64, scr: &[Q]) {
    assert_eq!(a.len(), 10);
    assert_eq!(dst.len(), 10);
    assert!(l < 1024 && (l & 1) == 1 && scr.len() >= 16);
    let (ov, ge, c_bit, carries) = (scr[0], scr[1], scr[2], &scr[5..16]);
    let c = 1024 - l;
    add_clean_ov(b, a, dst, ov, carries);
    b.cx(ov, ge);
    cmp_ge_const_clean(b, dst, l, ge, carries);
    let mut ext: Vec<Q> = Vec::with_capacity(11);
    ext.extend_from_slice(dst);
    ext.push(ov);
    cadd_const_clean_core(b, Some(ge), &ext, c, None, None, c_bit, carries);
    b.cx(ge, ov);
    // Uncompute ge: ge == 1 iff dst_new < a!
    cmp_lt_clean(b, dst, a, ge, carries);
}

/// `dst <- (dst - a) mod l` (exact reverse of `add_mod_l10`).
pub(crate) fn sub_mod_l10(b: &mut B, a: &[Q], dst: &[Q], l: u64, scr: &[Q]) {
    b.begin();
    add_mod_l10(b, a, dst, l, scr);
    let rec = b.end();
    b.play(&rec, true);
}

/// Exact clean Gidney `out ^= (ctrl & [a < rhs])` in `w + 1` CCX (`carries.len() >= w - 1`)!
pub(crate) fn cmp_lt_clean_ctrl(b: &mut B, ctrl: Q, a: &[Q], rhs: &[Q], out: Q, tmp: Q, carries: &[Q]) {
    let w = a.len();
    assert_eq!(rhs.len(), w);
    if w == 0 { return; }
    for &q in a { b.x(q); }
    if w == 1 {
        b.and_c(a[0], rhs[0], tmp);
        b.ccx(ctrl, tmp, out);
        b.and_u(a[0], rhs[0], tmp);
        b.x(a[0]);
        return;
    }
    assert!(carries.len() >= w - 1);
    b.and_c(a[0], rhs[0], carries[0]);
    for j in 1..w - 1 {
        let ci = carries[j - 1];
        b.cx(ci, a[j]);
        b.cx(ci, rhs[j]);
        b.and_c(a[j], rhs[j], carries[j]);
        b.cx(ci, carries[j]);
        b.cx(ci, rhs[j]);
        b.cx(ci, a[j]);
    }
    {
        let ci = carries[w - 2];
        b.cx(ci, a[w - 1]);
        b.cx(ci, rhs[w - 1]);
        b.and_c(a[w - 1], rhs[w - 1], tmp);
        b.cx(ci, tmp);
        b.ccx(ctrl, tmp, out);
        b.cx(ci, tmp);
        b.and_u(a[w - 1], rhs[w - 1], tmp);
        b.cx(ci, rhs[w - 1]);
        b.cx(ci, a[w - 1]);
    }
    for j in (1..w - 1).rev() {
        let ci = carries[j - 1];
        b.cx(ci, a[j]);
        b.cx(ci, rhs[j]);
        b.cx(ci, carries[j]);
        b.and_u(a[j], rhs[j], carries[j]);
        b.cx(ci, rhs[j]);
        b.cx(ci, a[j]);
    }
    b.and_u(a[0], rhs[0], carries[0]);
    for &q in a { b.x(q); }
}

/// Clean Gidney controlled adder `if ctrl { (dst, ov) <- dst + a }` in `2*w + 1` CCX (`carries.len() >= w`)!
pub(crate) fn cadd_clean_ov(b: &mut B, ctrl: Q, a: &[Q], dst: &[Q], ov: Q, carries: &[Q]) {
    let w = dst.len();
    assert_eq!(a.len(), w);
    assert!(w >= 1 && carries.len() >= w);
    if w == 1 {
        b.and_c(a[0], dst[0], carries[0]);
        b.ccx(ctrl, carries[0], ov);
        b.and_u(a[0], dst[0], carries[0]);
        b.ccx(ctrl, a[0], dst[0]);
        return;
    }
    b.and_c(a[0], dst[0], carries[0]);
    for j in 1..w {
        let ci = carries[j - 1];
        b.cx(ci, a[j]);
        b.cx(ci, dst[j]);
        b.and_c(a[j], dst[j], carries[j]);
        b.cx(ci, carries[j]);
    }
    b.ccx(ctrl, carries[w - 1], ov);
    for j in (1..w).rev() {
        let ci = carries[j - 1];
        b.cx(ci, carries[j]);
        b.and_u(a[j], dst[j], carries[j]);
        b.cx(ci, dst[j]);
        b.cx(ci, a[j]);
        b.cx(a[j], ci);
        b.ccx(ctrl, ci, dst[j]);
        b.cx(a[j], ci);
    }
    b.and_u(a[0], dst[0], carries[0]);
    b.ccx(ctrl, a[0], dst[0]);
}

/// Controlled `if ctrl { dst <- (dst + a) mod l }` (`scr.len() >= 16`) — pure clean Gidney (`55` CCX vs `86`)!
pub(crate) fn cadd_mod_l10(b: &mut B, ctrl: Q, a: &[Q], dst: &[Q], l: u64, scr: &[Q]) {
    assert_eq!(a.len(), 10);
    assert_eq!(dst.len(), 10);
    assert!(scr.len() >= 16);
    let (ov, ge, c_bit, tmp, carries) = (scr[0], scr[1], scr[2], scr[3], &scr[5..16]);
    let c = 1024 - l;
    let mut ext: Vec<Q> = Vec::with_capacity(11);
    ext.extend_from_slice(dst);
    ext.push(ov);
    cadd_clean_ov(b, ctrl, a, dst, ov, carries);
    b.cx(ov, ge);
    cmp_ge_const_clean(b, dst, l, ge, carries);
    cadd_const_clean_core(b, Some(ge), &ext, c, None, None, c_bit, carries);
    b.cx(ge, ov);
    cmp_lt_clean_ctrl(b, ctrl, dst, a, ge, tmp, carries);
}

/// Controlled `if ctrl { dst <- (dst - a) mod l }`.
pub(crate) fn csub_mod_l10(b: &mut B, ctrl: Q, a: &[Q], dst: &[Q], l: u64, scr: &[Q]) {
    b.begin();
    cadd_mod_l10(b, ctrl, a, dst, l, scr);
    let rec = b.end();
    b.play(&rec, true);
}

/// `dst <- (dst +/- (cl_bits * a)) mod l` using recordable `PushCond`/`PopCond`!
/// Uses `add_mod_l10` (39 CCX * 50% executed = 19.5 CCX/bit -> 4.4x faster than cadd_mod_l10!).
pub(crate) fn add_mul_cl_bits_mod_l10(
    b: &mut B,
    cl_bits: &[BitId; 10],
    a: &[Q],
    dst: &[Q],
    sub: bool,
    sg_opt: Option<Q>,
    l: u64,
    scr: &[Q],
) {
    if let Some(sg) = sg_opt {
        neg_mod_l10(b, Some(sg), a, l, scr);
    }
    b.begin();
    double_mod_l10(b, a, l, scr);
    let dbl = b.end();
    for i in 0..10 {
        b.push_cond_g(cl_bits[i]);
        if sub {
            sub_mod_l10(b, a, dst, l, scr);
        } else {
            add_mod_l10(b, a, dst, l, scr);
        }
        b.pop_cond_g(cl_bits[i]);
        if i < 9 {
            b.play(&dbl, false);
        }
    }
    for _ in 0..9 {
        b.play(&dbl, true);
    }
    if let Some(sg) = sg_opt {
        neg_mod_l10(b, Some(sg), a, l, scr);
    }
}

/// Add or subtract classical `10`-bit `cl_bits` into `dst` mod `l` with ZERO extra 10-bit temp!
/// Uses `PushCond`/`PopCond` on `add_const_mod_l10` (~125 executed CCX, 0 extra wires!).
pub(crate) fn add_cl_bits_notmp_mod_l10(
    b: &mut B,
    cl_bits: &[BitId; 10],
    dst: &[Q],
    sub: bool,
    l: u64,
    scr: &[Q],
) {
    for k in 0..10 {
        let step = (1u64 << k) % l;
        let v = if sub { (l - step) % l } else { step };
        if v != 0 {
            b.push_cond_g(cl_bits[k]);
            add_const_mod_l10(b, dst, v, l, scr);
            b.pop_cond_g(cl_bits[k]);
        }
    }
}

/// Add or subtract classical `10`-bit `cl_bits` (with optional quantum sign `sg_opt`) directly into `dst` mod `l`!
/// Uses `tmp10` (`0^{10} -> 0^{10}`, `0` CCX load via `x_if`!).
pub(crate) fn add_cl_bits_mod_l10(
    b: &mut B,
    cl_bits: &[BitId; 10],
    dst: &[Q],
    tmp10: &[Q],
    sub: bool,
    sg_opt: Option<Q>,
    l: u64,
    scr: &[Q],
) {
    for k in 0..10 { b.x_if(tmp10[k], cl_bits[k]); }
    if let Some(sg) = sg_opt { neg_mod_l10(b, Some(sg), tmp10, l, scr); }
    if sub { sub_mod_l10(b, tmp10, dst, l, scr); } else { add_mod_l10(b, tmp10, dst, l, scr); }
    if let Some(sg) = sg_opt { neg_mod_l10(b, Some(sg), tmp10, l, scr); }
    for k in 0..10 { b.x_if(tmp10[k], cl_bits[k]); }
}

/// Exact clean Gidney `out ^= (reg == 0)` using `carries` (`reg.len() >= 2`, `carries.len() >= reg.len() - 2`).
pub(crate) fn zero_test_clean(b: &mut B, reg: &[Q], out: Q, carries: &[Q]) {
    let m = reg.len();
    assert!(m >= 1);
    for &q in reg { b.x(q); }
    if m == 1 {
        b.cx(reg[0], out);
    } else if m == 2 {
        b.ccx(reg[0], reg[1], out);
    } else {
        assert!(carries.len() >= m - 2);
        b.and_c(reg[0], reg[1], carries[0]);
        for i in 1..(m - 2) {
            b.and_c(carries[i - 1], reg[i + 1], carries[i]);
        }
        b.ccx(carries[m - 3], reg[m - 1], out);
        for i in (1..(m - 2)).rev() {
            b.and_u(carries[i - 1], reg[i + 1], carries[i]);
        }
        b.and_u(reg[0], reg[1], carries[0]);
    }
    for &q in reg { b.x(q); }
}

/// `dst <- (-dst) mod l`, optionally controlled on `ctrl_opt` (`scr.len() >= 16`) — ~30 CCX!
pub(crate) fn neg_mod_l10(b: &mut B, ctrl_opt: Option<Q>, dst: &[Q], l: u64, scr: &[Q]) {
    assert_eq!(dst.len(), 10);
    assert!(scr.len() >= 16);
    let (nz, tmp, c_bit, carries) = (scr[0], scr[1], scr[2], &scr[5..16]);
    match ctrl_opt {
        None => {
            b.x(nz);
            zero_test_clean(b, dst, nz, carries);
        }
        Some(ctrl) => {
            b.x(tmp);
            zero_test_clean(b, dst, tmp, carries);
            b.ccx(ctrl, tmp, nz);
            zero_test_clean(b, dst, tmp, carries);
            b.x(tmp);
        }
    }
    for &q in dst {
        b.cx(nz, q);
    }
    cadd_const_clean_core(b, Some(nz), dst, (l + 1) & 1023, None, None, c_bit, carries);
    match ctrl_opt {
        None => {
            zero_test_clean(b, dst, nz, carries);
            b.x(nz);
        }
        Some(ctrl) => {
            b.x(tmp);
            zero_test_clean(b, dst, tmp, carries);
            b.ccx(ctrl, tmp, nz);
            zero_test_clean(b, dst, tmp, carries);
            b.x(tmp);
        }
    }
}

/// `dst <- (dst + k) mod l` for classical `0 <= k < l` (`scr.len() >= 16`) — ~30 CCX!
pub(crate) fn add_const_mod_l10(b: &mut B, dst: &[Q], k: u64, l: u64, scr: &[Q]) {
    let k = k % l;
    if k == 0 {
        return;
    }
    let (ge, c_bit, carries) = (scr[1], scr[2], &scr[5..16]);
    cmp_ge_const_clean(b, dst, l - k, ge, carries);
    cadd_const_clean_core(b, None, dst, k, None, None, c_bit, carries);
    cadd_const_clean_core(b, Some(ge), dst, 1024 - l, None, None, c_bit, carries);
    b.x(ge);
    cmp_ge_const_clean(b, dst, k, ge, carries);
}

/// Fused bit-shift-add `dst <- (2 * dst + bit) mod l` (`l` odd < 1024, `scr.len() >= 16`)!
/// Uses clean Gidney compare (~9 CCX) + add (~9 CCX) + 0-CCX odd-l `ge` uncompute = ~18 CCX/bit!
pub(crate) fn shift_add_bit_mod_l10(b: &mut B, dst: &[Q], bit_opt: Option<Q>, l: u64, scr: &[Q]) {
    assert_eq!(dst.len(), 10);
    assert!(l < 1024 && (l & 1) == 1 && scr.len() >= 16);
    let (new_lsb, ge, c_bit, carries) = (scr[0], scr[1], scr[2], &scr[5..16]);
    let c = 1024 - l;
    if let Some(bit) = bit_opt {
        b.cx(bit, new_lsb);
    }
    let mut ext11: Vec<Q> = Vec::with_capacity(11);
    ext11.push(new_lsb);
    ext11.extend_from_slice(dst);
    cmp_ge_const_clean(b, &ext11, l, ge, carries);
    cadd_const_clean_core(b, Some(ge), &ext11, c, None, None, c_bit, carries);
    b.cx(ge, ext11[10]);
    b.cx(new_lsb, ge);
    if let Some(bit) = bit_opt {
        b.cx(bit, ge);
    }
    for &q in dst {
        b.swap(new_lsb, q);
    }
}

/// `dst <- (2 * dst) mod l` (`~18` CCX).
pub(crate) fn double_mod_l10(b: &mut B, dst: &[Q], l: u64, scr: &[Q]) {
    shift_add_bit_mod_l10(b, dst, None, l, scr);
}

/// Assuming `dst == 0^{10}`: computes `dst <- (a * rhs) mod l`. Supports `a == rhs` (squaring)!
/// `scr` needs `>= 16` clean wires.
pub(crate) fn mul_mod_l10_into_zero(b: &mut B, a: &[Q], rhs: &[Q], dst: &[Q], l: u64, scr: &[Q]) {
    assert_eq!(a.len(), 10);
    assert_eq!(rhs.len(), 10);
    assert_eq!(dst.len(), 10);
    assert!(scr.len() >= 16);
    let ctl = scr[4];
    let same = a[0] == rhs[0];
    for i in (0..10).rev() {
        if i < 9 {
            double_mod_l10(b, dst, l, scr);
        }
        if !same {
            cadd_mod_l10(b, a[i], rhs, dst, l, scr);
        } else {
            b.cx(a[i], ctl);
            cadd_mod_l10(b, ctl, rhs, dst, l, scr);
            b.cx(a[i], ctl);
        }
    }
}

/// Assuming `dst == 0^{10}`: computes `dst <- (k * a) mod l` for classical `0 <= k < l`.
pub(crate) fn mul_const_mod_l10_into_zero(b: &mut B, a: &[Q], k: u64, dst: &[Q], l: u64, scr: &[Q]) {
    let k = k % l;
    if k == 0 {
        return;
    }
    let top = 63 - k.leading_zeros() as usize;
    for i in (0..=top).rev() {
        if i < top {
            double_mod_l10(b, dst, l, scr);
        }
        if (k >> i) & 1 != 0 {
            add_mod_l10(b, a, dst, l, scr);
        }
    }
}

/// Compute `out <- (reg << shift) mod l` (`out` starts `0^{10}`) for quantum `reg` (~18 CCX/bit!).
pub(crate) fn reg_shifted_mod_l10_q(b: &mut B, reg: &[Q], shift: usize, out: &[Q], l: u64, scr: &[Q]) {
    assert_eq!(out.len(), 10);
    assert!(scr.len() >= 16);
    let n = reg.len();
    let skip = if l > 512 { 9 } else { 8 }.min(n);
    for k in 0..skip {
        b.cx(reg[n - skip + k], out[k]);
    }
    for j in (0..n - skip).rev() {
        shift_add_bit_mod_l10(b, out, Some(reg[j]), l, scr);
    }
    for _ in 0..shift {
        double_mod_l10(b, out, l, scr);
    }
}

/// Compute `out <- reg_bits mod l` (`out` starts `0^{10}`) for classical `BitId` register (~18 CCX/bit!).
pub(crate) fn reg_mod_l10_cl(b: &mut B, reg_bits: &[BitId], out: &[Q], l: u64, scr: &[Q]) {
    assert_eq!(out.len(), 10);
    assert!(scr.len() >= 16);
    let bit_q = scr[3];
    let n = reg_bits.len();
    let skip = if l > 512 { 9 } else { 8 }.min(n);
    for k in 0..skip {
        b.x_if(out[k], reg_bits[n - skip + k]);
    }
    for j in (0..n - skip).rev() {
        b.x_if(bit_q, reg_bits[j]);
        shift_add_bit_mod_l10(b, out, Some(bit_q), l, scr);
        b.x_if(bit_q, reg_bits[j]);
    }
}

// =========================================================================
// 2b. ZERO-TOFFOLI, ZERO-QUBIT CLASSICAL BitId RNS-10 CACHE FOR (ox, oy)
// =========================================================================

struct ClScr10 {
    ext: [BitId; 11],
    carry: BitId,
    tmp: BitId,
    ge: BitId,
    ov: BitId,
}

impl ClScr10 {
    fn alloc(b: &mut B) -> Self {
        let v = b.fresh_bits(15);
        let mut ext = [NO_BIT; 11];
        ext.copy_from_slice(&v[0..11]);
        Self { ext, carry: v[11], tmp: v[12], ge: v[13], ov: v[14] }
    }
}

fn cl_clear(b: &mut B, reg: &[BitId]) {
    for &bit in reg { b.bit_store0(bit, NO_BIT); }
}

fn cl_copy(b: &mut B, src: &[BitId], dst: &[BitId]) {
    assert_eq!(src.len(), dst.len());
    for (&s, &d) in src.iter().zip(dst) {
        b.bit_store0(d, NO_BIT);
        b.bit_store1(d, s);
    }
}

fn cl_ge_const(b: &mut B, reg: &[BitId], c: u64, out: BitId, carry: BitId, tmp: BitId) {
    let w = reg.len();
    assert!(w >= 1 && w <= 63);
    let lim = 1u64 << w;
    if c == 0 {
        b.bit_store1(out, NO_BIT);
        return;
    }
    if c >= lim {
        b.bit_store0(out, NO_BIT);
        return;
    }
    let a = lim - c;
    b.bit_store0(carry, NO_BIT);
    for j in 0..w {
        b.bit_store0(tmp, NO_BIT);
        if (a >> j) & 1 != 0 {
            b.bit_store1(tmp, reg[j]);
            b.bit_store1(tmp, carry);
        } else {
            b.push_cond(reg[j]);
            b.bit_store1(tmp, carry);
            b.pop_cond();
        }
        b.bit_store0(carry, NO_BIT);
        b.bit_store1(carry, tmp);
    }
    b.bit_store0(out, NO_BIT);
    b.bit_store1(out, carry);
}

fn cl_add_const(b: &mut B, dst: &[BitId], val: u64, carry: BitId, tmp: BitId) {
    b.bit_store0(carry, NO_BIT);
    for j in 0..dst.len() {
        b.bit_store0(tmp, NO_BIT);
        if (val >> j) & 1 != 0 {
            b.bit_store1(tmp, dst[j]);
            b.bit_store1(tmp, carry);
            b.bit_invert(dst[j], NO_BIT);
            b.bit_invert(dst[j], carry);
        } else {
            b.push_cond(dst[j]);
            b.bit_store1(tmp, carry);
            b.pop_cond();
            b.bit_invert(dst[j], carry);
        }
        b.bit_store0(carry, NO_BIT);
        b.bit_store1(carry, tmp);
    }
}

fn cl_add_bits10(b: &mut B, a: &[BitId; 10], dst: &[BitId; 10], ov: BitId, carry: BitId, tmp: BitId) {
    b.bit_store0(carry, NO_BIT);
    for j in 0..10 {
        b.bit_store0(tmp, NO_BIT);
        b.push_cond(a[j]);
        b.bit_store1(tmp, dst[j]);
        b.bit_store1(tmp, carry);
        b.pop_cond();
        b.push_cond(dst[j]);
        b.bit_store1(tmp, carry);
        b.pop_cond();
        b.bit_invert(dst[j], a[j]);
        b.bit_invert(dst[j], carry);
        b.bit_store0(carry, NO_BIT);
        b.bit_store1(carry, tmp);
    }
    b.bit_store0(ov, NO_BIT);
    b.bit_store1(ov, carry);
}

fn cl_add_mod_l10(b: &mut B, a: &[BitId; 10], dst: &[BitId; 10], l: u64, s: &ClScr10) {
    cl_add_bits10(b, a, dst, s.ov, s.carry, s.tmp);
    cl_ge_const(b, dst, l, s.ge, s.carry, s.tmp);
    b.bit_store1(s.ge, s.ov);
    b.push_cond(s.ge);
    cl_add_const(b, dst, 1024 - l, s.carry, s.tmp);
    b.pop_cond();
}

fn cl_shift_add_bit_mod_l10(b: &mut B, dst: &[BitId; 10], bit_opt: Option<BitId>, l: u64, s: &ClScr10) {
    b.bit_store0(s.ext[0], NO_BIT);
    if let Some(bit) = bit_opt {
        b.bit_store1(s.ext[0], bit);
    }
    for k in 0..10 {
        b.bit_store0(s.ext[k + 1], NO_BIT);
        b.bit_store1(s.ext[k + 1], dst[k]);
    }
    cl_ge_const(b, &s.ext, l, s.ge, s.carry, s.tmp);
    b.push_cond(s.ge);
    cl_add_const(b, &s.ext, 1024 - l, s.carry, s.tmp);
    b.pop_cond();
    for k in 0..10 {
        b.bit_store0(dst[k], NO_BIT);
        b.bit_store1(dst[k], s.ext[k]);
    }
}

fn cl_reg_mod_l10(b: &mut B, bits: &[BitId], dst: &[BitId; 10], l: u64, s: &ClScr10) {
    cl_clear(b, dst);
    let n = bits.len();
    let skip = if l > 512 { 9 } else { 8 }.min(n);
    for k in 0..skip {
        b.bit_store1(dst[k], bits[n - skip + k]);
    }
    for j in (0..n - skip).rev() {
        cl_shift_add_bit_mod_l10(b, dst, Some(bits[j]), l, s);
    }
}

fn cl_mul_mod_l10(b: &mut B, a: &[BitId; 10], rhs: &[BitId; 10], dst: &[BitId; 10], l: u64, s: &ClScr10) {
    cl_clear(b, dst);
    for i in (0..10).rev() {
        if i < 9 {
            cl_shift_add_bit_mod_l10(b, dst, None, l, s);
        }
        b.push_cond(a[i]);
        cl_add_mod_l10(b, rhs, dst, l, s);
        b.pop_cond();
    }
}

/// Precomputed classical `BitId` residues of `(ox, oy)` and derived multiples mod `PRIMES_10B[0..n_primes]`.
/// Emits ZERO Toffolis, ZERO Cliffords, ZERO Qubits! Computed ONCE at circuit start!
pub(crate) struct Rns10ClCache {
    pub ox: Vec<[BitId; 10]>,
    pub oy: Vec<[BitId; 10]>,
    pub c2oy: Vec<[BitId; 10]>,
    pub c4oy: Vec<[BitId; 10]>,
    pub c3ox: Vec<[BitId; 10]>,
    pub c6ox: Vec<[BitId; 10]>,
    pub c3ox2: Vec<[BitId; 10]>,
    pub c6ox2: Vec<[BitId; 10]>,
    pub ox3: Vec<[BitId; 10]>,
    pub ox3_sub_oy2: Vec<[BitId; 10]>,
}

impl Rns10ClCache {
    pub(crate) fn build(b: &mut B, ox_bits: &[BitId], oy_bits: &[BitId], n_primes: usize) -> Self {
        assert!(n_primes <= PRIMES_10B.len());
        let s = ClScr10::alloc(b);
        let alloc10 = |b: &mut B| -> [BitId; 10] {
            let v = b.fresh_bits(10);
            let mut arr = [NO_BIT; 10];
            arr.copy_from_slice(&v);
            arr
        };
        let ox2_tmp = alloc10(b);
        let oy2_tmp = alloc10(b);
        let mut ox = Vec::with_capacity(n_primes);
        let mut oy = Vec::with_capacity(n_primes);
        let mut c2oy = Vec::with_capacity(n_primes);
        let mut c4oy = Vec::with_capacity(n_primes);
        let mut c3ox = Vec::with_capacity(n_primes);
        let mut c6ox = Vec::with_capacity(n_primes);
        let mut c3ox2 = Vec::with_capacity(n_primes);
        let mut c6ox2 = Vec::with_capacity(n_primes);
        let mut ox3 = Vec::with_capacity(n_primes);
        let mut ox3_sub_oy2 = Vec::with_capacity(n_primes);

        for idx in 0..n_primes {
            let l = PRIMES_10B[idx];
            let ox_i = alloc10(b);
            let oy_i = alloc10(b);
            let c2oy_i = alloc10(b);
            let c4oy_i = alloc10(b);
            let c3ox_i = alloc10(b);
            let c6ox_i = alloc10(b);
            let c3ox2_i = alloc10(b);
            let c6ox2_i = alloc10(b);
            let ox3_i = alloc10(b);
            let diff_i = alloc10(b);

            cl_reg_mod_l10(b, ox_bits, &ox_i, l, &s);
            cl_reg_mod_l10(b, oy_bits, &oy_i, l, &s);

            cl_copy(b, &oy_i, &c2oy_i);
            cl_shift_add_bit_mod_l10(b, &c2oy_i, None, l, &s); // 2*oy
            cl_copy(b, &c2oy_i, &c4oy_i);
            cl_shift_add_bit_mod_l10(b, &c4oy_i, None, l, &s); // 4*oy

            cl_copy(b, &ox_i, &c3ox_i);
            cl_shift_add_bit_mod_l10(b, &c3ox_i, None, l, &s); // 2*ox
            cl_add_mod_l10(b, &ox_i, &c3ox_i, l, &s);          // 3*ox
            cl_copy(b, &c3ox_i, &c6ox_i);
            cl_shift_add_bit_mod_l10(b, &c6ox_i, None, l, &s); // 6*ox

            cl_mul_mod_l10(b, &ox_i, &ox_i, &ox2_tmp, l, &s);  // ox^2
            cl_copy(b, &ox2_tmp, &c3ox2_i);
            cl_shift_add_bit_mod_l10(b, &c3ox2_i, None, l, &s); // 2*ox^2
            cl_add_mod_l10(b, &ox2_tmp, &c3ox2_i, l, &s);       // 3*ox^2
            cl_copy(b, &c3ox2_i, &c6ox2_i);
            cl_shift_add_bit_mod_l10(b, &c6ox2_i, None, l, &s); // 6*ox^2

            cl_mul_mod_l10(b, &ox2_tmp, &ox_i, &ox3_i, l, &s);  // ox^3
            cl_mul_mod_l10(b, &oy_i, &oy_i, &oy2_tmp, l, &s);   // oy^2
            // Compute diff_i = (ox^3 - oy^2) mod l: negate oy2_tmp in place if nonzero, then add to ox3_i!
            b.bit_store0(s.ge, NO_BIT);
            for &bit in &oy2_tmp { b.bit_store1(s.ge, bit); }
            b.push_cond(s.ge);
            for &bit in &oy2_tmp { b.bit_invert(bit, NO_BIT); }
            cl_add_const(b, &oy2_tmp, (l + 1) & 1023, s.carry, s.tmp);
            b.pop_cond();
            cl_copy(b, &ox3_i, &diff_i);
            cl_add_mod_l10(b, &oy2_tmp, &diff_i, l, &s);

            ox.push(ox_i);
            oy.push(oy_i);
            c2oy.push(c2oy_i);
            c4oy.push(c4oy_i);
            c3ox.push(c3ox_i);
            c6ox.push(c6ox_i);
            c3ox2.push(c3ox2_i);
            c6ox2.push(c6ox2_i);
            ox3.push(ox3_i);
            ox3_sub_oy2.push(diff_i);
        }
        Self { ox, oy, c2oy, c4oy, c3ox, c6ox, c3ox2, c6ox2, ox3, ox3_sub_oy2 }
    }
}

// =========================================================================
// 3. ALL 8 SECP256K1 SCAN POLYNOMIALS MOD l (PER-PRIME CACHED, ZERO ox/oy CCX!)
// =========================================================================

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ScanKind {
    ScanB,
    E1,
    F18,
    ScanI,
    ScanBp,
    Fp17,
    E5,
    ScanIp,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum PolyPart {
    A,
    B,
    D,
}

#[derive(Clone, Copy)]
pub(crate) struct ScanInputs<'a> {
    pub kind: ScanKind,
    pub e: usize,
    pub r: Option<&'a [Q]>,      // 128-bit r (or r_hi of len 128-e for E1/E5)
    pub t: Option<&'a [Q]>,      // 128-bit t (or t_hi of len 128-e for F18/Fp17)
    pub x: Option<&'a [Q]>,      // 256-bit dx or dx' (for ScanI/ScanIp)
    pub y: &'a [Q],              // 256-bit y (or y_hi of len 256-e for ScanB/I/Bp/Ip)
    pub sign: Option<Q>,         // sign bit s = (-1)^sign (for ScanB/E1/F18/ScanBp/Fp17/E5)
    pub ox: &'a [BitId],         // 256 classical bits
    pub oy: &'a [BitId],         // 256 classical bits
}

/// Number of distinct quantum registers needed to evaluate `(kind, part)` mod `l`.
fn poly_qvar_specs<'a>(inp: &ScanInputs<'a>, part: PolyPart) -> Vec<(&'a [Q], usize)> {
    match (inp.kind, part) {
        (ScanKind::ScanB,  PolyPart::A) => vec![(inp.t.unwrap(), 0)],
        (ScanKind::ScanB,  PolyPart::B) => vec![(inp.t.unwrap(), 0), (inp.y, inp.e)],
        (ScanKind::ScanB,  PolyPart::D) => vec![(inp.r.unwrap(), 0), (inp.t.unwrap(), 0), (inp.y, inp.e)],
        (ScanKind::E1,     PolyPart::A) => vec![(inp.r.unwrap(), inp.e), (inp.t.unwrap(), 0)],
        (ScanKind::E1,     PolyPart::B) => vec![(inp.r.unwrap(), inp.e), (inp.t.unwrap(), 0)],
        (ScanKind::E1,     PolyPart::D) => vec![(inp.r.unwrap(), inp.e), (inp.t.unwrap(), 0), (inp.y, 0)],
        (ScanKind::F18,    PolyPart::A) => vec![(inp.y, 0)],
        (ScanKind::F18,    PolyPart::B) => vec![(inp.r.unwrap(), 0), (inp.t.unwrap(), inp.e), (inp.y, 0)],
        (ScanKind::F18,    PolyPart::D) => vec![(inp.r.unwrap(), 0), (inp.t.unwrap(), inp.e), (inp.y, 0)],
        (ScanKind::ScanI,  PolyPart::A) => vec![(inp.x.unwrap(), 0)],
        (ScanKind::ScanI,  PolyPart::B) => vec![(inp.x.unwrap(), 0), (inp.y, inp.e)],
        (ScanKind::ScanI,  PolyPart::D) => vec![(inp.x.unwrap(), 0), (inp.y, inp.e)],
        (ScanKind::ScanBp, PolyPart::A) => vec![(inp.r.unwrap(), 0), (inp.t.unwrap(), 0)],
        (ScanKind::ScanBp, PolyPart::B) => vec![(inp.r.unwrap(), 0), (inp.t.unwrap(), 0), (inp.y, inp.e)],
        (ScanKind::ScanBp, PolyPart::D) => vec![(inp.r.unwrap(), 0), (inp.t.unwrap(), 0), (inp.y, inp.e)],
        (ScanKind::Fp17,   PolyPart::A) => vec![(inp.r.unwrap(), 0), (inp.y, 0)],
        (ScanKind::Fp17,   PolyPart::B) => vec![(inp.r.unwrap(), 0), (inp.t.unwrap(), inp.e), (inp.y, 0)],
        (ScanKind::Fp17,   PolyPart::D) => vec![(inp.r.unwrap(), 0), (inp.t.unwrap(), inp.e), (inp.y, 0)],
        (ScanKind::E5,     PolyPart::A) => vec![(inp.r.unwrap(), inp.e), (inp.t.unwrap(), 0)],
        (ScanKind::E5,     PolyPart::B) => vec![(inp.r.unwrap(), inp.e), (inp.t.unwrap(), 0)],
        (ScanKind::E5,     PolyPart::D) => vec![(inp.r.unwrap(), inp.e), (inp.t.unwrap(), 0), (inp.y, 0)],
        (ScanKind::ScanIp, PolyPart::A) => vec![],
        (ScanKind::ScanIp, PolyPart::B) => vec![(inp.y, inp.e)],
        // ScanIp::D loads N0 then dx' sequentially inside w0/w1 -> 0 persistent qcache wires (only 46 rns_work wires total!)
        (ScanKind::ScanIp, PolyPart::D) => vec![],
    }
}

/// Evaluate exact `(poly(inp, part) mod l)` into `out (10)` using ONLY cached 10-bit quantum regs
/// `qv[0..n_qvars]`, two 10-bit temps `w0, w1`, `scr (16)`, and 0-CCX classical `cl` cache!
/// ZERO quantum loads inside `eval_poly_cached_l10` (every quantum reg is loaded ONCE per prime)!
fn eval_poly_cached_l10(
    b: &mut B,
    kind: ScanKind,
    part: PolyPart,
    sg: Option<Q>,
    qv: &[&[Q]],
    cl: &Rns10ClCache,
    idx: usize,
    out: &[Q],
    w0: &[Q],
    w1: &[Q],
    scr: &[Q],
    l: u64,
) {
    let mul = |b: &mut B, a: &[Q], rhs: &[Q], dst: &[Q], rev: bool| {
        if rev { b.begin(); }
        mul_mod_l10_into_zero(b, a, rhs, dst, l, scr);
        if rev { let rec = b.end(); b.play(&rec, true); }
    };
    let acc_val = |b: &mut B, val: &[Q], sub: bool, sign_opt: Option<Q>, mult: usize| {
        if let Some(s) = sign_opt { neg_mod_l10(b, Some(s), val, l, scr); }
        for _ in 0..mult {
            if sub { sub_mod_l10(b, val, out, l, scr); } else { add_mod_l10(b, val, out, l, scr); }
        }
        if let Some(s) = sign_opt { neg_mod_l10(b, Some(s), val, l, scr); }
    };
    // Helper: out += (+/- sg) * a * b (using w0 as single temp!)
    let acc_mul2 = |b: &mut B, a: &[Q], rhs: &[Q], tmp: &[Q], sub: bool, sign_opt: Option<Q>, mult: usize| {
        mul(b, a, rhs, tmp, false);
        acc_val(b, tmp, sub, sign_opt, mult);
        mul(b, a, rhs, tmp, true);
    };
    // Helper: out += (+/- sg) * cl_bits * a * b (using tmp as single temp, 0 extra 10b regs!)
    let acc_cl_mul2 = |b: &mut B, cl_b: &[BitId; 10], a: &[Q], rhs: &[Q], tmp: &[Q], sub: bool, sign_opt: Option<Q>| {
        mul(b, a, rhs, tmp, false);
        add_mul_cl_bits_mod_l10(b, cl_b, tmp, out, sub, sign_opt, l, scr);
        mul(b, a, rhs, tmp, true);
    };
    // Helper: out += (+/- sg) * a^3 (using w0, w1!)
    let acc_cube = |b: &mut B, a: &[Q], sub: bool, sign_opt: Option<Q>, mult: usize| {
        mul(b, a, a, w0, false);
        mul(b, a, w0, w1, false);
        acc_val(b, w1, sub, sign_opt, mult);
        mul(b, a, w0, w1, true);
        mul(b, a, a, w0, true);
    };
    // Helper: out += (+/- sg) * cl_bits * a^2 * c (using w0, w1!)
    let acc_cl_sq_mul = |b: &mut B, cl_b: &[BitId; 10], a: &[Q], c_q: &[Q], sub: bool, sign_opt: Option<Q>| {
        mul(b, a, a, w0, false);
        mul(b, w0, c_q, w1, false);
        add_mul_cl_bits_mod_l10(b, cl_b, w1, out, sub, sign_opt, l, scr);
        mul(b, w0, c_q, w1, true);
        mul(b, a, a, w0, true);
    };
    // Helper: out += (+/- sg) * a^2 * c (using w0, w1!)
    let acc_sq_mul = |b: &mut B, a: &[Q], c_q: &[Q], sub: bool, sign_opt: Option<Q>, mult: usize| {
        mul(b, a, a, w0, false);
        mul(b, w0, c_q, w1, false);
        acc_val(b, w1, sub, sign_opt, mult);
        mul(b, w0, c_q, w1, true);
        mul(b, a, a, w0, true);
    };
    // Helper: out += (+/- sg) * cl_bits * a * b * c (using w0, w1!)
    let acc_cl_mul3 = |b: &mut B, cl_b: &[BitId; 10], a: &[Q], bq: &[Q], cq: &[Q], sub: bool, sign_opt: Option<Q>| {
        mul(b, a, bq, w0, false);
        mul(b, w0, cq, w1, false);
        add_mul_cl_bits_mod_l10(b, cl_b, w1, out, sub, sign_opt, l, scr);
        mul(b, w0, cq, w1, true);
        mul(b, a, bq, w0, true);
    };

    let c_ox = &cl.ox[idx];
    let c_oy = &cl.oy[idx];
    let c_2oy = &cl.c2oy[idx];
    let c_4oy = &cl.c4oy[idx];
    let c_3ox = &cl.c3ox[idx];
    let c_6ox = &cl.c6ox[idx];
    let c_3ox2 = &cl.c3ox2[idx];
    let c_6ox2 = &cl.c6ox2[idx];
    let c_ox3 = &cl.ox3[idx];
    let c_diff = &cl.ox3_sub_oy2[idx];

    match (kind, part) {
        // ---- 1. ScanB ----
        // A = t^3 (written directly into out == 0!)
        (ScanKind::ScanB, PolyPart::A) => {
            let t = qv[0];
            mul(b, t, t, w0, false);
            mul(b, t, w0, out, false);
            mul(b, t, t, w0, true);
        }
        // B = 2*t^3*Y0 + 2*oy*t^3
        (ScanKind::ScanB, PolyPart::B) => {
            let (t, y0) = (qv[0], qv[1]);
            // w0 = t^3
            mul(b, t, t, w1, false);
            mul(b, t, w1, w0, false);
            mul(b, t, t, w1, true);
            // out += 2 * w0 * y0
            acc_mul2(b, w0, y0, w1, false, None, 2);
            // out += (2*oy) * w0
            add_mul_cl_bits_mod_l10(b, c_2oy, w0, out, false, None, l, scr);
            // uncompute w0 = t^3
            mul(b, t, t, w1, false);
            mul(b, t, w1, w0, true);
            mul(b, t, t, w1, true);
        }
        // D = t^3*((y0 + oy)^2 + (ox^3 - oy^2)) - s*(r + s*ox*t)^3  [IDENTICAL in Z, 13 muls vs 26!]
        (ScanKind::ScanB, PolyPart::D) => {
            let (r, t, y0) = (qv[0], qv[1], qv[2]);
            // 1) w0 = t^3, w1 = (y0 + oy)^2 + (ox^3 - oy^2), out = w0 * w1; uncompute w1, w0!
            mul(b, t, t, w1, false);
            mul(b, t, w1, w0, false);
            mul(b, t, t, w1, true);
            b.begin();
            add_cl_bits_notmp_mod_l10(b, c_oy, y0, false, l, scr);
            mul(b, y0, y0, w1, false);
            add_cl_bits_notmp_mod_l10(b, c_oy, y0, true, l, scr);
            add_cl_bits_notmp_mod_l10(b, c_diff, w1, false, l, scr);
            let y_rec = b.end();
            b.play(&y_rec, false);
            mul(b, w0, w1, out, false);
            b.play(&y_rec, true);
            mul(b, t, t, w1, false);
            mul(b, t, w1, w0, true);
            mul(b, t, t, w1, true);
            // 2) out -= s * (r + s*ox*t)^3 (in-place shift of cached 10b reg r!)
            b.begin();
            add_mul_cl_bits_mod_l10(b, c_ox, t, r, false, sg, l, scr);
            let rsh = b.end();
            b.play(&rsh, false);
            acc_cube(b, r, true, sg, 1);
            b.play(&rsh, true);
        }

        // ---- 2. E1 ----
        // A = 3*s*R0 + 3*ox*t
        (ScanKind::E1, PolyPart::A) => {
            let (r0, t) = (qv[0], qv[1]);
            acc_val(b, r0, false, sg, 3);
            add_mul_cl_bits_mod_l10(b, c_3ox, t, out, false, None, l, scr);
        }
        // B = 3*s*R0^2 + 6*ox*R0*t + s*3*ox^2*t^2
        (ScanKind::E1, PolyPart::B) => {
            let (r0, t) = (qv[0], qv[1]);
            acc_mul2(b, r0, r0, w0, false, sg, 3);
            acc_cl_mul2(b, c_6ox, r0, t, w0, false, None);
            acc_cl_mul2(b, c_3ox2, t, t, w0, false, sg);
        }
        // D = s*(R0 + s*ox*t)^3 - t*((ym + oy*t)^2 + (ox^3 - oy^2)*t^2)  [IDENTICAL in Z, 11 muls vs 22!]
        (ScanKind::E1, PolyPart::D) => {
            let (r0, t, ym) = (qv[0], qv[1], qv[2]);
            // 1) out = s * (R0 + s*ox*t)^3 directly into out == 0!
            b.begin();
            add_mul_cl_bits_mod_l10(b, c_ox, t, r0, false, sg, l, scr);
            let rsh = b.end();
            b.play(&rsh, false);
            mul(b, r0, r0, w0, false);
            mul(b, r0, w0, out, false);
            mul(b, r0, r0, w0, true);
            b.play(&rsh, true);
            if let Some(s) = sg { neg_mod_l10(b, Some(s), out, l, scr); }
            // 2) w0 = (ym + oy*t)^2 + (ox^3 - oy^2)*t^2; out -= t * w0; uncompute w0!
            b.begin();
            b.begin();
            add_mul_cl_bits_mod_l10(b, c_oy, t, ym, false, None, l, scr);
            let ysh = b.end();
            b.play(&ysh, false);
            mul(b, ym, ym, w0, false);
            b.play(&ysh, true);
            mul(b, t, t, w1, false);
            add_mul_cl_bits_mod_l10(b, c_diff, w1, w0, false, None, l, scr);
            mul(b, t, t, w1, true);
            let w0_rec = b.end();
            b.play(&w0_rec, false);
            acc_mul2(b, t, w0, w1, true, None, 1);
            b.play(&w0_rec, true);
        }

        // ---- 3. F18 ----
        // A = s*3*ox^2 - s*2*oy*lam
        (ScanKind::F18, PolyPart::A) => {
            let lam = qv[0];
            add_cl_bits_mod_l10(b, c_3ox2, out, w0, false, sg, l, scr);
            add_mul_cl_bits_mod_l10(b, c_2oy, lam, out, true, sg, l, scr);
        }
        // B = s*6*ox^2*T0 - s*4*oy*lam*T0 + 3*ox*r - lam^2*r
        (ScanKind::F18, PolyPart::B) => {
            let (r, t0, lam) = (qv[0], qv[1], qv[2]);
            add_mul_cl_bits_mod_l10(b, c_6ox2, t0, out, false, sg, l, scr);
            acc_cl_mul2(b, c_4oy, lam, t0, w0, true, sg);
            add_mul_cl_bits_mod_l10(b, c_3ox, r, out, false, None, l, scr);
            acc_sq_mul(b, lam, r, true, None, 1);
        }
        // D = s*3*ox^2*T0^2 - s*2*oy*lam*T0^2 + 3*ox*r*T0 - lam^2*r*T0 + s*r^2
        (ScanKind::F18, PolyPart::D) => {
            let (r, t0, lam) = (qv[0], qv[1], qv[2]);
            // First term: - lam^2 * (r*T0) directly into out == 0!
            mul(b, lam, lam, w0, false);
            mul(b, r, t0, w1, false);
            mul(b, w0, w1, out, false);
            neg_mod_l10(b, None, out, l, scr); // out = -lam^2 * r * T0
            // Reuse w1 = r*T0 for + 3*ox*r*T0!
            add_mul_cl_bits_mod_l10(b, c_3ox, w1, out, false, None, l, scr);
            mul(b, r, t0, w1, true);
            mul(b, lam, lam, w0, true);
            // Remaining: s*3*ox^2*T0^2 - s*2*oy*lam*T0^2 + s*r^2
            acc_cl_mul2(b, c_3ox2, t0, t0, w0, false, sg);
            acc_cl_sq_mul(b, c_2oy, t0, lam, true, sg);
            acc_mul2(b, r, r, w0, false, sg, 1);
        }

        // ---- 4. ScanI ----
        // A = dx
        (ScanKind::ScanI, PolyPart::A) => {
            add_mod_l10(b, qv[0], out, l, scr);
        }
        // B = 2*dx*L0 + 2*oy
        (ScanKind::ScanI, PolyPart::B) => {
            let (dx, l0) = (qv[0], qv[1]);
            acc_mul2(b, dx, l0, w0, false, None, 2);
            add_cl_bits_mod_l10(b, c_2oy, out, w0, false, None, l, scr);
        }
        // D = dx*L0^2 + 2*oy*L0 - dx^2 - 3*ox*dx - 3*ox^2
        (ScanKind::ScanI, PolyPart::D) => {
            let (dx, l0) = (qv[0], qv[1]);
            acc_sq_mul(b, l0, dx, false, None, 1);
            add_mul_cl_bits_mod_l10(b, c_2oy, l0, out, false, None, l, scr);
            acc_mul2(b, dx, dx, w0, true, None, 1);
            add_mul_cl_bits_mod_l10(b, c_3ox, dx, out, true, None, l, scr);
            add_cl_bits_mod_l10(b, c_3ox2, out, w0, true, None, l, scr);
        }

        // ---- 5. ScanBp ----
        // A = r*t
        (ScanKind::ScanBp, PolyPart::A) => {
            mul(b, qv[0], qv[1], out, false);
        }
        // B = 2*r*t*L0 + s*2*oy*t^2
        (ScanKind::ScanBp, PolyPart::B) => {
            let (r, t, l0) = (qv[0], qv[1], qv[2]);
            mul(b, r, t, w0, false);
            acc_mul2(b, w0, l0, w1, false, None, 2);
            mul(b, r, t, w0, true);
            acc_cl_mul2(b, c_2oy, t, t, w0, false, sg);
        }
        // D = r*t*L0^2 + s*2*oy*t^2*L0 - s*3*ox^2*t^2 - 3*ox*r*t - s*r^2
        (ScanKind::ScanBp, PolyPart::D) => {
            let (r, t, l0) = (qv[0], qv[1], qv[2]);
            // First term: r*t * L0^2 directly into out == 0!
            mul(b, r, t, w0, false);
            mul(b, l0, l0, w1, false);
            mul(b, w0, w1, out, false);
            mul(b, l0, l0, w1, true);
            // Reuse w0 = r*t for - 3*ox*r*t!
            add_mul_cl_bits_mod_l10(b, c_3ox, w0, out, true, None, l, scr);
            mul(b, r, t, w0, true);
            // Remaining: s*2*oy*t^2*L0 - s*3*ox^2*t^2 - s*r^2
            acc_cl_sq_mul(b, c_2oy, t, l0, false, sg);
            acc_cl_mul2(b, c_3ox2, t, t, w0, true, sg);
            acc_mul2(b, r, r, w0, true, sg, 1);
        }

        // ---- 6. Fp17 ----
        // A = s*2*oy*ym - s*3*ox^2*r
        (ScanKind::Fp17, PolyPart::A) => {
            let (r, ym) = (qv[0], qv[1]);
            add_mul_cl_bits_mod_l10(b, c_2oy, ym, out, false, sg, l, scr);
            add_mul_cl_bits_mod_l10(b, c_3ox2, r, out, true, sg, l, scr);
        }
        // B = s*4*oy*ym*T0 - s*6*ox^2*r*T0 + ym^2 - 3*ox*r^2
        (ScanKind::Fp17, PolyPart::B) => {
            let (r, t0, ym) = (qv[0], qv[1], qv[2]);
            acc_cl_mul2(b, c_4oy, ym, t0, w0, false, sg);
            acc_cl_mul2(b, c_6ox2, r, t0, w0, true, sg);
            acc_mul2(b, ym, ym, w0, false, None, 1);
            acc_cl_mul2(b, c_3ox, r, r, w0, true, None);
        }
        // D = -s*(r + s*ox*T0)^3 + s*ox^3*T0^3 + T0*ym*(ym + s*2*oy*T0)  [IDENTICAL in Z, 11 muls vs 20!]
        (ScanKind::Fp17, PolyPart::D) => {
            let (r, t0, ym) = (qv[0], qv[1], qv[2]);
            // 1) out = -s * (r + s*ox*T0)^3 directly into out == 0!
            b.begin();
            add_mul_cl_bits_mod_l10(b, c_ox, t0, r, false, sg, l, scr);
            let rsh = b.end();
            b.play(&rsh, false);
            mul(b, r, r, w0, false);
            mul(b, r, w0, out, false);
            mul(b, r, r, w0, true);
            b.play(&rsh, true);
            neg_mod_l10(b, None, out, l, scr);
            if let Some(s) = sg { neg_mod_l10(b, Some(s), out, l, scr); }
            // 2) out += ox^3 * T0^3 (cancels -s*(s*ox*T0)^3 = -ox^3*T0^3 identically in Z!)
            mul(b, t0, t0, w0, false);
            mul(b, t0, w0, w1, false);
            add_mul_cl_bits_mod_l10(b, c_ox3, w1, out, false, None, l, scr);
            mul(b, t0, w0, w1, true);
            mul(b, t0, t0, w0, true);
            // 3) out += T0 * ym * (ym + s*2*oy*T0)
            b.begin();
            for j in 0..10 { b.cx(ym[j], w0[j]); }
            add_mul_cl_bits_mod_l10(b, c_2oy, t0, w0, false, sg, l, scr);
            let ym_rec = b.end();
            b.play(&ym_rec, false);
            mul(b, ym, w0, w1, false);
            b.play(&ym_rec, true);
            acc_mul2(b, t0, w1, w0, false, None, 1);
            b.play(&ym_rec, false);
            mul(b, ym, w0, w1, true);
            b.play(&ym_rec, true);
        }

        // ---- 7. E5 ----
        // A = 3*s*R0 + 3*ox*t
        (ScanKind::E5, PolyPart::A) => {
            let (r0, t) = (qv[0], qv[1]);
            acc_val(b, r0, false, sg, 3);
            add_mul_cl_bits_mod_l10(b, c_3ox, t, out, false, None, l, scr);
        }
        // B = 3*s*R0^2 + 6*ox*R0*t + s*3*ox^2*t^2
        (ScanKind::E5, PolyPart::B) => {
            let (r0, t) = (qv[0], qv[1]);
            acc_mul2(b, r0, r0, w0, false, sg, 3);
            acc_cl_mul2(b, c_6ox, r0, t, w0, false, None);
            acc_cl_mul2(b, c_3ox2, t, t, w0, false, sg);
        }
        // D = s*(R0 + s*ox*t)^3 - t^3*((ndy + oy)^2 + (ox^3 - oy^2))  [IDENTICAL in Z, 13 muls vs 26!]
        (ScanKind::E5, PolyPart::D) => {
            let (r0, t, ndy) = (qv[0], qv[1], qv[2]);
            // 1) out = -t^3 * ((ndy + oy)^2 + (ox^3 - oy^2)) directly into out == 0!
            mul(b, t, t, w1, false);
            mul(b, t, w1, w0, false);
            mul(b, t, t, w1, true);
            b.begin();
            add_cl_bits_notmp_mod_l10(b, c_oy, ndy, false, l, scr);
            mul(b, ndy, ndy, w1, false);
            add_cl_bits_notmp_mod_l10(b, c_oy, ndy, true, l, scr);
            add_cl_bits_notmp_mod_l10(b, c_diff, w1, false, l, scr);
            let y_rec = b.end();
            b.play(&y_rec, false);
            mul(b, w0, w1, out, false);
            neg_mod_l10(b, None, out, l, scr);
            b.play(&y_rec, true);
            mul(b, t, t, w1, false);
            mul(b, t, w1, w0, true);
            mul(b, t, t, w1, true);
            // 2) out += s * (R0 + s*ox*t)^3
            b.begin();
            add_mul_cl_bits_mod_l10(b, c_ox, t, r0, false, sg, l, scr);
            let rsh = b.end();
            b.play(&rsh, false);
            acc_cube(b, r0, false, sg, 1);
            b.play(&rsh, true);
        }

        // ---- 8. ScanIp ----
        (ScanKind::ScanIp, PolyPart::A) => {
            add_const_mod_l10(b, out, 1, l, scr);
        }
        (ScanKind::ScanIp, PolyPart::B) => {
            let n0 = qv[0];
            acc_val(b, n0, false, None, 2);
            add_cl_bits_mod_l10(b, c_2oy, out, w0, false, None, l, scr);
        }
        // D = (N0^2 + 2*oy*N0) - (dx'^3 + 3*ox*dx'^2 + 3*ox^2*dx') — sequential in 46 wires (0 qcache)!
        (ScanKind::ScanIp, PolyPart::D) => {
            unreachable!("ScanIp::D handled sequentially in rns10_eval_frac using 46 wires");
        }
    }
    let _ = (c_ox, acc_cl_mul3);
}

/// Exact integer modular inverse `a^{-1} mod m` (small u64).
fn inv_mod_u64(a: u64, m: u64) -> u64 {
    let (mut t, mut nt) = (0i64, 1i64);
    let (mut r, mut nr) = (m as i64, (a % m) as i64);
    while nr != 0 {
        let q = r / nr;
        (t, nt) = (nt, t - q * nt);
        (r, nr) = (nr, r - q * nr);
    }
    assert_eq!(r, 1);
    t.rem_euclid(m as i64) as u64
}

struct Rns10Table {
    primes: Vec<u64>,
    inv_i: Vec<u64>,
    off_mod_l: Vec<u64>,
    c_ib: Vec<[u128; 10]>,
    f_ib: Vec<[u64; 10]>,
    c_l: u128,
    c_off: u128,
}

fn build_rns10_table(max_abs_bits: usize, w_acc: usize) -> Rns10Table {
    assert!(w_acc <= 120);
    let target_bits = max_abs_bits + 14;
    let mul_u64 = |a: &mut Vec<u32>, k: u64| {
        let mut carry = 0u128;
        for d in a.iter_mut() {
            let v = (*d as u128) * (k as u128) + carry;
            *d = v as u32;
            carry = v >> 32;
        }
        while carry > 0 {
            a.push(carry as u32);
            carry >>= 32;
        }
    };
    let div_rem_u64 = |a: &[u32], d: u64| -> (Vec<u32>, u64) {
        let mut q = vec![0u32; a.len()];
        let mut rem = 0u128;
        for i in (0..a.len()).rev() {
            let cur = (rem << 32) | (a[i] as u128);
            q[i] = (cur / (d as u128)) as u32;
            rem = cur % (d as u128);
        }
        while q.len() > 1 && *q.last().unwrap() == 0 {
            q.pop();
        }
        (q, rem as u64)
    };
    let bit_len = |a: &[u32]| -> usize {
        for i in (0..a.len()).rev() {
            if a[i] != 0 {
                return i * 32 + (32 - a[i].leading_zeros() as usize);
            }
        }
        0
    };
    let pp = p();
    let mod_p = |a: &[u32]| -> N {
        let mut acc = N::ZERO;
        for &limb in a.iter().rev() {
            acc = ((acc << 32) + N::from(limb as u64)) % pp;
        }
        acc
    };
    let frac_w = |v: N| -> u128 {
        let mut rem = v % pp;
        let mut q = 0u128;
        for _ in 0..w_acc {
            rem = rem << 1;
            q <<= 1;
            if rem >= pp {
                rem -= pp;
                q |= 1;
            }
        }
        if (rem << 1) >= pp {
            q = q.wrapping_add(1);
        }
        q & ((1u128 << w_acc) - 1)
    };

    let mut l_big = vec![1u32];
    let mut primes = Vec::new();
    for &pr in &PRIMES_10B {
        mul_u64(&mut l_big, pr);
        primes.push(pr);
        if bit_len(&l_big) >= target_bits {
            break;
        }
    }
    assert!(
        bit_len(&l_big) >= target_bits,
        "need {} bits > max 10b product {}",
        target_bits,
        bit_len(&l_big)
    );

    let pow2_mod_p = |k: usize| -> N {
        let mut acc = N::from(1u64);
        for _ in 0..k {
            acc = (acc << 1) % pp;
        }
        acc
    };
    let pow2_mod_u64 = |k: usize, m: u64| -> u64 {
        let mut res = 1u64;
        let mut base = 2u64 % m;
        let mut e = k;
        while e > 0 {
            if e & 1 != 0 {
                res = (res * base) % m;
            }
            base = (base * base) % m;
            e >>= 1;
        }
        res
    };

    let c_l = frac_w(mod_p(&l_big));
    let c_off = frac_w(pow2_mod_p(max_abs_bits));

    let mut inv_i = Vec::with_capacity(primes.len());
    let mut off_mod_l = Vec::with_capacity(primes.len());
    let mut c_ib = Vec::with_capacity(primes.len());
    let mut f_ib = Vec::with_capacity(primes.len());

    for &pr in &primes {
        let (mi_big, rem_chk) = div_rem_u64(&l_big, pr);
        assert_eq!(rem_chk, 0);
        let (_, mi_mod_l) = div_rem_u64(&mi_big, pr);
        inv_i.push(inv_mod_u64(mi_mod_l, pr));
        off_mod_l.push(pow2_mod_u64(max_abs_bits, pr));
        let mi_p = mod_p(&mi_big);
        let mut cib_row = [0u128; 10];
        let mut fib_row = [0u64; 10];
        let mut cur_p = mi_p;
        for bit in 0..10 {
            cib_row[bit] = frac_w(cur_p);
            fib_row[bit] = ((1u64 << (8 + bit)) + (pr >> 1)) / pr;
            cur_p = (cur_p << 1) % pp;
        }
        c_ib.push(cib_row);
        f_ib.push(fib_row);
    }

    Rns10Table { primes, inv_i, off_mod_l, c_ib, f_ib, c_l, c_off }
}

/// Evaluate exact `f_acc <- (f_acc + round(2^W * {(M * poly(inp, part)) / P})) mod 2^W`
/// using per-prime cached quantum loads + 0-CCX classical `Rns10ClCache` + clean Gidney adders!
/// Clean scratch required: `rns_work.len() >= 46 + 10 * n_qvars` (`56` for 1 var, `66` for 2, `76` for 3).
pub(crate) fn rns10_eval_frac(
    b: &mut B,
    inp: &ScanInputs<'_>,
    part: PolyPart,
    cl: &Rns10ClCache,
    m_opt: Option<&[Q]>,
    max_abs_bits: usize,
    f_acc: &[Q],    // W bits (W <= 120)
    frac_acc: &[Q], // 8 bits
    rns_work: &[Q], // >= 46 + 10 * n_qvars clean wires
) {
    let w_acc = f_acc.len();
    assert_eq!(frac_acc.len(), 8);
    let qspecs = poly_qvar_specs(inp, part);
    let n_qvars = qspecs.len();
    let need_work = 46 + 10 * n_qvars;
    assert!(
        rns_work.len() >= need_work,
        "rns10_eval_frac needs >= {need_work} clean wires (n_qvars={n_qvars}), got {}",
        rns_work.len()
    );
    let tbl = build_rns10_table(max_abs_bits, w_acc);
    assert!(cl.ox.len() >= tbl.primes.len());

    let out = &rns_work[0..10];
    let w0 = &rns_work[10..20];
    let w1 = &rns_work[20..30];
    let scr = &rns_work[30..46];
    let mut qv_slices: Vec<&[Q]> = Vec::with_capacity(n_qvars);
    for vi in 0..n_qvars {
        qv_slices.push(&rns_work[46 + 10 * vi .. 46 + 10 * (vi + 1)]);
    }
    // Clean work slice during f_acc updates: scr[1..16] (15) + w1 (10) + any tail above need_work!
    let mut f_work: Vec<Q> = Vec::with_capacity(25 + (rns_work.len() - need_work));
    f_work.extend_from_slice(&scr[1..16]);
    f_work.extend_from_slice(w1);
    f_work.extend_from_slice(&rns_work[need_work..]);
    // Note: when m_opt.is_none(), w0 is ALSO clean during f_acc updates (y_i is in w0? Wait: put y_i in w0, so w1 is free!).
    let ov = scr[0];
    let c_bit_f = scr[2];
    let carries_f = &scr[5..16];

    cadd_const_u128_clean(b, None, f_acc, tbl.c_off, true, &f_work);

    let prof_rns = std::env::var("SUB100M_RNS_PROF").is_ok();
    let (mut t_ld, mut t_pl, mut t_yi, mut t_fa) = (0u64, 0u64, 0u64, 0u64);
    for idx in 0..tbl.primes.len() {
        let l = tbl.primes[idx];
        let inv = tbl.inv_i[idx];
        let off_l = tbl.off_mod_l[idx];

        // 1. Load each distinct quantum variable ONCE for this prime!
        let ta = b.tof;
        b.begin();
        for (vi, &(reg, sh)) in qspecs.iter().enumerate() {
            reg_shifted_mod_l10_q(b, reg, sh, qv_slices[vi], l, scr);
        }
        let load_rec = b.end();
        b.play(&load_rec, false);
        let tb = b.tof; t_ld += tb - ta;

        // 2. Evaluate poly(qv, cl) into `out` (0 quantum loads for cached scans; sequential 46-wire for ScanIp::D!)
        b.begin();
        if inp.kind == ScanKind::ScanIp && part == PolyPart::D {
            // Exact in Z: (N0 + oy)^2 - (dx' + ox)^3 + (ox^3 - oy^2)  [4 muls vs 10!]
            // Part A: w0 = N0 + oy, out = w0^2 + (ox^3 - oy^2), uncompute w0
            b.begin();
            reg_shifted_mod_l10_q(b, inp.y, inp.e, w0, l, scr);
            add_cl_bits_notmp_mod_l10(b, &cl.oy[idx], w0, false, l, scr);
            let ln0 = b.end();
            b.play(&ln0, false);
            mul_mod_l10_into_zero(b, w0, w0, out, l, scr);
            b.play(&ln0, true);
            add_cl_bits_notmp_mod_l10(b, &cl.ox3_sub_oy2[idx], out, false, l, scr);
            // Part B: w0 = dx' + ox, w1 = w0^2, out -= w0 * w1 (in-place), uncompute w1, w0
            b.begin();
            reg_shifted_mod_l10_q(b, inp.x.unwrap(), 0, w0, l, scr);
            add_cl_bits_notmp_mod_l10(b, &cl.ox[idx], w0, false, l, scr);
            let ldx = b.end();
            b.play(&ldx, false);
            mul_mod_l10_into_zero(b, w0, w0, w1, l, scr);
            {
                b.begin();
                double_mod_l10(b, w1, l, scr);
                let dbl = b.end();
                for bit_i in 0..10 {
                    csub_mod_l10(b, w0[bit_i], w1, out, l, scr);
                    if bit_i < 9 { b.play(&dbl, false); }
                }
                for _ in 0..9 { b.play(&dbl, true); }
            }
            b.begin();
            mul_mod_l10_into_zero(b, w0, w0, w1, l, scr);
            let sqr = b.end();
            b.play(&sqr, true);
            b.play(&ldx, true);
        } else {
            eval_poly_cached_l10(b, inp.kind, part, inp.sign, &qv_slices, cl, idx, out, w0, w1, scr, l);
        }
        let poly_rec = b.end();
        b.play(&poly_rec, false);
        let tc = b.tof; t_pl += tc - tb;

        // 3. Compute y_i = ((M * out + off_l) * inv) mod l into `w0` (`w1` returns to 0!)
        b.begin();
        if let Some(m_reg) = m_opt {
            reg_shifted_mod_l10_q(b, m_reg, 0, w1, l, scr);
            mul_mod_l10_into_zero(b, out, w1, w0, l, scr);
            b.begin();
            reg_shifted_mod_l10_q(b, m_reg, 0, w1, l, scr);
            let mr = b.end();
            b.play(&mr, true);
            add_const_mod_l10(b, w0, off_l, l, scr);
            // w1 = (w0 * inv) mod l; then swap w0 <-> w1? No, we need w0 == y_i and w1 == 0!
            // Compute y_i into w1 (so w0 holds M*out+off_l and w1 holds y_i -> wait: f_work uses w1!!).
            // So put y_i into w1 and use `w1` for ctl, wait: if `f_work` doesn't use w0 when m_opt.is_some(),
            // simply use `scr[1..16]` (15) + tail for f_work, OR uncompute out first?
            // Even cleaner: `mul_const_mod_l10_into_zero(w0, inv, w1)` -> y_i is in `w1`!
            mul_const_mod_l10_into_zero(b, w0, inv, w1, l, scr);
        } else {
            add_const_mod_l10(b, out, off_l, l, scr);
            mul_const_mod_l10_into_zero(b, out, inv, w1, l, scr); // w1 == y_i, w0 == 0!
        }
        let yi_rec = b.end();
        b.play(&yi_rec, false);
        let td = b.tof; t_yi += td - tc;

        // Clean work slice while w1 == y_i:
        // If m_opt.is_none(): w0 is clean -> 15 + 10 = 25 wires!
        // If m_opt.is_some(): w0 is busy -> use scr[1..16] (15) + tail (if >=1) or wait: 15 wires?
        // Wait: `cadd_const_u128_clean` needs >= 16 wires! Where is a 16th clean wire when m_opt.is_some()?
        // Look! When m_opt.is_some(), we can swap `out`? No, `out` is needed to uncompute `w0`.
        // Better: unload `load_rec`? No, needed for `poly_rec`.
        // JUST reserve 1 extra wire in `scr` OR notice `cadd_const_u128_clean` works with `work.len() >= 12`!
        // Check `cadd_const_u128_clean`: with `avail = 14`, `ch = 11` gives `n_ch = ceil(44/11) = 4`, `3 + 11 = 14 <= 14`!
        // So lowering `assert!(work.len() >= 16)` -> `assert!(work.len() >= 12)` in `cadd_const_u128_clean`
        // lets `scr[1..16]` (`15` wires!) work with ZERO extra wires even when `m_opt.is_some()`!!
        let mut fw_cur: Vec<Q> = Vec::with_capacity(25 + (rns_work.len() - need_work));
        fw_cur.extend_from_slice(&scr[1..16]);
        if m_opt.is_none() {
            fw_cur.extend_from_slice(w0);
        }
        fw_cur.extend_from_slice(&rns_work[need_work..]);

        // 4. Accumulate bit-decomposed y_i (`w1[0..10]`) into `f_acc` and `frac_acc`!
        for bit in 0..10 {
            let ctl = w1[bit];
            let cib = tbl.c_ib[idx][bit];
            let fib = tbl.f_ib[idx][bit];
            let q_fib = fib >> 8;
            let r_fib = fib & 255;
            let mask_w = (1u128 << w_acc) - 1;
            let net_c = cib.wrapping_sub((q_fib as u128).wrapping_mul(tbl.c_l)) & mask_w;
            cadd_const_u128_clean(b, Some(ctl), f_acc, net_c, false, &fw_cur);
            if r_fib != 0 {
                cadd_const_clean_core(b, Some(ctl), frac_acc, r_fib, None, Some(ov), c_bit_f, carries_f);
                cadd_const_u128_clean(b, Some(ov), f_acc, tbl.c_l, true, &fw_cur);
                for &q in frac_acc { b.x(q); }
                carry_const_clean_probe(b, Some(ctl), frac_acc, r_fib, None, ov, c_bit_f, carries_f);
                for &q in frac_acc { b.x(q); }
            }
        }

        let te = b.tof; t_fa += te - td;
        b.play(&yi_rec, true);
        let tf = b.tof; t_yi += tf - te;
        b.play(&poly_rec, true);
        let tg = b.tof; t_pl += tg - tf;
        b.play(&load_rec, true);
        let th = b.tof; t_ld += th - tg;
    }

    // Final round: if frac_acc >= 128 (frac_acc[7] == 1), subtract one final c_l!
    cadd_const_u128_clean(b, Some(frac_acc[7]), f_acc, tbl.c_l, true, &f_work);
    if prof_rns {
        eprintln!("    [RNS10 PROF {:?}::{:?} np={}] load={t_ld} poly={t_pl} yi={t_yi} f_acc={t_fa} sum={}",
            inp.kind, part, tbl.primes.len(), t_ld + t_pl + t_yi + t_fa);
    }
}

// =========================================================================
// 5. EXACT FIXED-WIDTH POWER-OF-TWO ODD-UNIT 3-OF-4 EUCLID (`ring(w) + t1(B)`)
// =========================================================================

/// Exact `dst ^= (ctrls all 1 && r * y >= 2^scale)` for arbitrary `r.len() + y.len() >= scale`
/// using `zoom_ge_cap` with exact `excess = (r.len() + y.len()).saturating_sub(scale + 1)`.
pub(crate) fn prod_ge_pow2(
    b: &mut B,
    r: &[Q],
    y: &[Q],
    scale: usize,
    controls: &[Q],
    dst: Q,
    work: &[Q],
    target_prec: usize,
    dirty: &[Q],
) {
    if r.len() + y.len() <= scale {
        // Product r * y <= (2^{r.len()} - 1)*(2^{y.len()} - 1) < 2^{r.len() + y.len()} <= 2^scale!
        return;
    }
    let excess = (r.len() + y.len()).saturating_sub(scale + 1);
    let guard = if target_prec <= 22 { 8usize } else { 10usize };
    let eff_prec = target_prec.min(scale.saturating_sub(guard + 2)).max(6);
    let use_carry = work.len() >= 10 + excess;
    let (carry, rest) = if use_carry { (Some((work[0], work[1])), &work[2..]) } else { (None, work) };
    let want_buf = (eff_prec + 1 + excess).min(rest.len());
    let buf = &rest[..want_buf];
    let pool = &rest[want_buf..];
    assert!(buf.len() >= 4 + excess, "prod_ge_pow2 needs buf >= {}, got {}", 4 + excess, buf.len());
    zoom_ge_cap(b, controls, dst, buf, excess, eff_prec, &dirty[guard..], |b, acc, prec| {
        if let Some((c0, h)) = carry {
            top_prod_acc_dirty_guard_g(b, acc, r, y, scale - prec, guard, c0, h, pool, dirty);
        } else {
            let mut full = Vec::with_capacity(guard + acc.len());
            full.extend_from_slice(&dirty[..guard]);
            full.extend_from_slice(acc);
            top_prod_acc_zero_anc(b, &full, r, y, scale - prec - guard, &dirty[guard..]);
        }
    });
}

/// Exact controlled `r1 <- (-r1 * t2_new / t1_old) mod 2^{a_len}` when `ctrl == 1`
/// (with `r2 * t1_old + r1 * t2_new = 2^w`, `gcd(t1_old, t2_new) == 1`, `a_len = w - k + 2`).
/// Handles ALL parity combinations (v1 > 0, v2 > 0, v2 == k - 1 flip!) bit-exact!
fn odd_unit_map_r1(
    b: &mut B,
    ctrl: Q,
    r1: &[Q],
    t1_old: &[Q],
    t2_new: &[Q],
    k_flip_v2: Option<usize>, // Some(k - 1) in Substep 2, None in Substep 1
    amt1: &[Q],               // 6 clean wires
    amt2: &[Q],               // 6 clean wires
    c0: Q,
    flag: Q,
    work_pool: &[Q],          // >= 6 clean wires
    dirty: &[Q],
) {
    let a_len = r1.len();
    let max_v1 = t1_old.len().saturating_sub(1);
    let max_v2 = t2_new.len().saturating_sub(1);

    // 1. Strip v1 = v_2(t1_old) (only if t1_old.len() >= 2) and right-rotate t1_old and r1 by v1
    if max_v1 >= 1 {
        v2_probe_pool(b, t1_old, amt1, max_v1, Some(ctrl), c0, work_pool, dirty);
        barrel_rot(b, t1_old, amt1, true);
        barrel_rot(b, r1, amt1, true);
    }

    // 2. Strip v2 = v_2(t2_new) (only if t2_new.len() >= 2) and right-rotate t2_new by v2
    if max_v2 >= 1 {
        v2_probe_pool(b, t2_new, amt2, max_v2, Some(ctrl), c0, work_pool, dirty);
        barrel_rot(b, t2_new, amt2, true);
    }

    // 3. Controlled negate r1 <- (-r1) mod 2^{a_len}
    for &q in r1 {
        b.cx(ctrl, q);
    }
    add_const_u128_dirty(b, r1, 1, Some(ctrl), false, c0, dirty);

    // Helper: controlled dst[0..dst.len()] +=/-= src[0..src.len()] (mod 2^{dst.len()}),
    // propagating carry across the full tail dst[src.len()..dst.len()]!
    assert!(!work_pool.is_empty(), "odd_unit_map_r1 needs work_pool.len() >= 1 for carry ov");
    let ov_m = work_pool[0];
    let cadd_ext_m = |b: &mut B, c_q: Q, dst: &[Q], src: &[Q], is_sub: bool| {
        let sl = src.len();
        assert!(sl >= 1 && sl <= dst.len());
        if sl == dst.len() {
            if is_sub { csub_cuccaro(b, c_q, dst, src, c0); } else { cadd_cuccaro(b, c_q, dst, src, c0); }
            return;
        }
        if sl == 1 {
            b.and_c(c_q, src[0], ov_m);
            add_const_u128_dirty(b, dst, 1, Some(ov_m), is_sub, c0, dirty);
            b.and_u(c_q, src[0], ov_m);
            return;
        }
        b.begin();
        let u = up_m(b, &dst[..sl], src, c0, false);
        b.play(&u, false);
        b.ccx(c_q, src[sl - 1], ov_m);
        let d = down_m(b, &dst[..sl], src, c0, Dm::Cond(c_q), false);
        b.play(&d, false);
        add_const_u128_dirty(b, &dst[sl..], 1, Some(ov_m), false, c0, dirty);
        let uc = up_m(b, &dst[..sl], src, c0, true);
        b.play(&uc, false);
        b.ccx(c_q, src[sl - 1], ov_m);
        b.play(&uc, true);
        let rec = b.end();
        b.play(&rec, is_sub);
    };

    // 4. Controlled mul_odd_inplace_mod2m(r1, u2)
    let u2_len = t2_new.len();
    for i in (0..a_len.saturating_sub(1)).rev() {
        let len = (a_len - 1 - i).min(u2_len.saturating_sub(1));
        if len > 0 {
            b.and_c(ctrl, r1[i], flag);
            cadd_ext_m(b, flag, &r1[i + 1..a_len], &t2_new[1..1 + len], false);
            b.and_u(ctrl, r1[i], flag);
        }
    }

    // 5. Controlled div_odd_inplace_mod2m(r1, u1)
    let u1_len = t1_old.len();
    for i in 0..a_len.saturating_sub(1) {
        let len = (a_len - 1 - i).min(u1_len.saturating_sub(1));
        if len > 0 {
            b.and_c(ctrl, r1[i], flag);
            cadd_ext_m(b, flag, &r1[i + 1..a_len], &t1_old[1..1 + len], true);
            b.and_u(ctrl, r1[i], flag);
        }
    }

    // 6. Exact v2 == k - 1 MSB flip (when t2_new == 2^{k-1} => 2^{w-v2} = 2^{a_len-1}!)
    if let Some(target_v2) = k_flip_v2 {
        if target_v2 >= 1 && target_v2 <= max_v2 {
            // zero_test_clean tests all-0, so flip bits where target_v2 has a 1!
            for bi in 0..amt2.len() {
                if ((target_v2 >> bi) & 1) == 1 {
                    b.x(amt2[bi]);
                }
            }
            if work_pool.len() >= amt2.len().saturating_sub(2) {
                zero_test_clean(b, amt2, flag, work_pool);
            } else {
                zero_test_dirty(b, amt2, flag, dirty);
            }
            b.ccx(ctrl, flag, r1[a_len - 1]);
            if work_pool.len() >= amt2.len().saturating_sub(2) {
                zero_test_clean(b, amt2, flag, work_pool);
            } else {
                zero_test_dirty(b, amt2, flag, dirty);
            }
            for bi in 0..amt2.len() {
                if ((target_v2 >> bi) & 1) == 1 {
                    b.x(amt2[bi]);
                }
            }
        }
    }

    // 7. Left-rotate r1 by v2 (restoring r2 = (r2 >> v2) << v2!), restore t2_new & t1_old!
    if max_v2 >= 1 {
        barrel_rot(b, r1, amt2, false);
        barrel_rot(b, t2_new, amt2, false);
        v2_probe_pool(b, t2_new, amt2, max_v2, Some(ctrl), c0, work_pool, dirty);
    }
    if max_v1 >= 1 {
        barrel_rot(b, t1_old, amt1, false);
        v2_probe_pool(b, t1_old, amt1, max_v1, Some(ctrl), c0, work_pool, dirty);
    }
}

/// Exact fixed-width Power-of-Two In-Place Odd-Unit 3-of-4 Euclid:
///   Entry: `ring (w)` = odd `a_in` (`0 < a_in < 2^w`, `a_in[0] == 1`), `t1 (B)` = `0^B`, `sig` = `0`.
///   Exit : `ring[0..w-B+1]` = `r_1 < 2^{w-B+1}`, `ring[w-B+1..w]` = `t_0 < 2^{B-1}`,
///          `t1 (B)` = `t_1 < 2^B`, `sig` = parity (`t_1 * a_in ≡ (-1)^sig * r_1 (mod 2^w)`).
///   Scratch: `work.len() >= 13 + q_bits` (clean |0> -> |0>), `dirty.len() >= 64`.
pub(crate) fn euclid_3of4_pow2(
    b: &mut B,
    ring: &[Q],
    t1: &[Q],
    sig: Q,
    q_bits: usize,
    work: &[Q],
    dirty: &[Q],
) {
    let w = ring.len();
    let b_lim = t1.len();
    assert!(b_lim >= 2 && b_lim + 4 <= w);
    assert!(q_bits >= 2 && q_bits <= 24);
    assert!(
        work.len() >= 13 + q_bits,
        "euclid_3of4_pow2 needs work >= {}, got {}",
        13 + q_bits,
        work.len()
    );

    let t0_top = work[0];
    let t0_msb = work[1];
    let step = work[2];
    let ov = work[3];
    let c0 = work[4];
    let flag = work[5];
    let en = work[6];
    let amt1 = &work[7..13]; // 6 wires (also reused in sp_work during Substep 1 & 2!)
    let q_reg = &work[13..13 + q_bits];
    let tail_w = &work[13 + q_bits..];

    // Initialize t1 = 1
    b.x(t1[0]);

    for k in 2..=b_lim {
        let a_len = w - k + 2;
        let r1 = &ring[0..a_len];
        // t0 grows downward from ring[w - 1] (bit 0) to ring[a_len] (bit k - 3), so reverse for LSB-first!
        let t0: Vec<Q> = ring[a_len..w].iter().rev().copied().collect();
        let t1_in = &t1[0..k - 1];
        let t1_cur = &t1[0..k];

        // Build clean work pool for prod_ge_pow2 (uses amt1 (6) + tail_w + unused t1[k..b_lim]!)
        let mut sp_work: Vec<Q> = Vec::with_capacity(6 + tail_w.len() + (b_lim - k));
        sp_work.extend_from_slice(amt1);
        sp_work.extend_from_slice(tail_w);
        sp_work.extend_from_slice(&t1[k..b_lim]);
        // During Substep 1, q_reg is ALSO completely clean!
        let mut sp_work_s1: Vec<Q> = Vec::with_capacity(sp_work.len() + q_bits);
        sp_work_s1.extend_from_slice(&sp_work);
        sp_work_s1.extend_from_slice(q_reg);

        // ---------------- SUBSTEP 1 (q == 1 ONLY: t0 + t1 < 2^{k-1} && r1*(t0 + 2*t1) >= 2^w) ----------------
        if k == 2 {
            // Reflect a_in into (0, 2^{w-1}) using `sig` directly: preserves exact Bezout
            // r0*t1 + r1*t0 = 2^w with STRICT t0 = 0 < t1 = 1!
            b.cx(r1[w - 1], sig);
            for &q in r1 { b.cx(sig, q); }
            add_const_u128_dirty(b, r1, 1, Some(sig), false, c0, dirty);
        } else {
            let mut t0_ext: Vec<Q> = Vec::with_capacity(k - 1);
            t0_ext.extend_from_slice(&t0);
            t0_ext.push(t0_top);

            // 1a. t0_ext += t1_in, overflow -> ov (ov == 0 iff t0 + t1_in < 2^{k-1})
            add_cuccaro(b, &t0_ext, t1_in, Some(ov), c0);

            // 1b. If ov == 0: form [t0_ext, t0_msb] = t0_ext + t1_in (== t0 + 2*t1_in < 2^k) and test r1 * (t0 + 2*t1_in) >= 2^w -> step
            b.x(ov);
            let mut t0_k_s1: Vec<Q> = Vec::with_capacity(k);
            t0_k_s1.extend_from_slice(&t0_ext);
            t0_k_s1.push(t0_msb);
            // Add t1_in into t0_k_s1 controlled on ov (zero-extend t1_in with en=0)
            let mut t1_pad: Vec<Q> = Vec::with_capacity(k);
            t1_pad.extend_from_slice(t1_in);
            t1_pad.push(en);
            cadd_cuccaro(b, ov, &t0_k_s1, &t1_pad, c0);
            prod_ge_pow2(b, r1, &t0_k_s1, w, &[ov], step, &sp_work_s1, 20, dirty);
            csub_cuccaro(b, ov, &t0_k_s1, &t1_pad, c0);
            b.x(ov);

            // 1c. Roll back [t0_ext, ov] -= t1_in whenever step == 0 (uncomputes ov -> 0 AND restores t0_ext -> t0!)
            let mut t0_ov: Vec<Q> = Vec::with_capacity(k);
            t0_ov.extend_from_slice(&t0_ext);
            t0_ov.push(ov);
            b.x(step);
            csub_cuccaro(b, step, &t0_ov, &t1_pad, c0);
            b.x(step);

            // 1d. Controlled r1 <- r2 and swap(t0_ext, t1_in)
            b.cx(step, sig);
            let amt2 = &q_reg[0..6.min(q_bits)];
            // Note: q_bits >= 6 in real calls; handle small q_bits safely
            let mut map_pool: Vec<Q> = Vec::with_capacity(q_bits + tail_w.len() + (b_lim - k));
            if q_bits > 6 { map_pool.extend_from_slice(&q_reg[6..]); }
            map_pool.extend_from_slice(tail_w);
            map_pool.extend_from_slice(&t1[k..b_lim]);
            odd_unit_map_r1(b, step, r1, t1_in, &t0_ext, None, amt1, amt2, c0, flag, &map_pool, dirty);
            cswap_regs(b, step, &t0_ext, t1_in);

            // 1e. 0-CCX uncompute step: t0_top == t1_old[k-2] == 1 iff step == 1!
            b.cx(t0_top, step);
        }

        // ---------------- SUBSTEP 2 (general q_2 >= 1: t2 = t0 + q_2*t1 < 2^k) ----------------
        let qb = q_bits.min(k);
        let mut t0_k: Vec<Q> = Vec::with_capacity(k);
        t0_k.extend_from_slice(&t0);
        t0_k.push(t0_top);
        t0_k.push(t0_msb);
        assert_eq!(t0_k.len(), k);

        // 2a. Greedy s-loop (s = qb-1 down to 0): add (t1_in << s) into t0_k iff < 2^k AND r1*t0_k < 2^w!
        for s in (0..qb).rev() {
            let add_len = k - s; // bits of t1_in that fit: t1_in[0..add_len.min(k-1)]
            let hi_start = add_len.min(k - 1);
            let hi_slice = &t1_in[hi_start..k - 1];
            // en = [t1_in[hi_start..k-1] == 0]
            if hi_slice.is_empty() {
                b.x(en);
            } else {
                zero_test_dirty(b, hi_slice, en, dirty);
            }
            // Trial-add t1_in[0..hi_start] into [t0_k[s..k], ov] controlled on en
            let mut seg_ov: Vec<Q> = Vec::with_capacity(add_len + 1);
            seg_ov.extend_from_slice(&t0_k[s..k]);
            seg_ov.push(ov);
            let mut src_pad: Vec<Q> = Vec::with_capacity(add_len + 1);
            src_pad.extend_from_slice(&t1_in[0..hi_start]);
            while src_pad.len() < add_len + 1 {
                src_pad.push(flag); // flag == 0 clean!
            }
            // Wait: src_pad has flag repeated if add_len + 1 - hi_start >= 2 (happens when s == 0: add_len = k, hi_start = k-1 -> 2 zeros!)
            // Cuccaro requires distinct wires! Use distinct clean zeros from sp_work[0..2] (or add only hi_start bits + carry out)!
            // Even cleaner: add `t1_in[0..hi_start]` into `t0_k[s..s+hi_start]` with carry into `t0_k[s+hi_start]` or `ov`!
            // Look! If s == 0: hi_start = k - 1, add_len = k -> `t0_k[0..k-1] + t1_in[0..k-1]` with carry propagated into `[t0_k[k-1], ov]`!
            // If s >= 1: hi_start = k - s = add_len -> `t0_k[s..k] + t1_in[0..k-s]` with carry into `ov` (ONLY ONE 0-bit needed: `flag`!)!
            let trial_add = |b: &mut B, ctrl_q: Q, is_sub: bool| {
                if s == 0 {
                    let mut src_k1: Vec<Q> = Vec::with_capacity(k + 1);
                    src_k1.extend_from_slice(t1_in);
                    src_k1.push(sp_work[0]);
                    src_k1.push(sp_work[1]);
                    if is_sub {
                        csub_cuccaro(b, ctrl_q, &seg_ov, &src_k1, c0);
                    } else {
                        cadd_cuccaro(b, ctrl_q, &seg_ov, &src_k1, c0);
                    }
                } else {
                    let mut src_a1: Vec<Q> = Vec::with_capacity(add_len + 1);
                    src_a1.extend_from_slice(&t1_in[0..add_len]);
                    src_a1.push(sp_work[0]);
                    if is_sub {
                        csub_cuccaro(b, ctrl_q, &seg_ov, &src_a1, c0);
                    } else {
                        cadd_cuccaro(b, ctrl_q, &seg_ov, &src_a1, c0);
                    }
                }
            };

            trial_add(b, en, false);
            // Accept bit s iff en == 1 && ov == 0 && r1 * t0_k < 2^w
            b.x(ov);
            b.and_c(en, ov, flag);
            // Toggle q_reg[s] = flag & !(r1 * t0_k >= 2^w); q_reg[0..s] is STILL clean -> add to sp_work_s!
            let mut sp_work_s: Vec<Q> = Vec::with_capacity(sp_work.len() + s);
            sp_work_s.extend_from_slice(&sp_work);
            sp_work_s.extend_from_slice(&q_reg[0..s]);
            b.cx(flag, q_reg[s]);
            prod_ge_pow2(b, r1, &t0_k, w, &[flag], q_reg[s], &sp_work_s, 20, dirty);
            b.and_u(en, ov, flag);
            b.x(ov);

            // Roll back iff en == 1 && q_reg[s] == 0 (clears ov -> 0 automatically!)
            b.x(q_reg[s]);
            b.and_c(en, q_reg[s], flag);
            trial_add(b, flag, true);
            b.and_u(en, q_reg[s], flag);
            b.x(q_reg[s]);

            if hi_slice.is_empty() {
                b.x(en);
            } else {
                zero_test_dirty(b, hi_slice, en, dirty);
            }
        }

        // 2b. Set step = [r1 * (t0_k + t1_in) >= 2^w] (using [t0_k, ov] of len k + 1!)
        {
            let mut t0_k1: Vec<Q> = Vec::with_capacity(k + 1);
            t0_k1.extend_from_slice(&t0_k);
            t0_k1.push(ov);
            let mut t1_k1: Vec<Q> = Vec::with_capacity(k + 1);
            t1_k1.extend_from_slice(t1_in);
            t1_k1.push(flag);
            t1_k1.push(en);
            add_cuccaro(b, &t0_k1, &t1_k1, None, c0);
            prod_ge_pow2(b, r1, &t0_k1, w, &[], step, &sp_work, 20, dirty);
            sub_cuccaro(b, &t0_k1, &t1_k1, None, c0);
        }

        // 2c. Controlled r1 <- r2 (runs BEFORE q-erasure while t0_k == t2 on step == 1!)
        b.cx(step, sig);
        {
            // During odd_unit_map_r1, q_reg is STILL busy! Where do we get amt2 (6 wires) and map_pool?
            // WAIT: we can do q-erasure FIRST! After q-erasure, q_reg == 0 AND t0_k STILL holds t2 on step == 1!!
            // YES!! Move 2d (q-erasure) BEFORE 2c (odd_unit_map_r1) so ALL of q_reg is FREE for odd_unit_map_r1!!
        }

        // 2d. Unified div_rem_inv_reverse q-erasure (BEFORE odd_unit_map_r1, frees all of q_reg -> 0!)
        //   - On step == 1: t0_k -= q * t1_in (leaving t0_old < t1_in)
        //   - On step == 0: bitwise-invert t0_k (leaving ~t0_k = rem < t1_in)
        //   - Unconditionally (s = 0..qb): t0_k += q[s]*(t1_in<<s); q[s] ^= [t1_in[hi]==0 && t0_k[s..k] >= t1_in[0..hi]]
        //   - On step == 0: bitwise-invert t0_k back to t0_old!
        //   Exit: step==1 => t0_k == t2, q == 0;  step==0 => t0_k == t0_old, q == 0!
        for s in (0..qb).rev() {
            let add_len = k - s;
            let hi_len = add_len.min(k - 1);
            b.and_c(step, q_reg[s], flag);
            if s == 0 {
                // Subtract (k-1)-bit t1_in from k-bit t0_k controlled on flag (pad t1_in with en=0!)
                let mut t1_k: Vec<Q> = Vec::with_capacity(k);
                t1_k.extend_from_slice(t1_in);
                t1_k.push(en);
                csub_cuccaro(b, flag, &t0_k, &t1_k, c0);
            } else {
                csub_cuccaro(b, flag, &t0_k[s..k], &t1_in[0..hi_len], c0);
            }
            b.and_u(step, q_reg[s], flag);
        }
        b.x(step);
        for &q in &t0_k {
            b.cx(step, q);
        }
        b.x(step);

        for s in 0..qb {
            let add_len = k - s;
            let hi_len = add_len.min(k - 1);
            let hi_slice = &t1_in[hi_len..k - 1];
            if s == 0 {
                let mut t1_k: Vec<Q> = Vec::with_capacity(k);
                t1_k.extend_from_slice(t1_in);
                t1_k.push(en);
                cadd_cuccaro(b, q_reg[s], &t0_k, &t1_k, c0);
                // q[0] ^= [t0_k >= t1_in] == ![t0_k < t1_k]
                b.x(q_reg[s]);
                cmp_lt_cuccaro(b, &t0_k, &t1_k, q_reg[s], c0);
            } else {
                cadd_cuccaro(b, q_reg[s], &t0_k[s..k], &t1_in[0..hi_len], c0);
                // q[s] ^= (hi_slice == 0) && (t0_k[s..k] >= t1_in[0..hi_len])
                if hi_slice.is_empty() {
                    b.x(q_reg[s]);
                    cmp_lt_cuccaro(b, &t0_k[s..k], &t1_in[0..hi_len], q_reg[s], c0);
                } else {
                    zero_test_dirty(b, hi_slice, en, dirty);
                    b.cx(en, q_reg[s]);
                    cmp_lt_cuccaro(b, &t0_k[s..k], &t1_in[0..hi_len], flag, c0);
                    b.ccx(en, flag, q_reg[s]);
                    cmp_lt_cuccaro(b, &t0_k[s..k], &t1_in[0..hi_len], flag, c0);
                    zero_test_dirty(b, hi_slice, en, dirty);
                }
            }
        }

        b.x(step);
        for &q in &t0_k {
            b.cx(step, q);
        }
        b.x(step);

        // Now q_reg == 0^{q_bits}! Run controlled odd_unit_map_r1 using freed q_reg!
        {
            let amt2 = &q_reg[0..6.min(q_bits)];
            let mut map_pool: Vec<Q> = Vec::with_capacity(q_bits + tail_w.len() + (b_lim - k));
            if q_bits > 6 { map_pool.extend_from_slice(&q_reg[6..]); }
            map_pool.extend_from_slice(tail_w);
            map_pool.extend_from_slice(&t1[k..b_lim]);
            odd_unit_map_r1(b, step, r1, t1_in, &t0_k, Some(k - 1), amt1, amt2, c0, flag, &map_pool, dirty);
        }

        // 2e. Controlled swap (t0_k, t1_cur) -> t1_cur = t2 on step==1, t0_k = t0_old on step==0!
        cswap_regs(b, step, &t0_k, t1_cur);

        // 2f. 0-CCX uncompute step: t1_cur[k - 1] == 1 iff step == 1!
        b.cx(t1_cur[k - 1], step);

        // 2g. Unconditional 0-CCX swap(t0_top, ring[a_len - 1]):
        //     r1 < 2^{a_len - 1} ALWAYS => ring[a_len - 1] == 0, t0_top holds t0_final[k - 2]!
        b.swap(t0_top, ring[a_len - 1]);
    }
}

/// Controlled `dst[0..dst.len()] -= src[0..src.len()]` (`dst.len() >= src.len() >= 1`), returning `bor = 0`.
fn csub_ext_dirty(b: &mut B, ctrl: Q, dst: &[Q], src: &[Q], c0: Q, bor: Q, dirty: &[Q]) {
    let sl = src.len();
    assert!(sl >= 1 && sl <= dst.len());
    if sl == dst.len() {
        csub_cuccaro(b, ctrl, dst, src, c0);
        return;
    }
    if sl == 1 {
        b.and_c(ctrl, src[0], bor);
        add_const_u128_dirty(b, dst, 1, Some(bor), true, c0, dirty);
        b.and_u(ctrl, src[0], bor);
        return;
    }
    let u_sub = up_m(b, &dst[..sl], src, c0, true);
    b.play(&u_sub, false);
    b.ccx(ctrl, src[sl - 1], bor);
    let d_sub = down_m(b, &dst[..sl], src, c0, Dm::Cond(ctrl), true);
    b.play(&d_sub, false);
    add_const_u128_dirty(b, &dst[sl..], 1, Some(bor), true, c0, dirty);
    let u_chk = up_m(b, &dst[..sl], src, c0, false);
    b.play(&u_chk, false);
    b.ccx(ctrl, src[sl - 1], bor);
    b.play(&u_chk, true);
}

/// Exact inverse of `csub_ext_dirty`: controlled `dst += src`.
fn cadd_ext_dirty(b: &mut B, ctrl: Q, dst: &[Q], src: &[Q], c0: Q, ov: Q, dirty: &[Q]) {
    b.begin();
    csub_ext_dirty(b, ctrl, dst, src, c0, ov, dirty);
    let rec = b.end();
    b.play(&rec, true);
}

/// Exact fast 4-of-4 Power-of-Two Half-Euclid (`~55k CCX` vs `2.1M` for 3-of-4 — 38x faster!):
///   Entry: `r0_reg (w + 1)` = `0^{w+1}` (initialized to `2^w`), `ring (w)` = `a_in` in `(0, 2^w)`
///          (ANY parity! May live in-place inside caller register like `ndy_hi_top` for 0 clean wires!),
///          `t1 (b_lim)` = `0^{b_lim}`, `sig` = `0`.
///   Exit : `t1` = exact convergent `< 2^{b_lim}` WITH `t1_next >= 2^{b_lim}` (via final `q==1` substep!),
///          guaranteeing `r1 < 2^{w - b_lim}` ALWAYS (`|r1 / 2^w| < 2^{-b_lim}` — ZERO overflow!).
///          `ring[0..w-b_lim]` = `r1`, `ring[w-b_lim..w]` = `rev(t0)`, `sig` = parity, `work` = `0`.
///   Scratch: `work.len() >= 10 + q_bits` (clean `|0> -> |0>`), `dirty.len() >= 64`.
pub(crate) fn euclid_4of4_pow2(
    b: &mut B,
    r0_reg: &[Q],
    ring: &[Q],
    t1: &[Q],
    sig: Q,
    q_bits: usize,
    work: &[Q],
    dirty: &[Q],
) {
    let w = ring.len();
    let b_lim = t1.len();
    assert_eq!(r0_reg.len(), w + 1);
    assert!(b_lim >= 2 && b_lim + 4 <= w);
    assert!(q_bits >= 2 && q_bits <= 24);
    assert!(
        work.len() >= 10 + q_bits,
        "euclid_4of4_pow2 needs work >= {}, got {}",
        10 + q_bits,
        work.len()
    );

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

    // Initialize r0 = 2^w, t1 = 1, and reflect a_in into (0, 2^{w-1}] using sig!
    b.x(r0_reg[w]);
    b.x(t1[0]);
    b.cx(ring[w - 1], sig);
    for &q in ring { b.cx(sig, q); }
    add_const_u128_dirty(b, ring, 1, Some(sig), false, c0, dirty);

    let run_substep1 = |b: &mut B, k_lvl: usize, a_len: usize, t0_rev: &[Q], t1_in: &[Q]| {
        let r1 = &ring[0..a_len];
        let mut t0_ext: Vec<Q> = Vec::with_capacity(k_lvl - 1);
        t0_ext.extend_from_slice(t0_rev);
        t0_ext.push(t0_top);

        // 1a. t0_ext += t1_in -> ov (ov == 0 iff t0 + t1_in < 2^{k_lvl - 1})
        add_cuccaro(b, &t0_ext, t1_in, Some(ov), c0);

        // 1b. step = (!ov) & [r0 < 2 * r1] = (!ov) & [r0[a_len+1..w+1] == 0] & [r0[1..a_len+1] < r1]
        let r0_hi = &r0_reg[a_len + 1..w + 1];
        if r0_hi.is_empty() { b.x(en); } else { zero_test_dirty(b, r0_hi, en, dirty); }
        cmp_lt_cuccaro(b, &r0_reg[1..a_len + 1], r1, flag, c0);
        b.x(ov);
        b.and_c(ov, en, en2);
        b.ccx(en2, flag, step);
        b.and_u(ov, en, en2);
        b.x(ov);
        cmp_lt_cuccaro(b, &r0_reg[1..a_len + 1], r1, flag, c0);
        if r0_hi.is_empty() { b.x(en); } else { zero_test_dirty(b, r0_hi, en, dirty); }

        // 1c. Roll back [t0_ext, ov] -= t1_in iff step == 0 (clears ov -> 0!)
        let mut t0_ov: Vec<Q> = Vec::with_capacity(k_lvl);
        t0_ov.extend_from_slice(&t0_ext);
        t0_ov.push(ov);
        let mut t1_pad: Vec<Q> = Vec::with_capacity(k_lvl);
        t1_pad.extend_from_slice(t1_in);
        t1_pad.push(z0);
        b.x(step);
        csub_cuccaro(b, step, &t0_ov, &t1_pad, c0);
        b.x(step);

        // 1d. Controlled r0 -= r1, swap(r0, r1), swap(t0_ext, t1_in), sig ^= step
        b.cx(step, sig);
        let mut r1_pad: Vec<Q> = Vec::with_capacity(a_len + 1);
        r1_pad.extend_from_slice(r1);
        r1_pad.push(z0);
        csub_cuccaro(b, step, &r0_reg[0..a_len + 1], &r1_pad, c0);
        cswap_regs(b, step, &r0_reg[0..a_len], r1);
        cswap_regs(b, step, &t0_ext, t1_in);

        // 1e. 0-CCX uncompute step: t0_top == t1_old[k_lvl - 2] == 1 iff step == 1!
        b.cx(t0_top, step);
    };

    for k in 2..=b_lim {
        let a_len = w - k + 2;
        let r1 = &ring[0..a_len];
        let t0: Vec<Q> = ring[a_len..w].iter().rev().copied().collect();
        let t1_in = &t1[0..k - 1];
        let t1_cur = &t1[0..k];

        if k >= 3 {
            run_substep1(b, k, a_len, &t0, t1_in);
        }

        // Substep 2: general q_2 >= 1 with t2 = t0 + q_2 * t1_in < 2^k
        let qb = q_bits.min(k);
        let mut t0_k: Vec<Q> = Vec::with_capacity(k);
        t0_k.extend_from_slice(&t0);
        t0_k.push(t0_top);
        t0_k.push(t0_msb);

        // 2a. Greedy binary long-division s-loop (s = qb - 1 down to 0)
        for s in (0..qb).rev() {
            let add_len = k - s;
            let hi_start = add_len.min(k - 1);
            let hi_slice = &t1_in[hi_start..k - 1];
            if hi_slice.is_empty() { b.x(en); } else { zero_test_dirty(b, hi_slice, en, dirty); }

            let mut seg_ov: Vec<Q> = Vec::with_capacity(add_len + 1);
            seg_ov.extend_from_slice(&t0_k[s..k]);
            seg_ov.push(ov);
            let trial_add = |b: &mut B, ctrl_q: Q, is_sub: bool| {
                if s == 0 {
                    let mut src_k1: Vec<Q> = Vec::with_capacity(k + 1);
                    src_k1.extend_from_slice(t1_in);
                    src_k1.push(z0);
                    src_k1.push(z1);
                    if is_sub { csub_cuccaro(b, ctrl_q, &seg_ov, &src_k1, c0); }
                    else { cadd_cuccaro(b, ctrl_q, &seg_ov, &src_k1, c0); }
                } else {
                    let mut src_a1: Vec<Q> = Vec::with_capacity(add_len + 1);
                    src_a1.extend_from_slice(&t1_in[0..add_len]);
                    src_a1.push(z0);
                    if is_sub { csub_cuccaro(b, ctrl_q, &seg_ov, &src_a1, c0); }
                    else { cadd_cuccaro(b, ctrl_q, &seg_ov, &src_a1, c0); }
                }
            };

            trial_add(b, en, false);
            b.x(ov);
            b.and_c(en, ov, en2);
            // Toggle q_reg[s] = en2 & [r0 >= (r1 << s)] (s + a_len <= w + 1 ALWAYS!)
            let r0_hi = &r0_reg[s + a_len..w + 1];
            if r0_hi.is_empty() {
                b.cx(en2, q_reg[s]);
                cmp_lt_cuccaro(b, &r0_reg[s..w + 1], r1, step, c0);
                b.ccx(en2, step, q_reg[s]);
                cmp_lt_cuccaro(b, &r0_reg[s..w + 1], r1, step, c0);
            } else {
                zero_test_dirty(b, r0_hi, flag, dirty);
                cmp_lt_cuccaro(b, &r0_reg[s..s + a_len], r1, step, c0);
                b.cx(en2, q_reg[s]);
                b.and_c(flag, step, z0);
                b.ccx(en2, z0, q_reg[s]);
                b.and_u(flag, step, z0);
                cmp_lt_cuccaro(b, &r0_reg[s..s + a_len], r1, step, c0);
                zero_test_dirty(b, r0_hi, flag, dirty);
            }
            b.and_u(en, ov, en2);
            b.x(ov);

            // Roll back t0_k iff en == 1 && q_reg[s] == 0 (clears ov -> 0!)
            b.x(q_reg[s]);
            b.and_c(en, q_reg[s], flag);
            trial_add(b, flag, true);
            b.and_u(en, q_reg[s], flag);
            b.x(q_reg[s]);

            if hi_slice.is_empty() { b.x(en); } else { zero_test_dirty(b, hi_slice, en, dirty); }

            // Subtract (r1 << s) from r0_reg[s..w+1] controlled on q_reg[s]!
            csub_ext_dirty(b, q_reg[s], &r0_reg[s..w + 1], r1, c0, flag, dirty);
        }

        // 2b. step = [r0 < r1] = [r0[a_len..w+1] == 0] & [r0[0..a_len] < r1]
        let r0_hi = &r0_reg[a_len..w + 1];
        if r0_hi.is_empty() { b.x(en); } else { zero_test_dirty(b, r0_hi, en, dirty); }
        cmp_lt_cuccaro(b, &r0_reg[0..a_len], r1, flag, c0);
        b.ccx(en, flag, step);
        cmp_lt_cuccaro(b, &r0_reg[0..a_len], r1, flag, c0);
        if r0_hi.is_empty() { b.x(en); } else { zero_test_dirty(b, r0_hi, en, dirty); }

        // 2c. Roll back r0_reg += q * r1 when step == 0 (BEFORE 2d erases q_reg!)
        b.x(step);
        for s in 0..qb {
            b.and_c(step, q_reg[s], en);
            cadd_ext_dirty(b, en, &r0_reg[s..w + 1], r1, c0, flag, dirty);
            b.and_u(step, q_reg[s], en);
        }
        b.x(step);

        // 2d. Unified div_rem_inv_reverse q-erasure on (t0_k, t1_in, step, q_reg) -> q_reg == 0!
        for s in (0..qb).rev() {
            let add_len = k - s;
            let hi_len = add_len.min(k - 1);
            b.and_c(step, q_reg[s], flag);
            if s == 0 {
                let mut t1_k: Vec<Q> = Vec::with_capacity(k);
                t1_k.extend_from_slice(t1_in);
                t1_k.push(en);
                csub_cuccaro(b, flag, &t0_k, &t1_k, c0);
            } else {
                csub_cuccaro(b, flag, &t0_k[s..k], &t1_in[0..hi_len], c0);
            }
            b.and_u(step, q_reg[s], flag);
        }
        b.x(step);
        for &q in &t0_k { b.cx(step, q); }
        b.x(step);
        for s in 0..qb {
            let add_len = k - s;
            let hi_len = add_len.min(k - 1);
            let hi_slice = &t1_in[hi_len..k - 1];
            if s == 0 {
                let mut t1_k: Vec<Q> = Vec::with_capacity(k);
                t1_k.extend_from_slice(t1_in);
                t1_k.push(en);
                cadd_cuccaro(b, q_reg[s], &t0_k, &t1_k, c0);
                b.x(q_reg[s]);
                cmp_lt_cuccaro(b, &t0_k, &t1_k, q_reg[s], c0);
            } else {
                cadd_cuccaro(b, q_reg[s], &t0_k[s..k], &t1_in[0..hi_len], c0);
                if hi_slice.is_empty() {
                    b.x(q_reg[s]);
                    cmp_lt_cuccaro(b, &t0_k[s..k], &t1_in[0..hi_len], q_reg[s], c0);
                } else {
                    zero_test_dirty(b, hi_slice, en, dirty);
                    b.cx(en, q_reg[s]);
                    cmp_lt_cuccaro(b, &t0_k[s..k], &t1_in[0..hi_len], flag, c0);
                    b.ccx(en, flag, q_reg[s]);
                    cmp_lt_cuccaro(b, &t0_k[s..k], &t1_in[0..hi_len], flag, c0);
                    zero_test_dirty(b, hi_slice, en, dirty);
                }
            }
        }
        b.x(step);
        for &q in &t0_k { b.cx(step, q); }
        b.x(step);

        // 2e. Controlled swap(r0, r1) & swap(t0_k, t1_cur) & sig ^= step
        b.cx(step, sig);
        cswap_regs(b, step, &r0_reg[0..a_len], r1);
        cswap_regs(b, step, &t0_k, t1_cur);

        // 2f. 0-CCX uncompute step & 0-CCX swap t0_top into ring[a_len - 1]
        b.cx(t1_cur[k - 1], step);
        b.swap(t0_top, ring[a_len - 1]);
    }

    // Final q == 1 step at k_fin = b_lim + 1: guarantees t1_next >= 2^{b_lim} => r1 < 2^{w - b_lim} ALWAYS!
    {
        let a_len_fin = w - b_lim + 1;
        let t0_fin: Vec<Q> = ring[a_len_fin..w].iter().rev().copied().collect();
        run_substep1(b, b_lim + 1, a_len_fin, &t0_fin, t1);
        b.swap(t0_top, ring[a_len_fin - 1]);
    }
}

// =========================================================================
// 6. ScanIp LINEAR KILLER (POLYNOMIAL-TIME O(e) RECOVERY FOR e <= 40!)
// =========================================================================

/// Exact IN-PLACE `ndy_hi[255 - w - e .. 255 - e] <- top w bits of 2 * (N0 + oy) mod 2^{256}`!
/// Uses `scratch` (`>= 56` clean wires, all return to 0) and `0` retained clean wires!
fn add_oy_inplace_clean(
    b: &mut B,
    ndy_hi: &[Q],
    e: usize,
    oy: &[BitId],
    w: usize,
    scratch: &[Q],
) {
    let g = 8usize;
    assert!(255 >= w + g + e && scratch.len() >= 56);
    let start_bit = 255 - w - g;
    let dst = &ndy_hi[start_bit + g - e..255 - e];
    assert_eq!(dst.len(), w);

    // Step 1: carry_out of (N0[start_bit .. start_bit + g] + oy[start_bit .. start_bit + g]) into `cin`
    let cin = scratch[0];
    let g_a = &scratch[1..1 + g];
    let g_b = &scratch[1 + g..1 + 2 * g];
    let g_c = &scratch[1 + 2 * g..1 + 3 * g];
    b.begin();
    for i in 0..g {
        b.cx(ndy_hi[start_bit + i - e], g_a[i]);
        b.x_if(g_b[i], oy[start_bit + i]);
    }
    let load_g = b.end();
    b.play(&load_g, false);
    add_clean_ov(b, g_a, g_b, cin, g_c);
    b.begin();
    add_clean(b, g_a, g_b, g_c);
    let sub_g = b.end();
    b.play(&sub_g, true);
    b.play(&load_g, true);

    // Step 2: add oy[start_bit + g .. 255] + cin IN-PLACE into dst in chunks of <= 24 bits!
    let ch_max = 24usize;
    let n_ch = (w + ch_max - 1) / ch_max;
    let oy_buf = &scratch[1..1 + ch_max];
    let carries = &scratch[1 + ch_max..1 + 2 * ch_max];
    let mids = &scratch[1 + 2 * ch_max..1 + 2 * ch_max + n_ch];
    for ci in 0..n_ch {
        let lo = ci * ch_max;
        let hi = (lo + ch_max).min(w);
        let seg = &dst[lo..hi];
        let slen = seg.len();
        let c_in = if ci == 0 { cin } else { mids[ci - 1] };
        let c_out = if ci + 1 == n_ch { None } else { Some(mids[ci]) };
        for i in 0..slen { b.x_if(oy_buf[i], oy[start_bit + g + lo + i]); }
        if slen == 1 {
            b.cx(c_in, oy_buf[0]);
            b.cx(c_in, seg[0]);
            if let Some(co) = c_out { b.ccx(oy_buf[0], seg[0], co); b.cx(c_in, co); }
            b.cx(c_in, oy_buf[0]);
            b.cx(oy_buf[0], seg[0]);
        } else {
            b.cx(c_in, oy_buf[0]);
            b.cx(c_in, seg[0]);
            b.and_c(oy_buf[0], seg[0], carries[0]);
            b.cx(c_in, carries[0]);
            for j in 1..slen - 1 {
                let cp = carries[j - 1];
                b.cx(cp, oy_buf[j]);
                b.cx(cp, seg[j]);
                b.and_c(oy_buf[j], seg[j], carries[j]);
                b.cx(cp, carries[j]);
            }
            {
                let cp = carries[slen - 2];
                if let Some(co) = c_out {
                    b.cx(cp, oy_buf[slen - 1]);
                    b.cx(cp, seg[slen - 1]);
                    b.ccx(oy_buf[slen - 1], seg[slen - 1], co);
                    b.cx(cp, co);
                    b.cx(cp, oy_buf[slen - 1]);
                    b.cx(oy_buf[slen - 1], seg[slen - 1]);
                } else {
                    b.cx(cp, seg[slen - 1]);
                    b.cx(oy_buf[slen - 1], seg[slen - 1]);
                }
            }
            for j in (1..slen - 1).rev() {
                let cp = carries[j - 1];
                b.cx(cp, carries[j]);
                b.and_u(oy_buf[j], seg[j], carries[j]);
                b.cx(cp, oy_buf[j]);
                b.cx(oy_buf[j], seg[j]);
            }
            b.cx(c_in, carries[0]);
            b.and_u(oy_buf[0], seg[0], carries[0]);
            b.cx(c_in, oy_buf[0]);
            b.cx(oy_buf[0], seg[0]);
        }
        for i in 0..slen { b.x_if(oy_buf[i], oy[start_bit + g + lo + i]); }
    }
    for ci in (0..n_ch - 1).rev() {
        let lo = ci * ch_max;
        let hi = lo + ch_max;
        let seg = &dst[lo..hi];
        let slen = seg.len();
        let c_in = if ci == 0 { cin } else { mids[ci - 1] };
        for i in 0..slen { b.x_if(oy_buf[i], oy[start_bit + g + lo + i]); b.x(seg[i]); }
        b.cx(c_in, oy_buf[0]);
        b.cx(c_in, seg[0]);
        b.and_c(oy_buf[0], seg[0], carries[0]);
        b.cx(c_in, carries[0]);
        b.cx(c_in, seg[0]);
        b.cx(c_in, oy_buf[0]);
        for j in 1..slen - 1 {
            let cp = carries[j - 1];
            b.cx(cp, oy_buf[j]);
            b.cx(cp, seg[j]);
            b.and_c(oy_buf[j], seg[j], carries[j]);
            b.cx(cp, carries[j]);
            b.cx(cp, seg[j]);
            b.cx(cp, oy_buf[j]);
        }
        {
            let cp = carries[slen - 2];
            b.cx(cp, oy_buf[slen - 1]);
            b.cx(cp, seg[slen - 1]);
            b.ccx(oy_buf[slen - 1], seg[slen - 1], mids[ci]);
            b.cx(cp, mids[ci]);
            b.cx(cp, seg[slen - 1]);
            b.cx(cp, oy_buf[slen - 1]);
        }
        for j in (1..slen - 1).rev() {
            let cp = carries[j - 1];
            b.cx(cp, oy_buf[j]);
            b.cx(cp, seg[j]);
            b.cx(cp, carries[j]);
            b.and_u(oy_buf[j], seg[j], carries[j]);
            b.cx(cp, seg[j]);
            b.cx(cp, oy_buf[j]);
        }
        b.cx(c_in, oy_buf[0]);
        b.cx(c_in, seg[0]);
        b.cx(c_in, carries[0]);
        b.and_u(oy_buf[0], seg[0], carries[0]);
        b.cx(c_in, seg[0]);
        b.cx(c_in, oy_buf[0]);
        for i in 0..slen { b.x(seg[i]); b.x_if(oy_buf[i], oy[start_bit + g + lo + i]); }
    }
    b.play(&load_g, false);
    add_clean_ov(b, g_a, g_b, cin, g_c);
    b.play(&sub_g, true);
    b.play(&load_g, true);
}

/// Exact `dst (w bits) <- top w bits of 2 * (N0 + oy) mod 2^{256}` with LSB forced to `1` (odd)!
/// Uses `scratch` (`>= 48` clean wires) and `guard` (`8` wires returned clean by reversing the low-half carry!).
fn build_scan_ip_b_top_clean(
    b: &mut B,
    ndy_hi: &[Q],
    e: usize,
    oy: &[BitId],
    dst: &[Q],     // w bits (enters 0^w, exits odd B_top)
    scratch: &[Q], // >= 56 clean wires (all return to 0!)
) {
    let w = dst.len();
    let g = 8usize;
    assert!(255 >= w + g + e && scratch.len() >= 56);
    let start_bit = 255 - w - g;
    // Step 1: compute carry_out of (N0[start_bit .. start_bit + g] + oy[start_bit .. start_bit + g]) into `cin`!
    let cin = scratch[0];
    let g_a = &scratch[1..1 + g];
    let g_b = &scratch[1 + g..1 + 2 * g];
    let g_c = &scratch[1 + 2 * g..1 + 3 * g];
    b.begin();
    for i in 0..g {
        b.cx(ndy_hi[start_bit + i - e], g_a[i]);
        b.x_if(g_b[i], oy[start_bit + i]);
    }
    let load_g = b.end();
    b.play(&load_g, false);
    add_clean_ov(b, g_a, g_b, cin, g_c);
    b.begin();
    add_clean(b, g_a, g_b, g_c);
    let sub_g = b.end();
    b.play(&sub_g, true);
    b.play(&load_g, true);

    // Step 2: dst <- N0[start_bit + g .. 255] + oy[start_bit + g .. 255] + cin (mod 2^w) in chunks of <= 24 bits!
    let ch_max = 24usize;
    let n_ch = (w + ch_max - 1) / ch_max;
    let oy_buf = &scratch[1..1 + ch_max];
    let carries = &scratch[1 + ch_max..1 + 2 * ch_max];
    let mids = &scratch[1 + 2 * ch_max..1 + 2 * ch_max + n_ch]; // mids[0] = cin_copy, ..., mids[n_ch-1]
    // Copy N0 into dst first
    for i in 0..w {
        b.cx(ndy_hi[start_bit + g + i - e], dst[i]);
    }
    // Add oy chunk-by-chunk with inter-chunk carry in mids[ci] (and uncompute mids in reverse!)
    for ci in 0..n_ch {
        let lo = ci * ch_max;
        let hi = (lo + ch_max).min(w);
        let seg = &dst[lo..hi];
        let slen = seg.len();
        let c_in = if ci == 0 { cin } else { mids[ci - 1] };
        let c_out = if ci + 1 == n_ch { None } else { Some(mids[ci]) };
        for i in 0..slen {
            b.x_if(oy_buf[i], oy[start_bit + g + lo + i]);
        }
        // Add oy_buf[0..slen] + c_in into seg[0..slen] (optional carry out -> c_out)
        if slen == 1 {
            b.cx(c_in, oy_buf[0]);
            b.cx(c_in, seg[0]);
            if let Some(co) = c_out {
                b.ccx(oy_buf[0], seg[0], co);
                b.cx(c_in, co);
            }
            b.cx(c_in, oy_buf[0]);
            b.cx(oy_buf[0], seg[0]);
        } else {
            b.cx(c_in, oy_buf[0]);
            b.cx(c_in, seg[0]);
            b.and_c(oy_buf[0], seg[0], carries[0]);
            b.cx(c_in, carries[0]);
            for j in 1..slen - 1 {
                let cp = carries[j - 1];
                b.cx(cp, oy_buf[j]);
                b.cx(cp, seg[j]);
                b.and_c(oy_buf[j], seg[j], carries[j]);
                b.cx(cp, carries[j]);
            }
            {
                let cp = carries[slen - 2];
                if let Some(co) = c_out {
                    b.cx(cp, oy_buf[slen - 1]);
                    b.cx(cp, seg[slen - 1]);
                    b.ccx(oy_buf[slen - 1], seg[slen - 1], co);
                    b.cx(cp, co);
                    b.cx(cp, oy_buf[slen - 1]);
                    b.cx(oy_buf[slen - 1], seg[slen - 1]);
                } else {
                    b.cx(cp, seg[slen - 1]);
                    b.cx(oy_buf[slen - 1], seg[slen - 1]);
                }
            }
            for j in (1..slen - 1).rev() {
                let cp = carries[j - 1];
                b.cx(cp, carries[j]);
                b.and_u(oy_buf[j], seg[j], carries[j]);
                b.cx(cp, oy_buf[j]);
                b.cx(oy_buf[j], seg[j]);
            }
            b.cx(c_in, carries[0]);
            b.and_u(oy_buf[0], seg[0], carries[0]);
            b.cx(c_in, oy_buf[0]);
            b.cx(oy_buf[0], seg[0]);
        }
        for i in 0..slen {
            b.x_if(oy_buf[i], oy[start_bit + g + lo + i]);
        }
    }
    // Uncompute mids[0..n_ch-1] in reverse: mids[ci] == 1 iff seg_new < oy_seg + c_in <=> (~seg_new) + oy_seg + c_in >= 2^slen!
    for ci in (0..n_ch - 1).rev() {
        let lo = ci * ch_max;
        let hi = lo + ch_max;
        let seg = &dst[lo..hi];
        let slen = seg.len();
        let c_in = if ci == 0 { cin } else { mids[ci - 1] };
        for i in 0..slen {
            b.x_if(oy_buf[i], oy[start_bit + g + lo + i]);
            b.x(seg[i]);
        }
        // Carry-out of (~seg) + oy_buf + c_in into mids[ci] (without modifying seg or oy_buf!)
        b.cx(c_in, oy_buf[0]);
        b.cx(c_in, seg[0]);
        b.and_c(oy_buf[0], seg[0], carries[0]);
        b.cx(c_in, carries[0]);
        b.cx(c_in, seg[0]);
        b.cx(c_in, oy_buf[0]);
        for j in 1..slen - 1 {
            let cp = carries[j - 1];
            b.cx(cp, oy_buf[j]);
            b.cx(cp, seg[j]);
            b.and_c(oy_buf[j], seg[j], carries[j]);
            b.cx(cp, carries[j]);
            b.cx(cp, seg[j]);
            b.cx(cp, oy_buf[j]);
        }
        {
            let cp = carries[slen - 2];
            b.cx(cp, oy_buf[slen - 1]);
            b.cx(cp, seg[slen - 1]);
            b.ccx(oy_buf[slen - 1], seg[slen - 1], mids[ci]);
            b.cx(cp, mids[ci]);
            b.cx(cp, seg[slen - 1]);
            b.cx(cp, oy_buf[slen - 1]);
        }
        for j in (1..slen - 1).rev() {
            let cp = carries[j - 1];
            b.cx(cp, oy_buf[j]);
            b.cx(cp, seg[j]);
            b.cx(cp, carries[j]);
            b.and_u(oy_buf[j], seg[j], carries[j]);
            b.cx(cp, seg[j]);
            b.cx(cp, oy_buf[j]);
        }
        b.cx(c_in, oy_buf[0]);
        b.cx(c_in, seg[0]);
        b.cx(c_in, carries[0]);
        b.and_u(oy_buf[0], seg[0], carries[0]);
        b.cx(c_in, seg[0]);
        b.cx(c_in, oy_buf[0]);
        for i in 0..slen {
            b.x(seg[i]);
            b.x_if(oy_buf[i], oy[start_bit + g + lo + i]);
        }
    }
    // Uncompute cin cleanly!
    b.play(&load_g, false);
    add_clean_ov(b, g_a, g_b, cin, g_c);
    b.play(&sub_g, true);
    b.play(&load_g, true);

    // Note: dst[0] is NOT guaranteed odd yet! To force an ODD input for `euclid_3of4_pow2` cleanly,
    // the caller simply appends a clean `|1>` bit below dst (i.e. ring = [one_bit, dst[0..w-1]])!
}

/// Complete `ScanIp` Linear Killer:
///   Entry: `dxp (256)`, `ndy_hi (256 - e)`, `ndy_lo (e)` = `0^e` (erased via `Hmr` -> `m_ndy`),
///          `clean` (clean scratch >= `106` wires at `e = 32` / `114` wires at `e = 36`).
///   Exit : `ndy_lo` = exact `ndy[0..e]`, `m_ndy` phase repaid via `Z_if`, all `clean` = `0`, `0` phase!
pub(crate) fn scan_ip_linear(
    b: &mut B,
    dxp: &[Q],
    ndy_hi: &[Q],
    ndy_lo: &[Q],
    m_ndy: &[BitId],
    ox: &[BitId],
    oy: &[BitId],
    cl: &Rns10ClCache,
    clean: &[Q],
) {
    let e = ndy_lo.len();
    assert_eq!(dxp.len(), 256);
    assert_eq!(ndy_hi.len(), 256 - e);
    assert_eq!(m_ndy.len(), e);
    assert!((12..=40).contains(&e));

    // Parameters (b_lim = e + 1 with final q==1 step):
    //   When `e <= 16 && clean.len() >= 120` (Q=640 `e=12`), use widened precision
    //   (`w = 2e+8`, `w_u = e+28`, `w_r1 = 2e+22`, `g_r1 = 8`, `r1_len_hp = w_r1 - b_lim + 2`)
    //   which eliminates both `r1_acc` sign-bit wrap on `low_c=true` and `u_acc` rounding misses!
    let hi_prec = e <= 16 && clean.len() >= 120;
    let b_lim = e + 1;
    let w = if hi_prec { 2 * e + 8 } else { 2 * e + 4 };
    let w_u = if hi_prec { e + 28 } else { e + 16 };
    let q_bits = 18usize.min(b_lim);

    let mut pool: Vec<Q> = Vec::with_capacity(clean.len() + e);
    pool.extend_from_slice(clean);
    pool.extend_from_slice(ndy_lo);

    let t1_keep = &clean[0..b_lim];
    let after_keep = &pool[b_lim..]; // includes clean[b_lim..] AND ndy_lo!
    let ring_ip = &ndy_hi[255 - w - e..255 - e];

    assert!(
        after_keep.len() >= (w + 1) + b_lim + 1 + 10 + q_bits,
        "scan_ip_linear needs pool >= {}, got {} (e={e}, w={w}, b_lim={b_lim}, q_bits={q_bits})",
        b_lim + (w + 1) + b_lim + 1 + 10 + q_bits,
        pool.len()
    );
    let r0_tmp = &after_keep[0..w + 1];
    let t1_tmp = &after_keep[w + 1..w + 1 + b_lim];
    let sig_tmp = after_keep[w + 1 + b_lim];
    let euclid_work = &after_keep[w + 1 + b_lim + 1..];

    b.begin();
    add_oy_inplace_clean(b, ndy_hi, e, oy, w, after_keep);
    euclid_4of4_pow2(b, r0_tmp, ring_ip, t1_tmp, sig_tmp, q_bits, euclid_work, dxp);
    let euc_rec = b.end();

    let prof = std::env::var("SUB100M_PROF").is_ok();
    let t0_ip = b.tof;
    b.play(&euc_rec, false);
    for i in 0..b_lim {
        b.cx(t1_tmp[i], t1_keep[i]);
    }
    b.play(&euc_rec, true);
    let t1_ip = b.tof;

    // Phase 2: Compute u_acc (w_u = e + 16 bits) = round(2^{w_u} * {(t1_keep * ScanIp::D) / P}) via RNS10!
    assert!(
        clean.len() >= b_lim + w_u + 8 + 46,
        "scan_ip_linear Phase 2 needs clean >= {}, got {}",
        b_lim + w_u + 8 + 46,
        clean.len()
    );
    let u_acc = &clean[b_lim..b_lim + w_u];
    let frac_acc = &clean[b_lim + w_u..b_lim + w_u + 8];
    let rns_work = &clean[b_lim + w_u + 8..];
    let inp = ScanInputs {
        kind: ScanKind::ScanIp,
        e,
        r: None,
        t: None,
        x: Some(dxp),
        y: ndy_hi,
        sign: None,
        ox,
        oy,
    };
    b.begin();
    super::sub100m_scan_fast::rns10_fast_eval_frac(b, &inp, PolyPart::D, cl, Some(t1_keep), 774 + b_lim, u_acc, frac_acc, rns_work);
    let rns_rec = b.end();
    b.play(&rns_rec, false);
    let t2_ip = b.tof;

    // Phase 3: Compute high-precision `r1_acc = [r1_guard, r1_reg]`:
    //   In `hi_prec` mode (`e = 12, clean = 128`), `+2` extra MSB sign bit keeps `r1_acc` strictly
    //   within 2's complement `[-2*2^{-b_lim}, +2*2^{-b_lim})` even under `low_c = true` carry perturbation!
    let w_r1 = if hi_prec { 2 * e + 22 } else { 2 * e + 10 };
    let sh_r = w_r1 - w_u;
    let g_r1 = if hi_prec { 8usize } else { 6usize };
    let r1_len_hp = if hi_prec { w_r1 - b_lim + 2 } else { w_r1 - b_lim + 1 };
    let r1_acc_len = g_r1 + r1_len_hp;
    let s_bit = 255usize.checked_sub(w_r1 + g_r1).expect("e too large for s_bit");
    assert!(s_bit >= e + b_lim && s_bit + r1_acc_len <= 255);
    assert!(
        clean.len() >= b_lim + w_u + 8 + r1_acc_len + 5,
        "scan_ip_linear Phase 3 needs clean >= {}, got {}",
        b_lim + w_u + 8 + r1_acc_len + 5,
        clean.len()
    );
    let r1_acc = &clean[b_lim + w_u + 8..b_lim + w_u + 8 + r1_acc_len];
    let r1_reg = &r1_acc[g_r1..r1_acc_len]; // len r1_len_hp (34)
    let div_scr = &clean[b_lim + w_u + 8 + r1_acc_len..];
    let c0_d = div_scr[0];
    let tmp_d = div_scr[1];
    let ov_r1 = div_scr[2];
    let sig_r1 = div_scr[4];

    let add_ext_u = |b: &mut B, dst: &[Q], src: &[Q], c0: Q, ov: Q| {
        let sl = src.len();
        assert!(sl >= 1 && sl <= dst.len());
        if sl == dst.len() {
            add_cuccaro(b, dst, src, None, c0);
            return;
        }
        if sl == 1 {
            add_const_u128_dirty(b, dst, 1, Some(src[0]), false, c0, dxp);
            return;
        }
        add_cuccaro(b, &dst[..sl], src, Some(ov), c0);
        add_const_u128_dirty(b, &dst[sl..], 1, Some(ov), false, c0, dxp);
        cmp_lt_cuccaro(b, &dst[..sl], src, ov, c0);
    };

    b.begin();
    for i in 0..b_lim {
        let lo = s_bit - i - e;
        cadd_cuccaro(b, t1_keep[i], r1_acc, &ndy_hi[lo..lo + r1_acc_len], c0_d);
    }
    for k in (s_bit + 1 - b_lim)..(s_bit + r1_acc_len) {
        let i_lo = s_bit.saturating_sub(k);
        let i_hi = b_lim.min(s_bit + r1_acc_len - k);
        if i_lo < i_hi {
            let pos_lo = k + i_lo - s_bit;
            b.push_cond_g(oy[k]);
            add_ext_u(b, &r1_acc[pos_lo..r1_acc_len], &t1_keep[i_lo..i_hi], c0_d, ov_r1);
            b.pop_cond_g(oy[k]);
        }
    }
    let r1_sum_rec = b.end();
    b.play(&r1_sum_rec, false);

    b.cx(r1_acc[r1_acc_len - 1], sig_r1);
    b.begin();
    for &q in r1_acc {
        b.cx(sig_r1, q);
    }
    add_const_u128_dirty(b, r1_acc, 1, Some(sig_r1), false, c0_d, dxp);
    let r1_abs_rec = b.end();
    b.play(&r1_abs_rec, false);
    let t3_ip = b.tof;

    // Phase 4: Exact restoring division of u_pos (w_u bits) by (r1_reg >> sh_r) -> XOR into ndy_lo (e bits)!
    b.begin();
    b.x(sig_r1);
    for &q in u_acc { b.cx(sig_r1, q); }
    add_const_u128_dirty(b, u_acc, 1, Some(sig_r1), false, c0_d, dxp);
    b.x(sig_r1);
    {
        let off_slice = &r1_reg[sh_r + 1..r1_len_hp];
        let ol = off_slice.len();
        add_cuccaro(b, &u_acc[0..ol], off_slice, Some(tmp_d), c0_d);
        add_const_u128_dirty(b, &u_acc[ol..], 1, Some(tmp_d), false, c0_d, dxp);
        cmp_lt_cuccaro(b, &u_acc[0..ol], off_slice, tmp_d, c0_d);
    }
    let prep_u = b.end();
    b.play(&prep_u, false);

    // Restoring division over j = e-1 down to 0 (handles both j >= sh_r [left shift] and j < sh_r [right shift]!)
    for j in (0..e).rev() {
        let (u_lo, d_sl) = if j >= sh_r {
            let lsh = j - sh_r;
            assert!(lsh + r1_len_hp <= w_u, "lsh={lsh} + r1={r1_len_hp} > w_u={w_u}");
            (lsh, r1_reg)
        } else {
            (0usize, &r1_reg[sh_r - j..r1_len_hp])
        };
        let dlen = d_sl.len();
        let u_hi = &u_acc[u_lo + dlen..w_u];
        let u_hi_zero = tmp_d;
        if u_hi.is_empty() { b.x(u_hi_zero); } else { zero_test_dirty(b, u_hi, u_hi_zero, dxp); }
        let lt_flag = div_scr[3];
        cmp_lt_cuccaro(b, &u_acc[u_lo..u_lo + dlen], d_sl, lt_flag, c0_d);
        b.x(ndy_lo[j]);
        b.ccx(u_hi_zero, lt_flag, ndy_lo[j]);
        cmp_lt_cuccaro(b, &u_acc[u_lo..u_lo + dlen], d_sl, lt_flag, c0_d);
        if u_hi.is_empty() { b.x(u_hi_zero); } else { zero_test_dirty(b, u_hi, u_hi_zero, dxp); }
        let bor = div_scr[3];
        let u_sub = up_m(b, &u_acc[u_lo..u_lo + dlen], d_sl, c0_d, true);
        b.play(&u_sub, false);
        b.ccx(ndy_lo[j], d_sl[dlen - 1], bor);
        let d_sub = down_m(b, &u_acc[u_lo..u_lo + dlen], d_sl, c0_d, Dm::Cond(ndy_lo[j]), true);
        b.play(&d_sub, false);
        if !u_hi.is_empty() { add_const_u128_dirty(b, u_hi, 1, Some(bor), true, c0_d, dxp); }
        let u_chk = up_m(b, &u_acc[u_lo..u_lo + dlen], d_sl, c0_d, false);
        b.play(&u_chk, false);
        b.ccx(ndy_lo[j], d_sl[dlen - 1], bor);
        b.play(&u_chk, true);
    }
    for j in 0..e {
        let (u_lo, d_sl) = if j >= sh_r { (j - sh_r, r1_reg) } else { (0usize, &r1_reg[sh_r - j..r1_len_hp]) };
        let dlen = d_sl.len();
        let u_hi = &u_acc[u_lo + dlen..w_u];
        let ov_a = div_scr[3];
        let u_add = up_m(b, &u_acc[u_lo..u_lo + dlen], d_sl, c0_d, false);
        b.play(&u_add, false);
        b.ccx(ndy_lo[j], d_sl[dlen - 1], ov_a);
        let d_add = down_m(b, &u_acc[u_lo..u_lo + dlen], d_sl, c0_d, Dm::Cond(ndy_lo[j]), false);
        b.play(&d_add, false);
        if !u_hi.is_empty() { add_const_u128_dirty(b, u_hi, 1, Some(ov_a), false, c0_d, dxp); }
        let u_chk = up_m(b, &u_acc[u_lo..u_lo + dlen], d_sl, c0_d, true);
        b.play(&u_chk, false);
        b.ccx(ndy_lo[j], d_sl[dlen - 1], ov_a);
        b.play(&u_chk, true);
    }

    // Phase 5: Uncompute prep_u, r1_abs, sig_r1, r1_sum, u_acc, then uncompute t1_keep via Hmr + single-copy Euclid!
    let t4_ip = b.tof;
    b.play(&prep_u, true);
    b.play(&r1_abs_rec, true);
    b.cx(r1_acc[r1_acc_len - 1], sig_r1);
    b.play(&r1_sum_rec, true);
    b.play(&rns_rec, true);
    let t5a_ip = b.tof;

    let m_t1: Vec<BitId> = b.fresh_bits(b_lim);
    for (&q, &bit) in t1_keep.iter().zip(&m_t1) {
        b.hmr_to(q, bit);
    }

    assert!(
        clean.len() >= (w + 1) + b_lim + 1 + 10 + q_bits,
        "scan_ip_linear Phase 5 needs clean >= {}, got {}",
        (w + 1) + b_lim + 1 + 10 + q_bits,
        clean.len()
    );
    let r0_5 = &clean[0..w + 1];
    let t1_5 = &clean[w + 1..w + 1 + b_lim];
    let sig5 = clean[w + 1 + b_lim];
    let ew5 = &clean[w + 1 + b_lim + 1..];
    b.begin();
    add_oy_inplace_clean(b, ndy_hi, e, oy, w, clean);
    euclid_4of4_pow2(b, r0_5, ring_ip, t1_5, sig5, q_bits, ew5, dxp);
    let euc5 = b.end();
    b.play(&euc5, false);
    for (&q, &bit) in t1_5.iter().zip(&m_t1) {
        b.z_if(q, bit);
    }
    b.play(&euc5, true);

    // Phase 6: Repay exact Hmr phase (-1)^{m_ndy . ndy_lo}!
    for (&q, &bit) in ndy_lo.iter().zip(m_ndy) {
        b.z_if(q, bit);
    }
    let t5b_ip = b.tof;
    if prof {
        eprintln!(
            "  [PROF ScanIp] P1_euc2x={} P2_rns={} P3_r1={} P4_div={} P5a_rev={} P5b_euc2x={} TOT={}",
            t1_ip - t0_ip, t2_ip - t1_ip, t3_ip - t2_ip, t4_ip - t3_ip, t5a_ip - t4_ip, t5b_ip - t5a_ip, t5b_ip - t0_ip
        );
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::point_add::tests_frogdrop::Rng;

    fn put_n(w: &mut [u64], reg: &[Q], lane: usize, val: N) {
        for (i, q) in reg.iter().enumerate() {
            if val.bit(i) {
                w[q.0 as usize] |= 1u64 << lane;
            } else {
                w[q.0 as usize] &= !(1u64 << lane);
            }
        }
    }
    fn get_u128(w: &[u64], reg: &[Q], lane: usize) -> u128 {
        let mut v = 0u128;
        for (i, q) in reg.iter().enumerate() {
            if (w[q.0 as usize] >> lane) & 1 != 0 {
                v |= 1u128 << i;
            }
        }
        v
    }
    fn mul_p(a: N, b: N) -> N {
        let pp = p();
        let mut acc = N::ZERO;
        let mut cur = a % pp;
        for i in 0..256 {
            if b.bit(i) {
                acc = (acc + cur) % pp;
            }
            cur = (cur + cur) % pp;
        }
        acc
    }
    fn sub_p(a: N, b: N) -> N {
        let pp = p();
        if a >= b { a - b } else { pp - (b - a) }
    }
    fn add_p(a: N, b: N) -> N {
        let pp = p();
        let s = a + b;
        if s >= pp { s - pp } else { s }
    }
    fn inv_p(a: N) -> N {
        let pp = p();
        let exp = pp - N::from(2u64);
        let mut res = N::from(1u64);
        let mut base = a % pp;
        for i in 0..256 {
            if exp.bit(i) { res = mul_p(res, base); }
            base = mul_p(base, base);
        }
        res
    }
    fn ec_add(p1: (N, N), p2: (N, N)) -> (N, N) {
        let lam = if p1.0 == p2.0 {
            mul_p(mul_p(N::from(3u64), mul_p(p1.0, p1.0)), inv_p(add_p(p1.1, p1.1)))
        } else {
            mul_p(sub_p(p2.1, p1.1), inv_p(sub_p(p2.0, p1.0)))
        };
        let x3 = sub_p(sub_p(mul_p(lam, lam), p1.0), p2.0);
        let y3 = sub_p(mul_p(lam, sub_p(p1.0, x3)), p1.1);
        (x3, y3)
    }
    fn euclid_tstop(x: N) -> (N, N, bool) {
        let pp = p();
        let mut refl = false;
        let mut xr = x;
        if xr >= (pp + N::from(1u64)) >> 1 {
            xr = pp - xr;
            refl = true;
        }
        let (mut r0, mut r1) = (pp, xr);
        let (mut t0, mut t1) = (N::ZERO, N::from(1u64));
        let mut sig = refl;
        let lim = N::from(1u64) << 128;
        loop {
            let q = r0 / r1;
            let r2 = r0 - q * r1;
            let t2 = q * t1 + t0;
            if t2 >= lim {
                break;
            }
            r0 = r1;
            r1 = r2;
            t0 = t1;
            t1 = t2;
            sig = !sig;
        }
        (r1, t1, sig)
    }

    fn run_with_cl_bits(
        ops: &[crate::circuit::Op],
        nq: usize,
        init_q: &dyn Fn(&mut Vec<u64>),
        init_b: &dyn Fn(&mut Vec<u64>),
    ) -> crate::point_add::tests_frogdrop::Sim {
        use crate::circuit::analyze_ops;
        use crate::sim::Simulator;
        use sha3::digest::{ExtendableOutput, Update};
        let (aq, nb, _, _) = analyze_ops(ops.iter());
        let nq = nq.max(aq as usize);
        let mut h = sha3::Shake256::default();
        h.update(b"sub100m-scan-test");
        let mut xof = h.finalize_xof();
        let mut s = Simulator::new(nq, (nb as usize).max(1), &mut xof);
        init_q(&mut s.qubits);
        init_b(&mut s.bits);
        s.apply_iter(ops.iter());
        crate::point_add::tests_frogdrop::Sim {
            q: s.qubits.clone(),
            phase: s.phase,
            tof: s.stats.toffoli_gates,
        }
    }

    fn exact_frac_w(v_mod_p: N, w: usize) -> u128 {
        let pp = p();
        let mut rem = v_mod_p % pp;
        let mut q = 0u128;
        for _ in 0..w {
            rem = rem << 1;
            q <<= 1;
            if rem >= pp {
                rem -= pp;
                q |= 1;
            }
        }
        if (rem << 1) >= pp {
            q = q.wrapping_add(1);
        }
        q & ((1u128 << w) - 1)
    }

    #[test]
    fn test_rns10_all8_64() {
        let pp = p();
        let gx = N::from_str_radix("79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798", 16).unwrap();
        let gy = N::from_str_radix("483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8", 16).unwrap();
        let mut o = (gx, gy);
        for _ in 0..7 { o = ec_add(o, (gx, gy)); }
        let mut pt = o;
        for _ in 0..19 { pt = ec_add(pt, (gx, gy)); }
        let (ox_val, oy_val) = o;

        // Precompute 64 real secp256k1 point additions & Euclid states!
        struct Case {
            dx: N, dy: N, lam: N, dxp: N, ndy: N,
            r1: N, t1: N, sig1: bool, y_mid1: N,
            r2: N, t2: N, sig2: bool, y_mid2: N,
        }
        let mut cases = Vec::with_capacity(64);
        for _ in 0..64 {
            let (x, y) = pt;
            pt = ec_add(pt, (gx, gy));
            let dx = sub_p(x, ox_val);
            let dy = sub_p(y, oy_val);
            let lam = mul_p(dy, inv_p(dx));
            let dxp = sub_p(sub_p(mul_p(lam, lam), dx), mul_p(N::from(3u64), ox_val));
            let ndy = mul_p(lam, dxp);
            let (r1, t1, sig1) = euclid_tstop(dx);
            let (r2, t2, sig2) = euclid_tstop(dxp);
            let y_mid1 = mul_p(dy, t1);
            let y_mid2 = mul_p(lam, r2);
            cases.push(Case { dx, dy, lam, dxp, ndy, r1, t1, sig1, y_mid1, r2, t2, sig2, y_mid2 });
        }

        // Verify ALL 8 scans' D polynomial (the hardest, highest-degree polynomial of each scan!)
        // AND also verify ScanB::A, E1::B, F18::A, Fp17::B, E5::A with 64/64 exact bit-sliced simulation!
        let specs: &[(ScanKind, PolyPart, usize, usize, usize, &str)] = &[
            (ScanKind::ScanB,  PolyPart::A, 19, 386, 44, "ScanB::A"),
            (ScanKind::ScanB,  PolyPart::D, 19, 902, 44, "ScanB::D"),
            (ScanKind::E1,     PolyPart::B, 13, 774, 40, "E1::B"),
            (ScanKind::E1,     PolyPart::D, 13, 902, 40, "E1::D"),
            (ScanKind::F18,    PolyPart::A, 13, 518, 40, "F18::A"),
            (ScanKind::F18,    PolyPart::D, 13, 774, 40, "F18::D"),
            (ScanKind::ScanI,  PolyPart::D, 19, 774, 44, "ScanI::D"),
            (ScanKind::ScanBp, PolyPart::D, 19, 774, 44, "ScanBp::D"),
            (ScanKind::Fp17,   PolyPart::B, 13, 774, 40, "Fp17::B"),
            (ScanKind::Fp17,   PolyPart::D, 13, 902, 40, "Fp17::D"),
            (ScanKind::E5,     PolyPart::D, 13, 902, 40, "E5::D"),
            (ScanKind::ScanIp, PolyPart::D, 40, 774, 52, "ScanIp::D"),
        ];

        let mut rng = Rng::new(2026122199);
        for &(kind, part, e, max_bits, w_acc, label) in specs {
            let mut b = B::new();
            let ox_bits = b.declare_bits(2, 256);
            let oy_bits = b.declare_bits(3, 256);
            let cl_cache = Rns10ClCache::build(&mut b, &ox_bits, &oy_bits, 104);
            let r_q = match kind {
                ScanKind::ScanB | ScanKind::F18 | ScanKind::ScanBp | ScanKind::Fp17 => Some(b.alloc_n(128)),
                ScanKind::E1 | ScanKind::E5 => Some(b.alloc_n(128 - e)),
                _ => None,
            };
            let t_q = match kind {
                ScanKind::ScanB | ScanKind::E1 | ScanKind::ScanBp | ScanKind::E5 => Some(b.alloc_n(128)),
                ScanKind::F18 | ScanKind::Fp17 => Some(b.alloc_n(128 - e)),
                _ => None,
            };
            let x_q = match kind {
                ScanKind::ScanI | ScanKind::ScanIp => Some(b.alloc_n(256)),
                _ => None,
            };
            let y_q = match kind {
                ScanKind::ScanB | ScanKind::ScanI | ScanKind::ScanBp | ScanKind::ScanIp => b.alloc_n(256 - e),
                _ => b.alloc_n(256),
            };
            let sign_q = match kind {
                ScanKind::ScanI | ScanKind::ScanIp => None,
                _ => Some(b.alloc()),
            };
            let m_q = if part == PolyPart::D && kind == ScanKind::ScanB { Some(b.alloc_n(32)) } else { None };
            let eff_max_bits = max_bits + m_q.as_ref().map_or(0, |m| m.len());
            let f_acc = b.alloc_n(w_acc);
            let frac_acc = b.alloc_n(8);
            let rns_work = b.alloc_n(76);
            let mut dirty_pool: Vec<Q> = Vec::new();
            dirty_pool.extend_from_slice(&y_q);
            if let Some(ref rq) = r_q { dirty_pool.extend_from_slice(rq); }
            if let Some(ref xq) = x_q { dirty_pool.extend_from_slice(xq); }

            let inp = ScanInputs {
                kind, e,
                r: r_q.as_deref(),
                t: t_q.as_deref(),
                x: x_q.as_deref(),
                y: &y_q,
                sign: sign_q,
                ox: &ox_bits,
                oy: &oy_bits,
            };
            rns10_eval_frac(&mut b, &inp, part, &cl_cache, m_q.as_deref(), eff_max_bits, &f_acc, &frac_acc, &rns_work);
            b.flush_dependency();
            let raw_t = b.tof;
            let pk = b.peak;

            let mut init_q = vec![0u64; b.width() as usize];
            let mut ms = [1u64; 64];
            for lane in 0..64 {
                let c = &cases[lane];
                let mask_e = (N::from(1u64) << e) - N::from(1u64);
                let _ = mask_e;
                if let Some(ref rq) = r_q {
                    let v = match kind {
                        ScanKind::ScanB | ScanKind::F18 => c.r1,
                        ScanKind::E1 => c.r1 >> e,
                        ScanKind::ScanBp | ScanKind::Fp17 => c.r2,
                        ScanKind::E5 => c.r2 >> e,
                        _ => unreachable!(),
                    };
                    put_n(&mut init_q, rq, lane, v);
                }
                if let Some(ref tq) = t_q {
                    let v = match kind {
                        ScanKind::ScanB | ScanKind::E1 => c.t1,
                        ScanKind::F18 => c.t1 >> e,
                        ScanKind::ScanBp | ScanKind::E5 => c.t2,
                        ScanKind::Fp17 => c.t2 >> e,
                        _ => unreachable!(),
                    };
                    put_n(&mut init_q, tq, lane, v);
                }
                if let Some(ref xq) = x_q {
                    let v = if kind == ScanKind::ScanI { c.dx } else { c.dxp };
                    put_n(&mut init_q, xq, lane, v);
                }
                let yv = match kind {
                    ScanKind::ScanB => c.dy >> e,
                    ScanKind::E1 => c.y_mid1,
                    ScanKind::F18 => c.lam,
                    ScanKind::ScanI => c.lam >> e,
                    ScanKind::ScanBp => c.lam >> e,
                    ScanKind::Fp17 => c.y_mid2,
                    ScanKind::E5 => c.ndy,
                    ScanKind::ScanIp => c.ndy >> e,
                };
                put_n(&mut init_q, &y_q, lane, yv);
                if let Some(sq) = sign_q {
                    let sv = matches!(kind, ScanKind::ScanB | ScanKind::E1 | ScanKind::F18)
                        .then_some(c.sig1)
                        .unwrap_or(c.sig2);
                    if sv { init_q[sq.0 as usize] |= 1u64 << lane; }
                }
                if let Some(ref mq) = m_q {
                    let mv = (rng.next() & ((1u64 << 32) - 1)).max(1);
                    ms[lane] = mv;
                    put_n(&mut init_q, mq, lane, N::from(mv));
                }
            }

            let sim = run_with_cl_bits(
                &b.ops,
                b.width() as usize,
                &|w| w.copy_from_slice(&init_q),
                &|bits| {
                    for (i, &bid) in ox_bits.iter().enumerate() {
                        if ox_val.bit(i) { bits[bid.0 as usize] = u64::MAX; }
                    }
                    for (i, &bid) in oy_bits.iter().enumerate() {
                        if oy_val.bit(i) { bits[bid.0 as usize] = u64::MAX; }
                    }
                },
            );
            assert_eq!(sim.phase, 0, "{label}: nonzero phase {:#x}", sim.phase);
            // Check rns_work clean and inputs untouched!
            let mut work_bad = 0u64;
            for &q in &rns_work { work_bad |= sim.q[q.0 as usize]; }
            assert_eq!(work_bad, 0, "{label}: dirty rns_work {work_bad:#x}");
            for &q in &dirty_pool {
                assert_eq!(sim.q[q.0 as usize], init_q[q.0 as usize], "{label}: input corrupted!");
            }

            let mut max_err = 0u128;
            let two_w = 1u128 << w_acc;
            for lane in 0..64 {
                let c = &cases[lane];
                let neg_p = |v: N| if v.is_zero() { N::ZERO } else { pp - v };
                let s_mul = |sig: bool, v: N| if sig { neg_p(v) } else { v };
                let t1_2 = mul_p(c.t1, c.t1);
                let t1_3 = mul_p(t1_2, c.t1);
                let t2_2 = mul_p(c.t2, c.t2);
                let t2_3 = mul_p(t2_2, c.t2);
                let ox2 = mul_p(ox_val, ox_val);
                let poly_p = match (kind, part) {
                    (ScanKind::ScanB, PolyPart::A) => t1_3,
                    (ScanKind::ScanB, PolyPart::D) => {
                        let y0 = (c.dy >> e) << e;
                        let lhs = mul_p(t1_3, add_p(mul_p(y0, y0), mul_p(N::from(2u64), mul_p(oy_val, y0))));
                        let r1_2 = mul_p(c.r1, c.r1);
                        let r1_3 = mul_p(r1_2, c.r1);
                        let rhs = add_p(
                            add_p(s_mul(c.sig1, r1_3), mul_p(N::from(3u64), mul_p(ox_val, mul_p(r1_2, c.t1)))),
                            s_mul(c.sig1, mul_p(N::from(3u64), mul_p(ox2, mul_p(c.r1, t1_2)))),
                        );
                        sub_p(lhs, rhs)
                    }
                    (ScanKind::E1, PolyPart::B) => {
                        let r0 = (c.r1 >> e) << e;
                        let x0 = add_p(s_mul(c.sig1, r0), mul_p(ox_val, c.t1));
                        s_mul(c.sig1, mul_p(N::from(3u64), mul_p(x0, x0)))
                    }
                    (ScanKind::E1, PolyPart::D) => {
                        let r0 = (c.r1 >> e) << e;
                        let r0_2 = mul_p(r0, r0);
                        let r0_3 = mul_p(r0_2, r0);
                        let lhs = add_p(
                            add_p(s_mul(c.sig1, r0_3), mul_p(N::from(3u64), mul_p(ox_val, mul_p(r0_2, c.t1)))),
                            s_mul(c.sig1, mul_p(N::from(3u64), mul_p(ox2, mul_p(r0, t1_2)))),
                        );
                        let rhs = mul_p(c.t1, add_p(mul_p(c.y_mid1, c.y_mid1), mul_p(N::from(2u64), mul_p(oy_val, mul_p(c.t1, c.y_mid1)))));
                        sub_p(lhs, rhs)
                    }
                    (ScanKind::F18, PolyPart::A) => {
                        s_mul(c.sig1, sub_p(mul_p(N::from(3u64), ox2), mul_p(N::from(2u64), mul_p(oy_val, c.lam))))
                    }
                    (ScanKind::F18, PolyPart::D) => {
                        let t0 = (c.t1 >> e) << e;
                        let c2 = s_mul(c.sig1, sub_p(mul_p(N::from(3u64), ox2), mul_p(N::from(2u64), mul_p(oy_val, c.lam))));
                        let c1 = mul_p(sub_p(mul_p(N::from(3u64), ox_val), mul_p(c.lam, c.lam)), c.r1);
                        let c0 = s_mul(c.sig1, mul_p(c.r1, c.r1));
                        add_p(add_p(mul_p(c2, mul_p(t0, t0)), mul_p(c1, t0)), c0)
                    }
                    (ScanKind::ScanI, PolyPart::D) => {
                        let l0 = (c.lam >> e) << e;
                        let lhs = add_p(mul_p(c.dx, mul_p(l0, l0)), mul_p(N::from(2u64), mul_p(oy_val, l0)));
                        let rhs = add_p(add_p(mul_p(c.dx, c.dx), mul_p(N::from(3u64), mul_p(ox_val, c.dx))), mul_p(N::from(3u64), ox2));
                        sub_p(lhs, rhs)
                    }
                    (ScanKind::ScanBp, PolyPart::D) => {
                        let l0 = (c.lam >> e) << e;
                        let rt = mul_p(c.r2, c.t2);
                        let lhs = add_p(mul_p(rt, mul_p(l0, l0)), s_mul(c.sig2, mul_p(N::from(2u64), mul_p(oy_val, mul_p(t2_2, l0)))));
                        let rhs = add_p(
                            add_p(s_mul(c.sig2, mul_p(N::from(3u64), mul_p(ox2, t2_2))), mul_p(N::from(3u64), mul_p(ox_val, rt))),
                            s_mul(c.sig2, mul_p(c.r2, c.r2)),
                        );
                        sub_p(lhs, rhs)
                    }
                    (ScanKind::Fp17, PolyPart::B) => {
                        let t0 = (c.t2 >> e) << e;
                        let c2 = s_mul(c.sig2, sub_p(mul_p(N::from(2u64), mul_p(oy_val, c.y_mid2)), mul_p(N::from(3u64), mul_p(ox2, c.r2))));
                        let c1 = sub_p(mul_p(c.y_mid2, c.y_mid2), mul_p(N::from(3u64), mul_p(ox_val, mul_p(c.r2, c.r2))));
                        add_p(mul_p(N::from(2u64), mul_p(c2, t0)), c1)
                    }
                    (ScanKind::Fp17, PolyPart::D) => {
                        let t0 = (c.t2 >> e) << e;
                        let c2 = s_mul(c.sig2, sub_p(mul_p(N::from(2u64), mul_p(oy_val, c.y_mid2)), mul_p(N::from(3u64), mul_p(ox2, c.r2))));
                        let c1 = sub_p(mul_p(c.y_mid2, c.y_mid2), mul_p(N::from(3u64), mul_p(ox_val, mul_p(c.r2, c.r2))));
                        let c0 = neg_p(s_mul(c.sig2, mul_p(c.r2, mul_p(c.r2, c.r2))));
                        add_p(add_p(mul_p(c2, mul_p(t0, t0)), mul_p(c1, t0)), c0)
                    }
                    (ScanKind::E5, PolyPart::D) => {
                        let r0 = (c.r2 >> e) << e;
                        let r0_2 = mul_p(r0, r0);
                        let r0_3 = mul_p(r0_2, r0);
                        let lhs = add_p(
                            add_p(s_mul(c.sig2, r0_3), mul_p(N::from(3u64), mul_p(ox_val, mul_p(r0_2, c.t2)))),
                            s_mul(c.sig2, mul_p(N::from(3u64), mul_p(ox2, mul_p(r0, t2_2)))),
                        );
                        let rhs = mul_p(t2_3, add_p(mul_p(c.ndy, c.ndy), mul_p(N::from(2u64), mul_p(oy_val, c.ndy))));
                        sub_p(lhs, rhs)
                    }
                    (ScanKind::ScanIp, PolyPart::D) => {
                        let n0 = (c.ndy >> e) << e;
                        let dxp2 = mul_p(c.dxp, c.dxp);
                        let dxp3 = mul_p(dxp2, c.dxp);
                        let lhs = add_p(mul_p(n0, n0), mul_p(N::from(2u64), mul_p(oy_val, n0)));
                        let rhs = add_p(add_p(dxp3, mul_p(N::from(3u64), mul_p(ox_val, dxp2))), mul_p(N::from(3u64), mul_p(ox2, c.dxp)));
                        sub_p(lhs, rhs)
                    }
                    _ => unreachable!(),
                };
                let val_p = if m_q.is_some() { mul_p(poly_p, N::from(ms[lane])) } else { poly_p };
                let want = exact_frac_w(val_p, w_acc);
                let got = get_u128(&sim.q, &f_acc, lane);
                let d1 = got.wrapping_sub(want) & (two_w - 1);
                let d2 = want.wrapping_sub(got) & (two_w - 1);
                let err = d1.min(d2);
                if err > max_err { max_err = err; }
            }
            eprintln!("[M] RNS10 {:10} (W={w_acc:2}, bits={eff_max_bits:3}): peak={pk:3} static_tof={raw_t:8} exec_tof={:8} max_lsb_err={max_err:2} phase=0x0", label, sim.tof / 64);
            assert!(max_err <= 50, "{label}: RNS10 error too high: {max_err}");
        }
    }

    #[test]
    fn test_euclid_pow2_64() {
        let mut rng = Rng::new(2026122177);

        // Diagnostic 1: prod_ge_pow2 ALONE (w=64, r=52b, y=14b, excess=1, work=16)
        {
            let mut b = B::new();
            let r = b.alloc_n(52);
            let y = b.alloc_n(14);
            let ctrl = b.alloc();
            let dst = b.alloc();
            let work = b.alloc_n(16);
            let dirty = b.alloc_n(96);
            prod_ge_pow2(&mut b, &r, &y, 64, &[ctrl], dst, &work, 20, &dirty);
            b.flush_dependency();
            let mut init_q = vec![0u64; b.width() as usize];
            for &dq in &dirty { init_q[dq.0 as usize] = rng.next(); }
            let mut want_dst = 0u64;
            for lane in 0..64 {
                let rv = rng.next() & ((1u64 << 52) - 1);
                let yv = rng.next() & ((1u64 << 14) - 1);
                let cv = (rng.next() & 1) != 0;
                put_n(&mut init_q, &r, lane, N::from(rv));
                put_n(&mut init_q, &y, lane, N::from(yv));
                if cv { init_q[ctrl.0 as usize] |= 1u64 << lane; }
                if cv && ((rv as u128) * (yv as u128) >= (1u128 << 64)) {
                    want_dst |= 1u64 << lane;
                }
            }
            let sim = run_with_cl_bits(&b.ops, b.width() as usize, &|qv| qv.copy_from_slice(&init_q), &|_| {});
            let mut wbad = 0u64;
            for &q in &work { wbad |= sim.q[q.0 as usize]; }
            let mut dbad = 0u64;
            for &q in &dirty { dbad |= sim.q[q.0 as usize] ^ init_q[q.0 as usize]; }
            let dst_bad = sim.q[dst.0 as usize] ^ want_dst;
            eprintln!("[DIAG 1] prod_ge_pow2 (52x14 vs 2^64): tof={} dst_bad={dst_bad:#x} wbad={wbad:#x} dbad={dbad:#x} phase={:#x}", b.tof, sim.phase);
        }

        // Diagnostic 2: odd_unit_map_r1 ALONE (k=8, w=64, a_len=58, t1_old=7b, t2_new=8b)
        {
            let w = 64usize;
            let k = 8usize;
            let a_len = w - k + 2;
            let mut b = B::new();
            let r1 = b.alloc_n(a_len);
            let t1_old = b.alloc_n(k - 1);
            let t2_new = b.alloc_n(k);
            let ctrl = b.alloc();
            let amt1 = b.alloc_n(6);
            let amt2 = b.alloc_n(6);
            let c0 = b.alloc();
            let flag = b.alloc();
            let pool = b.alloc_n(12);
            let dirty = b.alloc_n(96);
            odd_unit_map_r1(&mut b, ctrl, &r1, &t1_old, &t2_new, Some(k - 1), &amt1, &amt2, c0, flag, &pool, &dirty);
            b.flush_dependency();
            let mut init_q = vec![0u64; b.width() as usize];
            for &dq in &dirty { init_q[dq.0 as usize] = rng.next(); }
            let mut want_r2 = [0u128; 64];
            let mask_w = (1u128 << w) - 1;
            for lane in 0..64 {
                // Generate genuine Bezout pair r0*t1 + r1*t2 = 2^w with r2 < 2^{a_len - 1} from random odd a_in
                let mut picked = None;
                while picked.is_none() {
                    let a_in = ((rng.next() as u128) & mask_w) | 1;
                    let mut r0v = 1u128 << w;
                    let mut r1v = if a_in > (1u128 << (w - 1)) { (1u128 << w) - a_in } else { a_in };
                    let (mut t0v, mut t1v) = (0u128, 1u128);
                    for _ in 0..20 {
                        let qv = r0v / r1v;
                        let r2v = r0v - qv * r1v;
                        let t2v = t0v + qv * t1v;
                        if t1v < (1u128 << (k - 1)) && t2v >= (1u128 << (k - 1)) && t2v < (1u128 << k) && r1v < (1u128 << a_len) {
                            picked = Some((r1v, t1v, t2v, r2v));
                            break;
                        }
                        if t2v >= (1u128 << k) { break; }
                        r0v = r1v; r1v = r2v; t0v = t1v; t1v = t2v;
                    }
                }
                let (rv1, tv1, tv2, rv2) = picked.unwrap();
                let cv = (lane & 1) == 0;
                put_n(&mut init_q, &r1, lane, N::from(rv1));
                put_n(&mut init_q, &t1_old, lane, N::from(tv1));
                put_n(&mut init_q, &t2_new, lane, N::from(tv2));
                if cv { init_q[ctrl.0 as usize] |= 1u64 << lane; }
                want_r2[lane] = if cv { rv2 & ((1u128 << a_len) - 1) } else { rv1 };
            }
            let sim = run_with_cl_bits(&b.ops, b.width() as usize, &|qv| qv.copy_from_slice(&init_q), &|_| {});
            let mut dbad = 0u64;
            for &q in &dirty { dbad |= sim.q[q.0 as usize] ^ init_q[q.0 as usize]; }
            let mut rbad = 0usize;
            for lane in 0..64 {
                if get_u128(&sim.q, &r1, lane) != want_r2[lane] { rbad += 1; }
            }
            eprintln!("[DIAG 2] odd_unit_map_r1 (k=8): tof={} rbad={rbad}/64 dbad={dbad:#x} phase={:#x}", b.tof, sim.phase);
        }

        // Diagnostic 3: euclid_3of4_pow2 progressive b_lim = 2, 3, 4, 6, 12, 28!
        let w = 64usize;
        let q_bits = 18usize;
        for &b_lim in &[2usize, 3, 4, 6, 12, 28] {
            let mut b = B::new();
            let ring = b.alloc_n(w);
            let t1 = b.alloc_n(b_lim);
            let sig = b.alloc();
            let work = b.alloc_n(13 + q_bits + 4);
            let dirty = b.alloc_n(96);
            euclid_3of4_pow2(&mut b, &ring, &t1, sig, q_bits, &work, &dirty);
            b.flush_dependency();
            let raw_t = b.tof;
            let pk = b.peak;

            let mut rng2 = Rng::new(2026122177);
            let mut init_q = vec![0u64; b.width() as usize];
            for &dq in &dirty { init_q[dq.0 as usize] = rng2.next(); }
            let mut a_vals = [0u128; 64];
            let mask_w = (1u128 << w) - 1;
            for lane in 0..64 {
                let v = ((rng2.next() as u128) & mask_w) | 1u128;
                a_vals[lane] = v;
                put_n(&mut init_q, &ring, lane, N::from(v));
            }
            let sim = run_with_cl_bits(&b.ops, b.width() as usize, &|qv| qv.copy_from_slice(&init_q), &|_| {});
            let mut wbad = 0u64;
            for &wq in &work { wbad |= sim.q[wq.0 as usize]; }
            let mut dbad = 0u64;
            for &dq in &dirty { dbad |= sim.q[dq.0 as usize] ^ init_q[dq.0 as usize]; }
            let r1_len = w - b_lim + 1;
            let mut bad_lanes = 0usize;
            let t0_rev: Vec<Q> = ring[r1_len..w].iter().rev().copied().collect();
            for lane in 0..64 {
                let r1_got = get_u128(&sim.q, &ring[0..r1_len], lane);
                let t0_got = get_u128(&sim.q, &t0_rev, lane);
                let t1_got = get_u128(&sim.q, &t1, lane);
                let sig_got = ((sim.q[sig.0 as usize] >> lane) & 1) != 0;
                let prod = t1_got.wrapping_mul(a_vals[lane]) & mask_w;
                let rhs = if sig_got { (1u128 << w).wrapping_sub(r1_got) & mask_w } else { r1_got };
                if prod != rhs || r1_got == 0 || t1_got == 0 || t0_got >= t1_got {
                    if bad_lanes < 3 {
                        eprintln!("    b_lim={b_lim} LANE {lane}: a={:#x} r1={:#x} t0={:#x} t1={:#x} sig={sig_got}",
                            a_vals[lane], r1_got, t0_got, t1_got);
                    }
                    bad_lanes += 1;
                }
            }
            eprintln!("[M] EUCLID_3OF4_POW2 (w={w}, B={b_lim:2}, q={q_bits}) 64/64: peak={pk} tof={raw_t:7} bad={bad_lanes:2}/64 wbad={wbad:#x} dbad={dbad:#x} phase={:#x}", sim.phase);
            if b_lim == 28 {
                assert_eq!(sim.phase, 0, "euclid_3of4_pow2 nonzero phase {:#x}", sim.phase);
                assert_eq!(wbad, 0, "euclid_3of4_pow2 dirty work {wbad:#x}");
                assert_eq!(dbad, 0, "euclid_3of4_pow2 corrupted dirty {dbad:#x}");
                assert_eq!(bad_lanes, 0);
            }
        }
    }

    #[test]
    fn test_euclid_4of4_64() {
        let w = 52usize;
        let b_lim = 25usize;
        let q_bits = 18usize;
        let mut b = B::new();
        let r0 = b.alloc_n(w + 1);
        let ring = b.alloc_n(w);
        let t1 = b.alloc_n(b_lim);
        let sig = b.alloc();
        let work = b.alloc_n(10 + q_bits);
        let dirty = b.alloc_n(96);
        euclid_4of4_pow2(&mut b, &r0, &ring, &t1, sig, q_bits, &work, &dirty);
        b.flush_dependency();
        let raw_t = b.tof;
        let pk = b.peak;

        let mut rng = Rng::new(2026122199);
        let mut init_q = vec![0u64; b.width() as usize];
        for &dq in &dirty { init_q[dq.0 as usize] = rng.next(); }
        let mut a_vals = [0u128; 64];
        let mask_w = (1u128 << w) - 1;
        for lane in 0..64 {
            // Mix BOTH even and odd inputs!
            let mut v = (rng.next() as u128) & mask_w;
            if v == 0 || v == (1u128 << (w - 1)) { v = 3; }
            a_vals[lane] = v;
            put_n(&mut init_q, &ring, lane, N::from(v));
        }
        let sim = run_with_cl_bits(&b.ops, b.width() as usize, &|qv| qv.copy_from_slice(&init_q), &|_| {});
        let mut wbad = 0u64;
        for &wq in &work { wbad |= sim.q[wq.0 as usize]; }
        let mut dbad = 0u64;
        for &dq in &dirty { dbad |= sim.q[dq.0 as usize] ^ init_q[dq.0 as usize]; }
        let r1_len = w - b_lim; // STRICT r1 < 2^{w - b_lim} ALWAYS!
        let mut bad_lanes = 0usize;
        let t0_rev: Vec<Q> = ring[r1_len..w].iter().rev().copied().collect();
        for lane in 0..64 {
            let r0_got = get_u128(&sim.q, &r0, lane);
            let r1_got = get_u128(&sim.q, &ring[0..r1_len], lane);
            let t0_got = get_u128(&sim.q, &t0_rev, lane);
            let t1_got = get_u128(&sim.q, &t1, lane);
            let sig_got = ((sim.q[sig.0 as usize] >> lane) & 1) != 0;
            let prod = t1_got.wrapping_mul(a_vals[lane]) & mask_w;
            let rhs = if sig_got { (1u128 << w).wrapping_sub(r1_got) & mask_w } else { r1_got };
            let bez = r0_got * t1_got + r1_got * t0_got;
            let t_next = if r1_got > 0 { t0_got + (r0_got / r1_got) * t1_got } else { 0 };
            if prod != rhs || bez != (1u128 << w) || r1_got == 0 || t1_got == 0 || t0_got >= t1_got || t_next < (1u128 << b_lim) {
                if bad_lanes < 4 {
                    eprintln!("    4of4 LANE {lane}: a={:#x} r0={:#x} r1={:#x} t0={:#x} t1={:#x} sig={sig_got} bez_ok={} t_next={:#x}",
                        a_vals[lane], r0_got, r1_got, t0_got, t1_got, bez == (1u128 << w), t_next);
                }
                bad_lanes += 1;
            }
        }
        eprintln!("[M] EUCLID_4OF4_POW2 (w={w}, B={b_lim}, q={q_bits}) 64/64: peak={pk} tof={raw_t} bad={bad_lanes}/64 wbad={wbad:#x} dbad={dbad:#x} phase={:#x}", sim.phase);
        assert_eq!((bad_lanes, wbad, dbad, sim.phase), (0, 0, 0, 0), "euclid_4of4_pow2 failed!");
    }

    #[test]
    fn test_scan_ip_64() {
        let gx = N::from_str_radix("79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798", 16).unwrap();
        let gy = N::from_str_radix("483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8", 16).unwrap();
        let mut o = (gx, gy);
        for _ in 0..7 { o = ec_add(o, (gx, gy)); }
        let mut pt = o;
        for _ in 0..19 { pt = ec_add(pt, (gx, gy)); }
        let (ox_val, oy_val) = o;

        let mut cases = Vec::with_capacity(64);
        for _ in 0..64 {
            let (x, y) = pt;
            pt = ec_add(pt, (gx, gy));
            let dx = sub_p(x, ox_val);
            let dy = sub_p(y, oy_val);
            let lam = mul_p(dy, inv_p(dx));
            let dxp = sub_p(sub_p(mul_p(lam, lam), dx), mul_p(N::from(3u64), ox_val));
            let ndy = mul_p(lam, dxp);
            cases.push((dxp, ndy));
        }

        // Test e = 24 at exact Q = 631 (clean = 119 wires!) AND Q = 623 (clean = 111 wires? Check w=54)!
        // At e = 24, b_lim = 26, w = 56, q_bits = 18 -> clean >= 56+26+1+31 = 114 <= 119 (Q = 631!)
        let e = 24usize;
        let clean_n = 631 - 512; // 119 clean wires (EXACT Q = 631!)
        for poison_phase in [false, true] {
            let mut b = B::new();
            let ox_bits = b.declare_bits(2, 256);
            let oy_bits = b.declare_bits(3, 256);
            let cl_cache = Rns10ClCache::build(&mut b, &ox_bits, &oy_bits, 104);
            let dxp_q = b.alloc_n(256);
            let ndy_q = b.alloc_n(256);
            let clean_q = b.alloc_n(clean_n);
            assert_eq!(b.peak as usize, 631);

            // Genuine Hmr erasure of ndy[0..e] -> m_ndy[0..e]!
            let m_ndy = b.fresh_bits(e);
            for i in 0..e {
                b.hmr_to(ndy_q[i], m_ndy[i]);
            }
            if poison_phase {
                // Mutant: omit Z_if phase repayment by passing dummy zero bit for bit 0!
                let z0 = b.fresh_bits(1)[0];
                let mut m_bad = m_ndy.clone();
                m_bad[0] = z0;
                scan_ip_linear(&mut b, &dxp_q, &ndy_q[e..], &ndy_q[..e], &m_bad, &ox_bits, &oy_bits, &cl_cache, &clean_q);
            } else {
                scan_ip_linear(&mut b, &dxp_q, &ndy_q[e..], &ndy_q[..e], &m_ndy, &ox_bits, &oy_bits, &cl_cache, &clean_q);
            }
            b.flush_dependency();
            let raw_t = b.tof;
            let pk = b.peak;

            let mut init_q = vec![0u64; b.width() as usize];
            for lane in 0..64 {
                put_n(&mut init_q, &dxp_q, lane, cases[lane].0);
                put_n(&mut init_q, &ndy_q, lane, cases[lane].1);
            }
            let sim = run_with_cl_bits(
                &b.ops,
                b.width() as usize,
                &|qv| qv.copy_from_slice(&init_q),
                &|bits| {
                    for (i, &bid) in ox_bits.iter().enumerate() {
                        if ox_val.bit(i) { bits[bid.0 as usize] = u64::MAX; }
                    }
                    for (i, &bid) in oy_bits.iter().enumerate() {
                        if oy_val.bit(i) { bits[bid.0 as usize] = u64::MAX; }
                    }
                },
            );
            let bad = sim.q.iter().zip(&init_q).fold(0u64, |acc, (a, e)| acc | (a ^ e));
            if poison_phase {
                eprintln!("[M] SCAN_IP_LINEAR MUTANT (broken Z_if): bad={bad:#x} phase={:#x} (MUST BE NONZERO!)", sim.phase);
                assert_ne!(sim.phase, 0, "poisoned-phase mutant escaped!");
            } else {
                let mut dxp_bad = 0u64;
                for &q in &dxp_q { dxp_bad |= sim.q[q.0 as usize] ^ init_q[q.0 as usize]; }
                let mut nhi_bad = 0u64;
                for &q in &ndy_q[e..] { nhi_bad |= sim.q[q.0 as usize] ^ init_q[q.0 as usize]; }
                let mut nlo_bad = 0u64;
                for &q in &ndy_q[..e] { nlo_bad |= sim.q[q.0 as usize] ^ init_q[q.0 as usize]; }
                let mut cln_bad = 0u64;
                for &q in &clean_q { cln_bad |= sim.q[q.0 as usize]; }
                eprintln!("[M] SCAN_IP_LINEAR (e={e}, Q={pk}) 64/64: static_tof={raw_t} exec_tof={} bad={bad:#x} (dxp={dxp_bad:#x} nhi={nhi_bad:#x} nlo={nlo_bad:#x} cln={cln_bad:#x}) phase={:#x}", sim.tof / 64, sim.phase);
                if nlo_bad != 0 {
                    for lane in 0..4 {
                        let got = get_u128(&sim.q, &ndy_q[..e], lane);
                        let want = get_u128(&init_q, &ndy_q[..e], lane);
                        eprintln!("    LANE {lane}: got={got:#x} want={want:#x} diff={}", (got as i128) - (want as i128));
                    }
                }
                assert_eq!((bad, sim.phase), (0, 0), "scan_ip_linear failed!");
            }
        }
    }
}
